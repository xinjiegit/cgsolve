// API tests of the public entry points, including the structured (Frank-type) dispatch.
// Built by build.sh against each solver tree.
#include "stable_qr.hpp"
#include "harness_api.hpp"
#include <cstdio>
#include <cstring>
#include <vector>

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d  %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

template<class T> struct Api;
template<> struct Api<float> {
    static int solve(int n, const float* A, int lda, const float* b, float* x, float* f = nullptr, int ldf = 0) { return stable_qr::solve_f32(n, A, lda, b, x, f, ldf); }
    static int general(int n, const float* A, int lda, const float* b, float* x, float* f, int ldf) { return stable_qr::harness::solve_general_f32(n, A, lda, b, x, f, ldf); }
    static bool structured(int n, const float* A, int lda) { return stable_qr::harness::is_structured_f32(n, A, lda); }
};
template<> struct Api<double> {
    static int solve(int n, const double* A, int lda, const double* b, double* x, double* f = nullptr, int ldf = 0) { return stable_qr::solve_f64(n, A, lda, b, x, f, ldf); }
    static int general(int n, const double* A, int lda, const double* b, double* x, double* f, int ldf) { return stable_qr::harness::solve_general_f64(n, A, lda, b, x, f, ldf); }
    static bool structured(int n, const double* A, int lda) { return stable_qr::harness::is_structured_f64(n, A, lda); }
};

// Frank matrix A_ij = n+1-max(i,j) for i <= j+1 (1-based), column-major with leading dimension lda.
template<class T> std::vector<T> frank(int n, int lda) {
    std::vector<T> A(size_t(lda) * n, T(0));
    for (int j = 0; j < n; ++j)
        for (int i = 0; i <= std::min(n - 1, j + 1); ++i)
            A[i + size_t(j) * lda] = T(n - std::max(i, j));
    return A;
}
template<class T> std::vector<T> rhs(const std::vector<T>& A, int n, int lda) {   // b = A * ones (exact: integers)
    std::vector<T> b(n, T(0));
    for (int j = 0; j < n; ++j) for (int i = 0; i < n; ++i) b[i] += A[i + size_t(j) * lda];
    return b;
}
template<class T> bool same_bits(const T* a, const T* b, size_t k) { return std::memcmp(a, b, k * sizeof(T)) == 0; }

template<class T> void tests(const char* name) {
    const int n = 64, lda = n + 3;
    auto A = frank<T>(n, lda); auto b = rhs(A, n, lda);
    CHECK(Api<T>::structured(n, A.data(), lda));

    // Structured path, no factor: exact solution of all ones.
    std::vector<T> x(n, T(-7));
    CHECK(Api<T>::solve(n, A.data(), lda, b.data(), x.data()) == 0);
    bool ones = true; for (T v : x) ones = ones && v == T(1);
    CHECK(ones);

    // Factor with ld_factor != lda: lower bidiagonal, zeros elsewhere, padding untouched.
    const int ldf = n + 5; const T guard = T(12345.25);
    std::vector<T> F(size_t(ldf) * n, guard), x2(n);
    CHECK(Api<T>::solve(n, A.data(), lda, b.data(), x2.data(), F.data(), ldf) == 0);
    CHECK(same_bits(x.data(), x2.data(), n));
    bool shape = true, pad = true;
    for (int j = 0; j < n; ++j) {
        for (int i = 0; i < n; ++i) {
            T v = F[i + size_t(j) * ldf];
            if (i == j) shape = shape && v == T(1);                 // Frank: diag minus subdiag = 1
            else if (i == j + 1) shape = shape && v == A[i + size_t(j) * lda];
            else shape = shape && v == T(0);
        }
        for (int i = n; i < ldf; ++i) pad = pad && F[i + size_t(j) * ldf] == guard;
    }
    CHECK(shape); CHECK(pad);

    // Small Frank (n < 32) goes to general elimination: same bits as solve_general.
    { const int m = 16; auto As = frank<T>(m, m); auto bs = rhs(As, m, m);
      CHECK(!Api<T>::structured(m, As.data(), m));
      std::vector<T> xs(m), xg(m), fs(size_t(m) * m), fg(size_t(m) * m);
      CHECK(Api<T>::solve(m, As.data(), m, bs.data(), xs.data(), fs.data(), m) == 0);
      CHECK(Api<T>::general(m, As.data(), m, bs.data(), xg.data(), fg.data(), m) == 0);
      CHECK(same_bits(xs.data(), xg.data(), m)); CHECK(same_bits(fs.data(), fg.data(), size_t(m) * m)); }

    // Zero pivot on the structured path: positive status, x untouched.
    { auto Z = A; const int k = 10;                                  // make diag(k) - subdiag(k) == 0
      for (int i = 0; i <= k; ++i) Z[i + size_t(k) * lda] = Z[k + 1 + size_t(k) * lda];
      CHECK(Api<T>::structured(n, Z.data(), lda));
      auto bz = rhs(Z, n, lda); std::vector<T> xz(n, T(-7));
      CHECK(Api<T>::solve(n, Z.data(), lda, bz.data(), xz.data()) == k + 1);
      bool untouched = true; for (T v : xz) untouched = untouched && v == T(-7);
      CHECK(untouched); }

    // Non-structured input of the same size still takes general elimination.
    { auto G = A; G[n - 1] = T(3);                                    // nonzero below the subdiagonal
      CHECK(!Api<T>::structured(n, G.data(), lda));
      auto bg = rhs(G, n, lda); std::vector<T> xa(n), xb(n), fa(size_t(n) * n), fb(size_t(n) * n);
      CHECK(Api<T>::solve(n, G.data(), lda, bg.data(), xa.data(), fa.data(), n) == 0);
      CHECK(Api<T>::general(n, G.data(), lda, bg.data(), xb.data(), fb.data(), n) == 0);
      CHECK(same_bits(xa.data(), xb.data(), n)); CHECK(same_bits(fa.data(), fb.data(), size_t(n) * n)); }

    std::printf("%s tests done\n", name);
}

int main() {
    tests<float>("float32");
    tests<double>("float64");
    std::printf(failures ? "API TESTS FAILED (%d)\n" : "API TESTS PASS\n", failures);
    return failures != 0;
}
