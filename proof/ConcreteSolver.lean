import GeneralTarget
import BinaryRounding

/-!
The solver of Algorithm 1 as a formal program on real-valued words.
All RN and FMA nodes below have the parenthesization of the arithmetic routines of
Section 2.3 and of Algorithm 1.
Exact arithmetic outside those nodes only specifies their real targets, exact
signs, preparation, dyadic encodings, and mathematical observations.

These definitions use total real division, which does not by itself make a
divisor nonzero. `completed` asserts the terminal divisor facts; the main
theorems prove them (`MatrixCompletion.lean`).
No inverse, conditioning quantity, stability contract, or exact-solver fallback
occurs in the numerical definitions.
-/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

structure WordPair where
  high : ℝ
  low : ℝ

def WordPair.value (v : WordPair) : ℝ := v.high + v.low
def WordPair.neg (v : WordPair) : WordPair := ⟨-v.high, -v.low⟩
def WordPair.scale (k : ℤ) (v : WordPair) : WordPair :=
  ⟨(2 : ℝ) ^ k * v.high, (2 : ℝ) ^ k * v.low⟩
def SmallLow (u : ℝ) (v : WordPair) : Prop := |v.low| ≤ u * |v.value|
def PairWords (p : ℕ) (v : WordPair) : Prop :=
  BinaryGridWord p v.high ∧ BinaryGridWord p v.low

def wordAdd (p : ℕ) (a b : ℝ) : ℝ := binaryRN p (a + b)
def wordSub (p : ℕ) (a b : ℝ) : ℝ := binaryRN p (a - b)
def wordMul (p : ℕ) (a b : ℝ) : ℝ := binaryRN p (a * b)
def wordDiv (p : ℕ) (a b : ℝ) : ℝ := binaryRN p (a / b)
def wordFMA (p : ℕ) (a b c : ℝ) : ℝ := binaryRN p (a * b + c)

def fastSum (p : ℕ) (a b : ℝ) : WordPair :=
  let s := wordAdd p a b
  let first := decide (|a| ≥ |b|)
  let big := if first then a else b
  let small := if first then b else a
  ⟨s, wordSub p small (wordSub p s big)⟩

def product (p : ℕ) (α w : ℝ) : WordPair :=
  let h := wordMul p α w
  ⟨h, wordFMA p α w (-h)⟩

def deferredCorrect (p : ℕ) (α : ℝ) (w v : WordPair) : WordPair :=
  let prod := product p α w.high
  let sum := fastSum p v.high prod.high
  let tail := wordFMA p α w.low v.low
  let correction := wordAdd p (wordAdd p prod.low sum.low) tail
  ⟨sum.high, correction⟩

def correct (p : ℕ) (α : ℝ) (w v : WordPair) : WordPair :=
  let loose := deferredCorrect p α w v
  fastSum p loose.high loose.low

def addProduct (p : ℕ) (α a : ℝ) (v : WordPair) : WordPair :=
  let prod := product p α a
  let sum := fastSum p v.high prod.high
  let correction := wordAdd p (wordAdd p prod.low sum.low) v.low
  fastSum p sum.high correction

/-- Denominator first; two divisions, two FMAs, two additions. -/
def correctedQuotient (p : ℕ) (a z : WordPair) : ℝ :=
  let q₀ := wordDiv p z.high a.high
  let residual := wordFMA p (-q₀) a.high z.high
  let tail := wordFMA p (-q₀) a.low z.low
  let s := wordAdd p residual tail
  let dq := wordDiv p s a.high
  wordAdd p q₀ dq

inductive GateForm where
  | identity | ordinary | exchanged
  deriving DecidableEq

structure GateRecord where
  form : GateForm
  alpha : ℝ
  beta : ℝ
  topShift : ℤ
  bottomShift : ℤ
  topWeight : ℝ
  bottomWeight : ℝ
  pivot : WordPair

/-- General formal policies return the row shift, not the weight shift.
This is exact reencoding: the weight receives twice the row exponent
(power-of-two row rescaling, Remark `rem:solver-options`). -/
def maintainWeight (policy : ℝ → ℤ) (f : ℝ) : ℝ × ℤ :=
  let k := policy f
  ((2 : ℝ) ^ (2 * k) * f, k)

/-- The native thresholds expressed as a formal policy on real weights.
Use B=62 for binary32 and B=510 for binary64. No finite-IEEE claim. -/
def thresholdPolicy (B : ℕ) (f : ℝ) : ℤ :=
  if f > (2 : ℝ) ^ B then
    if f ≤ (2 : ℝ) ^ (2 * B) then -(B : ℤ) / 2 else -(B : ℤ)
  else 0

def generate (p : ℕ) (ct cb : ℝ → ℤ) (a ell z f g : ℝ) : GateRecord :=
  if z = 0 then ⟨.identity, 0, 0, 0, 0, f, g, ⟨a, ell⟩⟩
  else
    let ordinary := decide (a ≠ 0 ∧ |a| ≥ |z|)
    let β := if ordinary then correctedQuotient p ⟨a, ell⟩ ⟨z, 0⟩
      else correctedQuotient p ⟨z, 0⟩ ⟨a, ell⟩
    let ρ := if ordinary then wordDiv p f g else wordDiv p g f
    let α := wordMul p ρ β
    let h := wordFMA p α β 1
    let fnew := wordMul p (if ordinary then f else g) h
    let gnew := wordMul p (if ordinary then g else f) h
    let pivot := if ordinary then correct p α ⟨z, 0⟩ ⟨a, ell⟩
      else correct p α ⟨a, ell⟩ ⟨z, 0⟩
    let top := maintainWeight ct fnew
    let bottom := maintainWeight cb gnew
    ⟨if ordinary then .ordinary else .exchanged, α, β, top.2, bottom.2,
      top.1, bottom.1, pivot⟩

structure SolverState (n : ℕ) where
  high : Mat n
  diagonalLow : Vec n
  rhs : Fin n → WordPair
  weight : Vec n

/-- Exact preparation for the arbitrary k and permutation in the theorem. -/
def prepare (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : SolverState D.n where
  high := fun i j => (2 : ℝ) ^ k * D.A i (π j)
  diagonalLow := fun _ => 0
  rhs := fun i => ⟨(2 : ℝ) ^ k * D.b i, 0⟩
  weight := fun _ => 1

/-- Native activation predicates on the original matrix. The formal Input is
more general: any prefixEnabled satisfying prefix_order (n ≥ 32) is allowed. -/
def isUpper {n : ℕ} (A : Mat n) : Prop := ∀ i j, j < i → A i j = 0
def nativeHaarEnabled {n : ℕ} (A : Mat n) : Bool :=
  decide (32 ≤ n ∧ ¬isUpper A ∧ ∀ i j, j.val + n / 4 < i.val → A i j = 0)

/-- Complete blocks only, in increasing root order. -/
def haarPairs (n t : ℕ) : List (Fin n × Fin n) :=
  let s := 2 ^ t
  (List.finRange n).filterMap fun i =>
    if i.val % (2 * s) = 0 ∧ i.val + 2 * s ≤ n then
      if hk : i.val + s < n then some (i, ⟨i.val + s, hk⟩) else none
    else none

def haarTrace (n : ℕ) : List (Fin n × Fin n) :=
  (List.range (Nat.log2 n)).flatMap (haarPairs n)

def haarMatrixGate {n : ℕ} (p first last : ℕ) (s : SolverState n)
    (ij : Fin n × Fin n) : SolverState n :=
  let i := ij.1
  let k := ij.2
  { s with high := fun r j =>
      if first ≤ j.val ∧ j.val < last then
        if r = i then wordAdd p (s.high i j) (s.high k j)
        else if r = k then wordSub p (s.high i j) (s.high k j)
        else s.high r j
      else s.high r j }

def haarRhsGate {n : ℕ} (p : ℕ) (s : SolverState n)
    (ij : Fin n × Fin n) : SolverState n :=
  let i := ij.1
  let k := ij.2
  let a := s.rhs i
  let b := s.rhs k
  let weight := wordMul p 2 (s.weight i)
  { s with
    rhs := fun r => if r = i then correct p 1 b a
      else if r = k then correct p (-1) b a else s.rhs r
    weight := fun r => if r = i ∨ r = k then weight else s.weight r }

/-- Haar preprocessing (Algorithm `alg:haar`): finish every stride in a tile
before starting the next tile,
then perform the independent RHS/weight pass. -/
def haarPrefix {n : ℕ} (p : ℕ) (s : SolverState n) : SolverState n :=
  let trace := haarTrace n
  let matrix := (List.range ((n + 15) / 16)).foldl (fun state tile =>
    trace.foldl (haarMatrixGate p (16 * tile) (min n (16 * tile + 16))) state) s
  trace.foldl (haarRhsGate p) matrix

def diagonalUpdate (p : ℕ) (r : GateRecord) (v wh wl : ℝ) : ℝ × WordPair :=
  if r.form = .ordinary then
    ((correct p r.alpha ⟨wh, wl⟩ ⟨v, 0⟩).high,
      correct p (-r.beta) ⟨v, 0⟩ ⟨wh, wl⟩)
  else
    ((correct p r.alpha ⟨v, 0⟩ ⟨wh, wl⟩).high,
      correct p r.beta ⟨wh, wl⟩ ⟨-v, 0⟩)

/-- A serial gate. `diagonalLow j` is the private running ell, written after
each gate; no other row reads this field during stage j. All operands use s. -/
def eliminateGate {n : ℕ} (p : ℕ) (ct cb : ℝ → ℤ) (s : SolverState n)
    (ji : Fin n × Fin n) : SolverState n :=
  let j := ji.1
  let i := ji.2
  let r := generate p ct cb (s.high j j) (s.diagonalLow j) (s.high i j)
    (s.weight j) (s.weight i)
  if r.form = .identity then s
  else
    let diag := diagonalUpdate p r (s.high j i) (s.high i i) (s.diagonalLow i)
    let topRhs := if r.form = .ordinary then deferredCorrect p r.alpha (s.rhs i) (s.rhs j)
      else deferredCorrect p r.alpha (s.rhs j) (s.rhs i)
    let bottomRhs := if r.form = .ordinary then deferredCorrect p (-r.beta) (s.rhs j) (s.rhs i)
      else deferredCorrect p r.beta (s.rhs i) (s.rhs j).neg
    let high := fun row col =>
      if row = j then
        if col < j then s.high row col
        else (2 : ℝ) ^ r.topShift *
          (if col = j then r.pivot.high else if col = i then diag.1 else
            if r.form = .ordinary then wordFMA p r.alpha (s.high i col) (s.high j col)
            else wordFMA p r.alpha (s.high j col) (s.high i col))
      else if row = i then
        if col < j then s.high row col else if col = j then 0
        else (2 : ℝ) ^ r.bottomShift *
          (if col = i then diag.2.high else
            if r.form = .ordinary then wordFMA p (-r.beta) (s.high j col) (s.high i col)
            else wordFMA p r.beta (s.high i col) (-s.high j col))
      else s.high row col
    { high := high
      diagonalLow := fun row => if row = j then (2 : ℝ) ^ r.topShift * r.pivot.low
        else if row = i then (2 : ℝ) ^ r.bottomShift * diag.2.low else s.diagonalLow row
      rhs := fun row => if row = j then topRhs.scale r.topShift
        else if row = i then bottomRhs.scale r.bottomShift else s.rhs row
      weight := fun row => if row = j then r.topWeight
        else if row = i then r.bottomWeight else s.weight row }

def eliminationTrace (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun j =>
    ((List.finRange n).filter fun i => j < i).map fun i => (j, i)

def terminalState (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) : SolverState D.n :=
  let s := prepare D k π
  let prefixed := if D.prefixEnabled then haarPrefix (D.q + 2) s else s
  (eliminationTrace D.n).foldl (eliminateGate (D.q + 2) D.ct D.cb) prefixed

/-- Upper projection of the terminal high matrix. Triangularity of the reached high matrix
is a separate proof obligation; completion cannot be obtained from projection. -/
def highR {n : ℕ} (s : SolverState n) : Mat n :=
  fun i j => if i ≤ j then s.high i j else 0
def virtualR {n : ℕ} (s : SolverState n) : Mat n :=
  fun i j => highR s i j + if i = j then s.diagonalLow i else 0

def terminalCompleted {n : ℕ} (s : SolverState n) : Prop :=
  ∀ i, virtualR s i i ≠ 0 ∧ s.high i i ≠ 0

structure SubstitutionState (n : ℕ) where
  rhs : Fin n → WordPair
  solution : Vec n

def substitutionStep {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero)
    (v : SubstitutionState n) (j : Fin n) : SubstitutionState n :=
  let y := correctedQuotient p ⟨s.high j j, s.diagonalLow j⟩ (v.rhs j)
  { solution := Function.update v.solution j y
    rhs := fun i => if i < j then
      if σ i.val j.val = true ∧ s.high i j = 0 then v.rhs i
      else addProduct p (-y) (s.high i j) (v.rhs i)
      else v.rhs i }

def triangularSolve {n : ℕ} (p : ℕ) (s : SolverState n) (σ : SkipZero) : Vec n :=
  let initial : SubstitutionState n :=
    ⟨fun i => fastSum p (s.rhs i).high (s.rhs i).low, fun _ => 0⟩
  ((List.finRange n).reverse.foldl (substitutionStep p s σ) initial).solution

def generalSolution (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) : Vec D.n :=
  let s := terminalState D k π
  let y := triangularSolve (D.q + 2) s σ
  fun i => y (π.symm i)

/-- The separate literal scalar path, including normalization and rounded sum.
Skip policy has no strict-upper coefficient to control in dimension one. -/
def scalarSolve (p : ℕ) (a b : ℝ) (_σ : SkipZero) : ℝ :=
  let c := fastSum p b 0
  wordDiv p (wordAdd p c.high c.low) a

def concreteGeneralProgram : GeneralProgram where
  completed := fun D k π _ => terminalCompleted (terminalState D k π)
  solution := fun D k π σ _ => generalSolution D k π σ
  scalarSolution := scalarSolve

/-- Compatibility embedding only. The true Boolean branch has no combined
solver interpretation. All matrix theorems in this development use false. -/
def concreteProgram : Program := concreteGeneralProgram.toLegacy

theorem concrete_general_all_order_iff :
    generalAllOrderStatement concreteGeneralProgram ↔
      general_all_order_coefficient_four_statement concreteProgram := Iff.rfl

theorem concrete_general_large_order_iff :
    generalLargeOrderStatement concreteGeneralProgram ↔
      general_coefficient_four_statement concreteProgram := Iff.rfl

theorem solution_domain_proof_independent (D : Input) (k : ℤ)
    (π : Equiv.Perm (Fin D.n)) (σ : SkipZero) (h₁ h₂ : D.u ≤ 1 / 12) :
    concreteGeneralProgram.solution D k π σ h₁ =
      concreteGeneralProgram.solution D k π σ h₂ := rfl

end
end StableQRReconstruction
