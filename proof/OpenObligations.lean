import ScalarProof
import PreparationGeometry
import GateFacts
import HaarStructure
import RoundingSpecification
import GeneralForward

/-!
Obligation ledger: the original propositions below are unchanged.
The arithmetic and terminal-diagonal obligations now have checked witnesses.
Both general-only matrix endpoints now have checked witnesses below.
Neither ConcreteSolver nor ScalarProof imports this file; no obligation is an
assumption supplied to either program. The original proposition definitions are retained; their witnesses import the
concrete execution proof. Auditing a proposition alone would not establish it.
-/
namespace StableQRReconstruction.OpenObligations

def nearestGridPoint : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ x v : ℝ, BinaryGridWord p v →
    |binaryRN p x - x| ≤ |v - x|

def monotoneRounding : Prop :=
  ∀ (p : ℕ), 2 ≤ p → Monotone (binaryRN p)

def sterbenz : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ x y : ℝ,
    BinaryGridWord p x → BinaryGridWord p y →
    |x - y| ≤ min |x| |y| → BinaryGridWord p (x - y)

def fastSumExact : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ a b : ℝ,
    BinaryGridWord p a → BinaryGridWord p b → (fastSum p a b).value = a + b

def productExact : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ a b : ℝ,
    BinaryGridWord p a → BinaryGridWord p b → (product p a b).value = a * b

def correctedQuotientResidual : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ a z : WordPair,
    PairWords p a → PairWords p z →
    SmallLow (binaryUnitRoundoff p) a → SmallLow (binaryUnitRoundoff p) z →
    a.high ≠ 0 → binaryUnitRoundoff p ≤ 1 / 512 →
    |correctedQuotient p a z * a.value - z.value| ≤
      (binaryUnitRoundoff p + 13 * binaryUnitRoundoff p ^ 2) * |z.value|

def terminalDiagonalSmallLow : Prop :=
  ∀ (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)), D.u ≤ 1 / 12 →
    ∀ i, SmallLow D.u
      ⟨(terminalState D k π).high i i, (terminalState D k π).diagonalLow i⟩

def generalAllOrder : Prop :=
  general_all_order_coefficient_four_statement concreteProgram

def generalLargeOrder : Prop :=
  general_coefficient_four_statement concreteProgram


theorem nearestGridPoint_proved : nearestGridPoint := by
  intro p hp x v hv
  exact binaryRN_nearest (by omega) x v hv

theorem monotoneRounding_proved : monotoneRounding := by
  intro p hp
  exact binaryRN_monotone (by omega)

theorem sterbenz_proved : sterbenz := by
  intro p _hp x y hx hy hxy
  exact binary_sterbenz hx hy hxy

theorem fastSumExact_proved : fastSumExact := by
  intro p hp a b ha hb
  exact fastSum_exact (by omega) ha hb

theorem productExact_proved : productExact := by
  intro p hp a b ha hb
  exact product_exact hp ha hb

theorem correctedQuotientResidual_proved : correctedQuotientResidual := by
  intro p _hp a z _haw _hzw ha hz hah hu
  exact correctedQuotient_residual ha hz hah hu

theorem terminalDiagonalSmallLow_proved : terminalDiagonalSmallLow := by
  intro D k π _hu i
  exact terminal_diagonal_smallLow D k π i


theorem generalAllOrder_proved : generalAllOrder := general_all_order_coefficient_four

theorem generalLargeOrder_proved : generalLargeOrder := general_coefficient_four

end StableQRReconstruction.OpenObligations
