module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! Convergence of the factorial definition of the Carlitz exponential at one. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

variable [Fintype F]

def expTerm (h : ℕ) : KInf F := (polynomialMap (D (Fq := F) h))⁻¹

theorem w_expTerm (h : ℕ) : w (expTerm (F := F) h) = exp (-(h * q F ^ h : ℕ) : ℤ) := by
  rw [expTerm, map_inv₀, w_polynomial (D_ne_zero Fintype.one_lt_card h), D_natDegree, exp_neg]

/-- Partial sums with the first n factorial terms. -/
def E (n : ℕ) : KInf F := ∑ h ∈ Finset.range n, expTerm h

theorem E_cauchy : CauchySeq (E (F := F)) := by
  apply cauchy_of_small_steps
  intro j
  filter_upwards [eventually_ge_atTop ((-j).toNat)] with i hi
  rw [E, Finset.sum_range_succ, ← E, add_sub_cancel_left, w_expTerm]
  apply exp_le_exp.mpr
  have hq : 1 < q F := Fintype.one_lt_card
  have hp : 1 ≤ q F ^ i := Nat.one_le_pow i _ (Nat.zero_lt_of_lt hq)
  have hmul : i ≤ i * q F ^ i := by simpa using Nat.mul_le_mul_left i hp
  omega

/-- The Carlitz exponential at 1, defined by the convergent factorial sums. -/
def expOne : KInf F := (cauchySeq_tendsto_of_complete (E_cauchy (F := F))).choose

theorem tendsto_E : Tendsto (E (F := F)) atTop (𝓝 expOne) :=
  (cauchySeq_tendsto_of_complete E_cauchy).choose_spec

end
end Carlitz
