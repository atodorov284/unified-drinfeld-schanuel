module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! Convergence of the normalized reciprocal Carlitz period product. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

variable [Fintype F]

/-- The first n factors of the normalized reciprocal period product. -/
def Hpartial (n : ℕ) : KInf F :=
  ∏ i ∈ Finset.range n, (1 - u ^ (q F ^ (i + 1) - 1))

theorem w_period_power (i : ℕ) :
    w ((u : KInf F) ^ (q F ^ (i + 1) - 1)) = exp (-((q F ^ (i + 1) - 1 : ℕ) : ℤ)) := by
  rw [map_pow, w_u, ← exp_nsmul]
  simp

theorem index_le_period_exponent (i : ℕ) : i + 1 ≤ q F ^ (i + 1) - 1 := by
  have hq : 1 < q F := Fintype.one_lt_card
  induction i with
  | zero =>
    simp only [zero_add, pow_one]
    omega
  | succ i ih =>
    have h := Nat.mul_le_mul_left (q F ^ (i + 1)) (show 2 ≤ q F from hq)
    rw [pow_succ]
    omega

theorem w_Hpartial (n : ℕ) : w (Hpartial (F := F) n) = 1 := by
  induction n with
  | zero => simp [Hpartial]
  | succ n ih =>
    rw [Hpartial, Finset.prod_range_succ, ← Hpartial, map_mul, ih, one_mul]
    calc
      _ = w (1 : KInf F) := by
        apply w.map_sub_eq_of_lt_left
        rw [w_period_power, map_one, ← exp_zero, exp_lt_exp]
        have := index_le_period_exponent (F := F) n
        omega
      _ = 1 := map_one w

theorem w_Hpartial_step (i : ℕ) :
    w (Hpartial (F := F) (i + 1) - Hpartial i) =
      exp (-((q F ^ (i + 1) - 1 : ℕ) : ℤ)) := by
  rw [Hpartial, Finset.prod_range_succ, ← Hpartial, mul_sub, mul_one, sub_sub_cancel_left,
    w.map_neg, map_mul, w_Hpartial, one_mul, w_period_power]

theorem Hpartial_cauchy : CauchySeq (Hpartial (F := F)) := by
  apply cauchy_of_small_steps
  intro j
  filter_upwards [eventually_ge_atTop ((-j).toNat)] with i hi
  rw [w_Hpartial_step, exp_le_exp]
  have := index_le_period_exponent (F := F) i
  omega

/-- The normalized reciprocal period H. -/
def H : KInf F := (cauchySeq_tendsto_of_complete (Hpartial_cauchy (F := F))).choose

theorem tendsto_Hpartial : Tendsto (Hpartial (F := F)) atTop (𝓝 H) :=
  (cauchySeq_tendsto_of_complete Hpartial_cauchy).choose_spec

end
end Carlitz
