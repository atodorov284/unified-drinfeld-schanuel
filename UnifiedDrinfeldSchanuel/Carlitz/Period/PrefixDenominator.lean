module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.Product
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Denominators of aligned period prefixes

Note 15, §5 writes each factor as `[i + 1] / θ ^ (q ^ (i + 1))`.
After raising the prefix to `q ^ r`, the denominator exponents add to a
geometric sum. Multiplying by the remaining power of `θ` gives a denominator
common to all offsets `r ≤ m`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

private theorem fractionMap_polynomial (P : A F) :
    fractionMap (algebraMap (A F) (k F) P) = polynomialMap P := by
  unfold fractionMap
  simpa only [map_one, div_one] using
    (RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P 1)

private theorem fractionMap_X_inv : fractionMap ((RatFunc.X : k F)⁻¹) = u := by
  rw [map_inv₀, ← RatFunc.algebraMap_X, fractionMap_polynomial]
  simp [polynomialMap, theta]

variable [Fintype F]

/-- The rational-function prefix whose image is `Hpartial n`. -/
def periodPrefix (n : ℕ) : k F :=
  ∏ i ∈ Finset.range n, (1 - (RatFunc.X : k F)⁻¹ ^ (q F ^ (i + 1) - 1))

/-- The exponent in the bracket-product denominator of the aligned prefix.
This representation can have a common power of `X` in numerator and denominator. -/
def periodPrefixDenomExponent (F : Type*) [Field F] [Fintype F] (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, q F ^ (i + 1) * q F ^ r

/-- The bracket product in the numerator of the aligned prefix. -/
def periodPrefixNumerator (F : Type*) [Field F] [Fintype F] (n r : ℕ) : A F :=
  ∏ i ∈ Finset.range n, bracket F (i + 1) ^ (q F ^ r)

@[simp] theorem fractionMap_periodPrefix (n : ℕ) :
    fractionMap (periodPrefix (F := F) n) = Hpartial n := by
  simp only [periodPrefix, Hpartial, map_prod, map_sub, map_one, map_pow, fractionMap_X_inv]

private theorem periodFactor_eq_bracket_div (i : ℕ) :
    1 - (RatFunc.X : k F)⁻¹ ^ (q F ^ (i + 1) - 1) =
      algebraMap (A F) (k F) (bracket F (i + 1)) / RatFunc.X ^ (q F ^ (i + 1)) := by
  have hx : (RatFunc.X : k F) ≠ 0 := RatFunc.X_ne_zero
  have hi : 1 ≤ q F ^ (i + 1) := by
    have := index_le_period_exponent (F := F) i
    omega
  rw [inv_pow_sub₀ hx hi, pow_one]
  rw [bracket, map_sub, map_pow, RatFunc.algebraMap_X, sub_div,
    div_self (pow_ne_zero _ hx), div_eq_mul_inv, mul_comm]

/-- Exact bracket-product formula in the rational function field. -/
theorem periodPrefix_pow_eq_div (n r : ℕ) :
    periodPrefix (F := F) n ^ (q F ^ r) =
      algebraMap (A F) (k F) (periodPrefixNumerator F n r) /
        RatFunc.X ^ periodPrefixDenomExponent F n r := by
  rw [periodPrefix, ← Finset.prod_pow]
  simp_rw [periodFactor_eq_bracket_div, div_pow, ← pow_mul]
  rw [Finset.prod_div_distrib]
  simp only [periodPrefixNumerator, map_prod, map_pow, periodPrefixDenomExponent,
    Finset.prod_pow_eq_pow_sum]

/-- Geometric-sum identity before division by `q - 1`. -/
private theorem periodPrefixDenomExponent_mul (n r : ℕ) :
    periodPrefixDenomExponent F n r * (q F - 1) =
      q F ^ (n + r + 1) - q F ^ (r + 1) := by
  have hq : 1 ≤ q F := (Fintype.one_lt_card : 1 < Fintype.card F).le
  calc
    _ = ((∑ i ∈ Finset.range n, q F ^ i) * (q F - 1)) * q F ^ (r + 1) := by
      simp only [periodPrefixDenomExponent, Finset.sum_mul, pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [geom_sum_mul_of_one_le hq, Nat.sub_mul, one_mul, ← pow_add, Nat.add_assoc]

/-- The exponent in the exact formula of Note 15, §5. -/
theorem periodPrefixDenomExponent_eq (m r : ℕ) (hr : r ≤ m) :
    periodPrefixDenomExponent F (m - r) r =
      (q F ^ (m + 1) - q F ^ (r + 1)) / (q F - 1) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have h := periodPrefixDenomExponent_mul (F := F) (m - r) r
  rw [Nat.sub_add_cancel hr] at h
  rw [← h, Nat.mul_comm, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hq)]

theorem periodPrefixDenomExponent_le (m r : ℕ) (hr : r ≤ m) :
    periodPrefixDenomExponent F (m - r) r ≤ q F ^ (m + 1) := by
  rw [periodPrefixDenomExponent_eq m r hr]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

/-- The displayed bracket-product denominator divides the common denominator. -/
theorem periodPrefixDenominator_dvd (m r : ℕ) (hr : r ≤ m) :
    (Polynomial.X : A F) ^ periodPrefixDenomExponent F (m - r) r ∣
      Polynomial.X ^ (q F ^ (m + 1)) :=
  pow_dvd_pow _ (periodPrefixDenomExponent_le m r hr)

/-- Numerator after putting every aligned prefix over `X ^ (q ^ (m + 1))`. -/
def periodPrefixCommonNumerator (F : Type*) [Field F] [Fintype F] (m r : ℕ) : A F :=
  periodPrefixNumerator F (m - r) r *
    Polynomial.X ^ (q F ^ (m + 1) - periodPrefixDenomExponent F (m - r) r)

theorem periodPrefix_pow_eq_common (m r : ℕ) (hr : r ≤ m) :
    periodPrefix (F := F) (m - r) ^ (q F ^ r) =
      algebraMap (A F) (k F) (periodPrefixCommonNumerator F m r) /
        RatFunc.X ^ (q F ^ (m + 1)) := by
  rw [periodPrefix_pow_eq_div, periodPrefixCommonNumerator, map_mul, map_pow,
    RatFunc.algebraMap_X]
  have h := periodPrefixDenomExponent_le (F := F) m r hr
  conv_rhs =>
    arg 2
    rw [← Nat.add_sub_of_le h, pow_add]
  have hx : (RatFunc.X : k F) ≠ 0 := RatFunc.X_ne_zero
  exact (mul_div_mul_right _ _ (pow_ne_zero _ hx)).symm

/-- The common-denominator fraction maps to the actual Laurent prefix power. -/
theorem fractionMap_periodPrefix_common (m r : ℕ) (hr : r ≤ m) :
    fractionMap (algebraMap (A F) (k F) (periodPrefixCommonNumerator F m r) /
      RatFunc.X ^ (q F ^ (m + 1))) = (Hpartial (F := F) (m - r)) ^ (q F ^ r) := by
  rw [← periodPrefix_pow_eq_common m r hr, map_pow, fractionMap_periodPrefix]

end
end Carlitz
