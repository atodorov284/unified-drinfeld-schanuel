module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.HasseDeriv

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Hasse derivatives in `θ` on `K_∞ = F((1/θ))` (H1a–H1b)

The `s`-th Hasse hyperderivative `∂^{[s]}` with respect to `θ` is the coefficient of `t^s` under
the formal substitution `θ ↦ θ + t`. On `u = 1/θ` this is `u ↦ u(1 + ut)^{-1}`, so
`∂^{[s]}(∑ a_n u^n) = ∑ a_n binom(-n, s) u^{n+s}` (`hasseTheta`). On polynomials it is
`Polynomial.hasseDeriv` (`hasseTheta_polynomialMap`), and `∂^{[s]} θ^m = binom(m, s) θ^{m-s}`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

/-- The Hasse derivative `∂^{[s]}` in `θ` on `K_∞`. -/
def hasseTheta (s : ℕ) (x : KInf F) : KInf F where
  coeff k := (Ring.choose (-(k - s)) s : ℤ) • x.coeff (k - s)
  isPWO_support' := by
    refine (x.isPWO_support.image_of_monotone (f := fun n : ℤ => n + s)
      (fun a b h => by simp only; omega)).mono ?_
    intro k hk
    refine ⟨k - s, ?_, by simp⟩
    intro h0
    apply hk
    simp only [h0, smul_zero]

theorem hasseTheta_coeff (s : ℕ) (x : KInf F) (k : ℤ) :
    (hasseTheta s x).coeff k = (Ring.choose (-(k - s)) s : ℤ) • x.coeff (k - s) := rfl

theorem hasseTheta_add (s : ℕ) (x y : KInf F) :
    hasseTheta s (x + y) = hasseTheta s x + hasseTheta s y := by
  ext k
  simp only [hasseTheta_coeff, HahnSeries.coeff_add', Pi.add_apply, smul_add]

theorem hasseTheta_smul (s : ℕ) (c : F) (x : KInf F) :
    hasseTheta s (HahnSeries.C c * x) = HahnSeries.C c * hasseTheta s x := by
  ext k
  simp only [hasseTheta_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [mul_smul_comm]

/-- `∂^{[s]}` as an additive map. -/
def hasseThetaHom (s : ℕ) : KInf F →+ KInf F where
  toFun := hasseTheta s
  map_zero' := by ext k; simp [hasseTheta_coeff]
  map_add' := hasseTheta_add s

theorem hasseTheta_single (s : ℕ) (n : ℤ) (c : F) :
    hasseTheta s (HahnSeries.single n c : KInf F) =
      HahnSeries.single (n + s) ((Ring.choose (-n) s : ℤ) • c) := by
  ext k
  rw [hasseTheta_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases hk : k = n + s
  · subst hk; simp
  · have : k - s ≠ n := fun h => hk (by omega)
    simp [hk, this]

theorem theta_pow_eq_single (m : ℕ) : (theta : KInf F) ^ m = HahnSeries.single (-(m : ℤ)) 1 := by
  have hu : (u : KInf F) * HahnSeries.single (-1) 1 = 1 := by
    rw [u, HahnSeries.single_mul_single]; simp
  have hθ : (theta : KInf F) = HahnSeries.single (-1) 1 := by
    rw [theta]; exact inv_eq_of_mul_eq_one_right hu
  rw [hθ, HahnSeries.single_pow, one_pow]
  congr 1
  ring_nf

/-- **H1b**: `∂^{[s]} θ^m = binom(m, s) θ^{m-s}`, i.e. `∂^{[s]}` restricts to the Hasse derivative
of polynomials. -/
theorem hasseTheta_polynomialMap (s : ℕ) (P : A F) :
    hasseTheta s (polynomialMap P) = polynomialMap (hasseDeriv s P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hasseTheta_add, hp, hq, map_add, map_add]
  | monomial m c =>
    rw [hasseDeriv_monomial, polynomialMap, aeval_monomial, aeval_monomial, theta_pow_eq_single,
      theta_pow_eq_single, LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single, hasseTheta_single]
    simp only [zero_add, mul_one, neg_neg, Ring.choose_natCast]
    by_cases hms : s ≤ m
    · congr 1
      · push_cast [Nat.cast_sub hms]; ring_nf
      · rw [zsmul_eq_mul]; push_cast; ring_nf
    · have h0 : m.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]

/-! ### The Leibniz rule (H1d) -/

/-- Product coefficients over supersets of both supports. -/
theorem coeff_mul_superset {x y : KInf F} {Sx Sy : Set ℤ} (hSx : Sx.IsPWO) (hSy : Sy.IsPWO)
    (hx : x.support ⊆ Sx) (hy : y.support ⊆ Sy) (a : ℤ) :
    (x * y).coeff a = ∑ ij ∈ Finset.antidiagonal hSx hSy a, x.coeff ij.1 * y.coeff ij.2 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_subset (fun ij hij => ?_) (fun ij _ hij => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_antidiagonal.mpr ⟨hx h1, hy h2, h3⟩
  · by_cases h1 : x.coeff ij.1 = 0
    · rw [h1, zero_mul]
    · by_cases h2 : y.coeff ij.2 = 0
      · rw [h2, mul_zero]
      · exfalso
        apply hij
        exact Finset.mem_antidiagonal.mpr ⟨h1, h2, (Finset.mem_antidiagonal.mp ‹_›).2.2⟩

theorem isPWO_shift (x : KInf F) (a : ℕ) : ((fun n : ℤ => n + a) '' x.support).IsPWO :=
  x.isPWO_support.image_of_monotone (fun _ _ h => Int.add_le_add_right h _)

theorem support_hasseTheta_subset (a : ℕ) (x : KInf F) :
    (hasseTheta a x).support ⊆ (fun n : ℤ => n + a) '' x.support := by
  intro k hk
  refine ⟨k - a, ?_, by simp⟩
  intro h0
  apply hk
  rw [hasseTheta_coeff, h0, smul_zero]

/-- **H1d: the Leibniz rule** `∂^{[s]}(xy) = ∑_{a+b=s} ∂^{[a]}x ∂^{[b]}y`. -/
theorem hasseTheta_mul (s : ℕ) (x y : KInf F) :
    hasseTheta s (x * y) = ∑ a ∈ Finset.range (s + 1), hasseTheta a x * hasseTheta (s - a) y := by
  ext k
  rw [hasseTheta_coeff, HahnSeries.coeff_sum]
  -- each summand, reindexed to the antidiagonal of `x`, `y` at `k - s`
  have hterm : ∀ a ∈ Finset.range (s + 1), (hasseTheta a x * hasseTheta (s - a) y).coeff k =
      ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (k - s),
        ((Ring.choose (-ij.1) a * Ring.choose (-ij.2) (s - a) : ℤ) : F) *
          (x.coeff ij.1 * y.coeff ij.2) := by
    intro a ha
    have has : a ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [coeff_mul_superset (isPWO_shift x a) (isPWO_shift y (s - a))
      (support_hasseTheta_subset a x) (support_hasseTheta_subset (s - a) y)]
    refine Finset.sum_nbij' (fun ij => (ij.1 - a, ij.2 - (s - a : ℕ)))
      (fun ij => (ij.1 + a, ij.2 + (s - a : ℕ))) ?_ ?_ ?_ ?_ ?_
    · intro ij hij
      obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, h3⟩ := Finset.mem_antidiagonal.mp hij
      simp only at hi' hj'
      refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, ?_⟩
      · rw [← hi']; simpa using hi
      · rw [← hj']; simpa using hj
      · push_cast [Nat.cast_sub has] at h3 ⊢
        omega
    · intro ij hij
      obtain ⟨hi, hj, h3⟩ := Finset.mem_antidiagonal.mp hij
      refine Finset.mem_antidiagonal.mpr ⟨⟨ij.1, hi, rfl⟩, ⟨ij.2, hj, rfl⟩, ?_⟩
      push_cast [Nat.cast_sub has] at h3 ⊢
      omega
    · intro ij _; simp
    · intro ij _; simp
    · intro ij _
      simp only [hasseTheta_coeff, zsmul_eq_mul]
      push_cast
      ring_nf
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [zsmul_eq_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have h3 := (Finset.mem_antidiagonal.mp hij).2.2
  rw [← Finset.sum_mul]
  congr 1
  have hv := Ring.add_choose_eq (R := ℤ) s (Commute.all (-ij.1) (-ij.2))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hk : -(k - (s : ℤ)) = -ij.1 + -ij.2 := by omega
  rw [hk, hv]
  push_cast
  rfl

/-! ### The generating map `x ↦ ∑_s ∂^{[s]} x t^s` (H5a) -/

theorem hasseTheta_one (s : ℕ) : hasseTheta s (1 : KInf F) = if s = 0 then 1 else 0 := by
  rw [← HahnSeries.single_zero_one, hasseTheta_single]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have : Ring.choose (0 : ℤ) s = 0 := by
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      exact Ring.choose_zero_succ ℤ s'
    simp [this, hs.ne']

/-- The Hasse generating map `Φ(x) = ∑_s ∂^{[s]} x t^s`, a ring hom. -/
def hasseSeries : KInf F →+* PowerSeries (KInf F) where
  toFun x := PowerSeries.mk fun s => hasseTheta s x
  map_one' := by
    refine PowerSeries.ext fun s => ?_
    rw [PowerSeries.coeff_mk, hasseTheta_one, PowerSeries.coeff_one]
  map_mul' x y := by
    refine PowerSeries.ext fun s => ?_
    rw [PowerSeries.coeff_mk, hasseTheta_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro a _
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    refine PowerSeries.ext fun s => ?_
    rw [PowerSeries.coeff_mk, map_zero]
    exact (hasseThetaHom (F := F) s).map_zero
  map_add' x y := by
    refine PowerSeries.ext fun s => ?_
    simp only [PowerSeries.coeff_mk, map_add, hasseTheta_add]

theorem coeff_hasseSeries (s : ℕ) (x : KInf F) :
    PowerSeries.coeff s (hasseSeries x) = hasseTheta s x := by
  simp [hasseSeries]

/-- `Φ(θ) = θ + t`. -/
theorem hasseSeries_theta :
    hasseSeries (theta : KInf F) = PowerSeries.C theta + PowerSeries.X := by
  have hθ : (theta : KInf F) = polynomialMap (X : A F) := by simp [polynomialMap]
  refine PowerSeries.ext fun s => ?_
  rw [coeff_hasseSeries, hθ, hasseTheta_polynomialMap, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_X]
  rcases s with _ | _ | s
  · simp [hasseDeriv_zero]
  · simp [hasseDeriv_one]
  · rw [← monomial_one_one_eq_X, hasseDeriv_monomial,
      Nat.choose_eq_zero_of_lt (by omega : 1 < s + 1 + 1)]
    simp

end

end Carlitz
