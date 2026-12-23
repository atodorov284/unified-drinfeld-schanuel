module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Tactic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! The Carlitz local field at infinity with local parameter `u = θ⁻¹`. -/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

abbrev A (F : Type*) [Field F] := Polynomial F
abbrev k (F : Type*) [Field F] := RatFunc F
abbrev KInf (F : Type*) [Field F] := LaurentSeries F

def u : KInf F := HahnSeries.single 1 1
def theta : KInf F := (u : KInf F)⁻¹

abbrev w : Valuation (KInf F) (WithZero (Multiplicative ℤ)) := Valued.v

theorem w_u : w (u : KInf F) = exp (-1) :=
  LaurentSeries.valuation_single_zpow F 1

theorem w_theta : w (theta : KInf F) = exp 1 := by
  rw [theta, map_inv₀, w_u, ← exp_neg, neg_neg]

def polynomialMap : A F →ₐ[F] KInf F := aeval theta

theorem w_const {c : F} (hc : c ≠ 0) : w (algebraMap F (KInf F) c) = 1 := by
  have he : (algebraMap F (KInf F) c) = (HahnSeries.single 0 c : KInf F) :=
    LaurentSeries.algebraMap_apply F c
  rw [he, ← exp_zero]
  apply le_antisymm
  · have h := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F
        (D := 0) (f := HahnSeries.single 0 c)).2
    simpa using h (fun n hn => by simp [ne_of_lt hn])
  · by_contra! h
    have hs : (HahnSeries.single 0 c : KInf F) ≠ 0 := by
      intro hk
      have hz := congrArg (fun x : KInf F => x.coeff 0) hk
      exact hc (by simpa using hz)
    have hv : w (HahnSeries.single 0 c : KInf F) ≠ 0 := (_root_.map_ne_zero w).2 hs
    obtain ⟨j, hj⟩ : ∃ j : ℤ, w (HahnSeries.single 0 c : KInf F) = exp j :=
      ⟨_, (exp_log hv).symm⟩
    rw [hj, exp_lt_exp] at h
    have hz := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F
      (D := -j) (f := HahnSeries.single 0 c)).1 (by simp [hj]) 0 (by omega)
    exact hc (by simpa using hz)

theorem w_polynomial {P : A F} (hP : P ≠ 0) :
    w (polynomialMap P) = exp (P.natDegree : ℤ) := by
  have hm (i : ℕ) (hi : i ∈ P.support) :
      w (polynomialMap (monomial i (P.coeff i))) = exp (i : ℤ) := by
    simp [polynomialMap, aeval_monomial, w_const (mem_support_iff.mp hi),
      w_theta, ← exp_nsmul]
  conv_lhs => rw [P.as_sum_support]
  rw [map_sum, w.map_sum_eq_of_lt (natDegree_mem_support_of_ne_zero hP)]
  · exact hm _ (natDegree_mem_support_of_ne_zero hP)
  · intro i hi
    have his := Finset.mem_sdiff.mp hi
    rw [hm _ his.1, hm _ (natDegree_mem_support_of_ne_zero hP), exp_lt_exp]
    exact_mod_cast lt_of_le_of_ne (le_natDegree_of_mem_supp i his.1)
      (by simpa using his.2)

theorem polynomialMap_injective : Function.Injective (polynomialMap (F := F)) := by
  apply (injective_iff_map_eq_zero _).2
  intro P hP
  by_contra hn
  exact exp_ne_zero (by simpa only [hP, map_zero] using (w_polynomial hn).symm)

def fractionMap : k F →ₐ[F] KInf F :=
  RatFunc.liftAlgHom polynomialMap
    (by
      intro P hP
      exact mem_nonZeroDivisors_iff_ne_zero.mpr
        (map_ne_zero_iff polynomialMap polynomialMap_injective |>.2
          (mem_nonZeroDivisors_iff_ne_zero.mp hP)))

theorem theta_transcendental : Transcendental F (theta : KInf F) := by
  intro ⟨P, hn, hz⟩
  exact hn ((injective_iff_map_eq_zero polynomialMap).1 polynomialMap_injective P hz)

/-- Bounds on consecutive differences propagate to all later differences. -/
theorem w_sub_le_of_steps {a : ℕ → KInf F} {B : WithZero (Multiplicative ℤ)} {N : ℕ}
    (h : ∀ i ≥ N, w (a (i + 1) - a i) ≤ B) :
    ∀ m ≥ N, ∀ n ≥ m, w (a n - a m) ≤ B := by
  intro m hm n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [show a (n + 1) - a m = (a (n + 1) - a n) + (a n - a m) by abel]
    exact w.map_add_le (h n (hm.trans hmn)) ih

theorem cauchy_of_small_steps {a : ℕ → KInf F}
    (h : ∀ j : ℤ, ∀ᶠ i in atTop, w (a (i + 1) - a i) ≤ exp j) : CauchySeq a := by
  rw [cauchySeq_iff]
  intro V hV
  obtain ⟨r, -, hr⟩ :=
    (Valued.hasBasis_uniformity (KInf F) (WithZero (Multiplicative ℤ))).mem_iff.mp hV
  let b := embedding r.val
  have hb : b ≠ 0 := by
    intro hz
    simp [b] at hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (b.log - 1))
  refine ⟨N, fun k hk l hl => hr ?_⟩
  change w.restrict (a l - a k) < r.val
  rw [w.restrict_lt_iff_lt_embedding]
  change w (a l - a k) < b
  have hdiff : w (a l - a k) ≤ exp (b.log - 1) := by
    rcases le_total k l with hkl | hlk
    · exact w_sub_le_of_steps hN k hk l hkl
    · rw [w.map_sub_swap]
      exact w_sub_le_of_steps hN l hl k hlk
  apply hdiff.trans_lt
  rw [← exp_log hb, exp_lt_exp]
  simp

/-- A Laurent sequence whose valuation decays at least as fast as `u ^ n` tends to zero. -/
theorem tendsto_zero_of_w_le_neg_index {f : ℕ → KInf F}
    (hf : ∀ i, w (f i) ≤ exp (-(i : ℤ))) : Tendsto f atTop (𝓝 0) := by
  apply (Valued.hasBasis_nhds_zero (KInf F) (WithZero (Multiplicative ℤ))).tendsto_right_iff.mpr
  intro γ _
  let b := embedding γ.val
  have hb : b ≠ 0 := by
    intro hz
    simp [b] at hz
  filter_upwards [eventually_ge_atTop ((-b.log).toNat + 1)] with i hi
  change w.restrict (f i) < γ.val
  rw [w.restrict_lt_iff_lt_embedding]
  apply (hf i).trans_lt
  change exp (-(i : ℤ)) < b
  rw [← exp_log hb, exp_lt_exp]
  omega


end
end Carlitz
