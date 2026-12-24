module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Polynomial.Basis
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTranscendence

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Independence of the period rows and target row

Independence of the positive-degree terms over the rational function field
takes the cancellation problem back to one coefficient per period power.
The target row is outside the smaller span whenever one coefficient is
outside the span of the allowed low-degree coefficients.
-/

namespace Carlitz

variable {F K V ι κ : Type*} [Field F] [Field K]
variable [AddCommGroup V] [Algebra F K] [Module K V] [Module F V] [IsScalarTower F K V]
variable [Fintype ι] [Fintype κ]

private theorem regroup_periodRows (u : ι → V) (v : κ → K) (c : ι × κ → F) :
    (∑ p : ι × κ, c p • (v p.2 • u p.1)) =
      ∑ i : ι, (∑ j : κ, c (i, j) • v j) • u i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hs (s : Finset κ) : (∑ j ∈ s, c (i, j) • (v j • u i)) =
      (∑ j ∈ s, c (i, j) • v j) • u i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, add_smul, smul_assoc]
  exact hs Finset.univ

/-- A linearly independent coefficient family can be applied to every
member of a family independent over the larger field. -/
theorem linearIndependent_periodRows (u : ι → V) (v : κ → K)
    (hu : LinearIndependent K u) (hv : LinearIndependent F v) :
    LinearIndependent F (fun p : ι × κ => v p.2 • u p.1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [regroup_periodRows] at hc
  have hh := Fintype.linearIndependent_iff.mp hu _ hc
  rintro ⟨i, j⟩
  exact Fintype.linearIndependent_iff.mp hv _ (hh i) j

/-- Adjoining the target row preserves independence when one of its
coefficients lies outside the low-degree coefficient space. -/
theorem linearIndependent_periodRows_withTarget (u : ι → V) (v : κ → K) (a : ι → K)
    (hu : LinearIndependent K u) (hv : LinearIndependent F v)
    (ha : ∃ i, a i ∉ Submodule.span F (Set.range v)) :
    LinearIndependent F (fun o : Option (ι × κ) =>
      o.casesOn' (∑ i, a i • u i) (fun p => v p.2 • u p.1)) := by
  apply (linearIndependent_periodRows u v hu hv).option
  intro hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  rw [regroup_periodRows] at hc
  have hz : (∑ i, ((∑ j, c (i, j) • v j) - a i) • u i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hc, sub_self]
  obtain ⟨i, hi⟩ := ha
  have he := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ hz i)
  exact hi ((Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => c (i, j), he⟩)

noncomputable section CarlitzCoefficients

open Polynomial

local instance periodRowsFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

/-- The coefficientwise action of `F` on Laurent series agrees with the
action through its `F`-algebra structure. -/
private theorem laurent_smul_eq_algebra_smul :
    (HahnSeries.instSMul : SMul F (KInf F)) = (HahnSeries.powerSeriesAlgebra ℤ F).toSMul := by
  ext a x : 3
  change a • x = algebraMap F (KInf F) a * x
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

local instance periodRowsScalarTower : IsScalarTower F (k F) (KInf F) := by
  convert IsScalarTower.of_algebraMap_eq (R := F) (S := k F) (A := KInf F)
    fun a => (fractionMap.commutes a).symm
  exact laurent_smul_eq_algebra_smul

/-- The actual period rows use `X, ..., X^L`. A target whose coefficient
has degree greater than `L` in at least one place is independent of them. -/
theorem linearIndependent_periodPolynomialRows (L : ℕ) (u : ι → KInf F)
    (hu : LinearIndependent (k F) u) (f : ι → A F)
    (hf : ∃ i, L < (f i).natDegree) :
    LinearIndependent F (fun o : Option (ι × Fin L) =>
      o.casesOn' (∑ i, algebraMap (A F) (k F) (f i) • u i)
        (fun p => algebraMap (A F) (k F) (X ^ (p.2.val + 1)) • u p.1)) := by
  let g := IsScalarTower.toAlgHom F (A F) (k F)
  have hg : Function.Injective g := IsFractionRing.injective (A F) (k F)
  let v (i : Fin L) : A F := X ^ (i.val + 1)
  have hv : LinearIndependent F v := by
    have hh := (basisMonomials F).linearIndependent.comp (fun i : Fin L => i.val + 1)
      (by intro i j h; change i.val + 1 = j.val + 1 at h; exact Fin.ext (Nat.add_right_cancel h))
    simpa [v, Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using hh
  have hv' : LinearIndependent F (g ∘ v) :=
    hv.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
  apply linearIndependent_periodRows_withTarget u (g ∘ v) (fun i => g (f i)) hu hv'
  obtain ⟨i, hi⟩ := hf
  refine ⟨i, ?_⟩
  intro hspan
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  have he : (∑ j, c j • v j) = f i := by
    apply hg
    simpa only [map_sum, map_smul, Function.comp_def] using hc
  have hdeg : (∑ j, c j • v j).natDegree ≤ L := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply (natDegree_smul_le _ _).trans
    dsimp only [v]
    rw [natDegree_pow, natDegree_X, mul_one]
    exact j.isLt
  exact (not_le_of_gt hi) (he ▸ hdeg)

end CarlitzCoefficients

end Carlitz
