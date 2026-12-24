module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT12

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Independence transfers (R7f, E6, E15)

* `linearIndependent_mul_theta_pow`: if a finite family `v` is independent over `A` (in the
  sense `∑ e_i(θ) v_i = 0 ⇒ e = 0`), then the `v_i θ^μ`, `μ ≤ T`, are independent over `F`
  (group by `i`: `∑_μ c_{i,μ} θ^μ ∈ A`).
* `monoIndep_holds` (R7f) and `periodMonoIndep_holds` (E6) are instances.
* `kIndepOfAIndep_holds` (E15): independence over `A` gives independence over `k = Frac A`
  (clear denominators).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem algebraMap_KInf_eq (c : F) :
    algebraMap F (KInf F) c = polynomialMap (Polynomial.C c : A F) := by
  have h : (Polynomial.C c : A F) = algebraMap F (A F) c := rfl
  rw [h, AlgHom.commutes]

omit [Fintype F] in
/-- Independence over `A` gives independence of the `v_i θ^μ` over `F`. -/
theorem linearIndependent_mul_theta_pow {ι : Type*} [Fintype ι] (v : ι → KInf F) (T : ℕ)
    (hv : ∀ e : ι → A F, ∑ i, polynomialMap (e i) * v i = 0 → ∀ i, e i = 0) :
    LinearIndependent F (fun y : ι × Fin (T + 1) => v y.1 * polynomialMap (X ^ (y.2 : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc y
  let e : ι → A F := fun i => ∑ μ : Fin (T + 1), Polynomial.C (c (i, μ)) * X ^ (μ : ℕ)
  have he : ∑ i, polynomialMap (e i) * v i = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e, map_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro μ _
    rw [show c (i, μ) • (v i * polynomialMap (X ^ (μ : ℕ))) =
        algebraMap F (KInf F) (c (i, μ)) * (v i * polynomialMap (X ^ (μ : ℕ))) by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul], algebraMap_KInf_eq]
    ring
  have h0 := hv e he y.1
  have hco := congrArg (fun p : A F => p.coeff (y.2 : ℕ)) h0
  simp only [e, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hco
  rw [Finset.sum_eq_single y.2] at hco
  · simpa using hco
  · intro μ _ hμ
    have : ¬ ((y.2 : ℕ) = (μ : ℕ)) := fun h => hμ (Fin.ext h.symm)
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **R7f.** -/
theorem monoIndep_holds : MonoIndep F := by
  intro R D T h
  exact linearIndependent_mul_theta_pow (fun a : R.LowMono D => R.mono a R.x) T h

/-- **E6.** -/
theorem periodMonoIndep_holds : PeriodMonoIndep F := by
  intro R D B T h
  have hl := linearIndependent_mul_theta_pow
    (fun y : R.LowMono D × Fin (B + 1) => R.mono y.1 R.x * H ^ (y.2 : ℕ)) T h
  have := hl.comp (Equiv.prodAssoc (R.LowMono D) (Fin (B + 1)) (Fin (T + 1))).symm
    (Equiv.injective _)
  convert this using 1
  funext ⟨a, b, μ⟩
  rfl

local instance indepFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

omit [Fintype F] in
/-- **E15.** -/
theorem kIndepOfAIndep_holds : KIndepOfAIndep F := by
  intro ι _ v hv
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (A F))
    (Finset.univ : Finset ι) c
  choose e he using fun j => hb j (Finset.mem_univ j)
  have hsum : ∑ j, polynomialMap (e j) * v j = 0 := by
    have : fractionMap (algebraMap (A F) (k F) (b : A F)) * ∑ j, c j • v j = 0 := by
      rw [hc, mul_zero]
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hej : algebraMap (A F) (k F) (e j) = (b : A F) • c j := he j
    rw [show c j • v j = fractionMap (c j) * v j from rfl, ← mul_assoc, ← map_mul,
      ← Algebra.smul_def, ← hej]
    congr 1
    exact (fractionMap_algebraMap (e j)).symm
  have hej0 := hv e hsum i
  have hbc : (b : A F) • c i = 0 := by
    rw [← he i, hej0, map_zero]
  rw [Algebra.smul_def] at hbc
  exact (mul_eq_zero.mp hbc).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective (A F) (k F))).mpr
      (nonZeroDivisors.ne_zero b.2))

end

end Carlitz
