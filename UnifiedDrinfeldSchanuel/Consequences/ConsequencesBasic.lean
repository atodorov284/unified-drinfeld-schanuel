module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCMain

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Phase E: shared helpers for the consequences (`sec:consequences`)

Three helpers used both by the period-field assemblies (`Consequences/PeriodFields.lean`) and by
`cor:single`/`cor:trees` (`Consequences/Single.lean`, `Consequences/Trees.lean`), kept upstream so
that `PeriodFields` does not import the `Single`/`Trees` chain:
* `isMorphG_rank_eq`: isogenous modules have the same rank (formerly `Single.lean`).
* `isAlgebraic_adjoin_set_trans`: transitivity of algebraicity through a generating set.
* `obsConst_lincomb_isAlgebraic`: Lemma `isog` at constant arguments (PE-T3a, formerly
  `Trees.lean`).
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper for PE-S1: isogenous modules have the same rank (top degrees of `P ∘ φ_T = ψ_T ∘ P`). -/
theorem isMorphG_rank_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0) : φ.r = ψ.r := by
  obtain ⟨-, -, hfin, hcomm⟩ := hP
  obtain ⟨A, hA, hAs⟩ := exists_top_coeff hfin hne
  have hL := addCompG_coeff_top Fq hAs (phiCoeffsG_support φ)
  have hR := addCompG_coeff_top Fq (phiCoeffsG_support ψ) hAs
  have hLne : P A * φ.phiCoeffsG φ.r ^ (Fintype.card Fq ^ A) ≠ 0 :=
    mul_ne_zero hA (pow_ne_zero _ (phiCoeffsG_top φ))
  have hRne : ψ.phiCoeffsG ψ.r * P A ^ (Fintype.card Fq ^ ψ.r) ≠ 0 :=
    mul_ne_zero (phiCoeffsG_top ψ) (pow_ne_zero _ hA)
  rcases lt_trichotomy φ.r ψ.r with h | h | h
  · exfalso; apply hRne; rw [← hR, ← hcomm]
    exact addCompG_support_le Fq hAs (phiCoeffsG_support φ) (by omega)
  · exact h
  · exfalso; apply hLne; rw [← hL, hcomm]
    exact addCompG_support_le Fq (phiCoeffsG_support ψ) hAs (by omega)

/-- Transitivity of algebraicity through an intermediate generating set. -/
theorem isAlgebraic_adjoin_set_trans {k L : Type*} [Field k] [Field L] [Algebra k L]
    {Z : IntermediateField k L} (X : Set L) {x : L} (hX : ∀ t ∈ X, IsAlgebraic Z t)
    (hx : IsAlgebraic (IntermediateField.adjoin k X) x) : IsAlgebraic Z x := by
  have h := isAlgebraic_adjoin_trans (Bf := k) (fun z : Z => (z : L)) (fun t : X => (t : L))
    (fun t => by
      rw [Subtype.range_coe_subtype, SetLike.setOf_mem_eq, IntermediateField.adjoin_self]
      exact hX t.1 t.2)
    (by rwa [Subtype.range_coe_subtype, Set.setOf_mem_eq])
  rwa [Subtype.range_coe_subtype, SetLike.setOf_mem_eq, IntermediateField.adjoin_self] at h

section ConstArgs

variable {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- **PE-T3a (M). Lemma `isog` at constant arguments.** Observations of length `len ≤ b` at an
`E`-linear combination `∑ e_i x_i` are algebraic over the observations of length `b` at the `x_i`.
From `isog_lincomb_obs` with `n = 0` (`S = K`). -/
theorem obsConst_lincomb_isAlgebraic (φ : DrinfeldData Fq K) (hs : φ.s = 1) {k : ℕ}
    (e : Fin k → K) (he : ∀ i, e i ∈ endField φ) (x : Fin k → K) (b len : ℕ) (hlen : len ≤ b)
    (idx : ObsIdxAt φ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ (i : Fin k) (j : ObsIdxAt φ b), y = obsConst φ b (x i) j})
      (obsConst φ len (∑ i, e i * x i) idx) := by
  classical
  let 𝔭 : Ideal (MvPowerSeries (Fin 0) K) :=
    RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 0) K →+* K)
  haveI : 𝔭.IsPrime := RingHom.ker_isPrime _
  let X : Fin k → FormalArg K 0 := fun i => ⟨x i, 0, by simp⟩
  have h := isog_lincomb_obs hs 𝔭 e he X (fun _ => b) len (fun _ => hlen) idx
  let ι : K →ₐ[RatFunc Fq] LL K 0 𝔭 := IsScalarTower.toAlgHom (RatFunc Fq) K (LL K 0 𝔭)
  have hQ : φ.Q0 ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  have hval : ∀ (y : FormalArg K 0), y.f = 0 → ∀ (m : ℕ) (j : ObsIdxAt φ m),
      obsAt arithEv1 𝔭 φ m y j = ι (obsConst φ m y.c j) := by
    intro y hy m j
    rcases j with _ | _ | ⟨a, jj⟩ <;>
    · simp only [obsAt, valAt, obsConst, arithEv1, hy, addSubst_zero hQ, map_zero, add_zero]
      rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply K (SS K 0 𝔭) (LL K 0 𝔭)]
  have hlin : (FormalArg.lin e X).f = 0 := by simp [FormalArg.lin, X]
  rw [hval _ hlin] at h
  have hset : {y | ∃ (i : Fin k) (j : ObsIdxAt φ b), y = obsAt arithEv1 𝔭 φ b (X i) j} =
      ι '' {y | ∃ (i : Fin k) (j : ObsIdxAt φ b), y = obsConst φ b (x i) j} := by
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨_, ⟨i, j, rfl⟩, (hval (X i) rfl b j).symm⟩
    · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨i, j, (hval (X i) rfl b j).symm⟩
  rw [hset] at h
  exact isAlgebraic_adjoin_of_injective ι _ h

end ConstArgs

end

end DenisAxSchanuel
