module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseC
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCPPoly
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCTwistsepFrob
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCTateCoord

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C wave 3: Lemma `twistsep` (representation form)

Preprint `main.tex`, §`sec:galois`, subsection "Taylor expansions of Galois matrices", Lemma
`twistsep` and the paragraph before it.

This file proves `twistsep_rep_core`, the form of Lemma `twistsep` used in `PhaseCZariski.lean`
(`twistsep_rep`): for classes `λ ≠ μ` and exponents `e, e'`, no simple subspace of `Ω^{r_λ}`
stable under the twisted dual action `c ↦ (ρ_λ(σ)^{(p^e)})^T c` of `Aut(L̄/K₂)` embeds
equivariantly into `Ω^{r_μ}` with the `(p^{e'})`-twisted dual action of `ρ_μ`.

The data needed (a sub-bundle of `TData`) is `TwData`; it does not mention `PhaseCZariski`, which
imports this file.

## Split (sizes S/M/L)

Proved here:
* `extend_of_complement` (S): an equivariant injection out of a stable subspace with a stable
  complement extends to a nonzero equivariant map on the whole space.
* `matrix_of_equivariant` (S): an equivariant map for the twisted dual actions is a matrix `N` with
  `ρ_λ^{(p^e)} N = N ρ_μ^{(p^{e'})}`.
* `untwist` (S-M): taking `p^{min(e,e')}`-th roots in `Ω` gives `ρ_λ N' = N' ρ_μ^{(p^a)}` or
  `ρ_λ^{(p^a)} N' = N' ρ_μ`.
* `descend_intertwiner` (M): a nonzero intertwiner over a field extension descends (coordinates in a
  basis of `Ω` over `K_T`).
* `twistsep_KT_one` (S-M): case `m = 1` from TS-2a, TS-2b (clearing denominators, `hHom`, `hiso`).
* `twistsep_rep_core`: the assembly (simplicity of `T` is not needed).

Sorried leaves (exact statements below):
* (PROVED, opus-ts1) `twB_complement` (TS-1): semisimplicity of the twisted dual of `V_ψ ⊗ Ω` on
  `Aut(L̄/K₂)` (Pink's open image theorem `rhoG_openTw`; the `K_T`-span of the image is the
  centralizer of the endomorphism matrices, TS-1a-P; these commute and are separable, TS-1a-E;
  linear algebra, TS-1a-A).
* `H_Tate_nonzero_morphism_fix` (TS-2a, M): `H_Tate.nonzero_morphism` for maps equivariant only
  under `Aut(L̄/K₂)`, `K₂/K₀` finite (base change and transport of algebraic closures).
* `tower_map_of_intertwiner` (TS-2b, M-L): an `O`-intertwiner `ρ_λ N = N ρ_μ` gives a nonzero
  equivariant map of Tate towers (`ω` is an `O`-basis).
* `twistsep_KT_right`, `twistsep_KT_left` (TS-3, TS-4, L): no nonzero `K_T`-intertwiner between
  `ρ_λ` and `ρ_μ^{(p^a)}`, `a > 0`, in either direction (converse construction of §`sec:norm`,
  `H_Tate`, `endField_eq_of_isog`, `not_sep_of_pow_eq_theta`).
  Status: TS-3, TS-4 are proved from TS-2a (opus-ts3; `twTateComb_galois`, the Galois action on
  Tate combinations, is reusable for TS-2b); `tower_map_twist_left` (the `t^0`-component
  construction, `twC0`) is proved (opus-tw); see `PhaseCTwistsepFrob.lean`.
-/

namespace DenisAxSchanuel

namespace Columns

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `Ω = AlgebraicClosure K_T` (the same as `OmT` of `PhaseCZariski.lean`). -/
local notation "Ωt" Fq => AlgebraicClosure (LaurentSeries Fq)

/-- The data of Lemma `twistsep`: a sub-bundle of `TData` (`PhaseCZariski.lean`). -/
structure TwData (Fq : Type*) [Field Fq] [Fintype Fq] (K₀ : Type*) [Field K₀]
    [Algebra (RatFunc Fq) K₀] (ℓ : ℕ) where
  hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG
  ψ : Fin ℓ → DrinfeldData Fq K₀
  hs : ∀ lam, (ψ lam).s = 1
  hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
    IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
    ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))
  hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam))
  hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0
  ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀
  hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam)
  hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
    (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-- The automorphisms of `L̄ = AlgebraicClosure K₀` fixing `K₂`. -/
def galFix (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) :
    Set (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :=
  {σ | ∀ y ∈ K₂, σ y = y}

/-- The Galois matrix `ρ_λ(σ)` over `K_T` (coordinates in the Tate basis `ω_λ`). -/
noncomputable def rhoKT (W : TwData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (LaurentSeries Fq) :=
  fun j i => HahnSeries.ofPowerSeries ℤ Fq (rhoG (W.ψ lam) (W.ω lam) σ j i)

/-- The Galois matrix `ρ_λ(σ)` over `Ω`. -/
noncomputable def rhoO (W : TwData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (Ωt Fq) :=
  fun j i => algebraMap (LaurentSeries Fq) (Ωt Fq) (rhoKT W σ lam j i)

/-! ### Sorried leaves -/

/-! #### TS-1: helpers (opus-ts1) -/

/-- `twB` is the right action by the Frobenius-twisted matrix. -/
theorem twB_eq_vecMul {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] (e : ℕ) {X : Type*}
    [Fintype X] (M : Matrix X X Ω) (c : X → Ω) :
    PPoly.twB p e M c = Matrix.vecMul c (M.map (iterateFrobenius Ω p e)) := by
  funext y
  simp [PPoly.twB, Matrix.vecMul, dotProduct, iterateFrobenius_def]

theorem twB_mul {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] (e : ℕ) {X : Type*}
    [Fintype X] (M N : Matrix X X Ω) :
    PPoly.twB p e (M * N) = PPoly.twB p e N ∘ₗ PPoly.twB p e M := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, twB_eq_vecMul, Matrix.map_mul, Matrix.vecMul_vecMul]

theorem twB_add {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] (e : ℕ) {X : Type*}
    [Fintype X] (M N : Matrix X X Ω) :
    PPoly.twB p e (M + N) = PPoly.twB p e M + PPoly.twB p e N := by
  classical
  refine LinearMap.ext fun c => ?_
  have h := (iterateFrobenius Ω p e).mapMatrix.map_add M N
  simp only [RingHom.mapMatrix_apply] at h
  simp only [LinearMap.add_apply, twB_eq_vecMul, h, Matrix.vecMul_add]

theorem twB_algebraMap {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] (e : ℕ) {X : Type*}
    [Fintype X] [DecidableEq X] (d : Ω) :
    PPoly.twB p e (algebraMap Ω (Matrix X X Ω) d) = (d ^ p ^ e) • LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  rw [twB_eq_vecMul, Algebra.algebraMap_eq_smul_one, Matrix.map_smul', Matrix.map_one]
  · simp [iterateFrobenius_def, Matrix.vecMul_smul]
  · simp
  · simp [iterateFrobenius_def]
  · intro a b; simp [iterateFrobenius_def, mul_pow]

/-- **Algebraic core of TS-1.** If the `Ω`-subalgebra of matrices generated by `G` is semisimple
and `Ω` is perfect of characteristic `p`, then every subspace stable under the twisted dual
action `twB p e M`, `M ∈ G`, has a stable complement. -/
theorem twB_complement_of_semisimple {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] (e : ℕ)
    (hroot : ∀ z : Ω, ∃ y, y ^ p ^ e = z) {X : Type*} [Fintype X] [DecidableEq X]
    (G : Set (Matrix X X Ω)) [hG : IsSemisimpleRing (Algebra.adjoin Ω G)]
    (T : Submodule Ω (X → Ω)) (hT : ∀ M ∈ G, ∀ w ∈ T, PPoly.twB p e M w ∈ T) :
    ∃ T' : Submodule Ω (X → Ω), IsCompl T T' ∧ ∀ M ∈ G, ∀ w ∈ T', PPoly.twB p e M w ∈ T' := by
  set A := Algebra.adjoin Ω G
  let Φ : Aᵐᵒᵖ →+* Module.End Ω (X → Ω) :=
    { toFun := fun a => PPoly.twB p e (MulOpposite.unop a).1
      map_one' := by
        have := twB_algebraMap (X := X) p e (1 : Ω)
        simpa [Module.End.one_eq_id] using this
      map_mul' := fun a b => by
        simp only [MulOpposite.unop_mul, Subalgebra.coe_mul, twB_mul]; rfl
      map_zero' := by
        have := twB_algebraMap (X := X) p e (0 : Ω)
        simpa [zero_pow (pow_ne_zero e (expChar_pos Ω p).ne')] using this
      map_add' := fun a b => by
        simp only [MulOpposite.unop_add, Subalgebra.coe_add, twB_add] }
  let _ : Module Aᵐᵒᵖ (X → Ω) := Module.compHom (X → Ω) Φ
  have hsmul : ∀ (a : Aᵐᵒᵖ) (w : X → Ω), a • w = PPoly.twB p e (MulOpposite.unop a).1 w :=
    fun _ _ => rfl
  have hstab : ∀ a ∈ A, ∀ w ∈ T, PPoly.twB p e a w ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem M hM => exact hT M hM
    | algebraMap d => intro w hw; rw [twB_algebraMap]; exact T.smul_mem _ hw
    | add M N _ _ hM hN => intro w hw; rw [twB_add]; exact T.add_mem (hM w hw) (hN w hw)
    | mul M N _ _ hM hN => intro w hw; rw [twB_mul]; exact hN _ (hM w hw)
  let TA : Submodule Aᵐᵒᵖ (X → Ω) :=
    { carrier := T
      add_mem' := T.add_mem
      zero_mem' := T.zero_mem
      smul_mem' := fun a w hw => by
        rw [hsmul]; exact hstab _ (MulOpposite.unop a).2 w hw }
  obtain ⟨TA', hc⟩ := exists_isCompl TA
  let T' : Submodule Ω (X → Ω) :=
    { carrier := TA'
      add_mem' := TA'.add_mem
      zero_mem' := TA'.zero_mem
      smul_mem' := fun c w hw => by
        obtain ⟨d, hd⟩ := hroot c
        have := TA'.smul_mem (MulOpposite.op ⟨algebraMap Ω _ d, A.algebraMap_mem d⟩) hw
        rw [hsmul] at this
        simpa [twB_algebraMap, hd] using this }
  refine ⟨T', ⟨?_, ?_⟩, fun M hM w hw => ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x hx hx' => (Submodule.disjoint_def.1 hc.1) x hx hx'
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    exact fun z => (Submodule.codisjoint_iff_exists_add_eq.1 hc.2) z
  · have := TA'.smul_mem (MulOpposite.op ⟨M, Algebra.subset_adjoin hM⟩) hw
    rwa [hsmul] at this

/-- The Galois image `ρ_λ(Aut(L̄/K₂)) ⊆ M_{r_λ}(Ω)`. -/
def rhoOSet (W : TwData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (lam : Fin ℓ) :
    Set (Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (Ωt Fq)) :=
  {M | ∃ σ ∈ galFix K₂, rhoO W σ lam = M}

/-- The Galois image `ρ_λ(Aut(L̄/K₂)) ⊆ M_{r_λ}(K_T)`. -/
def rhoKTSet (W : TwData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (lam : Fin ℓ) : Set (Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (LaurentSeries Fq)) :=
  {M | ∃ σ ∈ galFix K₂, rhoKT W σ lam = M}

/-- The matrix over `K_T` of an endomorphism `e` of `ψ_λ` on the Tate basis `ω_λ`:
`e ω_j = ∑_{j'} E_{j'j} ω_{j'}` (same convention as `rhoG`). -/
noncomputable def endMatKT (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) (e : ℕ → K₀) :
    Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (LaurentSeries Fq) :=
  fun j' j => HahnSeries.ofPowerSeries ℤ Fq
    (tateCoord (W.ψ lam) (W.ω lam) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j')

/-- The matrices of all endomorphisms of `ψ_λ` (over `K₀`, equivalently over `L̄` by `hHom`). -/
def endMatSet (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) :
    Set (Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (LaurentSeries Fq)) :=
  {M | ∃ e, IsMorphG (W.ψ lam) (W.ψ lam) e ∧ endMatKT W lam e = M}

section TateMat

open Matrix

/-- `B` is the matrix of the additive series `b` on the system `ω`:
`b ω_j = ∑_{j'} B_{j'j} ω_{j'}`. -/
def HasTateMat (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (b : ℕ → K₀) (B : Matrix (Fin r) (Fin r) (PowerSeries Fq)) : Prop :=
  ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) b (ω j) = tateComb ψ ω (fun j' => B j' j)

theorem tateComb_add' (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α + β) = tateComb ψ ω α + tateComb ψ ω β := by
  simp only [tateComb, Pi.add_apply, actPS_add_left, Finset.sum_add_distrib]

/-- The matrix acts on all combinations. -/
theorem HasTateMat.act {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    {b : ℕ → K₀} (hb : IsMorphG ψ ψ b) {B : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hB : HasTateMat ψ ω b B) (α : Fin r → PowerSeries Fq) :
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) b (tateComb ψ ω α) = tateComb ψ ω (B *ᵥ α) := by
  rw [mapPoly_tateComb ψ hs hb]
  have hB' : ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) b (ω j) =
      tateComb ψ ω (fun j' => B j' j) := hB
  simp_rw [hB', actPS_tateComb ψ ω hω]
  rw [tateComb_finset_sum]
  congr 1
  funext k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Matrices are unique. -/
theorem HasTateMat.unique {ψ : DrinfeldData Fq K₀} {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {b : ℕ → K₀} {B B' : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hB : HasTateMat ψ ω b B) (hB' : HasTateMat ψ ω b B') : B = B' := by
  refine Matrix.ext fun j' j => ?_
  have h := tateComb_eq_zero ψ ω hω hωb ((fun j' => B j' j) - fun j' => B' j' j)
    (by rw [tateComb_sub, ← hB j, ← hB' j, sub_self])
  exact sub_eq_zero.1 (by simpa using congrFun h j')

theorem mapPoly_zero_seq (y : ℕ → AlgebraicClosure K₀) :
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) (0 : ℕ → K₀) y = 0 := by
  funext m
  simp [mapPoly, evalAdd]

theorem HasTateMat.eq_zero {ψ : DrinfeldData Fq K₀} {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {B : Matrix (Fin r) (Fin r) (PowerSeries Fq)} (hB : HasTateMat ψ ω 0 B) : B = 0 := by
  refine HasTateMat.unique hω hωb hB fun j => ?_
  rw [mapPoly_zero_seq]
  have : (fun j' => (0 : Matrix (Fin r) (Fin r) (PowerSeries Fq)) j' j) = 0 := rfl
  rw [this, tateComb_zero]

theorem HasTateMat.comp {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    {b c : ℕ → K₀} (hb : IsMorphG ψ ψ b) (hc : IsMorphG ψ ψ c)
    {B C : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hB : HasTateMat ψ ω b B) (hC : HasTateMat ψ ω c C) :
    HasTateMat ψ ω (addCompG (Fintype.card Fq) b c) (B * C) := by
  intro j
  obtain ⟨N, hN⟩ := hb.2.2.1
  obtain ⟨N', hN'⟩ := hc.2.2.1
  have h1 : mapPoly (Fq := Fq) (AlgebraicClosure K₀) (addCompG (Fintype.card Fq) b c) (ω j) =
      mapPoly (Fq := Fq) (AlgebraicClosure K₀) b
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) c (ω j)) := by
    funext m
    simp only [mapPoly]
    exact evalAdd_addCompG_K hN hN' _
  rw [h1, hC j]
  have hcol : (fun j' => C j' j) = C *ᵥ (fun k => if k = j then 1 else 0) := by
    funext j'
    simp [Matrix.mulVec, dotProduct]
  rw [hcol, hB.act hs hω hb, Matrix.mulVec_mulVec]
  congr 1
  funext j'
  simp [Matrix.mulVec, dotProduct]

theorem HasTateMat.add {ψ : DrinfeldData Fq K₀} {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} {b c : ℕ → K₀} (hb : IsMorphG ψ ψ b)
    (hc : IsMorphG ψ ψ c) {B C : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hB : HasTateMat ψ ω b B) (hC : HasTateMat ψ ω c C) :
    HasTateMat ψ ω (b + c) (B + C) := by
  intro j
  obtain ⟨N, hN⟩ := hb.2.2.1
  obtain ⟨N', hN'⟩ := hc.2.2.1
  have hbc : ∀ i, N + N' < i → (b + c) i = 0 := fun i hi => by
    simp [hN i (by omega), hN' i (by omega)]
  have h1 : mapPoly (Fq := Fq) (AlgebraicClosure K₀) (b + c) (ω j) =
      mapPoly (Fq := Fq) (AlgebraicClosure K₀) b (ω j) +
        mapPoly (Fq := Fq) (AlgebraicClosure K₀) c (ω j) := by
    funext m
    simp only [mapPoly, Pi.add_apply]
    rw [endo_eval_sum hbc, endo_eval_sum (N := N + N') (fun i hi => hN i (by omega)),
      endo_eval_sum (N := N + N') (fun i hi => hN' i (by omega)), ← Finset.sum_add_distrib]
    simp [add_mul]
  rw [h1, hB j, hC j, ← tateComb_add']
  rfl


/-- `tateComb` of a scalar column. -/
theorem tateComb_scalar_col (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (a : PowerSeries Fq) (j : Fin r) :
    tateComb ψ ω (fun j' => algebraMap (PowerSeries Fq) (Matrix (Fin r) (Fin r) (PowerSeries Fq))
      a j' j) = actPS (AlgebraicClosure K₀) ψ a (ω j) := by
  unfold tateComb
  rw [Finset.sum_eq_single j]
  · simp [Matrix.algebraMap_matrix_apply]
  · intro i _ hi
    simp [Matrix.algebraMap_matrix_apply, hi, actPS_zero_left]
  · simp

/-- The matrix of a scalar endomorphism `a(ψ_T)`. -/
theorem hasTateMat_of_scalar {ψ : DrinfeldData Fq K₀} {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} {b : ℕ → K₀} {a : PowerSeries Fq}
    (h : ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) b (ω j) =
      actPS (AlgebraicClosure K₀) ψ a (ω j)) :
    HasTateMat ψ ω b (algebraMap (PowerSeries Fq) _ a) := fun j => by
  rw [h j, tateComb_scalar_col]

theorem hasTateMat_const (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (c : Fq) : HasTateMat ψ ω (constSeqRed c) (algebraMap (PowerSeries Fq) _ (PowerSeries.C c)) :=
  hasTateMat_of_scalar fun j => by
    funext m
    simp only [mapPoly, actPS]
    rw [endo_eval_sum (N := 0) (fun i hi => by simp [constSeqRed]; omega), Finset.sum_range_one,
      Finset.sum_eq_single 0]
    · simp [constSeqRed, ← IsScalarTower.algebraMap_apply]
    · intro i _ hi
      simp [PowerSeries.coeff_C, hi]
    · simp

theorem hasTateMat_phi (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) :
    HasTateMat ψ ω ψ.phiCoeffsG (algebraMap (PowerSeries Fq) _ PowerSeries.X) :=
  hasTateMat_of_scalar fun j => by
    funext m
    simp only [mapPoly, actPS]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [PowerSeries.coeff_X, (hω j).1]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi
        simp [PowerSeries.coeff_X, hi]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `κ : 𝔽_q[T] → K₀`, `T ↦ θ`. -/
noncomputable abbrev kapT (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] : Polynomial Fq →+* K₀ :=
  (algebraMap (RatFunc Fq) K₀).comp (algebraMap (Polynomial Fq) (RatFunc Fq))

/-- The scalar endomorphisms `a(ψ_T)`, `a ∈ 𝔽_q[T]`, with differential `a(θ)` and matrix `a(t)`. -/
theorem exists_scalar_endo {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (a : Polynomial Fq) :
    ∃ b : ℕ → K₀, IsMorphG ψ ψ b ∧ b 0 = kapT K₀ a ∧
      HasTateMat ψ ω b (algebraMap (PowerSeries Fq) _ (a : PowerSeries Fq)) := by
  induction a using Polynomial.induction_on with
  | C c =>
    refine ⟨constSeqRed c, isMorphG_constSeqRed ψ hs c, ?_, ?_⟩
    · simp only [constSeqRed, RingHom.comp_apply, ite_true]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Fq (Polynomial Fq)]
    · rw [Polynomial.coe_C]; exact hasTateMat_const ψ ω c
  | add p p' hp hp' =>
    obtain ⟨b, hb, hb0, hB⟩ := hp
    obtain ⟨b', hb', hb0', hB'⟩ := hp'
    refine ⟨b + b', isMorphG_add hb hb', by simp [hb0, hb0'], ?_⟩
    rw [Polynomial.coe_add, map_add]
    exact hB.add hb hb' hB'
  | monomial k c ih =>
    obtain ⟨b, hb, hb0, hB⟩ := ih
    have hphi := isMorphG_phiCoeffsG ψ hs
    refine ⟨addCompG (Fintype.card Fq) b ψ.phiCoeffsG, isMorphG_comp_any hphi hb, ?_, ?_⟩
    · rw [addCompG_zero_apply, hb0, pow_succ, ← mul_assoc, map_mul (kapT K₀)]
      simp [DrinfeldData.phiCoeffsG, theta, RatFunc.algebraMap_X]
    · rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X, map_mul]
      exact hB.comp hs hω hb hphi (hasTateMat_phi ψ ω hω)

/-- Polynomials over `𝔽_q[T]` in an endomorphism `e` with matrix `M`. -/
theorem exists_poly_endo {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    {e : ℕ → K₀} (he : IsMorphG ψ ψ e) {M : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hM : HasTateMat ψ ω e M) (g : Polynomial (Polynomial Fq)) :
    ∃ b : ℕ → K₀, IsMorphG ψ ψ b ∧ b 0 = g.eval₂ (kapT K₀) (e 0) ∧
      HasTateMat ψ ω b (Polynomial.aeval M (g.map (Polynomial.coeToPowerSeries.ringHom))) := by
  induction g using Polynomial.induction_on with
  | C a =>
    obtain ⟨b, hb, hb0, hB⟩ := exists_scalar_endo hs hω a
    refine ⟨b, hb, by simp [hb0], ?_⟩
    simpa using hB
  | add p p' hp hp' =>
    obtain ⟨b, hb, hb0, hB⟩ := hp
    obtain ⟨b', hb', hb0', hB'⟩ := hp'
    refine ⟨b + b', isMorphG_add hb hb', by simp [hb0, hb0'], ?_⟩
    rw [Polynomial.map_add, map_add]
    exact hB.add hb hb' hB'
  | monomial k c ih =>
    obtain ⟨b, hb, hb0, hB⟩ := ih
    refine ⟨addCompG (Fintype.card Fq) b e, isMorphG_comp_any he hb, ?_, ?_⟩
    · rw [addCompG_zero_apply, hb0, pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X]
    · rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul,
        Polynomial.aeval_X]
      exact hB.comp hs hω hb he hM

/-- Separability is transported from `k` to `Frac O` along `T ↦ t` (denominators cleared). -/
theorem separable_map_coe_of_integerNormalization (f : Polynomial (RatFunc Fq)) (hf : f.Separable)
    (g : Polynomial (Polynomial Fq)) (c : Polynomial Fq) (hc : c ∈ nonZeroDivisors (Polynomial Fq))
    (hcf : g.map (algebraMap (Polynomial Fq) (RatFunc Fq)) = c • f) :
    ((g.map Polynomial.coeToPowerSeries.ringHom).map
      (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).Separable := by
  have hinj : Function.Injective ((algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq))).comp
      (Polynomial.coeToPowerSeries.ringHom : Polynomial Fq →+* PowerSeries Fq)) :=
    fun a a' h => Polynomial.coe_injective Fq
      (IsFractionRing.injective (PowerSeries Fq) (FractionRing (PowerSeries Fq)) h)
  let j : RatFunc Fq →+* FractionRing (PowerSeries Fq) :=
    IsFractionRing.lift (A := Polynomial Fq) (K := RatFunc Fq) hinj
  have hj : j.comp (algebraMap (Polynomial Fq) (RatFunc Fq)) =
      (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq))).comp
        Polynomial.coeToPowerSeries.ringHom :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap (K := RatFunc Fq) hinj a
  rw [Polynomial.map_map, ← hj, ← Polynomial.map_map, hcf]
  have hc0 : algebraMap (Polynomial Fq) (RatFunc Fq) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2
      (nonZeroDivisors.ne_zero hc)
  rw [← IsScalarTower.algebraMap_smul (RatFunc Fq) c f, Polynomial.smul_eq_C_mul]
  refine Polynomial.Separable.map (Polynomial.Separable.of_dvd hf ?_)
  exact (Polynomial.isUnit_C.2 (Ne.isUnit hc0)).mul_left_dvd.2 dvd_rfl

/-- **Separable annihilator of an endomorphism matrix** (§`sec:galois`, "`E_T` is separable";
reusable form of `endMats_sep` of `PhaseCZariski.lean`). If `M` is the matrix of an endomorphism
`e` of `ψ` on a Tate basis `ω`, then `M` is annihilated by a polynomial over `O` that is separable
over `Frac O`. Route: the minimal polynomial over `k` of `e 0 ∈ E_ψ` (separable by `hsep`) with
denominators cleared, `g ∈ 𝔽_q[T][x]`; `g(e)` is an endomorphism with differential `g(θ, e 0) = 0`,
hence `0`, and its matrix is `g(t, M)`. -/
theorem hasTateMat_annihilator_sep {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1)
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ)) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {e : ℕ → K₀} (he : IsMorphG ψ ψ e) {M : Matrix (Fin r) (Fin r) (PowerSeries Fq)}
    (hM : HasTateMat ψ ω e M) :
    ∃ P : Polynomial (PowerSeries Fq),
      (P.map (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).Separable ∧
        Polynomial.aeval M P = 0 := by
  classical
  let d : endField ψ := ⟨e 0, IntermediateField.subset_adjoin _ _ ⟨e, he, rfl⟩⟩
  let f := minpoly (RatFunc Fq) d
  have hf : f.Separable := Algebra.IsSeparable.isSeparable (RatFunc Fq) d
  let g := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial Fq)) f
  obtain ⟨c, hc, hcf⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (Polynomial Fq)) f
  obtain ⟨b, hb, hb0, hB⟩ := exists_poly_endo hs hω he hM g
  have hfe : Polynomial.eval₂ (algebraMap (RatFunc Fq) K₀) (e 0) f = 0 := by
    have h := Polynomial.aeval_algHom_apply (endField ψ).val d f
    rw [minpoly.aeval, map_zero] at h
    rw [← Polynomial.aeval_def]
    exact h
  have hb0' : b 0 = 0 := by
    rw [hb0]
    exact IsLocalization.integerNormalization_eval₂_eq_zero _ _ f hfe
  have hb' : b = 0 := by
    by_contra hne
    exact hb.coeff_zero_ne_zero hne hb0'
  subst hb'
  refine ⟨g.map Polynomial.coeToPowerSeries.ringHom, ?_, hB.eq_zero hω hωb⟩
  exact separable_map_coe_of_integerNormalization f hf g c hc hcf

/-- The matrices of two endomorphisms commute. -/
theorem hasTateMat_comm {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {r : ℕ}
    {ω : Fin r → ℕ → AlgebraicClosure K₀} (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {e e' : ℕ → K₀} (he : IsMorphG ψ ψ e) (he' : IsMorphG ψ ψ e')
    {M N : Matrix (Fin r) (Fin r) (PowerSeries Fq)} (hM : HasTateMat ψ ω e M)
    (hN : HasTateMat ψ ω e' N) : M * N = N * M := by
  have h1 := hM.comp hs hω he he' hN
  have h2 := hN.comp hs hω he' he hM
  rw [isMorphG_endo_comm he he'] at h1
  exact HasTateMat.unique hω hωb h1 h2

end TateMat

/-- Every endomorphism has a matrix on the Tate basis (coordinates `tateCoord`). -/
theorem hasTateMat_tateCoord (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) {e : ℕ → K₀}
    (he : IsMorphG (W.ψ lam) (W.ψ lam) e) :
    HasTateMat (W.ψ lam) (W.ω lam) e (Matrix.of fun j' j => tateCoord (W.ψ lam) (W.ω lam)
      (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j') := by
  intro j
  obtain ⟨α, hα⟩ := tate_repr (W.ψ lam) (W.hs lam) (W.ω lam) (W.hω lam) (W.hωb lam) _
    (mapPoly_mem_tower (AlgebraicClosure K₀) (W.ψ lam) he (W.hω lam j))
  have h := tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam) hα
  simp only [Matrix.of_apply]
  rw [h, hα]

theorem endMatKT_eq_map (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) (e : ℕ → K₀) :
    endMatKT W lam e = (Matrix.of fun j' j => tateCoord (W.ψ lam) (W.ω lam)
      (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j').map
        (algebraMap (PowerSeries Fq) (LaurentSeries Fq)) := by
  ext j' j
  simp [endMatKT, LaurentSeries.coe_algebraMap]

/-- **TS-1a-E (M). The endomorphism matrices commute and are separable.** Route: `e ↦ endMatKT e`
is a ring map from `End(ψ_λ)` (commutative: it embeds into `L̄` by the differential, generic
characteristic); `endMatKT e` is killed by the minimal polynomial over `k` of `e 0 ∈ E_λ`
(the composite `f(e)` has differential `f(e 0) = 0`, hence is `0`), separable by `hsep`, so its
minimal polynomial over `K_T` divides a separable polynomial. -/
theorem endMatSet_commute_separable (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) :
    (∀ M ∈ endMatSet W lam, ∀ N ∈ endMatSet W lam, Commute M N) ∧
      ∀ M ∈ endMatSet W lam, IsSeparable (LaurentSeries Fq) M := by
  constructor
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    rw [endMatKT_eq_map, endMatKT_eq_map]
    have := hasTateMat_comm (W.hs lam) (W.hω lam) (W.hωb lam) he he'
      (hasTateMat_tateCoord W lam he) (hasTateMat_tateCoord W lam he')
    show _ * _ = _ * _
    rw [← Matrix.map_mul, ← Matrix.map_mul, this]
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨P, hP, hPM⟩ := hasTateMat_annihilator_sep (W.hs lam) (W.hsep lam) (W.hω lam)
      (W.hωb lam) he (hasTateMat_tateCoord W lam he)
    rw [endMatKT_eq_map]
    set Mo := Matrix.of fun j' j => tateCoord (W.ψ lam) (W.ω lam)
      (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j'
    let iso := IsLocalization.algEquiv (nonZeroDivisors (PowerSeries Fq))
      (FractionRing (PowerSeries Fq)) (LaurentSeries Fq)
    have hPK : (P.map (algebraMap (PowerSeries Fq) (LaurentSeries Fq))).Separable := by
      have : P.map (algebraMap (PowerSeries Fq) (LaurentSeries Fq)) =
          (P.map (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).map
            (iso : FractionRing (PowerSeries Fq) →+* LaurentSeries Fq) := by
        rw [Polynomial.map_map]
        congr 1
        ext x
        simp
      rw [this]
      exact hP.map
    have hann : Polynomial.aeval (Mo.map (algebraMap (PowerSeries Fq) (LaurentSeries Fq)))
        (P.map (algebraMap (PowerSeries Fq) (LaurentSeries Fq))) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      have := Polynomial.aeval_algHom_apply
        ((Algebra.ofId (PowerSeries Fq) (LaurentSeries Fq)).mapMatrix (m := Fin (W.ψ lam).r)) Mo P
      rw [hPM, map_zero] at this
      exact this
    exact hPK.of_dvd (minpoly.dvd _ _ hann)

/-- Centralizers are transported by algebra isomorphisms. -/
theorem map_centralizer_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] (e : A ≃ₐ[R] B) (s : Set A) :
    (Subalgebra.centralizer R s).map (e : A →ₐ[R] B) = Subalgebra.centralizer R (e '' s) := by
  ext z
  simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, Set.forall_mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩ g hg
    simp only [AlgEquiv.coe_toAlgHom]
    rw [← map_mul, ← map_mul, hx g hg]
  · intro h
    refine ⟨e.symm z, fun g hg => e.injective ?_, by simp⟩
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    exact h hg

/-- (A2, endomorphism form) The centralizer of a commuting family of semisimple endomorphisms of a
finite-dimensional space over a perfect field is a semisimple ring. -/
theorem centralizer_semisimple_of_commute {Ω V : Type*} [Field Ω] [PerfectField Ω]
    [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] (S : Set (Module.End Ω V))
    (hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g) (hss : ∀ f ∈ S, f.IsSemisimple) :
    IsSemisimpleRing (Subalgebra.centralizer Ω S) := by
  set D := Algebra.adjoin Ω S
  have hDcomm : ∀ x ∈ D, ∀ y ∈ D, Commute x y := fun x hx y hy =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun z hz =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun w hw => hcomm z hz w hw).symm
  have hDss : ∀ x ∈ D, x.IsSemisimple := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem f hf => exact hss f hf
    | algebraMap c =>
      exact Module.End.isSemisimple_zero.of_mem_adjoin_singleton (Subalgebra.algebraMap_mem _ c)
    | add x y hx hy ihx ihy => exact Module.End.IsSemisimple.add_of_commute (hDcomm x hx y hy) ihx ihy
    | mul x y hx hy ihx ihy => exact Module.End.IsSemisimple.mul_of_commute (hDcomm x hx y hy) ihx ihy
  let _ : CommRing D :=
    { (inferInstance : Ring D) with mul_comm := fun x y => Subtype.ext (hDcomm x x.2 y y.2).eq }
  have : IsReduced D := ⟨fun x hx => by
    obtain ⟨k, hk⟩ := hx
    have h0 : (x : Module.End Ω V) ^ k = 0 := by
      rw [← Subalgebra.coe_pow, hk]; rfl
    exact Subtype.ext (Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨k, h0⟩ (hDss x x.2))⟩
  have : IsArtinianRing D := IsArtinianRing.of_finite Ω D
  have : IsSemisimpleRing D := IsArtinianRing.isSemisimpleRing_of_isReduced D
  have : Module.Finite D V := Module.Finite.of_restrictScalars_finite Ω D V
  let e : Subalgebra.centralizer Ω S ≃+* Module.End D V :=
    { toFun := fun x =>
        { toFun := x.1
          map_add' := x.1.map_add
          map_smul' := fun d v => by
            have hd : Commute (d : Module.End Ω V) x.1 :=
              (Algebra.commute_of_mem_adjoin_of_forall_mem_commute d.2 fun f hf =>
                ((Subalgebra.mem_centralizer_iff Ω).1 x.2 f hf).symm).symm
            exact (congrFun (congrArg DFunLike.coe hd) v).symm }
      invFun := fun g => ⟨g.restrictScalars Ω, (Subalgebra.mem_centralizer_iff Ω).2 fun f hf => by
          ext v
          exact (g.map_smul (⟨f, Algebra.subset_adjoin hf⟩ : D) v).symm⟩
      left_inv := fun x => rfl
      right_inv := fun g => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  have : IsSemisimpleModule D V := inferInstance
  have : IsSemisimpleRing (Module.End D V) := IsSemisimpleRing.moduleEnd D V
  exact e.symm.isSemisimpleRing


/-- (A1) The `Ω`-span of the centralizer over `K` is the centralizer over `Ω`. -/
theorem adjoin_map_centralizer_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : Type*}
    [Fintype n] [DecidableEq n] (S : Set (Matrix n n K)) :
    Algebra.adjoin Ω ((fun M : Matrix n n K => M.map (algebraMap K Ω)) ''
        (Subalgebra.centralizer K S : Set (Matrix n n K))) =
      Subalgebra.centralizer Ω ((fun M : Matrix n n K => M.map (algebraMap K Ω)) '' S) := by
  classical
  refine le_antisymm (Algebra.adjoin_le ?_) fun X hX => ?_
  · rintro _ ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨s, hs, rfl⟩
    rw [← Matrix.map_mul, ← Matrix.map_mul, (Subalgebra.mem_centralizer_iff K).1 hM s hs]
  rw [Subalgebra.mem_centralizer_iff] at hX
  let b := Module.Basis.ofVectorSpace K Ω
  let Xb : _ → Matrix n n K := fun β => Matrix.of fun i j => b.repr (X i j) β
  let F := Finset.univ.biUnion fun ij : n × n => (b.repr (X ij.1 ij.2)).support
  have hXeq : X = ∑ β ∈ F, b β • (Xb β).map (algebraMap K Ω) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Xb, Matrix.of_apply,
      smul_eq_mul]
    have hsub : (b.repr (X i j)).support ⊆ F :=
      Finset.subset_biUnion_of_mem (fun ij : n × n => (b.repr (X ij.1 ij.2)).support)
        (Finset.mem_univ (i, j))
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
  have hXb : ∀ β, Xb β ∈ Subalgebra.centralizer K S := by
    intro β
    rw [Subalgebra.mem_centralizer_iff]
    intro s hs
    ext i j
    have := congrArg (fun M : Matrix n n Ω => b.repr (M i j) β) (hX (s.map (algebraMap K Ω)) (Set.mem_image_of_mem _ hs))
    simp only [Matrix.mul_apply, Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def,
      map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Xb, Matrix.of_apply]
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hXeq]
  exact Subalgebra.sum_mem _ fun β _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ (hXb β))) _

/-- **TS-1a-A (M-L). Linear algebra.** Over an algebraically closed extension `Ω` of `K`, the
`Ω`-span of the centralizer of a commuting family of separable matrices over `K` is semisimple.
Route: (A1) the `Ω`-span of `centralizer_K(S)` is `centralizer_Ω(S)` (coordinates in a `K`-basis
of `Ω`, as in `descend_intertwiner`); (A2) the `Ω`-algebra `D` generated by `S` is commutative and
reduced (commuting semisimple endomorphisms, `Module.End.IsSemisimple.add_of_commute`,
`mul_of_commute`, `eq_zero_of_isNilpotent_isSemisimple`), so semisimple
(`IsArtinianRing.isSemisimpleRing_of_isReduced`); `Ω^n` is a semisimple `D`-module and
`centralizer_Ω(S) ≃ End_D(Ω^n)` is semisimple (`IsSemisimpleRing.moduleEnd`). -/
theorem adjoin_map_centralizer_semisimple {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {n : Type*} [Fintype n] [DecidableEq n] (S : Set (Matrix n n K))
    (hcomm : ∀ M ∈ S, ∀ N ∈ S, Commute M N) (hsep : ∀ M ∈ S, IsSeparable K M) :
    IsSemisimpleRing (Algebra.adjoin Ω
      ((fun M : Matrix n n K => M.map (algebraMap K Ω)) ''
        (Subalgebra.centralizer K S : Set (Matrix n n K)))) := by
  rw [adjoin_map_centralizer_eq]
  set f : Matrix n n K →ₐ[K] Matrix n n Ω := (Algebra.ofId K Ω).mapMatrix with hf
  have hf' : (fun M : Matrix n n K => M.map (algebraMap K Ω)) = f := rfl
  rw [hf']
  let e : Matrix n n Ω ≃ₐ[Ω] Module.End Ω (n → Ω) := Matrix.toLinAlgEquiv'
  have hT := centralizer_semisimple_of_commute (Ω := Ω) (V := n → Ω) (e '' (f '' S)) ?_ ?_
  · let C := Subalgebra.centralizer Ω (f '' S)
    let g : C ≃ₐ[Ω] Subalgebra.centralizer Ω (e '' (f '' S)) :=
      (e.subalgebraMap C).trans (Subalgebra.equivOfEq _ _ (map_centralizer_algEquiv e (f '' S)))
    exact @RingEquiv.isSemisimpleRing _ _ (Subalgebra.toRing _) (Subalgebra.toRing _)
      g.toRingEquiv.symm hT
  · rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩ _ ⟨_, ⟨N, hN, rfl⟩, rfl⟩
    exact ((hcomm M hM N hN).map f).map e
  · rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      ((Polynomial.Separable.map (f := algebraMap K Ω)
        (hsep M hM : (minpoly K M).Separable)).squarefree) ?_
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact map_zero _

/-- The `Ω`-algebra generated by the image of a set equals that generated by the image of the
`K`-algebra it generates. -/
theorem adjoin_map_adjoin {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : Type*} [Fintype n]
    [DecidableEq n] (X : Set (Matrix n n K)) :
    Algebra.adjoin Ω ((fun M : Matrix n n K => M.map (algebraMap K Ω)) ''
        (Algebra.adjoin K X : Set (Matrix n n K))) =
      Algebra.adjoin Ω ((fun M : Matrix n n K => M.map (algebraMap K Ω)) '' X) := by
  let f : Matrix n n K →ₐ[K] Matrix n n Ω := (Algebra.ofId K Ω).mapMatrix
  have hf : ∀ M : Matrix n n K, f M = M.map (algebraMap K Ω) := fun _ => rfl
  simp only [← hf]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono
    (Set.image_mono Algebra.subset_adjoin))
  rintro _ ⟨M, hM, rfl⟩
  have : Algebra.adjoin K X ≤ ((Algebra.adjoin Ω (f '' X)).restrictScalars K).comap f :=
    Algebra.adjoin_le fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  exact this hM

/-- The endomorphism matrices over `O` (same as `endMats` of `PhaseCZariski.lean`). -/
def endMatsO (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) :
    Set (Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq)) :=
  {M | ∃ e : ℕ → K₀, IsMorphG (W.ψ lam) (W.ψ lam) e ∧ ∀ j,
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j) =
      tateComb (W.ψ lam) (W.ω lam) (fun j' => M j' j)}


theorem addCompG_mapTw {R S : Type*} [Field R] [Field S] (φ : R →+* S) (Q : ℕ) (a b : ℕ → R) :
    addCompG Q (fun i => φ (a i)) (fun i => φ (b i)) = fun n => φ (addCompG Q a b n) := by
  funext n
  simp [addCompG, map_sum, map_mul, map_pow]

theorem isInterSeq_mapTw {R S Φ : Type*} [Field R] [Field S] [FunLike Φ R S] [RingHomClass Φ R S]
    (φ : Φ) {Q : ℕ}
    {c c' e : ℕ → R} (h : IsInterSeq Q c c' e) :
    IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i)) := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => by simp [hN i hi]⟩, ?_⟩
  have h3 := addCompG_mapTw (φ : R →+* S) Q
  simp only [RingHom.coe_coe] at h3
  rw [h3, h3, h2]

theorem isInterSeq_of_mapTw {R S : Type*} [Field R] [Field S] (φ : R →+* S) {Q : ℕ}
    {c c' e : ℕ → R}
    (h : IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i))) :
    IsInterSeq Q c c' e := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => (map_eq_zero φ).1 (hN i hi)⟩, ?_⟩
  rw [addCompG_mapTw, addCompG_mapTw] at h2
  funext n
  exact φ.injective (congrFun h2 n)

/-- Base change of Drinfeld data along a field extension. -/
def ddMapTw {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K] [Algebra (RatFunc Fq) K']
    (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) : DrinfeldData Fq K' where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => f (ψ.κ j)
  κ_alg := fun j => (ψ.κ_alg j).algHom f
  κ_top := (map_ne_zero f).2 ψ.κ_top
  κ_supp := fun j hj => by simp [ψ.κ_supp j hj]

theorem ddMapTw_phiCoeffsG {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K]
    [Algebra (RatFunc Fq) K'] (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) (j : ℕ) :
    (ddMapTw f ψ).phiCoeffsG j = f (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp [theta]
  · rfl

theorem evalAdd_eq_rangeTw {K Ω₂ : Type*} [Field K] [Field Ω₂] [Algebra K Ω₂] (Q : ℕ)
    {a : ℕ → K} {N : ℕ} (ha : ∀ i, N < i → a i = 0) (y : Ω₂) :
    evalAdd Q a y = ∑ i ∈ Finset.range (N + 1), algebraMap K Ω₂ (a i) * y ^ (Q ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hi (by rw [ha i (by omega), map_zero, zero_mul])

/-- An additive polynomial with finitely supported coefficients commutes with algebra maps. -/
theorem evalAdd_algHomTw {K Ω Ω' Φ : Type*} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω]
    [Algebra K Ω'] [FunLike Φ Ω Ω'] [AlgHomClass Φ K Ω Ω'] (φ : Φ) (Q : ℕ) {a : ℕ → K} {N : ℕ} (ha : ∀ i, N < i → a i = 0)
    (x : Ω) : φ (evalAdd Q a x) = evalAdd Q a (φ x) := by
  rw [evalAdd_eq_rangeTw Q ha, evalAdd_eq_rangeTw Q ha, map_sum]
  simp [map_mul, map_pow, AlgHomClass.commutes]

theorem evalAdd_towerTw {K₀' K₁' Ω : Type*} [Field K₀'] [Field K₁'] [Field Ω] [Algebra K₀' K₁']
    [Algebra K₀' Ω] [Algebra K₁' Ω] [IsScalarTower K₀' K₁' Ω] (Q : ℕ) (a : ℕ → K₀') (x : Ω) :
    evalAdd Q (fun i => algebraMap K₀' K₁' (a i)) x = evalAdd Q a x := by
  unfold evalAdd
  simp [← IsScalarTower.algebraMap_apply]

theorem tateComb_addTw (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α + β) = tateComb ψ ω α + tateComb ψ ω β := by
  have h := tateComb_sub ψ ω (α + β) β
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem tateComb_memTw (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (α : Fin r → PowerSeries Fq) :
    tateComb ψ ω α ∈ TateTower (AlgebraicClosure K₀) ψ := by
  classical
  unfold tateComb
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, fun b => ?_⟩
    · show evalAdd _ _ (0 : AlgebraicClosure K₀) = 0
      rw [kum_evalAdd_zero]
    · show evalAdd _ _ (0 : AlgebraicClosure K₀) = 0
      rw [kum_evalAdd_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact tateTower_add (actPS_mem ψ _ (hω i)) ih

theorem tateComb_tateCoordTw (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) {y : ℕ → AlgebraicClosure K₀}
    (hy : y ∈ TateTower (AlgebraicClosure K₀) (W.ψ lam)) :
    tateComb (W.ψ lam) (W.ω lam) (tateCoord (W.ψ lam) (W.ω lam) y) = y := by
  have hex := tate_repr (W.ψ lam) (W.hs lam) (W.ω lam) (W.hω lam) (W.hωb lam) y hy
  unfold tateCoord
  rw [dif_pos hex]
  exact hex.choose_spec

theorem actPS_apply_eq_zeroTw (ψ : DrinfeldData Fq K₀) {a : PowerSeries Fq} {c : ℕ}
    (ha : ∀ m ≤ c, PowerSeries.coeff m a = 0) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ a y c = 0 := by
  unfold actPS
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ha j (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- An endomorphism maps towers to towers. -/
theorem mapPoly_memTw (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) {y : ℕ → AlgebraicClosure K₀}
    (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ) :
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) e y ∈ TateTower (AlgebraicClosure K₀) ψ := by
  obtain ⟨N, hN⟩ := he.2.2.1
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (evalAdd _ e (y 0)) = 0
    rw [← endo_comm_psiT ψ hs he, hy.1]
    have := endo_eval_sum_finset (Ω := AlgebraicClosure K₀) (Fq := Fq) hN
      (∅ : Finset Unit) (fun _ => 0)
    simpa using this
  · show evalAdd _ _ (evalAdd _ e (y (b + 1))) = evalAdd _ e (y b)
    rw [← endo_comm_psiT ψ hs he, hy.2]

open Matrix in
/-- Every endomorphism over `K₀` has a matrix in `endMats`, acting on coordinates. -/
theorem exists_endMatTw (W : TwData Fq K₀ ℓ) (lam : Fin ℓ) {e : ℕ → K₀}
    (he : IsMorphG (W.ψ lam) (W.ψ lam) e) :
    ∃ M ∈ endMatsO W lam, ∀ α, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
      (tateComb (W.ψ lam) (W.ω lam) α) = tateComb (W.ψ lam) (W.ω lam) (M *ᵥ α) := by
  let M : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq) := fun j' j =>
    tateCoord (W.ψ lam) (W.ω lam) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j'
  have hM : ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j) =
      tateComb (W.ψ lam) (W.ω lam) (fun j' => M j' j) := fun j =>
    (tateComb_tateCoordTw W lam (mapPoly_memTw (W.ψ lam) (W.hs lam) he (W.hω lam j))).symm
  refine ⟨M, ⟨e, he, hM⟩, fun α => ?_⟩
  rw [mapPoly_tateComb (W.ψ lam) (W.hs lam) he]
  simp_rw [hM, actPS_tateComb (W.ψ lam) (W.ω lam) (W.hω lam)]
  rw [tateComb_finset_sum]
  congr 1
  funext k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Matrix in
/-- The tower map of a matrix `g` over `O` commuting with the endomorphism matrices, with unit
determinant, is a tower automorphism. -/
theorem matTower_isTowerAutTw (W : TwData Fq K₀ ℓ) (lam : Fin ℓ)
    (g : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq))
    (hg : ∀ M ∈ endMatsO W lam, M * g = g * M) (hu : IsUnit g.det) :
    IsTowerAut (AlgebraicClosure K₀) (W.ψ lam)
      (fun y => tateComb (W.ψ lam) (W.ω lam) (g *ᵥ tateCoord (W.ψ lam) (W.ω lam) y)) := by
  have hcc : ∀ α, tateCoord (W.ψ lam) (W.ω lam) (tateComb (W.ψ lam) (W.ω lam) α) = α := fun α =>
    tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam) rfl
  have hginv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have hginv' : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  refine ⟨⟨fun y _ => tateComb_memTw (W.ψ lam) (W.ω lam) (W.hω lam) _, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x hx y hy => ?_, fun e he x hx => ?_⟩
  · have h := congrArg (fun z => g⁻¹ *ᵥ tateCoord (W.ψ lam) (W.ω lam) z) hxy
    simp only [hcc, Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec] at h
    rw [← tateComb_tateCoordTw W lam hx, ← tateComb_tateCoordTw W lam hy, h]
  · refine ⟨tateComb (W.ψ lam) (W.ω lam) (g⁻¹ *ᵥ tateCoord (W.ψ lam) (W.ω lam) y), tateComb_memTw (W.ψ lam) (W.ω lam) (W.hω lam) _, ?_⟩
    simp only [hcc, Matrix.mulVec_mulVec, hginv', Matrix.one_mulVec]
    exact tateComb_tateCoordTw W lam hy
  · have : tateCoord (W.ψ lam) (W.ω lam) (x + y) = tateCoord (W.ψ lam) (W.ω lam) x + tateCoord (W.ψ lam) (W.ω lam) y := by
      apply tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam)
      rw [tateComb_addTw, tateComb_tateCoordTw W lam hx, tateComb_tateCoordTw W lam hy]
    simp only [this, Matrix.mulVec_add, tateComb_addTw]
  · obtain ⟨M, hM, hMe⟩ := exists_endMatTw W lam he
    have hxc := tateComb_tateCoordTw W lam hx
    show tateComb (W.ψ lam) (W.ω lam) (g *ᵥ tateCoord (W.ψ lam) (W.ω lam)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e x)) = mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
        (tateComb (W.ψ lam) (W.ω lam) (g *ᵥ tateCoord (W.ψ lam) (W.ω lam) x))
    conv_lhs => rw [← hxc]
    rw [hMe, hcc, hMe, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg M hM]

open Matrix in
/-- **Z5a-3a (M-L). Open image** (Pink's theorem `H_Pink` over the finitely generated field
`K₁`, in matrix form). For some `b`, every matrix over `O` commuting with the endomorphism
matrices and `≡ 1 mod t^b` is `ρ_λ(σ)` for some `σ ∈ Aut(L̄/K₁)`. Route: `K₁` is finitely
generated over `k` (`hfg`, finite extension); `hHom` gives `End_{L̄} = End_{K₀} = End_{K₁}` (Pink's
hypothesis); `g` defines the tower map `y ↦ tateComb (g · tateCoord y)`, an `IsTowerAut`
(commutation with endomorphisms from `M g = g M` and `mapPoly_tateComb`; bijective since `g` is
invertible) fixing the levels `< b`; `H_Pink` gives `σ`, and `tateCoord_eq` gives `ρ(σ) = g`. -/
theorem rhoG_openTw (hP : H_Pink.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (lam : Fin ℓ) :
    ∃ b : ℕ, ∀ g : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq),
      (∀ M ∈ endMatsO W lam, M * g = g * M) →
      (∀ j' j, ∀ m < b, PowerSeries.coeff m (g j' j - if j' = j then 1 else 0) = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) ∧
        Matrix.of (rhoG (W.ψ lam) (W.ω lam) σ) = g := by
  classical
  set ψ := W.ψ lam with hψ
  set ω := W.ω lam
  let L := AlgebraicClosure K₀
  let L₁ := AlgebraicClosure K₁
  let Q := Fintype.card Fq
  -- `K₁` is finitely generated
  have hfg₁ : (⊤ : IntermediateField (RatFunc Fq) K₁).FG := by
    haveI := IntermediateField.fg_top_iff.1 W.hfg
    haveI : Algebra.EssFiniteType K₀ K₁ := inferInstance
    haveI : Algebra.EssFiniteType (RatFunc Fq) K₁ := Algebra.EssFiniteType.comp _ K₀ _
    exact IntermediateField.fg_top _ _
  -- base change of `ψ`
  let f : K₀ →ₐ[RatFunc Fq] K₁ := IsScalarTower.toAlgHom (RatFunc Fq) K₀ K₁
  let ψ₁ : DrinfeldData Fq K₁ := ddMapTw f ψ
  have hphi₁ : ∀ j, ψ₁.phiCoeffsG j = algebraMap K₀ K₁ (ψ.phiCoeffsG j) := fun j =>
    ddMapTw_phiCoeffsG f ψ j
  have hs₁ : ψ₁.s = 1 := W.hs lam
  -- the comparison of algebraic closures
  haveI : Algebra.IsAlgebraic K₁ L := Algebra.IsAlgebraic.tower_top (K := K₀) K₁
  haveI : IsAlgClosure K₁ L := ⟨inferInstance, inferInstance⟩
  let τ : L₁ ≃ₐ[K₁] L := IsAlgClosure.equiv K₁ L₁ L
  have hτK : ∀ x : K₀, τ (algebraMap K₁ L₁ (algebraMap K₀ K₁ x)) = algebraMap K₀ L x := by
    intro x
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  -- Pink's hypothesis over `K₁`
  have hEnd₁ : ∀ e : ℕ → L₁, IsInterSeq Q (fun j => algebraMap K₁ L₁ (ψ₁.phiCoeffsG j))
      (fun j => algebraMap K₁ L₁ (ψ₁.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₁ L₁) := by
    intro e he i
    have h := isInterSeq_mapTw τ he
    simp only [hphi₁, hτK] at h
    obtain ⟨a, ha⟩ := W.hHom lam lam _ h i
    refine ⟨algebraMap K₀ K₁ a, τ.injective ?_⟩
    rw [← ha]
    exact (hτK a)
  obtain ⟨b, hb⟩ := hP K₁ hfg₁ ψ₁ hs₁ hEnd₁
  refine ⟨b + 1, fun g hg hg1 => ?_⟩
  -- `g` is invertible
  have hu : IsUnit g.det := by
    have h0 : g.map PowerSeries.constantCoeff = 1 := by
      ext j' j
      have := hg1 j' j 0 (Nat.succ_pos b)
      rw [map_sub, sub_eq_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
      rw [Matrix.map_apply, this, Matrix.one_apply]
      split_ifs <;> simp
    have : PowerSeries.constantCoeff g.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h0, Matrix.det_one]
    exact PowerSeries.isUnit_iff_constantCoeff.2 (by rw [this]; exact isUnit_one)
  let G₀ : (ℕ → L) → (ℕ → L) := fun y => tateComb ψ ω (g *ᵥ tateCoord ψ ω y)
  have hG₀ : IsTowerAut L ψ G₀ := matTower_isTowerAutTw W lam g hg hu
  have hG₀fix : ∀ y ∈ TateTower L ψ, ∀ c < b + 1, G₀ y c = y c := by
    intro y hy c hc
    have : G₀ y - y = tateComb ψ ω ((g - 1) *ᵥ tateCoord ψ ω y) := by
      rw [Matrix.sub_mulVec, tateComb_sub, Matrix.one_mulVec, tateComb_tateCoordTw W lam hy]
    have h2 := congrFun this c
    rw [Pi.sub_apply, sub_eq_iff_eq_add] at h2
    rw [h2, add_eq_right]
    simp only [tateComb, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => actPS_apply_eq_zeroTw ψ (fun m hm => ?_) _
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := hg1 j i x.1 (by have := Finset.HasAntidiagonal.antidiagonal.fst_le hx; omega)
    rw [Matrix.sub_apply, Matrix.one_apply, this, zero_mul]
  -- transport of towers
  have hev : ∀ (x : L₁), τ (evalAdd Q ψ₁.phiCoeffsG x) = evalAdd Q ψ.phiCoeffsG (τ x) := by
    intro x
    rw [evalAdd_algHomTw τ Q (N := ψ.r) (fun i hi => ?_)]
    · have : ψ₁.phiCoeffsG = fun i => algebraMap K₀ K₁ (ψ.phiCoeffsG i) := funext hphi₁
      rw [this, evalAdd_towerTw]
    · rw [hphi₁]
      have : ψ.phiCoeffsG i = 0 := by
        simp only [DrinfeldData.phiCoeffsG, show i ≠ 0 by omega, if_false]
        exact ψ.κ_supp i (Or.inr hi)
      rw [this, map_zero]
  have hT : ∀ x : ℕ → L₁, x ∈ TateTower L₁ ψ₁ ↔ (fun c => τ (x c)) ∈ TateTower L ψ := by
    intro x
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨?_, fun c => ?_⟩
      · show evalAdd Q ψ.phiCoeffsG (τ (x 0)) = 0
        rw [← hev, h0, map_zero]
      · show evalAdd Q ψ.phiCoeffsG (τ (x (c + 1))) = τ (x c)
        rw [← hev, h1]
    · rintro ⟨h0, h1⟩
      refine ⟨τ.injective ?_, fun c => τ.injective ?_⟩
      · rw [hev, map_zero]; exact h0
      · rw [hev]; exact h1 c
  let G₁ : (ℕ → L₁) → (ℕ → L₁) := fun x c => τ.symm (G₀ (fun c' => τ (x c')) c)
  have hτG : ∀ x, (fun c => τ (G₁ x c)) = G₀ (fun c => τ (x c)) := fun x => by
    funext c; simp [G₁]
  have hG₁ : IsTowerAut L₁ ψ₁ G₁ := by
    refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, fun x hx y hy => ?_,
      fun e he x hx => ?_⟩
    · rw [hT, hτG]; exact hG₀.bij.mapsTo ((hT x).1 hx)
    · have h := congrArg (fun z c => τ (z c)) hxy
      simp only [hτG] at h
      have := hG₀.bij.injOn ((hT x).1 hx) ((hT y).1 hy) h
      funext c
      exact τ.injective (congrFun this c)
    · obtain ⟨z, hz, hzy⟩ := hG₀.bij.surjOn ((hT y).1 hy)
      refine ⟨fun c => τ.symm (z c), (hT _).2 (by simpa using hz), ?_⟩
      funext c
      simp only [G₁, AlgEquiv.apply_symm_apply]
      rw [show (fun c => z c) = z from rfl, hzy]
      simp
    · funext c
      simp only [G₁, Pi.add_apply, map_add]
      have := hG₀.add _ ((hT x).1 hx) _ ((hT y).1 hy)
      rw [show (fun c' => τ (x c') + τ (y c')) = (fun c' => τ (x c')) + (fun c' => τ (y c'))
        from rfl, this, Pi.add_apply, map_add]
    · -- `e` is defined over `K₀`
      have he' := isInterSeq_mapTw (algebraMap K₁ L) he.2.2
      simp only [hphi₁, ← IsScalarTower.algebraMap_apply] at he'
      have hex : ∀ i, ∃ a : K₀, algebraMap K₀ K₁ a = e i := by
        intro i
        obtain ⟨a, ha⟩ := W.hHom lam lam _ he' i
        refine ⟨a, (algebraMap K₁ L).injective ?_⟩
        rw [← ha, ← IsScalarTower.algebraMap_apply]
      choose e₀ he₀ using hex
      have he₀m : IsMorphG ψ ψ e₀ := by
        refine ⟨W.hs lam, W.hs lam, isInterSeq_of_mapTw (algebraMap K₀ K₁) ?_⟩
        have hfun : ψ₁.phiCoeffsG = fun i => algebraMap K₀ K₁ (ψ.phiCoeffsG i) := funext hphi₁
        have hee : e = fun i => algebraMap K₀ K₁ (e₀ i) := funext fun i => (he₀ i).symm
        have := he.2.2
        rw [hfun, hee] at this
        exact this
      obtain ⟨N, hN⟩ := he.2.2.1
      have hmap : ∀ y : ℕ → L₁, (fun c => τ (mapPoly (Fq := Fq) L₁ e y c)) =
          mapPoly (Fq := Fq) L e₀ (fun c => τ (y c)) := by
        intro y
        funext c
        simp only [mapPoly]
        rw [evalAdd_algHomTw τ _ hN]
        have : e = fun i => algebraMap K₀ K₁ (e₀ i) := funext fun i => (he₀ i).symm
        rw [this, evalAdd_towerTw]
      have hx' := (hT x).1 hx
      funext c
      apply τ.injective
      have h1 := congrFun (hτG (mapPoly (Fq := Fq) L₁ e x)) c
      have h2 := congrFun (hmap (G₁ x)) c
      rw [h1, h2, hmap, hG₀.comm e₀ he₀m _ hx', hτG]
  obtain ⟨σ₁, hσ₁⟩ := hb G₁ hG₁ (fun x hx c hc => by
    simp only [G₁]
    rw [hG₀fix _ ((hT x).1 hx) c (by omega), AlgEquiv.symm_apply_apply])
  let σ' : L ≃ₐ[K₁] L := (τ.symm.trans σ₁).trans τ
  refine ⟨σ'.restrictScalars K₀, fun z hz => ?_, ?_⟩
  · exact σ'.commutes ⟨z, hz⟩
  · ext j' j
    have hx : (fun c => τ.symm (ω j c)) ∈ TateTower L₁ ψ₁ := by
      rw [hT]; simpa using W.hω lam j
    have hσω : (fun c => σ'.restrictScalars K₀ (ω j c)) = tateComb ψ ω (fun i => g i j) := by
      funext c
      have h := congrFun (hσ₁ _ hx) c
      simp only [G₁, AlgEquiv.apply_symm_apply] at h
      have h' := congrArg τ h
      simp only [AlgEquiv.apply_symm_apply] at h'
      show τ (σ₁ (τ.symm (ω j c))) = _
      rw [← h']
      simp only [G₀]
      rw [show (fun c' => ω j c') = ω j from rfl,
        tateCoord_eq ψ ω (W.hω lam) (W.hωb lam) (tateComb_single ψ ω j)]
      congr 2
      funext i
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply, rhoG]
    rw [hσω, tateCoord_eq ψ ω (W.hω lam) (W.hωb lam) rfl]


/-- `σ ω_j = ∑_{j'} ρ_{j'j} ω_{j'}`. -/
theorem tateComb_rhoGTw (W : TwData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) (j : Fin (W.ψ lam).r) :
    tateComb (W.ψ lam) (W.ω lam) (fun i => rhoG (W.ψ lam) (W.ω lam) σ i j) =
      fun b => σ (W.ω lam j b) := by
  obtain ⟨α, hα⟩ := tate_repr (W.ψ lam) (W.hs lam) (W.ω lam) (W.hω lam) (W.hωb lam) _
    (tateTower_galois (W.ψ lam) _ (W.hω lam j) σ)
  have h := tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam) hα
  have : (fun i => rhoG (W.ψ lam) (W.ω lam) σ i j) = α := h
  rw [this, hα]

/-- **Z5a-1' (M). Galois matrices commute with endomorphism matrices over `O`.** Route: for
`M ∈ endMats` with endomorphism `e` (coefficients in `K₀`), `σ` commutes with `mapPoly e`, and
`mapPoly e` commutes with `actPS` and is additive on towers; so `σ(e ω_j) = e(σ ω_j)` computed in
coordinates gives `∑ ρ_{j'i} M_{ij} = ∑ M_{j'i} ρ_{ij}` by uniqueness of Tate coordinates
(`tateCoord_eq`, from `hωb`). -/
theorem rhoG_endMats_commTw (W : TwData Fq K₀ ℓ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (lam : Fin ℓ)
    (M : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq)) (hM : M ∈ endMatsO W lam) :
    M * Matrix.of (rhoG (W.ψ lam) (W.ω lam) σ) = Matrix.of (rhoG (W.ψ lam) (W.ω lam) σ) * M := by
  obtain ⟨e, he, hMe⟩ := hM
  have hs := W.hs lam
  have h1 : ∀ j, (fun b => σ (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j) b)) =
      tateComb (W.ψ lam) (W.ω lam)
        (fun k => ∑ i, rhoG (W.ψ lam) (W.ω lam) σ k i * M i j) := by
    intro j
    rw [hMe j, tateComb_galois]
    simp_rw [← tateComb_rhoGTw W σ lam, actPS_tateComb (W.ψ lam) (W.ω lam) (W.hω lam)]
    rw [tateComb_finset_sum]
    congr 1
    funext k
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∀ j, (fun b => σ (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j) b)) =
      tateComb (W.ψ lam) (W.ω lam)
        (fun k => ∑ i, M k i * rhoG (W.ψ lam) (W.ω lam) σ i j) := by
    intro j
    rw [mapPoly_galois (W.ψ lam) he, ← tateComb_rhoGTw W σ lam,
      mapPoly_tateComb (W.ψ lam) hs he]
    simp_rw [hMe, actPS_tateComb (W.ψ lam) (W.ω lam) (W.hω lam)]
    rw [tateComb_finset_sum]
    congr 1
    funext k
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine Matrix.ext fun k j => ?_
  have h := tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam) (h1 j).symm
  have h' := tateCoord_eq (W.ψ lam) (W.ω lam) (W.hω lam) (W.hωb lam) (h2 j).symm
  have := congrFun (h.symm.trans h') k
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact this.symm


/-- **TS-1a-P (L). Pink's theorem, span form.** The `K_T`-span of the Galois image
`ρ_λ(Aut(L̄/K₂))` is the centralizer of the endomorphism matrices, i.e. `End_{E_T}(V_ψ)`.
`⊆`: Galois commutes with endomorphisms defined over `K₀` (`rhoG_endMats_commTw`). `⊇`: clear
denominators, `X = s⁻¹ Y` with `Y` over `O` commuting with the endomorphism matrices; by the open
image theorem (`rhoG_openTw`, from `H_Pink` over `K₂`) `1 + t^b Y = ρ(σ)` for some `σ`, so
`X = (s t^b)⁻¹ (ρ(σ) - 1)`. -/
theorem rhoKT_adjoin_eq_centralizer (hP : H_Pink.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (lam : Fin ℓ) :
    Algebra.adjoin (LaurentSeries Fq) (rhoKTSet W K₂ lam) =
      Subalgebra.centralizer (LaurentSeries Fq) (endMatSet W lam) := by
  classical
  set φ := algebraMap (PowerSeries Fq) (LaurentSeries Fq) with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective _ _
  have hrho : ∀ σ, rhoKT W σ lam = (Matrix.of (rhoG (W.ψ lam) (W.ω lam) σ)).map φ := by
    intro σ
    ext j' j
    simp [rhoKT, hφ, LaurentSeries.coe_algebraMap]
  have hinjM : ∀ A B : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq),
      A.map φ = B.map φ → A = B := fun A B h =>
    Matrix.ext fun i j => hφinj (congrFun (congrFun h i) j)
  have hMo : ∀ e, IsMorphG (W.ψ lam) (W.ψ lam) e →
      (Matrix.of fun j' j => tateCoord (W.ψ lam) (W.ω lam)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j') ∈ endMatsO W lam :=
    fun e he => ⟨e, he, hasTateMat_tateCoord W lam he⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨e, he, rfl⟩
    rw [endMatKT_eq_map, hrho, ← Matrix.map_mul, ← Matrix.map_mul,
      rhoG_endMats_commTw W σ lam _ (hMo e he)]
  · intro X hX
    rw [Subalgebra.mem_centralizer_iff] at hX
    obtain ⟨⟨s, hs⟩, hsX⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors (PowerSeries Fq)) (Finset.univ : Finset (Fin (W.ψ lam).r × Fin (W.ψ lam).r))
      (fun ij => X ij.1 ij.2)
    choose Y hY using fun i j => hsX (i, j) (Finset.mem_univ _)
    let Ym : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq) := Matrix.of Y
    have hYX : Ym.map φ = φ s • X := Matrix.ext fun i j => by
      simp only [Matrix.map_apply, Ym, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hφ, hY i j, Algebra.smul_def]
    -- `Y` commutes with the endomorphism matrices
    have hYc : ∀ M ∈ endMatsO W lam, M * Ym = Ym * M := by
      rintro M ⟨e, he, hMe⟩
      have hM : M = Matrix.of fun j' j => tateCoord (W.ψ lam) (W.ω lam)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (W.ω lam j)) j' :=
        HasTateMat.unique (W.hω lam) (W.hωb lam) hMe (hasTateMat_tateCoord W lam he)
      apply hinjM
      have h := hX _ ⟨e, he, rfl⟩
      rw [endMatKT_eq_map, ← hM] at h
      rw [Matrix.map_mul, Matrix.map_mul, hYX, Matrix.mul_smul, Matrix.smul_mul, h]
    obtain ⟨b, hb⟩ := rhoG_openTw hP W K₂ lam
    let g := 1 + (PowerSeries.X ^ b : PowerSeries Fq) • Ym
    obtain ⟨σ, hσ, hσg⟩ := hb g (fun M hM => by
        simp only [g, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
          hYc M hM])
      (fun j' j m hm => by
        simp only [g, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        rw [add_sub_cancel_left, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.2 (fun h => absurd h (by omega))])
    have hs0 : φ s ≠ 0 := (map_ne_zero_iff _ hφinj).2 (nonZeroDivisors.ne_zero hs)
    have hX0 : φ (PowerSeries.X ^ b) ≠ 0 :=
      (map_ne_zero_iff _ hφinj).2 (pow_ne_zero _ PowerSeries.X_ne_zero)
    have hkey : rhoKT W σ lam - 1 = (φ (PowerSeries.X ^ b) * φ s) • X := by
      have hsm : ((PowerSeries.X ^ b : PowerSeries Fq) • Ym).map φ =
          φ (PowerSeries.X ^ b) • Ym.map φ := Matrix.ext fun i j => by
        simp [map_mul]
      rw [hrho, hσg, Matrix.map_add, Matrix.map_one _ (map_zero φ) (map_one φ),
        add_sub_cancel_left, hsm, hYX, smul_smul]
      exact fun a₁ a₂ => map_add φ a₁ a₂
    have hXeq : X = (φ (PowerSeries.X ^ b) * φ s)⁻¹ • (rhoKT W σ lam - 1) := by
      rw [hkey, smul_smul, inv_mul_cancel₀ (mul_ne_zero hX0 hs0), one_smul]
    rw [hXeq]
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
      (Algebra.subset_adjoin (⟨σ, hσ, rfl⟩ : rhoKT W σ lam ∈ rhoKTSet W K₂ lam)) (Subalgebra.one_mem _)) _

/-- **TS-1a. The `Ω`-span of the Galois image is semisimple** (from TS-1a-P, TS-1a-E, TS-1a-A). -/
theorem rhoO_adjoin_semisimple (hP : H_Pink.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (lam : Fin ℓ) :
    IsSemisimpleRing (Algebra.adjoin (Ωt Fq) (rhoOSet W K₂ lam)) := by
  have hset : rhoOSet W K₂ lam = (fun M => M.map (algebraMap (LaurentSeries Fq) (Ωt Fq))) ''
      rhoKTSet W K₂ lam := by
    ext M
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨σ, hσ, rfl⟩
  rw [hset, ← adjoin_map_adjoin, rhoKT_adjoin_eq_centralizer hP W K₂ lam]
  obtain ⟨hc, hs⟩ := endMatSet_commute_separable W lam
  exact adjoin_map_centralizer_semisimple _ hc hs

/-- **TS-1 (L). Semisimplicity of the twisted duals** (§`sec:galois`, "Taylor expansions of Galois
matrices", length one). Every subspace of `Ω^{r_λ}` stable under the twisted dual action
`c ↦ (ρ_λ(σ)^{(p^e)})^T c` of `Aut(L̄/K₂)` has a stable complement. Route: `ω_λ` is an
`O`-basis of `T_T ψ_λ` (`hω`, `hωb`, Nakayama); by `H_Pink` (applied over the finitely generated
field `K₂`, all geometric endomorphisms being defined over `K₀` by `hHom`) the image of
`Aut(L̄/K₂)` contains `1 + t^b X` for every `X` in an `O`-lattice of `End_{E_T}(V_ψ)`, so the
`K_T`-span of `ρ_λ(Aut(L̄/K₂))` is `B = End_{E_T}(V_ψ)`; `E_T = E ⊗_k K_T` is separable
(`hsep`), so `B ⊗ Ω` is semisimple, and so are its Frobenius twist (by the field automorphism
`x ↦ x^{p^e}` of `Ω` on `K_T`-coefficients) and its opposite (transpose); a subspace stable under
the image is a submodule over the span, hence has a stable complement. -/
theorem twB_complement (hP : H_Pink.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (lam : Fin ℓ)
    (e : ℕ) (T : Submodule (Ωt Fq) (Fin (W.ψ lam).r → Ωt Fq))
    (hTst : ∀ σ ∈ galFix K₂, ∀ w ∈ T, PPoly.twB (ringChar Fq) e (rhoO W σ lam) w ∈ T) :
    ∃ T' : Submodule (Ωt Fq) (Fin (W.ψ lam).r → Ωt Fq), IsCompl T T' ∧
      ∀ σ ∈ galFix K₂, ∀ w ∈ T', PPoly.twB (ringChar Fq) e (rhoO W σ lam) w ∈ T' := by
  classical
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (Ωt Fq) (ringChar Fq) :=
    charP_of_injective_ringHom ((algebraMap (LaurentSeries Fq) (Ωt Fq)).comp
      (HahnSeries.C : Fq →+* LaurentSeries Fq)).injective _
  have : ExpChar (Ωt Fq) (ringChar Fq) := ExpChar.prime hp
  have := rhoO_adjoin_semisimple hP W K₂ lam
  obtain ⟨T', hc, hst⟩ := twB_complement_of_semisimple (ringChar Fq) e
    (fun z => IsAlgClosed.exists_pow_nat_eq z (pow_pos hp.pos e)) (rhoOSet W K₂ lam) T
    (fun M ⟨σ, hσ, hM⟩ w hw => hM ▸ hTst σ hσ w hw)
  exact ⟨T', hc, fun σ hσ w hw => hst _ ⟨σ, hσ, rfl⟩ w hw⟩

/-! #### Helpers for TS-2a: base change to `K₂` and transport along `K̄₂ ≃ L̄` -/

omit [Fintype Fq] in
/-- `K₂` is finitely generated over `k` when `K₀` is and `K₂/K₀` is finite. -/
theorem ts2a_fg (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] :
    (⊤ : IntermediateField (RatFunc Fq) K₂).FG := by
  rw [IntermediateField.fg_top_iff] at hfg ⊢
  have : Algebra.EssFiniteType K₀ K₂ := inferInstance
  exact Algebra.EssFiniteType.comp (RatFunc Fq) K₀ K₂

/-- Base change of Drinfeld data from `K₀` to `K₂`. -/
noncomputable def ts2aData (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (φ : DrinfeldData Fq K₀) : DrinfeldData Fq K₂ where
  s := φ.s
  s_pos := φ.s_pos
  r := φ.r
  r_pos := φ.r_pos
  κ := fun j => algebraMap K₀ K₂ (φ.κ j)
  κ_alg := fun j => (φ.κ_alg j).algHom (IsScalarTower.toAlgHom (RatFunc Fq) K₀ K₂)
  κ_top := (map_ne_zero _).mpr φ.κ_top
  κ_supp := fun j hj => by simp [φ.κ_supp j hj]

omit [Fintype Fq] in
theorem ts2aData_phiCoeffsG (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (φ : DrinfeldData Fq K₀) (j : ℕ) :
    (ts2aData K₂ φ).phiCoeffsG j = algebraMap K₀ K₂ (φ.phiCoeffsG j) := by
  by_cases hj : j = 0
  · simp only [DrinfeldData.phiCoeffsG, hj, ite_true, theta]
    exact IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ K₂ _
  · simp [DrinfeldData.phiCoeffsG, hj, ts2aData]

instance ts2a_isAlgClosure (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) :
    IsAlgClosure K₂ (AlgebraicClosure K₀) :=
  ⟨inferInstance, inferInstance⟩

/-- The transport isomorphism `K̄₂ ≃ L̄` over `K₂`. -/
noncomputable def ts2aPhi (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) :
    AlgebraicClosure K₂ ≃ₐ[K₂] AlgebraicClosure K₀ :=
  IsAlgClosure.equiv K₂ (AlgebraicClosure K₂) (AlgebraicClosure K₀)

theorem ts2aPhi_coeff (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (c : K₀) :
    ts2aPhi K₂ (algebraMap K₂ (AlgebraicClosure K₂) (algebraMap K₀ K₂ c)) =
      algebraMap K₀ (AlgebraicClosure K₀) c := by
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

omit [Fintype Fq] in
theorem ts2aPhi_ratFunc (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (r : RatFunc Fq) :
    ts2aPhi K₂ (algebraMap (RatFunc Fq) (AlgebraicClosure K₂) r) =
      algebraMap (RatFunc Fq) (AlgebraicClosure K₀) r := by
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₂ (AlgebraicClosure K₂),
    IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ K₂, ts2aPhi_coeff,
    ← IsScalarTower.algebraMap_apply]

omit [Fintype Fq] in
theorem ts2aPhi_symm_ratFunc (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (r : RatFunc Fq) :
    (ts2aPhi K₂).symm (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) r) =
      algebraMap (RatFunc Fq) (AlgebraicClosure K₂) r := by
  rw [← ts2aPhi_ratFunc K₂ r, AlgEquiv.symm_apply_apply]

theorem ts2aPhi_evalAdd (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (φ : DrinfeldData Fq K₀) (z : AlgebraicClosure K₂) :
    ts2aPhi K₂ (evalAdd (Fintype.card Fq) (ts2aData K₂ φ).phiCoeffsG z) =
      evalAdd (Fintype.card Fq) φ.phiCoeffsG (ts2aPhi K₂ z) := by
  rw [tr_evalAdd_eq, tr_evalAdd_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, ts2aData_phiCoeffsG, ts2aPhi_coeff]

theorem ts2a_tower_iff (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (φ : DrinfeldData Fq K₀) (x : ℕ → AlgebraicClosure K₂) :
    x ∈ TateTower (AlgebraicClosure K₂) (ts2aData K₂ φ) ↔
      (fun b => ts2aPhi K₂ (x b)) ∈ TateTower (AlgebraicClosure K₀) φ := by
  simp only [TateTower, Set.mem_ofPred_eq, ← ts2aPhi_evalAdd]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [h0, map_zero], fun b => by rw [h1 b]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(ts2aPhi K₂).injective (by rw [h0, map_zero]), fun b => (ts2aPhi K₂).injective ?_⟩
    exact h1 b

theorem ts2a_tower_symm (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (φ : DrinfeldData Fq K₀) (y : ℕ → AlgebraicClosure K₀)
    (hy : y ∈ TateTower (AlgebraicClosure K₀) φ) :
    (fun b => (ts2aPhi K₂).symm (y b)) ∈ TateTower (AlgebraicClosure K₂) (ts2aData K₂ φ) := by
  rw [ts2a_tower_iff]
  simpa using hy

theorem ts2a_evalAdd_zero {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (Q : ℕ) (z : Ω) :
    evalAdd Q (0 : ℕ → K) z = 0 := by
  simp [evalAdd]

theorem ts2a_actPS_zero (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (ψ : DrinfeldData Fq K₂) (α : PowerSeries Fq) :
    actPS (AlgebraicClosure K₂) ψ α 0 = 0 := by
  have h0 : evalAdd (Fintype.card Fq) ψ.phiCoeffsG (0 : AlgebraicClosure K₂) = 0 := by
    rw [tr_evalAdd_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
  funext b
  simp only [actPS, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Function.iterate_fixed h0, mul_zero]

/-- **TS-2a (M). `H_Tate` over a finite extension.** A nonzero map of Tate towers with the
hypotheses of `H_Tate.nonzero_morphism`, but equivariant only for `Aut(L̄/K₂)` (`K₂/K₀` finite),
comes from a nonzero morphism over `L̄`. Route: `K₂` is finitely generated over `k`; base change
`φ, ψ` to `K₂`; transport along `AlgebraicClosure K₂ ≃ₐ[K₂] L̄` (`IsAlgClosure` uniqueness), which
matches towers and identifies `Aut(K̄₂/K₂)` with `Aut(L̄/K₂) = galFix K₂`;
`H_Tate.nonzero_morphism` over `K₂`; map the morphism to `L̄`. -/
theorem H_Tate_nonzero_morphism_fix (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (φ ψ : DrinfeldData Fq K₀) (hφ : φ.s = 1) (hψ : ψ.s = 1)
    (f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀))
    (hmaps : Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ))
    (hadd : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
      f (x + y) = f x + f y)
    (hFq : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      f (towerConst _ c x) = towerConst _ c (f x))
    (hT' : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG x) =
        mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (f x))
    (hGal : ∀ σ ∈ galFix K₂,
      ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b))
    (hne : ∃ x ∈ TateTower (AlgebraicClosure K₀) φ, f x ≠ 0) :
    ∃ e : ℕ → AlgebraicClosure K₀, e ≠ 0 ∧ IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (φ.phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e := by
  classical
  set Φ := ts2aPhi K₂ with hΦ
  set φ₂ := ts2aData K₂ φ
  set ψ₂ := ts2aData K₂ ψ
  let up : (ℕ → (AlgebraicClosure K₂)) → (ℕ → AlgebraicClosure K₀) := fun x b => Φ (x b)
  let dn : (ℕ → AlgebraicClosure K₀) → (ℕ → (AlgebraicClosure K₂)) := fun y b => Φ.symm (y b)
  have hupdn : ∀ y, up (dn y) = y := fun y => by funext b; simp [up, dn]
  have hdnup : ∀ x, dn (up x) = x := fun x => by funext b; simp [up, dn]
  let f₂ : (ℕ → (AlgebraicClosure K₂)) → (ℕ → (AlgebraicClosure K₂)) := fun x => dn (f (up x))
  have hupT : ∀ x ∈ TateTower (AlgebraicClosure K₂) φ₂, up x ∈ TateTower (AlgebraicClosure K₀) φ :=
    fun x hx => (ts2a_tower_iff K₂ φ x).1 hx
  have hdnT : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, dn y ∈ TateTower (AlgebraicClosure K₂) ψ₂ :=
    fun y hy => ts2a_tower_symm K₂ ψ y hy
  have hRup : ∀ (c : Fq) x, up (towerConst _ c x) = towerConst _ c (up x) := fun c x => by
    funext b; simp only [up, towerConst, map_mul, Φ]; rw [ts2aPhi_ratFunc]
  have hRdn : ∀ (c : Fq) y, dn (towerConst _ c y) = towerConst _ c (dn y) := fun c y => by
    funext b; simp only [dn, towerConst, map_mul, Φ]; rw [ts2aPhi_symm_ratFunc]
  have hPup : ∀ x, up (mapPoly (Fq := Fq) (AlgebraicClosure K₂) φ₂.phiCoeffsG x) =
      mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG (up x) := fun x => by
    funext b; exact ts2aPhi_evalAdd K₂ φ (x b)
  have hPdn : ∀ y, dn (mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG y) =
      mapPoly (Fq := Fq) (AlgebraicClosure K₂) ψ₂.phiCoeffsG (dn y) := fun y => by
    funext b
    apply Φ.injective
    simp only [dn, mapPoly, AlgEquiv.apply_symm_apply]
    rw [ts2aPhi_evalAdd K₂ ψ, AlgEquiv.apply_symm_apply]
  have hupadd : ∀ x y, up (x + y) = up x + up y := fun x y => by
    funext b; simp [up]
  have hdnadd : ∀ x y, dn (x + y) = dn x + dn y := fun x y => by
    funext b; simp [dn]
  have hgal : ∀ σ₂ : AlgebraicClosure K₂ ≃ₐ[K₂] AlgebraicClosure K₂,
      ∀ x ∈ TateTower (AlgebraicClosure K₂) φ₂,
        f₂ (fun b => σ₂ (x b)) = fun b => σ₂ (f₂ x b) := by
    intro σ₂ x hx
    let σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ :=
      ((Φ.symm.trans σ₂).trans Φ).restrictScalars K₀
    have hσapp : ∀ z, σ z = Φ (σ₂ (Φ.symm z)) := fun z => rfl
    have hσ : σ ∈ galFix K₂ := by
      intro y hy
      have hy' : y = algebraMap K₂ (AlgebraicClosure K₀) ⟨y, hy⟩ := rfl
      rw [hσapp, hy', AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have h1 : up (fun b => σ₂ (x b)) = fun b => σ (up x b) := by
      funext b; simp [up, hσapp]
    have h2 : ∀ y, dn (fun b => σ (y b)) = fun b => σ₂ (dn y b) := fun y => by
      funext b; simp [dn, hσapp]
    show dn (f (up _)) = _
    rw [h1, hGal σ hσ _ (hupT x hx), h2]
  obtain ⟨k, e, α, he, hrep⟩ := hT K₂ (ts2a_fg hfg K₂) φ₂ ψ₂ hφ hψ f₂
    (fun x hx => hdnT _ (hmaps (hupT x hx)))
    (fun x hx y hy => by
      show dn (f (up (x + y))) = dn (f (up x)) + dn (f (up y))
      rw [hupadd, hadd _ (hupT x hx) _ (hupT y hy), hdnadd])
    (fun c x hx => by
      show dn (f (up (towerConst _ c x))) = towerConst _ c (dn (f (up x)))
      rw [hRup, hFq c _ (hupT x hx), hRdn])
    (fun x hx => by
      show dn (f (up (mapPoly (Fq := Fq) _ φ₂.phiCoeffsG x))) = _
      rw [hPup, hT' _ (hupT x hx), hPdn])
    hgal
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hx₂ : dn x₀ ∈ TateTower (AlgebraicClosure K₂) φ₂ := ts2a_tower_symm K₂ φ x₀ hx₀
  have hf₂ : f₂ (dn x₀) ≠ 0 := by
    intro h0
    apply hfx₀
    have : up (f₂ (dn x₀)) = f x₀ := by
      show up (dn (f (up (dn x₀)))) = f x₀
      rw [hupdn, hupdn]
    rw [← this, h0]
    funext b; simp [up]
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hf₂
    rw [hrep _ hx₂]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : mapPoly (Fq := Fq) (AlgebraicClosure K₂) (e i) (dn x₀) = 0 := by
      funext b
      simp only [mapPoly, hc i, Pi.zero_apply]
      exact ts2a_evalAdd_zero _ _
    rw [this, ts2a_actPS_zero]
  obtain ⟨-, -, ⟨M, hM⟩, hcomp⟩ := he i
  refine ⟨fun n => algebraMap K₂ (AlgebraicClosure K₀) (e i n), fun h0 => hi ?_, ?_, ?_⟩
  · funext n
    exact (algebraMap K₂ (AlgebraicClosure K₀)).injective (by simpa using congrFun h0 n)
  · exact ⟨M, fun n hn => by simp [hM n hn]⟩
  · funext n
    have := congrArg (algebraMap K₂ (AlgebraicClosure K₀)) (congrFun hcomp n)
    rw [← addCompG_map_hom, ← addCompG_map_hom] at this
    simpa only [φ₂, ψ₂, ts2aData_phiCoeffsG, ← IsScalarTower.algebraMap_apply] using this

/-- The Galois matrix `ρ_λ(σ)` over `O = 𝔽_q⟦t⟧`. -/
noncomputable def rhoMat (W : TwData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq) :=
  fun j i => rhoG (W.ψ lam) (W.ω lam) σ j i

/-! #### Helpers for TS-2b: Tate coordinates as power series identities

For towers `ω_j` write `S(y) = ∑_b y_b t^b ∈ L̄⟦t⟧` and `G(α) = ∑_j α_j S(ω_j)`. A tower `y` is
`tateComb ω α` iff `S(y) = G(α)` (`twistSer_tateComb`), and `G` is injective when the `ω_j 0` are
`𝔽_q`-independent. -/

/-- `G(α) = ∑_j α_j S(ω_j)` in `L̄⟦t⟧`. -/
noncomputable def ts2bG {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) (α : Fin r → PowerSeries Fq) :
    PowerSeries (AlgebraicClosure K₀) :=
  ∑ j, PowerSeries.map (fqMap K₀) (α j) * PowerSeries.mk (ω j)

omit [Fintype Fq] in
theorem ts2bG_sub {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) (α β : Fin r → PowerSeries Fq) :
    ts2bG ω (α - β) = ts2bG ω α - ts2bG ω β := by
  simp [ts2bG, map_sub, sub_mul, Finset.sum_sub_distrib]

omit [Fintype Fq] in
theorem ts2bG_add {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) (α β : Fin r → PowerSeries Fq) :
    ts2bG ω (α + β) = ts2bG ω α + ts2bG ω β := by
  simp [ts2bG, map_add, add_mul, Finset.sum_add_distrib]

omit [Fintype Fq] in
theorem ts2bG_smul {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) (a : PowerSeries Fq)
    (α : Fin r → PowerSeries Fq) :
    ts2bG ω (a • α) = PowerSeries.map (fqMap K₀) a * ts2bG ω α := by
  simp [ts2bG, map_mul, mul_assoc, Finset.mul_sum]

theorem ts2b_mk_injective : Function.Injective
    (PowerSeries.mk : (ℕ → AlgebraicClosure K₀) → PowerSeries (AlgebraicClosure K₀)) := by
  intro x y h
  funext b
  simpa using congrArg (PowerSeries.coeff b) h

theorem ts2b_mk_tateComb (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {r : ℕ}
    (ω : Fin r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (α : Fin r → PowerSeries Fq) :
    PowerSeries.mk (tateComb ψ ω α) = ts2bG ω α := by
  have := twistSer_tateComb ψ hs ω hω α 0
  simpa [twistSer, ts2bG] using this

omit [Fintype Fq] in
/-- Independence: `G(α) = 0 → α = 0`. -/
theorem ts2bG_eq_zero {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (α : Fin r → PowerSeries Fq) (h : ts2bG ω α = 0) : α = 0 := by
  classical
  suffices hc : ∀ n, ∀ m < n, ∀ j, PowerSeries.coeff m (α j) = 0 by
    funext j
    ext m
    simpa using hc (m + 1) m (Nat.lt_succ_self m) j
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm j
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih m hm j
    have hdvd : ∀ j, PowerSeries.X ^ m ∣ α j := fun j =>
      (PowerSeries.X_pow_dvd_iff).2 fun k hk => ih k hk j
    choose β hβ using hdvd
    have h1 : PowerSeries.X ^ m * ts2bG ω β = 0 := by
      rw [← h, ts2bG, ts2bG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ i, map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    have h2 : ts2bG ω β = 0 :=
      (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h3 := congrArg PowerSeries.constantCoeff h2
    simp only [ts2bG, map_sum, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_mk, map_zero] at h3
    have h4 := hωb (fun i => PowerSeries.constantCoeff (β i)) (by
      simpa [fqMap, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h3)
    rw [hβ j, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.2 (fun h => absurd le_rfl h), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact congrFun h4 j

/-- Coordinates are determined by the series identity. -/
theorem ts2b_coord_eq (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {r : ℕ}
    (ω : Fin r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (y : ℕ → AlgebraicClosure K₀) (α : Fin r → PowerSeries Fq)
    (h : PowerSeries.mk y = ts2bG ω α) : tateCoord ψ ω y = α := by
  have hc : tateComb ψ ω α = y :=
    ts2b_mk_injective (by rw [ts2b_mk_tateComb ψ hs ω hω, h])
  have h2 := rtg_tateComb_coord ψ ω y ⟨α, hc⟩
  have h3 : ts2bG ω (tateCoord ψ ω y - α) = 0 := by
    rw [ts2bG_sub, ← ts2b_mk_tateComb ψ hs ω hω, h2, h, sub_self]
  exact sub_eq_zero.1 (ts2bG_eq_zero ω hωb _ h3)

/-- Every tower is represented by its coordinates. -/
theorem ts2b_mk_coord (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (y : ℕ → AlgebraicClosure K₀) (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ) :
    PowerSeries.mk y = ts2bG ω (tateCoord ψ ω y) := by
  rw [← ts2b_mk_tateComb ψ hs ω hω, rtg_tateComb_coord ψ ω y (tate_repr ψ hs ω hω hωb y hy)]

/-- Series form of the tower condition: `S(ψ_T y) = t S(y)`. -/
theorem ts2b_tower_iff (ψ : DrinfeldData Fq K₀) (y : ℕ → AlgebraicClosure K₀) :
    y ∈ TateTower (AlgebraicClosure K₀) ψ ↔
      PowerSeries.mk (fun b => evalAdd (Fintype.card Fq) ψ.phiCoeffsG (y b)) =
        PowerSeries.X * PowerSeries.mk y := by
  constructor
  · intro hy
    ext n
    cases n with
    | zero => simp [hy.1]
    | succ n => simp [hy.2 n]
  · intro h
    refine ⟨?_, fun b => ?_⟩
    · simpa using congrArg (PowerSeries.coeff 0) h
    · simpa using congrArg (PowerSeries.coeff (b + 1)) h

/-- `ψ_T` applied coefficientwise to `G(α)`. -/
theorem ts2b_evalAdd_G (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α : Fin r → PowerSeries Fq) :
    PowerSeries.mk (fun b => evalAdd (Fintype.card Fq) ψ.phiCoeffsG
        (PowerSeries.coeff b (ts2bG ω α))) =
      ts2bG (fun j b => evalAdd (Fintype.card Fq) ψ.phiCoeffsG (ω j b)) α := by
  ext b
  simp only [ts2bG, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, PowerSeries.coeff_map]
  rw [← trHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trHom_apply, tr_evalAdd_smul]

omit [Fintype Fq] in
/-- `σ` acts on `G(α)` through the towers. -/
theorem ts2b_map_G {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) (α : Fin r → PowerSeries Fq)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀) (ts2bG ω α) =
      ts2bG (fun j b => σ (ω j b)) α := by
  have hfix : ∀ c : Fq, σ (fqMap K₀ c) = fqMap K₀ c := by
    intro c
    show σ (algebraMap (RatFunc Fq) _ _) = _
    rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀, AlgEquiv.commutes]
    rfl
  simp only [ts2bG, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext b
  simp [hfix]

/-- `σ G(α) = G(ρ(σ) α)`. -/
theorem ts2b_map_G_rho (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (α : Fin ψ.r → PowerSeries Fq) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀) (ts2bG ω α) =
      ts2bG ω (Matrix.mulVec (Matrix.of fun j' j => rhoG ψ ω σ j' j) α) := by
  rw [ts2b_map_G]
  have hcol : ∀ j, PowerSeries.mk (fun b => σ (ω j b)) =
      ts2bG ω (fun j' => rhoG ψ ω σ j' j) := fun j =>
    ts2b_mk_coord ψ hs ω hω hωb _ (tateTower_galois ψ (ω j) (hω j) σ)
  simp only [ts2bG] at hcol ⊢
  simp only [hcol, Finset.mul_sum, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply]
  ring

/-- **TS-2b (M-L). The tower map of an `O`-intertwiner.** A nonzero `N` over `O` with
`ρ_λ(σ) N = N ρ_μ(σ)` on `Aut(L̄/K₂)` gives `f(∑_j α_j ω_{μ,j}) = ∑_j (N α)_j ω_{λ,j}`, a nonzero
map `T_T ψ_μ → T_T ψ_λ` with the hypotheses of `H_Tate_nonzero_morphism_fix`. Route: `ω_μ` is an
`O`-basis of `T_T ψ_μ` (`hω`, `hωb`: the `ω_{μ,j,0}` span `ker ψ_{μ,T}` by counting, then
Nakayama level by level), so `tateCoord` is `O`-linear and `tateCoord (σ y) = ρ_μ(σ) tateCoord y`;
`actPS` is a module action commuting with `σ`, `ψ_T` (= action of `t`) and `𝔽_q`; `f ≠ 0` since
the `ω_{λ,j}` are `O`-independent. -/
theorem tower_map_of_intertwiner (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (lam mu : Fin ℓ)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (PowerSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂, rhoMat W σ lam * N = N * rhoMat W σ mu) :
    ∃ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      Set.MapsTo f (TateTower (AlgebraicClosure K₀) (W.ψ mu))
        (TateTower (AlgebraicClosure K₀) (W.ψ lam)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        ∀ y ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), f (x + y) = f x + f y) ∧
      (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        f (towerConst _ c x) = towerConst _ c (f x)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ mu).phiCoeffsG x) =
          mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ lam).phiCoeffsG (f x)) ∧
      (∀ σ ∈ galFix K₂, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        f (fun b => σ (x b)) = fun b => σ (f x b)) ∧
      ∃ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), f x ≠ 0 := by
  classical
  have hωmu : ∀ j, (W.ω mu) j ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu) := W.hω mu
  have hωlam : ∀ j, (W.ω lam) j ∈ TateTower (AlgebraicClosure K₀) (W.ψ lam) := W.hω lam
  let c := tateCoord (W.ψ mu) (W.ω mu)
  let f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀) := fun x b =>
    PowerSeries.coeff b (ts2bG (W.ω lam) (N.mulVec (c x)))
  have hSf : ∀ x, PowerSeries.mk (f x) = ts2bG (W.ω lam) (N.mulVec (c x)) := fun x => by
    ext b; simp [f]
  have hcx : ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), PowerSeries.mk x = ts2bG (W.ω mu) (c x) :=
    fun x hx => ts2b_mk_coord (W.ψ mu) (W.hs mu) (W.ω mu) hωmu (W.hωb mu) x hx
  have hceq : ∀ (y : ℕ → AlgebraicClosure K₀) (α : Fin (W.ψ mu).r → PowerSeries Fq), PowerSeries.mk y = ts2bG (W.ω mu) α → c y = α := fun y α h =>
    ts2b_coord_eq (W.ψ mu) (W.hs mu) (W.ω mu) hωmu (W.hωb mu) y α h
  have hGl : ∀ v : Fin (W.ψ lam).r → PowerSeries Fq, ts2bG (fun j b => evalAdd (Fintype.card Fq) (W.ψ lam).phiCoeffsG ((W.ω lam) j b)) v =
      PowerSeries.X * ts2bG (W.ω lam) v := fun v => by
    simp only [ts2bG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(ts2b_tower_iff (W.ψ lam) ((W.ω lam) j)).1 (hωlam j)]
    ring
  have hfT : ∀ x, f x ∈ TateTower (AlgebraicClosure K₀) (W.ψ lam) := fun x => by
    rw [ts2b_tower_iff, hSf]
    exact (ts2b_evalAdd_G (W.ψ lam) (W.ω lam) _).trans (hGl _)
  have hinj : ∀ x y, PowerSeries.mk (f x) = PowerSeries.mk y → f x = y := fun x y h =>
    ts2b_mk_injective h
  refine ⟨f, fun x _ => hfT x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hc : c (x + y) = c x + c y := hceq _ _ (by
      rw [ts2bG_add, ← hcx x hx, ← hcx y hy]; ext b; simp)
    apply hinj
    rw [hSf, hc, Matrix.mulVec_add, ts2bG_add, ← hSf, ← hSf]
    ext b; simp
  · intro a x hx
    have hc : c (towerConst _ a x) = PowerSeries.C a • c x := hceq _ _ (by
      rw [ts2bG_smul, ← hcx x hx]; ext b; simp [towerConst, PowerSeries.coeff_C_mul, fqMap])
    apply hinj
    rw [hSf, hc, Matrix.mulVec_smul, ts2bG_smul, ← hSf]
    ext b; simp [towerConst, PowerSeries.coeff_C_mul, fqMap]
  · intro x hx
    have hc : c (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ mu).phiCoeffsG x) =
        PowerSeries.X • c x := hceq _ _ (by
      rw [ts2bG_smul, PowerSeries.map_X, ← hcx x hx]
      exact (ts2b_tower_iff (W.ψ mu) x).1 hx)
    apply hinj
    rw [hSf, hc, Matrix.mulVec_smul, ts2bG_smul, PowerSeries.map_X, ← hSf]
    exact ((ts2b_tower_iff (W.ψ lam) (f x)).1 (hfT x)).symm
  · intro σ hσ x hx
    have hc : c (fun b => σ (x b)) = Matrix.mulVec (rhoMat W σ mu) (c x) :=
      hceq _ _ (by
        rw [show rhoMat W σ mu = Matrix.of fun j' j => rhoG (W.ψ mu) (W.ω mu) σ j' j from rfl,
          ← ts2b_map_G_rho (W.ψ mu) (W.hs mu) (W.ω mu) hωmu (W.hωb mu), ← hcx x hx]
        ext b; simp)
    apply hinj
    have h2 : PowerSeries.mk (fun b => σ (f x b)) =
        PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀) (PowerSeries.mk (f x)) := by
      ext b; simp
    rw [h2, hSf, hSf, ts2b_map_G_rho (W.ψ lam) (W.hs lam) (W.ω lam) hωlam (W.hωb lam), hc, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    exact congrArg (fun M => ts2bG (W.ω lam) (Matrix.mulVec M (c x))) (h σ hσ).symm
  · obtain ⟨j0, i0, hji⟩ : ∃ j i, N j i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN (Matrix.ext hc)
    refine ⟨(W.ω mu) i0, hωmu i0, fun h0 => hji ?_⟩
    have hc : c ((W.ω mu) i0) = Pi.single i0 1 := hceq _ _ (by
      simp [ts2bG, Pi.single_apply])
    have h1 : ts2bG (W.ω lam) (N.mulVec (Pi.single i0 1)) = 0 := by
      rw [← hc, ← hSf, h0]; ext b; simp
    have h2 := congrFun (ts2bG_eq_zero (W.ω lam) (W.hωb lam) _ h1) j0
    simpa [Matrix.mulVec_single_one] using h2

/-- Clearing denominators of a Laurent series. -/
theorem exists_mul_single_mem_range (x : LaurentSeries Fq) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∃ y : PowerSeries Fq,
      HahnSeries.ofPowerSeries ℤ Fq y = HahnSeries.single (n : ℤ) 1 * x := by
  classical
  refine ⟨(-x.order).toNat, fun n hn => ?_⟩
  have hk : 0 ≤ (n : ℤ) + x.order := by omega
  refine ⟨PowerSeries.X ^ ((n : ℤ) + x.order).toNat * LaurentSeries.powerSeriesPart x, ?_⟩
  have hs : HahnSeries.single (n : ℤ) (1 : Fq) * x =
      HahnSeries.single ((n : ℤ) + x.order) 1 * (HahnSeries.single (-x.order) 1 * x) := by
    rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, add_neg_cancel_right]
  rw [hs, map_mul, LaurentSeries.ofPowerSeries_powerSeriesPart, HahnSeries.ofPowerSeries_X_pow,
    Int.toNat_of_nonneg hk]

/-- **(S-M) Lemma `twistsep`, `m = 1`, from TS-2a/TS-2b.** -/
theorem twistsep_KT_one (hT : H_Tate.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (lam mu : Fin ℓ) (hne : lam ≠ mu)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (LaurentSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂, rhoKT W σ lam * N = N * rhoKT W σ mu) : False := by
  classical
  -- clear denominators
  have hm : ∀ x : LaurentSeries Fq, ∃ m : ℕ, ∀ n, m ≤ n → ∃ y : PowerSeries Fq,
      HahnSeries.ofPowerSeries ℤ Fq y = HahnSeries.single (n : ℤ) 1 * x :=
    exists_mul_single_mem_range
  choose m hm using hm
  let n := Finset.univ.sup fun ji : Fin (W.ψ lam).r × Fin (W.ψ mu).r => m (N ji.1 ji.2)
  have hn : ∀ j i, ∃ y : PowerSeries Fq,
      HahnSeries.ofPowerSeries ℤ Fq y = HahnSeries.single (n : ℤ) 1 * N j i := fun j i =>
    hm _ n (Finset.le_sup (f := fun ji : Fin (W.ψ lam).r × Fin (W.ψ mu).r => m (N ji.1 ji.2))
      (Finset.mem_univ (j, i)))
  choose N₀' hN₀ using hn
  let N₀ : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (PowerSeries Fq) := N₀'
  let ι := HahnSeries.ofPowerSeries ℤ Fq
  have hinj : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  have hmapN : N₀.map ι = HahnSeries.single (n : ℤ) (1 : Fq) • N := by
    refine Matrix.ext fun j i => ?_
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact hN₀ j i
  have hu : HahnSeries.single (n : ℤ) (1 : Fq) ≠ 0 := by simp
  have hN₀0 : N₀ ≠ 0 := by
    intro h0
    apply hN
    refine Matrix.ext fun j i => ?_
    have := hN₀ j i
    rw [show N₀' j i = 0 from congrFun (congrFun h0 j) i, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hu
  have hrho : ∀ σ ν, (rhoMat W σ ν).map ι = rhoKT W σ ν := fun _ _ => rfl
  have hint : ∀ σ ∈ galFix K₂, rhoMat W σ lam * N₀ = N₀ * rhoMat W σ mu := by
    intro σ hσ
    have h3 : (rhoMat W σ lam * N₀).map ι = (N₀ * rhoMat W σ mu).map ι := by
      rw [Matrix.map_mul, Matrix.map_mul, hrho, hrho, hmapN, Matrix.mul_smul, Matrix.smul_mul,
        h σ hσ]
    refine Matrix.ext fun j i => hinj ?_
    have h4 := congrFun (congrFun h3 j) i
    rwa [Matrix.map_apply, Matrix.map_apply] at h4
  obtain ⟨f, hmaps, hadd, hFq, hT', hGal, hne'⟩ :=
    tower_map_of_intertwiner W K₂ lam mu N₀ hN₀0 hint
  obtain ⟨e, he0, he⟩ := H_Tate_nonzero_morphism_fix hT W.hfg K₂ (W.ψ mu) (W.ψ lam) (W.hs mu)
    (W.hs lam) f hmaps hadd hFq hT' hGal hne'
  have hK := W.hHom mu lam e he
  choose b hb using hK
  have hbm : IsMorphG (W.ψ mu) (W.ψ lam) b := by
    refine ⟨W.hs mu, W.hs lam, ?_, ?_⟩
    · obtain ⟨⟨M, hM⟩, -⟩ := he
      exact ⟨M, fun i hi => (algebraMap K₀ (AlgebraicClosure K₀)).injective
        (by rw [hb, hM i hi, map_zero])⟩
    · funext k
      apply (algebraMap K₀ (AlgebraicClosure K₀)).injective
      have := congrFun he.2 k
      simpa [addCompG, hb, map_sum, map_mul, map_pow] using this
  have := W.hiso mu lam (Ne.symm hne) b hbm
  apply he0
  funext i
  rw [← hb i, this, Pi.zero_apply, map_zero, Pi.zero_apply]

/-! ### TS-3 / TS-4 helpers (opus-ts3)

Route (`PhaseCTwistsepFrob.lean`): a twisted intertwiner gives a Frobenius-semilinear map of Tate
towers, which is a morphism of Tate modules of the `A'`-modules `ψ^{(m)}` and `φ|_{𝔽_q[T^m]}`
(`A' = 𝔽_q[τ]` through the twisted structure `τ ↦ θ^m`); `H_Tate` over the twisted structure
(TS-2a) gives an isogeny, impossible by `frob_isog_false`. -/

/-- `(⊤ : IntermediateField k K₀).FG` also for the twisted structure: `k` is generated by `θ` over
its image `k^m`. -/
theorem frobField_fg (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG) (a : ℕ) :
    (⊤ : IntermediateField (RatFunc Fq) (FrobField Fq K₀ a)).FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let S' : Finset (FrobField Fq K₀ a) := show Finset K₀ from insert (theta Fq K₀) S
  let A : IntermediateField (RatFunc Fq) (FrobField Fq K₀ a) :=
    IntermediateField.adjoin (RatFunc Fq) (S' : Set (FrobField Fq K₀ a))
  have hθA : (show FrobField Fq K₀ a from theta Fq K₀) ∈ A :=
    IntermediateField.subset_adjoin _ _
      (show theta Fq K₀ ∈ (insert (theta Fq K₀) S : Finset K₀) from Finset.mem_insert_self _ _)
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have : ExpChar Fq (ringChar Fq) := ExpChar.prime (twFrob_prime (Fq := Fq))
  have hroot : ∀ c : Fq, ∃ c' : Fq, c' ^ (ringChar Fq ^ a) = c := fun c => by
    obtain ⟨c', hc'⟩ := (bijective_iterateFrobenius Fq (ringChar Fq) a).2 c
    exact ⟨c', by rw [← hc', iterateFrobenius_def]⟩
  -- every element of `k` lands in `A`
  have hpoly : ∀ P : Polynomial Fq,
      (algebraMap (RatFunc Fq) K₀ (algebraMap (Polynomial Fq) (RatFunc Fq) P) :
        FrobField Fq K₀ a) ∈ A := by
    intro P
    induction P using Polynomial.induction_on with
    | C c =>
      obtain ⟨c', hc'⟩ := hroot c
      have h1 : (algebraMap (RatFunc Fq) K₀ (algebraMap (Polynomial Fq) (RatFunc Fq)
          (Polynomial.C c)) : FrobField Fq K₀ a) = algebraMap (RatFunc Fq) (FrobField Fq K₀ a)
            (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c')) := by
        show _ = twFrob (Fq := Fq) K₀ a _
        rw [twFrob_apply, ← map_pow, ← map_pow, ← map_pow, hc']
      rw [h1]
      exact IntermediateField.algebraMap_mem A _
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact add_mem hP hQ
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ih ?_
      rw [RatFunc.algebraMap_X]
      exact hθA
  have hk : ∀ x : RatFunc Fq, (algebraMap (RatFunc Fq) K₀ x : FrobField Fq K₀ a) ∈ A := by
    intro x
    rw [← RatFunc.num_div_denom x, map_div₀]
    exact div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (RatFunc Fq) K₀ :=
    Subfield.toIntermediateField (show Subfield K₀ from A.toSubfield) hk
  have hle : (⊤ : IntermediateField (RatFunc Fq) K₀) ≤ A' := by
    rw [← hS]
    refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    have h1 : x ∈ (insert (theta Fq K₀) S : Finset K₀) :=
      Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)
    have : (show FrobField Fq K₀ a from x) ∈ (S' : Set (FrobField Fq K₀ a)) := h1
    have h2 : (show FrobField Fq K₀ a from x) ∈ A := IntermediateField.subset_adjoin (RatFunc Fq) _ this
    exact h2
  refine ⟨S', eq_top_iff.2 fun x _ => ?_⟩
  have hx : (show K₀ from x) ∈ A' := hle IntermediateField.mem_top
  exact hx

/-- **(M) No twisted tower map, twist on the source.** A nonzero additive Galois-equivariant
`g : T_T ψ → T_T φ` with `g(c y) = c^m g(y)` and `g ∘ ψ_T = φ_T^{∘m} ∘ g` is impossible when
`E_ψ` is separable (`m = p^a > 1`). Route: `f(Y) = (g(Y^{1/m})_{mb+m-1})_b` is a morphism of Tate
modules `T(ψ^{(m)}) → T(φ|_{𝔽_q[T^m]})`; TS-2a over `FrobField` and `frob_isog_false`. -/
theorem no_frob_tower_map_right (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (ψ φ : DrinfeldData Fq K₀) (hψ : ψ.s = 1) (hφ : φ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀, IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ)) (a : ℕ) (ha : 0 < a)
    (g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀))
    (hmaps : Set.MapsTo g (TateTower (AlgebraicClosure K₀) ψ) (TateTower (AlgebraicClosure K₀) φ))
    (hadd : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ,
      g (x + y) = g x + g y)
    (hFq : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ,
      g (towerConst _ c x) = towerConst _ (c ^ (ringChar Fq ^ a)) (g x))
    (hT' : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ,
      g (mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG x) = fun b =>
        (fun z => evalAdd (Fintype.card Fq) φ.phiCoeffsG z)^[ringChar Fq ^ a] (g x b))
    (hGal : ∀ σ ∈ galFix K₂, ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ,
      g (fun b => σ (x b)) = fun b => σ (g x b))
    (hne : ∃ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x ≠ 0) : False := by
  classical
  have hm0 : 0 < ringChar Fq ^ a := pow_pos (twFrob_prime (Fq := Fq)).pos a
  let rt : AlgebraicClosure K₀ → AlgebraicClosure K₀ := frobRoot (Fq := Fq) K₀ a
  have rt_mul : ∀ x y, rt (x * y) = rt x * rt y := frobRoot_mul a
  have rt_add : ∀ x y, rt (x + y) = rt x + rt y := frobRoot_add a
  have rt_tw : ∀ x, rt (twFrob (Fq := Fq) (AlgebraicClosure K₀) a x) = x := frobRoot_twFrob a
  have tw_rt : ∀ x, twFrob (Fq := Fq) (AlgebraicClosure K₀) a (rt x) = x := twFrob_frobRoot a
  have rt_gal : ∀ (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) x, rt (σ x) = σ (rt x) :=
    frobRoot_galois a
  let f : (ℕ → AlgebraicClosure (FrobField Fq K₀ a)) → (ℕ → AlgebraicClosure (FrobField Fq K₀ a)) :=
    fun Y b => g (fun c => rt (Y c)) (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1))
  let K₂' : IntermediateField (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a)) := K₂
  haveI : FiniteDimensional (FrobField Fq K₀ a) K₂' := ‹FiniteDimensional K₀ K₂›
  have hz : ∀ Y ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a),
      (fun c => rt (Y c)) ∈ TateTower (AlgebraicClosure K₀) ψ := fun Y hY =>
    (mem_tower_twist ψ a Y).1 hY
  have hmaps' : Set.MapsTo f (TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a))
      (TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a)) := by
    intro Y hY
    have hgz := hmaps (hz Y hY)
    refine (mem_tower_restr φ a (f Y)).2 ⟨?_, fun b => ?_⟩
    · exact tower_iter_zero hgz (by omega)
    · show (fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[ringChar Fq ^ a]
        (g (fun c => rt (Y c)) (ringChar Fq ^ a * (b + 1) + (ringChar Fq ^ a - 1))) =
          g (fun c => rt (Y c)) (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1))
      rw [show ringChar Fq ^ a * (b + 1) + (ringChar Fq ^ a - 1) =
        (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1)) + ringChar Fq ^ a by ring]
      exact tower_iter hgz _ _
  have hadd' : ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a),
      ∀ y ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a), f (x + y) = f x + f y := by
    intro Y hY Y' hY'
    funext b
    have h1 : (fun c => rt ((Y + Y') c)) = (fun c => rt (Y c)) + (fun c => rt (Y' c)) :=
      funext fun c => rt_add _ _
    show g (fun c => rt ((Y + Y') c)) _ = g (fun c => rt (Y c)) _ + g (fun c => rt (Y' c)) _
    rw [h1, hadd _ (hz Y hY) _ (hz Y' hY')]
    rfl
  have hFq' : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a),
      f (towerConst _ c x) = towerConst _ c (f x) := by
    intro c Y hY
    have hu : (show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
        (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) =
        twFrob (Fq := Fq) (AlgebraicClosure K₀) a
          (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq) c)) :=
      algebraMap_frobClosure a _
    have h1 : (fun c' => frobRoot (Fq := Fq) K₀ a
        (show AlgebraicClosure K₀ from towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c Y c')) =
        towerConst (AlgebraicClosure K₀) c (fun c' => rt (Y c')) :=
      funext fun c' => by
        show rt ((show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
          (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) * (show AlgebraicClosure K₀ from Y c')) = _
        rw [hu, rt_mul, rt_tw]
        rfl
    funext b
    show g (fun c' => frobRoot (Fq := Fq) K₀ a
        (show AlgebraicClosure K₀ from towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c Y c')) _ =
      (show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
        (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) *
          g (fun c' => rt (Y c')) _
    rw [h1, hFq c _ (hz Y hY), hu, twFrob_apply]
    show (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq)
      (c ^ ringChar Fq ^ a))) * _ = _
    rw [map_pow, map_pow]
  have hT'' : ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a),
      f (mapPoly (Fq := Fq) (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a).phiCoeffsG x) =
        mapPoly (Fq := Fq) (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a).phiCoeffsG (f x) := by
    intro Y hY
    have h1 : (fun c => rt (show AlgebraicClosure K₀ from
        evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
          (Fintype.card Fq) (twistData ψ a).phiCoeffsG (Y c))) =
        mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG
          (fun c => rt (Y c)) :=
      funext fun c => by
        have hYc : (show AlgebraicClosure K₀ from Y c) = twFrob (Fq := Fq) (AlgebraicClosure K₀) a
            (rt (Y c)) := (tw_rt (Y c)).symm
        have := evalAdd_twistData ψ a (rt (Y c))
        rw [← hYc] at this
        rw [this, rt_tw]
        rfl
    funext b
    show g (fun c => rt (show AlgebraicClosure K₀ from
        evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
          (Fintype.card Fq) (twistData ψ a).phiCoeffsG (Y c))) _ =
      (show AlgebraicClosure K₀ from evalAdd (K₀ := FrobField Fq K₀ a)
        (Ω := AlgebraicClosure (FrobField Fq K₀ a)) (Fintype.card Fq) (restrData φ a).phiCoeffsG
          (f Y b))
    rw [h1, hT' _ (hz Y hY), evalAdd_restrData]
  have hGal' : ∀ σ ∈ galFix K₂', ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a),
      f (fun b => σ (x b)) = fun b => σ (f x b) := by
    intro σ hσ Y hY
    let σ' : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ := σ
    have hσ' : σ' ∈ galFix K₂ := hσ
    have h1 : (fun c => rt (σ' (Y c))) =
        fun c => σ' (rt (Y c)) :=
      funext fun c => rt_gal σ' _
    funext b
    show g (fun c => rt (σ' (Y c))) _ =
      σ' (g (fun c => rt (Y c)) _)
    rw [h1, hGal σ' hσ' _ (hz Y hY)]
  have hne' : ∃ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a), f x ≠ 0 := by
    obtain ⟨x, hx, hgx⟩ := hne
    let Y : ℕ → AlgebraicClosure K₀ := fun c => twFrob (Fq := Fq) (AlgebraicClosure K₀) a (x c)
    have hY : (fun c => rt (Y c)) = x := funext fun c => rt_tw _
    refine ⟨Y, (mem_tower_twist ψ a Y).2 (by rw [hY]; exact hx), fun h0 => hgx ?_⟩
    have hgxt := hmaps hx
    funext c
    have h2 := congrFun h0 c
    change g (fun c => rt (Y c)) (ringChar Fq ^ a * c + (ringChar Fq ^ a - 1)) = 0 at h2
    rw [hY] at h2
    obtain ⟨j, hj⟩ : ∃ j, ringChar Fq ^ a * c + (ringChar Fq ^ a - 1) = c + j :=
      ⟨ringChar Fq ^ a * c + (ringChar Fq ^ a - 1) - c, by
        have : c ≤ ringChar Fq ^ a * c := Nat.le_mul_of_pos_left c hm0
        omega⟩
    rw [hj] at h2
    rw [Pi.zero_apply, ← tower_iter hgxt j c, h2, kum_iter_zero]


  obtain ⟨e, he0, he⟩ := H_Tate_nonzero_morphism_fix hT (K₀ := FrobField Fq K₀ a)
    (frobField_fg hfg a) K₂' (twistData ψ a) (restrData φ a) hψ rfl f hmaps' hadd' hFq' hT'' hGal' hne'
  refine frob_isog_false ψ φ hψ hHom hsep ha e he0 (Or.inl ⟨hψ, rfl, he.1, ?_⟩)
  have hs1 : (twistData (bcData ψ) a).phiCoeffsG = fun j =>
      algebraMap (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a))
        ((twistData ψ a).phiCoeffsG j) := funext fun j => by
    show ((twistData (bcData ψ) a).phiCoeffsG j : AlgebraicClosure K₀) =
      algebraMap K₀ (AlgebraicClosure K₀) ((twistData ψ a).phiCoeffsG j : K₀)
    rw [twistData_phi, twistData_phi, bcData_phi, twFrob_algebraMap]
  have hs2 : (restrData (bcData φ) a).phiCoeffsG = fun j =>
      algebraMap (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a))
        ((restrData φ a).phiCoeffsG j) := funext fun j => by
    show ((restrData (bcData φ) a).phiCoeffsG j : AlgebraicClosure K₀) =
      algebraMap K₀ (AlgebraicClosure K₀) ((restrData φ a).phiCoeffsG j : K₀)
    have hb : (bcData φ).phiCoeffsG = fun i => algebraMap K₀ (AlgebraicClosure K₀)
        (φ.phiCoeffsG i) := funext (bcData_phi φ)
    rw [restrData_phi, restrData_phi, addCompPowG_ringHom, ← hb]
  rw [hs1, hs2]
  exact he.2

/-- **(M) No twisted tower map, twist on the target.** A nonzero additive Galois-equivariant
`g : T_T φ → T_T ψ` with `g(c^m y) = c g(y)` and `g ∘ φ_T^{∘m} = ψ_T ∘ g` is impossible when
`E_ψ` is separable (`m = p^a > 1`). Route: `f(X) = g(X̃)^m`, `X̃` the tower of `φ` with
`X̃_{mb+m-1} = X_b`, is a morphism `T(φ|_{𝔽_q[T^m]}) → T(ψ^{(m)})`; TS-2a over `FrobField` and
`frob_isog_false`. -/
theorem no_frob_tower_map_left (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (ψ φ : DrinfeldData Fq K₀) (hψ : ψ.s = 1) (hφ : φ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀, IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ)) (a : ℕ) (ha : 0 < a)
    (g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀))
    (hmaps : Set.MapsTo g (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ))
    (hadd : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
      g (x + y) = g x + g y)
    (hFq : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      g (towerConst _ (c ^ (ringChar Fq ^ a)) x) = towerConst _ c (g x))
    (hT' : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      g (fun b => (fun z => evalAdd (Fintype.card Fq) φ.phiCoeffsG z)^[ringChar Fq ^ a] (x b)) =
        mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (g x))
    (hGal : ∀ σ ∈ galFix K₂, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      g (fun b => σ (x b)) = fun b => σ (g x b))
    (hne : ∃ x ∈ TateTower (AlgebraicClosure K₀) φ, g x ≠ 0) : False := by
  classical
  have hm0 : 0 < ringChar Fq ^ a := pow_pos (twFrob_prime (Fq := Fq)).pos a
  let F : AlgebraicClosure K₀ → AlgebraicClosure K₀ := fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w
  let U : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀) := unsubT F (ringChar Fq ^ a)
  let tw : AlgebraicClosure K₀ → AlgebraicClosure K₀ := twFrob (Fq := Fq) (AlgebraicClosure K₀) a
  have tw_add : ∀ x y, tw (x + y) = tw x + tw y := map_add _
  have tw_mul : ∀ x y, tw (x * y) = tw x * tw y := map_mul _
  let rt : AlgebraicClosure K₀ → AlgebraicClosure K₀ := frobRoot (Fq := Fq) K₀ a
  have rt_tw : ∀ x, rt (tw x) = x := frobRoot_twFrob a
  let f : (ℕ → AlgebraicClosure (FrobField Fq K₀ a)) → (ℕ → AlgebraicClosure (FrobField Fq K₀ a)) :=
    fun X b => tw (g (U X) b)
  let K₂' : IntermediateField (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a)) := K₂
  haveI : FiniteDimensional (FrobField Fq K₀ a) K₂' := ‹FiniteDimensional K₀ K₂›
  have hU : ∀ X ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
      U X ∈ TateTower (AlgebraicClosure K₀) φ := fun X hX => by
    obtain ⟨h0, h1⟩ := (mem_tower_restr φ a X).1 hX
    exact ⟨unsubT_zero F hm0 X h0, fun c => unsubT_succ F hm0 X h1 c⟩
  have hmaps' : Set.MapsTo f (TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a))
      (TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a)) := by
    intro X hX
    refine (mem_tower_twist ψ a (f X)).2 ?_
    have : (fun c => rt (f X c)) = g (U X) := funext fun c => rt_tw _
    rw [this]
    exact hmaps (hU X hX)
  have hadd' : ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
      ∀ y ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
        f (x + y) = f x + f y := by
    intro X hX X' hX'
    have hUa : U (X + X') = U X + U X' := unsubT_add F _ (kum_evalAdd_add φ) X X'
    funext b
    show tw (g (U (X + X')) b) = tw (g (U X) b) + tw (g (U X') b)
    rw [hUa, hadd _ (hU X hX) _ (hU X' hX'), Pi.add_apply, tw_add]
  have hFq' : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
      f (towerConst _ c x) = towerConst _ c (f x) := by
    intro c X hX
    have hu : (show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
        (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) =
        tw (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq) c)) :=
      algebraMap_frobClosure a _
    have hu' : tw (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq) c)) =
        algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
          (algebraMap Fq (RatFunc Fq) (c ^ ringChar Fq ^ a)) := by
      show twFrob (Fq := Fq) (AlgebraicClosure K₀) a _ = _
      rw [twFrob_apply, map_pow, map_pow]
    let G : AlgebraicClosure K₀ → AlgebraicClosure K₀ := fun x =>
      algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq)
        (c ^ ringChar Fq ^ a)) * x
    have hX1 : (show ℕ → AlgebraicClosure K₀ from
        towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c X) = fun b => G (X b) :=
      funext fun b => by
        show (show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
          (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) *
            (show AlgebraicClosure K₀ from X b) = _
        rw [hu, hu']
    have hUc : U (towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c X) =
        towerConst (AlgebraicClosure K₀) (c ^ ringChar Fq ^ a) (U X) := by
      show unsubT F _ (show ℕ → AlgebraicClosure K₀ from
        towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c X) = _
      rw [hX1, unsubT_map F G _ X (fun x => (kum_iter_smul φ 1 _ x).symm)]
      rfl
    funext b
    show tw (g (U (towerConst (AlgebraicClosure (FrobField Fq K₀ a)) c X)) b) =
      (show AlgebraicClosure K₀ from algebraMap (RatFunc Fq)
        (AlgebraicClosure (FrobField Fq K₀ a)) (algebraMap Fq (RatFunc Fq) c)) * tw (g (U X) b)
    rw [hUc, hFq _ _ (hU X hX), hu]
    exact tw_mul _ _
  have hT'' : ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
      f (mapPoly (Fq := Fq) (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a).phiCoeffsG x) =
        mapPoly (Fq := Fq) (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a).phiCoeffsG (f x) := by
    intro X hX
    have hX1 : (show ℕ → AlgebraicClosure K₀ from fun b => evalAdd (K₀ := FrobField Fq K₀ a)
        (Ω := AlgebraicClosure (FrobField Fq K₀ a)) (Fintype.card Fq) (restrData φ a).phiCoeffsG
          (X b)) = fun b => F^[ringChar Fq ^ a] (X b) :=
      funext fun b => evalAdd_restrData φ a (X b)
    have hUT : U (fun b => evalAdd (K₀ := FrobField Fq K₀ a)
        (Ω := AlgebraicClosure (FrobField Fq K₀ a)) (Fintype.card Fq) (restrData φ a).phiCoeffsG
          (X b)) = fun c => F^[ringChar Fq ^ a] (U X c) := by
      show unsubT F _ _ = _
      rw [hX1, unsubT_map F (F^[ringChar Fq ^ a]) _ X
        (fun x => (Function.iterate_succ_apply F _ x).symm.trans (Function.iterate_succ_apply' F _ x))]
    funext b
    show tw (g (U (fun b => evalAdd (K₀ := FrobField Fq K₀ a)
        (Ω := AlgebraicClosure (FrobField Fq K₀ a)) (Fintype.card Fq) (restrData φ a).phiCoeffsG
          (X b))) b) = (show AlgebraicClosure K₀ from evalAdd (K₀ := FrobField Fq K₀ a)
        (Ω := AlgebraicClosure (FrobField Fq K₀ a)) (Fintype.card Fq) (twistData ψ a).phiCoeffsG
          (twFrob (Fq := Fq) (AlgebraicClosure K₀) a (g (U X) b) :
            AlgebraicClosure (FrobField Fq K₀ a)))
    rw [hUT, evalAdd_twistData, hT' _ (hU X hX)]
    rfl
  have hGal' : ∀ σ ∈ galFix K₂', ∀ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a),
      f (fun b => σ (x b)) = fun b => σ (f x b) := by
    intro σ hσ X hX
    let σ' : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ := σ
    have hσ' : σ' ∈ galFix K₂ := hσ
    have hUs : U (fun b => σ' (X b)) = fun c => σ' (U X c) :=
      unsubT_map F σ' _ X (fun x => (kum_evalAdd_alg φ σ' x).symm)
    funext b
    show tw (g (U (fun b => σ' (X b))) b) = σ' (tw (g (U X) b))
    rw [hUs, hGal σ' hσ' _ (hU X hX)]
    show twFrob (Fq := Fq) (AlgebraicClosure K₀) a _ = σ' (twFrob (Fq := Fq) (AlgebraicClosure K₀) a _)
    rw [twFrob_apply, twFrob_apply, map_pow]
  have hne' : ∃ x ∈ TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a), f x ≠ 0 := by
    obtain ⟨x, hx, hgx⟩ := hne
    let X : ℕ → AlgebraicClosure K₀ := fun b => x (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1))
    have hUX : U X = x := unsubT_of_tower F hm0 x hx.2
    refine ⟨X, (mem_tower_restr φ a X).2 ⟨?_, fun b => ?_⟩, fun h0 => hgx ?_⟩
    · exact tower_iter_zero hx (by omega)
    · show F^[ringChar Fq ^ a] (x (ringChar Fq ^ a * (b + 1) + (ringChar Fq ^ a - 1))) =
        x (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1))
      rw [show ringChar Fq ^ a * (b + 1) + (ringChar Fq ^ a - 1) =
        (ringChar Fq ^ a * b + (ringChar Fq ^ a - 1)) + ringChar Fq ^ a by ring]
      exact tower_iter hx _ _
    · funext b
      have h2 := congrFun h0 b
      change tw (g (U X) b) = 0 at h2
      rw [hUX] at h2
      exact (twFrob (Fq := Fq) (AlgebraicClosure K₀) a).injective (h2.trans (map_zero _).symm)
  obtain ⟨e, he0, he⟩ := H_Tate_nonzero_morphism_fix hT (K₀ := FrobField Fq K₀ a)
    (frobField_fg hfg a) K₂' (restrData φ a) (twistData ψ a) rfl hψ f hmaps' hadd' hFq' hT''
      hGal' hne'
  refine frob_isog_false ψ φ hψ hHom hsep ha e he0 (Or.inr ⟨rfl, hψ, he.1, ?_⟩)
  have hs1 : (twistData (bcData ψ) a).phiCoeffsG = fun j =>
      algebraMap (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a))
        ((twistData ψ a).phiCoeffsG j) := funext fun j => by
    show ((twistData (bcData ψ) a).phiCoeffsG j : AlgebraicClosure K₀) =
      algebraMap K₀ (AlgebraicClosure K₀) ((twistData ψ a).phiCoeffsG j : K₀)
    rw [twistData_phi, twistData_phi, bcData_phi, twFrob_algebraMap]
  have hs2 : (restrData (bcData φ) a).phiCoeffsG = fun j =>
      algebraMap (FrobField Fq K₀ a) (AlgebraicClosure (FrobField Fq K₀ a))
        ((restrData φ a).phiCoeffsG j) := funext fun j => by
    show ((restrData (bcData φ) a).phiCoeffsG j : AlgebraicClosure K₀) =
      algebraMap K₀ (AlgebraicClosure K₀) ((restrData φ a).phiCoeffsG j : K₀)
    have hb : (bcData φ).phiCoeffsG = fun i => algebraMap K₀ (AlgebraicClosure K₀)
        (φ.phiCoeffsG i) := funext (bcData_phi φ)
    rw [restrData_phi, restrData_phi, addCompPowG_ringHom, ← hb]
  rw [hs1, hs2]
  exact he.2

/-! #### Tate coordinates (copies of `PhaseCZariski` lemmas, which import this file) -/

theorem twActPS_zero_left (ψ : DrinfeldData Fq K₀) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ 0 y = 0 := by
  funext n
  simp [actPS]

theorem twTateComb_add (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α + β) = tateComb ψ ω α + tateComb ψ ω β := by
  simp only [tateComb, Pi.add_apply, actPS_add_left, Finset.sum_add_distrib]

theorem twTateComb_sub (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α - β) = tateComb ψ ω α - tateComb ψ ω β := by
  rw [eq_sub_iff_add_eq, ← twTateComb_add, sub_add_cancel]

theorem twTateComb_eq_zero (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (α : Fin r → PowerSeries Fq) (h : tateComb ψ ω α = 0) : α = 0 := by
  have key : ∀ i, ∀ j, PowerSeries.coeff i (α j) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hi := congrFun h i
      simp only [tateComb, Finset.sum_apply, Pi.zero_apply, actPS] at hi
      have : (fun j => PowerSeries.coeff i (α j)) = 0 := by
        apply hωb
        rw [← hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · congr 1
          have := tower_iter (hω j) i 0
          simpa using this.symm
        · intro i' hi'
          rw [ih i' (Finset.mem_range.1 hi') j]
          simp
      exact fun j => congrFun this j
  funext j
  ext i
  simp [key i j]

theorem twTateCoord_eq (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {α : Fin r → PowerSeries Fq} {y : ℕ → AlgebraicClosure K₀} (h : tateComb ψ ω α = y) :
    tateCoord ψ ω y = α := by
  have hex : ∃ α, tateComb ψ ω α = y := ⟨α, h⟩
  unfold tateCoord
  rw [dif_pos hex]
  exact sub_eq_zero.1 (twTateComb_eq_zero ψ ω hω hωb _
    (by rw [twTateComb_sub, hex.choose_spec, h, sub_self]))

theorem twTateComb_single (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (j : Fin r) : tateComb ψ ω (fun i => if i = j then 1 else 0) = ω j := by
  unfold tateComb
  rw [Finset.sum_eq_single j]
  · simp [actPS_one]
  · intro i _ hi
    simp [hi, twActPS_zero_left]
  · simp

theorem twTateComb_mem (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (α : Fin r → PowerSeries Fq) :
    tateComb ψ ω α ∈ TateTower (AlgebraicClosure K₀) ψ := by
  unfold tateComb
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨?_, fun b => ?_⟩
    · show evalAdd _ _ (0 : AlgebraicClosure K₀) = 0
      exact kum_evalAdd_zero ψ
    · show evalAdd _ _ (0 : AlgebraicClosure K₀) = 0
      exact kum_evalAdd_zero ψ
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact tateTower_add (actPS_mem ψ _ (hω j)) ih

/-- **(S)** Constants act through `towerConst` on combinations. -/
theorem twTateComb_C (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (c : Fq) (α : Fin r → PowerSeries Fq) :
    tateComb ψ ω (fun j => PowerSeries.C c * α j) =
      towerConst (AlgebraicClosure K₀) c (tateComb ψ ω α) := by
  have hC : ∀ z : ℕ → AlgebraicClosure K₀, actPS (AlgebraicClosure K₀) ψ (PowerSeries.C c) z =
      towerConst (AlgebraicClosure K₀) c z := fun z => by
    funext b
    simp only [actPS, towerConst]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [PowerSeries.coeff_C, hj]
    · simp
  funext b
  simp only [tateComb, Finset.sum_apply, towerConst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [actPS_mul _ _ (hω j), hC]
  rfl

/-- **(S)** `T^k` acts as `ψ_T^{∘k}` on combinations. -/
theorem twTateComb_X_pow (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (k : ℕ) (α : Fin r → PowerSeries Fq) :
    tateComb ψ ω (fun j => PowerSeries.X ^ k * α j) = fun b =>
      (fun z => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[k] (tateComb ψ ω α b) := by
  funext b
  simp only [tateComb, Finset.sum_apply, kum_iter_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [actPS_mul _ _ (hω j), actPS_X_pow (actPS_mem ψ _ (hω j))]

/-- **(M) Galois action on combinations** (`ω` an `O`-basis: `tate_repr`): `σ(∑ α_j ω_j) =
∑ (ρ(σ) α)_j ω_j`, `ρ = rhoG`. Route: `σ` commutes with `actPS` (it fixes `𝔽_q` and commutes with
`ψ_T`), `σ ω_j = ∑_{j'} ρ_{j'j} ω_{j'}` (`tateTower_galois`, `tate_repr`, `rtg_tateComb_coord`),
`actPS_mul`, `actPS_add_right`. -/
theorem twTateComb_galois (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (α : Fin ψ.r → PowerSeries Fq) :
    (fun b => σ (tateComb ψ ω α b)) =
      tateComb ψ ω (Matrix.mulVec (Matrix.of fun j' j => rhoG ψ ω σ j' j) α) := by
  classical
  -- `σ` commutes with `actPS`
  have hiter : ∀ (k : ℕ) (w : AlgebraicClosure K₀),
      σ ((fun z => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[k] w) =
        (fun z => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[k] (σ w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (kum_evalAdd_alg ψ σ _).symm
  have hconst : ∀ c : Fq, σ (algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) c)) =
        algebraMap (RatFunc Fq) (AlgebraicClosure K₀) (algebraMap Fq (RatFunc Fq) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ (AlgebraicClosure K₀), AlgEquiv.commutes]
  have hact : ∀ (β : PowerSeries Fq) (z : ℕ → AlgebraicClosure K₀),
      (fun b => σ (actPS (AlgebraicClosure K₀) ψ β z b)) =
        actPS (AlgebraicClosure K₀) ψ β (fun b => σ (z b)) := by
    intro β z
    funext b
    simp only [actPS, map_sum, map_mul, hconst, hiter]
  -- `σ ω_j` in the basis
  have hσω : ∀ j, (fun b => σ (ω j b)) =
      ∑ j', actPS (AlgebraicClosure K₀) ψ (rhoG ψ ω σ j' j) (ω j') := fun j =>
    (rtg_tateComb_coord ψ ω _ (tate_repr ψ hs ω hω hωb _ (tateTower_galois ψ _ (hω j) σ))).symm
  have hsumσ : ∀ (s : Finset (Fin ψ.r)) (F : Fin ψ.r → ℕ → AlgebraicClosure K₀),
      (fun b => σ ((∑ j ∈ s, F j) b)) = ∑ j ∈ s, fun b => σ (F j b) := by
    intro s F
    funext b
    simp only [Finset.sum_apply, map_sum]
  have hactsum : ∀ (β : PowerSeries Fq) (s : Finset (Fin ψ.r))
      (F : Fin ψ.r → ℕ → AlgebraicClosure K₀),
      actPS (AlgebraicClosure K₀) ψ β (∑ j ∈ s, F j) =
        ∑ j ∈ s, actPS (AlgebraicClosure K₀) ψ β (F j) := by
    intro β s F
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact actPS_zero_right (Ω := AlgebraicClosure K₀) ψ β
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, actPS_add_right, ih]
  have hsumleft : ∀ (s : Finset (Fin ψ.r)) (β : Fin ψ.r → PowerSeries Fq)
      (z : ℕ → AlgebraicClosure K₀),
      actPS (AlgebraicClosure K₀) ψ (∑ j ∈ s, β j) z =
        ∑ j ∈ s, actPS (AlgebraicClosure K₀) ψ (β j) z := by
    intro s β z
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact twActPS_zero_left ψ z
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, actPS_add_left, ih]
  unfold tateComb
  rw [hsumσ]
  simp only [hact, hσω, hactsum]
  simp only [← actPS_mul _ _ (hω _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← hsumleft]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **(M) The tower map of a target-twisted `O`-intertwiner.** `ρ_λ N = N ρ_μ^{(m)}` over `O`
gives `g(y) = ∑_j (N α(y)^{(m)})_j ω_{λ,j}`, `α(y)` the Tate coordinates of `y ∈ T_T ψ_μ`, with
the hypotheses of `no_frob_tower_map_right` (`ψ = ψ_μ`, `φ = ψ_λ`). -/
theorem tower_map_twist_right (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (lam mu : Fin ℓ) (a : ℕ)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (PowerSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂,
      rhoMat W σ lam * N = N * (rhoMat W σ mu).map (· ^ (ringChar Fq ^ a))) :
    ∃ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      Set.MapsTo g (TateTower (AlgebraicClosure K₀) (W.ψ mu))
        (TateTower (AlgebraicClosure K₀) (W.ψ lam)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        ∀ y ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), g (x + y) = g x + g y) ∧
      (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (towerConst _ c x) = towerConst _ (c ^ (ringChar Fq ^ a)) (g x)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ mu).phiCoeffsG x) = fun b =>
          (fun z => evalAdd (Fintype.card Fq) (W.ψ lam).phiCoeffsG z)^[ringChar Fq ^ a]
            (g x b)) ∧
      (∀ σ ∈ galFix K₂, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (fun b => σ (x b)) = fun b => σ (g x b)) ∧
      ∃ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), g x ≠ 0 := by
  classical
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have : CharP (PowerSeries Fq) (ringChar Fq) :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := Fq)) _
  have : ExpChar (PowerSeries Fq) (ringChar Fq) := ExpChar.prime (twFrob_prime (Fq := Fq))
  let fr : PowerSeries Fq →+* PowerSeries Fq := iterateFrobenius (PowerSeries Fq) (ringChar Fq) a
  have hfr : ∀ x, fr x = x ^ (ringChar Fq ^ a) := fun x => iterateFrobenius_def _ _ _
  let ψμ := W.ψ mu
  let ωμ := W.ω mu
  let α : (ℕ → AlgebraicClosure K₀) → Fin (W.ψ mu).r → PowerSeries Fq := tateCoord ψμ ωμ
  let β : (ℕ → AlgebraicClosure K₀) → Fin (W.ψ lam).r → PowerSeries Fq :=
    fun y => N.mulVec (fun j => fr (α y j))
  have hrepr : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψμ, tateComb ψμ ωμ (α y) = y := fun y hy =>
    rtg_tateComb_coord ψμ ωμ y (tate_repr ψμ (W.hs mu) ωμ (W.hω mu) (W.hωb mu) y hy)
  have huniq : ∀ {a' : Fin (W.ψ mu).r → PowerSeries Fq} {y}, tateComb ψμ ωμ a' = y → α y = a' :=
    fun h => twTateCoord_eq ψμ ωμ (W.hω mu) (W.hωb mu) h
  have hα_add : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ, ∀ y ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (x + y) = α x + α y := fun x hx y hy =>
    huniq (by rw [twTateComb_add, hrepr x hx, hrepr y hy])
  have hα_C : ∀ (c : Fq), ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (towerConst _ c x) = fun j => PowerSeries.C c * α x j := fun c x hx =>
    huniq (by rw [twTateComb_C ψμ ωμ (W.hω mu), hrepr x hx])
  have hα_T : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψμ.phiCoeffsG x) =
        fun j => PowerSeries.X ^ 1 * α x j := fun x hx =>
    huniq (by rw [twTateComb_X_pow ψμ ωμ (W.hω mu), hrepr x hx]; rfl)
  have hα_σ : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
      ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
        α (fun b => σ (x b)) = (rhoMat W σ mu).mulVec (α x) := fun σ x hx =>
    huniq (by
      rw [show rhoMat W σ mu = Matrix.of fun j' j => rhoG ψμ ωμ σ j' j from rfl,
        ← twTateComb_galois ψμ (W.hs mu) ωμ (W.hω mu) (W.hωb mu) σ, hrepr x hx])
  refine ⟨fun y => tateComb (W.ψ lam) (W.ω lam) (β y), fun y _ =>
    twTateComb_mem _ _ (W.hω lam) _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    show tateComb _ _ (N.mulVec (fun j => fr (α (x + y) j))) = _
    rw [hα_add x hx y hy, ← twTateComb_add]
    congr 1
    rw [← Matrix.mulVec_add]
    congr 1
    funext j
    simp only [Pi.add_apply, map_add]
  · intro c x hx
    show tateComb _ _ (N.mulVec (fun j => fr (α (towerConst _ c x) j))) = _
    rw [hα_C c x hx, ← twTateComb_C _ _ (W.hω lam)]
    congr 1
    have h1 : (fun j => fr (PowerSeries.C c * α x j)) =
        PowerSeries.C (c ^ ringChar Fq ^ a) • fun j => fr (α x j) := by
      funext j
      simp only [map_mul, Pi.smul_apply, smul_eq_mul, hfr]
      rw [mul_pow, ← map_pow]
    rw [h1, Matrix.mulVec_smul]
    rfl
  · intro x hx
    show tateComb _ _ (N.mulVec (fun j => fr (α (mapPoly (Fq := Fq) _ ψμ.phiCoeffsG x) j))) = _
    rw [hα_T x hx, ← twTateComb_X_pow _ _ (W.hω lam)]
    congr 1
    have h1 : (fun j => fr (PowerSeries.X ^ 1 * α x j)) =
        (PowerSeries.X ^ ringChar Fq ^ a : PowerSeries Fq) • fun j => fr (α x j) := by
      funext j
      simp only [map_mul, Pi.smul_apply, smul_eq_mul, hfr, pow_one]
      rw [mul_pow]
    rw [h1, Matrix.mulVec_smul]
    rfl
  · intro σ hσ x hx
    show tateComb _ _ (N.mulVec (fun j => fr (α (fun b => σ (x b)) j))) = _
    rw [hα_σ σ x hx, twTateComb_galois _ (W.hs lam) _ (W.hω lam) (W.hωb lam)]
    congr 1
    have h1 : (fun j => fr ((rhoMat W σ mu).mulVec (α x) j)) =
        ((rhoMat W σ mu).map (· ^ (ringChar Fq ^ a))).mulVec (fun j => fr (α x j)) := by
      have := RingHom.map_mulVec fr (rhoMat W σ mu) (α x)
      have hmap : (rhoMat W σ mu).map fr = (rhoMat W σ mu).map (· ^ (ringChar Fq ^ a)) := by
        refine Matrix.ext fun k l => ?_
        exact hfr _
      funext j
      rw [this j, hmap]
      rfl
    rw [h1, Matrix.mulVec_mulVec, ← h σ hσ, ← Matrix.mulVec_mulVec]
    rfl
  · obtain ⟨j₀, i₀, hji⟩ : ∃ j i, N j i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN (Matrix.ext hc)
    refine ⟨W.ω mu i₀, W.hω mu i₀, fun h0 => hji ?_⟩
    have hαω : α (W.ω mu i₀) = fun i => if i = i₀ then 1 else 0 :=
      huniq (twTateComb_single _ _ i₀)
    have hβ := twTateComb_eq_zero _ _ (W.hω lam) (W.hωb lam) _ h0
    have := congrFun hβ j₀
    simp only [β, hαω, Pi.zero_apply] at this
    rw [← this]
    have hm0 : ringChar Fq ^ a ≠ 0 := pow_ne_zero _ (twFrob_prime (Fq := Fq)).ne_zero
    simp [Matrix.mulVec, dotProduct, hfr, apply_ite fr, zero_pow hm0]

/-! #### The `t^0`-component (opus-tw) -/

/-- The `t^0`-slice `f ↦ ∑_n f_{mn} t^n` (the `t^0`-component of `O` over `O^{(m)}`, before
`m`-th roots). -/
noncomputable def twSlice (m : ℕ) : PowerSeries Fq →+ PowerSeries Fq where
  toFun f := PowerSeries.mk fun n => PowerSeries.coeff (m * n) f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

omit [Fintype Fq] in
theorem coeff_twSlice (m n : ℕ) (f : PowerSeries Fq) :
    PowerSeries.coeff n (twSlice m f) = PowerSeries.coeff (m * n) f := by
  simp [twSlice]

omit [Fintype Fq] in
/-- `D₀(b(t^m) f) = b D₀(f)`. -/
theorem twSlice_expand_mul (m : ℕ) (hm : m ≠ 0) (b f : PowerSeries Fq) :
    twSlice m (PowerSeries.expand m hm b * f) = b * twSlice m f := by
  classical
  ext n
  rw [coeff_twSlice, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let e : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun q => (m * q.1, m * q.2), fun q q' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h.1)
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h.2)⟩
  have hsub : (Finset.HasAntidiagonal.antidiagonal n).map e ⊆ Finset.HasAntidiagonal.antidiagonal (m * n) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq' ⊢
    show m * q'.1 + m * q'.2 = m * n
    rw [← mul_add, hq']
  symm
  calc ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff q.1 b * PowerSeries.coeff q.2 (twSlice m f)
      = ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal n).map e,
          PowerSeries.coeff q.1 (PowerSeries.expand m hm b) * PowerSeries.coeff q.2 f := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun q _ => ?_
        show _ = PowerSeries.coeff (m * q.1) (PowerSeries.expand m hm b) * PowerSeries.coeff (m * q.2) f
        rw [PowerSeries.coeff_expand_mul, coeff_twSlice]
    _ = _ := by
        refine Finset.sum_subset hsub fun q hq hq' => ?_
        rw [PowerSeries.coeff_expand_of_not_dvd m hm b, zero_mul]
        rintro ⟨i, hi⟩
        apply hq'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hin : i ≤ n := by
          by_contra hc
          have : m * n < m * i := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hm)
          omega
        refine Finset.mem_map.2 ⟨(i, n - i), Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega), ?_⟩
        show (m * i, m * (n - i)) = q
        obtain ⟨q1, q2⟩ := q
        simp only at hi hq ⊢
        rw [Nat.mul_sub, ← hi]
        refine Prod.ext rfl ?_
        dsimp only
        omega

/-- `c₀ f = ∑_n (f_{p^a n})^{1/p^a} t^n`: the `t^0`-component of `O` over `O^{(p^a)}`, with
`p^a`-th roots taken in `𝔽_q`. -/
noncomputable def twC0 (p : ℕ) [ExpChar Fq p] (a : ℕ) : PowerSeries Fq →+ PowerSeries Fq :=
  (PowerSeries.map ((iterateFrobeniusEquiv Fq p a).symm : Fq →+* Fq)).toAddMonoidHom.comp
    (twSlice (p ^ a))

theorem coeff_twC0 (p : ℕ) [ExpChar Fq p] (a n : ℕ) (f : PowerSeries Fq) :
    PowerSeries.coeff n (twC0 p a f) =
      (iterateFrobeniusEquiv Fq p a).symm (PowerSeries.coeff (p ^ a * n) f) := by
  simp [twC0, coeff_twSlice]

/-- `c₀(b^{p^a} f) = b c₀(f)`. -/
theorem twC0_pow_mul (p : ℕ) [ExpChar Fq p] (a : ℕ) (b f : PowerSeries Fq) :
    twC0 p a (b ^ p ^ a * f) = b * twC0 p a f := by
  have hp : p ≠ 0 := (expChar_pos Fq p).ne'
  rw [← PowerSeries.map_iterateFrobenius_expand p hp b a, PowerSeries.map_expand]
  simp only [twC0, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass]
  rw [twSlice_expand_mul, map_mul]
  congr 1
  ext n
  simp only [PowerSeries.coeff_map]
  exact (iterateFrobeniusEquiv Fq p a).symm_apply_apply _

/-- **(M) The tower map of a source-twisted `O`-intertwiner.** `ρ_λ^{(m)} N = N ρ_μ` over `O`
gives `g(y) = ∑_j γ(y)_j ω_{λ,j}` where `γ(y)^{(m)}` is the `t^0`-component of `N α(y)` in the
decomposition `O = ⊕_{k<m} t^k O^{(m)}`, with the hypotheses of `no_frob_tower_map_left`
(`φ = ψ_μ`, `ψ = ψ_λ`).
Concrete route (as `tower_map_twist_right`, which is proved): let `r : 𝔽_q → 𝔽_q` be the inverse
of `c ↦ c^m` (`bijective_iterateFrobenius`) and `c₀ a = ∑_n r(a_{mn}) t^n`; then `c₀` is additive,
`c₀(b^m a) = b c₀(a)` (coefficients of `b^m` live in degrees `≡ 0 mod m`), `c₀(C c · a) = C (r c) c₀ a`,
`c₀(t^m a) = t c₀ a`, and for `w ≠ 0` some `t^k w` (`k < m`) has `c₀ ≠ 0`. Put
`g(y) = tateComb_λ (c₀ ∘ (N α(y)))` with `α = tateCoord_μ`; equivariance from
`c₀(ρ_λ^{(m)} v) = ρ_λ c₀(v)`, `twTateComb_galois`, `twTateComb_C`, `twTateComb_X_pow`. -/
theorem tower_map_twist_left (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (lam mu : Fin ℓ) (a : ℕ)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (PowerSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂,
      (rhoMat W σ lam).map (· ^ (ringChar Fq ^ a)) * N = N * rhoMat W σ mu) :
    ∃ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      Set.MapsTo g (TateTower (AlgebraicClosure K₀) (W.ψ mu))
        (TateTower (AlgebraicClosure K₀) (W.ψ lam)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        ∀ y ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), g (x + y) = g x + g y) ∧
      (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (towerConst _ (c ^ (ringChar Fq ^ a)) x) = towerConst _ c (g x)) ∧
      (∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (fun b => (fun z => evalAdd (Fintype.card Fq) (W.ψ mu).phiCoeffsG z)^[ringChar Fq ^ a]
          (x b)) = mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ lam).phiCoeffsG (g x)) ∧
      (∀ σ ∈ galFix K₂, ∀ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu),
        g (fun b => σ (x b)) = fun b => σ (g x b)) ∧
      ∃ x ∈ TateTower (AlgebraicClosure K₀) (W.ψ mu), g x ≠ 0 := by
  classical
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have : ExpChar Fq (ringChar Fq) := ExpChar.prime (twFrob_prime (Fq := Fq))
  let c0 : PowerSeries Fq →+ PowerSeries Fq := twC0 (ringChar Fq) a
  have hc0 : ∀ b f, c0 (b ^ ringChar Fq ^ a * f) = b * c0 f := twC0_pow_mul _ a
  let ψμ := W.ψ mu
  let ωμ := W.ω mu
  let α : (ℕ → AlgebraicClosure K₀) → Fin (W.ψ mu).r → PowerSeries Fq := tateCoord ψμ ωμ
  let β : (ℕ → AlgebraicClosure K₀) → Fin (W.ψ lam).r → PowerSeries Fq :=
    fun y j => c0 (N.mulVec (α y) j)
  have hrepr : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψμ, tateComb ψμ ωμ (α y) = y := fun y hy =>
    rtg_tateComb_coord ψμ ωμ y (tate_repr ψμ (W.hs mu) ωμ (W.hω mu) (W.hωb mu) y hy)
  have huniq : ∀ {a' : Fin (W.ψ mu).r → PowerSeries Fq} {y}, tateComb ψμ ωμ a' = y → α y = a' :=
    fun h => twTateCoord_eq ψμ ωμ (W.hω mu) (W.hωb mu) h
  have hα_add : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ, ∀ y ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (x + y) = α x + α y := fun x hx y hy =>
    huniq (by rw [twTateComb_add, hrepr x hx, hrepr y hy])
  have hα_C : ∀ (c : Fq), ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (towerConst _ c x) = fun j => PowerSeries.C c * α x j := fun c x hx =>
    huniq (by rw [twTateComb_C ψμ ωμ (W.hω mu), hrepr x hx])
  have hα_T : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
      α (fun b => (fun z => evalAdd (Fintype.card Fq) ψμ.phiCoeffsG z)^[ringChar Fq ^ a] (x b)) =
        fun j => PowerSeries.X ^ (ringChar Fq ^ a) * α x j := fun x hx =>
    huniq (by rw [twTateComb_X_pow ψμ ωμ (W.hω mu), hrepr x hx])
  have hα_σ : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
      ∀ x ∈ TateTower (AlgebraicClosure K₀) ψμ,
        α (fun b => σ (x b)) = (rhoMat W σ mu).mulVec (α x) := fun σ x hx =>
    huniq (by
      rw [show rhoMat W σ mu = Matrix.of fun j' j => rhoG ψμ ωμ σ j' j from rfl,
        ← twTateComb_galois ψμ (W.hs mu) ωμ (W.hω mu) (W.hωb mu) σ, hrepr x hx])
  have hc0vec : ∀ (M : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ lam).r) (PowerSeries Fq))
      (v : Fin (W.ψ lam).r → PowerSeries Fq),
      (fun j => c0 ((M.map (· ^ (ringChar Fq ^ a))).mulVec v j)) =
        M.mulVec (fun j => c0 (v j)) := by
    intro M v
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, hc0]
  refine ⟨fun y => tateComb (W.ψ lam) (W.ω lam) (β y), fun y _ =>
    twTateComb_mem _ _ (W.hω lam) _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    show tateComb _ _ (fun j => c0 (N.mulVec (α (x + y)) j)) = _
    rw [hα_add x hx y hy, ← twTateComb_add]
    congr 1
    funext j
    rw [Matrix.mulVec_add, Pi.add_apply, map_add]
    rfl
  · intro c x hx
    show tateComb _ _ (fun j => c0 (N.mulVec (α (towerConst _ (c ^ (ringChar Fq ^ a)) x)) j)) = _
    rw [hα_C _ x hx, ← twTateComb_C _ _ (W.hω lam)]
    congr 1
    funext j
    have h1 : (fun j => PowerSeries.C (c ^ (ringChar Fq ^ a)) * α x j) =
        PowerSeries.C (c ^ (ringChar Fq ^ a)) • α x := rfl
    rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_pow, hc0]
  · intro x hx
    show tateComb _ _ (fun j => c0 (N.mulVec (α (fun b =>
      (fun z => evalAdd (Fintype.card Fq) ψμ.phiCoeffsG z)^[ringChar Fq ^ a] (x b))) j)) = _
    have h2 : mapPoly (Fq := Fq) (AlgebraicClosure K₀) (W.ψ lam).phiCoeffsG
        (tateComb (W.ψ lam) (W.ω lam) (β x)) =
          tateComb (W.ψ lam) (W.ω lam) (fun j => PowerSeries.X ^ 1 * β x j) := by
      rw [twTateComb_X_pow _ _ (W.hω lam)]
      rfl
    rw [h2, hα_T x hx]
    congr 1
    funext j
    have h1 : (fun j => PowerSeries.X ^ (ringChar Fq ^ a) * α x j) =
        (PowerSeries.X ^ (ringChar Fq ^ a) : PowerSeries Fq) • α x := rfl
    rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show (PowerSeries.X : PowerSeries Fq) ^ ringChar Fq ^ a =
        (PowerSeries.X ^ 1) ^ ringChar Fq ^ a by rw [pow_one], hc0]
  · intro σ hσ x hx
    show tateComb _ _ (fun j => c0 (N.mulVec (α (fun b => σ (x b))) j)) = _
    rw [hα_σ σ x hx, twTateComb_galois _ (W.hs lam) _ (W.hω lam) (W.hωb lam)]
    congr 1
    rw [Matrix.mulVec_mulVec, ← h σ hσ, ← Matrix.mulVec_mulVec, hc0vec]
    rfl
  · obtain ⟨j₀, i₀, hji⟩ : ∃ j i, N j i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN (Matrix.ext hc)
    obtain ⟨d, hd⟩ : ∃ d, PowerSeries.coeff d (N j₀ i₀) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hji (PowerSeries.ext fun n => by rw [hc n, map_zero])
    have hm1 : 1 ≤ ringChar Fq ^ a := Nat.one_le_pow _ _ (twFrob_prime (Fq := Fq)).pos
    let k := (ringChar Fq ^ a - 1) * d
    let v : Fin (W.ψ mu).r → PowerSeries Fq := fun i => if i = i₀ then PowerSeries.X ^ k else 0
    refine ⟨tateComb ψμ ωμ v, twTateComb_mem _ _ (W.hω mu) _, fun h0 => hd ?_⟩
    have hαv : α (tateComb ψμ ωμ v) = v := huniq rfl
    have hβ := twTateComb_eq_zero _ _ (W.hω lam) (W.hωb lam) _ h0
    have h3 := congrFun hβ j₀
    simp only [β, hαv, Pi.zero_apply] at h3
    have hNv : N.mulVec v j₀ = N j₀ i₀ * PowerSeries.X ^ k := by
      simp [v, Matrix.mulVec, dotProduct]
    rw [hNv] at h3
    have h4 := congrArg (PowerSeries.coeff d) h3
    rw [coeff_twC0, PowerSeries.coeff_mul_X_pow'] at h4
    simp only [k, Nat.mul_le_mul_right d (Nat.sub_le _ _), ↓reduceIte] at h4
    rw [← Nat.sub_mul, Nat.sub_sub_self hm1, one_mul, map_zero] at h4
    exact (iterateFrobeniusEquiv Fq (ringChar Fq) a).symm.injective (h4.trans (map_zero _).symm)

/-- Clearing denominators of a matrix over `K_T`: `t^n N` has entries in `O`. -/
theorem exists_clear_matrix {X Y : Type*} [Fintype X] [Fintype Y]
    (N : Matrix X Y (LaurentSeries Fq)) (hN : N ≠ 0) :
    ∃ (n : ℕ) (N₀ : Matrix X Y (PowerSeries Fq)), N₀ ≠ 0 ∧
      N₀.map (HahnSeries.ofPowerSeries ℤ Fq) = HahnSeries.single (n : ℤ) (1 : Fq) • N := by
  classical
  choose m hm using fun x : LaurentSeries Fq => exists_mul_single_mem_range x
  let n := Finset.univ.sup fun ji : X × Y => m (N ji.1 ji.2)
  have hn : ∀ j i, ∃ y : PowerSeries Fq,
      HahnSeries.ofPowerSeries ℤ Fq y = HahnSeries.single (n : ℤ) 1 * N j i := fun j i =>
    hm _ n (Finset.le_sup (f := fun ji : X × Y => m (N ji.1 ji.2)) (Finset.mem_univ (j, i)))
  choose N₀' hN₀ using hn
  have hu : HahnSeries.single (n : ℤ) (1 : Fq) ≠ 0 := by simp
  refine ⟨n, Matrix.of N₀', fun h0 => hN (Matrix.ext fun j i => ?_), Matrix.ext fun j i => ?_⟩
  · have := hN₀ j i
    rw [show N₀' j i = 0 from congrFun (congrFun h0 j) i, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hu
  · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hN₀ j i

/-- **TS-3 (L). Lemma `twistsep`, twist on the target, `m = p^a > 1`.** For `λ ≠ μ` there is no
nonzero `N` over `K_T` with `ρ_λ(σ) N = N ρ_μ(σ)^{(m)}` for all `σ ∈ Aut(L̄/K₂)` (`(m)`: entries
raised to the power `m`). Route (proof of Lemma `twistsep`): over `Ω`, taking `m`-th roots,
`N^{(1/m)}` intertwines `ρ_μ` with `ρ_λ^{(1/m)}`; the converse construction of §`sec:norm` applied
to `ψ_λ` (separable endomorphism field, `hsep`) gives `χ` with `χ_T = (ψ_{λ,T}^{(1/m)})^{∘m}` over
the finite purely inseparable extension `K₂(coefficients^{1/m})`; `T_T χ` is the set of `m`-th
roots of the towers of `ψ_λ`, and `(V_{ψ_λ} ⊗ Ω)^{(1/m)}` is the subrepresentation
`(s - t^{1/m})^{m-1} (V_χ ⊗ Ω)`; the composite `V_{ψ_μ} ⊗ Ω → V_χ ⊗ Ω` is a nonzero intertwiner,
descends to `K_T` (`descend_intertwiner`), and `H_Tate.nonzero_morphism` gives an isogeny
`ψ_μ → χ`; then `endField_eq_of_isog` puts the differential `θ^{1/m}` of `ψ_{λ,T}^{(1/m)} ∈ End χ`
into `endField ψ_μ`, contradicting `hsep μ` via `not_sep_of_pow_eq_theta`. -/
theorem twistsep_KT_right (hT : H_Tate.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (lam mu : Fin ℓ) (hne : lam ≠ mu) (a : ℕ) (ha : 0 < a)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (LaurentSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂,
      rhoKT W σ lam * N = N * (rhoKT W σ mu).map (· ^ (ringChar Fq ^ a))) : False := by
  obtain ⟨n, N₀, hN₀, hmap⟩ := exists_clear_matrix N hN
  let ι := HahnSeries.ofPowerSeries ℤ Fq
  have hpow : ∀ σ ν, ((rhoMat W σ ν).map (· ^ (ringChar Fq ^ a))).map ι =
      (rhoKT W σ ν).map (· ^ (ringChar Fq ^ a)) := fun σ ν => by
    ext x y; simp [rhoKT, rhoMat, ι, map_pow]
  have hint : ∀ σ ∈ galFix K₂,
      rhoMat W σ lam * N₀ = N₀ * (rhoMat W σ mu).map (· ^ (ringChar Fq ^ a)) := by
    intro σ hσ
    have h3 : (rhoMat W σ lam * N₀).map ι =
        (N₀ * (rhoMat W σ mu).map (· ^ (ringChar Fq ^ a))).map ι := by
      rw [Matrix.map_mul, Matrix.map_mul, hpow, hmap, show (rhoMat W σ lam).map ι = rhoKT W σ lam
        from rfl, Matrix.mul_smul, Matrix.smul_mul, h σ hσ]
    exact Matrix.ext fun j i => HahnSeries.ofPowerSeries_injective (congrFun (congrFun h3 j) i)
  obtain ⟨g, hmaps, hadd, hFq, hT', hGal, hne'⟩ :=
    tower_map_twist_right W K₂ lam mu a N₀ hN₀ hint
  exact no_frob_tower_map_right hT W.hfg K₂ (W.ψ mu) (W.ψ lam) (W.hs mu) (W.hs lam)
    (W.hHom mu mu) (W.hsep mu) a ha g hmaps hadd hFq hT' hGal hne'

/-- **TS-4 (L). Lemma `twistsep`, twist on the source, `m = p^a > 1`.** For `λ ≠ μ` there is no
nonzero `N` over `K_T` with `ρ_λ(σ)^{(m)} N = N ρ_μ(σ)` for all `σ ∈ Aut(L̄/K₂)`. Route as for
`twistsep_KT_right`, with the converse construction `χ` applied to `ψ_μ`: `N^{(1/m)}` intertwines
`ρ_μ^{(1/m)}` with `ρ_λ`; precompose with the evaluation `V_χ ⊗ Ω → (V_{ψ_μ} ⊗ Ω)^{(1/m)}` at
`s = t^{1/m}` (an equivariant surjection), get a nonzero intertwiner `V_χ ⊗ Ω → V_{ψ_λ} ⊗ Ω`,
an isogeny `χ → ψ_λ` (`H_Tate.nonzero_morphism`), and `θ^{1/m} ∈ endField ψ_λ`, contradicting
`hsep λ` via `not_sep_of_pow_eq_theta`. -/
theorem twistsep_KT_left (hT : H_Tate.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (lam mu : Fin ℓ) (hne : lam ≠ mu) (a : ℕ) (ha : 0 < a)
    (N : Matrix (Fin (W.ψ lam).r) (Fin (W.ψ mu).r) (LaurentSeries Fq)) (hN : N ≠ 0)
    (h : ∀ σ ∈ galFix K₂,
      (rhoKT W σ lam).map (· ^ (ringChar Fq ^ a)) * N = N * rhoKT W σ mu) : False := by
  obtain ⟨n, N₀, hN₀, hmap⟩ := exists_clear_matrix N hN
  let ι := HahnSeries.ofPowerSeries ℤ Fq
  have hpow : ∀ σ ν, ((rhoMat W σ ν).map (· ^ (ringChar Fq ^ a))).map ι =
      (rhoKT W σ ν).map (· ^ (ringChar Fq ^ a)) := fun σ ν => by
    ext x y; simp [rhoKT, rhoMat, ι, map_pow]
  have hint : ∀ σ ∈ galFix K₂,
      (rhoMat W σ lam).map (· ^ (ringChar Fq ^ a)) * N₀ = N₀ * rhoMat W σ mu := by
    intro σ hσ
    have h3 : ((rhoMat W σ lam).map (· ^ (ringChar Fq ^ a)) * N₀).map ι =
        (N₀ * rhoMat W σ mu).map ι := by
      rw [Matrix.map_mul, Matrix.map_mul, hpow, hmap, show (rhoMat W σ mu).map ι = rhoKT W σ mu
        from rfl, Matrix.mul_smul, Matrix.smul_mul, h σ hσ]
    exact Matrix.ext fun j i => HahnSeries.ofPowerSeries_injective (congrFun (congrFun h3 j) i)
  obtain ⟨g, hmaps, hadd, hFq, hT', hGal, hne'⟩ :=
    tower_map_twist_left W K₂ lam mu a N₀ hN₀ hint
  exact no_frob_tower_map_left hT W.hfg K₂ (W.ψ lam) (W.ψ mu) (W.hs lam) (W.hs mu)
    (W.hHom lam lam) (W.hsep lam) a ha g hmaps hadd hFq hT' hGal hne'

/-! ### Linear algebra -/

/-- **(S) Extension along a stable complement.** -/
theorem extend_of_complement {Ω : Type*} [Field Ω] {X Y : Type*} [AddCommGroup X] [Module Ω X]
    [AddCommGroup Y] [Module Ω Y] {ι : Type*} (I : Set ι) (A : ι → X →ₗ[Ω] X)
    (B : ι → Y →ₗ[Ω] Y) (T T' : Submodule Ω X) (hc : IsCompl T T')
    (hTst : ∀ i ∈ I, ∀ w ∈ T, A i w ∈ T) (hT'st : ∀ i ∈ I, ∀ w ∈ T', A i w ∈ T')
    (hT0 : T ≠ ⊥) (f : T →ₗ[Ω] Y) (hf : Function.Injective f)
    (hfeq : ∀ i (hi : i ∈ I) w (hw : w ∈ T), f ⟨A i w, hTst i hi w hw⟩ = B i (f ⟨w, hw⟩)) :
    ∃ F : X →ₗ[Ω] Y, F ≠ 0 ∧ ∀ i ∈ I, ∀ c, F (A i c) = B i (F c) := by
  classical
  let π := Submodule.projectionOnto T T' hc
  refine ⟨f.comp π, ?_, fun i hi c => ?_⟩
  · intro h0
    obtain ⟨c, hcT, hc0⟩ := (Submodule.ne_bot_iff T).1 hT0
    have h1 : f (π c) = 0 := by
      have := LinearMap.congr_fun h0 c
      simpa using this
    rw [show π c = ⟨c, hcT⟩ from Submodule.projectionOnto_apply_of_mem_left hc hcT,
      ← map_zero f] at h1
    exact hc0 (congrArg Subtype.val (hf h1))
  · obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc c
    have hπ : π (A i (u + v)) = ⟨A i u, hTst i hi u u.2⟩ := by
      rw [map_add, map_add, Submodule.projectionOnto_apply_of_mem_right hc (hT'st i hi v v.2),
        add_zero]
      exact Submodule.projectionOnto_apply_of_mem_left hc _
    have hπ' : π ((u : X) + v) = u := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_right hc v.2, add_zero]
      exact Submodule.projectionOnto_apply_left hc u
    simp only [LinearMap.comp_apply]
    rw [hπ, hπ', hfeq i hi u u.2]

/-- The matrix `F_{xy} = F(δ_x)_y` of a linear map `(X → Ω) → (Y → Ω)`. -/
def linMatrix {Ω : Type*} [Field Ω] {X Y : Type*} [DecidableEq X]
    (F : (X → Ω) →ₗ[Ω] (Y → Ω)) : Matrix X Y Ω :=
  fun x y => F (Pi.single x 1) y

theorem linMatrix_ne_zero {Ω : Type*} [Field Ω] {X Y : Type*} [Fintype X] [DecidableEq X]
    (F : (X → Ω) →ₗ[Ω] (Y → Ω)) (hF : F ≠ 0) : linMatrix F ≠ 0 := by
  intro h
  apply hF
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
  funext y
  exact congrFun (congrFun h x) y

/-- **(S) Matrix of an equivariant map for twisted dual actions**:
`M^{(p^e)} F = F M'^{(p^{e'})}`. -/
theorem matrix_of_equivariant {Ω : Type*} [Field Ω] {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (p e e' : ℕ) (M : Matrix X X Ω) (M' : Matrix Y Y Ω)
    (F : (X → Ω) →ₗ[Ω] (Y → Ω))
    (hF : ∀ c, F (PPoly.twB p e M c) = PPoly.twB p e' M' (F c)) :
    M.map (· ^ p ^ e) * linMatrix F = linMatrix F * M'.map (· ^ p ^ e') := by
  ext x y
  have h1 : PPoly.twB p e M (Pi.single x 1) = ∑ k, M x k ^ p ^ e • Pi.single k 1 := by
    funext z
    simp [PPoly.twB, Pi.single_apply, Finset.sum_apply]
  have := congrFun (hF (Pi.single x 1)) y
  rw [h1, map_sum] at this
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.map_apply, linMatrix]
  rw [this]
  simp [PPoly.twB, mul_comm]

/-- **(S-M) Untwisting** by `p^{min(e,e')}`-th roots in an algebraically closed field. -/
theorem untwist {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {X Y : Type*} [Fintype X] [Fintype Y] {ι : Type*} (I : Set ι) (e e' : ℕ)
    (A : ι → Matrix X X Ω) (B : ι → Matrix Y Y Ω) (N : Matrix X Y Ω) (hN : N ≠ 0)
    (h : ∀ i ∈ I, (A i).map (· ^ p ^ e) * N = N * (B i).map (· ^ p ^ e')) :
    ∃ N' : Matrix X Y Ω, N' ≠ 0 ∧
      ((e ≤ e' ∧ ∀ i ∈ I, A i * N' = N' * (B i).map (· ^ p ^ (e' - e))) ∨
       (e' < e ∧ ∀ i ∈ I, (A i).map (· ^ p ^ (e - e')) * N' = N' * B i)) := by
  have hroot : ∀ k : ℕ, ∀ z : Ω, ∃ y, y ^ p ^ k = z := fun k z =>
    IsAlgClosed.exists_pow_nat_eq z (pow_pos (Fact.out : p.Prime).pos k)
  let k := min e e'
  let N' : Matrix X Y Ω := fun x y => (hroot k (N x y)).choose
  let φ := iterateFrobenius Ω p k
  have hφ : ∀ z, φ z = z ^ p ^ k := fun z => rfl
  have hN' : N'.map φ = N := by
    ext x y
    simp only [Matrix.map_apply, hφ]
    exact (hroot k (N x y)).choose_spec
  have hinj : ∀ P Q : Matrix X Y Ω, P.map φ = Q.map φ → P = Q := fun P Q hPQ => by
    ext x y
    exact φ.injective (congrFun (congrFun hPQ x) y)
  have hpowA : ∀ (C : Matrix X X Ω) (a : ℕ),
      (C.map (· ^ p ^ a)).map φ = C.map (· ^ p ^ (a + k)) := by
    intro C a
    ext x y
    simp only [Matrix.map_apply, hφ, ← pow_mul, ← pow_add]
  have hpowB : ∀ (C : Matrix Y Y Ω) (a : ℕ),
      (C.map (· ^ p ^ a)).map φ = C.map (· ^ p ^ (a + k)) := by
    intro C a
    ext x y
    simp only [Matrix.map_apply, hφ, ← pow_mul, ← pow_add]
  refine ⟨N', fun h0 => hN (by rw [← hN', h0]; ext; simp), ?_⟩
  rcases le_or_gt e e' with hle | hlt
  · left
    refine ⟨hle, fun i hi => hinj _ _ ?_⟩
    have hk : k = e := min_eq_left hle
    rw [Matrix.map_mul, Matrix.map_mul, hN']
    have h1 : (A i).map φ = (A i).map (· ^ p ^ e) := by
      ext x y; simp [hφ, hk]
    have h2 := hpowB (B i) (e' - e)
    rw [h1, h2, show e' - e + k = e' by omega]
    exact h i hi
  · right
    refine ⟨hlt, fun i hi => hinj _ _ ?_⟩
    have hk : k = e' := min_eq_right hlt.le
    rw [Matrix.map_mul, Matrix.map_mul, hN']
    have h1 : (B i).map φ = (B i).map (· ^ p ^ e') := by
      ext x y; simp [hφ, hk]
    have h2 := hpowA (A i) (e - e')
    rw [h1, h2, show e - e' + k = e by omega]
    exact h i hi

/-- **(M) Descent of intertwiners** along a field extension `K ⊆ L`: coordinates of a nonzero
intertwiner in a `K`-basis of `L`. -/
theorem descend_intertwiner {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
    {X Y : Type*} [Fintype X] [Fintype Y] (A : ι → Matrix X X K) (B : ι → Matrix Y Y K)
    (N : Matrix X Y L) (hN : N ≠ 0)
    (h : ∀ i, (A i).map (algebraMap K L) * N = N * (B i).map (algebraMap K L)) :
    ∃ N' : Matrix X Y K, N' ≠ 0 ∧ ∀ i, A i * N' = N' * B i := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y, N x y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hN (by ext x y; exact hc x y)
  obtain ⟨β, hβ⟩ : ∃ β, b.repr (N x₀ y₀) β ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hxy (b.repr.injective (by ext β; simpa using hc β))
  let N' : Matrix X Y K := Matrix.of fun x y => b.repr (N x y) β
  refine ⟨N', fun h0 => hβ (congrFun (congrFun h0 x₀) y₀), fun i => Matrix.ext fun x y => ?_⟩
  have := congrArg (fun M : Matrix X Y L => b.repr (M x y) β) (h i)
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def,
    map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, N', Matrix.of_apply]
  rw [this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ### Assembly -/

/-- **Lemma `twistsep`, representation form** (`twistsep_rep` of `PhaseCZariski.lean`). -/
theorem twistsep_rep_core (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (W : TwData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (lam mu : Fin ℓ) (hne : lam ≠ mu) (e e' : ℕ)
    (T : Submodule (Ωt Fq) (Fin (W.ψ lam).r → Ωt Fq)) (hT0 : T ≠ ⊥)
    (hTst : ∀ σ ∈ galFix K₂, ∀ w ∈ T, PPoly.twB (ringChar Fq) e (rhoO W σ lam) w ∈ T)
    (f : T →ₗ[Ωt Fq] (Fin (W.ψ mu).r → Ωt Fq)) (hf : Function.Injective f)
    (hfeq : ∀ σ (hσ : σ ∈ galFix K₂) w (hw : w ∈ T),
      f ⟨PPoly.twB (ringChar Fq) e (rhoO W σ lam) w, hTst σ hσ w hw⟩ =
        PPoly.twB (ringChar Fq) e' (rhoO W σ mu) (f ⟨w, hw⟩)) : False := by
  classical
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (Ωt Fq) (ringChar Fq) :=
    charP_of_injective_ringHom ((algebraMap (LaurentSeries Fq) (Ωt Fq)).comp
      (HahnSeries.C : Fq →+* LaurentSeries Fq)).injective _
  set p := ringChar Fq
  obtain ⟨T', hc, hT'st⟩ := twB_complement hP W K₂ lam e T hTst
  obtain ⟨F, hF0, hF⟩ := extend_of_complement (galFix K₂)
    (fun σ => PPoly.twB p e (rhoO W σ lam)) (fun σ => PPoly.twB p e' (rhoO W σ mu)) T T' hc
    hTst hT'st hT0 f hf hfeq
  have hmat : ∀ σ ∈ galFix K₂, (rhoO W σ lam).map (· ^ p ^ e) * linMatrix F =
      linMatrix F * (rhoO W σ mu).map (· ^ p ^ e') := fun σ hσ =>
    matrix_of_equivariant p e e' _ _ F (hF σ hσ)
  obtain ⟨N, hN, hcases⟩ := untwist p (galFix K₂) e e' (fun σ => rhoO W σ lam)
    (fun σ => rhoO W σ mu) (linMatrix F) (linMatrix_ne_zero F hF0) hmat
  -- `ρ` over `Ω` is the image of `ρ` over `K_T`, also after twisting
  let φ := algebraMap (LaurentSeries Fq) (Ωt Fq)
  have hO : ∀ σ ν, rhoO W σ ν = (rhoKT W σ ν).map φ := fun σ ν => rfl
  have hOpow : ∀ σ ν (m : ℕ), (rhoO W σ ν).map (· ^ m) = ((rhoKT W σ ν).map (· ^ m)).map φ := by
    intro σ ν m
    ext x y
    simp [hO, φ]
  rcases hcases with ⟨hle, h⟩ | ⟨hlt, h⟩
  · obtain ⟨N', hN', h'⟩ := descend_intertwiner (ι := galFix K₂)
      (fun σ => rhoKT W σ.1 lam) (fun σ => (rhoKT W σ.1 mu).map (· ^ p ^ (e' - e))) N hN
      (fun σ => by rw [← hO, ← hOpow]; exact h σ.1 σ.2)
    rcases Nat.eq_zero_or_pos (e' - e) with h0 | hpos
    · refine twistsep_KT_one hT W K₂ lam mu hne N' hN' fun σ hσ => ?_
      have := h' ⟨σ, hσ⟩
      simpa [h0] using this
    · exact twistsep_KT_right hT W K₂ lam mu hne _ hpos N' hN' fun σ hσ => h' ⟨σ, hσ⟩
  · obtain ⟨N', hN', h'⟩ := descend_intertwiner (ι := galFix K₂)
      (fun σ => (rhoKT W σ.1 lam).map (· ^ p ^ (e - e'))) (fun σ => rhoKT W σ.1 mu) N hN
      (fun σ => by rw [← hO, ← hOpow]; exact h σ.1 σ.2)
    exact twistsep_KT_left hT W K₂ lam mu hne _ (by omega) N' hN' fun σ hσ => h' ⟨σ, hσ⟩

end Columns

end DenisAxSchanuel
