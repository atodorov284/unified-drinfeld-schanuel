module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseC
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCZariski

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Phase C: Proposition `columns`, Theorem `joint` and the assembly of `thm:main`(a)

This file sits downstream of the Zariski-closure route (`Columns.translate_core_proof`,
`Drinfeld/PhaseCZariski.lean`) and of `kummer_span_proof` (`Drinfeld/PhaseCKummerSpan.lean`),
so the whole chain to `mainA_drinfeld_arith_assembly` / `mainA_drinfeld_rel_assembly` uses the
proofs and not sorried copies of their statements. Contents, moved here unchanged except for the
wiring (opus-wire, 2026-12-24):

* `Columns.galois_vanish_idPt`, `Columns.columns_core_aux` (from `PhaseCColumns.lean`; now call
  `translate_core_proof`);
* `columns_core` (W3-K4, from `PhaseCJoint.lean`);
* section `Descent` (`columns_descent_generic*`, from `PhaseCDescent.lean`);
* sections `ColumnsProofs` and `Wave3` (from `PhaseC.lean`): the descent packages,
  `columns_*_proof`, `joint_functional_*` and `mainA_drinfeld_*_assembly`.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

namespace Columns

section Main

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- **C-K' (S, assembled).** `translate_core_proof` with `taylor_density`: every `K_T`-polynomial
vanishing at the Galois points of `Aut(L̄/K₁)` vanishes at every identity point. -/
theorem galois_vanish_idPt (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ _ (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ)
    (Ψ : MvPolynomial (GVar ψ nL l) (LaurentSeries Fq))
    (hΨ : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) →
      MvPolynomial.eval (galPt ψ ω nL x l σ) Ψ = 0)
    (v : CIdx ψ nL × Fin l → LaurentSeries Fq) :
    MvPolynomial.eval (idPt ψ nL l v) Ψ = 0 := by
  obtain ⟨b, hb⟩ := translate_core_proof hP hT hfg ψ hs hHom hsep hiso ω hω hωb nL α hα x hx0 hx K₁ l
  rw [← eval_idSubst]
  refine taylor_density l b _ (fun c hc => ?_) v
  rw [eval_idSubst]
  exact hb Ψ hΨ c hc

/-- **Assembly of `columns_core`** (stated with `colSer`; `PhaseCJoint.columns_core` is this
theorem, `colSeq = colSer` definitionally). -/
theorem columns_core_aux (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ _ (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ) :
    AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc (AlgebraicClosure K₀))
        {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
          z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
            (colSer (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)})
      (fun p : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSer (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) :
          LaurentSeries (AlgebraicClosure K₀))) := by
  by_contra hdep
  obtain ⟨K₁, hK₁, l, Ψ, hgal, v, hv⟩ :=
    relation_to_galois ψ hs ω hω hωb nL α x hx0 hx len hdep
  have := hK₁
  apply hv
  refine zariski_extend (ktEmb K₀)
    {s | ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
      (∀ z ∈ K₁, σ z = z) ∧ s = galPt ψ ω nL x l σ}
    (Set.range (idPt ψ nL l)) ?_ Ψ ?_ _ ⟨v, rfl⟩
  · intro Φ hΦ p hp
    obtain ⟨v', rfl⟩ := hp
    exact galois_vanish_idPt hP hT hfg ψ hs hHom hsep hiso ω hω hωb nL α hα x hx0 hx K₁ l Φ
      (fun σ hσ => hΦ _ ⟨σ, hσ, rfl⟩) v'
  · rintro s ⟨σ, hσ, rfl⟩
    exact hgal σ hσ

end Main

end Columns

section ColumnsCore

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **W3-K4 (L). Galois core of Proposition `columns`.** Over `Ω = AlgebraicClosure K₀`, for
pairwise geometrically non-isogenous `ψ_λ` (all geometric morphisms defined over `K₀`, separable
endomorphism fields), Tate bases `ω_λ`, and division towers `x_{λk}` above points
`α_{λk} ∈ K₀` independent over `R_λ`: the column series of all `x_{λk}` (any lengths) are
algebraically independent over `Ω(t)` with all column series of the Tate bases adjoined.
Route (§`sec:galois`): `galois_tower` gives `σ(U) = U ρ(σ)` and `σ(G) = G + U c(σ)`; Taylor
expansion `J_{l-1}` and density (`H_Pink`: the one-module closure is the full unit group of the
Taylor algebra; Hensel lifting of the factors of `E_T`); Lemma `kum` (`kummer`); Lemma
`twistsep` (representation part, then `H_Tate.nonzero_morphism` on a finite extension and
`not_sep_of_pow_eq_theta` / non-isogeny); Proposition `translate` (`U = V`: central torus element,
additive polynomials vanishing on `U`, simple constituents); a relation over `Ω(t)(U)` is
descended to a finite extension of `K₀` (`algebraicIndependent_laurent_extend`), transported by
the Galois identities, holds on the Zariski closure, and translations fill all argument columns
since `J(U)` is invertible. -/
theorem columns_core (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ _ (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ) :
    AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc (AlgebraicClosure K₀))
        {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
          z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
            (colSeq (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)})
      (fun p : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSeq (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) :
          LaurentSeries (AlgebraicClosure K₀))) := by
  -- split in `Drinfeld/PhaseCColumns.lean` (`colSeq = colSer` definitionally)
  exact Columns.columns_core_aux hP hT hfg ψ hs hHom hsep hiso ω hω hωb nL α hα x hx0 hx len

end ColumnsCore

section DescentVars

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Descent

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Generic descent through `columns_core`.** Modules over a finitely generated subfield `K₀`
of `L` satisfying the hypotheses of `columns_core`, division towers `x` in `L` above points
`α ∈ K₀`: there is an intermediate field `M ⊆ L` (the relative algebraic closure of `K₀`)
containing the towers whose column series are algebraically independent over `M(t)`. -/
theorem columns_descent_generic (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {L : Type w} [Field L] [Algebra (RatFunc Fq) L]
    (K₀ : IntermediateField (RatFunc Fq) L) (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0)
    (x : ∀ lam, Fin (nL lam) → ℕ → L)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ L (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ) :
    ∃ (M : IntermediateField (RatFunc Fq) L)
      (Y : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) →
        PowerSeries M),
      (∀ p, PowerSeries.map (algebraMap M L) (Y p) =
        colSeq (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) ∧
      AlgebraicIndependent (RatFunc M)
        (fun p => (HahnSeries.ofPowerSeries ℤ M (Y p) : LaurentSeries M)) := by
  set q := Fintype.card Fq
  set Ω := AlgebraicClosure K₀
  set A : IntermediateField K₀ L := algebraicClosure K₀ L
  have halg : ∀ lam k b, IsAlgebraic K₀ (x lam k b) := by
    intro lam k b
    induction b with
    | zero =>
      exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [hx0]; exact isAlgebraic_algebraMap _)
    | succ b ih => exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [hx]; exact ih)
  have hmem : ∀ lam k b, x lam k b ∈ A := fun lam k b => mem_algebraicClosure_iff.2 (halg lam k b)
  let xA : ∀ lam, Fin (nL lam) → ℕ → A := fun lam k b => ⟨x lam k b, hmem lam k b⟩
  have : Module.IsTorsionFree K₀ A := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree K₀ Ω := DivisionSemiring.to_moduleIsTorsionFree
  let ι : A →ₐ[K₀] Ω := IsAlgClosed.lift
  have hx0A : ∀ lam k, evalAdd q (ψ lam).phiCoeffsG (xA lam k 0) = algebraMap K₀ A (α lam k) := by
    intro lam k
    apply A.val.toRingHom.injective
    have h1 := evalAdd_algHom A.val q (ψ lam).phiCoeffsG (xA lam k 0)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 ⊢
    rw [h1, AlgHom.commutes]
    exact hx0 lam k
  have hxA : ∀ lam k b, evalAdd q (ψ lam).phiCoeffsG (xA lam k (b + 1)) = xA lam k b := by
    intro lam k b
    apply A.val.toRingHom.injective
    have h1 := evalAdd_algHom A.val q (ψ lam).phiCoeffsG (xA lam k (b + 1))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 ⊢
    rw [h1]
    exact hx lam k b
  have hx0Ω : ∀ lam k, evalAdd q (ψ lam).phiCoeffsG (ι (xA lam k 0)) =
      algebraMap K₀ Ω (α lam k) := by
    intro lam k
    rw [← evalAdd_algHom, hx0A, AlgHom.commutes]
  have hxΩ : ∀ lam k b, evalAdd q (ψ lam).phiCoeffsG (ι (xA lam k (b + 1))) = ι (xA lam k b) := by
    intro lam k b
    rw [← evalAdd_algHom, hxA]
  choose ω hω hωb using fun lam => exists_tateBasis (ψ lam) (hs lam)
  have hcore := columns_core hP hT K₀ hfg ψ hs hHom hsep hiso ω hω hωb nL α hα
    (fun lam k b => ι (xA lam k b)) hx0Ω hxΩ len
  have hcore' := hcore.restrictScalars (K := IntermediateField.adjoin (RatFunc Ω) _)
    (R := RatFunc Ω) (algebraMap (RatFunc Ω) _).injective
  let _ : Algebra (A.restrictScalars (RatFunc Fq)) Ω := ι.toRingHom.toAlgebra
  refine ⟨A.restrictScalars (RatFunc Fq),
    fun p => colSeq q (len p.1 p.2.1) (ψ p.1).r (xA p.1 p.2.1) p.2.2, fun p => ?_, ?_⟩
  · exact colSeq_map (algebraMap (A.restrictScalars (RatFunc Fq)) L) _ _ _ _ _
  · refine algebraicIndependent_laurent_restrict_aux (Ω := Ω) _ ?_
    convert hcore' using 2 with p
    exact congrArg (HahnSeries.ofPowerSeries ℤ Ω) (colSeq_map (algebraMap (A.restrictScalars (RatFunc Fq)) Ω) _ _ _ _ _)

/-- Independence of a family over `M(t)` is equivalent to independence of its image over
`Ω(t)` for any field extension `Ω/M`. -/
theorem algebraicIndependent_laurent_map_iff {M Ω ι : Type*} [Field M] [Field Ω] [Algebra M Ω]
    (f : ι → PowerSeries M) :
    AlgebraicIndependent (RatFunc Ω)
      (fun i => (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap M Ω) (f i)) :
        LaurentSeries Ω)) ↔
    AlgebraicIndependent (RatFunc M)
      (fun i => (HahnSeries.ofPowerSeries ℤ M (f i) : LaurentSeries M)) :=
  ⟨algebraicIndependent_laurent_restrict_aux f, algebraicIndependent_laurent_extend f⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **Generic descent through `columns_core`, with a Tate basis in `L`** (setting (N)). As
`columns_descent_generic`, with given Tate towers `ω` in `L` (level-`0` points independent over
`𝔽_q`): there are `M`, the lift columns `Y` over `M` and a family `P` of Tate columns over `M`
such that `(Y, P)` is algebraically independent over `M(t)` and every Tate column is algebraic
over `L(t)(P)`. Route: `P` = a maximal independent subfamily of the Tate columns over `Ω(t)`;
transport independence between `M`, `Ω` and `L` by `algebraicIndependent_laurent_map_iff`. -/
theorem columns_descent_generic_tate (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {L : Type w} [Field L] [Algebra (RatFunc Fq) L]
    (K₀ : IntermediateField (RatFunc Fq) L) (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (hHom : ∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam).phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) ((ψ lam').phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → L)
    (hω : ∀ lam j, ω lam j ∈ TateTower L (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) L
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0)
    (x : ∀ lam, Fin (nL lam) → ℕ → L)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ L (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ) :
    ∃ (M : IntermediateField (RatFunc Fq) L)
      (Y : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) →
        PowerSeries M) (J : Type w) (P : J → PowerSeries M),
      (∀ p, PowerSeries.map (algebraMap M L) (Y p) =
        colSeq (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) ∧
      AlgebraicIndependent (RatFunc M)
        (Sum.elim (fun p => (HahnSeries.ofPowerSeries ℤ M (Y p) : LaurentSeries M))
          (fun i => (HahnSeries.ofPowerSeries ℤ M (P i) : LaurentSeries M))) ∧
      ∀ lam j l (idx : Fin l × Fin (ψ lam).r), IsAlgebraic
        (IntermediateField.adjoin (RatFunc L) (Set.range fun i =>
          (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap M L) (P i)) :
            LaurentSeries L)))
        (HahnSeries.ofPowerSeries ℤ L (colSeq (Fintype.card Fq) l (ψ lam).r (ω lam j) idx) :
          LaurentSeries L) := by
  set q := Fintype.card Fq
  set Ω := AlgebraicClosure K₀
  set A : IntermediateField K₀ L := algebraicClosure K₀ L
  set R := RatFunc Ω
  have halg : ∀ lam k b, IsAlgebraic K₀ (x lam k b) := by
    intro lam k b
    induction b with
    | zero =>
      exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [hx0]; exact isAlgebraic_algebraMap _)
    | succ b ih => exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [hx]; exact ih)
  have halgω : ∀ lam j b, IsAlgebraic K₀ (ω lam j b) := by
    intro lam j b
    induction b with
    | zero =>
      exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [(hω lam j).1]; exact isAlgebraic_zero)
    | succ b ih => exact isAlgebraic_of_evalAdd_phiCoeffsG (ψ lam) (by rw [(hω lam j).2]; exact ih)
  let xA : ∀ lam, Fin (nL lam) → ℕ → A := fun lam k b =>
    ⟨x lam k b, mem_algebraicClosure_iff.2 (halg lam k b)⟩
  let ωA : ∀ lam, Fin (ψ lam).r → ℕ → A := fun lam j b =>
    ⟨ω lam j b, mem_algebraicClosure_iff.2 (halgω lam j b)⟩
  have : Module.IsTorsionFree K₀ A := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree K₀ Ω := DivisionSemiring.to_moduleIsTorsionFree
  let ι : A →ₐ[K₀] Ω := IsAlgClosed.lift
  have hιinj : Function.Injective ι := (ι : A →+* Ω).injective
  have hvalev : ∀ lam (y : A), A.val (evalAdd q (ψ lam).phiCoeffsG y) =
      evalAdd q (ψ lam).phiCoeffsG (A.val y) := fun lam y => evalAdd_algHom A.val _ _ _
  have hvalinj : Function.Injective A.val := A.val.toRingHom.injective
  have hx0Ω : ∀ lam k, evalAdd q (ψ lam).phiCoeffsG (ι (xA lam k 0)) =
      algebraMap K₀ Ω (α lam k) := by
    intro lam k
    have h1 : evalAdd q (ψ lam).phiCoeffsG (xA lam k 0) = algebraMap K₀ A (α lam k) :=
      hvalinj (by rw [hvalev, AlgHom.commutes]; exact hx0 lam k)
    rw [← evalAdd_algHom, h1, AlgHom.commutes]
  have hxΩ : ∀ lam k b, evalAdd q (ψ lam).phiCoeffsG (ι (xA lam k (b + 1))) = ι (xA lam k b) := by
    intro lam k b
    have h1 : evalAdd q (ψ lam).phiCoeffsG (xA lam k (b + 1)) = xA lam k b :=
      hvalinj (by rw [hvalev]; exact hx lam k b)
    rw [← evalAdd_algHom, h1]
  have hωΩ : ∀ lam j, (fun b => ι (ωA lam j b)) ∈ TateTower Ω (ψ lam) := by
    intro lam j
    have h0 : evalAdd q (ψ lam).phiCoeffsG (ωA lam j 0) = 0 :=
      hvalinj (by rw [hvalev, map_zero]; exact (hω lam j).1)
    have h1 : ∀ b, evalAdd q (ψ lam).phiCoeffsG (ωA lam j (b + 1)) = ωA lam j b := fun b =>
      hvalinj (by rw [hvalev]; exact (hω lam j).2 b)
    refine ⟨?_, fun b => ?_⟩
    · show evalAdd q _ (ι (ωA lam j 0)) = 0
      rw [← evalAdd_algHom, h0, map_zero]
    · show evalAdd q _ (ι (ωA lam j (b + 1))) = ι (ωA lam j b)
      rw [← evalAdd_algHom, h1]
  have hωbΩ : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) Ω
      (algebraMap Fq (RatFunc Fq) (a j)) * ι (ωA lam j 0) = 0 → a = 0 := by
    intro lam a h
    apply hωb lam a
    have e1 : ∀ c : RatFunc Fq, algebraMap (RatFunc Fq) Ω c =
        ι (algebraMap K₀ A (algebraMap (RatFunc Fq) K₀ c)) := by
      intro c
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    have e2 : ∀ c : RatFunc Fq, algebraMap (RatFunc Fq) L c =
        A.val (algebraMap K₀ A (algebraMap (RatFunc Fq) K₀ c)) := by
      intro c
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    simp only [e1, ← map_mul, ← map_sum] at h
    have h' := congrArg A.val (hιinj (h.trans (map_zero ι).symm))
    simp only [map_sum, map_mul, map_zero] at h'
    rw [← h']
    simp only [e2]
    rfl
  have hcore := columns_core hP hT K₀ hfg ψ hs hHom hsep hiso (fun lam j b => ι (ωA lam j b))
    hωΩ hωbΩ nL α hα (fun lam k b => ι (xA lam k b)) hx0Ω hxΩ len
  -- the Tate family
  let J0 := Σ lam : Fin ℓ, Σ _ : Fin (ψ lam).r, Σ l : ℕ, Fin l × Fin (ψ lam).r
  let TA : J0 → PowerSeries A := fun p => colSeq q p.2.2.1 (ψ p.1).r (ωA p.1 p.2.1) p.2.2.2
  let TΩ : J0 → LaurentSeries Ω := fun p =>
    HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (ι : A →+* Ω) (TA p))
  have hset : {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
      z = HahnSeries.ofPowerSeries ℤ Ω
        (colSeq q l (ψ lam).r (fun b => ι (ωA lam j b)) idx)} = Set.range TΩ := by
    ext z
    constructor
    · rintro ⟨lam, j, l, idx, rfl⟩
      exact ⟨⟨lam, j, l, idx⟩, congrArg (HahnSeries.ofPowerSeries ℤ Ω) (colSeq_map (ι : A →+* Ω) q l (ψ lam).r (ωA lam j) idx)⟩
    · rintro ⟨⟨lam, j, l, idx⟩, rfl⟩
      exact ⟨lam, j, l, idx, congrArg (HahnSeries.ofPowerSeries ℤ Ω) (colSeq_map (ι : A →+* Ω) q l (ψ lam).r (ωA lam j) idx)⟩
  rw [hset] at hcore
  -- a maximal independent subfamily of the Tate columns
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := R) ∅ (Set.range TΩ)
    (Set.empty_subset _) (algebraicIndependent_empty_type_iff.2 (algebraMap R _).injective)
  have huind : AlgebraicIndependent R (fun z : u => (z : LaurentSeries Ω)) := hu.1.1
  have hsec : ∀ z : u, ∃ p, TΩ p = z := fun z => hu.1.2 z.2
  choose sec hsec using hsec
  have halgT : ∀ p, IsAlgebraic (Algebra.adjoin R (u : Set (LaurentSeries Ω))) (TΩ p) := by
    intro p
    by_contra htr
    by_cases hp : TΩ p ∈ u
    · exact htr (isAlgebraic_algebraMap
        (⟨_, Algebra.subset_adjoin hp⟩ : Algebra.adjoin R (u : Set (LaurentSeries Ω))))
    · have hins : AlgebraicIndepOn R id (insert (TΩ p) u) :=
        AlgebraicIndepOn.insert hu.1.1 (by rw [Set.image_id]; exact htr)
      exact hp (hu.2 ⟨hins, Set.insert_subset (Set.mem_range_self p) hu.1.2⟩
        (Set.subset_insert _ _) (Set.mem_insert _ _))
  -- the lift columns are independent over `R[u]`, hence jointly with `u` over `R`
  let F := IntermediateField.adjoin R (Set.range TΩ)
  let YΩ : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) →
      LaurentSeries Ω := fun p => HahnSeries.ofPowerSeries ℤ Ω
    (colSeq q (len p.1 p.2.1) (ψ p.1).r (fun b => ι (xA p.1 p.2.1 b)) p.2.2)
  have hle : Algebra.adjoin R (u : Set (LaurentSeries Ω)) ≤ F.toSubalgebra :=
    Algebra.adjoin_le fun z hz => IntermediateField.subset_adjoin R _ (hu.1.2 hz)
  let _ : Algebra (Algebra.adjoin R (u : Set (LaurentSeries Ω))) F :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin R (u : Set (LaurentSeries Ω))) F (LaurentSeries Ω) :=
    .of_algebraMap_eq fun _ => rfl
  have hYu : AlgebraicIndependent (Algebra.adjoin R (u : Set (LaurentSeries Ω))) YΩ :=
    hcore.restrictScalars (Subalgebra.inclusion_injective hle)
  have hjoint : AlgebraicIndependent R (Sum.elim YΩ (fun z : u => (z : LaurentSeries Ω))) :=
    huind.sumElim (by rw [Subtype.range_coe]; exact hYu)
  -- descend to `M`
  let M := A.restrictScalars (RatFunc Fq)
  let _ : Algebra M Ω := (ι : A →+* Ω).toAlgebra
  let YA : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) →
      PowerSeries M := fun p => colSeq q (len p.1 p.2.1) (ψ p.1).r (xA p.1 p.2.1) p.2.2
  let P : u → PowerSeries M := fun z => TA (sec z)
  have hGM : AlgebraicIndependent (RatFunc M)
      (fun i => (HahnSeries.ofPowerSeries ℤ M (Sum.elim YA P i) : LaurentSeries M)) := by
    refine algebraicIndependent_laurent_restrict_aux (Ω := Ω) _ ?_
    convert hjoint using 1
    funext i
    rcases i with p | z
    · exact congrArg (HahnSeries.ofPowerSeries ℤ Ω) (colSeq_map (algebraMap M Ω) _ _ _ _ _)
    · exact hsec z
  have hPM : AlgebraicIndependent (RatFunc M)
      (fun z => (HahnSeries.ofPowerSeries ℤ M (P z) : LaurentSeries M)) :=
    hGM.comp Sum.inr Sum.inr_injective
  have hPL := algebraicIndependent_laurent_extend (L := L) P hPM
  have hr : (Set.range fun z : u =>
      (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap M Ω) (P z)) :
        LaurentSeries Ω)) = (u : Set (LaurentSeries Ω)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      show TΩ (sec w) ∈ (u : Set (LaurentSeries Ω))
      rw [hsec w]
      exact w.2
    · intro hz
      exact ⟨⟨z, hz⟩, hsec ⟨z, hz⟩⟩
  refine ⟨M, YA, u, P, fun p => colSeq_map (algebraMap M L) _ _ _ _ _, ?_, ?_⟩
  · convert hGM using 1
    funext i
    rcases i with p | z <;> rfl
  · intro lam j l idx
    let p : J0 := ⟨lam, j, l, idx⟩
    have key : IsAlgebraic (Algebra.adjoin (RatFunc L) (Set.range fun z =>
        (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap M L) (P z)) :
          LaurentSeries L)))
        (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap M L) (TA p)) :
          LaurentSeries L) := by
      by_contra htr
      have h1 := (hPL.option_iff_transcendental _).2 htr
      let G' : Option u → PowerSeries M := fun o => o.elim (TA p) P
      have h2 : AlgebraicIndependent (RatFunc M)
          (fun o => (HahnSeries.ofPowerSeries ℤ M (G' o) : LaurentSeries M)) := by
        refine algebraicIndependent_laurent_restrict_aux (Ω := L) G' ?_
        convert h1 using 1
        funext o
        rcases o with _ | z <;> rfl
      have h3 := algebraicIndependent_laurent_extend (L := Ω) G' h2
      have h4 := (AlgebraicIndependent.option_iff.1 (by
        convert h3 using 1
        funext o
        rcases o with _ | z <;> rfl)).2
      change Transcendental (Algebra.adjoin R (Set.range fun z : u =>
        (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap M Ω) (P z)) :
          LaurentSeries Ω))) (TΩ p) at h4
      rw [hr] at h4
      exact h4 (halgT p)
    have key' : IsAlgebraic (IntermediateField.adjoin (RatFunc L) (Set.range fun z =>
        (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap M L) (P z)) :
          LaurentSeries L)))
        (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap M L) (TA p)) :
          LaurentSeries L) := by
      open scoped IntermediateField.algebraAdjoinAdjoin in
      exact key.extendScalars (Subalgebra.inclusion_injective _)
    convert key' using 2
    exact (colSeq_map (algebraMap M L) q l (ψ lam).r (ωA lam j) idx).symm

end Descent

end DescentVars

/-! #### Proposition `columns` from the descent packages (opus-c5)

Proposition `columns` (settings (N) and (F)) is proved here as
`columns_arith_proof` / `columns_rel_proof` from the descent packages `columns_*_descent` and
the coefficient descent `algebraicIndependent_laurent_extend`. The descent packages contain the
Galois part (`columns_core` applied over `Ω = AlgebraicClosure K₀`) and the transport of the
relative algebraic closure of `K₀` in `L` into `Ω` (open point 2 of
`goals/denis-ax-schanuel/reviews/phaseC-statements.md`). -/

section ColumnsProofs

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `C` algebraically closed: elements of an extension field algebraic over `C` lie in `C`. -/
theorem mem_range_of_isAlgebraic_isAlgClosed {C L : Type*} [Field C] [IsAlgClosed C] [Field L]
    [Algebra C L] {z : L} (hz : IsAlgebraic C z) : z ∈ Set.range (algebraMap C L) := by
  have : Algebra.IsAlgebraic C (IntermediateField.adjoin C {z}) := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin C {z})
  have hz' : z ∈ (⊥ : IntermediateField C L) := h ▸ IntermediateField.mem_adjoin_simple_self C z
  exact IntermediateField.mem_bot.1 hz'

/-- If `ψ_T(x)` is algebraic over a subfield `E` containing the coefficients of `ψ_T`, then so is
`x` (compose a polynomial for `ψ_T(x)` with the nonconstant polynomial `ψ_T`). -/
theorem isAlgebraic_of_phi_isAlgebraic {C L : Type*} [Field C] [Algebra (RatFunc Fq) C] [Field L]
    [Algebra C L] (ψ : DrinfeldData Fq C) (E : Subfield L)
    (hκ : ∀ j, algebraMap C L (ψ.phiCoeffsG j) ∈ E) {x : L}
    (hx : IsAlgebraic E (∑ j ∈ Finset.range (ψ.r + 1), algebraMap C L (ψ.phiCoeffsG j) *
      x ^ (Fintype.card Fq ^ j))) : IsAlgebraic E x := by
  obtain ⟨g, hg0, hg⟩ := hx
  set q := Fintype.card Fq
  have hq : 2 ≤ q := two_le_card_G
  let p : Polynomial E := ∑ j ∈ Finset.range (ψ.r + 1),
    Polynomial.C (⟨algebraMap C L (ψ.phiCoeffsG j), hκ j⟩ : E) * Polynomial.X ^ (q ^ j)
  have hpx : Polynomial.aeval x p = ∑ j ∈ Finset.range (ψ.r + 1),
      algebraMap C L (ψ.phiCoeffsG j) * x ^ (q ^ j) := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rfl
  have hcoeff : p.coeff (q ^ ψ.r) = ⟨algebraMap C L (ψ.phiCoeffsG ψ.r), hκ ψ.r⟩ := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ψ.r]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd ((Nat.pow_right_injective hq) h).symm hj
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hne : (⟨algebraMap C L (ψ.phiCoeffsG ψ.r), hκ ψ.r⟩ : E) ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    exact phiCoeffsG_top ψ ((algebraMap C L).injective (h'.trans (map_zero _).symm))
  have hpos : 0 < p.natDegree := by
    have h1 : q ^ ψ.r ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hne)
    have h2 : 1 ≤ q ^ ψ.r := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨g.comp p, ?_, ?_⟩
  · rw [Ne, Polynomial.comp_eq_zero_iff]
    rintro (h | ⟨-, h⟩)
    · exact hg0 h
    · have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_C] at this
      omega
  · rw [Polynomial.aeval_comp, hpx, hg]

/-- Tower points (setting (F)) are algebraic over any subfield of `L` containing the
coefficients of `ψ_T` over which the endpoint `e_ψ(y)` is algebraic. -/
theorem towerAt_rel_isAlgebraic {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (ψ : DrinfeldData Fq C) (hs : ψ.s = 1)
    (x : FormalArg C n) (E : Subfield (LL C n 𝔭))
    (hκ : ∀ j, algebraMap C (LL C n 𝔭) (ψ.phiCoeffsG j) ∈ E)
    (h0 : IsAlgebraic E (valAt relEv1 𝔭 ψ.Q0 ψ.expCoeff x)) :
    ∀ b, IsAlgebraic E (towerAt relEv1 𝔭 ψ x b) := by
  obtain ⟨hd0, hd⟩ := towerAt_div_rel_proof 𝔭 ψ hs x
  intro b
  induction b with
  | zero => exact isAlgebraic_of_phi_isAlgebraic ψ E hκ (hd0 ▸ h0)
  | succ b ih => exact isAlgebraic_of_phi_isAlgebraic ψ E hκ ((hd b).symm ▸ ih)

/-- Tower points (setting (N)) are algebraic over any subfield of `L` containing the
coefficients of `ψ_T` over which the endpoint `e_ψ(y)` is algebraic. -/
theorem towerAt_arith_isAlgebraic {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (x : FormalArg K n) (E : Subfield (LL K n 𝔭))
    (hκ : ∀ j, algebraMap K (LL K n 𝔭) (ψ.phiCoeffsG j) ∈ E)
    (h0 : IsAlgebraic E (valAt arithEv1 𝔭 ψ.Q0 ψ.expCoeff x)) :
    ∀ b, IsAlgebraic E (towerAt arithEv1 𝔭 ψ x b) := by
  obtain ⟨hd0, hd⟩ := towerAt_div_arith_proof 𝔭 ψ hs x
  intro b
  induction b with
  | zero => exact isAlgebraic_of_phi_isAlgebraic ψ E hκ (hd0 ▸ h0)
  | succ b ih => exact isAlgebraic_of_phi_isAlgebraic ψ E hκ ((hd b).symm ▸ ih)

/-- **W3-CD-a (M). Restriction of Laurent-series independence along a field embedding** (used in
`columns_*_descent` to pass from `Ω(t)` to `M(t)`, `M ↪ Ω = AlgebraicClosure K₀`). Converse of
`algebraicIndependent_laurent_extend`. Route: `HahnSeries.map` along `M →+* Ω` is an injective
ring map `M((t)) → Ω((t))` extending `RatFunc.map` on `M(t)`; a relation over `M(t)` (cleared of
denominators, a nonzero polynomial over `M[t]`) maps to a nonzero relation over `Ω[t]`. -/
theorem algebraicIndependent_laurent_restrict {M Ω ι : Type*} [Field M] [Field Ω] [Algebra M Ω]
    (f : ι → PowerSeries M)
    (hf : AlgebraicIndependent (RatFunc Ω)
      (fun i => (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap M Ω) (f i)) :
        LaurentSeries Ω))) :
    AlgebraicIndependent (RatFunc M)
      (fun i => (HahnSeries.ofPowerSeries ℤ M (f i) : LaurentSeries M)) :=
  algebraicIndependent_laurent_restrict_aux f hf

/-- Intertwiners over an extension `F` of an algebraically closed `C`, between modules defined
over `C`, are defined over `C` (their coefficients are algebraic over `k`). -/
theorem isInterSeq_descend_algClosed {C F : Type*} [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] [Field F] [Algebra C F] {φ ψ : DrinfeldData Fq C}
    (hφ : φ.s = 1) (hψ : ψ.s = 1) {e : ℕ → F}
    (he : IsInterSeq (Fintype.card Fq) (fun j => algebraMap C F (φ.phiCoeffsG j))
      (fun j => algebraMap C F (ψ.phiCoeffsG j)) e) :
    ∃ e' : ℕ → C, IsMorphG φ ψ e' ∧ ∀ i, algebraMap C F (e' i) = e i := by
  let F' := AlgebraicClosure F
  let g : C →+* F' := algebraMap C F'
  have hg : ∀ c, g c = algebraMap F F' (algebraMap C F c) := fun c =>
    IsScalarTower.algebraMap_apply C F F' c
  letI iA : Algebra (RatFunc Fq) F' := (g.comp (algebraMap (RatFunc Fq) C)).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) C F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gA : C →ₐ[RatFunc Fq] F' := IsScalarTower.toAlgHom _ C F'
  let mapD : DrinfeldData Fq C → DrinfeldData Fq F' := fun χ =>
    { s := χ.s, s_pos := χ.s_pos, r := χ.r, r_pos := χ.r_pos
      κ := fun j => g (χ.κ j)
      κ_alg := fun j => (χ.κ_alg j).algHom gA
      κ_top := fun h => χ.κ_top (g.injective (h.trans (map_zero g).symm))
      κ_supp := fun j hj => by simp only [χ.κ_supp j hj, map_zero] }
  have hc : ∀ χ j, (mapD χ).phiCoeffsG j = g (χ.phiCoeffsG j) := by
    intro χ j
    unfold DrinfeldData.phiCoeffsG
    split_ifs
    · rfl
    · rfl
  have hmor : IsMorphG (mapD φ) (mapD ψ) (fun i => algebraMap F F' (e i)) := by
    refine ⟨hφ, hψ, ⟨?_, ?_⟩⟩
    · obtain ⟨N, hN⟩ := he.1
      exact ⟨N, fun i hi => by simp only [hN i hi, map_zero]⟩
    · funext n
      have h1 := addCompG_ringHom (algebraMap F F') (Fintype.card Fq) e
        (fun j => algebraMap C F (φ.phiCoeffsG j)) n
      have h2 := addCompG_ringHom (algebraMap F F') (Fintype.card Fq)
        (fun j => algebraMap C F (ψ.phiCoeffsG j)) e n
      rw [congrFun he.2 n, ← h2] at h1
      have hφc : (mapD φ).phiCoeffsG = fun j => algebraMap F F' (algebraMap C F (φ.phiCoeffsG j)) :=
        funext fun j => (hc φ j).trans (hg _)
      have hψc : (mapD ψ).phiCoeffsG = fun j => algebraMap F F' (algebraMap C F (ψ.phiCoeffsG j)) :=
        funext fun j => (hc ψ j).trans (hg _)
      rw [hφc, hψc]
      exact h1
  have halg := isMorphG_coeff_isAlgebraic hmor
  have hmem : ∀ i, ∃ c : C, algebraMap C F c = e i := by
    intro i
    have h1 : IsAlgebraic C (algebraMap F F' (e i)) := (halg i).tower_top C
    obtain ⟨c, hc⟩ := mem_range_of_isAlgebraic_isAlgClosed h1
    exact ⟨c, (algebraMap F F').injective ((hg c).symm.trans hc)⟩
  choose e' he' using hmem
  refine ⟨e', ⟨hφ, hψ, ⟨?_, ?_⟩⟩, he'⟩
  · obtain ⟨N, hN⟩ := he.1
    exact ⟨N, fun i hi => (algebraMap C F).injective (by rw [he', hN i hi, map_zero])⟩
  · funext n
    apply (algebraMap C F).injective
    rw [← addCompG_ringHom, ← addCompG_ringHom]
    have he'f : (fun i => algebraMap C F (e' i)) = e := funext he'
    rw [he'f]
    exact congrFun he.2 n

/-- Coefficients of an intertwiner lie in any subfield containing `θ`, the coefficients of both
modules and the differential (recursion `e_n (θ^{q^n} - θ) = …`). -/
theorem isMorphG_coeff_mem_subfield {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {e : ℕ → C} (he : IsMorphG φ ψ e) (S : Subfield C)
    (hθ : theta Fq C ∈ S) (hφ : ∀ j, φ.κ j ∈ S) (hψ : ∀ j, ψ.κ j ∈ S) (h0 : e 0 ∈ S) :
    ∀ n, e n ∈ S := by
  obtain ⟨-, -, -, heq⟩ := he
  set q := Fintype.card Fq
  have hq : 2 ≤ q := by have := Fintype.one_lt_card (α := Fq); omega
  have hc : ∀ χ : DrinfeldData Fq C, (∀ j, χ.κ j ∈ S) → ∀ j, χ.phiCoeffsG j ∈ S := by
    intro χ h j
    unfold DrinfeldData.phiCoeffsG
    split_ifs
    exacts [hθ, h j]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h0
  have hM := congrFun heq n
  simp only [addCompG] at hM
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hM
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, pow_one] at hM
  have hφ0 : φ.phiCoeffsG 0 = theta Fq C := by simp [DrinfeldData.phiCoeffsG]
  have hψ0 : ψ.phiCoeffsG 0 = theta Fq C := by simp [DrinfeldData.phiCoeffsG]
  rw [hφ0, hψ0] at hM
  have hL : ∑ i ∈ Finset.range n, e i * φ.phiCoeffsG (n - i) ^ q ^ i ∈ S :=
    sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (pow_mem (hc φ hφ _) _)
  have hR : ∑ i ∈ Finset.range n, ψ.phiCoeffsG (i + 1) * e (n - (i + 1)) ^ q ^ (i + 1) ∈ S :=
    sum_mem fun i hi => mul_mem (hc ψ hψ _) (pow_mem (ih _ (by
      have := Finset.mem_range.1 hi; omega)) _)
  have hne : theta Fq C ^ q ^ n - theta Fq C ≠ 0 :=
    theta_pow_sub_theta_ne_zero_G (Nat.one_lt_pow hn.ne' (by omega))
  have hen : e n = ((∑ i ∈ Finset.range n, ψ.phiCoeffsG (i + 1) * e (n - (i + 1)) ^ q ^ (i + 1)) -
      ∑ i ∈ Finset.range n, e i * φ.phiCoeffsG (n - i) ^ q ^ i) / (theta Fq C ^ q ^ n - theta Fq C) := by
    rw [eq_div_iff hne]
    linear_combination hM
  rw [hen]
  exact div_mem (sub_mem hR hL) (sub_mem (pow_mem hθ _) hθ)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Descent data, setting (F).** For modules over an algebraically closed `C ⊆ L` with
separable endomorphism fields, pairwise non-isogenous, and points `α` of `L` independent over the
endomorphism rings, there is a finitely generated `K₀ ⊆ L` containing the coefficients and the
points over which the hypotheses of `columns_core` hold. `K₀` is generated by the coefficients,
the endomorphism fields (finite over `k`) and the points; intertwiners over
`AlgebraicClosure K₀` embed into `AlgebraicClosure L`, are defined over `C`
(`isInterSeq_descend_algClosed`), and their coefficients lie in `K₀` by the recursion
(`isMorphG_coeff_mem_subfield`). -/
theorem descent_data_rel {C L : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    [Field L] [Algebra (RatFunc Fq) L] [Algebra C L] [IsScalarTower (RatFunc Fq) C L]
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq C) (hs : ∀ lam, (ψ lam).s = 1)
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → L)
    (hα : ∀ lam (e : Fin (nL lam) → ℕ → C), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
      ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : L) → ∀ k, e k = 0) :
    ∃ (K₀ : IntermediateField (RatFunc Fq) L) (hκ : ∀ lam j, algebraMap C L ((ψ lam).κ j) ∈ K₀)
      (hαK : ∀ lam k, α lam k ∈ K₀),
      (⊤ : IntermediateField (RatFunc Fq) K₀).FG ∧
      (∀ lam lam' (e : ℕ → AlgebraicClosure K₀),
        IsInterSeq (Fintype.card Fq)
          (fun j => algebraMap K₀ (AlgebraicClosure K₀)
            (((ψ lam).descendTo K₀ (hκ lam)).phiCoeffsG j))
          (fun j => algebraMap K₀ (AlgebraicClosure K₀)
            (((ψ lam').descendTo K₀ (hκ lam')).phiCoeffsG j)) e →
        ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) ∧
      (∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField ((ψ lam).descendTo K₀ (hκ lam)))) ∧
      (∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG ((ψ lam).descendTo K₀ (hκ lam))
        ((ψ lam').descendTo K₀ (hκ lam')) b → b = 0) ∧
      (∀ lam (e : Fin (nL lam) → ℕ → K₀),
        (∀ k, IsMorphG ((ψ lam).descendTo K₀ (hκ lam)) ((ψ lam).descendTo K₀ (hκ lam)) (e k)) →
        ∑ k, evalAdd (Fintype.card Fq) (e k) (⟨α lam k, hαK lam k⟩ : K₀) = (0 : K₀) →
        ∀ k, e k = 0) := by
  set k := RatFunc Fq
  set q := Fintype.card Fq
  have hfin : ∀ lam, FiniteDimensional k (endField (ψ lam)) := fun lam =>
    endField_finiteDimensional_rel (ψ lam) (hs lam)
  let Sκ : Set C := ⋃ lam, (fun j => (ψ lam).κ j) '' Set.Iic (ψ lam).r
  have hSκfin : Sκ.Finite := Set.finite_iUnion fun lam => (Set.finite_Iic _).image _
  have : Finite Sκ := hSκfin.to_subtype
  let E : IntermediateField k C := IntermediateField.adjoin k Sκ ⊔ ⨆ lam, endField (ψ lam)
  have hE1 : FiniteDimensional k (IntermediateField.adjoin k Sκ) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      obtain ⟨lam, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ((ψ lam).κ_alg j).isIntegral
  have hEfin : FiniteDimensional k E := inferInstance
  let toL : C →ₐ[k] L := IsScalarTower.toAlgHom k C L
  let K₀ : IntermediateField k L :=
    E.map toL ⊔ IntermediateField.adjoin k (⋃ lam, Set.range (α lam))
  have hEK : ∀ c ∈ E, algebraMap C L c ∈ K₀ := fun c hc =>
    (le_sup_left : E.map toL ≤ K₀) ⟨c, hc, rfl⟩
  have hκ : ∀ lam j, algebraMap C L ((ψ lam).κ j) ∈ K₀ := by
    intro lam j
    apply hEK
    by_cases hj : j ≤ (ψ lam).r
    · exact (le_sup_left : IntermediateField.adjoin k Sκ ≤ E)
        (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨lam, j, hj, rfl⟩))
    · rw [(ψ lam).κ_supp j (Or.inr (by omega))]
      exact zero_mem _
  have hαK : ∀ lam m, α lam m ∈ K₀ := fun lam m =>
    (le_sup_right : IntermediateField.adjoin k (⋃ lam, Set.range (α lam)) ≤ K₀)
      (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨lam, m, rfl⟩))
  have hendK : ∀ lam d, d ∈ endField (ψ lam) → algebraMap C L d ∈ K₀ := fun lam d hd =>
    hEK d ((le_sup_right : (⨆ lam, endField (ψ lam)) ≤ E) (le_iSup (fun l => endField (ψ l)) lam hd))
  set D := fun lam => (ψ lam).descendTo K₀ (hκ lam) with hD
  have hDc : ∀ lam j, (((D lam).phiCoeffsG j : K₀) : L) = algebraMap C L ((ψ lam).phiCoeffsG j) :=
    fun lam j => DrinfeldData.descendTo_phiCoeffsG _ _ _ j
  -- intertwiners over `K₀` come from `C`
  have hdown : ∀ lam lam' (b : ℕ → K₀), IsMorphG (D lam) (D lam') b →
      ∃ e' : ℕ → C, IsMorphG (ψ lam) (ψ lam') e' ∧ ∀ i, algebraMap C L (e' i) = (b i : L) := by
    intro lam lam' b hb
    refine isInterSeq_descend_algClosed (hs lam) (hs lam') ⟨?_, ?_⟩
    · obtain ⟨N, hN⟩ := hb.2.2.1
      exact ⟨N, fun i hi => by simp [hN i hi]⟩
    · funext n
      have h1 := addCompG_ringHom K₀.val.toRingHom q b (D lam).phiCoeffsG n
      have h2 := addCompG_ringHom K₀.val.toRingHom q (D lam').phiCoeffsG b n
      rw [hb.2.2.2] at h1
      rw [← h2] at h1
      have e1 : (fun j => K₀.val.toRingHom ((D lam).phiCoeffsG j)) =
          fun j => algebraMap C L ((ψ lam).phiCoeffsG j) := funext (hDc lam)
      have e2 : (fun j => K₀.val.toRingHom ((D lam').phiCoeffsG j)) =
          fun j => algebraMap C L ((ψ lam').phiCoeffsG j) := funext (hDc lam')
      rw [e1, e2] at h1
      exact h1
  refine ⟨K₀, hκ, hαK, ?_, ?_, ?_, ?_, ?_⟩
  · -- finite generation
    have h1 : FiniteDimensional k (E.map toL) :=
      LinearEquiv.finiteDimensional (IntermediateField.equivMap E toL).toLinearEquiv
    have h2 : (E.map toL).FG := IntermediateField.essFiniteType_iff.1 inferInstance
    have h3 : (IntermediateField.adjoin k (⋃ lam, Set.range (α lam))).FG :=
      IntermediateField.fg_adjoin_of_finite (Set.finite_iUnion fun lam => Set.finite_range _)
    exact IntermediateField.fg_top_iff.2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_sup h2 h3))
  · -- `hHom`
    intro lam lam' e he i
    let Ω₀ := AlgebraicClosure K₀
    let L' := AlgebraicClosure L
    have : Module.IsTorsionFree K₀ Ω₀ := DivisionSemiring.to_moduleIsTorsionFree
    have : Module.IsTorsionFree K₀ L' := DivisionSemiring.to_moduleIsTorsionFree
    let j : Ω₀ →ₐ[K₀] L' := IsAlgClosed.lift
    have hjinj : Function.Injective j := (j : Ω₀ →+* L').injective
    have hjK : ∀ z : K₀, j (algebraMap K₀ Ω₀ z) = algebraMap L L' (z : L) := by
      intro z
      rw [AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply K₀ L L' z
    have hCL' : ∀ c : C, algebraMap C L' c = algebraMap L L' (algebraMap C L c) := fun c =>
      IsScalarTower.algebraMap_apply C L L' c
    have hc : ∀ l j', j (algebraMap K₀ Ω₀ ((D l).phiCoeffsG j')) =
        algebraMap C L' ((ψ l).phiCoeffsG j') := by
      intro l j'
      rw [hjK, hDc, hCL']
    have hje : IsInterSeq q (fun j' => algebraMap C L' ((ψ lam).phiCoeffsG j'))
        (fun j' => algebraMap C L' ((ψ lam').phiCoeffsG j')) (fun i => j (e i)) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨N, hN⟩ := he.1
        exact ⟨N, fun i hi => by simp [hN i hi]⟩
      · funext n
        have h1 := addCompG_ringHom (j : Ω₀ →+* L') q e
          (fun j' => algebraMap K₀ Ω₀ ((D lam).phiCoeffsG j')) n
        have h2 := addCompG_ringHom (j : Ω₀ →+* L') q
          (fun j' => algebraMap K₀ Ω₀ ((D lam').phiCoeffsG j')) e n
        rw [congrFun he.2 n, ← h2] at h1
        simp only [RingHom.coe_coe, hc] at h1
        exact h1
    obtain ⟨e', he', hee⟩ := isInterSeq_descend_algClosed (F := L') (hs lam) (hs lam') hje
    by_cases hll : lam = lam'
    · subst hll
      have hS := isMorphG_coeff_mem_subfield he' (K₀.toSubfield.comap (algebraMap C L))
        (by
          show algebraMap C L (theta Fq C) ∈ K₀
          rw [theta, ← IsScalarTower.algebraMap_apply]
          exact K₀.algebraMap_mem _)
        (hκ lam) (hκ lam) (hendK lam _ (IntermediateField.subset_adjoin _ _ ⟨e', he', rfl⟩)) i
      refine ⟨⟨_, hS⟩, hjinj ?_⟩
      rw [hjK, ← hee i, hCL']
    · have h0 := hiso lam lam' hll e' he'
      refine ⟨0, hjinj ?_⟩
      rw [map_zero, map_zero, ← hee i, h0]
      simp
  · -- separability
    intro lam
    let E₁ := (endField (D lam)).map K₀.val
    let E₂ := (endField (ψ lam)).map toL
    have hle : E₁ ≤ E₂ := by
      rw [show E₁ = IntermediateField.adjoin k (K₀.val '' endDiffs (D lam)) from
        IntermediateField.adjoin_map _ _ _]
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨d, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨e', he', hee⟩ := hdown lam lam b hb
      exact ⟨e' 0, IntermediateField.subset_adjoin _ _ ⟨e', he', rfl⟩, hee 0⟩
    let f : endField (D lam) →ₐ[k] endField (ψ lam) :=
      ((IntermediateField.equivMap (endField (ψ lam)) toL).symm.toAlgHom.comp
        (IntermediateField.inclusion hle)).comp
        (IntermediateField.equivMap (endField (D lam)) K₀.val).toAlgHom
    exact Algebra.IsSeparable.of_algHom k _ f
  · -- non-isogeny
    intro lam lam' hne b hb
    obtain ⟨e', he', hee⟩ := hdown lam lam' b hb
    have h0 := hiso lam lam' hne e' he'
    funext i
    apply Subtype.ext
    rw [← hee i, h0]
    simp
  · -- endpoint independence
    intro lam e he hrel kk
    choose e' he' hee using fun k => hdown lam lam (e k) (he k)
    have hrelC : ∑ k, evalAdd q (e' k) (α lam k) = (0 : L) := by
      have := congrArg (fun z : K₀ => (z : L)) hrel
      simp only [IntermediateField.coe_sum, IntermediateField.coe_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (evalAdd_ringHom (algebraMap K₀ L) q (e k) (e' k) (fun i => by
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact (hee k i).symm) (⟨α lam k, hαK lam k⟩ : K₀)).symm
    have h0 := hα lam e' he' hrelC kk
    funext i
    apply Subtype.ext
    rw [← hee kk i, h0]
    simp

/-- **W3-CD' (L). Descent package, setting (F).** Under the hypotheses of `columns_rel` there is
a subfield `M ⊆ L` containing all coefficients of the lift columns (the tower points
`x_b = e_ψ(y/θ^{b+1})`), such that the lift columns, viewed over `M`, are algebraically
independent over `M(t)`. Route: `K₀ = k(module coefficients, coefficients of all
geometric endomorphisms, endpoints e_ψ(y_{λk}))` is finitely generated (`End` finite free,
morphism coefficients in `k(κ, dP)` by the recursion `b_i (θ^{q^i} - θ) = …`, endomorphism field
finite); `M` = relative algebraic closure of `K₀` in `L` (contains the towers by
`towerAt_div_rel_proof`); embed `M` into `Ω = AlgebraicClosure K₀` over `K₀` (`IsAlgClosed.lift`);
geometric morphisms over `Ω` are algebraic over `k(κ)`, hence correspond to morphisms over the
algebraic closure of `k(κ)` in `C` (`C` is algebraically closed in `L`) and so are defined over
`K₀` (`hHom`); `hiso`/`hsep` over `K₀` likewise; endpoint independence over `R` from
`endpoints_indep_rel_proof`; Tate bases from `exists_tateBasis`; apply `columns_core` and
restrict from `Ω(t)(Tate columns)` to the image of `M(t)` (injective field maps commute with
`ofPowerSeries` and `RatFunc.map`). -/
theorem columns_rel_descent (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq C) (hs : ∀ lam, (ψ lam).s = 1)
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (B : LiftData C n ℓ)
    (hc : ∀ lam k, (B.arg lam k).c = 0)
    (hind : ∀ lam, LinearIndependent (endField (ψ lam)) (fun k => (B.arg lam k).toS 𝔭)) :
    ∃ (M : IntermediateField (RatFunc Fq) (LL C n 𝔭))
      (Y : B.Idx (fun lam => (ψ lam).r) → PowerSeries M),
      (∀ p, PowerSeries.map (algebraMap M (LL C n 𝔭)) (Y p) =
        funColAt relEv1 𝔭 (ψ p.1) (B.len p.1 p.2.1) (B.arg p.1 p.2.1) p.2.2) ∧
      AlgebraicIndependent (RatFunc M)
        (fun p => (HahnSeries.ofPowerSeries ℤ M (Y p) : LaurentSeries M)) := by
  set q := Fintype.card Fq
  have hQ : ∀ lam, (ψ lam).Q0 = q := fun lam => by rw [DrinfeldData.Q0, hs lam, pow_one]
  let α : ∀ lam, Fin (B.nL lam) → LL C n 𝔭 := fun lam k =>
    valAt relEv1 𝔭 (ψ lam).Q0 (ψ lam).expCoeff (B.arg lam k)
  obtain ⟨K₀, hκ, hαK, hfg, hHom, hsep₀, hiso₀, hα₀⟩ := descent_data_rel ψ hs hsep hiso B.nL α
    (fun lam e he hrel =>
      endpoints_indep_rel_proof (ψ lam) (hs lam) 𝔭 (B.arg lam) (hc lam) (hind lam) e he hrel)
  have hev : ∀ lam (y : LL C n 𝔭),
      evalAdd q ((ψ lam).descendTo K₀ (hκ lam)).phiCoeffsG y =
        ∑ j ∈ Finset.range ((ψ lam).r + 1),
          algebraMap C (LL C n 𝔭) ((ψ lam).phiCoeffsG j) * y ^ (q ^ j) := by
    intro lam y
    rw [evalAdd_phiCoeffsG_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← DrinfeldData.descendTo_phiCoeffsG (ψ lam) K₀ (hκ lam) j]
    rfl
  obtain ⟨M, Y, hY, hYind⟩ := columns_descent_generic hP hT K₀ hfg
    (fun lam => (ψ lam).descendTo K₀ (hκ lam)) hs hHom hsep₀ hiso₀ B.nL
    (fun lam k => ⟨α lam k, hαK lam k⟩) hα₀
    (fun lam k => towerAt relEv1 𝔭 (ψ lam) (B.arg lam k))
    (fun lam k => by rw [hev]; exact (towerAt_div_rel_proof 𝔭 (ψ lam) (hs lam) _).1)
    (fun lam k b => by rw [hev]; exact (towerAt_div_rel_proof 𝔭 (ψ lam) (hs lam) _).2 b)
    B.len
  refine ⟨M, Y, fun p => ?_, hYind⟩
  rw [hY p, funColAt_eq_colSeq, hQ]
  rfl

/-- Transitivity of algebraicity over adjoined sets. -/
theorem isAlgebraic_of_adjoin_isAlgebraic {F X : Type*} [Field F] [Field X] [Algebra F X]
    {T₁ T₂ : Set X} {z : X} (hz : IsAlgebraic (IntermediateField.adjoin F T₂) z)
    (hT : ∀ y ∈ T₂, IsAlgebraic (IntermediateField.adjoin F T₁) y) :
    IsAlgebraic (IntermediateField.adjoin F T₁) z := by
  set E := IntermediateField.adjoin F T₁
  let E' : IntermediateField E X := IntermediateField.adjoin E T₂
  have hE' : Algebra.IsAlgebraic E E' :=
    IntermediateField.isAlgebraic_adjoin fun y hy => (hT y hy).isIntegral
  have hle : IntermediateField.adjoin F T₂ ≤ E'.restrictScalars F :=
    IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin E _ hy
  let _ : Algebra (IntermediateField.adjoin F T₂) E' :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin F T₂) E' X := .of_algebraMap_eq fun _ => rfl
  have h1 : IsAlgebraic E' z := hz.extendScalars (IntermediateField.inclusion_injective hle)
  exact h1.restrictScalars_of_isIntegral E

theorem hasseT_zero_rp {R : Type*} [CommRing R] (f : PowerSeries R) : hasseT 0 f = f := by
  ext b; simp

theorem hasseT_finsetSum_rp {R ι : Type*} [CommRing R] (s : Finset ι) (c : ℕ)
    (f : ι → PowerSeries R) : hasseT c (∑ i ∈ s, f i) = ∑ i ∈ s, hasseT c (f i) := by
  ext b; simp [map_sum, Finset.mul_sum]

theorem hasseT_add_rp {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasseT a (f + g) = hasseT a f + hasseT a g := by
  ext b; simp [mul_add]

theorem hasseT_coe_poly_rp {R : Type*} [CommRing R] (j : ℕ) (P : Polynomial R) :
    hasseT j (P : PowerSeries R) = ((Polynomial.hasseDeriv j P : Polynomial R) : PowerSeries R) := by
  ext b
  simp [Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff]

/-- If `A h = ∑ p_i g_i + P` in `L⟦t⟧` with polynomials `A ≠ 0`, `p_i`, `P`, and all Hasse
derivatives of the `g_i` are algebraic over a field `F ⊇ L(t)` of Laurent series, then so are all
Hasse derivatives of `h` (Leibniz and induction on the order). -/
theorem isAlgebraic_hasseT_of_polyRel {L : Type*} [Field L]
    (F : IntermediateField (RatFunc L) (LaurentSeries L)) {ι : Type*} [Fintype ι]
    (A : Polynomial L) (hA : A ≠ 0) (p : ι → Polynomial L) (P : Polynomial L)
    (g : ι → PowerSeries L) (h : PowerSeries L)
    (hrel : (A : PowerSeries L) * h = ∑ i, (p i : PowerSeries L) * g i + (P : PowerSeries L))
    (hg : ∀ c i, IsAlgebraic F (HahnSeries.ofPowerSeries ℤ L (hasseT c (g i)))) :
    ∀ c, IsAlgebraic F (HahnSeries.ofPowerSeries ℤ L (hasseT c h)) := by
  set E := algebraicClosure F (LaurentSeries L)
  set ι' := HahnSeries.ofPowerSeries ℤ L
  have hpoly : ∀ Q : Polynomial L, ι' (Q : PowerSeries L) ∈ E := by
    intro Q
    rw [RatFunc.coe_coe]
    exact mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨_, F.algebraMap_mem (Q : RatFunc L)⟩ : F))
  have hpolyD : ∀ u (Q : Polynomial L), ι' (hasseT u (Q : PowerSeries L)) ∈ E := by
    intro u Q
    rw [hasseT_coe_poly_rp]
    exact hpoly _
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  rw [← mem_algebraicClosure_iff]
  have hmul := congrArg (hasseT c) hrel
  rw [hasseT_mul, Finset.sum_range_succ', hasseT_add_rp, hasseT_finsetSum_rp] at hmul
  simp only [hasseT_mul, hasseT_zero_rp, Nat.sub_zero] at hmul
  have key := congrArg ι' (eq_sub_of_add_eq' hmul)
  have hAz : ι' (A : PowerSeries L) * ι' (hasseT c h) ∈ E := by
    rw [← map_mul, key, map_sub]
    refine sub_mem ?_ ?_
    · rw [map_add, map_sum]
      refine add_mem (sum_mem fun i _ => ?_) (hpolyD _ _)
      rw [map_sum]
      refine sum_mem fun u _ => ?_
      rw [map_mul]
      exact mul_mem (hpolyD _ _) (mem_algebraicClosure_iff.2 (hg _ _))
    · rw [map_sum]
      refine sum_mem fun u hu => ?_
      rw [map_mul]
      refine mul_mem (hpolyD _ _) (mem_algebraicClosure_iff.2 (ih _ ?_))
      have := Finset.mem_range.1 hu
      omega
  have hA0 : ι' (A : PowerSeries L) ≠ 0 := by
    intro h0
    apply hA
    have : (A : PowerSeries L) = 0 :=
      HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    exact_mod_cast this
  have : ι' (hasseT c h) = (ι' (A : PowerSeries L))⁻¹ * (ι' (A : PowerSeries L) * ι' (hasseT c h)) := by
    rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
  rw [this]
  exact mul_mem (inv_mem (hpoly A)) hAz

section TateTowersRatPer

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

omit [CinfField Fq K] in
/-- `e_ψ` is `𝔽_q`-linear. -/
theorem expVal_fq_mul_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (c : Fq) (u : K) :
    ψ.expVal (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * u) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * ψ.expVal u := by
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  unfold DrinfeldData.expVal addConst
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [mul_pow, ← map_pow, ← map_pow, hQ, FiniteField.pow_card_pow]
  ring

/-- `e_ψ` commutes with finite sums. -/
theorem expVal_finsetSum_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {ι : Type*} (s : Finset ι)
    (f : ι → K) : ψ.expVal (∑ i ∈ s, f i) = ∑ i ∈ s, ψ.expVal (f i) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  exact map_sum (AddMonoidHom.mk' ψ.expVal (u3_expVal_add ψ hs)) f s

omit [Fintype Fq] [CinfField Fq K] in
/-- `a(θ) = ∑_k a_k θ^k`. -/
theorem polyTheta_eq_sum_rp (a : Polynomial Fq) :
    algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) =
      ∑ k ∈ Finset.range (a.natDegree + 1),
        algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) * theta Fq K ^ k := by
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, theta]
  rfl

/-- Coefficient identity behind `f_{a(θ)u} = a(t) f_u (+ polynomial)`: for `deg a ≤ b`, or for
`u ∈ Λ` and any `b`, `e(a(θ) u/θ^{b+1}) = ∑_{k ≤ b} a_k e(u/θ^{b-k+1})`. -/
theorem expVal_polyTheta_tower_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (a : Polynomial Fq)
    (u : K) (b : ℕ) (h : a.natDegree ≤ b ∨ u ∈ ψ.kerExp) :
    ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) *
        (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * u)) =
      ∑ k ∈ Finset.range (b + 1), algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
        ψ.expVal ((theta Fq K)⁻¹ ^ (b - k + 1) * u) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set θ := theta Fq K
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  set T : ℕ → K := fun k => algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
    ψ.expVal (θ⁻¹ ^ (b + 1) * θ ^ k * u)
  have hL : ψ.expVal (θ⁻¹ ^ (b + 1) *
      (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * u)) =
      ∑ k ∈ Finset.range (a.natDegree + 1), T k := by
    rw [polyTheta_eq_sum_rp, Finset.sum_mul, Finset.mul_sum, expVal_finsetSum_rp ψ hs]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show θ⁻¹ ^ (b + 1) * (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
      θ ^ k * u) = algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
      (θ⁻¹ ^ (b + 1) * θ ^ k * u) by ring, expVal_fq_mul_rp ψ hs]
  have hlow : ∀ k, k ≤ b → θ⁻¹ ^ (b + 1) * θ ^ k = θ⁻¹ ^ (b - k + 1) := by
    intro k hk
    rw [show b + 1 = (b - k + 1) + k by omega, pow_add, mul_assoc, inv_pow θ k,
      inv_mul_cancel₀ (pow_ne_zero _ hθ), mul_one]
  have hhigh : ∀ k, b < k → T k = 0 := by
    intro k hk
    rcases h with h | hu
    · simp only [T, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk), map_zero,
        zero_mul]
    · have he : θ⁻¹ ^ (b + 1) * θ ^ k = θ ^ (k - (b + 1)) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + (b + 1) := ⟨k - (b + 1), by omega⟩
        rw [Nat.add_sub_cancel, pow_add θ m (b + 1), inv_pow, mul_comm (θ ^ m), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hθ), one_mul]
      have hmem := kerExp_smul_mem ψ hs (Polynomial.X ^ (k - (b + 1))) hu
      simp only [map_pow, RatFunc.algebraMap_X] at hmem
      have h0 : ψ.expVal (θ⁻¹ ^ (b + 1) * θ ^ k * u) = 0 := by
        rw [he]; exact hmem
      simp only [T, h0, mul_zero]
  have hdeg : ∀ k, a.natDegree < k → T k = 0 := by
    intro k hk
    simp only [T, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, zero_mul]
  set N := max a.natDegree b + 1
  have h1 : ∑ k ∈ Finset.range (a.natDegree + 1), T k = ∑ k ∈ Finset.range N, T k := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
    simp only [Finset.mem_range] at hk hk'
    exact hdeg k (by omega)
  have h2 : ∑ k ∈ Finset.range (b + 1), T k = ∑ k ∈ Finset.range N, T k := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
    simp only [Finset.mem_range] at hk hk'
    exact hhigh k (by omega)
  rw [hL, h1, ← h2]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [T]
  rw [hlow k (by simpa [Nat.lt_succ_iff] using hk)]

/-- The `q^m`-power Frobenius of `K` as a ring endomorphism. -/
def frobPowRP (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (m : ℕ) : C →+* C where
  toFun x := x ^ (Fintype.card Fq ^ m)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  map_add' x y := add_pow_card_pow_G Fq x y m

theorem zero_mem_kerExp_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) : (0 : K) ∈ ψ.kerExp := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  exact (AddMonoidHom.mk' ψ.expVal (u3_expVal_add ψ hs)).map_zero

theorem add_mem_kerExp_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {u v : K}
    (hu : u ∈ ψ.kerExp) (hv : v ∈ ψ.kerExp) : u + v ∈ ψ.kerExp := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hu0 : ψ.expVal u = 0 := hu
  have hv0 : ψ.expVal v = 0 := hv
  show ψ.expVal (u + v) = 0
  rw [u3_expVal_add ψ hs, hu0, hv0, add_zero]

/-- A rational period `ω' ∈ E Λ` has a nonzero polynomial multiple `a(θ) ω'` in `Λ`. -/
theorem exists_poly_mul_mem_kerExp_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {ω' : K}
    (hω' : ω' ∈ Submodule.span (endField ψ) ψ.kerExp) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧
      algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * ω' ∈ ψ.kerExp := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  obtain ⟨hfd, hr⟩ := kSpanLattice_finrank ψ hs
  have hne : kSpanLattice ψ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; exact ψ.r_pos.ne hr
  have hstab := adjoin_le_stabAlg (kSpanLattice ψ) hne (endDiffs ψ)
    (fun x hx v hv => endDiffs_mul_kSpan hx hv)
  have hk : ω' ∈ kSpanLattice ψ := by
    induction hω' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => exact hstab a a.2 x hx
  clear hω'
  set pθ : Polynomial Fq → K := fun a =>
    algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a)
  change ∃ a : Polynomial Fq, a ≠ 0 ∧ pθ a * ω' ∈ ψ.kerExp
  induction hk using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa [pθ] using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simpa using zero_mem_kerExp_rp ψ hs⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, hx'⟩ := hx
    obtain ⟨a2, ha2, hy'⟩ := hy
    refine ⟨a1 * a2, mul_ne_zero ha1 ha2, ?_⟩
    have e : pθ (a1 * a2) * (x + y) = pθ a2 * (pθ a1 * x) + pθ a1 * (pθ a2 * y) := by
      simp only [pθ, map_mul]; ring
    rw [e]
    exact add_mem_kerExp_rp ψ hs (kerExp_smul_mem ψ hs a2 hx') (kerExp_smul_mem ψ hs a1 hy')
  | smul c x _ hx =>
    obtain ⟨a1, ha1, hx'⟩ := hx
    refine ⟨c.denom * a1, mul_ne_zero (RatFunc.denom_ne_zero c) ha1, ?_⟩
    have hd : algebraMap (Polynomial Fq) (RatFunc Fq) c.denom * c =
        algebraMap (Polynomial Fq) (RatFunc Fq) c.num := by
      have hc := RatFunc.num_div_denom c
      rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c))] at hc
      rw [hc, mul_comm]
    have e : pθ (c.denom * a1) * (c • x) = pθ c.num * (pθ a1 * x) := by
      simp only [pθ, Algebra.smul_def, map_mul]
      rw [← hd, map_mul]; ring
    rw [e]
    exact kerExp_smul_mem ψ hs _ hx'

/-- The polynomial relation `a(t) f_{ω'} = ∑ p_i(t) f_{λ_i} + P(t)` between tower series, pushed
along any ring map `σ : K → L` applied coefficientwise. -/
theorem tower_polyRel_rp (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {ι : Type*} [Fintype ι]
    (lam : ι → K) (hlam : ∀ i, lam i ∈ ψ.kerExp) (a : Polynomial Fq) (p : ι → Polynomial Fq)
    (ω' : K)
    (hrel : algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * ω' =
      ∑ i, algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) (p i)) * lam i)
    {L : Type*} [Field L] (σ : K →+* L) :
    ∃ P : Polynomial L,
      ((a.map (σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) :
          Polynomial L) : PowerSeries L) *
          PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω'))) =
        ∑ i, (((p i).map (σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) :
          Polynomial L) : PowerSeries L) *
          PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * lam i))) +
        (P : PowerSeries L) := by
  set R := ((a.map (σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) : Polynomial L) : PowerSeries L) *
      PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω'))) -
    ∑ i, (((p i).map (σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) :
      Polynomial L) : PowerSeries L) *
      PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * lam i)))
  have hcoeff : ∀ (q : Polynomial Fq) (u : K) (b : ℕ),
      PowerSeries.coeff b (((q.map (σ.comp ((algebraMap (RatFunc Fq) K).comp
        (algebraMap Fq (RatFunc Fq)))) : Polynomial L) : PowerSeries L) *
        PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * u)))) =
      σ (∑ k ∈ Finset.range (b + 1),
        algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (q.coeff k)) *
        ψ.expVal ((theta Fq K)⁻¹ ^ (b - k + 1) * u)) := by
    intro q u b
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i ((q.map (σ.comp ((algebraMap (RatFunc Fq) K).comp
        (algebraMap Fq (RatFunc Fq)))) : Polynomial L) : PowerSeries L) *
        PowerSeries.coeff j (PowerSeries.mk
          (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * u)))))]
    simp only [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_mk, map_sum,
      map_mul, RingHom.comp_apply]
  have hR : ∀ b, a.natDegree ≤ b → PowerSeries.coeff b R = 0 := by
    intro b hb
    have h1 := expVal_polyTheta_tower_rp ψ hs a ω' b (Or.inl hb)
    rw [hrel, Finset.mul_sum, expVal_finsetSum_rp ψ hs,
      Finset.sum_congr rfl fun i _ =>
        expVal_polyTheta_tower_rp ψ hs (p i) (lam i) b (Or.inr (hlam i))] at h1
    simp only [R]
    rw [map_sub, map_sum]
    simp only [hcoeff]
    rw [← h1, map_sum, sub_self]
  refine ⟨PowerSeries.trunc a.natDegree R, ?_⟩
  rw [← sub_eq_iff_eq_add']
  ext b
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hb
  · rfl
  · exact hR b (by omega)

end TateTowersRatPer

/-- **W3-CD-N (L). Tate towers and rational periods, setting (N).** For `ψ` over `K` with
`s = 1` there are Tate towers `ω_j` in `K` such that every column at a rational period
`ω' ∈ E_ψ Λ_ψ` is algebraic over `L(t)` adjoined all columns (all lengths) of the towers `ω_j`.
Route. (1) Take an `A`-basis `λ_j` of `Λ_ψ` (`exists_basis_kerExp`) and
`ω_j b = e_ψ(λ_j/θ^{b+1})` (`addConst_funCoeff`); `ψ_T(e(u/θ)) = e(u)` gives the Tate tower
property, and `∑ a_j e(λ_j/θ) = 0` with `a_j ∈ 𝔽_q` gives `∑ a_j λ_j ∈ θΛ`, so `a = 0`.
(2) `colsL arithEv1 𝔭 ψ len (constArg ω')` is the image in `L((t))` of the column series
(`funColAt_eq_colSeq`, `colSeq`) of the tower `b ↦ e_ψ(ω'/θ^{b+1}) ∈ K` (the formal part of
`constArg` is `0`). (3) `ω' ∈ E Λ = k Λ` (`endDiffs_mul_kerExp`), so `a ω' = ∑ p_j λ_j` with
`a, p_j ∈ A`. With `f_u(t) = ∑_b e(u/θ^{b+1}) t^b`: `f_{θu} = t f_u + e(u)`, hence
`a(t) f_{ω'} = ∑ p_j(t) f_{λ_j} + (polynomial with coefficients in K)`, so `f_{ω'}` lies in the
`K(t)`-span of the `f_{λ_j}`. (4) The column entries are hyperderivatives `D_t^{[a]}` of the
coefficientwise Frobenius twists `f^{(j+1)}`; twisting is a ring endomorphism of `K((t))`
(`(g f)^{(i)} = g^{(i)} f^{(i)}`) and `D^{[a]}` satisfies Leibniz, so every column entry at `ω'`
is a polynomial over `K(t)` in column entries of the `λ_j`-towers; map to `L((t))`. -/
theorem exists_tateTowers_ratPer_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] :
    ∃ ω : Fin ψ.r → ℕ → K, (∀ j, ω j ∈ TateTower K ψ) ∧
      (∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a j)) *
        ω j 0 = 0 → a = 0) ∧
      ∀ (len : ℕ) (ω' : K) (idx : Fin len × Fin ψ.r),
        ω' ∈ Submodule.span (endField ψ) ψ.kerExp →
        IsAlgebraic (IntermediateField.adjoin (RatFunc (LL K n 𝔭))
          {z | ∃ (j : Fin ψ.r) (l : ℕ) (idx' : Fin l × Fin ψ.r),
            z = HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (colSeq (Fintype.card Fq) l ψ.r
              (fun b => algebraMap K (LL K n 𝔭) (ω j b)) idx')})
          (colsL arithEv1 𝔭 ψ len (constArg ω') idx) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  obtain ⟨lam, hind, hΛ⟩ := exists_basis_kerExp ψ hs
  have hlam : ∀ i, lam i ∈ ψ.kerExp := by
    intro i; rw [hΛ]; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
  set θ := theta Fq K with hθdef
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  have hTθ : ∀ u, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (ψ.expVal u) = ψ.expVal (θ * u) := by
    intro u
    rw [evalAdd_phiCoeffsG_eq_sum]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_expVal_finite (isMorphG_phi ψ hs) (phiCoeffsG_support ψ) u]
    simp [DrinfeldData.phiCoeffsG, θ]
  refine ⟨fun i b => ψ.expVal (θ⁻¹ ^ (b + 1) * lam i), fun i => ⟨?_, fun b => ?_⟩, ?_, ?_⟩
  · show evalAdd _ _ (ψ.expVal (θ⁻¹ ^ (0 + 1) * lam i)) = 0
    rw [hTθ, ← mul_assoc, zero_add, pow_one, mul_inv_cancel₀ hθ, one_mul]
    exact hlam i
  · show evalAdd _ _ (ψ.expVal (θ⁻¹ ^ (b + 1 + 1) * lam i)) = ψ.expVal (θ⁻¹ ^ (b + 1) * lam i)
    rw [hTθ, ← mul_assoc, pow_succ' _ (b + 1), ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
  · intro a ha
    set τ : Fq → K := fun c => algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)
    have h1 : θ⁻¹ * ∑ j, τ (a j) * lam j ∈ ψ.kerExp := by
      show ψ.expVal _ = 0
      rw [Finset.mul_sum, expVal_finsetSum_rp ψ hs, ← ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show θ⁻¹ * (τ (a j) * lam j) = τ (a j) * (θ⁻¹ ^ (0 + 1) * lam j) by ring,
        expVal_fq_mul_rp ψ hs]
    rw [hΛ] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 : ∑ j, algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.C (a j) - Polynomial.X * c j)) * lam j = 0 := by
      simp only [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← hc, ← mul_assoc]
      change (∑ j, τ (a j) * lam j) - θ * θ⁻¹ * _ = 0
      rw [mul_inv_cancel₀ hθ, one_mul, sub_self]
    have h3 := hind _ h2
    funext j
    have := congrArg (fun q : Polynomial Fq => q.coeff 0) (congrFun h3 j)
    simpa using this
  · rintro len ω' ⟨c, j⟩ hω'
    obtain ⟨a, ha0, hamem⟩ := exists_poly_mul_mem_kerExp_rp ψ hs hω'
    rw [hΛ] at hamem
    obtain ⟨p, hp⟩ := hamem
    set L := LL K n 𝔭
    let σ : K →+* L := (algebraMap K L).comp (frobPowRP (Fq := Fq) K (j.1 + 1))
    have hσ : ∀ x, σ x = algebraMap K L x ^ (Fintype.card Fq ^ (j.1 + 1)) := by
      intro x; show algebraMap K L (x ^ _) = _; rw [map_pow]
    obtain ⟨P, hP⟩ := tower_polyRel_rp ψ hs lam hlam a p ω' hp σ
    set F := IntermediateField.adjoin (RatFunc L)
      {z | ∃ (j : Fin ψ.r) (l : ℕ) (idx' : Fin l × Fin ψ.r),
        z = HahnSeries.ofPowerSeries ℤ L (colSeq (Fintype.card Fq) l ψ.r
          (fun b => algebraMap K L (ψ.expVal (θ⁻¹ ^ (b + 1) * lam j))) idx')}
    have hinj : Function.Injective
        (σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) :=
      RingHom.injective _
    have hQ0 : ψ.Q0 ≠ 0 := by rw [hQ]; exact Fintype.card_ne_zero
    have key := isAlgebraic_hasseT_of_polyRel F _ ((Polynomial.map_ne_zero_iff hinj).2 ha0)
      _ P _ _ hP (fun c' i => by
        have hz : HahnSeries.ofPowerSeries ℤ L (hasseT c' (PowerSeries.mk
            fun b => σ (ψ.expVal (θ⁻¹ ^ (b + 1) * lam i)))) ∈ F := by
          refine IntermediateField.subset_adjoin _ _ ⟨i, c' + 1, (⟨c', Nat.lt_succ_self c'⟩, j), ?_⟩
          congr 1
          ext b
          simp [colSeq, coeff_hasseT, hσ]
        exact isAlgebraic_algebraMap (⟨_, hz⟩ : F)) c.1
    convert key using 2
    simp only [colsL]
    congr 1
    ext b
    simp only [funColAt, PowerSeries.coeff_mk, coeff_hasseT, valAt, constArg, addSubst_zero hQ0,
      map_zero, add_zero, arithEv1, addConst_funCoeff, hσ]
    rw [hQ, ← IsScalarTower.algebraMap_apply K (SS K n 𝔭) L]

/-- **W3-CD (N), corrected statement.** As the former finite-`P` `columns_arith_descent`, with
the family `P` indexed by an arbitrary type `J` (a finite `P` cannot exist in general: the
columns at rational periods of all lengths have infinite transcendence degree). -/
theorem columns_arith_descent_J (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K) (hs : ∀ lam, (ψ lam).s = 1)
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (B : LiftData K n ℓ)
    (hind : ∀ lam, LinearIndependent (endField (ψ lam))
      (fun k => Submodule.Quotient.mk (p := perSpanS (ψ lam) 𝔭) ((B.arg lam k).toS 𝔭))) :
    ∃ (M : IntermediateField (RatFunc Fq) (LL K n 𝔭))
      (Y : B.Idx (fun lam => (ψ lam).r) → PowerSeries M) (J : Type w) (P : J → PowerSeries M),
      (∀ p, PowerSeries.map (algebraMap M (LL K n 𝔭)) (Y p) =
        funColAt arithEv1 𝔭 (ψ p.1) (B.len p.1 p.2.1) (B.arg p.1 p.2.1) p.2.2) ∧
      AlgebraicIndependent (RatFunc M)
        (Sum.elim (fun p => (HahnSeries.ofPowerSeries ℤ M (Y p) : LaurentSeries M))
          (fun i => (HahnSeries.ofPowerSeries ℤ M (P i) : LaurentSeries M))) ∧
      ∀ z ∈ ratPerCols ψ 𝔭, IsAlgebraic
        (IntermediateField.adjoin (RatFunc (LL K n 𝔭)) (Set.range fun i =>
          (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
            (PowerSeries.map (algebraMap M (LL K n 𝔭)) (P i)) : LaurentSeries (LL K n 𝔭)))) z := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set q := Fintype.card Fq
  set L := LL K n 𝔭
  have hQ : ∀ lam, (ψ lam).Q0 = q := fun lam => by rw [DrinfeldData.Q0, hs lam, pow_one]
  let α : ∀ lam, Fin (B.nL lam) → L := fun lam k =>
    valAt arithEv1 𝔭 (ψ lam).Q0 (ψ lam).expCoeff (B.arg lam k)
  obtain ⟨K₀, hκ, hαK, hfg, hHom, hsep₀, hiso₀, hα₀⟩ := descent_data_rel ψ hs hsep hiso B.nL α
    (fun lam e he hrel =>
      endpoints_indep_arith_proof (ψ lam) (hs lam) 𝔭 (B.arg lam) (hind lam) e he hrel)
  have hev : ∀ lam (y : L),
      evalAdd q ((ψ lam).descendTo K₀ (hκ lam)).phiCoeffsG y =
        ∑ j ∈ Finset.range ((ψ lam).r + 1), algebraMap K L ((ψ lam).phiCoeffsG j) * y ^ (q ^ j) := by
    intro lam y
    rw [evalAdd_phiCoeffsG_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← DrinfeldData.descendTo_phiCoeffsG (ψ lam) K₀ (hκ lam) j]
    rfl
  have hevK : ∀ lam (y : K), algebraMap K L (evalAdd q (ψ lam).phiCoeffsG y) =
      evalAdd q ((ψ lam).descendTo K₀ (hκ lam)).phiCoeffsG (algebraMap K L y) := by
    intro lam y
    rw [hev, evalAdd_phiCoeffsG_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]
    rfl
  choose ω hω hωb hrat using fun lam => exists_tateTowers_ratPer_arith (ψ lam) (hs lam) 𝔭
  obtain ⟨M, Y, J, P, hY, hYP, halgT⟩ := columns_descent_generic_tate hP hT K₀ hfg
    (fun lam => (ψ lam).descendTo K₀ (hκ lam)) hs hHom hsep₀ hiso₀
    (fun lam j b => algebraMap K L (ω lam j b))
    (fun lam j => ⟨by rw [← hevK, (hω lam j).1, map_zero],
      fun b => by rw [← hevK, (hω lam j).2 b]⟩)
    (fun lam a ha => hωb lam a ((algebraMap K L).injective (by
      rw [map_sum, map_zero, ← ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply])))
    B.nL (fun lam k => ⟨α lam k, hαK lam k⟩) hα₀
    (fun lam k => towerAt arithEv1 𝔭 (ψ lam) (B.arg lam k))
    (fun lam k => by rw [hev]; exact (towerAt_div_arith_proof 𝔭 (ψ lam) (hs lam) _).1)
    (fun lam k b => by rw [hev]; exact (towerAt_div_arith_proof 𝔭 (ψ lam) (hs lam) _).2 b)
    B.len
  refine ⟨M, Y, J, P, fun p => ?_, hYP, ?_⟩
  · rw [hY p, funColAt_eq_colSeq, hQ]
    rfl
  · rintro z ⟨lam, len, ω', idx, hω', rfl⟩
    refine isAlgebraic_of_adjoin_isAlgebraic (hrat lam len ω' idx hω') ?_
    rintro y ⟨j, l, idx', rfl⟩
    exact halgT lam j l idx'

/- Removed (opus-wire, 2026-12-24): the former `columns_arith_descent`, the descent package of
setting (N) with a *finite* family `P : Fin m → PowerSeries M` (the columns of a Tate basis
reduced to a transcendence basis over `M(t)`). Its finite form cannot hold in general (the columns
at rational periods of all lengths have infinite transcendence degree); `columns_arith_proof` now
uses the corrected `columns_arith_descent_J` above, with `P` indexed by an arbitrary type `J`. -/

/-- Proposition `columns`, setting (F): proof of `columns_rel`. -/
theorem columns_rel_proof (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq C) (hs : ∀ lam, (ψ lam).s = 1)
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (B : LiftData C n ℓ)
    (hc : ∀ lam k, (B.arg lam k).c = 0)
    (hind : ∀ lam, LinearIndependent (endField (ψ lam)) (fun k => (B.arg lam k).toS 𝔭)) :
    AlgebraicIndependent (RatFunc (LL C n 𝔭)) (liftCols relEv1 𝔭 ψ B) := by
  obtain ⟨M, Y, hY, hYind⟩ := columns_rel_descent hP hT ψ hs hsep hiso 𝔭 B hc hind
  have h := algebraicIndependent_laurent_extend (L := LL C n 𝔭) Y hYind
  convert h using 1
  funext p
  simp only [liftCols, colsL, hY]

/-- Proposition `columns`, setting (N): proof of `columns_arith`. -/
theorem columns_arith_proof (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K) (hs : ∀ lam, (ψ lam).s = 1)
    (hsep : ∀ lam, Algebra.IsSeparable (RatFunc Fq) (endField (ψ lam)))
    (hiso : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (B : LiftData K n ℓ)
    (hind : ∀ lam, LinearIndependent (endField (ψ lam))
      (fun k => Submodule.Quotient.mk (p := perSpanS (ψ lam) 𝔭) ((B.arg lam k).toS 𝔭))) :
    AlgebraicIndependent (IntermediateField.adjoin (RatFunc (LL K n 𝔭)) (ratPerCols ψ 𝔭))
      (liftCols arithEv1 𝔭 ψ B) := by
  obtain ⟨M, Y, J, P, hY, hYP, hper⟩ := columns_arith_descent_J hP hT ψ hs hsep hiso 𝔭 B hind
  have h := algebraicIndependent_laurent_extend (L := LL K n 𝔭) (Sum.elim Y P)
    (by convert hYP using 1; funext i; rcases i with i | i <;> rfl)
  have h' : AlgebraicIndependent (RatFunc (LL K n 𝔭))
      (Sum.elim (liftCols arithEv1 𝔭 ψ B) (fun i =>
        (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
          (PowerSeries.map (algebraMap M (LL K n 𝔭)) (P i)) : LaurentSeries (LL K n 𝔭)))) := by
    convert h using 1
    funext i
    rcases i with p | i
    · simp only [Sum.elim_inl, liftCols, colsL, hY]
    · rfl
  have h2 := (AlgebraicIndependent.sumElim_iff.1 h').2
  open scoped IntermediateField.algebraAdjoinAdjoin in
  exact AlgebraicIndependent.of_isAlgebraic_base _ _ _
    (h2.extendScalars (IntermediateField.adjoin (RatFunc (LL K n 𝔭)) _)) hper

end ColumnsProofs

/-! ### Wave 3: the functional transcendence degree (Theorem `joint`, first assertion)

Split in `Drinfeld/PhaseCJoint.lean` (module docstring there). The pieces below use wave-2
lemmas as black boxes. -/

section Wave3

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **W3-N0 (S).** The representatives have separable endomorphism fields (setting (N)):
`ψ_λ` is isogenous to some `φ_i^♮` (`cls_surj`), so `E_{ψ_λ} = E_{φ_i^♮}` (`endField_eq_of_isog`),
which is separable (`midentity_end`). -/
theorem classData_endField_sep {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (lam : Fin cd.ℓ) : Algebra.IsSeparable (RatFunc Fq) (endField (cd.ψ lam)) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  obtain ⟨i, rfl⟩ := cd.cls_surj lam
  rw [← endField_eq_of_isog (cd.iso_morph i) (cd.iso_ne i)]
  exact (midentity_end (N i)).2.1

/-- **W3-N0' (M). Separability of `E_{φ^♮}` in setting (F)** (review §5, open point 1). Route:
morphisms over `C` have coefficients algebraic over `k` (`sec:norm`, paragraph 2), so the
statement only concerns the algebraic closure `k̄ ⊆ C`; embed `k̄` into a `C_∞`-like field and
transport `midentity_end` (equivalently: prove `endField_finiteDimensional` and `endField_sep`
over `k̄`). -/
theorem endField_nat_sep_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ : DrinfeldData Fq C} (N : NormData φ) :
    Algebra.IsSeparable (RatFunc Fq) (endField N.φnat) := by
  have hE := endField_finiteDimensional_rel φ N.P_morph.1
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hm : ∃ k, N.m = ringChar Fq ^ k := ⟨k, N.m_eq.trans hk⟩
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have hEq : endField N.φ' = endField φ := (endField_eq_of_isog N.P_morph hPne).symm
  have h1 : endField N.φnat = IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ x ∈ endField N.φ', y = x ^ N.m} := by
    show IntermediateField.adjoin (RatFunc Fq) (endDiffs N.φnat) = _
    rw [endDiffs_nat N hm]
    exact adjoin_pow_eq N.m hm _
  rw [h1, IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro _ ⟨x, hx, rfl⟩
  rw [hEq] at hx
  rw [N.m_eq]
  exact isSeparable_pow_finInsepDegree (endField φ) hx

/-- Setting (F) version of `classData_endField_sep`, from `endField_nat_sep_rel`. -/
theorem classData_endField_sep_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (lam : Fin cd.ℓ) : Algebra.IsSeparable (RatFunc Fq) (endField (cd.ψ lam)) := by
  obtain ⟨i, rfl⟩ := cd.cls_surj lam
  rw [← endField_eq_of_isog (cd.iso_morph i) (cd.iso_ne i)]
  exact endField_nat_sep_rel (N i)

/-- **W3-N1 (S). Normalization, setting (N).** The columns of `ψ_{cls i}` of length `b_i` at
`u_i = β_i ξ_i^{m_i}` are algebraic over the original columns: `reshape_func` (`φ_i` at `ξ_i`
versus `φ_i^♮` at `ξ_i^{m_i}`, length `m_i l_i`), then `isog_func` for `β_i`. -/
theorem joint_normalize_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (F : Family Fq K) (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (p : Σ i : Fin F.n, Fin (cd.b i) × Fin (cd.ψ (cd.cls i)).r) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc (F.L 𝔭))
      (Set.range fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j) : LaurentSeries (F.L 𝔭))))
      (normCols arithEv1 cd c 𝔭 p) := by
  obtain ⟨i, idx⟩ := p
  have hR := (reshape_func (N i) (N i).m_ne_zero 𝔭 (F.l i) (F.arg c i)).2
  have hI := (isog_func (cd.iso_morph i) (cd.iso_ne i) 𝔭 ((N i).m * F.l i)
    ((F.arg c i).pow (N i).m (N i).m_ne_zero)).2 idx
  have hsub : (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL K F.n 𝔭)
      (funColAt arithEv1 𝔭 (F.φ i) (F.l i) (F.arg c i) j) : LaurentSeries (LL K F.n 𝔭))) ⊆
      Set.range fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j) : LaurentSeries (F.L 𝔭)) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, by dsimp only; rw [F.funCol_eq_funColAt (arithEv c) arithEv1 c (fun _ _ _ => rfl)]⟩
  exact isAlgebraic_adjoin_trans _ _
    (fun k => isAlgebraic_of_le (IntermediateField.adjoin.mono _ _ _ hsub) (hR k)) hI

/-- **W3-N1' (S). Normalization, setting (F).** Same with `reshape_func_rel`, `isog_func_rel`. -/
theorem joint_normalize_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (p : Σ i : Fin F.n, Fin (cd.b i) × Fin (cd.ψ (cd.cls i)).r) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc (F.L 𝔭))
      (Set.range fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j) : LaurentSeries (F.L 𝔭))))
      (normCols relEv1 cd (fun _ => (0 : C)) 𝔭 p) := by
  obtain ⟨i, idx⟩ := p
  have hR := (reshape_func_rel (N i) (N i).m_ne_zero 𝔭 (F.l i) (F.arg (fun _ => 0) i)).2
  have hI := (isog_func_rel (cd.iso_morph i) (cd.iso_ne i) 𝔭 ((N i).m * F.l i)
    ((F.arg (fun _ => 0) i).pow (N i).m (N i).m_ne_zero)).2 idx
  have hsub : (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL C F.n 𝔭)
      (funColAt relEv1 𝔭 (F.φ i) (F.l i) (F.arg (fun _ => 0) i) j) :
        LaurentSeries (LL C F.n 𝔭))) ⊆
      Set.range fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j) : LaurentSeries (F.L 𝔭)) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, by dsimp only; rw [F.funCol_eq_funColAt relEv relEv1 (fun _ => 0) (fun _ _ _ => rfl)]⟩
  exact isAlgebraic_adjoin_trans _ _
    (fun k => isAlgebraic_of_le (IntermediateField.adjoin.mono _ _ _ hsub) (hR k)) hI

/-- Helper for W3-B: `toS` of `∑ e_i ξ_i` is `∑ e_i toS(ξ_i)`. -/
theorem FormalArg.toS_lin {C : Type*} [Field C] {n k : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (e : Fin k → C) (x : Fin k → FormalArg C n) :
    (FormalArg.lin e x).toS 𝔭 = ∑ t, algebraMap C (SS C n 𝔭) (e t) * (x t).toS 𝔭 := by
  simp only [FormalArg.toS, FormalArg.lin, map_sum, map_mul, mul_add, Finset.sum_add_distrib]
  rfl

/-- Helper for W3-B: elements of `W_{λj}` are `E_λ`-combinations of the `u_i` with `cls i = λ`, `b_i ≥ j`. -/
theorem ClassData.W_mem_repr {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (lam : Fin cd.ℓ) (j : ℕ) {y : F.S 𝔭}
    (hy : y ∈ cd.W c 𝔭 lam j) :
    ∃ (m : ℕ) (e : Fin m → C) (σ : Fin m → Fin F.n), (∀ t, e t ∈ endField (cd.ψ lam)) ∧
      (∀ t, cd.cls (σ t) = lam ∧ j ≤ cd.b (σ t)) ∧
      y = ∑ t, algebraMap C (F.S 𝔭) (e t) * cd.u c 𝔭 (σ t) := by
  let I := {i : Fin F.n // cd.cls i = lam ∧ j ≤ cd.b i}
  have hset : {y | ∃ i, cd.cls i = lam ∧ j ≤ cd.b i ∧ y = cd.u c 𝔭 i} =
      Set.range (fun i : I => cd.u c 𝔭 i.1) := by
    ext y; constructor
    · rintro ⟨i, h1, h2, rfl⟩; exact ⟨⟨i, h1, h2⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2.1, i.2.2, rfl⟩
  unfold ClassData.W at hy
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨a, rfl⟩ := hy
  let σ := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun t => (a (σ t) : C), fun t => (σ t).1, fun t => (a (σ t)).2,
    fun t => (σ t).2, ?_⟩
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Algebra.smul_def (A := F.S 𝔭) (a (σ t)) _

/-- Helper for W3-B': with `c = 0`, `toS` of the normalized argument is `u_i`. -/
theorem normArg_toS_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) :
    (normArg cd (fun _ => (0 : C)) i).toS 𝔭 = cd.u (fun _ => 0) 𝔭 i := by
  simp [normArg, FormalArg.toS, FormalArg.smul, FormalArg.pow, ClassData.u, Family.xi,
    Family.arg, (N i).m_ne_zero, Ideal.Quotient.mk_algebraMap]

/-- Helper for W3-B, W3-B': lift and period data for one class (`filtration_basis` and
`W_mem_repr`). -/
theorem basisChange_core {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (hu : ∀ i, (normArg cd c i).toS 𝔭 = cd.u c 𝔭 i) (lam : Fin cd.ℓ)
    (P : Submodule (endField (cd.ψ lam)) (F.S 𝔭)) :
    ∃ (nP : ℕ) (per : Fin nP → F.S 𝔭) (perLen : Fin nP → ℕ)
      (nL : ℕ) (arg : Fin nL → FormalArg C F.n) (liftLen : Fin nL → ℕ),
      (∀ k, 1 ≤ perLen k ∧ per k ∈ cd.W c 𝔭 lam (perLen k) ⊓ P) ∧
      (∀ j, 1 ≤ j → cd.W c 𝔭 lam j ⊓ P ≤
        Submodule.span (endField (cd.ψ lam)) (per '' {k | j ≤ perLen k})) ∧
      (∀ k, 1 ≤ liftLen k) ∧
      (∀ k, ∃ (m : ℕ) (e : Fin m → C) (σ : Fin m → Fin F.n), (∀ t, e t ∈ endField (cd.ψ lam)) ∧
        (∀ t, cd.cls (σ t) = lam ∧ liftLen k ≤ cd.b (σ t)) ∧
        arg k = FormalArg.lin e (fun t => normArg cd c (σ t))) ∧
      LinearIndependent (endField (cd.ψ lam))
        (fun k => Submodule.Quotient.mk (p := P) ((arg k).toS 𝔭)) ∧
      ∑ k, liftLen k = ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b), dCount (cd.W c 𝔭 lam j) P := by
  have hanti : Antitone (cd.W c 𝔭 lam) := by
    intro a b hab
    apply Submodule.span_mono
    rintro y ⟨i, h1, h2, rfl⟩
    exact ⟨i, h1, le_trans hab h2, rfl⟩
  have htop : ∀ j, Finset.univ.sup cd.b < j → cd.W c 𝔭 lam j = ⊥ := by
    intro j hj
    rw [ClassData.W, Submodule.span_eq_bot]
    rintro y ⟨i, -, h2, rfl⟩
    exfalso
    have := Finset.le_sup (f := cd.b) (Finset.mem_univ i)
    omega
  have hfin : ∀ j, FiniteDimensional (endField (cd.ψ lam)) (cd.W c 𝔭 lam j) := by
    intro j
    apply FiniteDimensional.span_of_finite
    refine (Set.finite_range (cd.u c 𝔭)).subset ?_
    rintro y ⟨i, -, -, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨nP, per, perLen, nL, lift, liftLen, hper, hlift, hspan, hind, hsum⟩ :=
    filtration_basis (cd.W c 𝔭 lam) hanti _ htop hfin P
  have hrep : ∀ k, ∃ (m : ℕ) (e : Fin m → C) (σ : Fin m → Fin F.n),
      (∀ t, e t ∈ endField (cd.ψ lam)) ∧ (∀ t, cd.cls (σ t) = lam ∧ liftLen k ≤ cd.b (σ t)) ∧
      lift k = ∑ t, algebraMap C (F.S 𝔭) (e t) * cd.u c 𝔭 (σ t) :=
    fun k => cd.W_mem_repr c 𝔭 lam _ (hlift k).2
  choose m e σ he hσ hlk using hrep
  refine ⟨nP, per, perLen, nL, fun k => FormalArg.lin (e k) (fun t => normArg cd c (σ k t)),
    liftLen, hper, hspan, fun k => (hlift k).1, fun k => ⟨m k, e k, σ k, he k, hσ k, rfl⟩, ?_, hsum⟩
  convert hind using 2 with k
  rw [FormalArg.toS_lin, hlk k]
  simp only [hu]

/-- Helper for W3-B: columns of `ψ_λ` at `u_i` (`cls i = λ`) are normalized columns. -/
theorem normCols_mem_range {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (ev1 : ℕ → (ℕ → C) → C → C)
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (lam : Fin cd.ℓ) (i : Fin F.n) (hi : cd.cls i = lam)
    (j : Fin (cd.b i) × Fin (cd.ψ lam).r) :
    (HahnSeries.ofPowerSeries ℤ (LL C F.n 𝔭) (funColAt ev1 𝔭 (cd.ψ lam) (cd.b i)
      (normArg cd c i) j) : LaurentSeries (LL C F.n 𝔭)) ∈ Set.range (normCols ev1 cd c 𝔭) := by
  subst hi
  exact ⟨⟨i, j⟩, rfl⟩

/-- Helper for W3-B: `toS` of the normalized argument is `u_i` (`m_i` is a power of `p`). -/
theorem normArg_toS_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {F : Family Fq K} (hs : ∀ i, (F.φ i).s = 1) {N : ∀ i, NormData (F.φ i)}
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (i : Fin F.n) :
    (normArg cd c i).toS 𝔭 = cd.u c 𝔭 i := by
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField (F.φ i))
    (endField_finiteDimensional (F.φ i) (hs i))
  have hm : (N i).m = ringChar Fq ^ k := (N i).m_eq.trans hk
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have hinj : Function.Injective ((algebraMap K (F.S 𝔭)).comp
      ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) := by
    have : Nontrivial (F.S 𝔭) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹_›)
    exact RingHom.injective _
  have : CharP (F.S 𝔭) (ringChar Fq) := charP_of_injective_ringHom hinj _
  simp only [normArg, FormalArg.toS, FormalArg.smul, FormalArg.pow, ClassData.u, Family.xi,
    Family.arg, map_mul, map_pow, hm, add_pow_char_pow]
  rw [mul_add]
  rfl

/-- Helper for W3-B: columns depend only on the image of the argument in `S`
(`valAt_congr_arith`). -/
theorem funColAt_congr_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (ψ : DrinfeldData Fq K)
    (hs : ψ.s = 1) (len : ℕ) (x y : FormalArg K n) (hxy : x.toS 𝔭 = y.toS 𝔭) :
    funColAt arithEv1 𝔭 ψ len x = funColAt arithEv1 𝔭 ψ len y := by
  funext ⟨a, j⟩
  simp only [funColAt, valAt_congr_arith 𝔭 ψ hs x y hxy]

/-- Helper for W3-B: algebraicity descends along an injective algebra map. -/
theorem isAlgebraic_adjoin_of_injective {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (ι : K →ₐ[k] L) (T : Set K) {y : K}
    (h : IsAlgebraic (IntermediateField.adjoin k (ι '' T)) (ι y)) :
    IsAlgebraic (IntermediateField.adjoin k T) y := by
  set A := IntermediateField.adjoin k T
  rw [← IntermediateField.adjoin_map] at h
  set e := IntermediateField.equivMap A ι
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map (e.symm : A.map ι →+* A), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0
  · apply ι.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    rw [Polynomial.aeval_def] at hp
    convert hp using 2
    ext a
    simp only [RingHom.coe_comp, Function.comp_apply]
    have := IntermediateField.coe_equivMap_apply A ι (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm

/-- **W3-B (M). Basis change, setting (N)** (proof of Theorem `joint`, paragraph 2). There are
period vectors `ω ∈ E_λ Λ_λ` (lengths `≥ 1`) and lifts, whose columns are algebraic over the
normalized columns, such that the period field `𝒫` (defining `g`) is algebraic over the
observations at the period vectors, the lifts are linearly independent over `E_λ` modulo `P_λ`,
and `∑_λ n_λ ∑_k len = ∑_λ n_λ ∑_j d_{λj}`. Route: `filtration_basis` for `W_{λj}` (spans of the
`u_i = (normArg i).toS`, `toS` of `normArg` is `cd.u` since `m_i` is a power of `p`) and
`P = periodSpace λ`; write every vector as `FormalArg.lin` of the `normArg i` with `b_i ≥ len`;
`isog_lincomb_func` for the columns; for a period vector the combination has image
`algebraMap ω` in `S`, so `valAt_congr_arith` replaces it by `constArg ω`
(`span_image` for `ω ∈ E Λ`); `isog_lincomb_obs` and `obsAt_const` (`K → L` injective) for `𝒫`. -/
theorem basisChange_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    ∃ (Bp : PerData K cd.ℓ) (Bl : LiftData K F.n cd.ℓ),
      (∀ lam k, Bp.val lam k ∈ Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp) ∧
      (∀ lam k, 1 ≤ Bp.len lam k) ∧
      (∀ p, IsAlgebraic (IntermediateField.adjoin (RatFunc (LL K F.n 𝔭))
        (Set.range (normCols arithEv1 cd c 𝔭))) (perCols cd.ψ Bp 𝔭 p)) ∧
      (∀ p, IsAlgebraic (IntermediateField.adjoin (RatFunc (LL K F.n 𝔭))
        (Set.range (normCols arithEv1 cd c 𝔭))) (liftCols arithEv1 𝔭 cd.ψ Bl p)) ∧
      (∀ z ∈ cd.periodField c 𝔭,
        IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (Set.range (perObs cd.ψ Bp))) z) ∧
      (∀ lam, LinearIndependent (endField (cd.ψ lam))
        (fun k => Submodule.Quotient.mk (p := perSpanS (cd.ψ lam) 𝔭) ((Bl.arg lam k).toS 𝔭))) ∧
      ∑ lam, (cd.ψ lam).r * ∑ k, Bl.len lam k = sumD cd c 𝔭 (cd.periodSpace 𝔭) := by
  have : Nontrivial (F.S 𝔭) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹_›)
  have hinjS : Function.Injective (algebraMap K (F.S 𝔭)) := RingHom.injective _
  have hu := normArg_toS_arith hs cd c 𝔭
  have hcore := fun lam => basisChange_core cd c 𝔭 hu lam (cd.periodSpace 𝔭 lam)
  choose nP per perLen nL arg liftLen hper hspan hlen1 hrep hind hsum using hcore
  have hω : ∀ lam k, ∃ ω : K, ω ∈ Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp ∧
      algebraMap K (F.S 𝔭) ω = per lam k := by
    intro lam k
    have h : per lam k ∈ (Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp).map
        (IsScalarTower.toAlgHom (endField (cd.ψ lam)) K (F.S 𝔭)).toLinearMap := by
      rw [← Submodule.span_image]
      exact (hper lam k).2.2
    obtain ⟨ω, hω, heq⟩ := h
    exact ⟨ω, hω, heq⟩
  choose ω hωmem hωeq using hω
  refine ⟨⟨nP, ω, perLen⟩, ⟨nL, arg, liftLen⟩, hωmem, fun lam k => (hper lam k).1, ?_, ?_, ?_,
    hind, ?_⟩
  · rintro ⟨lam, k, idx⟩
    obtain ⟨m, e, σ, he, hσ, hrepr⟩ := cd.W_mem_repr c 𝔭 lam _ (hper lam k).2.1
    have htoS : (constArg (ω lam k) : FormalArg K F.n).toS 𝔭 =
        (FormalArg.lin e (fun t => normArg cd c (σ t))).toS 𝔭 := by
      rw [FormalArg.toS_lin]
      simp only [hu]
      rw [← hrepr, ← hωeq]
      simp [FormalArg.toS, constArg]
    have := isog_lincomb_func (cd.ψ_s lam) 𝔭 e he (fun t => normArg cd c (σ t))
      (fun t => cd.b (σ t)) (perLen lam k) (fun t => (hσ t).2) idx
    rw [← funColAt_congr_arith 𝔭 _ (cd.ψ_s lam) _ _ _ htoS] at this
    refine isAlgebraic_of_le (IntermediateField.adjoin_le_iff.2 ?_) this
    rintro _ ⟨t, j', rfl⟩
    exact IntermediateField.subset_adjoin _ _
      (normCols_mem_range arithEv1 cd _ 𝔭 lam (σ t) (hσ t).1 j')
  · rintro ⟨lam, k, idx⟩
    obtain ⟨m, e, σ, he, hσ, h⟩ := hrep lam k
    have := isog_lincomb_func (cd.ψ_s lam) 𝔭 e he (fun t => normArg cd c (σ t))
      (fun t => cd.b (σ t)) (liftLen lam k) (fun t => (hσ t).2) idx
    refine isAlgebraic_of_le (IntermediateField.adjoin_le_iff.2 ?_) (h ▸ this)
    rintro _ ⟨t, j', rfl⟩
    exact IntermediateField.subset_adjoin _ _
      (normCols_mem_range arithEv1 cd _ 𝔭 lam (σ t) (hσ t).1 j')
  · intro z hz
    set A := IntermediateField.adjoin (RatFunc Fq) (Set.range (perObs cd.ψ ⟨nP, ω, perLen⟩))
    let ι := IsScalarTower.toAlgHom (RatFunc Fq) K (LL K F.n 𝔭)
    suffices hle : cd.periodField c 𝔭 ≤ (algebraicClosure A K).restrictScalars (RatFunc Fq) from
      mem_algebraicClosure_iff.1 (hle hz)
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨lam, j, x, hj, ⟨hxE, hxW⟩, idx, rfl⟩
    show _ ∈ algebraicClosure A K
    rw [mem_algebraicClosure_iff]
    have hxP : algebraMap K (F.S 𝔭) x ∈ cd.periodSpace 𝔭 lam :=
      Submodule.apply_mem_span_image_of_mem_span
        (IsScalarTower.toAlgHom (endField (cd.ψ lam)) K (F.S 𝔭)).toLinearMap hxE
    have hsp := hspan lam j hj ⟨hxW, hxP⟩
    rw [Fintype.mem_span_image_iff_exists_fun] at hsp
    obtain ⟨a, ha⟩ := hsp
    let σ := (Fintype.equivFin {k | j ≤ perLen lam k}).symm
    have hx : constArg x = FormalArg.lin (fun t => (a (σ t) : K))
        (fun t => (constArg (ω lam (σ t)) : FormalArg K F.n)) := by
      have hx' : x = ∑ t, (a (σ t) : K) * ω lam (σ t) := by
        apply hinjS
        rw [← ha, ← Equiv.sum_comp σ, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, hωeq]
        exact Algebra.smul_def (A := F.S 𝔭) (a (σ t)) _
      simp only [constArg, FormalArg.lin, mul_zero, Finset.sum_const_zero, ← hx']
    have key := isog_lincomb_obs (cd.ψ_s lam) 𝔭 (fun t => (a (σ t) : K)) (fun t => (a (σ t)).2)
      (fun t => (constArg (ω lam (σ t)) : FormalArg K F.n)) (fun t => perLen lam (σ t)) j
      (fun t => (σ t).2) idx
    rw [← hx] at key
    have hkey : IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        (ι '' Set.range (perObs cd.ψ ⟨nP, ω, perLen⟩))) (ι (obsConst (cd.ψ lam) j x idx)) := by
      have h1 := obsAt_const (cd.ψ lam) 𝔭 j x idx
      refine isAlgebraic_of_le (IntermediateField.adjoin_le_iff.2 ?_) (h1 ▸ key)
      rintro _ ⟨t, j', rfl⟩
      refine IntermediateField.subset_adjoin _ _ ⟨perObs cd.ψ ⟨nP, ω, perLen⟩ ⟨lam, σ t, j'⟩,
        ⟨_, rfl⟩, ?_⟩
      exact (obsAt_const (cd.ψ lam) 𝔭 _ _ j').symm
    exact isAlgebraic_adjoin_of_injective ι _ hkey
  · simp only [sumD, hsum]

/-- **W3-B' (M). Basis change, setting (F).** Lifts with `c = 0`, columns algebraic over the
normalized columns, linearly independent over `E_λ` in `S`, `∑_λ n_λ ∑_k len = Δ`. Route: as
`basisChange_arith` with `P = ⊥` (`filtration_basis`, `isog_lincomb_func_rel`). -/
theorem basisChange_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ Bl : LiftData C F.n cd.ℓ,
      (∀ lam k, (Bl.arg lam k).c = 0) ∧
      (∀ p, IsAlgebraic (IntermediateField.adjoin (RatFunc (LL C F.n 𝔭))
        (Set.range (normCols relEv1 cd (fun _ => (0 : C)) 𝔭))) (liftCols relEv1 𝔭 cd.ψ Bl p)) ∧
      (∀ lam, LinearIndependent (endField (cd.ψ lam)) (fun k => (Bl.arg lam k).toS 𝔭)) ∧
      ∑ lam, (cd.ψ lam).r * ∑ k, Bl.len lam k = cd.DeltaF (fun _ => (0 : C)) 𝔭 := by
  have hcore := fun lam => basisChange_core cd (fun _ => (0 : C)) 𝔭 (normArg_toS_zero cd 𝔭) lam ⊥
  choose nP per perLen nL arg liftLen _ _ _ hrep hind hsum using hcore
  refine ⟨⟨nL, arg, liftLen⟩, ?_, ?_, ?_, ?_⟩
  · intro lam k
    obtain ⟨m, e, σ, -, -, h⟩ := hrep lam k
    simp [h, FormalArg.lin, normArg, FormalArg.smul, FormalArg.pow, Family.arg,
      (N _).m_ne_zero]
  · rintro ⟨lam, k, idx⟩
    obtain ⟨m, e, σ, he, hσ, h⟩ := hrep lam k
    have := isog_lincomb_func_rel (cd.ψ_s lam) 𝔭 e he (fun t => normArg cd (fun _ => 0) (σ t))
      (fun t => cd.b (σ t)) (liftLen lam k) (fun t => (hσ t).2) idx
    refine isAlgebraic_of_le (IntermediateField.adjoin_le_iff.2 ?_) (h ▸ this)
    rintro _ ⟨t, j', rfl⟩
    exact IntermediateField.subset_adjoin _ _
      (normCols_mem_range relEv1 cd _ 𝔭 lam (σ t) (hσ t).1 j')
  · intro lam
    exact LinearIndependent.of_comp (⊥ : Submodule (endField (cd.ψ lam)) (F.S 𝔭)).mkQ (hind lam)
  · simp only [ClassData.DeltaF, sumD, hsum]

/-- Cardinality of the lift index set. -/
theorem LiftData.card_idx {C : Type*} [Field C] {n ℓ : ℕ} (B : LiftData C n ℓ) (r : Fin ℓ → ℕ) :
    Fintype.card (B.Idx r) = ∑ lam, r lam * ∑ k, B.len lam k := by
  simp only [LiftData.Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Theorem `joint`, lower bound (numbers).** Among the functional columns `𝒢_{φ_i,l_i}(ξ_i)`
there are `Δ` entries algebraically independent over `L(t)` (inside `L((t))`), `Δ = DeltaN`.
Assembly (no sorry of its own): `basisChange_arith`, `periodPart_arith` (period part, degree `g`),
`columns_arith_proof` (Proposition `columns`), `HasIndep.sumElim`, `joint_normalize_arith` and the
exchange lemma `HasIndep.of_isAlgebraic`. -/
theorem joint_functional_arith {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    ∃ s : Finset F.FunIdx, s.card = cd.DeltaN c 𝔭 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
          LaurentSeries (F.L 𝔭))) := by
  obtain ⟨Bp, Bl, hval, hlen, hperAlg, hliftAlg, hg, hind, hcount⟩ :=
    basisChange_arith F hs N cd c 𝔭
  have hcol := columns_arith_proof hP hT cd.ψ cd.ψ_s (classData_endField_sep cd) cd.sep 𝔭 Bl hind
  have hg' : HasIndep (RatFunc Fq) (perObs cd.ψ Bp) (cd.gPeriod c 𝔭) :=
    HasIndep.of_trdeg (perObs cd.ψ Bp) (cd.periodField c 𝔭) hg
  have hPer : HasIndep (RatFunc (LL K F.n 𝔭)) (perCols cd.ψ Bp 𝔭) (cd.gPeriod c 𝔭) :=
    periodPart_arith cd.ψ cd.ψ_s Bp hval hlen 𝔭 hg'
  have hmem : ∀ p, perCols cd.ψ Bp 𝔭 p ∈
      IntermediateField.adjoin (RatFunc (LL K F.n 𝔭)) (ratPerCols cd.ψ 𝔭) := fun p =>
    IntermediateField.subset_adjoin _ _ ⟨p.1, Bp.len p.1 p.2.1, Bp.val p.1 p.2.1, p.2.2,
      hval _ _, rfl⟩
  have hH := HasIndep.sumElim (perCols cd.ψ Bp 𝔭) (liftCols arithEv1 𝔭 cd.ψ Bl)
    (ratPerCols cd.ψ 𝔭) hPer hmem hcol
  rw [LiftData.card_idx, hcount] at hH
  have hnorm := joint_normalize_arith F N cd c 𝔭
  have hfin := HasIndep.of_isAlgebraic
    (Sum.elim (perCols cd.ψ Bp 𝔭) (liftCols arithEv1 𝔭 cd.ψ Bl))
    (fun j : F.FunIdx =>
      (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j) : LaurentSeries (F.L 𝔭)))
    (by
      rintro (p | p)
      · exact isAlgebraic_adjoin_trans _ _ hnorm (hperAlg p)
      · exact isAlgebraic_adjoin_trans _ _ hnorm (hliftAlg p)) hH
  unfold ClassData.DeltaN
  exact hfin

/-- **Theorem `joint`, lower bound (functions).** Same with `ξ_i = x_i`, `g = 0`, `P_λ = 0`.
Assembly (no sorry of its own): `basisChange_rel`, `columns_rel_proof`, `joint_normalize_rel`. -/
theorem joint_functional_rel {Fq : Type*} [Field Fq] [Fintype Fq]
    {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ s : Finset F.FunIdx, s.card = cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
          LaurentSeries (F.L 𝔭))) := by
  obtain ⟨Bl, hc, hliftAlg, hind, hcount⟩ := basisChange_rel F hs N cd 𝔭
  have hcol := columns_rel_proof hP hT cd.ψ cd.ψ_s (classData_endField_sep_rel cd) cd.sep 𝔭 Bl hc hind
  have hH : HasIndep (RatFunc (LL C F.n 𝔭)) (liftCols relEv1 𝔭 cd.ψ Bl)
      (cd.DeltaF (fun _ => (0 : C)) 𝔭) :=
    ⟨Finset.univ, by rw [Finset.card_univ, LiftData.card_idx, hcount],
      hcol.comp (fun j : (Finset.univ : Finset _) => j.1) Subtype.val_injective⟩
  exact HasIndep.of_isAlgebraic _ _
    (fun p => isAlgebraic_adjoin_trans _ _ (joint_normalize_rel F N cd 𝔭) (hliftAlg p)) hH

/-! ### Assembly (proved from Theorem A and the joint lemmas) -/

/-- Assembly of `mainA_drinfeld_arith`: Theorem A (arithmetic convention) with `D₀ = Δ`. -/
theorem mainA_drinfeld_arith_assembly {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaN c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) :=
  theoremA_arithmetic_proof F c 𝔭 h hh (cd.DeltaN c 𝔭) (joint_functional_arith hP hT F hs N cd c 𝔭)

/-- Assembly of `mainA_drinfeld_rel`: Theorem A (relative convention) with `D₀ = Δ`. -/
theorem mainA_drinfeld_rel_assembly {Fq : Type*} [Field Fq] [Fintype Fq]
    {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) :=
  theoremA_relative_proof F 𝔭 h hh (cd.DeltaF (fun _ => (0 : C)) 𝔭) (joint_functional_rel hP hT F hs N cd 𝔭)

end Wave3

end

end DenisAxSchanuel
