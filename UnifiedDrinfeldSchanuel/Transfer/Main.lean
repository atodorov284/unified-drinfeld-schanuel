module

public import UnifiedDrinfeldSchanuel.Transfer.TransferSystem
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Transfer: from functions to numbers (owner task S3b, increments 1-2)

Preprint `body.tex`, §`sec:transfer` (lines ~525-571), plan table README §5.1.
This file states the transfer steps for setting (N) (`theoremA_arithmetic`) as task-sized
lemmas with `sorry`, and proves `theoremA_arithmetic_proof`, whose statement is exactly that of
`theoremA_arithmetic`, from them together with the frozen interfaces `special` (P2),
`frobenius_lifting` (L9) and the algebraic lemmas of `Transfer/Algebra.lean` (X1, X3).

Data flow of the assembly (X7b):
1. X0b `exists_baseGaussField_arith`: finite field `𝔽 = 𝔽_Q`, base Gauss field `L_c ⊆ K`.
2. X2 `arith_germ` (proved from X2-0 `exists_germ_series`, X2a `exists_expansion_hom`,
   X2b `funIndep_of_expansion`, X2c `exists_graph_prime`): series `φ` (observations) and `ψ`
   (selected functional coefficients) in `𝒯 = L_c⟨θ^a U⟩`, constants `γ`, graph equations `𝔍`,
   a minimal prime `𝔓` with `dim 𝒯/𝔓 = H ≥ h`, relation transfer and preservation of the
   functional degree.
3. `special` (P2) gives the isolated Gauss point `η = (θ, ζ, γ, u, φ(u))`.
4. X4 `transfer_system` (proved from X4a `exists_transferSystem`, whose output is specified by
   `IsTransferSystem`, and X4b `isFrobPoint_transferSystem`, X5a `transferSystem_L1`,
   X5b `transferSystem_L2`, X6 `transferSystem_L3`, X5c `transferSystem_L4`,
   X4f `transferSystem_funIndep`): a Frobenius system with an admissible point whose
   coordinates lie in `𝔽[η]`.
5. `frobenius_lifting` (L9), then the counting lemmas X7a (`exists_indep_of_mem_adjoin`,
   `specialization_relations`, `exists_obs_indep_of_specialization`).

All statements are drafts for owner review.

The development is split into a linear chain of files to keep each under the release line
limit: `Transfer/Germ.lean` (X0-X4a), `Transfer/TransferSystem.lean` (X5-X6) and this file
(X4 assembly, X7a counting, X7b assembly).
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped RatFunc
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **X4** (`sec:transfer`, "Verification of the lifting hypotheses"), assembled from X4a
(`exists_transferSystem`), X4b, X5a-c, X6 and X4f. Given the germ data of X2, coefficient
tables `co`, `cf` lifting `obsCoeff`, `funCoeff` along `ι_K`, and the output of `special`
(clauses (a), (c)), there are a complete algebraically closed `M ⊇ L_*`, a Frobenius system `S`
with `S.h = H` (marking `(θ, ζ)`), a point `η_S` (coordinates `θ, ζ, γ, u, v, w`, all in
`𝔽[η]`) and `G = 𝒢(u)` such that `IsFrobPoint` and `IsAdmissible` hold and `D₀` entries of
`G` stay independent. -/
theorem transfer_system {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (D₀ : ℕ) (sel : Fin D₀ → F.FunIdx)
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K] (p : ℕ) [Fact p.Prime]
    (hQ : ∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s)
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] [CharP Lc p]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖)
    (hθ : ιK Gc.θ = theta Fq K)
    (co : F.ObsIdx → ℕ → Lc) (hco : ∀ j m, ιK (co j m) = F.obsCoeff j m)
    (cf : Fin F.n → ℕ → ℕ → Lc) (hcf : ∀ i b m, ιK (cf i b m) = (F.φ i).funCoeff b m)
    (a : ℤ) (m' : ℕ) (e : Fin m' → F.ObsIdx)
    (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
    (ψ : Fin D₀ → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
    (g : ℕ) (γ : Fin g → Lc)
    (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))) (H : ℕ)
    (he : ∀ j, ∃ k, e k = j)
    (hφ : ∀ k, MvPowerSeries.map ιK.toRingHom (φ k : MvPowerSeries (Fin F.n) Lc) =
      F.obsSeries (e k))
    (hψ : ∀ i b, MvPowerSeries.map ιK.toRingHom (ψ i b : MvPowerSeries (Fin F.n) Lc) =
      F.funSeries (sel i) b)
    (hγκ : ∀ i j, ∃ l, ιK (γ l) = (F.φ i).κ j)
    (hγinv : ∀ i, ∃ l, ιK (γ l) = ((F.φ i).κ (F.φ i).r)⁻¹)
    (hfun : ∀ (E : Type u) [Field E]
        (ev : @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)) →+* E),
        RingHom.ker ev = 𝔓 →
        AlgebraicIndependent (RatFunc E) (fun i : Fin D₀ =>
          (HahnSeries.ofPowerSeries ℤ E (PowerSeries.mk fun b => ev (ψ i b)) : LaurentSeries E)))
    (hγ : ∀ l, ∃ μ : Polynomial (MvPolynomial (Fin (0 + 1)) 𝔽), μ ≠ 0 ∧
      (μ.map (MvPolynomial.aeval Gc.marking).toRingHom).eval (γ l) = 0)
    -- output of `special`
    (L : Type u) [NontriviallyNormedField L] [Algebra 𝔽 L] [CharP L p]
    (G : GaussField 𝔽 L (0 + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
    (u : Fin F.n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-a))
    (hGθ : G.θ = ιc Gc.θ)
    (hker : ∀ f, (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
          polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓)
    (hiso : letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
       let φu : Fin m' → L := fun k => polydiscEval ιc.toRingHom hιc u hu (φ k)
       let η : Fin (1 + (0 + H) + g + F.n + m') → L :=
         Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) G.ζ)
           (fun l => ιc (γ l))) u) φu
       ∀ (M : Type u) [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
         [IsAlgClosed M] [Algebra 𝔽 M] (ιM : L →ₐ[𝔽] M) (hιM : ∀ x, ‖ιM x‖ = ‖x‖),
         ∃ ρ : ℝ, 0 < ρ ∧ ∀ x' ∈ Var.locus 𝔽 M (fun i => ιM (η i)),
           (∀ i : Fin (1 + (0 + H)), x' (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))) =
              ιM (η (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))))) →
           (∀ i, ‖x' i - ιM (η i)‖ ≤ ρ) →
           (∀ (hu' : ∀ i, ‖x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))‖ ≤
                ‖Gc.θ‖ ^ (-a)) (k : Fin m'),
              x' (Fin.natAdd (1 + (0 + H) + g + F.n) k) =
                polydiscEval (ιM.comp ιc).toRingHom (fun x => (hιM (ιc x)).trans (hιc x))
                  (fun i => x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))) hu' (φ k)) →
           x' = fun i => ιM (η i)) :
    letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
    ∃ (M : Type u) (_ : NontriviallyNormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (_ : Algebra 𝔽 M)
      (amb : AmbientData 𝔽 L M) (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
      (ηS : Fin S.m → L) (Gs : Fin S.D → PowerSeries M),
      S.h = H ∧ IsFrobPoint S Gf amb ηS Gs ∧ IsAdmissible S Gf amb ηS Gs ∧
      (∀ j, ηS j ∈ Algebra.adjoin 𝔽 (Set.range (Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => G.θ) G.ζ) (fun l => ιc (γ l))) u)
        (fun k => polydiscEval ιc.toRingHom hιc u hu (φ k))))) ∧
      ∃ s : Finset (Fin S.D), s.card = D₀ ∧
        AlgebraicIndependent (RatFunc M)
          (fun i : s => (HahnSeries.ofPowerSeries ℤ M (Gs i.1) : LaurentSeries M)) := by
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, col, hT⟩ :=
    exists_transferSystem F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, amb, S,
    Gf, ηS, Gs, hT.h_eq,
    isFrobPoint_transferSystem F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT,
    ⟨transferSystem_L1 F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT,
      transferSystem_L2 F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ,
      transferSystem_L3 F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT,
      transferSystem_L4 F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ⟩,
    fun j => ?_,
    transferSystem_funIndep F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun
      L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT⟩
  rw [hT.pt j]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

/-! ### X7a: counting -/

/-- **X7a-1** (`sec:transfer`, `dim X = trdeg 𝔽(η) = trdeg 𝔽(η')`). If `v` takes values in
`𝔽[w]`, `trdeg 𝔽[w] = trdeg 𝔽[w']` and `w'` is a finite family, then `N` coordinates of `v`
algebraically independent over `𝔽` give `N` coordinates of `w'` algebraically independent.
Proof route: `trdeg 𝔽[w] ≥ N`; a transcendence basis of `𝔽[w']` can be chosen among the
generators `w'` (`exists_isTranscendenceBasis` inside a generating set); take `N` of them. -/
theorem exists_indep_of_mem_adjoin {𝔽 E : Type*} [Field 𝔽] [Field E] [Algebra 𝔽 E]
    {ι κ κ' : Type*} [Fintype κ'] (v : ι → E) (w : κ → E) (w' : κ' → E)
    (hvw : ∀ i, v i ∈ Algebra.adjoin 𝔽 (Set.range w))
    (htr : Algebra.trdeg 𝔽 (Algebra.adjoin 𝔽 (Set.range w)) =
      Algebra.trdeg 𝔽 (Algebra.adjoin 𝔽 (Set.range w')))
    (s : Finset ι) (hs : AlgebraicIndependent 𝔽 (fun i : s => v i)) :
    ∃ t : Finset κ', t.card = s.card ∧ AlgebraicIndependent 𝔽 (fun i : t => w' i) := by
  classical
  set A := Algebra.adjoin 𝔽 (Set.range w) with hA
  set B := Algebra.adjoin 𝔽 (Set.range w') with hB
  -- the family of the `v i` inside the subalgebra `A`
  have hsA : AlgebraicIndependent 𝔽 (fun i : s => (⟨v i, hvw i⟩ : A)) :=
    AlgebraicIndependent.of_comp A.val hs
  -- counting in `A`, then transported to `B` by `htr`
  have hcardA := hsA.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_coe_finset, htr] at hcardA
  simp only [Cardinal.lift_natCast] at hcardA
  -- the generators of `B`, as elements of `B`
  let g : κ' → B := fun k => ⟨w' k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
  have himg : (B.val : B →ₐ[𝔽] E) '' Set.range g = Set.range w' := by
    rw [← Set.range_comp]
    rfl
  have hgB : Algebra.adjoin 𝔽 (Set.range g) = ⊤ := by
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    rw [Algebra.map_top, Subalgebra.range_val, ← Algebra.adjoin_image, himg]
  have : Algebra.IsAlgebraic (⊤ : Subalgebra 𝔽 B) B :=
    ⟨fun x => ⟨Polynomial.X - Polynomial.C ⟨x, trivial⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝔽 (Set.range g)) B := by
    rw [hgB]; infer_instance
  have : FaithfulSMul 𝔽 B :=
    (faithfulSMul_iff_algebraMap_injective 𝔽 B).mpr (algebraMap 𝔽 B).injective
  obtain ⟨T, hTg, hT⟩ := exists_isTranscendenceBasis_subset (R := 𝔽) (Set.range g)
  have hTfin : T.Finite := (Set.finite_range g).subset hTg
  obtain ⟨u, huK, huinj, huim⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (Set.univ : Set κ') hTfin.toFinset (by
      intro y hy
      rw [Set.Finite.coe_toFinset] at hy
      obtain ⟨k, hk⟩ := hTg hy
      exact ⟨k, Set.mem_univ _, hk⟩)
  have hcardT : (hTfin.toFinset.card : Cardinal) = Algebra.trdeg 𝔽 B := by
    rw [← hT.cardinalMk_eq_trdeg, ← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun x => hTfin.mem_toFinset)
  have hsu_card : s.card ≤ hTfin.toFinset.card := by
    rw [← hcardT] at hcardA
    simp only [Cardinal.lift_natCast] at hcardA
    exact_mod_cast hcardA
  have hu_card : u.card = hTfin.toFinset.card := by
    rw [← Finset.card_image_of_injOn huinj, huim]
  obtain ⟨t, htu, htcard⟩ := Finset.exists_subset_card_eq (s := u) (n := s.card) (by omega)
  have hgu_mem : ∀ k ∈ u, g k ∈ T := fun k hk => by
    have : g k ∈ hTfin.toFinset := by
      rw [← huim]; exact Finset.mem_image_of_mem g hk
    exact hTfin.mem_toFinset.mp this
  have hindu : AlgebraicIndependent 𝔽 (fun k : u => g k) := by
    have := hT.1.comp (fun k : u => (⟨g k, hgu_mem k.1 k.2⟩ : T)) (by
      intro a b hab
      apply Subtype.ext
      exact huinj a.2 b.2 (congrArg Subtype.val hab))
    exact this
  have hindE : AlgebraicIndependent 𝔽 (fun k : u => w' k) :=
    hindu.map' (f := B.val) (by exact Subtype.val_injective)
  refine ⟨t, htcard, ?_⟩
  have := hindE.comp (fun i : t => (⟨i.1, htu i.2⟩ : u)) (by
    intro a b hab
    have h := congrArg Subtype.val hab
    exact Subtype.ext h)
  exact this

/-- **X7a-2** (`sec:transfer`, "Every `P ∈ 𝔍` vanishes at `η`"). If the `𝔽`-polynomial `P`,
evaluated at `(θ, γ, U, φ(U))` in `𝒯`, lies in `𝔓`, and evaluation at `u` has kernel `𝔓`
(`special`(a)), then `P` vanishes at `η' = (θ, γ, u, φ(u))`.
Proof route: `polydiscEval` is an `𝔽`-algebra map sending `θ ↦ G.θ`, `γ_l ↦ ι_c γ_l`,
`U_i ↦ u_i`, `φ_k ↦ φ_k(u)`; so it commutes with `aeval`, and `hker` gives zero. -/
theorem specialization_relations {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] {b : ℕ}
    (Gc : GaussField 𝔽 Lc b) (a : ℤ) {n m' g : ℕ}
    (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a)))
    (γ : Fin g → Lc) (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a))))
    {L : Type u} [NontriviallyNormedField L] [Algebra 𝔽 L] {H : ℕ}
    (G : GaussField 𝔽 L (b + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
    (u : Fin n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-a)) (hGθ : G.θ = ιc Gc.θ)
    (hker : ∀ f, (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
          polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓)
    (P : MvPolynomial (Fin (1 + g + n + m')) 𝔽)
    (hP : (letI := Gc.ultrametric
         aeval (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => algebraMap Lc _ Gc.θ) (fun l => algebraMap Lc _ (γ l)))
          (fun i => (⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :
            @PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a))))) φ) P) ∈ 𝔓) :
    (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
     aeval (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) (fun l => ιc (γ l))) u)
       (fun k => polydiscEval ιc.toRingHom hιc u hu (φ k))) P) = 0 := by
  classical
  letI : IsUltrametricDist Lc := Gc.ultrametric
  letI : IsUltrametricDist L := G.ultrametric
  letI : CompleteSpace L := G.complete
  let T := @PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a))
  let Xv : Fin n → T := fun i =>
    ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X (fun _ : Fin n => ‖Gc.θ‖ ^ (-a)) i⟩
  let source : Fin (1 + g + n + m') → T :=
    Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => algebraMap Lc T Gc.θ)
      (fun l => algebraMap Lc T (γ l)))
      Xv) φ
  let ev : T →+* L := polydiscEval ιc.toRingHom hιc u hu
  have hev_alg : ev.comp (algebraMap Lc T) = ιc.toRingHom := by
    ext x
    exact MvPowerSeries.restrictedEval₂_algebraMap ιc.toRingHom u
      (fun x => (hιc x).le) hu x
  have hev_algF : ev.comp (algebraMap 𝔽 T) = algebraMap 𝔽 L := by
    ext c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply 𝔽 Lc T]
    have h := congrFun (congrArg DFunLike.coe hev_alg) (algebraMap 𝔽 Lc c)
    change ev (algebraMap Lc T (algebraMap 𝔽 Lc c)) = ιc (algebraMap 𝔽 Lc c) at h
    rw [h]
    exact ιc.commutes c
  have hev_source : (fun i => ev (source i)) =
      Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ)
        (fun l => ιc (γ l))) u) (fun k => ev (φ k)) := by
    funext i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun v' => ?_) (fun j => ?_) v
      · refine Fin.addCases (fun i0 => ?_) (fun l => ?_) v'
        · have h1 : ev (source (Fin.castAdd m' (Fin.castAdd n (Fin.castAdd g i0)))) = G.θ := by
            simp only [source, Fin.append_left]
            rw [show ev (algebraMap Lc T Gc.θ) = ιc Gc.θ from
              congrFun (congrArg DFunLike.coe hev_alg) Gc.θ]
            exact hGθ.symm
          simpa using h1
        · have h2 : ev (source (Fin.castAdd m' (Fin.castAdd n (Fin.natAdd 1 l)))) =
              ιc (γ l) := by
            simp only [source, Fin.append_left, Fin.append_right]
            exact congrFun (congrArg DFunLike.coe hev_alg) (γ l)
          simpa using h2
      · have h3 : ev (source (Fin.castAdd m' (Fin.natAdd (1 + g) j))) = u j := by
          simp only [source, Fin.append_left, Fin.append_right]
          dsimp [Xv]
          exact MvPowerSeries.restrictedEval₂_X ιc.toRingHom u
            (fun x => (hιc x).le) hu j
        simpa using h3
    · have h4 : ev (source (Fin.natAdd (1 + g + n) k)) = ev (φ k) := by
        simp only [source, Fin.append_right]
      simpa using h4
  let target : Fin (1 + g + n + m') → L :=
    Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) (fun l => ιc (γ l))) u)
      (fun k => ev (φ k))
  have hsource_mem : MvPolynomial.aeval (R := 𝔽) source P ∈ 𝔓 := by
    change MvPolynomial.aeval (R := 𝔽)
      (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => algebraMap Lc T Gc.θ) (fun l => algebraMap Lc T (γ l))) Xv) φ) P ∈ 𝔓
    exact hP
  have hmap : MvPolynomial.eval₂ (algebraMap 𝔽 L) target P =
      ev (MvPolynomial.eval₂ (algebraMap 𝔽 T) source P) := by
    rw [MvPolynomial.hom_eval₂ P (algebraMap 𝔽 T) ev source, hev_algF, hev_source]
  have hzero : ev (MvPolynomial.eval₂ (algebraMap 𝔽 T) source P) = 0 := by
    change polydiscEval ιc.toRingHom hιc u hu
      (MvPolynomial.aeval (R := 𝔽) source P) = 0
    rw [MvPolynomial.aeval_def]
    exact (hker _).mpr hsource_mem
  change MvPolynomial.aeval (R := 𝔽) target P = 0
  rw [MvPolynomial.aeval_def, hmap]
  exact hzero

private lemma algIndependent_of_baseEquiv {R S A ι : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R A] [Algebra S A] (e : R ≃+* S)
    (hcomp : ∀ r : R, algebraMap S A (e r) = algebraMap R A r)
    {x : ι → A} (h : AlgebraicIndependent R x) : AlgebraicIndependent S x := by
  classical
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  let p' : MvPolynomial ι R := MvPolynomial.map e.symm.toRingHom p
  have hp' : MvPolynomial.aeval (R := R) x p' = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have hcomp' : ((algebraMap R A).comp e.symm.toRingHom) = algebraMap S A := by
      ext r
      have h := hcomp (e.symm r)
      simpa using h.symm
    rw [hcomp', ← MvPolynomial.aeval_def]
    exact hp
  have hp0 : p' = 0 := h p' hp'
  calc p = MvPolynomial.map e.toRingHom p' := by
        dsimp [p']
        rw [MvPolynomial.map_map]
        have hid' : ((e : R →+* S).comp (e.symm : S →+* R)) = RingHom.id S := by
          ext r; simp
        rw [show ((e : R →+* S).comp (e.symm : S →+* R)) = RingHom.id S from hid',
          MvPolynomial.map_id]
    _ = 0 := by rw [hp0, map_zero]

private lemma isAlgebraic_of_baseEquiv {R S A : Type*} [Field R] [Field S]
    [CommRing A] [Algebra R A] [Algebra S A] (e : R ≃+* S)
    (hcomp : ∀ r : R, algebraMap S A (e r) = algebraMap R A r)
    {x : A} (h : IsAlgebraic R x) : IsAlgebraic S x := by
  obtain ⟨p, hp, hpx⟩ := h
  refine ⟨p.map e.toRingHom, ?_, ?_⟩
  · intro h0
    exact hp (Polynomial.map_injective e.toRingHom e.injective (by simpa using h0))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp' : ((algebraMap S A).comp e.toRingHom) = algebraMap R A := by
      ext r
      exact hcomp r
    rw [hcomp', ← Polynomial.aeval_def]
    exact hpx

private lemma ratFunc_trdeg_one (Fq : Type*) [Field Fq] :
    Algebra.trdeg Fq (RatFunc Fq) = 1 := by
  classical
  have hrat_alg : Algebra.IsAlgebraic (Polynomial Fq) (RatFunc Fq) := by
    constructor
    intro x
    refine ⟨Polynomial.X * Polynomial.C (RatFunc.denom x) -
        Polynomial.C (RatFunc.num x), ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun p : Polynomial (Polynomial Fq) => p.coeff 1) h0
      simp only [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C] at hcoeff
      have h1 : (1 : ℕ) ≠ 0 := by omega
      simp [h1] at hcoeff ⊢
      exact (RatFunc.denom_ne_zero x) hcoeff
    · have hden : algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom x) ≠ 0 := by
        intro h0
        have h0' : algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom x) =
            algebraMap (Polynomial Fq) (RatFunc Fq) 0 := by simpa using h0
        exact RatFunc.denom_ne_zero x (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h0')
      have hmul : x * algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom x) =
          algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.num x) := by
        have h := RatFunc.num_div_denom x
        have h2 := congrArg (fun y : RatFunc Fq =>
          y * algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom x)) h
        rw [div_mul_cancel₀ _ hden] at h2
        exact h2.symm
      rw [Polynomial.aeval_def]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      rw [hmul, sub_self]
  haveI : FaithfulSMul (Polynomial Fq) (RatFunc Fq) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))
  have hb := (IsTranscendenceBasis.polynomial Unit Fq).algebraMap_comp
    (A := RatFunc Fq) (S := Polynomial Fq)
  have hcard := hb.lift_cardinalMk_eq_trdeg
  simpa [Function.comp_def, RatFunc.algebraMap_X] using hcard.symm

set_option maxHeartbeats 1000000 in
/-- **X7a-3** (`sec:transfer`, `dim X ≤ 1 + b_0 + d_0` in setting (N), `b_0 = 0`). Let `y` be a
specialization over `𝔽` of the point `(θ, γ, ξ, Y_e)` of `L = Frac(S)` (every `𝔽`-relation of
the latter holds at `y`), with the `γ_l` algebraic over `k`. If `N` coordinates of `y` are
algebraically independent over `𝔽`, then `N - 1` observations are algebraically independent
over `k`.
Proof route: the same `N` coordinates of the point are independent over `𝔽` (in `L`, via
`𝔽 → K → L`); at most one of them is among `θ, γ` (all algebraic over `𝔽(θ)`, using that
`𝔽` and `Fq` are algebraic over the prime field); the others are distinct observations, and
`N - 1` of them stay independent over `𝔽(θ)^{alg} ⊇ k`. -/
theorem exists_obs_indep_of_specialization {K : Type u} [NormedField K]
    [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K]
    {g m' : ℕ} (γK : Fin g → K) (hγK : ∀ l, IsAlgebraic (RatFunc Fq) (γK l))
    (e : Fin m' → F.ObsIdx)
    {E : Type*} [Field E] [Algebra 𝔽 E] (y : Fin (1 + g + F.n + m') → E)
    (hspec : ∀ P : MvPolynomial (Fin (1 + g + F.n + m')) 𝔽,
      eval₂ ((F.toL 𝔭).comp (algebraMap 𝔽 K)) (F.arithPoint (arithEv c) 𝔭 γK e) P = 0 →
        aeval y P = 0)
    (t : Finset (Fin (1 + g + F.n + m'))) (ht : AlgebraicIndependent 𝔽 (fun j : t => y j)) :
    ∃ s : Finset F.ObsIdx, s.card = t.card - 1 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  classical
  let N := 1 + g + F.n + m'
  let z : Fin N → F.L 𝔭 := F.arithPoint (arithEv c) 𝔭 γK e
  have htoL_eq : F.toL 𝔭 = algebraMap K (F.L 𝔭) := by
    ext x
    exact (IsScalarTower.algebraMap_apply K (F.S 𝔭) (F.L 𝔭) x).symm
  have hf_eq : ((F.toL 𝔭).comp (algebraMap 𝔽 K)) = algebraMap 𝔽 (F.L 𝔭) := by
    ext a
    rw [RingHom.comp_apply, htoL_eq]
    exact (IsScalarTower.algebraMap_apply 𝔽 K (F.L 𝔭) a).symm
  have hspec' : ∀ P : MvPolynomial (Fin N) 𝔽,
      MvPolynomial.aeval (R := 𝔽) z P = 0 → MvPolynomial.aeval (R := 𝔽) y P = 0 := by
    intro P hP
    apply hspec P
    simpa [MvPolynomial.aeval_def, hf_eq] using hP
  have hind_z : AlgebraicIndependent 𝔽 (fun j : t => z j) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hzP : MvPolynomial.aeval (R := 𝔽) z
        (MvPolynomial.rename (Subtype.val : t → Fin N) P) = 0 := by
      rw [MvPolynomial.aeval_rename]
      exact hP
    have hyP : MvPolynomial.aeval (R := 𝔽) y
        (MvPolynomial.rename (Subtype.val : t → Fin N) P) = 0 := hspec' _ hzP
    have hyP' : MvPolynomial.aeval (R := 𝔽) (fun j : t => y j) P = 0 := by
      rwa [MvPolynomial.aeval_rename] at hyP
    exact (algebraicIndependent_iff.mp ht) P hyP'
  let f0 : Subfield (F.L 𝔭) := ((F.toL 𝔭).comp (algebraMap 𝔽 K)).fieldRange
  let r0 : RingHom Fq (F.L 𝔭) :=
    (algebraMap (RatFunc Fq) (F.L 𝔭)).comp (algebraMap Fq (RatFunc Fq))
  let b0 : Subfield (F.L 𝔭) := r0.fieldRange
  let k0 : Subfield (F.L 𝔭) := (algebraMap (RatFunc Fq) (F.L 𝔭)).fieldRange
  let kEquiv : RatFunc Fq ≃+* k0 :=
    (algebraMap (RatFunc Fq) (F.L 𝔭)).rangeRestrictFieldEquiv
  have hkEquiv_comp : ∀ r : RatFunc Fq,
      algebraMap k0 (F.L 𝔭) (kEquiv r) = algebraMap (RatFunc Fq) (F.L 𝔭) r := by
    intro r
    rfl
  have hb0_le_k0 : b0 ≤ k0 := by
    rintro x ⟨a, rfl⟩
    exact ⟨algebraMap Fq (RatFunc Fq) a, rfl⟩
  have hf0_alg_b0 : ∀ x ∈ f0, IsAlgebraic b0 x := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨Polynomial.X ^ Fintype.card 𝔽 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_X_ne_zero (Fintype.one_lt_card (α := 𝔽))
    · have hxpow : (algebraMap 𝔽 (F.L 𝔭) a) ^ Fintype.card 𝔽 = algebraMap 𝔽 (F.L 𝔭) a := by
        rw [← map_pow, FiniteField.pow_card]
      rw [hf_eq]
      simp [hxpow]
  have hb0_alg_f0 : ∀ y ∈ b0, IsAlgebraic f0 y := by
    intro y hy
    obtain ⟨a, rfl⟩ := hy
    refine ⟨Polynomial.X ^ Fintype.card Fq - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_X_ne_zero (Fintype.one_lt_card (α := Fq))
    · have hxpow : r0 a ^ Fintype.card Fq = r0 a := by
        change ((algebraMap (RatFunc Fq) (F.L 𝔭)).comp (algebraMap Fq (RatFunc Fq)) a) ^
            Fintype.card Fq = _
        rw [← map_pow, FiniteField.pow_card]
      simp [hxpow]
  let fEquiv : 𝔽 ≃+* f0 :=
    ((F.toL 𝔭).comp (algebraMap 𝔽 K)).rangeRestrictFieldEquiv
  have hfEquiv_comp : ∀ a : 𝔽,
      algebraMap f0 (F.L 𝔭) (fEquiv a) = algebraMap 𝔽 (F.L 𝔭) a := by
    intro a
    change (F.toL 𝔭) (algebraMap 𝔽 K a) = algebraMap 𝔽 (F.L 𝔭) a
    exact congrFun (congrArg DFunLike.coe hf_eq) a
  have hind_z_f0 : AlgebraicIndependent f0 (fun j : t => z j) :=
    algIndependent_of_baseEquiv fEquiv hfEquiv_comp hind_z
  let t_tail : Finset (Fin N) := t.filter (fun j => 1 + g ≤ j.val)
  have htail_sub : (t_tail : Set (Fin N)) ⊆ (t : Set (Fin N)) := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  have hind_tail_f0 : AlgebraicIndependent f0 (fun j : t_tail => z j) := by
    have h := hind_z_f0.comp (Set.inclusion htail_sub) (Set.inclusion_injective htail_sub)
    have hfun : ((fun j : t => z j) ∘ Set.inclusion htail_sub) =
        (fun j : t_tail => z j) := by
      funext j
      rfl
    rwa [hfun] at h
  let C : IntermediateField f0 (F.L 𝔭) :=
    IntermediateField.adjoin f0 (b0 : Set (F.L 𝔭))
  let Cs : Subfield (F.L 𝔭) := C.toSubfield
  have hb0_le_Cs : b0 ≤ Cs := by
    intro y hy
    rw [show Cs = C.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact IntermediateField.subset_adjoin f0 (b0 : Set (F.L 𝔭)) hy
  have hf0_le_Cs : f0 ≤ Cs := by
    intro x hx
    rw [show Cs = C.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact C.algebraMap_mem ⟨x, hx⟩
  have hC_alg : Algebra.IsAlgebraic f0 C := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    intro y hy
    exact (hb0_alg_f0 y hy).isIntegral
  letI : Algebra f0 Cs := (Subfield.inclusion hf0_le_Cs).toAlgebra
  haveI : IsScalarTower f0 Cs (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Cs (F.L 𝔭) (Subfield.inclusion hf0_le_Cs x)
    rfl
  haveI : Algebra.IsAlgebraic f0 Cs := by
    change Algebra.IsAlgebraic f0 C
    exact hC_alg
  have hind_tail_Cs : AlgebraicIndependent Cs (fun j : t_tail => z j) :=
    hind_tail_f0.extendScalars Cs
  letI : Algebra b0 Cs := (Subfield.inclusion hb0_le_Cs).toAlgebra
  haveI : IsScalarTower b0 Cs (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Cs (F.L 𝔭) (Subfield.inclusion hb0_le_Cs x)
    rfl
  have hb0_Cs_inj : Function.Injective (algebraMap b0 Cs) := by
    intro x y hxy
    apply Subtype.ext
    have hxy' := congrArg (Subtype.val : Cs → F.L 𝔭) hxy
    exact hxy'
  haveI : FaithfulSMul b0 Cs :=
    (faithfulSMul_iff_algebraMap_injective b0 Cs).mpr hb0_Cs_inj
  have hind_tail_b0 : AlgebraicIndependent b0 (fun j : t_tail => z j) :=
    AlgebraicIndependent.restrictScalars (K := Cs) (A := F.L 𝔭)
      (x := fun j : t_tail => z j) hb0_Cs_inj hind_tail_Cs
  have hind_z_Cs : AlgebraicIndependent Cs (fun j : t => z j) :=
    hind_z_f0.extendScalars Cs
  have hind_z_b0 : AlgebraicIndependent b0 (fun j : t => z j) :=
    AlgebraicIndependent.restrictScalars (K := Cs) (A := F.L 𝔭)
      (x := fun j : t => z j) hb0_Cs_inj hind_z_Cs
  let thetaL : F.L 𝔭 := algebraMap (RatFunc Fq) (F.L 𝔭) RatFunc.X
  let J : IntermediateField b0 (F.L 𝔭) := IntermediateField.adjoin b0 {thetaL}
  let evalP : Polynomial Fq →+* F.L 𝔭 := Polynomial.eval₂RingHom r0 thetaL
  have hevalP_eq : evalP =
      (algebraMap (RatFunc Fq) (F.L 𝔭)).comp
        (algebraMap (Polynomial Fq) (RatFunc Fq)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [evalP, Polynomial.eval₂RingHom, r0]
    · simp [evalP, Polynomial.eval₂RingHom, thetaL]
  have htheta_mem_J : thetaL ∈ J := by
    apply IntermediateField.subset_adjoin
    simp
  have hr0_mem_J : ∀ a : Fq, r0 a ∈ J := by
    intro a
    have h := J.algebraMap_mem (⟨r0 a, ⟨a, rfl⟩⟩ : b0)
    rwa [show algebraMap b0 (F.L 𝔭) (⟨r0 a, ⟨a, rfl⟩⟩ : b0) = r0 a from rfl] at h
  have hevalP_mem_J : ∀ p : Polynomial Fq, evalP p ∈ J := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add]
        exact J.add_mem hp hq
    | monomial n a =>
        simp [evalP, Polynomial.eval₂RingHom, Polynomial.eval₂_monomial]
        exact J.mul_mem (hr0_mem_J a) (J.pow_mem htheta_mem_J n)
  have hk0_le_J : k0 ≤ J.toSubfield := by
    intro x hx
    obtain ⟨r, rfl⟩ := hx
    rw [IntermediateField.mem_toSubfield]
    have hr : (algebraMap (RatFunc Fq) (F.L 𝔭)) r =
        evalP (RatFunc.num r) / evalP (RatFunc.denom r) := by
      have h := RatFunc.num_div_denom r
      have h2 := congrArg (algebraMap (RatFunc Fq) (F.L 𝔭)) h
      rw [map_div₀] at h2
      rw [← h2]
      congr 1
      · rw [hevalP_eq]; rfl
      · rw [hevalP_eq]; rfl
    have hden_ne : evalP (RatFunc.denom r) ≠ 0 := by
      rw [hevalP_eq]
      change algebraMap (RatFunc Fq) (F.L 𝔭)
        (algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom r)) ≠ 0
      intro h0
      have h1 : algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom r) = 0 :=
        (algebraMap (RatFunc Fq) (F.L 𝔭)).injective (by simpa using h0)
      have h1' : algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.denom r) =
          algebraMap (Polynomial Fq) (RatFunc Fq) 0 := by simpa using h1
      exact RatFunc.denom_ne_zero r
        (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h1')
    rw [hr]
    exact J.div_mem (hevalP_mem_J _) (hevalP_mem_J _)
  letI : Algebra b0 k0 := (Subfield.inclusion hb0_le_k0).toAlgebra
  haveI : IsScalarTower b0 k0 (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap k0 (F.L 𝔭) (Subfield.inclusion hb0_le_k0 x)
    rfl
  let incl_kJ : k0 →ₐ[b0] J :=
    { toFun := fun x => ⟨x.1, hk0_le_J x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun x y => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl
      commutes' := fun r => Subtype.ext (by rfl) }
  have hincl_kJ : Function.Injective incl_kJ := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : J → F.L 𝔭) hxy)
  have hk0_trdeg_le_one : Algebra.trdeg b0 k0 ≤ 1 := by
    let bEquiv : Fq ≃+* b0 := r0.rangeRestrictFieldEquiv
    have hcomp_b : (algebraMap b0 (F.L 𝔭)).comp (bEquiv : Fq →+* b0) =
        (algebraMap (RatFunc Fq) (F.L 𝔭)).comp (algebraMap Fq (RatFunc Fq)) := by
      ext x
      change (bEquiv x : F.L 𝔭) = r0 x
      rfl
    have htheta_trans : Transcendental b0 thetaL := by
      have h := Transcendental.ringHom_of_comp_eq
        (R := Fq) (S := b0) (A := RatFunc Fq) (B := F.L 𝔭)
        (f := (bEquiv : Fq →+* b0)) (g := algebraMap (RatFunc Fq) (F.L 𝔭))
        (a := (RatFunc.X : RatFunc Fq)) (RatFunc.transcendental_X (K := Fq))
        bEquiv.surjective (algebraMap (RatFunc Fq) (F.L 𝔭)).injective hcomp_b
      simpa [thetaL] using h
    have hJ : Algebra.trdeg b0 J = 1 := by
      let e := RatFunc.algEquivOfTranscendental thetaL htheta_trans
      have h := e.trdeg_eq
      have hleft := ratFunc_trdeg_one b0
      rw [hleft] at h
      simpa [J] using h.symm
    exact le_trans (trdeg_le_of_injective incl_kJ hincl_kJ) (le_of_eq hJ)
  have hthetaL_eq : F.toL 𝔭 (theta Fq K) = thetaL := by
    rw [htoL_eq]
    change algebraMap K (F.L 𝔭) (algebraMap (RatFunc Fq) K RatFunc.X) =
      algebraMap (RatFunc Fq) (F.L 𝔭) RatFunc.X
    exact (IsScalarTower.algebraMap_apply (RatFunc Fq) K (F.L 𝔭) RatFunc.X).symm
  have hz_zero : z ⟨0, by omega⟩ = thetaL := by
    have hidx : (⟨0, by omega⟩ : Fin N) =
        Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (0 : Fin 1))) := by
      ext
      simp
    rw [hidx]
    simp [z, Family.arithPoint, hthetaL_eq]
  have hz_gamma : ∀ l : Fin g,
      z ⟨1 + l.val, by omega⟩ = F.toL 𝔭 (γK l) := by
    intro l
    have hidx : (⟨1 + l.val, by omega⟩ : Fin N) =
        Fin.castAdd m' (Fin.castAdd F.n (Fin.natAdd 1 l)) := by
      ext
      simp [Fin.natAdd]
    rw [hidx]
    simp [z, Family.arithPoint]
  have hhead_alg : ∀ j : Fin N, j.val < 1 + g → IsAlgebraic k0 (z j) := by
    intro j hj
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := by
        ext
        exact hj0
      rw [hjeq, hz_zero]
      have hmem : thetaL ∈ k0 := ⟨RatFunc.X, rfl⟩
      let y : k0 := ⟨thetaL, hmem⟩
      have hy : algebraMap k0 (F.L 𝔭) y = thetaL := rfl
      rw [← hy]
      exact isAlgebraic_algebraMap (A := F.L 𝔭) y
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let l : Fin g := ⟨j.val - 1, by omega⟩
      have hjeq : j = ⟨1 + l.val, by omega⟩ := by
        ext
        simp [l]
        omega
      rw [hjeq, hz_gamma l]
      have hγL : IsAlgebraic (RatFunc Fq) (F.toL 𝔭 (γK l)) := by
        let toL_alg : K →ₐ[RatFunc Fq] (F.L 𝔭) :=
          { toRingHom := F.toL 𝔭
            commutes' := fun r => by
              rw [htoL_eq]
              exact (IsScalarTower.algebraMap_apply (RatFunc Fq) K (F.L 𝔭) r).symm }
        exact (hγK l).algHom toL_alg
      exact isAlgebraic_of_baseEquiv kEquiv hkEquiv_comp hγL
  let Ck : IntermediateField k0 (F.L 𝔭) :=
    IntermediateField.adjoin k0 (Set.range (fun j : t => z j))
  let Fk : IntermediateField k0 (F.L 𝔭) :=
    IntermediateField.adjoin k0 (Set.range (fun j : t_tail => z j))
  let Cks : Subfield (F.L 𝔭) := Ck.toSubfield
  let Fks : Subfield (F.L 𝔭) := Fk.toSubfield
  have hk0_le_Cks : k0 ≤ Cks := by
    intro x hx
    rw [show Cks = Ck.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact Ck.algebraMap_mem ⟨x, hx⟩
  have hb0_le_Cks : b0 ≤ Cks := fun x hx => hk0_le_Cks (hb0_le_k0 hx)
  letI : Algebra b0 Cks := (Subfield.inclusion hb0_le_Cks).toAlgebra
  haveI : IsScalarTower b0 Cks (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Cks (F.L 𝔭) (Subfield.inclusion hb0_le_Cks x)
    rfl
  have hz_mem_Ck : ∀ j : t, z j ∈ Ck := fun j =>
    IntermediateField.subset_adjoin k0 (Set.range (fun j : t => z j)) ⟨j, rfl⟩
  let xC : t → Cks := fun j => ⟨z j, by
    rw [show Cks = Ck.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact hz_mem_Ck j⟩
  let val_b0 : Cks →ₐ[b0] (F.L 𝔭) :=
    { toRingHom := Subfield.subtype Cks
      commutes' := fun r => by
        change ((Subfield.inclusion hb0_le_Cks r : Cks) : F.L 𝔭) = (r : F.L 𝔭)
        rfl }
  have hval_inj : Function.Injective val_b0 := fun x y h => Subtype.ext h
  have hind_xC_b0 : AlgebraicIndependent b0 xC := by
    rw [← AlgHom.algebraicIndependent_iff val_b0 hval_inj]
    simpa [Function.comp_def, xC, val_b0] using hind_z_b0
  have hm_le_trdeg_Cks : (t.card : Cardinal) ≤ Algebra.trdeg b0 Cks := by
    let xCu : ULift.{u} t → Cks := fun j => xC j.down
    have hxCu : AlgebraicIndependent b0 xCu :=
      hind_xC_b0.comp (fun j : ULift.{u} t => j.down) (fun a b h => by
        cases a; cases b; simpa using h)
    have h := hxCu.cardinalMk_le_trdeg
    have hmk : Cardinal.mk (ULift.{u} t) = (t.card : Cardinal) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_coe_finset]
      simp
    rwa [hmk] at h
  have hk0_le_Fks : k0 ≤ Fks := by
    intro x hx
    rw [show Fks = Fk.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact Fk.algebraMap_mem ⟨x, hx⟩
  have hFk_le_Ck : Fk ≤ Ck := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k0 (Set.range (fun j : t => z j))
      ⟨⟨j.1, (Finset.mem_filter.mp j.2).1⟩, rfl⟩
  have hFks_le_Cks : Fks ≤ Cks := by
    intro x hx
    rw [show Fks = Fk.toSubfield from rfl, IntermediateField.mem_toSubfield] at hx
    rw [show Cks = Ck.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact hFk_le_Ck hx
  letI : Algebra k0 Cks := (Subfield.inclusion hk0_le_Cks).toAlgebra
  haveI : IsScalarTower k0 Cks (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Cks (F.L 𝔭) (Subfield.inclusion hk0_le_Cks x)
    rfl
  haveI : IsScalarTower b0 k0 Cks := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (Subfield.inclusion hb0_le_Cks x : Cks) =
      Subfield.inclusion hk0_le_Cks (Subfield.inclusion hb0_le_k0 x)
    rfl
  have hb0_k0_inj : Function.Injective (algebraMap b0 k0) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (Subtype.val : k0 → F.L 𝔭) hxy
  haveI : FaithfulSMul b0 k0 :=
    (faithfulSMul_iff_algebraMap_injective b0 k0).mpr hb0_k0_inj
  have hk0_Cks_inj : Function.Injective (algebraMap k0 Cks) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (Subtype.val : Cks → F.L 𝔭) hxy
  haveI : FaithfulSMul k0 Cks :=
    (faithfulSMul_iff_algebraMap_injective k0 Cks).mpr hk0_Cks_inj
  letI : Algebra k0 Fks := (Subfield.inclusion hk0_le_Fks).toAlgebra
  haveI : IsScalarTower k0 Fks (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Fks (F.L 𝔭) (Subfield.inclusion hk0_le_Fks x)
    rfl
  have hk0_Fks_inj : Function.Injective (algebraMap k0 Fks) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (Subtype.val : Fks → F.L 𝔭) hxy
  haveI : FaithfulSMul k0 Fks :=
    (faithfulSMul_iff_algebraMap_injective k0 Fks).mpr hk0_Fks_inj
  have hCk_alg_L : ∀ x ∈ Ck, IsAlgebraic Fks x := by
    intro x hx
    refine IntermediateField.adjoin_induction
      (F := k0) (s := Set.range (fun j : t => z j))
      (motive := fun x _ => IsAlgebraic Fks x) ?_ ?_ ?_ ?_ ?_ hx
    · rintro x ⟨j, rfl⟩
      by_cases hj : j.1.val < 1 + g
      · exact (hhead_alg j.1 hj).extendScalars hk0_Fks_inj
      · have hjm : 1 + g ≤ j.1.val := le_of_not_gt hj
        have hmemFk : z j ∈ Fk :=
          IntermediateField.subset_adjoin k0 (Set.range (fun j : t_tail => z j))
            ⟨⟨j.1, Finset.mem_filter.mpr ⟨j.2, hjm⟩⟩, rfl⟩
        have hmemFks : z j ∈ Fks := by
          rw [show Fks = Fk.toSubfield from rfl, IntermediateField.mem_toSubfield]
          exact hmemFk
        let y : Fks := ⟨z j, hmemFks⟩
        have hy : algebraMap Fks (F.L 𝔭) y = z j := rfl
        change IsAlgebraic Fks (z j)
        rw [← hy]
        exact isAlgebraic_algebraMap (A := F.L 𝔭) y
    · intro r
      rw [IsScalarTower.algebraMap_apply k0 Fks (F.L 𝔭) r]
      exact isAlgebraic_algebraMap (R := Fks) (A := F.L 𝔭) (algebraMap k0 Fks r)
    · intro x y hx hy hpx hpy
      exact IsAlgebraic.add hpx hpy
    · intro x hx hpx
      exact hpx.inv
    · intro x y hx hy hpx hpy
      exact IsAlgebraic.mul hpx hpy
  letI : Algebra Fks Cks := (Subfield.inclusion hFks_le_Cks).toAlgebra
  haveI : IsScalarTower Fks Cks (F.L 𝔭) := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (x : F.L 𝔭) = algebraMap Cks (F.L 𝔭) (Subfield.inclusion hFks_le_Cks x)
    rfl
  haveI : IsScalarTower k0 Fks Cks := by
    refine IsScalarTower.of_algebraMap_eq ?_
    intro x
    change (Subfield.inclusion hk0_le_Cks x : Cks) =
      Subfield.inclusion hFks_le_Cks (Subfield.inclusion hk0_le_Fks x)
    rfl
  have hFks_Cks_inj : Function.Injective (algebraMap Fks Cks) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (Subtype.val : Cks → F.L 𝔭) hxy
  haveI : FaithfulSMul Fks Cks :=
    (faithfulSMul_iff_algebraMap_injective Fks Cks).mpr hFks_Cks_inj
  let val_Fks_Cks : Cks →ₐ[Fks] (F.L 𝔭) :=
    { toRingHom := Subfield.subtype Cks
      commutes' := fun r => by
        change ((Subfield.inclusion hFks_le_Cks r : Cks) : F.L 𝔭) = (r : F.L 𝔭)
        rfl }
  have hCks_alg : Algebra.IsAlgebraic Fks Cks := by
    constructor
    intro x
    have hx : x.1 ∈ Ck :=
      (IntermediateField.mem_toSubfield Ck x.1).mp (show x.1 ∈ Ck.toSubfield from x.2)
    have hL := hCk_alg_L x.1 hx
    exact (isAlgebraic_algHom_iff val_Fks_Cks (fun a b h => Subtype.ext h)).mp hL
  have htr_Cks_eq_Fks : Algebra.trdeg k0 Cks = Algebra.trdeg k0 Fks := by
    have htower := trdeg_add_eq (R := k0) (S := Fks) (A := Cks)
    rw [trdeg_eq_zero (R := Fks) (A := Cks)] at htower
    simpa using htower.symm
  have hm1_le_trdeg_Fks : ((t.card - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k0 Fks := by
    have htower := trdeg_add_eq (R := b0) (S := k0) (A := Cks)
    have hle : (t.card : Cardinal) ≤ Algebra.trdeg b0 k0 + Algebra.trdeg k0 Cks := by
      rw [htower]
      exact hm_le_trdeg_Cks
    cases' Cardinal.le_one_iff.mp hk0_trdeg_le_one with h0 h1
    · have hmT : (t.card : Cardinal) ≤ Algebra.trdeg k0 Cks := by
        simpa [h0] using hle
      have hsub : ((t.card - 1 : ℕ) : Cardinal) ≤ (t.card : Cardinal) := by
        exact_mod_cast Nat.sub_le t.card 1
      exact le_trans hsub (by simpa [htr_Cks_eq_Fks] using hmT)
    · have hmT : (t.card : Cardinal) ≤ Algebra.trdeg k0 Cks + 1 := by
        rw [h1, add_comm 1 (Algebra.trdeg k0 Cks)] at hle
        exact hle
      by_cases hcard0 : t.card = 0
      · simp [hcard0]
      · have hmpos : 1 ≤ t.card := Nat.one_le_iff_ne_zero.mpr hcard0
        have hm_eq : t.card = (t.card - 1) + 1 := by omega
        have hmT' : ((t.card - 1 : ℕ) : Cardinal) + 1 ≤ Algebra.trdeg k0 Cks + 1 := by
          rwa [hm_eq, Nat.cast_add_one] at hmT
        have hmT'' : ((t.card - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k0 Cks := by
          rw [Cardinal.add_one_le_add_one_iff] at hmT'
          exact hmT'
        simpa [htr_Cks_eq_Fks] using hmT''
  let xT : t_tail → Fks := fun j => ⟨z j, by
    rw [show Fks = Fk.toSubfield from rfl, IntermediateField.mem_toSubfield]
    exact IntermediateField.subset_adjoin k0 (Set.range (fun j : t_tail => z j)) ⟨j, rfl⟩⟩
  let val_Fks : Fks →ₐ[k0] (F.L 𝔭) :=
    { toRingHom := Subfield.subtype Fks
      commutes' := fun r => by
        change ((Subfield.inclusion hk0_le_Fks r : Fks) : F.L 𝔭) = (r : F.L 𝔭)
        rfl }
  have hval_Fks_inj : Function.Injective val_Fks := fun a b h => Subtype.ext h
  let A0 : Subalgebra k0 Fks := Algebra.adjoin k0 (Set.range xT)
  have hA0_map : A0.map val_Fks =
      Algebra.adjoin k0 (Set.range (fun j : t_tail => z j)) := by
    dsimp [A0]
    rw [AlgHom.map_adjoin]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨xT j, ⟨j, rfl⟩, rfl⟩
  have hA0_alg : Algebra.IsAlgebraic A0 Fks := by
    constructor
    intro x
    have hxFk : x.1 ∈ Fk :=
      (IntermediateField.mem_toSubfield Fk x.1).mp x.2
    obtain ⟨r, hr, s, hs, hxdecomp⟩ :=
      (IntermediateField.mem_adjoin_iff_div (F := k0)
        (S := Set.range (fun j : t_tail => z j)) (E := F.L 𝔭)).mp hxFk
    rw [← hA0_map] at hr hs
    obtain ⟨rA, hrA0, hr_eq⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨sA, hsA0, hs_eq⟩ := Subalgebra.mem_map.mp hs
    let rA0 : A0 := ⟨rA, hrA0⟩
    let sA0 : A0 := ⟨sA, hsA0⟩
    by_cases hs_zero : sA = 0
    · have hsL : s = 0 := by
        have hval := congrArg (fun z : Fks => val_Fks z) hs_zero
        rw [map_zero] at hval
        rw [← hs_eq]
        exact hval
      have hx0 : x = 0 := by
        apply val_Fks.injective
        have hval : val_Fks x = 0 := by
          change x.1 = 0
          rw [hxdecomp, hsL]
          simp
        simpa using hval
      rw [hx0]
      exact isAlgebraic_zero
    · have hs_ne : s ≠ 0 := by
        intro h0
        apply hs_zero
        apply val_Fks.injective
        have hval : val_Fks sA = 0 := by rw [hs_eq, h0]
        simpa using hval
      have hrel : sA * x = rA := by
        apply val_Fks.injective
        have hval : val_Fks (sA * x) = val_Fks rA := by
          rw [map_mul, hs_eq, hr_eq]
          change s * x.1 = r
          rw [hxdecomp]
          exact mul_div_cancel₀ r hs_ne
        exact hval
      refine ⟨Polynomial.C sA0 * Polynomial.X - Polynomial.C rA0, ?_, ?_⟩
      · intro hp
        have hcoeff := congrArg (fun q : Polynomial A0 => q.coeff 1) hp
        have hcoeff1 : (Polynomial.C sA0 * Polynomial.X - Polynomial.C rA0).coeff 1 = sA0 := by
          simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [hcoeff1, Polynomial.coeff_zero] at hcoeff
        apply hs_zero
        simpa [sA0] using congrArg (fun y : A0 => (y : Fks)) hcoeff
      · rw [Polynomial.aeval_def]
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        change sA * x - rA = 0
        exact sub_eq_zero.mpr hrel
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k0 (Set.range xT)) Fks := hA0_alg
  obtain ⟨B, hBsub, hBbasis⟩ :=
    exists_isTranscendenceBasis_subset (R := k0) (A := Fks) (s := Set.range xT)
  have hBfin : B.Finite := (Set.finite_range xT).subset hBsub
  haveI : Fintype B := hBfin.fintype
  have hBcard_ge : ((t.card - 1 : ℕ) : Cardinal) ≤ Cardinal.mk B := by
    rw [hBbasis.cardinalMk_eq_trdeg]
    exact hm1_le_trdeg_Fks
  have hBsub_choice : ∀ b : B, ∃ j : t_tail, xT j = (b : Fks) := by
    intro b
    obtain ⟨j, hj⟩ := hBsub b.2
    exact ⟨j, hj⟩
  let pre : B → t_tail := fun b => Classical.choose (hBsub_choice b)
  have hpre : ∀ b : B, xT (pre b) = (b : Fks) := fun b =>
    Classical.choose_spec (hBsub_choice b)
  have hpre_inj : Function.Injective pre := by
    intro a b h
    apply Subtype.ext
    have hh := congrArg xT h
    simpa [hpre] using hh
  let J : Finset t_tail := Finset.univ.image pre
  have hJcard : J.card = Fintype.card B := by
    dsimp [J]
    rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_univ]
  have hBcardNat : t.card - 1 ≤ Fintype.card B := by
    have hmk : Cardinal.mk B = (Fintype.card B : Cardinal) := Cardinal.mk_fintype B
    have h := hBcard_ge
    rw [hmk] at h
    exact_mod_cast h
  have hJcard_ge : t.card - 1 ≤ J.card := by
    rw [hJcard]
    exact hBcardNat
  obtain ⟨J0, hJ0_sub, hJ0_card⟩ :=
    Finset.exists_subset_card_eq (s := J) hJcard_ge
  let preJ : B → J := fun b =>
    ⟨pre b, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
  have hpreJ_bij : Function.Bijective preJ := by
    constructor
    · intro a b h
      exact hpre_inj (congrArg Subtype.val h)
    · intro j
      have hj := j.2
      dsimp [J] at hj
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hj
      exact ⟨b, Subtype.ext hb⟩
  let eBJ : B ≃ J := Equiv.ofBijective preJ hpreJ_bij
  have hind_J : AlgebraicIndependent k0 (fun j : J => xT j) := by
    have hcomp : AlgebraicIndependent k0 ((fun j : J => xT j) ∘ eBJ) := by
      have hfun : ((fun j : J => xT j) ∘ eBJ) = (Subtype.val : B → Fks) := by
        funext b
        change xT (pre b) = (b : Fks)
        exact hpre b
      rw [hfun]
      exact hBbasis.1
    exact (algebraicIndependent_equiv eBJ).mp hcomp
  have hind_J0 : AlgebraicIndependent k0 (fun j : J0 => xT j) := by
    have hincl : (J0 : Set t_tail) ⊆ (J : Set t_tail) := by
      intro j hj
      exact Finset.mem_coe.mpr (hJ0_sub (Finset.mem_coe.mp hj))
    have h := hind_J.comp (Set.inclusion hincl) (Set.inclusion_injective hincl)
    have hfun : ((fun j : J => xT j) ∘ Set.inclusion hincl) =
        (fun j : J0 => xT j) := by
      funext j
      rfl
    rwa [hfun] at h
  let obsOfTail : Fin (F.n + m') → F.ObsIdx := fun k =>
    Fin.addCases (fun i : Fin F.n => (⟨i, Sum.inl ()⟩ : F.ObsIdx)) e k
  let kOf : t_tail → Fin (F.n + m') := fun j =>
    ⟨j.1.val - (1 + g), by
      have hge := (Finset.mem_filter.mp j.2).2
      have hlt := j.1.isLt
      dsimp [N] at hlt
      omega⟩
  have hz_xi : ∀ i : Fin F.n,
      z ⟨1 + g + i.val, by dsimp [N]; have := i.isLt; omega⟩ =
        F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩ := by
    intro i
    have hidx : (⟨1 + g + i.val, by dsimp [N]; have := i.isLt; omega⟩ : Fin N) =
        Fin.castAdd m' (Fin.natAdd (1 + g) i) := by
      ext
      simp [Fin.natAdd]
    rw [hidx]
    simp [z, Family.arithPoint]
  have hz_e : ∀ l : Fin m',
      z ⟨1 + g + F.n + l.val, by dsimp [N]; have := l.isLt; omega⟩ =
        F.obs (arithEv c) 𝔭 (e l) := by
    intro l
    have hidx : (⟨1 + g + F.n + l.val, by dsimp [N]; have := l.isLt; omega⟩ : Fin N) =
        Fin.natAdd (1 + g + F.n) l := by
      ext
      simp [Fin.natAdd]
    rw [hidx]
    simp [z, Family.arithPoint]
  have hz_tail_obs : ∀ j : t_tail,
      z j.1 = F.obs (arithEv c) 𝔭 (obsOfTail (kOf j)) := by
    intro j
    have hge : 1 + g ≤ j.1.val := (Finset.mem_filter.mp j.2).2
    let k := kOf j
    have hkval : k.val = j.1.val - (1 + g) := rfl
    by_cases hk : k.val < F.n
    · let i : Fin F.n := ⟨k.val, hk⟩
      have hjidx : j.1 = ⟨1 + g + i.val, by dsimp [N]; have := j.1.isLt; omega⟩ := by
        ext
        simp [i, hkval]
        omega
      have hkidx : k = Fin.castAdd m' i := by
        ext
        simp [i, Fin.castAdd]
      have hobs : obsOfTail k = (⟨i, Sum.inl ()⟩ : F.ObsIdx) := by
        rw [hkidx]
        simp [obsOfTail, Fin.addCases_left]
      rw [hjidx, hz_xi i, hobs]
    · have hgeN : F.n ≤ k.val := le_of_not_gt hk
      let l : Fin m' := ⟨k.val - F.n, by
        have hklt := k.isLt
        omega⟩
      have hjidx : j.1 = ⟨1 + g + F.n + l.val, by dsimp [N]; have := j.1.isLt; omega⟩ := by
        ext
        simp [l, hkval]
        omega
      have hkidx : k = Fin.natAdd F.n l := by
        ext
        simp [l, Fin.natAdd]
        omega
      have hobs : obsOfTail k = e l := by
        rw [hkidx]
        simp [obsOfTail, Fin.addCases_right]
      rw [hjidx, hz_e l, hobs]
  have hind_J0_z : AlgebraicIndependent k0 (fun j : J0 => z (j : t_tail).1) := by
    have hmap := hind_J0.map' (f := val_Fks) hval_Fks_inj
    simpa [Function.comp_def, val_Fks, xT] using hmap
  let obsMap : t_tail → F.ObsIdx := fun j => obsOfTail (kOf j)
  have hobsMap_inj : Set.InjOn obsMap (J0 : Set t_tail) := by
    intro j1 hj1 j2 hj2 h
    let j1' : J0 := ⟨j1, hj1⟩
    let j2' : J0 := ⟨j2, hj2⟩
    have hz : xT j1 = xT j2 := by
      apply Subtype.ext
      change z j1.1 = z j2.1
      rw [hz_tail_obs j1, hz_tail_obs j2]
      exact congrArg (F.obs (arithEv c) 𝔭) h
    have heq : j1' = j2' := hind_J0.injective hz
    exact congrArg Subtype.val heq
  let s : Finset F.ObsIdx := J0.image obsMap
  have hs_card : s.card = J0.card :=
    Finset.card_image_of_injOn hobsMap_inj
  let eJ0s_fun : J0 → s := fun j =>
    ⟨obsMap j.1, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩
  have heJ0s_bij : Function.Bijective eJ0s_fun := by
    constructor
    · intro a b h
      have hval : obsMap a.1 = obsMap b.1 := congrArg Subtype.val h
      have := hobsMap_inj a.2 b.2 hval
      exact Subtype.ext this
    · intro y
      obtain ⟨j, hj, hjo⟩ := Finset.mem_image.mp y.2
      refine ⟨⟨j, hj⟩, ?_⟩
      exact Subtype.ext hjo
  let eJ0s : J0 ≃ s := Equiv.ofBijective eJ0s_fun heJ0s_bij
  have hind_s_k0 : AlgebraicIndependent k0 (fun i : s => F.obs (arithEv c) 𝔭 i.1) := by
    have hcomp : AlgebraicIndependent k0
        ((fun i : s => F.obs (arithEv c) 𝔭 i.1) ∘ eJ0s) := by
      have hfun : ((fun i : s => F.obs (arithEv c) 𝔭 i.1) ∘ eJ0s) =
          (fun j : J0 => z (j : t_tail).1) := by
        funext j
        change F.obs (arithEv c) 𝔭 (obsMap j.1) = z j.1.1
        exact (hz_tail_obs j.1).symm
      rw [hfun]
      exact hind_J0_z
    exact (algebraicIndependent_equiv eJ0s).mp hcomp
  have hkEquiv_inv_comp : ∀ r : k0,
      algebraMap (RatFunc Fq) (F.L 𝔭) (kEquiv.symm r) = algebraMap k0 (F.L 𝔭) r := by
    intro r
    have h := hkEquiv_comp (kEquiv.symm r)
    simpa using h.symm
  have hind_s : AlgebraicIndependent (RatFunc Fq)
      (fun i : s => F.obs (arithEv c) 𝔭 i.1) :=
    algIndependent_of_baseEquiv (e := kEquiv.symm) hkEquiv_inv_comp hind_s_k0
  refine ⟨s, ?_, hind_s⟩
  rw [hs_card, hJ0_card]

/-- `γ` algebraic over `𝔽(θ)` in `L_c` (form of `special`) gives `ι_K γ` algebraic over `k`
in `K` (X7a-3 input). Proof route: transport the nonzero polynomial `μ(θ, T)` along `ι_K`
(`ι_K θ = θ`); its coefficients are in `𝔽[θ]`, algebraic over `k`; algebraic over algebraic
is algebraic. -/
theorem isAlgebraic_of_baseGauss {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K]
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hθ : ιK Gc.θ = theta Fq K) (x : Lc)
    (hx : ∃ μ : Polynomial (MvPolynomial (Fin (0 + 1)) 𝔽), μ ≠ 0 ∧
        (μ.map (aeval Gc.marking).toRingHom).eval x = 0) :
    IsAlgebraic (RatFunc Fq) (ιK x) := by
  classical
  rcases hx with ⟨μ, hμ, hμx⟩
  let ev : MvPolynomial (Fin (0 + 1)) 𝔽 →+* Lc :=
    (MvPolynomial.aeval (R := 𝔽) Gc.marking).toRingHom
  have hev_inj : Function.Injective ev := by
    intro P Q hPQ
    by_contra hne
    have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
    haveI : IsUltrametricDist Lc := Gc.ultrametric
    have hnorm := GaussField.one_le_norm_aeval_marking (G := Gc) (RingHom.id Lc)
      (fun y => by simp) (𝔽' := 𝔽) (P - Q) hsub
    have hzero : MvPolynomial.aeval (R := 𝔽) Gc.marking (P - Q) = 0 := by
      change ev (P - Q) = 0
      rw [map_sub, hPQ, sub_self]
    have hzero' : MvPolynomial.aeval (fun i => (RingHom.id Lc) (Gc.marking i)) (P - Q) = 0 := by
      simpa using hzero
    rw [hzero'] at hnorm
    simp at hnorm
    linarith
  let Q : Polynomial Lc := μ.map ev
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hμ
    exact Polynomial.map_injective ev hev_inj (by simpa [Q] using hQ0)
  let QK : Polynomial K := Q.map ιK.toRingHom
  have hιK_inj : Function.Injective ιK.toRingHom := RingHom.injective ιK.toRingHom
  have hQK_ne : QK ≠ 0 := by
    have := (Polynomial.map_ne_zero_iff hιK_inj).mpr hQ_ne
    simpa [QK] using this
  have hroot : QK.eval (ιK x) = 0 := by
    have h : Q.eval x = 0 := by simpa [Q, ev] using hμx
    change (Q.map ιK.toRingHom).eval (ιK.toRingHom x) = 0
    rw [Polynomial.eval_map_apply, h, map_zero]
  have hθ_mark : ∀ i : Fin (0 + 1), ιK (Gc.marking i) = theta Fq K := by
    intro i
    fin_cases i
    simpa [GaussField.marking] using hθ
  have hmap_mark : ∀ c : MvPolynomial (Fin (0 + 1)) 𝔽,
      ιK (MvPolynomial.aeval (R := 𝔽) Gc.marking c) =
        MvPolynomial.aeval (R := 𝔽) (fun _ : Fin (0 + 1) => theta Fq K) c := by
    intro c
    have hcomp : ιK.toRingHom.comp (MvPolynomial.aeval (R := 𝔽) Gc.marking).toRingHom =
        (MvPolynomial.aeval (R := 𝔽)
          (fun _ : Fin (0 + 1) => theta Fq K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro i
        fin_cases i
        simpa [GaussField.marking] using hθ
    exact DFunLike.congr_fun hcomp c
  have hθ_alg : IsAlgebraic (RatFunc Fq) (theta Fq K) := by
    unfold theta
    exact isAlgebraic_algebraMap RatFunc.X
  have hconst_alg : ∀ a : 𝔽, IsAlgebraic (RatFunc Fq) (algebraMap 𝔽 K a) := by
    intro a
    have hcard : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
    refine ⟨Polynomial.X ^ Fintype.card 𝔽 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_X_ne_zero hcard
    · have hp : (algebraMap 𝔽 K a) ^ Fintype.card 𝔽 = algebraMap 𝔽 K a := by
        rw [← map_pow, FiniteField.pow_card]
      simp [hp]
  have haeval_alg : ∀ c : MvPolynomial (Fin (0 + 1)) 𝔽,
      IsAlgebraic (RatFunc Fq)
        (MvPolynomial.aeval (R := 𝔽) (fun _ : Fin (0 + 1) => theta Fq K) c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simpa using hconst_alg a
    | add p q hp hq => simpa [map_add] using IsAlgebraic.add hp hq
    | mul_X p i hp => simpa [map_mul] using IsAlgebraic.mul hp hθ_alg
  have hQK_coeff_alg : ∀ n : ℕ, IsAlgebraic (RatFunc Fq) (QK.coeff n) := by
    intro n
    have hc : QK.coeff n =
        ιK (MvPolynomial.aeval (R := 𝔽) Gc.marking (μ.coeff n)) := by
      have h1 : QK.coeff n = ιK (Q.coeff n) := by simp [QK]
      have h2 : Q.coeff n = ev (μ.coeff n) := by simp [Q]
      rw [h1, h2]
      rfl
    rw [hc, hmap_mark]
    exact haeval_alg (μ.coeff n)
  let R0 := RatFunc Fq
  let E : IntermediateField R0 K := IntermediateField.adjoin R0 (Set.range QK.coeff)
  have hcoeff_mem : ∀ n : ℕ, QK.coeff n ∈ E := fun n =>
    IntermediateField.subset_adjoin R0 (Set.range QK.coeff) ⟨n, rfl⟩
  have hE_alg : Algebra.IsAlgebraic R0 E := by
    have h := IntermediateField.isAlgebraic_adjoin
      (K := R0) (L := K) (S := Set.range QK.coeff) (fun x hx => by
        rcases hx with ⟨n, rfl⟩
        exact isAlgebraic_iff_isIntegral.mp (hQK_coeff_alg n))
    simpa [E] using h
  haveI : Algebra.IsIntegral R0 E := Algebra.isAlgebraic_iff_isIntegral.mp hE_alg
  let pE : Polynomial E :=
    ∑ n ∈ QK.support, Polynomial.C ⟨QK.coeff n, hcoeff_mem n⟩ * Polynomial.X ^ n
  have hpE_map : pE.map (algebraMap E K) = QK := by
    dsimp [pE]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_pow]
    conv_rhs => rw [QK.as_sum_support_C_mul_X_pow]
    apply Finset.sum_congr rfl
    intro n hn
    congr 2
  have hpE_ne : pE ≠ 0 := by
    intro h0
    apply hQK_ne
    simpa [h0] using hpE_map.symm
  have hpE_eval : Polynomial.aeval (ιK x) pE = 0 := by
    rw [Polynomial.aeval_def]
    rw [← Polynomial.eval_map]
    rw [hpE_map, hroot]
  have hx_int : IsIntegral E (ιK x) :=
    isAlgebraic_iff_isIntegral.mp ⟨pE, hpE_ne, hpE_eval⟩
  have hroot_int : IsIntegral R0 (ιK x) :=
    isIntegral_trans (R := R0) (A := E) (B := K) (ιK x) hx_int
  exact isAlgebraic_iff_isIntegral.mpr hroot_int

/-- Shrinking an independent finset to a given smaller cardinality. -/
theorem exists_indep_card_le {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : ι → A) (s : Finset ι) (hs : AlgebraicIndependent R (fun j : s => f j))
    (N : ℕ) (hN : N ≤ s.card) :
    ∃ s' : Finset ι, s'.card = N ∧ AlgebraicIndependent R (fun j : s' => f j) := by
  obtain ⟨s', hs's, hcard⟩ := Finset.exists_subset_card_eq hN
  exact ⟨s', hcard, hs.comp (Set.inclusion hs's) (Set.inclusion_injective hs's)⟩

/-! ### X7b: assembly -/

/-- **X7b** (`sec:transfer`, final display `1 + b_0 + d_0 ≥ dim X ≥ 1 + b_0 + H + D_0`).
Theorem A, arithmetic convention, with exactly the statement of `theoremA_arithmetic`. -/
theorem theoremA_arithmetic_proof {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (D₀ : ℕ) (hD : ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
          LaurentSeries (F.L 𝔭)))) :
    ∃ s : Finset F.ObsIdx, s.card = h + D₀ ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  classical
  obtain ⟨s₀, hs₀, hind⟩ := hD
  -- reindex the `D₀` independent functional entries by `Fin D₀`
  let eqv : Fin D₀ ≃ s₀ := (s₀.equivFin.trans (finCongr hs₀)).symm
  let sel : Fin D₀ → F.FunIdx := fun i => (eqv i).1
  have hsel : AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun i => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 (sel i)) :
        LaurentSeries (F.L 𝔭))) :=
    hind.comp eqv eqv.injective
  -- X0b: base Gauss field
  obtain ⟨𝔽, _, _, _, p, _, Lc, _, _, _, Gc, ιK, hιK, hθ, hQ, -, hκ, hκinv, hobs, hfc⟩ :=
    exists_baseGaussField_arith F
  -- X2: germ, graph equations, minimal prime
  obtain ⟨a, m', e, φ, ψ, g, γ, 𝔍, 𝔓, H, he, hφ, hψ, hγ, hγκ, hγinv, h𝔓, hH, hhH, hrel,
    hfun⟩ := arith_germ F c 𝔭 h hh D₀ sel hsel p Gc ιK hιK hθ hκ hκinv hobs hfc
  -- P2: isolated Gauss point
  obtain ⟨L, _, _, _, G, ιc, hιc, u, hu, hGθ, -, hker, -, htr, hiso⟩ :=
    special p Gc a φ γ hγ (fun j => j.elim0) 𝔍 𝔓 h𝔓 H hH
  -- X4-X6: Frobenius system with admissible point
  choose co hco using hobs
  choose cf hcf using hfc
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, hSh, hpt, hadm, hadj, s₁, hs₁, hs₁i⟩ :=
    transfer_system F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
      hγinv hfun hγ
      L G ιc hιc u hu hGθ hker hiso
  -- L9: Frobenius lifting
  obtain ⟨t, ht, hti⟩ := frobenius_lifting S Gf amb ηS Gs hpt hadm D₀ ⟨s₁, hs₁, hs₁i⟩
  -- X7a: counting
  obtain ⟨t', ht', hti'⟩ := exists_indep_of_mem_adjoin _ _ _ hadj htr t hti
  obtain ⟨s, hs, hsi⟩ := exists_obs_indep_of_specialization F c 𝔭 (fun l => ιK (γ l))
    (fun l => isAlgebraic_of_baseGauss Gc ιK hθ (γ l) (hγ l)) e _
    (fun P hP => specialization_relations Gc a φ γ 𝔓 G ιc hιc u hu hGθ hker P (hrel P hP))
    t' hti'
  exact exists_indep_card_le _ s hsi (h + D₀) (by omega)

end DenisAxSchanuel
