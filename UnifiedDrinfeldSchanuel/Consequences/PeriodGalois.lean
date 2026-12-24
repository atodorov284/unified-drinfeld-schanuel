module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCJoint
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCZariski

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# PE-S3b1-G: the Galois core of the period assertion (opus-pg)

Preprint §`sec:galois`, last paragraph of the proof of Proposition `columns`. Over
`Ω = AlgebraicClosure K₀`, Tate towers `y_k` that are independent over `End(ψ) ⊗ 𝔽_q⟦T⟧` have
algebraically independent column series over `Ω(t)`.

Route. Fix a Tate basis `ω` (`exists_tateBasis`) and write `y_k = ∑_j C_{kj} ω_j`
(`tate_repr`). Take all lengths equal to `l`. A relation over `Ω(t)` is cleared to a nonzero `Q`
over `M = Ω((t))` with coefficients in `Ω[t]` (`rtgr_clear`). For `σ` fixing the (finitely many)
coefficients, `σ y_k = ∑_j (ρ(σ) C_k)_j ω_j`, so the columns of `σ y_k` are `J(U) · J(ρ(σ)) · J(C)`
(`rtg_hasse_twist_comb`, `hasse_mul`); hence the polynomial `Ψ(G) = Q(J(U) · G · J(C))` in the
Taylor coordinates `G` of a matrix vanishes at the Galois points. By Pink (`pg_rhoG_open`) and
`taylor_density` it vanishes at `J(1) + ∑_n Z_n J(B_n)` for all `Z_n ∈ K_T⟦ε⟧` and `B_n` in the
commutant of `End(ψ)` (`pg_density`). Independence of the towers over `End(ψ) ⊗ 𝔽_q⟦T⟧` makes
`B ↦ (B C_k)_k` onto `K_T^{d × r}` on the commutant (`pg_cent_span`), hence onto over `K_T⟦ε⟧`
(Nakayama, `pg_lift`). So `Q(J(U) · W) = 0` for every `W`; since `J(U)` is invertible
(`idpN_det_ne_zero`), `Q = 0` (`affine_subst_ne_zero`, `eq_zero_of_eval_range`).

Leaves:
* `pg_rhoG_open` (PROVED): Pink's open image for one module, the statement of `rhoG_open`
  without the bundled data `TData` (which carries `hsep`, not available here); the proof is
  opus-cm's proof of `rhoG_open` (commit ce1d3b6d) transported to a single module.
* `pg_cent_span` (PROVED, opus-g2): via the Kummer-type module theory of `PhaseCKummerRow`
  (`pgcs_tw_full`) and the matrices `pgcsMat` of commutant endomorphisms.
Everything else is proved here (`pg_density`, `pg_lift`, the Galois identity `pg_galois_col`,
the core `pg_core_full` and `period_galois_core_proof`); the file is sorry-free.
-/

universe w

namespace DenisAxSchanuel

namespace PeriodGalois

open Classical
open Columns
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Leaves

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- Matrices in the Tate basis `ω` of the endomorphisms of `ψ` over `K₀` (as `endMats`). -/
def pgEndMats (ψ : DrinfeldData Fq K₀) (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀) :
    Set (Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries Fq)) :=
  {M | ∃ e : ℕ → K₀, IsMorphG ψ ψ e ∧ ∀ j,
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (ω j) = tateComb ψ ω (fun j' => M j' j)}

/-! ##### Helpers for `pg_rhoG_open`: copied from opus-cm's proof of `rhoG_open` (commit ce1d3b6d,
branch agents/opus-cm/das-work), with `TData` replaced by a single module: base change to `K₁` and the tower map of a matrix -/

theorem pgr_addCompG_map' {R S : Type*} [Field R] [Field S] (φ : R →+* S) (Q : ℕ) (a b : ℕ → R) :
    addCompG Q (fun i => φ (a i)) (fun i => φ (b i)) = fun n => φ (addCompG Q a b n) := by
  funext n
  simp [addCompG, map_sum, map_mul, map_pow]

theorem pgr_isInterSeq_map' {R S Φ : Type*} [Field R] [Field S] [FunLike Φ R S] [RingHomClass Φ R S]
    (φ : Φ) {Q : ℕ}
    {c c' e : ℕ → R} (h : IsInterSeq Q c c' e) :
    IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i)) := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => by simp [hN i hi]⟩, ?_⟩
  have h3 := pgr_addCompG_map' (φ : R →+* S) Q
  simp only [RingHom.coe_coe] at h3
  rw [h3, h3, h2]

theorem pgr_isInterSeq_of_map' {R S : Type*} [Field R] [Field S] (φ : R →+* S) {Q : ℕ}
    {c c' e : ℕ → R}
    (h : IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i))) :
    IsInterSeq Q c c' e := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => (map_eq_zero φ).1 (hN i hi)⟩, ?_⟩
  rw [pgr_addCompG_map', pgr_addCompG_map'] at h2
  funext n
  exact φ.injective (congrFun h2 n)

/-- Base change of Drinfeld data along a field extension. -/
def pgr_ddMap {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K] [Algebra (RatFunc Fq) K']
    (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) : DrinfeldData Fq K' where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => f (ψ.κ j)
  κ_alg := fun j => (ψ.κ_alg j).algHom f
  κ_top := (map_ne_zero f).2 ψ.κ_top
  κ_supp := fun j hj => by simp [ψ.κ_supp j hj]

theorem pgr_ddMap_phiCoeffsG {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K]
    [Algebra (RatFunc Fq) K'] (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) (j : ℕ) :
    (pgr_ddMap f ψ).phiCoeffsG j = f (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp [theta]
  · rfl

theorem pgr_evalAdd_eq_range {K Ω₂ : Type*} [Field K] [Field Ω₂] [Algebra K Ω₂] (Q : ℕ)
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
theorem pgr_evalAdd_algHom {K Ω Ω' Φ : Type*} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω]
    [Algebra K Ω'] [FunLike Φ Ω Ω'] [AlgHomClass Φ K Ω Ω'] (φ : Φ) (Q : ℕ) {a : ℕ → K} {N : ℕ} (ha : ∀ i, N < i → a i = 0)
    (x : Ω) : φ (evalAdd Q a x) = evalAdd Q a (φ x) := by
  rw [pgr_evalAdd_eq_range Q ha, pgr_evalAdd_eq_range Q ha, map_sum]
  simp [map_mul, map_pow, AlgHomClass.commutes]

theorem pgr_evalAdd_tower {K₀' K₁' Ω : Type*} [Field K₀'] [Field K₁'] [Field Ω] [Algebra K₀' K₁']
    [Algebra K₀' Ω] [Algebra K₁' Ω] [IsScalarTower K₀' K₁' Ω] (Q : ℕ) (a : ℕ → K₀') (x : Ω) :
    evalAdd Q (fun i => algebraMap K₀' K₁' (a i)) x = evalAdd Q a x := by
  unfold evalAdd
  simp [← IsScalarTower.algebraMap_apply]

theorem pgr_tateComb_add (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α + β) = tateComb ψ ω α + tateComb ψ ω β := by
  have h := tateComb_sub ψ ω (α + β) β
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem pgr_tateComb_mem (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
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

theorem pgr_tateComb_tateCoord (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0) {y : ℕ → AlgebraicClosure K₀}
    (hy : y ∈ TateTower (AlgebraicClosure K₀) (ψ)) :
    tateComb (ψ) (ω) (tateCoord (ψ) (ω) y) = y := by
  have hex := tate_repr (ψ) (hs) (ω) (hω) (hωb) y hy
  unfold tateCoord
  rw [dif_pos hex]
  exact hex.choose_spec

theorem pgr_actPS_apply_eq_zero (ψ : DrinfeldData Fq K₀) {a : PowerSeries Fq} {c : ℕ}
    (ha : ∀ m ≤ c, PowerSeries.coeff m a = 0) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ a y c = 0 := by
  unfold actPS
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ha j (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- An endomorphism maps towers to towers. -/
theorem pgr_mapPoly_mem (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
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
theorem pgr_exists_endMat (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0) {e : ℕ → K₀}
    (he : IsMorphG (ψ) (ψ) e) :
    ∃ M ∈ pgEndMats ψ ω, ∀ α, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
      (tateComb (ψ) (ω) α) = tateComb (ψ) (ω) (M *ᵥ α) := by
  let M : Matrix (Fin (ψ).r) (Fin (ψ).r) (PowerSeries Fq) := fun j' j =>
    tateCoord (ψ) (ω) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (ω j)) j'
  have hM : ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (ω j) =
      tateComb (ψ) (ω) (fun j' => M j' j) := fun j =>
    (pgr_tateComb_tateCoord ψ hs ω hω hωb (pgr_mapPoly_mem (ψ) (hs) he (hω j))).symm
  refine ⟨M, ⟨e, he, hM⟩, fun α => ?_⟩
  rw [mapPoly_tateComb (ψ) (hs) he]
  simp_rw [hM, actPS_tateComb (ψ) (ω) (hω)]
  rw [tateComb_finset_sum]
  congr 1
  funext k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Matrix in
/-- The tower map of a matrix `g` over `O` commuting with the endomorphism matrices, with unit
determinant, is a tower automorphism. -/
theorem pgr_matTower_isTowerAut (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (g : Matrix (Fin (ψ).r) (Fin (ψ).r) (PowerSeries Fq))
    (hg : ∀ M ∈ pgEndMats ψ ω, M * g = g * M) (hu : IsUnit g.det) :
    IsTowerAut (AlgebraicClosure K₀) (ψ)
      (fun y => tateComb (ψ) (ω) (g *ᵥ tateCoord (ψ) (ω) y)) := by
  have hcc : ∀ α, tateCoord (ψ) (ω) (tateComb (ψ) (ω) α) = α := fun α =>
    tateCoord_eq (ψ) (ω) (hω) (hωb) rfl
  have hginv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have hginv' : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  refine ⟨⟨fun y _ => pgr_tateComb_mem (ψ) (ω) (hω) _, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x hx y hy => ?_, fun e he x hx => ?_⟩
  · have h := congrArg (fun z => g⁻¹ *ᵥ tateCoord (ψ) (ω) z) hxy
    simp only [hcc, Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec] at h
    rw [← pgr_tateComb_tateCoord ψ hs ω hω hωb hx, ← pgr_tateComb_tateCoord ψ hs ω hω hωb hy, h]
  · refine ⟨tateComb (ψ) (ω) (g⁻¹ *ᵥ tateCoord (ψ) (ω) y), pgr_tateComb_mem (ψ) (ω) (hω) _, ?_⟩
    simp only [hcc, Matrix.mulVec_mulVec, hginv', Matrix.one_mulVec]
    exact pgr_tateComb_tateCoord ψ hs ω hω hωb hy
  · have : tateCoord (ψ) (ω) (x + y) = tateCoord (ψ) (ω) x + tateCoord (ψ) (ω) y := by
      apply tateCoord_eq (ψ) (ω) (hω) (hωb)
      rw [pgr_tateComb_add, pgr_tateComb_tateCoord ψ hs ω hω hωb hx, pgr_tateComb_tateCoord ψ hs ω hω hωb hy]
    simp only [this, Matrix.mulVec_add, pgr_tateComb_add]
  · obtain ⟨M, hM, hMe⟩ := pgr_exists_endMat ψ hs ω hω hωb he
    have hxc := pgr_tateComb_tateCoord ψ hs ω hω hωb hx
    show tateComb (ψ) (ω) (g *ᵥ tateCoord (ψ) (ω)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e x)) = mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
        (tateComb (ψ) (ω) (g *ᵥ tateCoord (ψ) (ω) x))
    conv_lhs => rw [← hxc]
    rw [hMe, hcc, hMe, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg M hM]


open Matrix in
/-- **PE-S3b1-G1 (L). Open image for one module** (Pink's theorem `H_Pink` over the finitely
generated field `K₁`, in matrix form; the statement of `rhoG_open` for a single `ψ`). For some
`b`, every matrix over `O` commuting with the endomorphism matrices and `≡ 1 mod t^b` is `ρ(σ)`
for some `σ ∈ Aut(L̄/K₁)`. Route: as `rhoG_open` (`K₁` finitely generated; `hHom` gives
`End_{L̄} = End_{K₁}`; `g` defines an `IsTowerAut` fixing the levels `< b`; `H_Pink` over `K₁`
gives `σ`, and `tateCoord_eq` gives `ρ(σ) = g`). -/
theorem pg_rhoG_open (hP : H_Pink.{w} Fq) (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] :
    ∃ b : ℕ, ∀ g : Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries Fq),
      (∀ M ∈ pgEndMats ψ ω, M * g = g * M) →
      (∀ j' j, ∀ m < b, PowerSeries.coeff m (g j' j - if j' = j then 1 else 0) = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) ∧
        Matrix.of (rhoG ψ ω σ) = g := by
  classical
  let L := AlgebraicClosure K₀
  let L₁ := AlgebraicClosure K₁
  let Q := Fintype.card Fq
  -- `K₁` is finitely generated
  have hfg₁ : (⊤ : IntermediateField (RatFunc Fq) K₁).FG := by
    haveI := IntermediateField.fg_top_iff.1 hfg
    haveI : Algebra.EssFiniteType K₀ K₁ := inferInstance
    haveI : Algebra.EssFiniteType (RatFunc Fq) K₁ := Algebra.EssFiniteType.comp _ K₀ _
    exact IntermediateField.fg_top _ _
  -- base change of `ψ`
  let f : K₀ →ₐ[RatFunc Fq] K₁ := IsScalarTower.toAlgHom (RatFunc Fq) K₀ K₁
  let ψ₁ : DrinfeldData Fq K₁ := pgr_ddMap f ψ
  have hphi₁ : ∀ j, ψ₁.phiCoeffsG j = algebraMap K₀ K₁ (ψ.phiCoeffsG j) := fun j =>
    pgr_ddMap_phiCoeffsG f ψ j
  have hs₁ : ψ₁.s = 1 := hs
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
    have h := pgr_isInterSeq_map' τ he
    simp only [hphi₁, hτK] at h
    obtain ⟨a, ha⟩ := hHom _ h i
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
  have hG₀ : IsTowerAut L ψ G₀ := pgr_matTower_isTowerAut ψ hs ω hω hωb g hg hu
  have hG₀fix : ∀ y ∈ TateTower L ψ, ∀ c < b + 1, G₀ y c = y c := by
    intro y hy c hc
    have : G₀ y - y = tateComb ψ ω ((g - 1) *ᵥ tateCoord ψ ω y) := by
      rw [Matrix.sub_mulVec, tateComb_sub, Matrix.one_mulVec, pgr_tateComb_tateCoord ψ hs ω hω hωb hy]
    have h2 := congrFun this c
    rw [Pi.sub_apply, sub_eq_iff_eq_add] at h2
    rw [h2, add_eq_right]
    simp only [tateComb, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => pgr_actPS_apply_eq_zero ψ (fun m hm => ?_) _
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := hg1 j i x.1 (by have := Finset.HasAntidiagonal.antidiagonal.fst_le hx; omega)
    rw [Matrix.sub_apply, Matrix.one_apply, this, zero_mul]
  -- transport of towers
  have hev : ∀ (x : L₁), τ (evalAdd Q ψ₁.phiCoeffsG x) = evalAdd Q ψ.phiCoeffsG (τ x) := by
    intro x
    rw [pgr_evalAdd_algHom τ Q (N := ψ.r) (fun i hi => ?_)]
    · have : ψ₁.phiCoeffsG = fun i => algebraMap K₀ K₁ (ψ.phiCoeffsG i) := funext hphi₁
      rw [this, pgr_evalAdd_tower]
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
      have he' := pgr_isInterSeq_map' (algebraMap K₁ L) he.2.2
      simp only [hphi₁, ← IsScalarTower.algebraMap_apply] at he'
      have hex : ∀ i, ∃ a : K₀, algebraMap K₀ K₁ a = e i := by
        intro i
        obtain ⟨a, ha⟩ := hHom _ he' i
        refine ⟨a, (algebraMap K₁ L).injective ?_⟩
        rw [← ha, ← IsScalarTower.algebraMap_apply]
      choose e₀ he₀ using hex
      have he₀m : IsMorphG ψ ψ e₀ := by
        refine ⟨hs, hs, pgr_isInterSeq_of_map' (algebraMap K₀ K₁) ?_⟩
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
        rw [pgr_evalAdd_algHom τ _ hN]
        have : e = fun i => algebraMap K₀ K₁ (e₀ i) := funext fun i => (he₀ i).symm
        rw [this, pgr_evalAdd_tower]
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
      rw [hT]; simpa using hω j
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
        tateCoord_eq ψ ω (hω) (hωb) (tateComb_single ψ ω j)]
      congr 2
      funext i
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply, rhoG]
    rw [hσω, tateCoord_eq ψ ω (hω) (hωb) rfl]

/-! ##### Helpers for `pg_cent_span` (opus-g2). Route: the Kummer-type module theory of
`PhaseCKummerRow` (`exists_row_of_stable_abstract` with `endAlg_P2`, `endAlg_P3`) applied to the
orbit of `(y_k)_k` under the commutant `End_{endAlg}(T_T ψ)`: a row killing the orbit is turned
into an `End ⊗ O`-relation by `endAlg_basis_O`, which `hind` kills, so the orbit contains
`T^c (T_T ψ)^d` (`pgcs_tw_full`); then matrices on the Tate basis (`pgcsMat`). -/

/-- **G2-a. The commutant orbit of independent towers contains `T^c (T_T ψ)^d`.** -/
theorem pgcs_tw_full (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀)
    (hy : ∀ k, y k ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hind : ∀ (m : ℕ) (e : Fin d → Fin m → ℕ → K₀) (f : Fin d → Fin m → PowerSeries Fq),
      (∀ k i, IsMorphG ψ ψ (e k i)) →
      ∑ k, ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) (y k)) = 0 →
      ∀ k, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) z) = 0) :
    ∃ c : ℕ, ∀ z : Fin d → Tw (AlgebraicClosure K₀) ψ,
      ∃ X : Tw (AlgebraicClosure K₀) ψ →ₗ[endAlg (AlgebraicClosure K₀) ψ]
          Tw (AlgebraicClosure K₀) ψ,
        ∀ k, X ⟨y k, hy k⟩ = (PowerSeries.X : PowerSeries Fq) ^ c • z k := by
  set B := endAlg (AlgebraicClosure K₀) ψ
  set V := Tw (AlgebraicClosure K₀) ψ
  let u0 : Fin d → V := fun k => ⟨y k, hy k⟩
  let S : Set (Fin d → V) := {u | ∃ X : V →ₗ[B] V, ∀ k, u k = X (u0 k)}
  by_contra hc
  push Not at hc
  have hnot : ∀ c : ℕ, ∃ yy : Fin d → V, yy ∉ S ∧ ∃ y' : Fin d → V,
      yy = (PowerSeries.X : PowerSeries Fq) ^ c • y' := by
    intro c
    obtain ⟨z, hz⟩ := hc c
    refine ⟨(PowerSeries.X : PowerSeries Fq) ^ c • z, ?_, z, rfl⟩
    rintro ⟨X, hX⟩
    obtain ⟨k, hk⟩ := hz X
    exact hk (hX k).symm
  obtain ⟨l, hl0, hl⟩ := exists_row_of_stable_abstract (O := PowerSeries Fq) (B := B)
    (endAlg_comm _ ψ) PowerSeries.X S ⟨0, fun k => rfl⟩
    (by
      rintro u ⟨X, hX⟩ u' ⟨X', hX'⟩
      exact ⟨X + X', fun k => by simp [hX k, hX' k]⟩) 0
    (by
      rintro X u ⟨X', hX'⟩
      exact ⟨X.comp X', fun k => by simp [hX' k]⟩) hnot
    (fun L hL => endAlg_P2 ψ hs L hL) (fun w hw => endAlg_P3 ψ hs w hw)
  have hl1 := hl u0 ⟨LinearMap.id, fun k => rfl⟩
  obtain ⟨Sn, e, he, -, k, hk⟩ := endAlg_basis_O ψ hs
  choose P hP using fun i => hk (l i) (l i).2
  have h2 : ∀ i (v : V), (PowerSeries.X : PowerSeries Fq) ^ k • (l i • v) =
      ∑ s, P i s • endoLin (AlgebraicClosure K₀) ψ (e s) (he s) v := by
    intro i v
    have := congrArg (fun f : Module.End (PowerSeries Fq) V => f v) (hP i)
    show (PowerSeries.X : PowerSeries Fq) ^ k •
      (l i : Module.End (PowerSeries Fq) V) v = _
    simpa using this
  have hsum : ∑ i, ∑ s, actPS (AlgebraicClosure K₀) ψ (P i s)
      (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e s) (y i)) = 0 := by
    have h := congrArg (fun z : V => (PowerSeries.X : PowerSeries Fq) ^ k • z) hl1
    simp only [smul_zero, Finset.smul_sum, h2] at h
    have h3 := congrArg Subtype.val h
    rw [Tw.coe_sum] at h3
    simp only [Tw.coe_sum, Tw.coe_smul, endoLin_coe] at h3
    simpa [u0] using h3
  have hz := hind Sn (fun _ s => e s) P (fun _ s => he s) hsum
  have htf : ∀ z : V, (PowerSeries.X : PowerSeries Fq) ^ k • z = 0 → z = 0 := by
    intro z hz
    refine Subtype.ext (funext fun m => ?_)
    have h1 := congrFun (congrArg Subtype.val hz) (m + k)
    rw [Tw.coe_smul, actPS_X_pow z.2, tower_iter z.2] at h1
    exact h1
  apply hl0
  funext i
  refine Subtype.ext (LinearMap.ext fun v => htf _ ?_)
  have h := h2 i v
  refine (h.trans ?_)
  refine Subtype.ext ?_
  rw [Tw.coe_sum]
  simpa using hz i v.1 v.2

/-- The matrix on the Tate basis `ω` of an `endAlg`-linear endomorphism of `T_T ψ`. -/
def pgcsMat (ψ : DrinfeldData Fq K₀) (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (X : Tw (AlgebraicClosure K₀) ψ →ₗ[endAlg (AlgebraicClosure K₀) ψ]
      Tw (AlgebraicClosure K₀) ψ) :
    Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries Fq) :=
  fun j' j => tateCoord ψ ω (X ⟨ω j, hω j⟩ : ℕ → AlgebraicClosure K₀) j'

/-- **G2-b.** `pgcsMat X` acts on coordinates. -/
theorem pgcsMat_mulVec (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (X : Tw (AlgebraicClosure K₀) ψ →ₗ[endAlg (AlgebraicClosure K₀) ψ]
      Tw (AlgebraicClosure K₀) ψ)
    (v : Tw (AlgebraicClosure K₀) ψ) (α : Fin ψ.r → PowerSeries Fq)
    (hv : (v : ℕ → AlgebraicClosure K₀) = tateComb ψ ω α) :
    (X v : ℕ → AlgebraicClosure K₀) = tateComb ψ ω ((pgcsMat ψ ω hω X).mulVec α) := by
  let w : Fin ψ.r → Tw (AlgebraicClosure K₀) ψ := fun j => ⟨ω j, hω j⟩
  have hvw : v = ∑ j, α j • w j := by
    refine Subtype.ext ?_
    rw [hv, Tw.coe_sum]
    rfl
  have hXw : ∀ j, (X (w j) : ℕ → AlgebraicClosure K₀) =
      tateComb ψ ω (fun j' => pgcsMat ψ ω hω X j' j) :=
    fun j => (pgr_tateComb_tateCoord ψ hs ω hω hωb (X (w j)).2).symm
  rw [hvw, map_sum]
  simp only [LinearMap.map_smul_of_tower]
  rw [Tw.coe_sum]
  simp only [Tw.coe_smul, hXw, actPS_tateComb ψ ω hω, tateComb_finset_sum]
  congr 1
  funext j'
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Tate coordinates are unique: `tateComb` is injective on a Tate basis. -/
theorem pgcs_tateComb_inj (ψ : DrinfeldData Fq K₀)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {α β : Fin ψ.r → PowerSeries Fq} (h : tateComb ψ ω α = tateComb ψ ω β) : α = β := by
  rw [← tateCoord_eq ψ ω hω hωb (rfl : tateComb ψ ω α = _), h,
    tateCoord_eq ψ ω hω hωb (rfl : tateComb ψ ω β = _)]

/-- **G2-c.** `pgcsMat X` commutes with the endomorphism matrices. -/
theorem pgcsMat_comm (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (X : Tw (AlgebraicClosure K₀) ψ →ₗ[endAlg (AlgebraicClosure K₀) ψ]
      Tw (AlgebraicClosure K₀) ψ) :
    ∀ M ∈ pgEndMats ψ ω, M * pgcsMat ψ ω hω X = pgcsMat ψ ω hω X * M := by
  rintro M ⟨e, he, hM⟩
  set Bm := pgcsMat ψ ω hω X
  let w : Fin ψ.r → Tw (AlgebraicClosure K₀) ψ := fun j => ⟨ω j, hω j⟩
  have hmap : ∀ β, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (tateComb ψ ω β) =
      tateComb ψ ω (M.mulVec β) := by
    intro β
    rw [mapPoly_tateComb ψ hs he]
    simp_rw [hM, actPS_tateComb ψ ω hω]
    rw [tateComb_finset_sum]
    congr 1
    funext k
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcomm : ∀ j, X (endoLin (AlgebraicClosure K₀) ψ e he (w j)) =
      endoLin (AlgebraicClosure K₀) ψ e he (X (w j)) := fun j =>
    X.map_smul (⟨endoLin (AlgebraicClosure K₀) ψ e he,
      endoLin_mem_endAlg (AlgebraicClosure K₀) ψ e he⟩ : endAlg (AlgebraicClosure K₀) ψ) (w j)
  have hcol : ∀ j, Bm.mulVec (fun j' => M j' j) = M.mulVec (fun j' => Bm j' j) := by
    intro j
    apply pgcs_tateComb_inj ψ ω hω hωb
    have h := congrArg Subtype.val (hcomm j)
    rw [pgcsMat_mulVec ψ hs ω hω hωb X _ (fun j' => M j' j) (by rw [endoLin_coe]; exact hM j)]
      at h
    rw [h, endoLin_coe, ← hmap]
    congr 1
    exact (pgr_tateComb_tateCoord ψ hs ω hω hωb (X (w j)).2).symm
  ext j' j
  have := congrFun (hcol j) j'
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [Matrix.mul_apply]
  rw [← this]

/-- **PE-S3b1-G2 (M-L). The commutant moves independent towers onto everything.** If the towers
`y_k = ∑_j C_{kj} ω_j` are independent over `End(ψ) ⊗ 𝔽_q⟦T⟧` (`hind`), then finitely many
matrices `B_n` over `O` commuting with the endomorphism matrices satisfy
`K_T^{d × r} = span_{K_T} {(B_n C_k)_k}`.
Route: `E ⊗_k K_T = ∏_w E_w` is a product of fields (`K_T/k` is separable), `V = T_T ψ ⊗ K_T`
splits as `⊕ V_w`, the commutant of `End(ψ)` in `M_r(K_T)` is `∏_w End_{E_w}(V_w)` (double
centralizer; `End ⊗ O → End_O(T_T ψ)` is injective), and its orbit of `(C_k)_k` is `⊕_w V_w^d`
iff the components `C_{k,w}` are `E_w`-independent; an `E_w`-relation lifts through the idempotent
of `w` and a power of `T` to a relation over `End ⊗ 𝔽_q⟦T⟧`, which `hind` kills. The commutant
over `K_T` is spanned by its elements over `O` (clear `T`-denominators).
Suggested split (opus-pg): (a) translate `hind` into matrices: if `∑_k b_k C_k = 0` with `b_k` in
the `K_T`-span `𝒜` of `pgEndMats` then all `b_k = 0` (clear `T`-denominators, `hind`, then a
matrix acting as `0` on all towers is `0` by `tateComb`/`tateCoord_eq`); (b) `𝒜` is semisimple
(`𝒜` is a quotient of `K_T ⊗_k E`, reduced by `PhaseCKummerRed.laurent_tensor_isReduced`;
commutative Artinian reduced, `IsArtinianRing.isSemisimpleRing_of_isReduced`); (c) abstract
orbit lemma: for a semisimple subalgebra `𝒜 ⊆ M_r(K)` and `c_k ∈ K^r` that are `𝒜`-independent,
`{(B c_k)_k : B ∈ centralizer 𝒜} = (K^r)^d` (a `centralizer`-linear projection onto a complement
of the orbit lies in `M_d(End_{centralizer}(K^r)) = M_d(𝒜)` by the double centralizer theorem and
kills `c`, hence is `0`); (d) assemble: apply (c) to the basis vectors and scale by `T^N`. -/
theorem pg_cent_span (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀) (C : Fin d → Fin ψ.r → PowerSeries Fq)
    (hC : ∀ k, tateComb ψ ω (C k) = y k)
    (hind : ∀ (m : ℕ) (e : Fin d → Fin m → ℕ → K₀) (f : Fin d → Fin m → PowerSeries Fq),
      (∀ k i, IsMorphG ψ ψ (e k i)) →
      ∑ k, ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) (y k)) = 0 →
      ∀ k, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) z) = 0) :
    ∃ (N : ℕ) (B : Fin N → Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries Fq)),
      (∀ n, ∀ M ∈ pgEndMats ψ ω, M * B n = B n * M) ∧
      ∀ w : Fin d → Fin ψ.r → LaurentSeries Fq, ∃ u : Fin N → LaurentSeries Fq,
        ∀ k j, w k j = ∑ n, u n * HahnSeries.ofPowerSeries ℤ Fq ((B n).mulVec (C k) j) := by
  have hy : ∀ k, y k ∈ TateTower (AlgebraicClosure K₀) ψ := fun k =>
    hC k ▸ tateComb_mem ψ ω hω (C k)
  obtain ⟨c, hc⟩ := pgcs_tw_full ψ hs y hy hind
  let ι := Fin d × Fin ψ.r
  let zt : ι → Fin d → Tw (AlgebraicClosure K₀) ψ := fun p k =>
    if k = p.1 then ⟨ω p.2, hω p.2⟩ else 0
  choose X hX using fun p => hc (zt p)
  let eqv := Fintype.equivFin ι
  -- the image of `C_k` under the matrix of `X p`
  have hBC : ∀ p k, (pgcsMat ψ ω hω (X p)).mulVec (C k) =
      fun j => if k = p.1 then (if j = p.2 then (PowerSeries.X : PowerSeries Fq) ^ c else 0)
        else 0 := by
    intro p k
    apply pgcs_tateComb_inj ψ ω hω hωb
    rw [← pgcsMat_mulVec ψ hs ω hω hωb (X p) ⟨y k, hy k⟩ (C k) (hC k).symm, hX p k, Tw.coe_smul]
    by_cases hk : k = p.1
    · simp only [zt, hk, ite_true]
      rw [← tateComb_single ψ ω p.2, actPS_tateComb ψ ω hω]
      congr 1
      funext j
      split_ifs <;> simp
    · simp only [zt, hk, ite_false]
      rw [show (fun _ : Fin ψ.r => (0 : PowerSeries Fq)) = 0 from rfl, tateComb_zero]
      exact actPS_zero_right (AlgebraicClosure K₀) ψ _
  refine ⟨Fintype.card ι, fun n => pgcsMat ψ ω hω (X (eqv.symm n)),
    fun n => pgcsMat_comm ψ hs ω hω hωb _, fun w => ?_⟩
  refine ⟨fun n => w (eqv.symm n).1 (eqv.symm n).2 * HahnSeries.single (-(c : ℤ)) 1,
    fun k j => ?_⟩
  rw [← eqv.sum_comp]
  simp only [Equiv.symm_apply_apply, hBC]
  rw [Finset.sum_eq_single (k, j)]
  · simp only [ite_true, HahnSeries.ofPowerSeries_X_pow, mul_assoc, HahnSeries.single_mul_single]
    simp
  · rintro ⟨k', j'⟩ _ hne
    by_cases hk : k = k'
    · subst hk
      have hj : j ≠ j' := fun h => hne (by rw [h])
      simp [hj]
    · simp [hk]
  · simp

end Leaves


section Algebra

/-! ### Taylor series and truncated products -/

/-- The Taylor series `J(f) = ∑_a 𝒟^{[a]} f ε^a ∈ K_T⟦ε⟧` of `f ∈ O`. -/
def Jt (f : PowerSeries Fq) : PowerSeries (LaurentSeries Fq) :=
  PowerSeries.mk fun a => HahnSeries.ofPowerSeries ℤ Fq (hasse a f)

theorem coeff_Jt (f : PowerSeries Fq) (a : ℕ) :
    PowerSeries.coeff a (Jt f) = HahnSeries.ofPowerSeries ℤ Fq (hasse a f) :=
  PowerSeries.coeff_mk _ _

theorem Jt_mul (f g : PowerSeries Fq) : Jt (f * g) = Jt f * Jt g := by
  refine PowerSeries.ext fun a => ?_
  rw [coeff_Jt, hasse_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum (HahnSeries.ofPowerSeries ℤ Fq)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_Jt, coeff_Jt, ← map_mul]

theorem Jt_add (f g : PowerSeries Fq) : Jt (f + g) = Jt f + Jt g := by
  refine PowerSeries.ext fun a => ?_
  simp only [coeff_Jt, map_add, hasse_add_aux]

theorem Jt_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries Fq) :
    Jt (∑ i ∈ s, f i) = ∑ i ∈ s, Jt (f i) := by
  refine PowerSeries.ext fun a => ?_
  simp only [coeff_Jt, map_sum, hasse_sum]

theorem Jt_one : Jt (1 : PowerSeries Fq) = 1 := by
  refine PowerSeries.ext fun a => ?_
  rw [coeff_Jt, hasse_one, PowerSeries.coeff_one]
  split_ifs <;> simp

theorem Jt_zero : Jt (0 : PowerSeries Fq) = 0 := by
  refine PowerSeries.ext fun a => ?_
  rw [coeff_Jt, hasse_apply_zero]
  simp

theorem constantCoeff_Jt (f : PowerSeries Fq) :
    PowerSeries.constantCoeff (Jt f) = HahnSeries.ofPowerSeries ℤ Fq f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Jt, hasse_zero']

/-- A coefficient of a product only depends on the lower coefficients of the factors. -/
theorem coeff_mul_congr {R : Type*} [CommRing R] (a : ℕ) {P P' : PowerSeries R}
    (Q : PowerSeries R) (h : ∀ a' ≤ a, PowerSeries.coeff a' P = PowerSeries.coeff a' P') :
    PowerSeries.coeff a (P * Q) = PowerSeries.coeff a (P' * Q) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)]

/-- A coefficient of a product below `l` as a sum over `Fin l`. -/
theorem coeff_mul_fin {R : Type*} [CommRing R] (l : ℕ) (a : ℕ) (ha : a < l)
    (P Q : PowerSeries R) :
    PowerSeries.coeff a (P * Q) = ∑ a' : Fin l,
      if a'.1 ≤ a then PowerSeries.coeff a'.1 P * PowerSeries.coeff (a - a'.1) Q else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter,
    rtg_sum_filter l a ha (fun i => PowerSeries.coeff i P * PowerSeries.coeff (a - i) Q)]

/-- **Nakayama over `K⟦ε⟧`.** A family of vectors whose constant terms span `K^κ` spans
`K⟦ε⟧^κ`. -/
theorem pg_lift {K : Type*} [Field K] {κ : Type*} [Fintype κ] {N : ℕ}
    (v : Fin N → κ → PowerSeries K)
    (h : ∀ w : κ → K, ∃ u : Fin N → K,
      ∀ i, w i = ∑ n, u n * PowerSeries.constantCoeff (v n i)) :
    ∀ V : κ → PowerSeries K, ∃ Z : Fin N → PowerSeries K, ∀ i, V i = ∑ n, Z n * v n i := by
  let Sp : Submodule (PowerSeries K) (κ → PowerSeries K) := Submodule.span (PowerSeries K) (Set.range v)
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  have hI : I ≤ Ring.jacobson (PowerSeries K) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ring.mem_jacobson_iff]
    intro z
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have htop : (⊤ : Submodule (PowerSeries K) (κ → PowerSeries K)) ≤ Sp := by
    refine Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top) hI ?_
    intro V _
    obtain ⟨u, hu⟩ := h fun i => PowerSeries.constantCoeff (V i)
    let s : κ → PowerSeries K := ∑ n, PowerSeries.C (u n) • v n
    have hs : s ∈ Sp := Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    have hdvd : ∀ i, (PowerSeries.X : PowerSeries K) ∣ V i - s i := by
      intro i
      rw [PowerSeries.X_dvd_iff, map_sub, hu i]
      simp [s, Finset.sum_apply]
    choose W hW using hdvd
    have hV : V = s + (PowerSeries.X : PowerSeries K) • W := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hW i]
      ring
    rw [hV]
    exact Submodule.add_mem_sup hs (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top)
  intro V
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (PowerSeries K)).1 (htop Submodule.mem_top :
    V ∈ Sp)
  refine ⟨c, fun i => ?_⟩
  rw [← hc]
  simp [Finset.sum_apply]

/-! ### Density of the linear parts -/

/-- Taylor coordinates `𝒟^{[a]} g_{j'j}`, `a < l`, of a matrix over `O`. -/
def galPtG {r : ℕ} (l : ℕ) (g : Matrix (Fin r) (Fin r) (PowerSeries Fq)) :
    Fin r × Fin r × Fin l → LaurentSeries Fq :=
  fun x => PowerSeries.coeff x.2.2.1 (Jt (g x.1 x.2.1))

/-- The points `J(1) + ∑_n Z_n J(B_n)` (coordinates below `l`). -/
def tPt {r N : ℕ} (l : ℕ) (B : Fin N → Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (Z : Fin N → PowerSeries (LaurentSeries Fq)) : Fin r × Fin r × Fin l → LaurentSeries Fq :=
  fun x => PowerSeries.coeff x.2.2.1
    ((if x.1 = x.2.1 then 1 else 0) + ∑ n, Z n * Jt (B n x.1 x.2.1))

/-- The coordinates of `tPt` as polynomials in the coordinates `Z_{n,a}`, `a < l`. -/
def tLin {r N : ℕ} (l : ℕ) (B : Fin N → Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (x : Fin r × Fin r × Fin l) : MvPolynomial (Fin N × Fin l) (LaurentSeries Fq) :=
  MvPolynomial.C (PowerSeries.coeff x.2.2.1
      (if x.1 = x.2.1 then (1 : PowerSeries (LaurentSeries Fq)) else 0)) +
    ∑ n, ∑ a' : Fin l, if a'.1 ≤ x.2.2.1 then MvPolynomial.X (n, a') *
      MvPolynomial.C (PowerSeries.coeff (x.2.2.1 - a'.1) (Jt (B n x.1 x.2.1))) else 0

theorem eval_tLin {r N : ℕ} (l : ℕ) (B : Fin N → Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (v : Fin N × Fin l → LaurentSeries Fq) (Z : Fin N → PowerSeries (LaurentSeries Fq))
    (hZ : ∀ n (a : Fin l), PowerSeries.coeff a.1 (Z n) = v (n, a))
    (x : Fin r × Fin r × Fin l) :
    MvPolynomial.eval v (tLin l B x) = tPt l B Z x := by
  obtain ⟨j', j, a⟩ := x
  simp only [tLin, tPt, map_add, map_sum, MvPolynomial.eval_C]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_mul_fin l a.1 a.2]
  refine Finset.sum_congr rfl fun a' _ => ?_
  split_ifs <;> simp [hZ]

/-- **Density of the linear parts** (`taylor_density`). A polynomial over `K_T` in the Taylor
coordinates of a matrix that vanishes at `J(1 + ∑_n c_n B_n)` for all `c_n ∈ t^b O` vanishes at
`J(1) + ∑_n Z_n J(B_n)` for all `Z_n ∈ K_T⟦ε⟧`. -/
theorem pg_density {r N : ℕ} (l b : ℕ) (B : Fin N → Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (Φ : MvPolynomial (Fin r × Fin r × Fin l) (LaurentSeries Fq))
    (hΦ : ∀ c : Fin N → PowerSeries Fq, (∀ n, ∀ m < b, PowerSeries.coeff m (c n) = 0) →
      MvPolynomial.eval (galPtG l (1 + ∑ n, c n • B n)) Φ = 0)
    (Z : Fin N → PowerSeries (LaurentSeries Fq)) :
    MvPolynomial.eval (tPt l B Z) Φ = 0 := by
  have key : ∀ v, MvPolynomial.eval v (MvPolynomial.bind₁ (tLin l B) Φ) =
      MvPolynomial.eval (fun x => MvPolynomial.eval v (tLin l B x)) Φ := by
    intro v
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    rfl
  have h0 := taylor_density l b (MvPolynomial.bind₁ (tLin l B) Φ) (fun c hc => by
    rw [key]
    have : (fun x => MvPolynomial.eval (taylorPt l c) (tLin l B x)) =
        galPtG l (1 + ∑ n, c n • B n) := by
      funext x
      rw [eval_tLin l B _ (fun n => Jt (c n)) (fun n a => by simp [coeff_Jt, taylorPt])]
      obtain ⟨j', j, a⟩ := x
      simp only [tPt, galPtG, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Jt_add, Jt_sum, Jt_mul]
      split_ifs <;> simp [Jt_one, Jt_zero]
    rw [this]
    exact hΦ c hc) (fun x => PowerSeries.coeff x.2.1 (Z x.1))
  rw [key] at h0
  have he : (fun x => MvPolynomial.eval (fun x => PowerSeries.coeff x.2.1 (Z x.1)) (tLin l B x)) =
      tPt l B Z := funext fun x => eval_tLin l B _ Z (fun n a => rfl) x
  rwa [he] at h0

end Algebra

section Galois

/-! ### The Galois side -/

/-- Coefficients of a relation cleared over `Ω[t]` are polynomials in `t`. -/
theorem pg_adjoin_poly {Ω : Type*} [Field Ω] {c : LaurentSeries Ω}
    (hc : c ∈ Algebra.adjoin Ω
      (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) (∅ : Set (LaurentSeries Ω)))) :
    ∃ p : Polynomial Ω, c = HahnSeries.ofPowerSeries ℤ Ω (p : PowerSeries Ω) := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact ⟨Polynomial.X, by rw [Polynomial.coe_X]⟩
    · exact absurd hx (Set.notMem_empty x)
  | algebraMap r => exact ⟨Polynomial.C r, by rw [Polynomial.coe_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by rw [Polynomial.coe_add, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, by rw [Polynomial.coe_mul, map_mul]⟩

/-- A relation with coefficients in `Ω[t]` fixed by `σ` stays a relation after applying `σ`
coefficientwise to the power series. -/
theorem pg_eval_galois {Ω ι : Type*} [Field Ω] (Q : MvPolynomial ι (LaurentSeries Ω))
    (p : (ι →₀ ℕ) → Polynomial Ω)
    (hp : ∀ m, Q.coeff m = HahnSeries.ofPowerSeries ℤ Ω (p m : PowerSeries Ω))
    (v : ι → PowerSeries Ω)
    (h : MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ Ω (v i)) Q = 0)
    (σ : Ω →+* Ω) (hσ : ∀ m ∈ Q.support, ∀ n, σ ((p m).coeff n) = (p m).coeff n) :
    MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map σ (v i))) Q = 0 := by
  classical
  let Qp : MvPolynomial ι (PowerSeries Ω) :=
    ∑ m ∈ Q.support, MvPolynomial.monomial m (p m : PowerSeries Ω)
  have hQ : MvPolynomial.map (HahnSeries.ofPowerSeries ℤ Ω) Qp = Q := by
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [MvPolynomial.coeff_map]
    simp only [Qp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rw [hp]
    · rw [map_zero]
      exact (MvPolynomial.notMem_support_iff.1 hm).symm
  have hev : ∀ w : ι → PowerSeries Ω,
      MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ Ω (w i)) Q =
        HahnSeries.ofPowerSeries ℤ Ω (MvPolynomial.eval w Qp) := by
    intro w
    rw [← hQ, MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ Ω) (RingHom.id _) w Qp
    rw [RingHom.comp_id] at this
    exact this.symm
  have h1 : MvPolynomial.eval v Qp = 0 :=
    HahnSeries.ofPowerSeries_injective (by rw [← hev, h, map_zero])
  have hfix : MvPolynomial.map (PowerSeries.map σ) Qp = Qp := by
    simp only [Qp, map_sum, MvPolynomial.map_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hσ m hm]
  have h2 : MvPolynomial.eval (fun i => PowerSeries.map σ (v i)) Qp = 0 := by
    rw [← hfix, MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left (PowerSeries.map σ) (RingHom.id _) v Qp
    rw [RingHom.comp_id] at this
    rw [show (fun i => PowerSeries.map σ (v i)) = (PowerSeries.map σ) ∘ v from rfl, ← this]
    change PowerSeries.map σ (MvPolynomial.eval v Qp) = 0
    rw [h1, map_zero]
  rw [hev, h2, map_zero]

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]

theorem pg_tateComb_rhoG (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j : Fin ψ.r) :
    tateComb ψ ω (fun i => rhoG ψ ω σ i j) = fun b => σ (ω j b) := by
  obtain ⟨α, hα⟩ := tate_repr ψ hs ω hω hωb _ (tateTower_galois ψ _ (hω j) σ)
  have h := tateCoord_eq ψ ω hω hωb hα
  have : (fun i => rhoG ψ ω σ i j) = α := h
  rw [this, hα]

/-- `σ (∑_j c_j ω_j) = ∑_j (ρ(σ) c)_j ω_j`. -/
theorem pg_galois_tower (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (c : Fin ψ.r → PowerSeries Fq) :
    (fun b => σ (tateComb ψ ω c b)) = tateComb ψ ω ((Matrix.of (rhoG ψ ω σ)).mulVec c) := by
  rw [tateComb_galois]
  simp_rw [← pg_tateComb_rhoG ψ hs ω hω hωb σ, actPS_tateComb ψ ω hω]
  rw [tateComb_finset_sum]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The index `(k, j', a)` of the column entries, in the format of `idpN` (one module). -/
abbrev YI (ψ : DrinfeldData Fq K₀) (d l : ℕ) : Type :=
  CIdx (fun _ : Fin 1 => ψ) (fun _ => d) × Fin l

/-- Entries of `G · J(C)`: `∑_{i, a'' ≤ a} G_{j i a''} 𝒟^{[a - a'']} C_{k i}`. -/
def innerPt (ψ : DrinfeldData Fq K₀) {d : ℕ} (C : Fin d → Fin ψ.r → PowerSeries Fq) (l : ℕ)
    (G : Fin ψ.r × Fin ψ.r × Fin l → LaurentSeries Fq) : YI ψ d l → LaurentSeries Fq :=
  fun i => ∑ i0 : Fin ψ.r, ∑ a'' : Fin l, if a''.1 ≤ i.2.1 then
    G (i.1.2.2, i0, a'') * HahnSeries.ofPowerSeries ℤ Fq (hasse (i.2.1 - a''.1) (C i.1.2.1 i0))
    else 0

/-- `innerPt` as linear polynomials in `G` over `M`. -/
def innerPoly (ψ : DrinfeldData Fq K₀) {d : ℕ} (C : Fin d → Fin ψ.r → PowerSeries Fq) (l : ℕ) :
    YI ψ d l → MvPolynomial (Fin ψ.r × Fin ψ.r × Fin l) (LaurentSeries (AlgebraicClosure K₀)) :=
  fun i => ∑ i0 : Fin ψ.r, ∑ a'' : Fin l, if a''.1 ≤ i.2.1 then
    MvPolynomial.X (i.1.2.2, i0, a'') * MvPolynomial.C (ktEmb K₀
      (HahnSeries.ofPowerSeries ℤ Fq (hasse (i.2.1 - a''.1) (C i.1.2.1 i0)))) else 0

theorem eval_innerPoly (ψ : DrinfeldData Fq K₀) {d : ℕ} (C : Fin d → Fin ψ.r → PowerSeries Fq)
    (l : ℕ) (G : Fin ψ.r × Fin ψ.r × Fin l → LaurentSeries Fq) (i : YI ψ d l) :
    MvPolynomial.eval (ktEmb K₀ ∘ G) (innerPoly ψ C l i) = ktEmb K₀ (innerPt ψ C l G i) := by
  simp only [innerPoly, innerPt, map_sum]
  refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun a'' _ => ?_
  split_ifs <;> simp

theorem innerPt_eq (ψ : DrinfeldData Fq K₀) {d : ℕ} (C : Fin d → Fin ψ.r → PowerSeries Fq)
    (l : ℕ) (G : Fin ψ.r × Fin ψ.r × Fin l → LaurentSeries Fq)
    (P : Fin ψ.r → Fin ψ.r → PowerSeries (LaurentSeries Fq))
    (hG : ∀ j i0 (a : Fin l), G (j, i0, a) = PowerSeries.coeff a.1 (P j i0)) (i : YI ψ d l) :
    innerPt ψ C l G i = PowerSeries.coeff i.2.1 (∑ i0, P i.1.2.2 i0 * Jt (C i.1.2.1 i0)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [coeff_mul_fin l i.2.1 i.2.2]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  split_ifs <;> simp [hG, coeff_Jt]

/-- **The Galois identity for the columns** (`σ J(Y) = J(U) J(ρ(σ)) J(C)`, entrywise). -/
theorem pg_galois_col (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀) (C : Fin d → Fin ψ.r → PowerSeries Fq)
    (hC : ∀ k, tateComb ψ ω (C k) = y k) (l : ℕ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (i : YI ψ d l) :
    ∑ i', idpN (fun _ : Fin 1 => ψ) (fun _ => ω) (fun _ => d) l i i' *
        ktEmb K₀ (innerPt ψ C l (galPtG l (Matrix.of (rhoG ψ ω σ))) i') =
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (σ : AlgebraicClosure K₀ →+* _)
        (hasse i.2.1 (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (y i.1.2.1)))) := by
  obtain ⟨⟨lam, k, j'⟩, a⟩ := i
  set ρ := Matrix.of (rhoG ψ ω σ)
  rw [idpN_mulVec]
  have hin : ∀ (j'' : Fin ψ.r) (a' : Fin l), innerPt ψ C l (galPtG l ρ) (⟨lam, k, j''⟩, a') =
      HahnSeries.ofPowerSeries ℤ Fq (hasse a'.1 ((ρ.mulVec (C k)) j'')) := by
    intro j'' a'
    rw [innerPt_eq ψ C l _ (fun j i0 => Jt (ρ j i0)) (fun _ _ _ => rfl)]
    simp only [← Jt_mul, ← Jt_sum, coeff_Jt]
    rfl
  simp only [hin]
  rw [← hasse_map, ← twistSer_galois]
  rw [← hC k, pg_galois_tower ψ hs ω hω hωb σ, rtg_hasse_twist_comb ψ hs ω hω, map_sum]
  refine Finset.sum_congr rfl fun j'' _ => ?_
  rw [rtg_sum_filter l a.1 a.2 (fun a' => HahnSeries.ofPowerSeries ℤ _ (hasse (a.1 - a')
      (twistSer (Fintype.card Fq) (j'.1 + 1) (ω j''))) *
      ktEmb K₀ (HahnSeries.ofPowerSeries ℤ Fq (hasse a' ((ρ.mulVec (C k)) j'')))), map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [rtg_ktEmb_ofPS, map_mul, mul_comm]

end Galois

section Core

set_option synthInstance.maxHeartbeats 400000 in
/-- Independence over `Ω(t)(∅)` gives independence over `Ω(t)`. -/
theorem pg_restrict {Ω ι : Type*} [Field Ω] (x : ι → LaurentSeries Ω)
    (h : AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc Ω) (∅ : Set (LaurentSeries Ω))) x) :
    AlgebraicIndependent (RatFunc Ω) x :=
  h.restrictScalars (algebraMap (RatFunc Ω)
    (IntermediateField.adjoin (RatFunc Ω) (∅ : Set (LaurentSeries Ω)))).injective

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- `1 + ∑_n c_n B_n` commutes with the endomorphism matrices. -/
theorem pg_comm_comb (ψ : DrinfeldData Fq K₀) (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀) {N : ℕ}
    (B : Fin N → Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries Fq))
    (hB : ∀ n, ∀ M ∈ pgEndMats ψ ω, M * B n = B n * M) (c : Fin N → PowerSeries Fq) :
    ∀ M ∈ pgEndMats ψ ω, M * (1 + ∑ n, c n • B n) = (1 + ∑ n, c n • B n) * M := by
  intro M hM
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hB n M hM]

/-- `1 + ∑_n c_n B_n ≡ 1 mod t^b` when all `c_n ∈ t^b O`. -/
theorem pg_cong_comb {r N : ℕ} (b : ℕ) (B : Fin N → Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (c : Fin N → PowerSeries Fq) (hc : ∀ n, ∀ m < b, PowerSeries.coeff m (c n) = 0) :
    ∀ j' j, ∀ m < b, PowerSeries.coeff m
      ((1 + ∑ n, c n • B n) j' j - if j' = j then 1 else 0) = 0 := by
  intro j' j m hm
  rw [Matrix.add_apply, Matrix.one_apply, add_sub_cancel_left, Matrix.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [hc n x.1 (by omega), zero_mul]

/-- **Core, all lengths equal to `l`.** -/
theorem pg_core_full (hP : H_Pink.{w} Fq) (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀) (C : Fin d → Fin ψ.r → PowerSeries Fq)
    (hC : ∀ k, tateComb ψ ω (C k) = y k)
    (hind : ∀ (m : ℕ) (e : Fin d → Fin m → ℕ → K₀) (f : Fin d → Fin m → PowerSeries Fq),
      (∀ k i, IsMorphG ψ ψ (e k i)) →
      ∑ k, ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) (y k)) = 0 →
      ∀ k, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) z) = 0)
    (l : ℕ) :
    AlgebraicIndependent (RatFunc (AlgebraicClosure K₀))
      (fun i : YI ψ d l => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
        (hasse i.2.1 (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (y i.1.2.1)))) := by
  classical
  by_contra hdep
  have hdep' : ¬ AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc (AlgebraicClosure K₀))
        (∅ : Set (LaurentSeries (AlgebraicClosure K₀))))
      (fun i : YI ψ d l => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
        (hasse i.2.1 (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (y i.1.2.1)))) :=
    fun h => hdep (pg_restrict _ h)
  obtain ⟨Q, hQ0, hQc, hQe⟩ := rtgr_clear _ _ hdep'
  choose pm hpm using fun m => pg_adjoin_poly (hQc m)
  let S0 : Finset (AlgebraicClosure K₀) :=
    Q.support.biUnion fun m => (pm m).support.image (pm m).coeff
  let K₁ := IntermediateField.adjoin K₀ (S0 : Set (AlgebraicClosure K₀))
  have hK : FiniteDimensional K₀ K₁ := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hfix : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) →
      ∀ m ∈ Q.support, ∀ n, σ ((pm m).coeff n) = (pm m).coeff n := by
    intro σ hσ m hm n
    by_cases hn : n ∈ (pm m).support
    · exact hσ _ (IntermediateField.subset_adjoin K₀ _ (Finset.mem_coe.2
        (Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image_of_mem _ hn⟩)))
    · rw [Polynomial.notMem_support_iff.1 hn, map_zero]
  let IP := idpN (fun _ : Fin 1 => ψ) (fun _ => ω) (fun _ => d) l
  let Ψ : MvPolynomial (Fin ψ.r × Fin ψ.r × Fin l) (LaurentSeries (AlgebraicClosure K₀)) :=
    MvPolynomial.bind₁ (fun i => ∑ i', MvPolynomial.C (IP i i') * innerPoly ψ C l i') Q
  have hΨev : ∀ G, MvPolynomial.eval (ktEmb K₀ ∘ G) Ψ =
      MvPolynomial.eval (fun i => ∑ i', IP i i' * ktEmb K₀ (innerPt ψ C l G i')) Q := by
    intro G
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval _ Q = _
    refine congrArg (fun f => MvPolynomial.eval f Q) (funext fun i => ?_)
    simp only [map_sum, map_mul, MvPolynomial.coe_eval₂Hom]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [MvPolynomial.eval₂_C, RingHom.id_apply]
    congr 1
    exact eval_innerPoly ψ C l G i'
  have hgal : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) →
      MvPolynomial.eval (ktEmb K₀ ∘ galPtG l (Matrix.of (rhoG ψ ω σ))) Ψ = 0 := by
    intro σ hσ
    have hfun : (fun i => ∑ i', IP i i' *
        ktEmb K₀ (innerPt ψ C l (galPtG l (Matrix.of (rhoG ψ ω σ))) i')) =
        fun i : YI ψ d l => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀)
            (hasse i.2.1 (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (y i.1.2.1)))) :=
      funext fun i => pg_galois_col ψ hs ω hω hωb y C hC l σ i
    rw [hΨev, hfun]
    exact pg_eval_galois Q pm hpm (fun i : YI ψ d l =>
      hasse i.2.1 (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (y i.1.2.1))) hQe _ (hfix σ hσ)
  obtain ⟨b, hb⟩ := pg_rhoG_open hP hfg ψ hs hHom ω hω hωb K₁
  obtain ⟨N, B, hB, hspan⟩ := pg_cent_span ψ hs ω hω hωb y C hC hind
  have hT : ∀ Z, MvPolynomial.eval (ktEmb K₀ ∘ tPt l B Z) Ψ = 0 := fun Z =>
    zariski_extend (ktEmb K₀)
      {s | ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) ∧
        s = galPtG l (Matrix.of (rhoG ψ ω σ))}
      (Set.range (tPt l B)) (fun Φ hΦ p hp => by
        obtain ⟨Z', rfl⟩ := hp
        refine pg_density l b B Φ (fun c hc => ?_) Z'
        obtain ⟨σ, hσ, hρ⟩ := hb _ (pg_comm_comb ψ ω B hB c) (pg_cong_comb b B c hc)
        exact hΦ _ ⟨σ, hσ, by rw [hρ]⟩) Ψ
      (by rintro s ⟨σ, hσ, rfl⟩; exact hgal σ hσ) _ ⟨Z, rfl⟩
  have hall : ∀ W : YI ψ d l → LaurentSeries Fq,
      MvPolynomial.eval (fun i => ∑ i', IP i i' * ktEmb K₀ (W i')) Q = 0 := by
    intro W
    let V : Fin d × Fin ψ.r → PowerSeries (LaurentSeries Fq) := fun kj =>
      PowerSeries.mk (fun a => if h : a < l then W (⟨0, kj.1, kj.2⟩, ⟨a, h⟩) else 0) -
        Jt (C kj.1 kj.2)
    obtain ⟨Z, hZ⟩ := pg_lift (κ := Fin d × Fin ψ.r)
      (fun n kj => Jt ((B n).mulVec (C kj.1) kj.2)) (fun w => by
        obtain ⟨u, hu⟩ := hspan (fun k j => w (k, j))
        exact ⟨u, fun kj => by rw [hu]; simp [constantCoeff_Jt]⟩) V
    have hin : innerPt ψ C l (tPt l B Z) = W := by
      funext i
      obtain ⟨⟨lam, k, j⟩, a⟩ := i
      obtain rfl : lam = 0 := Subsingleton.elim _ _
      rw [innerPt_eq ψ C l _ (fun j i0 => (if j = i0 then 1 else 0) + ∑ n, Z n * Jt (B n j i0))
        (fun _ _ _ => rfl)]
      have hsum : ∑ i0, ((if j = i0 then (1 : PowerSeries (LaurentSeries Fq)) else 0) +
          ∑ n, Z n * Jt (B n j i0)) * Jt (C k i0) =
          Jt (C k j) + ∑ n, Z n * Jt ((B n).mulVec (C k) j) := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [Matrix.mulVec, dotProduct, Jt_sum, Jt_mul, Finset.mul_sum, mul_assoc]
      have hZk := hZ (k, j)
      simp only at hZk
      rw [hsum, ← hZk]
      simp [V, PowerSeries.coeff_mk, a.2]
    rw [← hin, ← hΨev]
    exact hT Z
  have hdet := idpN_det_ne_zero (fun _ : Fin 1 => ψ) (fun _ => hs) (fun _ => ω) (fun _ => hω)
    (fun _ => hωb) (fun _ => d) l
  have hne := affine_subst_ne_zero Q hQ0 0 IP (isUnit_iff_ne_zero.2 hdet)
  have := idp_infinite_kt (Fq := Fq)
  refine hne (eq_zero_of_eval_range (ktEmb (Fq := Fq) K₀) _ fun W => ?_)
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval _ Q = 0
  refine (congrArg (fun f => MvPolynomial.eval f Q) (funext fun i => ?_)).trans (hall W)
  simp only [map_add, map_sum, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, RingHom.id_apply, Pi.zero_apply, map_zero, zero_add, Function.comp]

end Core

section Main

/-- **PE-S3b1-G (L). Galois core of the period assertion** (statement of
`SingleAux.period_galois_core`). -/
theorem period_galois_core_proof (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀] (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀)
    (hy : ∀ k, y k ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hind : ∀ (m : ℕ) (e : Fin d → Fin m → ℕ → K₀) (f : Fin d → Fin m → PowerSeries Fq),
      (∀ k i, IsMorphG ψ ψ (e k i)) →
      ∑ k, ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) (y k)) = 0 →
      ∀ k, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) z) = 0)
    (len : Fin d → ℕ) :
    AlgebraicIndependent (RatFunc (AlgebraicClosure K₀))
      (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSeq (Fintype.card Fq) (len p.1) ψ.r (y p.1) p.2) :
          LaurentSeries (AlgebraicClosure K₀))) := by
  classical
  obtain ⟨ω, hω, hωb⟩ := exists_tateBasis ψ hs
  choose C hC using fun k => tate_repr ψ hs ω hω hωb (y k) (hy k)
  let l := Finset.univ.sup len
  have hlen : ∀ k, len k ≤ l := fun k => Finset.le_sup (f := len) (Finset.mem_univ k)
  have hfull := pg_core_full hP hfg ψ hs hHom ω hω hωb y C hC hind l
  let ι : (Σ k : Fin d, Fin (len k) × Fin ψ.r) → YI ψ d l := fun p =>
    (⟨0, p.1, p.2.2⟩, ⟨p.2.1.1, lt_of_lt_of_le p.2.1.2 (hlen p.1)⟩)
  have hinj : Function.Injective ι := by
    rintro ⟨k, a, j⟩ ⟨k', a', j'⟩ h
    have hk : k = k' := congrArg (fun z : YI ψ d l => z.1.2.1) h
    subst hk
    have hj : j = j' := congrArg (fun z : YI ψ d l => z.1.2.2) h
    have ha : a.1 = a'.1 := congrArg (fun z : YI ψ d l => z.2.1) h
    subst hj
    obtain rfl := Fin.ext ha
    rfl
  convert hfull.comp ι hinj using 1
  funext p
  obtain ⟨k, a, j⟩ := p
  simp only [Function.comp, ι]
  congr 1
  ext b
  simp [colSeq, hasse, twistSer, PowerSeries.coeff_mk]

end Main

end

end PeriodGalois

end DenisAxSchanuel

