module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C wave 3: `p`-polynomials vanishing on a stable additive subgroup

Preprint `main.tex`, §`sec:galois`, proof of Proposition `translate`, last paragraph: "The space of
additive polynomials of degree at most `deg P` vanishing on `U` is stable under `H` by conjugation.
Choose a nonzero simple submodule. Its projections onto the additive polynomials of at least two
classes must be nonzero, since `U` projects onto each class. Both projections are then injective."

This file contains the generic linear algebra of that paragraph, independent of Drinfeld modules
(it is imported by `PhaseCZariski.lean`, where the Drinfeld-specific inputs are stated):

* `pEval p a u = ∑_i ∑_{e ≤ E} a_{i,e} u_i^{p^e}`, the `p`-polynomial with coefficient vector `a`,
  and `pPoly p a`, the same as an `MvPolynomial`;
* `pPoly_eq_zero_iff`, `eq_zero_of_pEval_eq_zero`: coefficients of a `p`-polynomial are unique;
* `twistAct p M a`: the coefficients of `u ↦ pEval p a (M u)` (`pEval_mulVec`), i.e. the action
  `a_e ↦ (M^{(p^e)})^T a_e` by Frobenius twists of the dual;
* `pAnn p E U`: the space of coefficient vectors of `p`-polynomials vanishing on `U`;
* `exists_simple`: a nonzero finite-dimensional stable subspace contains a simple one;
* `pAnn_eq_bot_of_classes` (the assembly): if the matrices of `G` are block diagonal for a class
  map, `U` is `G`-stable, no nonzero `p`-polynomial in one class vanishes on `U` and no simple
  stable subspace projects injectively onto two different classes, then `pAnn p E U = ⊥`.
-/

namespace DenisAxSchanuel

namespace PPoly

open MvPolynomial

variable {Ω κ : Type*} [Field Ω]

/-- The `p`-polynomial `∑_i ∑_{e ≤ E} a_{i,e} u_i^{p^e}`, evaluated. -/
def pEval (p : ℕ) {E : ℕ} (a : κ → Fin (E + 1) → Ω) [Fintype κ] (u : κ → Ω) : Ω :=
  ∑ i, ∑ e : Fin (E + 1), a i e * u i ^ (p ^ e.1)

/-- The `p`-polynomial `∑_i ∑_{e ≤ E} a_{i,e} X_i^{p^e}`. -/
noncomputable def pPoly (p : ℕ) {E : ℕ} [Fintype κ] (a : κ → Fin (E + 1) → Ω) :
    MvPolynomial κ Ω :=
  ∑ i, ∑ e : Fin (E + 1), C (a i e) * X i ^ (p ^ e.1)

variable [Fintype κ]

theorem eval_pPoly (p : ℕ) {E : ℕ} (a : κ → Fin (E + 1) → Ω) (u : κ → Ω) :
    eval u (pPoly p a) = pEval p a u := by
  simp [pPoly, pEval]

/-- **(S) Coefficients of a `p`-polynomial are unique** (distinct monomials `X_i^{p^e}`). -/
theorem pPoly_eq_zero_iff {p : ℕ} (hp : 1 < p) {E : ℕ} (a : κ → Fin (E + 1) → Ω) :
    pPoly p a = 0 ↔ a = 0 := by
  classical
  constructor
  · intro h
    funext i e
    have hc := congrArg (fun P : MvPolynomial κ Ω => P.coeff (Finsupp.single i (p ^ e.1))) h
    have key : ∀ (i' : κ) (e' : Fin (E + 1)),
        Finsupp.single i' (p ^ e'.1) = Finsupp.single i (p ^ e.1) ↔ i' = i ∧ e' = e := by
      intro i' e'
      constructor
      · intro hs
        rcases (Finsupp.single_eq_single_iff _ _ _ _).1 hs with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact ⟨h1, Fin.ext (Nat.pow_right_injective hp h2)⟩
        · exact absurd h1 (pow_ne_zero _ (by omega))
      · rintro ⟨rfl, rfl⟩
        rfl
    simp only [pPoly, coeff_sum, C_mul_X_pow_eq_monomial, coeff_monomial, key] at hc
    simpa [ite_and, Finset.sum_ite_eq'] using hc
  · rintro rfl
    simp [pPoly]

/-- Over an infinite field a `p`-polynomial vanishing everywhere has zero coefficients. -/
theorem eq_zero_of_pEval_eq_zero [Infinite Ω] {p : ℕ} (hp : 1 < p) {E : ℕ}
    (a : κ → Fin (E + 1) → Ω) (h : ∀ u, pEval p a u = 0) : a = 0 := by
  refine (pPoly_eq_zero_iff hp a).1 (MvPolynomial.funext fun u => ?_)
  rw [eval_pPoly, h, map_zero]

/-- The action of a matrix on coefficient vectors: `(M · a)_{j,e} = ∑_i a_{i,e} M_{ij}^{p^e}`. -/
def twistAct (p : ℕ) {E : ℕ} (M : κ → κ → Ω) (a : κ → Fin (E + 1) → Ω) : κ → Fin (E + 1) → Ω :=
  fun j e => ∑ i, a i e * M i j ^ (p ^ e.1)

/-- `twistAct` as a linear map. -/
def twistActₗ (p : ℕ) (E : ℕ) (M : κ → κ → Ω) :
    (κ → Fin (E + 1) → Ω) →ₗ[Ω] (κ → Fin (E + 1) → Ω) where
  toFun := twistAct p M
  map_add' a b := by
    funext j e
    simp [twistAct, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j e
    simp [twistAct, Finset.mul_sum, mul_assoc]

/-- **(S) Linear substitution in a `p`-polynomial** (Frobenius is additive in characteristic `p`). -/
theorem pEval_mulVec (p : ℕ) [Fact p.Prime] [CharP Ω p] {E : ℕ} (M : κ → κ → Ω)
    (a : κ → Fin (E + 1) → Ω) (u : κ → Ω) :
    pEval p a (fun i => ∑ j, M i j * u j) = pEval p (twistAct p M a) u := by
  simp only [pEval, twistAct, sum_pow_char_pow, mul_pow, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The coefficient vectors of the `p`-polynomials of `p`-degree `≤ E` vanishing on `U`. -/
def pAnn (p E : ℕ) (U : Set (κ → Ω)) : Submodule Ω (κ → Fin (E + 1) → Ω) where
  carrier := {a | ∀ u ∈ U, pEval p a u = 0}
  add_mem' {a b} ha hb u hu := by
    have h1 := ha u hu
    have h2 := hb u hu
    simp only [pEval, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  zero_mem' u _ := by simp [pEval]
  smul_mem' c a ha u hu := by
    have h1 := ha u hu
    simp only [pEval, Pi.smul_apply, smul_eq_mul, mul_assoc] at h1 ⊢
    simp_rw [← Finset.mul_sum]
    rw [h1, mul_zero]

/-- A subspace stable under the `twistAct` of every matrix of `G`. -/
def IsStable (p : ℕ) {E : ℕ} (G : Set (κ → κ → Ω)) (S : Submodule Ω (κ → Fin (E + 1) → Ω)) :
    Prop :=
  ∀ M ∈ G, ∀ a ∈ S, twistAct p M a ∈ S

/-- A simple stable subspace: nonzero, and every stable subspace of it is `⊥` or itself. -/
def IsSimpleStable (p : ℕ) {E : ℕ} (G : Set (κ → κ → Ω))
    (S : Submodule Ω (κ → Fin (E + 1) → Ω)) : Prop :=
  S ≠ ⊥ ∧ IsStable p G S ∧ ∀ T ≤ S, IsStable p G T → T = ⊥ ∨ T = S

/-- **(S) `pAnn` is stable** under every matrix preserving `U`. -/
theorem pAnn_stable (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : ℕ) (U : Set (κ → Ω))
    (G : Set (κ → κ → Ω)) (hUG : ∀ M ∈ G, ∀ u ∈ U, (fun i => ∑ j, M i j * u j) ∈ U) :
    IsStable p G (pAnn p E U) := by
  intro M hM a ha u hu
  rw [← pEval_mulVec]
  exact ha _ (hUG M hM u hu)

/-- **(S-M) Simple stable subspaces exist** in every nonzero stable subspace (finite dimension). -/
theorem exists_simple (p : ℕ) {E : ℕ} (G : Set (κ → κ → Ω))
    (S : Submodule Ω (κ → Fin (E + 1) → Ω)) (hS : IsStable p G S) (hS0 : S ≠ ⊥) :
    ∃ T ≤ S, IsSimpleStable p G T := by
  classical
  have hex : ∃ n, ∃ T ≤ S, T ≠ ⊥ ∧ IsStable p G T ∧ Module.finrank Ω T = n :=
    ⟨_, S, le_rfl, hS0, hS, rfl⟩
  obtain ⟨T, hTS, hT0, hT, hTn⟩ := Nat.find_spec hex
  refine ⟨T, hTS, hT0, hT, fun T' hT'T hT' => ?_⟩
  by_cases h0 : T' = ⊥
  · exact Or.inl h0
  refine Or.inr (Submodule.eq_of_le_of_finrank_le hT'T ?_)
  rw [hTn]
  exact Nat.find_min' hex ⟨T', hT'T.trans hTS, h0, hT', rfl⟩

/-- Projection of coefficient vectors onto the class `c`. -/
def clsProj {ι : Type*} [DecidableEq ι] (cls : κ → ι) (c : ι) {E : ℕ} (a : κ → Fin (E + 1) → Ω) :
    κ → Fin (E + 1) → Ω :=
  fun i e => if cls i = c then a i e else 0

/-- `clsProj` as a linear map. -/
def clsProjₗ {ι : Type*} [DecidableEq ι] (cls : κ → ι) (c : ι) (E : ℕ) :
    (κ → Fin (E + 1) → Ω) →ₗ[Ω] (κ → Fin (E + 1) → Ω) where
  toFun := clsProj cls c
  map_add' a b := by
    funext i e
    simp only [clsProj, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r a := by
    funext i e
    simp only [clsProj, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- **(S) The class projections commute with block diagonal matrices.** -/
theorem twistAct_clsProj (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (cls : κ → ι) (c : ι) {E : ℕ}
    (M : κ → κ → Ω) (hM : ∀ i j, cls i ≠ cls j → M i j = 0) (a : κ → Fin (E + 1) → Ω) :
    clsProj cls c (twistAct p M a) = twistAct p M (clsProj cls c a) := by
  have hp := (Fact.out : p.Prime).pos
  funext j e
  simp only [clsProj, twistAct]
  by_cases hj : cls j = c
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : cls i = c
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte, hM i j (by rw [hj]; exact hi), zero_pow (pow_ne_zero _ hp.ne'),
        mul_zero]
  · simp only [hj, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hi : cls i = c
    · simp only [hi, ↓reduceIte, hM i j (by rw [hi]; exact Ne.symm hj),
        zero_pow (pow_ne_zero _ hp.ne'), mul_zero]
    · simp only [hi, ↓reduceIte, zero_mul]

/-- The twisted dual action of a matrix on one block of coefficients (one class, one copy, one
exponent `e`): `(M · c)_y = ∑_x c_x M_{xy}^{p^e}`. -/
def twB (p e : ℕ) {X : Type*} [Fintype X] (M : X → X → Ω) : (X → Ω) →ₗ[Ω] (X → Ω) where
  toFun c := fun y => ∑ x, c x * M x y ^ (p ^ e)
  map_add' c d := by
    funext y
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext y
    simp [Finset.mul_sum, mul_assoc]

/-- An equivariant map that is nonzero on a simple stable subspace is injective on it. -/
theorem injective_of_equivariant (p : ℕ) {E : ℕ} (G : Set (κ → κ → Ω))
    (S : Submodule Ω (κ → Fin (E + 1) → Ω)) (hS : IsSimpleStable p G S)
    {W : Type*} [AddCommGroup W] [Module Ω W] (B : (κ → κ → Ω) → W →ₗ[Ω] W)
    (ρ : (κ → Fin (E + 1) → Ω) →ₗ[Ω] W) (hρ : ∀ M ∈ G, ∀ a, ρ (twistAct p M a) = B M (ρ a))
    (hn : ∃ a ∈ S, ρ a ≠ 0) : Function.Injective (ρ.domRestrict S) := by
  obtain ⟨-, hSst, hSmin⟩ := hS
  obtain ⟨a, haS, ha⟩ := hn
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  let K := S ⊓ LinearMap.ker ρ
  have hK : IsStable p G K := fun M hM b hb =>
    ⟨hSst M hM b hb.1, by
      show ρ (twistAct p M b) = 0
      rw [hρ M hM, show ρ b = 0 from hb.2, map_zero]⟩
  rcases hSmin K inf_le_left hK with hK0 | hKS
  · intro x hx
    have : (x : κ → Fin (E + 1) → Ω) ∈ K := ⟨x.2, hx⟩
    rw [hK0] at this
    exact Subtype.ext this
  · exfalso
    have : a ∈ K := hKS ▸ haS
    exact ha this.2

/-- **(S-M) Transfer of a simple stable subspace along two equivariant maps**: if `S` is simple
and `ρ₁, ρ₂` are equivariant and nonzero on `S`, then `ρ₁(S)` is simple and embeds equivariantly
into the target of `ρ₂`. -/
theorem simple_transfer (p : ℕ) {E : ℕ} (G : Set (κ → κ → Ω))
    (S : Submodule Ω (κ → Fin (E + 1) → Ω)) (hS : IsSimpleStable p G S)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module Ω W₁] [AddCommGroup W₂] [Module Ω W₂]
    (B₁ : (κ → κ → Ω) → W₁ →ₗ[Ω] W₁) (B₂ : (κ → κ → Ω) → W₂ →ₗ[Ω] W₂)
    (ρ₁ : (κ → Fin (E + 1) → Ω) →ₗ[Ω] W₁) (ρ₂ : (κ → Fin (E + 1) → Ω) →ₗ[Ω] W₂)
    (h₁ : ∀ M ∈ G, ∀ a, ρ₁ (twistAct p M a) = B₁ M (ρ₁ a))
    (h₂ : ∀ M ∈ G, ∀ a, ρ₂ (twistAct p M a) = B₂ M (ρ₂ a))
    (hn₁ : ∃ a ∈ S, ρ₁ a ≠ 0) (hn₂ : ∃ a ∈ S, ρ₂ a ≠ 0) :
    ∃ T : Submodule Ω W₁, T ≠ ⊥ ∧ ∃ hT : (∀ M ∈ G, ∀ w ∈ T, B₁ M w ∈ T),
      (∀ T' ≤ T, (∀ M ∈ G, ∀ w ∈ T', B₁ M w ∈ T') → T' = ⊥ ∨ T' = T) ∧
      ∃ f : T →ₗ[Ω] W₂, Function.Injective f ∧
        ∀ M (hM : M ∈ G) w (hw : w ∈ T), f ⟨B₁ M w, hT M hM w hw⟩ = B₂ M (f ⟨w, hw⟩) := by
  obtain ⟨hS0, hSst, hSmin⟩ := hS
  have hi₁ := injective_of_equivariant p G S ⟨hS0, hSst, hSmin⟩ B₁ ρ₁ h₁ hn₁
  have hi₂ := injective_of_equivariant p G S ⟨hS0, hSst, hSmin⟩ B₂ ρ₂ h₂ hn₂
  let e := LinearEquiv.ofInjective _ hi₁
  let T := LinearMap.range (ρ₁.domRestrict S)
  have hmemT : ∀ w, w ∈ T ↔ ∃ a ∈ S, ρ₁ a = w := fun w =>
    ⟨fun ⟨a, ha⟩ => ⟨a, a.2, ha⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  have hTst : ∀ M ∈ G, ∀ w ∈ T, B₁ M w ∈ T := by
    intro M hM w hw
    obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
    exact (hmemT _).2 ⟨_, hSst M hM a ha, h₁ M hM a⟩
  let f : T →ₗ[Ω] W₂ := (ρ₂.domRestrict S).comp e.symm.toLinearMap
  have hf : ∀ a (ha : a ∈ S) (hw : ρ₁ a ∈ T), f ⟨ρ₁ a, hw⟩ = ρ₂ a := by
    intro a ha hw
    have : e.symm ⟨ρ₁ a, hw⟩ = ⟨a, ha⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show ρ₂.domRestrict S (e.symm ⟨ρ₁ a, hw⟩) = ρ₂ a
    rw [this]
    rfl
  refine ⟨T, ?_, hTst, ?_, f, ?_, ?_⟩
  · obtain ⟨a, ha, ha0⟩ := hn₁
    intro hT
    have : ρ₁ a ∈ T := (hmemT _).2 ⟨a, ha, rfl⟩
    rw [hT] at this
    exact ha0 this
  · intro T' hT'T hT'
    let S' := S ⊓ T'.comap ρ₁
    have hS' : IsStable p G S' := fun M hM b hb =>
      ⟨hSst M hM b hb.1, by
        show ρ₁ (twistAct p M b) ∈ T'
        rw [h₁ M hM]
        exact hT' M hM _ hb.2⟩
    rcases hSmin S' inf_le_left hS' with h0 | hSS
    · left
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨a, ha, rfl⟩ := (hmemT w).1 (hT'T hw)
      have : a ∈ S' := ⟨ha, hw⟩
      rw [h0] at this
      rw [(Submodule.mem_bot Ω).1 this, map_zero]
      exact (⊥ : Submodule Ω W₁).zero_mem
    · right
      refine le_antisymm hT'T fun w hw => ?_
      obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
      have : a ∈ S' := hSS ▸ ha
      exact this.2
  · exact hi₂.comp e.symm.injective
  · intro M hM w hw
    obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
    have h1 : B₁ M (ρ₁ a) = ρ₁ (twistAct p M a) := (h₁ M hM a).symm
    have hw' : ρ₁ (twistAct p M a) ∈ T := h1 ▸ hTst M hM _ hw
    calc f ⟨B₁ M (ρ₁ a), hTst M hM _ hw⟩ = f ⟨ρ₁ (twistAct p M a), hw'⟩ := by
          congr 1
          exact Subtype.ext h1
      _ = ρ₂ (twistAct p M a) := hf _ (hSst M hM a ha) hw'
      _ = B₂ M (ρ₂ a) := h₂ M hM a
      _ = B₂ M (f ⟨ρ₁ a, hw⟩) := by rw [hf a ha hw]

/-! #### Filtration by powers of `ε` and transfer of simple subspaces (general modules) -/

/-- The level-`m` slice `c ↦ (c_{(x, m)})_x` of a Taylor coefficient vector. -/
def lvl {X : Type*} {l : ℕ} (m : Fin l) : (X × Fin l → Ω) →ₗ[Ω] (X → Ω) where
  toFun c := fun x => c (x, m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **(S) A nonzero subspace has a top level**: a level `m` above which all its vectors vanish,
on which some vector does not. -/
theorem exists_top_level {X : Type*} {l : ℕ} (T : Submodule Ω (X × Fin l → Ω)) (hT : T ≠ ⊥) :
    ∃ m : Fin l, (∀ c ∈ T, ∀ x (a : Fin l), m.1 < a.1 → c (x, a) = 0) ∧
      ∃ c ∈ T, lvl m c ≠ 0 := by
  classical
  obtain ⟨c, hcT, hc0⟩ := (Submodule.ne_bot_iff T).1 hT
  obtain ⟨⟨x, a⟩, hxa⟩ : ∃ y, c y ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (funext h)
  let F := Finset.univ.filter (fun a : Fin l => ∃ c ∈ T, ∃ x, c (x, a) ≠ 0)
  have hF : F.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcT, x, hxa⟩⟩
  obtain ⟨m, hmF, hmax⟩ := Finset.exists_max_image F (fun a : Fin l => a.1) hF
  obtain ⟨-, c', hc'T, x', hx'⟩ := Finset.mem_filter.1 hmF
  refine ⟨m, fun d hd y b hb => ?_, c', hc'T, fun h => hx' (congrFun h x')⟩
  by_contra hne
  have := hmax b (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, y, hne⟩)
  omega

/-- **(S) The top level slice is equivariant** for block lower triangular matrices with constant
diagonal blocks (the Taylor matrices `∑_a ε^a ρ^{[a]}` acting on duals). -/
theorem lvl_twB (p : ℕ) [Fact p.Prime] (e : ℕ) {X : Type*} [Fintype X] {l : ℕ}
    (B : X × Fin l → X × Fin l → Ω) (C : X → X → Ω)
    (hlow : ∀ x (a : Fin l) y (a' : Fin l), a.1 < a'.1 → B (x, a) (y, a') = 0)
    (hdiag : ∀ x y (a : Fin l), B (x, a) (y, a) = C x y) (m : Fin l) (c : X × Fin l → Ω)
    (hc : ∀ x (a : Fin l), m.1 < a.1 → c (x, a) = 0) :
    lvl m (twB p e B c) = twB p e C (lvl m c) := by
  have hp := (Fact.out : p.Prime).pos
  funext y
  simp only [lvl, twB, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single m, hdiag]
  · intro b _ hb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with h | h
    · rw [hlow x b y m h, zero_pow (pow_ne_zero _ hp.ne'), mul_zero]
    · rw [hc x b h, zero_mul]
  · simp

/-- An equivariant map nonzero on a simple subspace is injective on it (general modules). -/
theorem injective_of_equivariant_gen {W V : Type*} [AddCommGroup W] [Module Ω W] [AddCommGroup V]
    [Module Ω V] {ι : Type*} (I : Set ι) (A : ι → W →ₗ[Ω] W) (T : Submodule Ω W)
    (hTst : ∀ i ∈ I, ∀ w ∈ T, A i w ∈ T)
    (hTmin : ∀ T' ≤ T, (∀ i ∈ I, ∀ w ∈ T', A i w ∈ T') → T' = ⊥ ∨ T' = T)
    (B : ι → V →ₗ[Ω] V) (ρ : W →ₗ[Ω] V) (hρ : ∀ i ∈ I, ∀ w ∈ T, ρ (A i w) = B i (ρ w))
    (hn : ∃ w ∈ T, ρ w ≠ 0) : Function.Injective (ρ.domRestrict T) := by
  obtain ⟨a, haS, ha⟩ := hn
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  let K := T ⊓ LinearMap.ker ρ
  have hK : ∀ i ∈ I, ∀ w ∈ K, A i w ∈ K := fun i hi b hb =>
    ⟨hTst i hi b hb.1, by
      show ρ (A i b) = 0
      rw [hρ i hi b hb.1, show ρ b = 0 from hb.2, map_zero]⟩
  rcases hTmin K inf_le_left hK with hK0 | hKS
  · intro x hx
    have : (x : W) ∈ K := ⟨x.2, hx⟩
    rw [hK0] at this
    exact Subtype.ext this
  · exfalso
    have : a ∈ K := hKS ▸ haS
    exact ha this.2

/-- **(S-M) Transfer of a simple subspace along two maps equivariant on it** (general modules,
actions indexed by a set `I`). -/
theorem simple_transfer_gen {W W₁ W₂ : Type*} [AddCommGroup W] [Module Ω W] [AddCommGroup W₁]
    [Module Ω W₁] [AddCommGroup W₂] [Module Ω W₂] {ι : Type*} (I : Set ι)
    (A : ι → W →ₗ[Ω] W) (B₁ : ι → W₁ →ₗ[Ω] W₁) (B₂ : ι → W₂ →ₗ[Ω] W₂)
    (T : Submodule Ω W) (hTst : ∀ i ∈ I, ∀ w ∈ T, A i w ∈ T)
    (hTmin : ∀ T' ≤ T, (∀ i ∈ I, ∀ w ∈ T', A i w ∈ T') → T' = ⊥ ∨ T' = T)
    (ρ₁ : W →ₗ[Ω] W₁) (ρ₂ : W →ₗ[Ω] W₂)
    (h₁ : ∀ i ∈ I, ∀ w ∈ T, ρ₁ (A i w) = B₁ i (ρ₁ w))
    (h₂ : ∀ i ∈ I, ∀ w ∈ T, ρ₂ (A i w) = B₂ i (ρ₂ w))
    (hn₁ : ∃ w ∈ T, ρ₁ w ≠ 0) (hn₂ : ∃ w ∈ T, ρ₂ w ≠ 0) :
    ∃ T₁ : Submodule Ω W₁, T₁ ≠ ⊥ ∧ ∃ hT₁ : (∀ i ∈ I, ∀ w ∈ T₁, B₁ i w ∈ T₁),
      (∀ T' ≤ T₁, (∀ i ∈ I, ∀ w ∈ T', B₁ i w ∈ T') → T' = ⊥ ∨ T' = T₁) ∧
      ∃ f : T₁ →ₗ[Ω] W₂, Function.Injective f ∧
        ∀ i (hi : i ∈ I) w (hw : w ∈ T₁), f ⟨B₁ i w, hT₁ i hi w hw⟩ = B₂ i (f ⟨w, hw⟩) := by
  have hi₁ := injective_of_equivariant_gen I A T hTst hTmin B₁ ρ₁ h₁ hn₁
  have hi₂ := injective_of_equivariant_gen I A T hTst hTmin B₂ ρ₂ h₂ hn₂
  let e := LinearEquiv.ofInjective _ hi₁
  let T₁ := LinearMap.range (ρ₁.domRestrict T)
  have hmemT : ∀ w, w ∈ T₁ ↔ ∃ a ∈ T, ρ₁ a = w := fun w =>
    ⟨fun ⟨a, ha⟩ => ⟨a, a.2, ha⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  have hT₁st : ∀ i ∈ I, ∀ w ∈ T₁, B₁ i w ∈ T₁ := by
    intro i hi w hw
    obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
    exact (hmemT _).2 ⟨_, hTst i hi a ha, h₁ i hi a ha⟩
  let f : T₁ →ₗ[Ω] W₂ := (ρ₂.domRestrict T).comp e.symm.toLinearMap
  have hf : ∀ a (ha : a ∈ T) (hw : ρ₁ a ∈ T₁), f ⟨ρ₁ a, hw⟩ = ρ₂ a := by
    intro a ha hw
    have : e.symm ⟨ρ₁ a, hw⟩ = ⟨a, ha⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show ρ₂.domRestrict T (e.symm ⟨ρ₁ a, hw⟩) = ρ₂ a
    rw [this]
    rfl
  refine ⟨T₁, ?_, hT₁st, ?_, f, ?_, ?_⟩
  · obtain ⟨a, ha, ha0⟩ := hn₁
    intro hT
    have : ρ₁ a ∈ T₁ := (hmemT _).2 ⟨a, ha, rfl⟩
    rw [hT] at this
    exact ha0 this
  · intro T' hT'T hT'
    let S' := T ⊓ T'.comap ρ₁
    have hS' : ∀ i ∈ I, ∀ w ∈ S', A i w ∈ S' := fun i hi b hb =>
      ⟨hTst i hi b hb.1, by
        show ρ₁ (A i b) ∈ T'
        rw [h₁ i hi b hb.1]
        exact hT' i hi _ hb.2⟩
    rcases hTmin S' inf_le_left hS' with h0 | hSS
    · left
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨a, ha, rfl⟩ := (hmemT w).1 (hT'T hw)
      have : a ∈ S' := ⟨ha, hw⟩
      rw [h0] at this
      rw [(Submodule.mem_bot Ω).1 this, map_zero]
      exact (⊥ : Submodule Ω W₁).zero_mem
    · right
      refine le_antisymm hT'T fun w hw => ?_
      obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
      have : a ∈ S' := hSS ▸ ha
      exact this.2
  · exact hi₂.comp e.symm.injective
  · intro i hi w hw
    obtain ⟨a, ha, rfl⟩ := (hmemT w).1 hw
    have h1 : B₁ i (ρ₁ a) = ρ₁ (A i a) := (h₁ i hi a ha).symm
    have hw' : ρ₁ (A i a) ∈ T₁ := h1 ▸ hT₁st i hi _ hw
    calc f ⟨B₁ i (ρ₁ a), hT₁st i hi _ hw⟩ = f ⟨ρ₁ (A i a), hw'⟩ := by
          congr 1
          exact Subtype.ext h1
      _ = ρ₂ (A i a) := hf _ (hTst i hi a ha) hw'
      _ = B₂ i (ρ₂ a) := h₂ i hi a ha
      _ = B₂ i (f ⟨ρ₁ a, hw⟩) := by rw [hf a ha hw]

/-- **(M) Assembly: no nonzero `p`-polynomial vanishes on `U`** (proof of Proposition
`translate`, last paragraph, linear-algebra part). -/
theorem pAnn_eq_bot_of_classes (p : ℕ) [Fact p.Prime] [CharP Ω p] {ι : Type*} [DecidableEq ι]
    (cls : κ → ι) (E : ℕ) (U : Set (κ → Ω)) (G : Set (κ → κ → Ω))
    (hblock : ∀ M ∈ G, ∀ i j, cls i ≠ cls j → M i j = 0)
    (hUG : ∀ M ∈ G, ∀ u ∈ U, (fun i => ∑ j, M i j * u j) ∈ U)
    (hsingle : ∀ (c : ι) (a : κ → Fin (E + 1) → Ω), a ∈ pAnn p E U → clsProj cls c a = a →
      a = 0)
    (hsep : ∀ S : Submodule Ω (κ → Fin (E + 1) → Ω), IsSimpleStable p G S → ∀ c c' : ι,
      c ≠ c' → ¬ (Set.InjOn (clsProj (E := E) cls c) (S : Set (κ → Fin (E + 1) → Ω)) ∧
        Set.InjOn (clsProj (E := E) cls c') (S : Set (κ → Fin (E + 1) → Ω)))) :
    pAnn p E U = ⊥ := by
  classical
  by_contra hne
  obtain ⟨T, hTA, hT0, hT, hTmin⟩ := exists_simple p G _ (pAnn_stable p E U G hUG) hne
  obtain ⟨a, haT, ha0⟩ := (Submodule.ne_bot_iff T).1 hT0
  -- injectivity of every class projection that does not kill `a`
  have hinj : ∀ c, clsProj cls c a ≠ 0 → Set.InjOn (clsProj (E := E) cls c) (T : Set (κ → Fin (E + 1) → Ω)) := by
    intro c hc
    let K := T ⊓ LinearMap.ker (clsProjₗ cls c E)
    have hKst : IsStable p G K := by
      intro M hM b hb
      refine ⟨hT M hM b hb.1, ?_⟩
      have hb2 : clsProj cls c b = 0 := hb.2
      show clsProj cls c (twistAct p M b) = 0
      rw [twistAct_clsProj p cls c M (hblock M hM), hb2]
      funext j e
      simp [twistAct]
    rcases hTmin K inf_le_left hKst with hK | hK
    · intro x hx y hy hxy
      have hmem : x - y ∈ K := ⟨T.sub_mem hx hy, by
        show clsProjₗ cls c E (x - y) = 0
        rw [map_sub]
        exact sub_eq_zero.2 hxy⟩
      rw [hK] at hmem
      exact sub_eq_zero.1 hmem
    · exfalso
      have : a ∈ K := hK ▸ haT
      exact hc this.2
  obtain ⟨i, e, hie⟩ : ∃ i e, a i e ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0 (funext fun i => funext fun e => h i e)
  have hc1 : clsProj cls (cls i) a ≠ 0 := fun h => hie (by
    have := congrFun (congrFun h i) e
    simpa [clsProj] using this)
  obtain ⟨c', hc'ne, hc'⟩ : ∃ c', c' ≠ cls i ∧ clsProj cls c' a ≠ 0 := by
    by_contra h
    push Not at h
    refine ha0 (hsingle (cls i) a (hTA haT) (funext fun i' => funext fun e' => ?_))
    by_cases hi' : cls i' = cls i
    · simp [clsProj, hi']
    · have := congrFun (congrFun (h (cls i') hi') i') e'
      simp only [clsProj, ↓reduceIte, Pi.zero_apply] at this
      simp [clsProj, hi', this]
  exact hsep T ⟨hT0, hT, hTmin⟩ (cls i) c' (Ne.symm hc'ne) ⟨hinj _ hc1, hinj _ hc'⟩

end PPoly

end DenisAxSchanuel
