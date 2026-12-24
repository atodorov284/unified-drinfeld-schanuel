module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCColumns
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCKummer
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCPPoly
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCTwistsep
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCTateCoord
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCCentral
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Phase C wave 3: the Zariski-closure route to `translate_core`

Preprint `main.tex`, §`sec:galois`, subsections "Taylor expansions of Galois matrices" and
"Joint translations" (Proposition `translate`).

`translate_core` (`PhaseCColumns.lean`) says that every `K_T`-polynomial in the Taylor coordinates
vanishing at the Galois points of `Aut(L̄/K₁)` vanishes at identity points. A joint Kummer statement
at the `K_T` level does not suffice (the determinants of the modules constrain each other), so we
follow the paper: Zariski closure over `Ω = AlgebraicClosure K_T`.

## Framework

* `zcl S`: the Zariski closure of `S ⊆ Ω^V` (`zeroLocus` of `vanishingIdeal`, Mathlib
  `RingTheory/Nullstellensatz`), with `zcl_polymap` (polynomial maps send closures into closures)
  and `zcl_binop` (the closure of a set stable under a separately polynomial binary operation is
  stable under it).
* `gmul`: the group law of the Taylor semidirect product `∏_λ GL_{r_λ}(T_l) ⋉ V` in the
  coordinates `GVar` (`T_l = Ω[ε]/ε^l`, coordinate `a` = coefficient of `ε^a`), `idPtR` the points
  with identity linear part.
* `TData`: the hypotheses of `translate_core`, bundled.
* `galSet D K₁ l`: the Galois points of `Aut(L̄/K₁)` in `Ω^GVar`; `Htil = zcl galSet` (`H̃` of the
  paper); `Uset = {v | (1, v) ∈ H̃}` (`U` of the paper).

## Split of `translate_core` (sizes S/M/L)

Sorried pieces (exact statements below):
1. `galPt_mul` (M), `galPt_one` (S-M): `σ ↦ galPt σ` is multiplicative for `gmul`
   (`ρ(στ) = ρ(σ)ρ(τ)`, `c(στ) = c(σ) + ρ(σ)c(τ)`, `hasse_mul`); needs uniqueness of Tate
   coordinates (`tate_repr` plus `hωb`).
2. (proved) `galSet_GL`: Galois points have invertible constant blocks. `H̃` is the closure in the
   open set `GLset` (constant blocks invertible): the ambient closure of the Galois points
   contains points with singular blocks (e.g. the closure of an infinite subgroup of `Ω^×` in
   `Ω` contains `0`).
3. `zcl_inv` (M): a relatively closed submonoid of the Taylor group `GLset` is a subgroup
   (descending chain `hⁿ H`, Hilbert basis theorem). PROVED (opus-z3p) via `left_inv_mem`.
4. `kummer_galPt` (M-L): Lemma `kum` over a finite extension `K₂`, in Galois-point form
   (`kummer` rebased to `K₂`, plus uniqueness of Tate coordinates).
5. `exists_central` (L): connected reduction by a finite extension, `H₀` reductive, a point of
   the central torus with all scalars `≠ 1`, `p`-power to kill the nilpotent part (paper, first
   paragraph of the proof of Proposition `translate`; also the one-module closure).
   PROVED (opus-zc, `K₂ = K₁`) from `Central.exists_central_lift` (L, abstract algebraic group
   input, `PhaseCCentral.lean`), `algLam_split` (assembled by opus-cm from `isMorphG_endo_comm`
   (PhaseC), `endMats_sep` (M-L) and `centralizer_isSplitAlg`, itself
   assembled from `exists_idempotents_of_sep` (PROVED, opus-cs, Hensel) and
   `isSplitAlg_of_idempotents` (PROVED, opus-cs, local-ring freeness)), `rhoG_open` (`H_Pink` in matrix form; PROVED, opus-cm, via base
   change of `ψ` to `K₁` and `IsAlgClosure.equiv`) and
   `taylorMat_dense` (Taylor density in `𝒜_λ`; PROVED, opus-cm, from `taylor_density` and
   `algLam_decomp`); `rhoG_endMats_comm` and the `p`-power step are proved.
6. `tlMat_det_ne_zero` (S-M): a `T_l`-matrix with invertible constant term acts invertibly on
   Taylor coordinates (block triangular).
7. `U = V` from dense projections (`Uset_eq_univ_of_dense`, assembled; paper, last two
   paragraphs): `exists_pPoly_vanishing` (proved from `additive_of_min_vanish` and
   `additive_is_pPoly` (M)) and `no_pPoly_vanishing` (L: simple `H`-submodule,
   Lemma `twistsep` via `H_Tate.nonzero_morphism`, `not_sep_of_pow_eq_theta`, `hiso`).

Proved here: the framework, `Htil_mul`, `Uset_add_mem`, the commutator step and
`Uset_proj_dense` (from 1-6 and `taylor_density`), `translate_prop` (Proposition `translate`) and
`translate_core_proof` (the statement of `translate_core`, with `b = 0`).
-/

universe w

namespace DenisAxSchanuel

namespace Columns

noncomputable section

/-! ### Zariski closure in affine space over a field -/

section Zcl

variable {Ω V W : Type*} [Field Ω]

/-- The Zariski closure of a set of points of `Ω^V`: common zeros of the polynomials vanishing on
it. -/
def zcl (S : Set (V → Ω)) : Set (V → Ω) :=
  MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω S)

theorem mem_zcl {S : Set (V → Ω)} {p : V → Ω} :
    p ∈ zcl S ↔ ∀ Φ : MvPolynomial V Ω, (∀ s ∈ S, MvPolynomial.eval s Φ = 0) →
      MvPolynomial.eval p Φ = 0 := by
  simp only [zcl, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_vanishingIdeal_iff,
    MvPolynomial.aeval_eq_eval]

theorem subset_zcl (S : Set (V → Ω)) : S ⊆ zcl S :=
  fun _ hs => mem_zcl.2 fun _ hΦ => hΦ _ hs

theorem zcl_mono {S T : Set (V → Ω)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hp => mem_zcl.2 fun Φ hΦ => mem_zcl.1 hp Φ fun s hs => hΦ s (h hs)

theorem zcl_zcl (S : Set (V → Ω)) : zcl (zcl S) = zcl S := by
  refine Set.Subset.antisymm (fun p hp => mem_zcl.2 fun Φ hΦ => mem_zcl.1 hp Φ fun s hs =>
    mem_zcl.1 hs Φ hΦ) (subset_zcl _)

/-- Polynomial maps send closures into closures. -/
theorem zcl_polymap (F : V → MvPolynomial W Ω) (S : Set (W → Ω)) (T : Set (V → Ω))
    (h : ∀ s ∈ S, (fun v => MvPolynomial.eval s (F v)) ∈ zcl T) :
    ∀ p ∈ zcl S, (fun v => MvPolynomial.eval p (F v)) ∈ zcl T := by
  intro p hp
  refine mem_zcl.2 fun Φ hΦ => ?_
  have key : ∀ y : W → Ω, MvPolynomial.eval y (MvPolynomial.bind₁ F Φ) =
      MvPolynomial.eval (fun v => MvPolynomial.eval y (F v)) Φ := fun y => by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.aeval_bind₁ y F Φ
  rw [← key]
  refine mem_zcl.1 hp _ fun s hs => ?_
  rw [key]
  exact mem_zcl.1 (h s hs) Φ hΦ

/-- The closure of a set stable under a separately polynomial binary operation is stable. -/
theorem zcl_binop (μ : (V → Ω) → (V → Ω) → (V → Ω))
    (hl : ∀ q, ∃ F : V → MvPolynomial V Ω, ∀ p, μ p q = fun v => MvPolynomial.eval p (F v))
    (hr : ∀ p, ∃ F : V → MvPolynomial V Ω, ∀ q, μ p q = fun v => MvPolynomial.eval q (F v))
    (S : Set (V → Ω)) (hS : ∀ s ∈ S, ∀ t ∈ S, μ s t ∈ zcl S) :
    ∀ p ∈ zcl S, ∀ q ∈ zcl S, μ p q ∈ zcl S := by
  have step1 : ∀ p ∈ zcl S, ∀ t ∈ S, μ p t ∈ zcl S := by
    intro p hp t ht
    obtain ⟨F, hF⟩ := hl t
    rw [hF]
    exact zcl_polymap F S S (fun s hs => by rw [← hF]; exact hS s hs t ht) p hp
  intro p hp q hq
  obtain ⟨F, hF⟩ := hr p
  rw [hF]
  exact zcl_polymap F S S (fun s hs => by rw [← hF]; exact step1 p hp s hs) q hq

end Zcl

/-! ### The Taylor semidirect product in coordinates -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Group

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}
variable (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ)

/-- Extension by zero of a truncated sequence. -/
def finExt {R : Type*} [Zero R] (f : Fin l → R) (n : ℕ) : R :=
  if h : n < l then f ⟨n, h⟩ else 0

/-- Multiplication in `T_l = R[ε]/ε^l` on coefficient vectors (matches `hasse_mul`). -/
def tlMul {R : Type*} [CommRing R] (f g : Fin l → R) (a : Fin l) : R :=
  ∑ i ∈ Finset.range (a.1 + 1), finExt l f i * finExt l g (a.1 - i)

/-- The group law `(A, c)(B, d) = (AB, c + Ad)` of `∏_λ GL_{r_λ}(T_l) ⋉ ∏_{λ,k} T_l^{r_λ}` in the
coordinates `GVar`. -/
def gmul {R : Type*} [CommRing R] (P Q : GVar ψ nL l → R) : GVar ψ nL l → R
  | .inl (⟨lam, j', j⟩, a) => ∑ i : Fin (ψ lam).r,
      tlMul l (fun a' => P (.inl (⟨lam, j', i⟩, a'))) (fun a' => Q (.inl (⟨lam, i, j⟩, a'))) a
  | .inr (⟨lam, k, j⟩, a) => P (.inr (⟨lam, k, j⟩, a)) + ∑ i : Fin (ψ lam).r,
      tlMul l (fun a' => P (.inl (⟨lam, j, i⟩, a'))) (fun a' => Q (.inr (⟨lam, k, i⟩, a'))) a

/-- Points with identity linear part and translation part `v` (`idPt` over any ring). -/
def idPtR {R : Type*} [CommRing R] (v : CIdx ψ nL × Fin l → R) : GVar ψ nL l → R
  | .inl (⟨_, j', j⟩, a) => if j' = j ∧ a.1 = 0 then 1 else 0
  | .inr i => v i

theorem idPt_eq_idPtR (v : CIdx ψ nL × Fin l → LaurentSeries Fq) :
    idPt ψ nL l v = idPtR ψ nL l v := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | i <;> rfl

theorem finExt_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : Fin l → R)
    (n : ℕ) : f (finExt l g n) = finExt l (f ∘ g) n := by
  unfold finExt
  split_ifs <;> simp

theorem tlMul_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g h : Fin l → R)
    (a : Fin l) : f (tlMul l g h a) = tlMul l (f ∘ g) (f ∘ h) a := by
  simp only [tlMul, map_sum, map_mul, finExt_map]

theorem gmul_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : GVar ψ nL l → R) : f ∘ gmul ψ nL l P Q = gmul ψ nL l (f ∘ P) (f ∘ Q) := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩ <;>
    simp only [Function.comp, gmul, map_add, map_sum, tlMul_map] <;> rfl

theorem idPtR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : CIdx ψ nL × Fin l → R) : f ∘ idPtR ψ nL l v = idPtR ψ nL l (f ∘ v) := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | i
  · simp only [Function.comp, idPtR]
    split_ifs <;> simp
  · rfl

/-- `gmul` is polynomial in its first argument. -/
theorem gmul_polyL {Ω : Type*} [Field Ω] (q : GVar ψ nL l → Ω) :
    ∃ F : GVar ψ nL l → MvPolynomial (GVar ψ nL l) Ω, ∀ p,
      gmul ψ nL l p q = fun v => MvPolynomial.eval p (F v) := by
  refine ⟨gmul ψ nL l MvPolynomial.X (fun v => MvPolynomial.C (q v)), fun p => ?_⟩
  funext v
  have := congrFun
    (gmul_map ψ nL l (MvPolynomial.eval p) MvPolynomial.X (fun v => MvPolynomial.C (q v))) v
  simp only [Function.comp_def, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
  exact this.symm

/-- `gmul` is polynomial in its second argument. -/
theorem gmul_polyR {Ω : Type*} [Field Ω] (p : GVar ψ nL l → Ω) :
    ∃ F : GVar ψ nL l → MvPolynomial (GVar ψ nL l) Ω, ∀ q,
      gmul ψ nL l p q = fun v => MvPolynomial.eval q (F v) := by
  refine ⟨gmul ψ nL l (fun v => MvPolynomial.C (p v)) MvPolynomial.X, fun q => ?_⟩
  funext v
  have := congrFun
    (gmul_map ψ nL l (MvPolynomial.eval q) (fun v => MvPolynomial.C (p v)) MvPolynomial.X) v
  simp only [Function.comp_def, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
  exact this.symm

theorem finExt_delta {R : Type*} [CommRing R] (n : ℕ) :
    finExt l (fun a : Fin l => if a.1 = 0 then (1 : R) else 0) n =
      if n = 0 ∧ 0 < l then 1 else 0 := by
  unfold finExt
  split_ifs <;> simp_all <;> omega

/-- `1 · f = f` in `T_l`. -/
theorem tlMul_one_left {R : Type*} [CommRing R] (g : Fin l → R) (a : Fin l) :
    tlMul l (fun a : Fin l => if a.1 = 0 then (1 : R) else 0) g a = g a := by
  unfold tlMul
  rw [Finset.sum_eq_single 0]
  · rw [finExt_delta]
    simp only [show 0 < l from by have := a.2; omega, and_true, if_true, one_mul,
      Nat.sub_zero, finExt, dif_pos a.2]
  · intro i _ hi
    rw [finExt_delta, if_neg (by tauto), zero_mul]
  · intro h; simp at h

/-- `f · 1 = f` in `T_l`. -/
theorem tlMul_one_right {R : Type*} [CommRing R] (g : Fin l → R) (a : Fin l) :
    tlMul l g (fun a : Fin l => if a.1 = 0 then (1 : R) else 0) a = g a := by
  unfold tlMul
  rw [Finset.sum_eq_single a.1]
  · rw [finExt_delta]
    simp only [Nat.sub_self, true_and, show 0 < l from by have := a.2; omega, if_true, mul_one,
      finExt, dif_pos a.2]
  · intro i hi hia
    rw [finExt_delta, if_neg (by simp at hi; omega), mul_zero]
  · intro h; simp at h

theorem tlMul_zero_right {R : Type*} [CommRing R] (g : Fin l → R) (a : Fin l) :
    tlMul l g (fun _ => (0 : R)) a = 0 := by
  simp [tlMul, finExt]

theorem tlMul_add_right {R : Type*} [CommRing R] (g h h' : Fin l → R) (a : Fin l) :
    tlMul l g (h + h') a = tlMul l g h a + tlMul l g h' a := by
  simp only [tlMul, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold finExt
  split_ifs <;> simp

theorem tlMul_sub_right {R : Type*} [CommRing R] (g h h' : Fin l → R) (a : Fin l) :
    tlMul l g (h - h') a = tlMul l g h a - tlMul l g h' a := by
  simp only [tlMul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold finExt
  split_ifs <;> simp

theorem tlMul_sub_left {R : Type*} [CommRing R] (g g' h : Fin l → R) (a : Fin l) :
    tlMul l (g - g') h a = tlMul l g h a - tlMul l g' h a := by
  simp only [tlMul, ← Finset.sum_sub_distrib, ← sub_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold finExt
  split_ifs <;> simp

/-- `T_l`-multiplication as a sum over `Fin l`. -/
theorem tlMul_eq_sum {R : Type*} [CommRing R] (f g : Fin l → R) (a : Fin l) :
    tlMul l f g a = ∑ a' : Fin l,
      (if a'.1 ≤ a.1 then f ⟨a.1 - a'.1, by omega⟩ else 0) * g a' := by
  have ha := a.2
  have hF : ∀ a' : Fin l, (if a'.1 ≤ a.1 then f ⟨a.1 - a'.1, by omega⟩ else 0) * g a' =
      (fun m : ℕ => (if m ≤ a.1 then finExt l f (a.1 - m) else 0) * finExt l g m) a'.1 := by
    intro a'
    have := a'.2
    simp only [finExt, dif_pos a'.2]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl fun a' _ => hF a',
    Fin.sum_univ_eq_sum_range
      (fun m => (if m ≤ a.1 then finExt l f (a.1 - m) else 0) * finExt l g m) l,
    ← Finset.sum_subset (Finset.range_subset_range.2 (show a.1 + 1 ≤ l by omega))]
  · unfold tlMul
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < a.1 + 1 := Finset.mem_range.1 hm
    rw [if_pos (by omega), show a.1 + 1 - 1 - m = a.1 - m by omega,
      show a.1 - (a.1 - m) = m by omega]
  · intro m _ hm
    rw [Finset.mem_range] at hm
    rw [if_neg (by omega), zero_mul]

/-- Multiplying by the identity matrix of `T_l`. -/
theorem sum_tlMul_delta_left {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → Fin l → R) (j : Fin r)
    (a : Fin l) :
    ∑ i : Fin r, tlMul l (fun a' : Fin l => if j = i ∧ a'.1 = 0 then (1 : R) else 0) (f i) a =
      f j a := by
  rw [Finset.sum_eq_single j]
  · have : (fun a' : Fin l => if j = j ∧ a'.1 = 0 then (1 : R) else 0) =
        fun a' => if a'.1 = 0 then 1 else 0 := by funext a'; simp
    rw [this, tlMul_one_left]
  · intro i _ hi
    have : (fun a' : Fin l => if j = i ∧ a'.1 = 0 then (1 : R) else 0) = fun _ => 0 := by
      funext a'; simp [Ne.symm hi]
    rw [this]
    simp [tlMul, finExt]
  · simp

/-- Identity linear parts compose to translations: `(1, u)(1, v) = (1, u + v)`. -/
theorem gmul_idPtR {R : Type*} [CommRing R] (u v : CIdx ψ nL × Fin l → R) :
    gmul ψ nL l (idPtR ψ nL l u) (idPtR ψ nL l v) = idPtR ψ nL l (u + v) := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩
  · simp only [gmul, idPtR]
    rw [Finset.sum_eq_single j']
    · have : (fun a' : Fin l => if j' = j' ∧ a'.1 = 0 then (1 : R) else 0) =
          fun a' => if a'.1 = 0 then 1 else 0 := by funext a'; simp
      rw [this, tlMul_one_left]
    · intro i _ hi
      have : (fun a' : Fin l => if j' = i ∧ a'.1 = 0 then (1 : R) else 0) = fun _ => 0 := by
        funext a'; simp [Ne.symm hi]
      rw [this]
      simp [tlMul, finExt]
    · simp
  · simp only [gmul, idPtR, Pi.add_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · have : (fun a' : Fin l => if j = j ∧ a'.1 = 0 then (1 : R) else 0) =
          fun a' => if a'.1 = 0 then 1 else 0 := by funext a'; simp
      rw [this, tlMul_one_left]
    · intro i _ hi
      have : (fun a' : Fin l => if j = i ∧ a'.1 = 0 then (1 : R) else 0) = fun _ => 0 := by
        funext a'; simp [Ne.symm hi]
      rw [this]
      simp [tlMul, finExt]
    · simp

/-- The linear part of a product only depends on the linear parts. -/
theorem gmul_inl_congr {R : Type*} [CommRing R] (P P' Q Q' : GVar ψ nL l → R)
    (hP : ∀ i, P (.inl i) = P' (.inl i)) (hQ : ∀ i, Q (.inl i) = Q' (.inl i)) (i) :
    gmul ψ nL l P Q (.inl i) = gmul ψ nL l P' Q' (.inl i) := by
  rcases i with ⟨⟨lam, j', j⟩, a⟩
  simp only [gmul, hP, hQ]

/-- The translation part of `P · Q` minus that of `P` only depends on the linear part of `P` and
the translation part of `Q`. -/
theorem gmul_inr_congr {R : Type*} [CommRing R] (P P' Q Q' : GVar ψ nL l → R)
    (hP : ∀ i, P (.inl i) = P' (.inl i)) (hQ : ∀ i, Q (.inr i) = Q' (.inr i)) (i) :
    gmul ψ nL l P Q (.inr i) - P (.inr i) = gmul ψ nL l P' Q' (.inr i) - P' (.inr i) := by
  rcases i with ⟨⟨lam, k, j⟩, a⟩
  simp only [gmul, hP, hQ, add_sub_cancel_left]

/-- The points whose constant blocks are invertible: the group `∏_λ GL_{r_λ}(T_l) ⋉ V` inside
`Ω^GVar` (a principal open set; closures in it are ambient closures intersected with it). -/
def GLset {R : Type*} [Field R] : Set (GVar ψ nL l → R) :=
  {p | ∀ lam (a0 : Fin l), a0.1 = 0 →
    (Matrix.of fun j' j : Fin (ψ lam).r => p (.inl (⟨lam, j', j⟩, a0))).det ≠ 0}

/-- Constant blocks multiply. -/
theorem gmul_const {R : Type*} [CommRing R] (P Q : GVar ψ nL l → R) (lam : Fin ℓ)
    (j' j : Fin (ψ lam).r) {a0 : Fin l} (ha0 : a0.1 = 0) :
    gmul ψ nL l P Q (.inl (⟨lam, j', j⟩, a0)) =
      ∑ i, P (.inl (⟨lam, j', i⟩, a0)) * Q (.inl (⟨lam, i, j⟩, a0)) := by
  have hl : 0 < l := by have := a0.2; omega
  have hf : ∀ f : Fin l → R, finExt l f 0 = f a0 := fun f => by
    unfold finExt
    rw [dif_pos hl]
    exact congrArg f (Fin.ext ha0.symm)
  simp only [gmul, tlMul, ha0, zero_add, Finset.sum_range_one, Nat.sub_zero, hf]

theorem GLset_mul {R : Type*} [Field R] {p q : GVar ψ nL l → R} (hp : p ∈ GLset ψ nL l)
    (hq : q ∈ GLset ψ nL l) : gmul ψ nL l p q ∈ GLset ψ nL l := by
  intro lam a0 ha0
  have : (Matrix.of fun j' j : Fin (ψ lam).r => gmul ψ nL l p q (.inl (⟨lam, j', j⟩, a0))) =
      (Matrix.of fun j' j : Fin (ψ lam).r => p (.inl (⟨lam, j', j⟩, a0))) *
        Matrix.of fun j' j : Fin (ψ lam).r => q (.inl (⟨lam, j', j⟩, a0)) := by
    ext j' j
    rw [Matrix.of_apply, gmul_const ψ nL l p q lam j' j ha0, Matrix.mul_apply]
    rfl
  rw [this, Matrix.det_mul]
  exact mul_ne_zero (hp lam a0 ha0) (hq lam a0 ha0)

theorem GLset_idPtR {R : Type*} [Field R] (v : CIdx ψ nL × Fin l → R) :
    idPtR ψ nL l v ∈ GLset ψ nL l := by
  intro lam a0 ha0
  have : (Matrix.of fun j' j : Fin (ψ lam).r =>
      idPtR ψ nL l v (.inl (⟨lam, j', j⟩, a0))) = 1 := by
    ext j' j
    simp [idPtR, ha0, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem GLset_one {R : Type*} [Field R] : idPtR ψ nL l (0 : CIdx ψ nL × Fin l → R) ∈
    GLset ψ nL l :=
  GLset_idPtR ψ nL l 0

/-- Right multiplication by the identity. -/
theorem gmul_one_right {R : Type*} [CommRing R] (P : GVar ψ nL l → R) :
    gmul ψ nL l P (idPtR ψ nL l 0) = P := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩
  · simp only [gmul, idPtR]
    rw [Finset.sum_eq_single j]
    · have : (fun a' : Fin l => if j = j ∧ a'.1 = 0 then (1 : R) else 0) =
          fun a' => if a'.1 = 0 then 1 else 0 := by funext a'; simp
      rw [this, tlMul_one_right]
    · intro i _ hi
      have : (fun a' : Fin l => if i = j ∧ a'.1 = 0 then (1 : R) else 0) = fun _ => 0 := by
        funext a'; simp [hi]
      rw [this, tlMul_zero_right]
    · simp
  · simp only [gmul, idPtR, Pi.zero_apply, tlMul_zero_right, Finset.sum_const_zero, add_zero]

end Group

theorem hasse_one {R : Type*} [CommRing R] (a : ℕ) :
    hasse a (1 : PowerSeries R) = if a = 0 then 1 else 0 := by
  ext n
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [hasse, PowerSeries.coeff_one]
  · simp only [hasse, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg ha.ne', map_zero]
    rw [if_neg (by omega), mul_zero]

theorem hasse_apply_zero {R : Type*} [CommRing R] (a : ℕ) : hasse a (0 : PowerSeries R) = 0 := by
  ext n
  simp [hasse]

/-! ### Uniqueness of Tate coordinates: moved to `PhaseCTateCoord.lean` -/

/-! ### The data of `translate_core`, the Galois points and their closure -/

/-- The hypotheses of `translate_core`, bundled. -/
structure TData (Fq : Type*) [Field Fq] [Fintype Fq] (K₀ : Type*) [Field K₀]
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
  nL : Fin ℓ → ℕ
  α : ∀ lam, Fin (nL lam) → K₀
  hα : ∀ lam (e : Fin (nL lam) → ℕ → K₀), (∀ k, IsMorphG (ψ lam) (ψ lam) (e k)) →
    ∑ k, evalAdd (Fintype.card Fq) (e k) (α lam k) = (0 : K₀) → ∀ k, e k = 0
  x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀
  hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
    algebraMap K₀ _ (α lam k)
  hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b

/-- `Ω = AlgebraicClosure K_T`. -/
abbrev OmT (Fq : Type*) [Field Fq] := AlgebraicClosure (LaurentSeries Fq)

/-- `K_T → Ω`. -/
abbrev toOm (Fq : Type*) [Field Fq] : LaurentSeries Fq →+* OmT Fq :=
  algebraMap (LaurentSeries Fq) (OmT Fq)

section Closure

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-- The Galois points of `Aut(L̄/K₁)`, in `Ω^GVar`. -/
def galSet (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    Set (GVar D.ψ D.nL l → OmT Fq) :=
  {p | ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) ∧
    p = toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ}

/-- `H̃`: the Zariski closure over `Ω` of the Galois points in the group `GLset` (the ambient
closure intersected with the open set `GLset`). -/
def Htil (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    Set (GVar D.ψ D.nL l → OmT Fq) :=
  zcl (galSet D K₁ l) ∩ GLset D.ψ D.nL l

/-- `U = {v | (1, v) ∈ H̃}`. -/
def Uset (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    Set (CIdx D.ψ D.nL × Fin l → OmT Fq) :=
  {v | idPtR D.ψ D.nL l v ∈ Htil D K₁ l}

/-- Projection of a translation vector on the `λ`-summand. -/
def projLam (D : TData Fq K₀ ℓ) {l : ℕ} (lam : Fin ℓ) (u : CIdx D.ψ D.nL × Fin l → OmT Fq) :
    (Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l → OmT Fq :=
  fun p => u (⟨lam, p.1.1, p.1.2⟩, p.2)

theorem galSet_anti (D : TData Fq K₀ ℓ) {K₁ K₂ : IntermediateField K₀ (AlgebraicClosure K₀)}
    (h : K₁ ≤ K₂) (l : ℕ) : galSet D K₂ l ⊆ galSet D K₁ l := by
  rintro p ⟨σ, hσ, rfl⟩
  exact ⟨σ, fun z hz => hσ z (h hz), rfl⟩

theorem Htil_anti (D : TData Fq K₀ ℓ) {K₁ K₂ : IntermediateField K₀ (AlgebraicClosure K₀)}
    (h : K₁ ≤ K₂) (l : ℕ) : Htil D K₂ l ⊆ Htil D K₁ l :=
  fun _ hp => ⟨zcl_mono (galSet_anti D h l) hp.1, hp.2⟩

theorem Uset_anti (D : TData Fq K₀ ℓ) {K₁ K₂ : IntermediateField K₀ (AlgebraicClosure K₀)}
    (h : K₁ ≤ K₂) (l : ℕ) : Uset D K₂ l ⊆ Uset D K₁ l :=
  fun _ hv => Htil_anti D h l hv

/-! #### Sorried pieces 1-2: the Galois points form a group -/

/-! #### Helpers for Z1/Z1' (opus-z1p, opus-zp): coordinates in a Tate basis and their Galois law -/

theorem gal_algebraMap_fq (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (c : RatFunc Fq) :
    σ (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) c) =
      algebraMap (RatFunc Fq) (AlgebraicClosure K₀) c := by
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ (AlgebraicClosure K₀), AlgEquiv.commutes]

theorem gal_iter (ψ : DrinfeldData Fq K₀) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (j : ℕ) (z : AlgebraicClosure K₀) :
    σ ((fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z) =
      (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (σ z) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, kum_evalAdd_alg]

theorem gal_actPS (ψ : DrinfeldData Fq K₀) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (α : PowerSeries Fq) (y : ℕ → AlgebraicClosure K₀) :
    (fun b => σ (actPS (AlgebraicClosure K₀) ψ α y b)) =
      actPS (AlgebraicClosure K₀) ψ α (fun b => σ (y b)) := by
  funext b
  simp only [actPS, map_sum, map_mul, gal_algebraMap_fq, gal_iter]

theorem gal_tateComb (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (α : Fin r → PowerSeries Fq) :
    (fun b => σ (tateComb ψ ω α b)) = tateComb ψ (fun j b => σ (ω j b)) α := by
  funext b
  have := fun j => congrFun (gal_actPS ψ σ (α j) (ω j)) b
  simp only [tateComb, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => this j

theorem gp_actPS_zero_right (ψ : DrinfeldData Fq K₀) (a : PowerSeries Fq) :
    actPS (AlgebraicClosure K₀) ψ a 0 = 0 := by
  funext b
  simp only [actPS, Pi.zero_apply, kum_iter_zero, mul_zero, Finset.sum_const_zero]

theorem tateComb_add (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α + β) = tateComb ψ ω α + tateComb ψ ω β := by
  simp only [tateComb, Pi.add_apply, actPS_add_left, Finset.sum_add_distrib]

/-- `tateComb` as an additive map. -/
def tateCombHom (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) :
    (Fin r → PowerSeries Fq) →+ (ℕ → AlgebraicClosure K₀) where
  toFun := tateComb ψ ω
  map_zero' := tateComb_zero ψ ω
  map_add' := tateComb_add ψ ω

theorem tateComb_sum (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    {ι : Type*} (s : Finset ι) (β : ι → Fin r → PowerSeries Fq) :
    tateComb ψ ω (∑ i ∈ s, β i) = ∑ i ∈ s, tateComb ψ ω (β i) :=
  map_sum (tateCombHom ψ ω) β s

theorem tateComb_mem (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (α : Fin r → PowerSeries Fq) :
    tateComb ψ ω α ∈ TateTower (AlgebraicClosure K₀) ψ :=
  Finset.sum_induction _ (· ∈ TateTower (AlgebraicClosure K₀) ψ)
    (fun _ _ h h' => tateTower_add h h')
    ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩ (fun j _ => actPS_mem ψ (α j) (hω j))

/-- Scalars act on combinations by multiplying the coefficients. -/
theorem gp_actPS_tateComb (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (a : PowerSeries Fq)
    (β : Fin r → PowerSeries Fq) :
    actPS (AlgebraicClosure K₀) ψ a (tateComb ψ ω β) = tateComb ψ ω (fun j => a * β j) := by
  let A : (ℕ → AlgebraicClosure K₀) →+ (ℕ → AlgebraicClosure K₀) :=
    ⟨⟨actPS (AlgebraicClosure K₀) ψ a, gp_actPS_zero_right ψ a⟩, actPS_add_right ψ a⟩
  show A (∑ j, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (actPS_mul a (β j) (hω j)).symm

theorem tateCoord_spec (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {y : ℕ → AlgebraicClosure K₀} (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ) :
    tateComb ψ ω (tateCoord ψ ω y) = y := by
  obtain ⟨α, hα⟩ := tate_repr ψ hs ω hω hωb y hy
  rw [tateCoord_eq ψ ω hω hωb hα, hα]

theorem rhoG_spec (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j : Fin ψ.r) :
    tateComb ψ ω (fun j' => rhoG ψ ω σ j' j) = fun b => σ (ω j b) :=
  tateCoord_spec ψ hs ω hω hωb (towerMap_mem σ (hω j))

/-- The Galois image of a combination, in the basis `ω`. -/
theorem gal_tateComb_rho (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (β : Fin ψ.r → PowerSeries Fq) :
    (fun b => σ (tateComb ψ ω β b)) =
      tateComb ψ ω (fun j' => ∑ i, rhoG ψ ω σ j' i * β i) := by
  rw [gal_tateComb]
  have : tateComb ψ (fun j b => σ (ω j b)) β =
      ∑ i, tateComb ψ ω (fun j' => β i * rhoG ψ ω σ j' i) := by
    unfold tateComb
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← rhoG_spec ψ hs ω hω hωb σ i]
    exact gp_actPS_tateComb ψ ω hω (β i) _
  rw [this, ← tateComb_sum]
  congr 1
  funext j'
  simp only [Finset.sum_apply, mul_comm]

theorem rhoG_mul (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ τ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j' j : Fin ψ.r) :
    rhoG ψ ω (σ * τ) j' j = ∑ i, rhoG ψ ω σ j' i * rhoG ψ ω τ i j := by
  refine congrFun (tateCoord_eq ψ ω hω hωb (α := fun j' => ∑ i, rhoG ψ ω σ j' i * rhoG ψ ω τ i j)
    (y := fun b => (σ * τ) (ω j b)) ?_) j'
  rw [← gal_tateComb_rho ψ hs ω hω hωb σ, rhoG_spec ψ hs ω hω hωb τ j]
  rfl

theorem cocG_spec (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (x : ℕ → AlgebraicClosure K₀) (a : K₀)
    (hx0 : evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = algebraMap K₀ _ a)
    (hx : ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    tateComb ψ ω (cocG ψ ω x σ) = fun b => σ (x b) - x b := by
  refine tateCoord_spec ψ hs ω hω hωb ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (σ (x 0) - x 0) = 0
    rw [kum_evalAdd_sub, kum_evalAdd_alg, hx0, AlgEquiv.commutes, sub_self]
  · show evalAdd _ _ (σ (x (b + 1)) - x (b + 1)) = σ (x b) - x b
    rw [kum_evalAdd_sub, kum_evalAdd_alg, hx]

theorem cocG_mul (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (x : ℕ → AlgebraicClosure K₀) (a : K₀)
    (hx0 : evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = algebraMap K₀ _ a)
    (hx : ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b)
    (σ τ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j : Fin ψ.r) :
    cocG ψ ω x (σ * τ) j = cocG ψ ω x σ j + ∑ i, rhoG ψ ω σ j i * cocG ψ ω x τ i := by
  refine congrFun (tateCoord_eq ψ ω hω hωb
    (α := fun j => cocG ψ ω x σ j + ∑ i, rhoG ψ ω σ j i * cocG ψ ω x τ i)
    (y := fun b => (σ * τ) (x b) - x b) ?_) j
  have h1 := gal_tateComb_rho ψ hs ω hω hωb σ (cocG ψ ω x τ)
  rw [cocG_spec ψ hs ω hω hωb x a hx0 hx τ] at h1
  have h2 := cocG_spec ψ hs ω hω hωb x a hx0 hx σ
  have e : (fun j => cocG ψ ω x σ j + ∑ i, rhoG ψ ω σ j i * cocG ψ ω x τ i) =
      cocG ψ ω x σ + fun j' => ∑ i, rhoG ψ ω σ j' i * cocG ψ ω x τ i := rfl
  rw [e, tateComb_add, h2, ← h1]
  funext b
  simp only [Pi.add_apply, AlgEquiv.mul_apply, map_sub]
  ring

theorem gp_hasse_add {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasse a (f + g) = hasse a f + hasse a g := by
  ext b
  simp [hasse, PowerSeries.coeff_mk, mul_add]

theorem gp_hasse_sum {R : Type*} [CommRing R] (a : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries R) : hasse a (∑ i ∈ s, f i) = ∑ i ∈ s, hasse a (f i) := by
  ext b
  simp [hasse, PowerSeries.coeff_mk, map_sum, Finset.mul_sum]

/-- Products of Taylor vectors (`hasse_mul`). -/
theorem tlMul_hasse (l : ℕ) (f g : PowerSeries Fq) (a : Fin l) :
    tlMul l (fun a' : Fin l => HahnSeries.ofPowerSeries ℤ Fq (hasse a'.1 f))
      (fun a' : Fin l => HahnSeries.ofPowerSeries ℤ Fq (hasse a'.1 g)) a =
      HahnSeries.ofPowerSeries ℤ Fq (hasse a.1 (f * g)) := by
  rw [hasse_mul, map_sum]
  unfold tlMul
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a.1 := by simp at hi; omega
  rw [map_mul]
  unfold finExt
  rw [dif_pos (by omega), dif_pos (by omega)]



/-- **Z1 (M). Galois points are multiplicative** (proof of Proposition `columns`: `ρ(στ) =
ρ(σ)ρ(τ)` and the cocycle law `c(στ) = c(σ) + ρ(σ)c(τ)` of §`sec:galois`, "One module"; Taylor
coordinates by `hasse_mul`). Route: `tateTower_galois`, `tate_repr` give the coordinates
(`tateCoord` is the chosen one); uniqueness of `O`-coordinates in the basis `ω` (from `hωb`,
level by level: a combination vanishing at level `b` has coefficients `≡ 0 mod t^{b+1}`); `σ`
commutes with `actPS` (it fixes `𝔽_q` and the coefficients of `ψ`); `σx - x` is a Tate tower
(`hx0`, `hx`, `σ` fixes `α ∈ K₀`); then `hasse_mul` and `PowerSeries.coeff` of sums. -/
theorem galPt_mul (D : TData Fq K₀ ℓ) (l : ℕ)
    (σ τ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    galPt D.ψ D.ω D.nL D.x l (σ * τ) =
      gmul D.ψ D.nL l (galPt D.ψ D.ω D.nL D.x l σ) (galPt D.ψ D.ω D.nL D.x l τ) := by
  funext v
  rcases v with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩
  · simp only [gmul, galPt]
    rw [rhoG_mul _ (D.hs lam) _ (D.hω lam) (D.hωb lam), gp_hasse_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (tlMul_hasse l _ _ a).symm
  · simp only [gmul, galPt]
    rw [cocG_mul _ (D.hs lam) _ (D.hω lam) (D.hωb lam) _ (D.α lam k) (D.hx0 lam k) (D.hx lam k),
      gp_hasse_add, gp_hasse_sum, map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (tlMul_hasse l _ _ a).symm

/-- **Z1' (S-M). The identity is the Galois point of `1`.** Route: `tateCoord ω_j = e_j` and
`tateCoord 0 = 0` by uniqueness of coordinates (as in `galPt_mul`); `hasse a 1 = [a = 0]`. -/
theorem galPt_one (D : TData Fq K₀ ℓ) (l : ℕ) :
    galPt D.ψ D.ω D.nL D.x l 1 = idPtR D.ψ D.nL l 0 := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩
  · have hρ : rhoG (D.ψ lam) (D.ω lam) 1 j' j = if j' = j then 1 else 0 := by
      unfold rhoG
      show tateCoord (D.ψ lam) (D.ω lam) (D.ω lam j) j' = _
      rw [tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam)
        (tateComb_single (D.ψ lam) (D.ω lam) j)]
    simp only [galPt, idPtR, hρ]
    by_cases hj : j' = j
    · simp only [hj, if_true, true_and, hasse_one]
      split_ifs <;> simp
    · simp [hj, hasse_apply_zero]
  · have hc : cocG (D.ψ lam) (D.ω lam) (D.x lam k) 1 = 0 := by
      unfold cocG
      have : (fun b => (1 : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (D.x lam k b) -
          D.x lam k b) = 0 := by
        funext b
        simp
      rw [this, tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam)
        (tateComb_zero (D.ψ lam) (D.ω lam))]
    simp [galPt, idPtR, hc, hasse_apply_zero]

/-- The Galois points are stable under products. -/
theorem galSet_mul (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) : ∀ s ∈ galSet D K₁ l, ∀ t ∈ galSet D K₁ l,
      gmul D.ψ D.nL l s t ∈ galSet D K₁ l := by
  rintro s ⟨σ, hσ, rfl⟩ t ⟨τ, hτ, rfl⟩
  refine ⟨σ * τ, fun z hz => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, hτ z hz, hσ z hz]
  · rw [galPt_mul, gmul_map]

/-- **Z2. Galois points lie in the group**: `ρ_λ(σ)` is invertible over `O`
(`ρ(σ)ρ(σ⁻¹) = 1` by `galPt_mul`, `galPt_one`). -/
theorem galSet_GL (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    galSet D K₁ l ⊆ GLset D.ψ D.nL l := by
  rintro p ⟨σ, -, rfl⟩ lam a0 ha0
  have h1 : gmul D.ψ D.nL l (galPt D.ψ D.ω D.nL D.x l σ) (galPt D.ψ D.ω D.nL D.x l σ⁻¹) =
      idPtR D.ψ D.nL l 0 := by
    rw [← galPt_mul, mul_inv_cancel, galPt_one]
  let A := Matrix.of fun j' j : Fin (D.ψ lam).r =>
    galPt D.ψ D.ω D.nL D.x l σ (.inl (⟨lam, j', j⟩, a0))
  let B := Matrix.of fun j' j : Fin (D.ψ lam).r =>
    galPt D.ψ D.ω D.nL D.x l σ⁻¹ (.inl (⟨lam, j', j⟩, a0))
  have hAB : A * B = 1 := by
    ext j' j
    have := congrFun h1 (.inl (⟨lam, j', j⟩, a0))
    rw [gmul_const _ _ _ _ _ _ _ _ ha0] at this
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, this, idPtR, Matrix.one_apply, ha0,
      and_true]
  have hA : A.det ≠ 0 := fun h => by
    have := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have : (Matrix.of fun j' j : Fin (D.ψ lam).r =>
      (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) (.inl (⟨lam, j', j⟩, a0))) =
      (toOm Fq).mapMatrix A := by
    ext; rfl
  rw [this, ← RingHom.map_det]
  exact (map_ne_zero _).2 hA

theorem galSet_subset_Htil (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) : galSet D K₁ l ⊆ Htil D K₁ l :=
  fun _ hp => ⟨subset_zcl _ hp, galSet_GL D K₁ l hp⟩

/-- **`H̃` is closed under products** (closure of a submonoid). -/
theorem Htil_mul (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    ∀ p ∈ Htil D K₁ l, ∀ q ∈ Htil D K₁ l, gmul D.ψ D.nL l p q ∈ Htil D K₁ l :=
  fun p hp q hq => ⟨zcl_binop _ (gmul_polyL D.ψ D.nL l) (gmul_polyR D.ψ D.nL l) _
    (fun s hs t ht => subset_zcl _ (galSet_mul D K₁ l s hs t ht)) p hp.1 q hq.1,
    GLset_mul D.ψ D.nL l hp.2 hq.2⟩

theorem Htil_one (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    idPtR D.ψ D.nL l 0 ∈ Htil D K₁ l := by
  refine galSet_subset_Htil D K₁ l ⟨1, fun z _ => rfl, ?_⟩
  rw [galPt_one, idPtR_map]
  congr 1
  funext i
  simp

/-- `H̃` is closed in `GLset`. -/
theorem Htil_closed (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) : zcl (Htil D K₁ l) ∩ GLset D.ψ D.nL l = Htil D K₁ l := by
  refine Set.Subset.antisymm (fun p hp => ⟨?_, hp.2⟩) fun p hp => ⟨subset_zcl _ hp, hp.2⟩
  rw [← zcl_zcl (galSet D K₁ l)]
  exact zcl_mono Set.inter_subset_left hp.1

end Closure

/-! #### Sorried piece 3: closed submonoids are subgroups -/

section Inv

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-! Helpers for Z3: `T_l` as `R⟦X⟧ ⧸ (X^l)`, the Taylor group law in these terms
(associativity, identity, left inverses), and the descending chain argument. -/

/-- `T_l = R⟦X⟧ ⧸ (X^l)`. -/
abbrev TlQ (R : Type*) [CommRing R] (l : ℕ) : Type _ :=
  PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ l}

/-- The power series with coefficient vector `f` (extended by zero). -/
def tlPS {R : Type*} [CommRing R] (l : ℕ) (f : Fin l → R) : PowerSeries R :=
  PowerSeries.mk (finExt l f)

/-- The class in `T_l` of a coefficient vector. -/
def tlQ {R : Type*} [CommRing R] (l : ℕ) (f : Fin l → R) : TlQ R l :=
  Ideal.Quotient.mk _ (tlPS l f)

theorem tlQ_mk_eq_iff {R : Type*} [CommRing R] (l : ℕ) {φ φ' : PowerSeries R} :
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ l}) φ =
      Ideal.Quotient.mk _ φ') ↔ ∀ n < l, PowerSeries.coeff n φ = PowerSeries.coeff n φ' := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem coeff_tlPS {R : Type*} [CommRing R] (l : ℕ) (f : Fin l → R) (a : Fin l) :
    PowerSeries.coeff a.1 (tlPS l f) = f a := by
  simp [tlPS, finExt, a.2]

theorem tlQ_injective {R : Type*} [CommRing R] (l : ℕ) :
    Function.Injective (tlQ (R := R) l) := by
  intro f g h
  rw [tlQ, tlQ, tlQ_mk_eq_iff] at h
  funext a
  rw [← coeff_tlPS l f a, ← coeff_tlPS l g a, h a.1 a.2]

theorem tlQ_coeff {R : Type*} [CommRing R] (l : ℕ) (φ : PowerSeries R) :
    tlQ l (fun a : Fin l => PowerSeries.coeff a.1 φ) = Ideal.Quotient.mk _ φ := by
  rw [tlQ, tlQ_mk_eq_iff]
  intro n hn
  exact coeff_tlPS l _ ⟨n, hn⟩

theorem tlQ_add {R : Type*} [CommRing R] (l : ℕ) (f g : Fin l → R) :
    tlQ l (fun a => f a + g a) = tlQ l f + tlQ l g := by
  rw [tlQ, tlQ, tlQ, ← map_add, tlQ_mk_eq_iff]
  intro n hn
  simp [tlPS, finExt, hn]

theorem tlQ_zero {R : Type*} [CommRing R] (l : ℕ) : tlQ l (fun _ => (0 : R)) = 0 := by
  rw [tlQ, ← map_zero (Ideal.Quotient.mk _), tlQ_mk_eq_iff]
  intro n hn
  simp [tlPS, finExt, hn]

theorem tlQ_delta {R : Type*} [CommRing R] (l : ℕ) :
    tlQ l (fun a : Fin l => if a.1 = 0 then (1 : R) else 0) = 1 := by
  rw [tlQ, ← map_one (Ideal.Quotient.mk _), tlQ_mk_eq_iff]
  intro n hn
  simp [tlPS, finExt, hn, PowerSeries.coeff_one]

theorem tlMul_eq_coeff {R : Type*} [CommRing R] (l : ℕ) (f g : Fin l → R) (a : Fin l) :
    tlMul l f g a = PowerSeries.coeff a.1 (tlPS l f * tlPS l g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (tlPS l f) * PowerSeries.coeff j (tlPS l g))]
  simp [tlMul, tlPS]

theorem tlQ_sum_tlMul {R : Type*} [CommRing R] (l : ℕ) {ι : Type*} (s : Finset ι)
    (f g : ι → Fin l → R) :
    tlQ l (fun a => ∑ i ∈ s, tlMul l (f i) (g i) a) = ∑ i ∈ s, tlQ l (f i) * tlQ l (g i) := by
  have : (fun a : Fin l => ∑ i ∈ s, tlMul l (f i) (g i) a) =
      fun a => PowerSeries.coeff a.1 (∑ i ∈ s, tlPS l (f i) * tlPS l (g i)) := by
    funext a
    simp [tlMul_eq_coeff, map_sum]
  rw [this, tlQ_coeff, map_sum]
  simp [tlQ, map_mul]

section TlGroup

variable (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ)

/-- The linear part of `λ` as a matrix over `T_l`. -/
def linQ {R : Type*} [CommRing R] (P : GVar ψ nL l → R) (lam : Fin ℓ) :
    Matrix (Fin (ψ lam).r) (Fin (ψ lam).r) (TlQ R l) :=
  Matrix.of fun j' j => tlQ l (fun a => P (.inl (⟨lam, j', j⟩, a)))

/-- The translation part `(λ, k)` as a vector over `T_l`. -/
def trQ {R : Type*} [CommRing R] (P : GVar ψ nL l → R) (lam : Fin ℓ) (k : Fin (nL lam)) :
    Fin (ψ lam).r → TlQ R l :=
  fun j => tlQ l (fun a => P (.inr (⟨lam, k, j⟩, a)))

theorem gvar_ext {R : Type*} [CommRing R] {P Q : GVar ψ nL l → R}
    (hlin : ∀ lam, linQ ψ nL l P lam = linQ ψ nL l Q lam)
    (htr : ∀ lam k, trQ ψ nL l P lam k = trQ ψ nL l Q lam k) : P = Q := by
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | ⟨⟨lam, k, j⟩, a⟩
  · have h := congrFun (congrFun (hlin lam) j') j
    simp only [linQ, Matrix.of_apply] at h
    exact congrFun (tlQ_injective l h) a
  · have h := congrFun (htr lam k) j
    simp only [trQ] at h
    exact congrFun (tlQ_injective l h) a

theorem linQ_gmul {R : Type*} [CommRing R] (P Q : GVar ψ nL l → R) (lam : Fin ℓ) :
    linQ ψ nL l (gmul ψ nL l P Q) lam = linQ ψ nL l P lam * linQ ψ nL l Q lam := by
  ext j' j
  simp only [linQ, Matrix.of_apply, Matrix.mul_apply, gmul]
  exact tlQ_sum_tlMul l Finset.univ _ _

theorem trQ_gmul {R : Type*} [CommRing R] (P Q : GVar ψ nL l → R) (lam : Fin ℓ)
    (k : Fin (nL lam)) :
    trQ ψ nL l (gmul ψ nL l P Q) lam k =
      trQ ψ nL l P lam k + Matrix.mulVec (linQ ψ nL l P lam) (trQ ψ nL l Q lam k) := by
  funext j
  simp only [trQ, gmul, Pi.add_apply, Matrix.mulVec, dotProduct, linQ, Matrix.of_apply]
  rw [tlQ_add, tlQ_sum_tlMul]

theorem linQ_one {R : Type*} [CommRing R] (lam : Fin ℓ) :
    linQ ψ nL l (idPtR ψ nL l (0 : CIdx ψ nL × Fin l → R)) lam = 1 := by
  ext j' j
  simp only [linQ, Matrix.of_apply, idPtR, Matrix.one_apply]
  by_cases h : j' = j
  · simp only [h, true_and, ite_true]
    exact tlQ_delta l
  · simp only [h, false_and, ite_false]
    exact tlQ_zero l

theorem trQ_one {R : Type*} [CommRing R] (lam : Fin ℓ) (k : Fin (nL lam)) :
    trQ ψ nL l (idPtR ψ nL l (0 : CIdx ψ nL × Fin l → R)) lam k = 0 := by
  funext j
  exact tlQ_zero l

theorem gmul_assoc {R : Type*} [CommRing R] (P Q S : GVar ψ nL l → R) :
    gmul ψ nL l (gmul ψ nL l P Q) S = gmul ψ nL l P (gmul ψ nL l Q S) :=
  gvar_ext ψ nL l (fun lam => by simp only [linQ_gmul, Matrix.mul_assoc])
    (fun lam k => by
      simp only [trQ_gmul, linQ_gmul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc])

theorem gmul_one_left {R : Type*} [CommRing R] (P : GVar ψ nL l → R) :
    gmul ψ nL l (idPtR ψ nL l 0) P = P :=
  gvar_ext ψ nL l (fun lam => by simp only [linQ_gmul, linQ_one, one_mul])
    (fun lam k => by simp only [trQ_gmul, linQ_one, trQ_one, Matrix.one_mulVec, zero_add])

/-- Points with invertible constant blocks have left inverses in the full Taylor group. -/
theorem exists_gmul_left_inv {Ω : Type*} [Field Ω] (P : GVar ψ nL l → Ω)
    (hdet : ∀ lam (a0 : Fin l), a0.1 = 0 →
      (Matrix.of fun j' j : Fin (ψ lam).r => P (.inl (⟨lam, j', j⟩, a0))).det ≠ 0) :
    ∃ G : GVar ψ nL l → Ω, gmul ψ nL l G P = idPtR ψ nL l 0 := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    refine ⟨P, funext fun i => ?_⟩
    rcases i with ⟨_, a⟩ | ⟨_, a⟩ <;> exact a.elim0
  let π := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ l})
  let A : ∀ lam, Matrix (Fin (ψ lam).r) (Fin (ψ lam).r) (PowerSeries Ω) := fun lam =>
    Matrix.of fun j' j => tlPS l (fun a => P (.inl (⟨lam, j', j⟩, a)))
  let c : ∀ lam, Fin (nL lam) → Fin (ψ lam).r → PowerSeries Ω := fun lam k j =>
    tlPS l (fun a => P (.inr (⟨lam, k, j⟩, a)))
  have hA : ∀ lam, IsUnit (A lam).det := by
    intro lam
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    refine Ne.isUnit ?_
    convert hdet lam ⟨0, hl⟩ rfl using 2
    ext j' j
    simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_tlPS l _ ⟨0, hl⟩
  let N : ∀ lam, Matrix (Fin (ψ lam).r) (Fin (ψ lam).r) (PowerSeries Ω) := fun lam => (A lam)⁻¹
  have hNA : ∀ lam, N lam * A lam = 1 := fun lam => Matrix.nonsing_inv_mul _ (hA lam)
  let G : GVar ψ nL l → Ω
    | .inl (⟨lam, j', j⟩, a) => PowerSeries.coeff a.1 (N lam j' j)
    | .inr (⟨lam, k, j⟩, a) => PowerSeries.coeff a.1 (-(Matrix.mulVec (N lam) (c lam k)) j)
  have hlinG : ∀ lam, linQ ψ nL l G lam = π.mapMatrix (N lam) := by
    intro lam
    ext j' j
    exact tlQ_coeff l _
  have hlinP : ∀ lam, linQ ψ nL l P lam = π.mapMatrix (A lam) := fun lam => by
    ext j' j; rfl
  have htrG : ∀ lam k, trQ ψ nL l G lam k = fun j => π (-(Matrix.mulVec (N lam) (c lam k)) j) := by
    intro lam k
    funext j
    exact tlQ_coeff l _
  have htrP : ∀ lam k, trQ ψ nL l P lam k = fun j => π (c lam k j) := fun lam k => rfl
  refine ⟨G, gvar_ext ψ nL l (fun lam => ?_) (fun lam k => ?_)⟩
  · rw [linQ_gmul, linQ_one, hlinG, hlinP, ← map_mul, hNA, map_one]
  · rw [trQ_gmul, trQ_one, hlinG, htrG, htrP]
    funext j
    have := (RingHom.map_mulVec π (N lam) (c lam k) j).symm
    simp only [Pi.add_apply, Pi.zero_apply, RingHom.mapMatrix_apply]
    rw [show (fun j => π (c lam k j)) = π ∘ c lam k from rfl, this]
    simp [map_neg]

end TlGroup

/-- Left multiplication maps closures into closures. -/
theorem zcl_gmul_image {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (l : ℕ) (x : GVar ψ nL l → Ω) (T : Set (GVar ψ nL l → Ω)) :
    ∀ p ∈ zcl T, gmul ψ nL l x p ∈ zcl (gmul ψ nL l x '' T) := by
  obtain ⟨F, hF⟩ := gmul_polyR ψ nL l x
  intro p hp
  rw [hF]
  exact zcl_polymap F T _ (fun s hs => by rw [← hF]; exact subset_zcl _ ⟨s, hs, rfl⟩) p hp

theorem zcl_gmul_iter {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (l : ℕ) (x : GVar ψ nL l → Ω) (n : ℕ) (T : Set (GVar ψ nL l → Ω)) :
    ∀ p ∈ zcl T, (gmul ψ nL l x)^[n] p ∈ zcl ((gmul ψ nL l x)^[n] '' T) := by
  induction n with
  | zero => intro p hp; simpa using hp
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ', Function.comp_apply, Set.image_comp]
    exact zcl_gmul_image ψ nL l x _ _ (ih p hp)

/-- Constant blocks multiply: the constant block of `P · Q` is the product of those of `P`, `Q`. -/
theorem gmul_const_block {R : Type*} [CommRing R] (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (nL : Fin ℓ → ℕ) (l : ℕ) (P Q : GVar ψ nL l → R) (lam : Fin ℓ) (a0 : Fin l)
    (ha : a0.1 = 0) :
    (Matrix.of fun j' j : Fin (ψ lam).r => gmul ψ nL l P Q (.inl (⟨lam, j', j⟩, a0))) =
      (Matrix.of fun j' j : Fin (ψ lam).r => P (.inl (⟨lam, j', j⟩, a0))) *
        (Matrix.of fun j' j : Fin (ψ lam).r => Q (.inl (⟨lam, j', j⟩, a0))) := by
  have hl : 0 < l := by have := a0.2; omega
  have ha0 : a0 = ⟨0, hl⟩ := Fin.ext ha
  subst ha0
  ext j' j
  simp [gmul, Matrix.mul_apply, tlMul, finExt, hl]

/-- A left inverse of a point with invertible constant blocks has invertible constant blocks. -/
theorem det_ne_zero_of_left_inv {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (nL : Fin ℓ → ℕ) (l : ℕ) (g p : GVar ψ nL l → Ω) (hg : gmul ψ nL l g p = idPtR ψ nL l 0)
    (lam : Fin ℓ) (a0 : Fin l) (ha : a0.1 = 0) :
    (Matrix.of fun j' j : Fin (ψ lam).r => g (.inl (⟨lam, j', j⟩, a0))).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (gmul_const_block ψ nL l g p lam a0 ha)
  rw [Matrix.det_mul, h0, zero_mul, hg] at h1
  have h2 : (Matrix.of fun j' j : Fin (ψ lam).r =>
      idPtR ψ nL l (0 : CIdx ψ nL × Fin l → Ω) (.inl (⟨lam, j', j⟩, a0))) = 1 := by
    ext j' j
    simp [idPtR, Matrix.one_apply, ha]
  rw [h2, Matrix.det_one] at h1
  exact one_ne_zero h1

/-- In a submonoid `H` closed inside the points with invertible constant blocks (every point of
the Zariski closure with invertible constant blocks lies in `H`), a left inverse (in the full
group) of a point of `H` lies in `H`: the sets `pⁿ H` form a descending chain whose closures
stabilize (Hilbert basis theorem). -/
theorem left_inv_mem {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (l : ℕ) (H : Set (GVar ψ nL l → Ω))
    (hcl : ∀ q ∈ zcl H, (∀ lam (a0 : Fin l), a0.1 = 0 →
      (Matrix.of fun j' j : Fin (ψ lam).r => q (.inl (⟨lam, j', j⟩, a0))).det ≠ 0) → q ∈ H)
    (hone : idPtR ψ nL l 0 ∈ H)
    (hmul : ∀ p ∈ H, ∀ q ∈ H, gmul ψ nL l p q ∈ H) (p : GVar ψ nL l → Ω) (hp : p ∈ H)
    (g : GVar ψ nL l → Ω) (hg : gmul ψ nL l g p = idPtR ψ nL l 0) : g ∈ H := by
  have hlinv : Function.LeftInverse (gmul ψ nL l g) (gmul ψ nL l p) := fun y => by
    rw [← gmul_assoc, hg, gmul_one_left]
  let S : ℕ → Set (GVar ψ nL l → Ω) := fun n => (gmul ψ nL l p)^[n] '' H
  have hS : ∀ n, S (n + 1) ⊆ S n := by
    intro n
    simp only [S]
    rw [Function.iterate_succ, Set.image_comp]
    exact Set.image_mono (by rintro _ ⟨q, hq, rfl⟩; exact hmul p hp q hq)
  let I : ℕ →o Ideal (MvPolynomial (GVar ψ nL l) Ω) :=
    ⟨fun n => MvPolynomial.vanishingIdeal Ω (S n),
      monotone_nat_of_le_succ fun n => MvPolynomial.vanishingIdeal_anti_mono (hS n)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  have hz : zcl (S n) = zcl (S (n + 1)) := by
    have := hn (n + 1) (Nat.le_succ n)
    simp only [I, OrderHom.coe_mk] at this
    simp only [zcl, this]
  have h1 : (gmul ψ nL l p)^[n] (idPtR ψ nL l 0) ∈ zcl (S (n + 1)) :=
    hz ▸ subset_zcl _ ⟨_, hone, rfl⟩
  have h2 := zcl_gmul_iter ψ nL l g (n + 1) _ _ h1
  simp only [S] at h2
  rw [(hlinv.iterate (n + 1)).image_image, Function.iterate_succ_apply',
    hlinv.iterate n, gmul_one_right] at h2
  exact hcl g h2 (det_ne_zero_of_left_inv ψ nL l g p hg)

/-- **Z3 (M). Closure of a subgroup is a subgroup** (§`sec:galois`, "Joint translations": we work
with reduced groups over `Ω`). A subset `H` of the Taylor group `GLset`, closed in it, containing
`1` and stable under `gmul`, is stable under inverses.
Route: every `h ∈ GLset` is invertible in `GLset` (`T_l`-matrices with invertible constant term;
inverse given by polynomials in the entries and `det⁻¹`); left multiplication by `h` is a
homeomorphism of `GLset` (inverse = left multiplication by `h⁻¹`), so `hⁿ H` is a descending chain
of relatively closed sets; their vanishing ideals ascend in the Noetherian ring `MvPolynomial GVar
Ω` (`GVar` finite), and a relatively closed set is `zcl` of itself intersected with `GLset`, so
the chain stabilizes: `hⁿ H = hⁿ⁺¹ H`, hence `H = hH ∋ 1` and `h⁻¹ ∈ H`. -/
theorem zcl_inv {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (l : ℕ) (H : Set (GVar ψ nL l → Ω)) (hcl : zcl H ∩ GLset ψ nL l = H)
    (hone : idPtR ψ nL l 0 ∈ H) (hmul : ∀ p ∈ H, ∀ q ∈ H, gmul ψ nL l p q ∈ H) :
    ∀ p ∈ H, ∃ p' ∈ H, gmul ψ nL l p p' = idPtR ψ nL l 0 ∧
      gmul ψ nL l p' p = idPtR ψ nL l 0 := by
  have hdet : ∀ p ∈ H, p ∈ GLset ψ nL l := fun p hp => by rw [← hcl] at hp; exact hp.2
  intro p hp
  obtain ⟨g, hg⟩ := exists_gmul_left_inv ψ nL l p (hdet p hp)
  have hgH := left_inv_mem ψ nL l H (fun q hq hq' => hcl ▸ ⟨hq, hq'⟩) hone hmul p hp g hg
  obtain ⟨g', hg'⟩ := exists_gmul_left_inv ψ nL l g (hdet g hgH)
  have hpg : p = g' := by
    calc p = gmul ψ nL l (idPtR ψ nL l 0) p := (gmul_one_left ψ nL l p).symm
      _ = gmul ψ nL l (gmul ψ nL l g' g) p := by rw [hg']
      _ = gmul ψ nL l g' (gmul ψ nL l g p) := gmul_assoc ψ nL l _ _ _
      _ = g' := by rw [hg, gmul_one_right]
  refine ⟨g, hgH, ?_, hg⟩
  rw [hpg]
  exact hg'

theorem Htil_inv (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    ∀ p ∈ Htil D K₁ l, ∃ p' ∈ Htil D K₁ l, gmul D.ψ D.nL l p p' = idPtR D.ψ D.nL l 0 ∧
      gmul D.ψ D.nL l p' p = idPtR D.ψ D.nL l 0 :=
  zcl_inv D.ψ D.nL l _ (Htil_closed D K₁ l) (Htil_one D K₁ l) (Htil_mul D K₁ l)

/-- `U` is closed under addition. -/
theorem Uset_add_mem (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) {u v : CIdx D.ψ D.nL × Fin l → OmT Fq} (hu : u ∈ Uset D K₁ l)
    (hv : v ∈ Uset D K₁ l) : u + v ∈ Uset D K₁ l := by
  have := Htil_mul D K₁ l _ hu _ hv
  rwa [gmul_idPtR] at this

/-- **Commutator step** (proof of Proposition `translate`, second paragraph). If `A, B ∈ H̃` have
the same linear part, the difference of their translation parts lies in `U`. -/
theorem Uset_of_same_lin (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) (A B : GVar D.ψ D.nL l → OmT Fq) (hA : A ∈ Htil D K₁ l) (hB : B ∈ Htil D K₁ l)
    (hlin : ∀ i, A (.inl i) = B (.inl i)) :
    (fun i => A (.inr i) - B (.inr i)) ∈ Uset D K₁ l := by
  obtain ⟨B', hB', hBB', -⟩ := Htil_inv D K₁ l B hB
  have hC := Htil_mul D K₁ l A hA B' hB'
  have heq : gmul D.ψ D.nL l A B' = idPtR D.ψ D.nL l (fun i => A (.inr i) - B (.inr i)) := by
    funext i
    rcases i with i | i
    · rw [gmul_inl_congr D.ψ D.nL l A B B' B' hlin (fun _ => rfl), hBB']
      rfl
    · have h1 := gmul_inr_congr D.ψ D.nL l A B B' B' hlin (fun _ => rfl) i
      rw [hBB'] at h1
      have h2 : idPtR D.ψ D.nL l (0 : CIdx D.ψ D.nL × Fin l → OmT Fq) (.inr i) = 0 := rfl
      rw [h2] at h1
      show _ = A (.inr i) - B (.inr i)
      linear_combination h1
  rw [heq] at hC
  exact hC

end Inv

/-! #### Sorried pieces 4-6: Kummer, the central element, invertible Taylor matrices -/

section Central

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-! #### Helpers for Z4 (opus-zp): base change to a finite extension `K₂` -/

/-- Base change of Drinfeld data along an extension `K₀ → F` (helper for Z4, opus-zp). -/
def kx_bcExt {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (ψ : DrinfeldData Fq K₀) (F : Type*) [Field F] [Algebra (RatFunc Fq) F]
    [Algebra K₀ F] [IsScalarTower (RatFunc Fq) K₀ F] : DrinfeldData Fq F where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => algebraMap K₀ F (ψ.κ j)
  κ_alg := fun j => (ψ.κ_alg j).algHom (IsScalarTower.toAlgHom (RatFunc Fq) K₀ F)
  κ_top := (map_ne_zero _).2 ψ.κ_top
  κ_supp := fun j hj => by rw [ψ.κ_supp j hj, map_zero]

theorem kx_bcExt_phi {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (ψ : DrinfeldData Fq K₀) (F : Type*) [Field F] [Algebra (RatFunc Fq) F]
    [Algebra K₀ F] [IsScalarTower (RatFunc Fq) K₀ F] (j : ℕ) :
    (kx_bcExt ψ F).phiCoeffsG j = algebraMap K₀ F (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp only [theta]
    exact IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ F _
  · rfl

theorem kx_addCompG_map {C C' : Type*} [Field C] [Field C'] (f : C →+* C') (Q : ℕ) (a b : ℕ → C)
    (n : ℕ) : f (addCompG Q a b n) = addCompG Q (fun i => f (a i)) (fun i => f (b i)) n := by
  simp [addCompG, map_sum, map_mul, map_pow]

theorem kx_isInterSeq_map {C C' : Type*} [Field C] [Field C'] (f : C →+* C') (Q : ℕ)
    (c c' b : ℕ → C) :
    IsInterSeq Q (fun i => f (c i)) (fun i => f (c' i)) (fun i => f (b i)) ↔
      IsInterSeq Q c c' b := by
  unfold IsInterSeq
  constructor
  · rintro ⟨⟨N, hN⟩, h⟩
    refine ⟨⟨N, fun i hi => f.injective (by rw [map_zero]; exact hN i hi)⟩, funext fun n => ?_⟩
    apply f.injective
    rw [kx_addCompG_map, kx_addCompG_map]
    exact congrFun h n
  · rintro ⟨⟨N, hN⟩, h⟩
    refine ⟨⟨N, fun i hi => by simp only [hN i hi, map_zero]⟩, funext fun n => ?_⟩
    rw [← kx_addCompG_map, ← kx_addCompG_map, h]

theorem kx_evalAdd_map {K Ω K' Ω' : Type*} [Field K] [Field Ω] [Field K'] [Field Ω'] [Algebra K Ω]
    [Algebra K' Ω'] (f : K →+* K') (g : Ω →+* Ω')
    (hfg : ∀ c, g (algebraMap K Ω c) = algebraMap K' Ω' (f c)) (Q : ℕ) (a : ℕ → K) (x : Ω) :
    g (evalAdd Q a x) = evalAdd Q (fun i => f (a i)) (g x) := by
  unfold evalAdd
  have hterm : ∀ i, algebraMap K' Ω' (f (a i)) * g x ^ (Q ^ i) =
      g (algebraMap K Ω (a i) * x ^ (Q ^ i)) := fun i => by
    rw [map_mul, map_pow, hfg]
  simp only [hterm]
  by_cases hfin : (Function.support fun i => algebraMap K Ω (a i) * x ^ (Q ^ i)).Finite
  · exact g.toAddMonoidHom.map_finsum hfin
  · have hfin' : ¬ (Function.support fun i => g (algebraMap K Ω (a i) * x ^ (Q ^ i))).Finite := by
      have : (Function.support fun i => g (algebraMap K Ω (a i) * x ^ (Q ^ i))) =
          Function.support fun i => algebraMap K Ω (a i) * x ^ (Q ^ i) := by
        ext i
        simp only [Function.mem_support, map_ne_zero]
      rwa [this]
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin', map_zero]

/-- `kummer_of_parts` with the proved spanning lemma `kummer_span_proof` (helper, opus-zp). -/
theorem kx_kummer_parts (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hEnd : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (α : Fin d → K₀)
    (hα : ∀ e : Fin d → ℕ → K₀, (∀ i, IsMorphG ψ ψ (e i)) →
      ∑ i, evalAdd (Fintype.card Fq) (e i) (α i) = (0 : K₀) → ∀ i, e i = 0)
    (x : Fin d → ℕ → AlgebraicClosure K₀) (hx : IsDivTowers ψ α x) :
    ∃ b : ℕ, ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
      (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ c < b, y i c = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
        (∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, (fun c => σ (z c)) = z) ∧
        ∀ i, (fun c => σ (x i c) - x i c) = y i := by
  obtain ⟨c₁, hsc⟩ := kummer_scalars hP K₀ hfg ψ hs hEnd
  obtain ⟨N, wv, c₀, hwW, hspan⟩ := kummer_span_proof hP K₀ hfg ψ hs hEnd α hα x hx
  have hwT : ∀ k i, wv k i ∈ TateTower (AlgebraicClosure K₀) ψ := by
    intro k i
    obtain ⟨σ, -, hσ⟩ := hwW k
    rw [← hσ]; exact cocyc_mem hx σ i
  have hmulW : ∀ (a : PowerSeries Fq) (v : Fin d → ℕ → AlgebraicClosure K₀),
      v ∈ cocycImage ψ x →
      (fun i => actPS _ ψ (PowerSeries.X ^ c₁ * a) (v i)) ∈ cocycImage ψ x := by
    intro a v hv
    obtain ⟨γ, hγ⟩ := hsc a
    obtain ⟨δ, hδ, rfl⟩ := hv
    have h1 : cocyc x (γ * δ * γ⁻¹) ∈ cocycImage ψ x := ⟨_, towerKer_conj γ hδ, rfl⟩
    have h2 := cocycImage_add hx h1 (cocycImage_neg hx ⟨δ, hδ, rfl⟩)
    convert h2 using 1
    rw [cocyc_conj hx γ hδ]
    funext i
    have := hγ _ (cocyc_mem hx δ i)
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [this, actPS_add_left, actPS_one]
    abel
  refine ⟨c₀ + c₁, fun y hy hy0 => ?_⟩
  choose y' hy'T hy'0 hy'eq using fun i => tower_div (Ω := AlgebraicClosure K₀) ψ hs c₁ c₀
    (hy i) (hy0 i)
  obtain ⟨a, ha⟩ := hspan y' hy'T hy'0
  have hyW : y ∈ cocycImage ψ x := by
    have hsum := cocycImage_sum hx
      (fun k => fun i => actPS _ ψ (PowerSeries.X ^ c₁ * a k) (wv k i))
      (fun k => hmulW (a k) (wv k) (hwW k))
    convert hsum using 1
    funext i
    rw [← hy'eq i, ha i, actPS_X_pow_sum ψ hs c₁ a (fun k => wv k i) (fun k => hwT k i)]
    simp [Finset.sum_apply]
  obtain ⟨σ, hσ, hσy⟩ := hyW
  exact ⟨σ, hσ, fun i => congrFun hσy i⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- Lemma `kum` over a finite extension `K₂` of `K₀` inside `L̄`, tower form (helper, opus-zp). -/
theorem kx_kummer_ext (hP : H_Pink.{w} Fq) {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (α : Fin d → K₀)
    (hα : ∀ e : Fin d → ℕ → K₀, (∀ i, IsMorphG ψ ψ (e i)) →
      ∑ i, evalAdd (Fintype.card Fq) (e i) (α i) = (0 : K₀) → ∀ i, e i = 0)
    (x : Fin d → ℕ → AlgebraicClosure K₀) (hx : IsDivTowers ψ α x)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] :
    ∃ b : ℕ, ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
      (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < b, y i m = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₂, σ z = z) ∧
        (∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, (fun c => σ (z c)) = z) ∧
        ∀ i, (fun c => σ (x i c) - x i c) = y i := by
  have : IsAlgClosure K₂ (AlgebraicClosure K₀) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K₀) K₂⟩
  have : Module.IsTorsionFree K₂ (AlgebraicClosure K₂) := inferInstance
  have : Module.IsTorsionFree K₂ (AlgebraicClosure K₀) := inferInstance
  set ψ₂ := kx_bcExt ψ K₂ with hψ₂
  let e : AlgebraicClosure K₂ ≃ₐ[K₂] AlgebraicClosure K₀ := IsAlgClosure.equiv K₂ _ _
  have hL : ∀ c : K₀, algebraMap K₀ (AlgebraicClosure K₀) c =
      algebraMap K₂ (AlgebraicClosure K₀) (algebraMap K₀ K₂ c) := fun c =>
    IsScalarTower.algebraMap_apply K₀ K₂ _ c
  have he : ∀ c : K₀, e (algebraMap K₂ (AlgebraicClosure K₂) (algebraMap K₀ K₂ c)) =
      algebraMap K₀ (AlgebraicClosure K₀) c := fun c => by rw [AlgEquiv.commutes, hL]
  have he' : ∀ c : K₀, e.symm (algebraMap K₀ (AlgebraicClosure K₀) c) =
      algebraMap K₂ (AlgebraicClosure K₂) (algebraMap K₀ K₂ c) := fun c => by
    rw [hL, AlgEquiv.commutes]
  have hev : ∀ w : AlgebraicClosure K₀, e.symm (evalAdd (Fintype.card Fq) ψ.phiCoeffsG w) =
      evalAdd (Fintype.card Fq) ψ₂.phiCoeffsG (e.symm w) := by
    intro w
    refine (kx_evalAdd_map (algebraMap K₀ K₂) (e.symm : AlgebraicClosure K₀ →+* AlgebraicClosure K₂)
      (fun c => he' c) _ _ w).trans ?_
    congr 1
    funext j
    exact (kx_bcExt_phi ψ K₂ j).symm
  have htow : ∀ z, z ∈ TateTower (AlgebraicClosure K₀) ψ ↔
      (fun c => e.symm (z c)) ∈ TateTower (AlgebraicClosure K₂) ψ₂ := by
    intro z
    simp only [TateTower, Set.mem_setOf_eq, ← hev]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by rw [h0, map_zero], fun b => by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨e.symm.injective (by rw [h0, map_zero]), fun b => e.symm.injective (h1 b)⟩
  have hfg₂ : (⊤ : IntermediateField (RatFunc Fq) K₂).FG := by
    haveI := IntermediateField.fg_top_iff.1 hfg
    exact IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp (RatFunc Fq) K₀ K₂)
  have hs₂ : ψ₂.s = 1 := hs
  have hphi₂ : ∀ j, algebraMap K₂ (AlgebraicClosure K₀) (ψ₂.phiCoeffsG j) =
      algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j) := fun j => by
    rw [hψ₂, kx_bcExt_phi, ← hL]
  have hdesc : ∀ b : ℕ → K₂, IsInterSeq (Fintype.card Fq) ψ₂.phiCoeffsG ψ₂.phiCoeffsG b →
      ∃ b₀ : ℕ → K₀, IsInterSeq (Fintype.card Fq) ψ.phiCoeffsG ψ.phiCoeffsG b₀ ∧
        ∀ i, b i = algebraMap K₀ K₂ (b₀ i) := by
    intro b hb
    have h1 := (kx_isInterSeq_map (algebraMap K₂ (AlgebraicClosure K₀)) _ _ _ _).2 hb
    simp only [hphi₂] at h1
    have h2 : ∀ i, ∃ c : K₀, algebraMap K₀ (AlgebraicClosure K₀) c =
        algebraMap K₂ (AlgebraicClosure K₀) (b i) := fun i => hHom _ h1 i
    choose b₀ hb₀ using h2
    have hb' : ∀ i, b i = algebraMap K₀ K₂ (b₀ i) := fun i =>
      (algebraMap K₂ (AlgebraicClosure K₀)).injective (by rw [← hb₀, hL])
    refine ⟨b₀, ?_, hb'⟩
    rw [← kx_isInterSeq_map (algebraMap K₀ K₂)]
    have e1 : (fun i => algebraMap K₀ K₂ (ψ.phiCoeffsG i)) = ψ₂.phiCoeffsG := by
      funext i; rw [hψ₂, kx_bcExt_phi]
    have e2 : (fun i => algebraMap K₀ K₂ (b₀ i)) = b := by
      funext i; rw [hb']
    rw [e1, e2]
    exact hb
  have hEnd₂ : ∀ e₂ : ℕ → AlgebraicClosure K₂,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₂ (AlgebraicClosure K₂) (ψ₂.phiCoeffsG j))
        (fun j => algebraMap K₂ (AlgebraicClosure K₂) (ψ₂.phiCoeffsG j)) e₂ →
      ∀ i, e₂ i ∈ Set.range (algebraMap K₂ (AlgebraicClosure K₂)) := by
    intro e₂ h i
    have h1 := (kx_isInterSeq_map (e : AlgebraicClosure K₂ →+* AlgebraicClosure K₀) _ _ _ _).2 h
    have e1 : (fun j => (e : AlgebraicClosure K₂ →+* AlgebraicClosure K₀)
        (algebraMap K₂ (AlgebraicClosure K₂) (ψ₂.phiCoeffsG j))) =
        fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j) := by
      funext j
      rw [hψ₂, kx_bcExt_phi]
      exact he _
    rw [e1] at h1
    obtain ⟨c, hc⟩ := hHom _ h1 i
    refine ⟨algebraMap K₀ K₂ c, e.injective ?_⟩
    rw [he]
    exact hc
  have hα₂ : ∀ e₂ : Fin d → ℕ → K₂, (∀ i, IsMorphG ψ₂ ψ₂ (e₂ i)) →
      ∑ i, evalAdd (Fintype.card Fq) (e₂ i) (algebraMap K₀ K₂ (α i)) = (0 : K₂) →
      ∀ i, e₂ i = 0 := by
    intro e₂ he₂ hsum
    choose b₀ hb₀ hb₀' using fun i => hdesc (e₂ i) (he₂ i).2.2
    have hm : ∀ i, IsMorphG ψ ψ (b₀ i) := fun i => ⟨hs, hs, hb₀ i⟩
    have hz := hα b₀ hm (by
      apply (algebraMap K₀ K₂).injective
      rw [map_sum, map_zero, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kx_evalAdd_map (algebraMap K₀ K₂) (algebraMap K₀ K₂) (fun c => by simp)]
      congr 1
      funext n
      exact (hb₀' i n).symm)
    intro i
    funext n
    rw [hb₀' i n, hz i]
    simp
  let x₂ : Fin d → ℕ → AlgebraicClosure K₂ := fun i c => e.symm (x i c)
  have hx₂ : IsDivTowers ψ₂ (fun i => algebraMap K₀ K₂ (α i)) x₂ := by
    refine ⟨fun i => ?_, fun i b => ?_⟩
    · show evalAdd _ _ (e.symm (x i 0)) = _
      rw [← hev, hx.1 i, he']
    · show evalAdd _ _ (e.symm (x i (b + 1))) = e.symm (x i b)
      rw [← hev, hx.2 i b]
  obtain ⟨b, hb⟩ := kx_kummer_parts hP K₂ hfg₂ ψ₂ hs₂ hEnd₂ _ hα₂ x₂ hx₂
  refine ⟨b, fun y hy hy0 => ?_⟩
  obtain ⟨σ', hσ'T, hσ'x⟩ := hb (fun i c => e.symm (y i c)) (fun i => (htow _).1 (hy i))
    (fun i m hm => by simp only [hy0 i m hm, map_zero])
  let σ₂ : AlgebraicClosure K₀ ≃ₐ[K₂] AlgebraicClosure K₀ := (e.symm.trans σ').trans e
  refine ⟨σ₂.restrictScalars K₀, fun z hz => ?_, fun z hz => ?_, fun i => ?_⟩
  · show e (σ' (e.symm z)) = z
    have : z = algebraMap K₂ (AlgebraicClosure K₀) ⟨z, hz⟩ := rfl
    rw [this, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
  · funext c
    show e (σ' (e.symm (z c))) = z c
    have : σ' (e.symm (z c)) = e.symm (z c) := congrFun (hσ'T _ ((htow z).1 hz)) c
    rw [this, e.apply_symm_apply]
  · funext c
    show e (σ' (e.symm (x i c))) - x i c = y i c
    have h := congrFun (hσ'x i) c
    apply e.symm.injective
    rw [map_sub, e.symm_apply_apply]
    exact h

/-- **Z4-1 (M-L). Lemma `kum` over a finite extension, tower form** (helper for Z4, opus-zp).
Route: `kummer_of_parts` with `kummer_span_proof` applied over the finitely generated field `K₂`
(base change `ψ_{K₂}` of `ψ_λ`; `AlgebraicClosure K₀ ≅ AlgebraicClosure K₂` over `K₂`
(`IsAlgClosure.equiv`); `hEnd` over `K₂` from `hHom`; `hα` over `K₂` since all endomorphisms are
defined over `K₀`), transported back along the isomorphism. -/
theorem kummer_tower_ext (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (lam : Fin ℓ) :
    ∃ b : ℕ, ∀ y : Fin (D.nL lam) → ℕ → AlgebraicClosure K₀,
      (∀ k, y k ∈ TateTower (AlgebraicClosure K₀) (D.ψ lam)) → (∀ k, ∀ m < b, y k m = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₂, σ z = z) ∧
        (∀ z ∈ TateTower (AlgebraicClosure K₀) (D.ψ lam), (fun c => σ (z c)) = z) ∧
        ∀ k, (fun c => σ (D.x lam k c) - D.x lam k c) = y k :=
  kx_kummer_ext hP D.hfg (D.ψ lam) (D.hs lam) (D.hHom lam lam) (D.α lam) (D.hα lam) (D.x lam)
    ⟨D.hx0 lam, D.hx lam⟩ K₂

/-- Low levels of a combination with coefficients in `T^b O` vanish (helper for Z4, opus-zp). -/
theorem tateComb_low (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α : Fin r → PowerSeries Fq) (b : ℕ) (hα : ∀ j, ∀ m < b, PowerSeries.coeff m (α j) = 0) :
    ∀ m < b, tateComb ψ ω α m = 0 := by
  intro m hm
  simp only [tateComb, Finset.sum_apply, actPS]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
  rw [hα j i (by simp at hi; omega)]
  simp

/-- **Z4 (M-L). Lemma `kum` over a finite extension, in Galois-point form** (§`sec:galois`, Lemma
`kum`, "This holds after any finite extension of `K`"). For each `λ` there is `b` such that every
`O`-valued translation vector in `t^b O^{N_λ}` is the cocycle of some `σ ∈ Aut(L̄/K₂)` acting
trivially on the Tate module of `ψ_λ`. Route: `kummer` (`PhaseCJoint`, via `kummer_of_parts`)
applied over the finitely generated field `K₂` (`L̄ = AlgebraicClosure K₀` is an algebraic closure
of `K₂`; `hEnd` over `K₂` from `hHom`, and `hα` over `K₂` since all endomorphisms are defined over
`K₀`); then translate towers into coordinates (`tateComb`, uniqueness of coordinates as in
`galPt_mul`): `ρ_λ(σ) = 1` and `c_{λk}(σ) = c_k`. -/
theorem kummer_galPt (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (lam : Fin ℓ) :
    ∃ b : ℕ, ∀ c : Fin (D.nL lam) × Fin (D.ψ lam).r → PowerSeries Fq,
      (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₂, σ z = z) ∧
        (∀ j' j, rhoG (D.ψ lam) (D.ω lam) σ j' j = if j' = j then 1 else 0) ∧
        ∀ k j, cocG (D.ψ lam) (D.ω lam) (D.x lam k) σ j = c (k, j) := by
  obtain ⟨b, hb⟩ := kummer_tower_ext hP D K₂ lam
  refine ⟨b, fun c hc => ?_⟩
  obtain ⟨σ, hσK, hσT, hσx⟩ := hb (fun k => tateComb (D.ψ lam) (D.ω lam) (fun j => c (k, j)))
    (fun k => tateComb_mem _ _ (D.hω lam) _)
    (fun k => tateComb_low _ _ _ b fun j => hc (k, j))
  refine ⟨σ, hσK, fun j' j => ?_, fun k j => ?_⟩
  · unfold rhoG
    rw [hσT _ (D.hω lam j), tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam)
      (tateComb_single (D.ψ lam) (D.ω lam) j)]
  · unfold cocG
    rw [hσx k, tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam) rfl]

/-! #### Helpers for Z5 (opus-zc): the split of `exists_central`

`exists_central` is assembled from the abstract algebraic group input
`Central.exists_central_lift` (L, `PhaseCCentral.lean`), the one-module closure
`linQ_closure_alg` (M-L, below) and proved glue (`gmul_poly`, `mem_GLset_iff_isUnit`, the
`p`-power step `Central.add_pow_central`, `Central.pow_eq_zero_of_mem_span_X`). No finite
extension is needed (`K₂ = K₁`): the identity component is handled inside the abstract lemma. -/

/-! ##### Split of `linQ_closure_alg`: the algebra `𝒜_λ` as a centralizer -/

/-- Matrices in the Tate basis `ω_λ` of the endomorphisms of `ψ_λ` over `K₀`
(`e ω_j = ∑_{j'} M_{j'j} · ω_{j'}`). -/
def endMats (D : TData Fq K₀ ℓ) (lam : Fin ℓ) :
    Set (Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) :=
  {M | ∃ e : ℕ → K₀, IsMorphG (D.ψ lam) (D.ψ lam) e ∧ ∀ j,
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (D.ω lam j) =
      tateComb (D.ψ lam) (D.ω lam) (fun j' => M j' j)}

/-- Coordinates in `Ω` of the Taylor expansion `J(f) = ∑_a 𝒟^{[a]} f ε^a` of `f ∈ O`. -/
def taylorCo (l : ℕ) (f : PowerSeries Fq) : Fin l → OmT Fq :=
  fun a => toOm Fq (HahnSeries.ofPowerSeries ℤ Fq (hasse a.1 f))

/-- Taylor expansion of a matrix over `O`, entrywise, in `M_r(T_l)`. -/
def taylorMat {r : ℕ} (l : ℕ) (M : Matrix (Fin r) (Fin r) (PowerSeries Fq)) :
    Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l) :=
  Matrix.of fun j' j => tlQ l (taylorCo l (M j' j))

/-- `𝒜_λ`: the centralizer in `M_r(T_l)` of the Taylor images of the endomorphisms of `ψ_λ`
(equal to the `T_l`-span of the Taylor image of `End_{E_T}(V_{ψ_λ})`). -/
def algLam (D : TData Fq K₀ ℓ) (l : ℕ) (lam : Fin ℓ) :
    Subalgebra (TlQ (OmT Fq) l) (Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (TlQ (OmT Fq) l)) :=
  Subalgebra.centralizer _ (taylorMat l '' endMats D lam)

theorem linQ_galPt (D : TData Fq K₀ ℓ) (l : ℕ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) :
    linQ D.ψ D.nL l (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) lam =
      taylorMat l (Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ)) :=
  rfl

theorem hasse_add' {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasse a (f + g) = hasse a f + hasse a g := by
  ext b
  simp [hasse, mul_add]

theorem hasse_sum' {R : Type*} [CommRing R] (a : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries R) : hasse a (∑ i ∈ s, f i) = ∑ i ∈ s, hasse a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasse_apply_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hasse_add', ih]

theorem taylorCo_mul (l : ℕ) (f g : PowerSeries Fq) (a : Fin l) :
    taylorCo l (f * g) a = tlMul l (taylorCo l f) (taylorCo l g) a := by
  simp only [taylorCo, tlMul, hasse_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < l := by have := Finset.mem_range.1 hi; omega
  have hi'' : a.1 - i < l := by omega
  simp only [finExt, hi', hi'', dite_true]
  rfl

theorem taylorCo_sum (l : ℕ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries Fq) :
    taylorCo l (∑ i ∈ s, f i) = fun a => ∑ i ∈ s, taylorCo l (f i) a := by
  funext a
  simp only [taylorCo, hasse_sum', map_sum]

/-- `taylorMat` is multiplicative (`hasse_mul`). -/
theorem taylorMat_mul {r : ℕ} (l : ℕ) (A B : Matrix (Fin r) (Fin r) (PowerSeries Fq)) :
    taylorMat l (A * B) = taylorMat l A * taylorMat l B := by
  ext j' j
  simp only [taylorMat, Matrix.of_apply, Matrix.mul_apply]
  rw [taylorCo_sum, ← tlQ_sum_tlMul]
  congr 1
  funext a
  exact Finset.sum_congr rfl fun i _ => taylorCo_mul l _ _ a

/-- `σ ω_j = ∑_{j'} ρ_{j'j} ω_{j'}`. -/
theorem tateComb_rhoG (D : TData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (lam : Fin ℓ) (j : Fin (D.ψ lam).r) :
    tateComb (D.ψ lam) (D.ω lam) (fun i => rhoG (D.ψ lam) (D.ω lam) σ i j) =
      fun b => σ (D.ω lam j b) := by
  obtain ⟨α, hα⟩ := tate_repr (D.ψ lam) (D.hs lam) (D.ω lam) (D.hω lam) (D.hωb lam) _
    (tateTower_galois (D.ψ lam) _ (D.hω lam j) σ)
  have h := tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam) hα
  have : (fun i => rhoG (D.ψ lam) (D.ω lam) σ i j) = α := h
  rw [this, hα]

/-- **Z5a-1' (M). Galois matrices commute with endomorphism matrices over `O`.** Route: for
`M ∈ endMats` with endomorphism `e` (coefficients in `K₀`), `σ` commutes with `mapPoly e`, and
`mapPoly e` commutes with `actPS` and is additive on towers; so `σ(e ω_j) = e(σ ω_j)` computed in
coordinates gives `∑ ρ_{j'i} M_{ij} = ∑ M_{j'i} ρ_{ij}` by uniqueness of Tate coordinates
(`tateCoord_eq`, from `hωb`). -/
theorem rhoG_endMats_comm (D : TData Fq K₀ ℓ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (lam : Fin ℓ)
    (M : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) (hM : M ∈ endMats D lam) :
    M * Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ) = Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ) * M := by
  obtain ⟨e, he, hMe⟩ := hM
  have hs := D.hs lam
  have h1 : ∀ j, (fun b => σ (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (D.ω lam j) b)) =
      tateComb (D.ψ lam) (D.ω lam)
        (fun k => ∑ i, rhoG (D.ψ lam) (D.ω lam) σ k i * M i j) := by
    intro j
    rw [hMe j, tateComb_galois]
    simp_rw [← tateComb_rhoG D σ lam, actPS_tateComb (D.ψ lam) (D.ω lam) (D.hω lam)]
    rw [tateComb_finset_sum]
    congr 1
    funext k
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∀ j, (fun b => σ (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (D.ω lam j) b)) =
      tateComb (D.ψ lam) (D.ω lam)
        (fun k => ∑ i, M k i * rhoG (D.ψ lam) (D.ω lam) σ i j) := by
    intro j
    rw [mapPoly_galois (D.ψ lam) he, ← tateComb_rhoG D σ lam,
      mapPoly_tateComb (D.ψ lam) hs he]
    simp_rw [hMe, actPS_tateComb (D.ψ lam) (D.ω lam) (D.hω lam)]
    rw [tateComb_finset_sum]
    congr 1
    funext k
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine Matrix.ext fun k j => ?_
  have h := tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam) (h1 j).symm
  have h' := tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam) (h2 j).symm
  have := congrFun (h.symm.trans h') k
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact this.symm

/-- **Z5a-1 (M). Galois matrices commute with endomorphisms, after Taylor expansion.** Route:
`ρ(σ) M = M ρ(σ)` over `O` (`σ` commutes with `mapPoly e` since `e` has coefficients in `K₀`, and
`e` commutes with `actPS`; uniqueness of Tate coordinates from `hωb` as in `galPt_mul`), then
`taylorMat` is multiplicative (`hasse_mul`, `tlQ_sum_tlMul`). -/
theorem taylorMat_rhoG_comm (D : TData Fq K₀ ℓ) (l : ℕ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (lam : Fin ℓ)
    (M : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) (hM : M ∈ endMats D lam) :
    taylorMat l M * taylorMat l (Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ)) =
      taylorMat l (Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ)) * taylorMat l M := by
  rw [← taylorMat_mul, ← taylorMat_mul, rhoG_endMats_comm D σ lam M hM]

/-! ##### Helpers for `taylorMat_dense` and `algLam_split` (opus-cm)

Kernels commute with the base change `Frac O → T_l` induced by the Taylor map `J`, so `𝒜_λ` is
spanned by Taylor images of integral centralizer matrices. -/

/-- A generalized inverse of a linear map over a field: `f ∘ g ∘ f = f`. -/
theorem exists_linMap_genInv {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) : ∃ g : W →ₗ[F] V, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hinj : LinearMap.ker (f ∘ₗ D.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have : (x : V) ∈ LinearMap.ker f ⊓ D := ⟨hx, x.2⟩
    rw [hD.inf_eq_bot] at this
    exact Subtype.ext ((Submodule.mem_bot F).1 this)
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨D.subtype ∘ₗ h, LinearMap.ext fun x => ?_⟩
  have hx : x ∈ LinearMap.ker f ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨k, hk, d, hd, rfl⟩ := Submodule.mem_sup.1 hx
  have hfk : f k = 0 := hk
  have := LinearMap.congr_fun hh ⟨d, hd⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at this
  have e1 : f (k + d) = f d := by rw [map_add, hfk, zero_add]
  simp only [LinearMap.comp_apply]
  rw [e1, this]
  rfl

open Matrix in
/-- Kernels commute with base change along a ring map out of a field (finite rows). -/
theorem exists_kerProj_fin {F A : Type*} [Field F] [CommRing A] (ι : F →+* A) {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (L : Matrix m n F) :
    ∃ P : Matrix n n F, L * P = 0 ∧ ∀ v : n → A, L.map ι *ᵥ v = 0 → v = P.map ι *ᵥ v := by
  classical
  obtain ⟨g, hg⟩ := exists_linMap_genInv (Matrix.toLin' L)
  set G := LinearMap.toMatrix' g
  have hLGL : L * G * L = L := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact hg
  refine ⟨1 - G * L, by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hLGL, sub_self],
    fun v hv => ?_⟩
  rw [Matrix.map_sub _ (map_sub ι), Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.map_mul,
    Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]

open Matrix in
/-- Kernels commute with base change along a ring map out of a field (arbitrary rows). -/
theorem exists_kerProj {F A : Type*} [Field F] [CommRing A] (ι : F →+* A) {m n : Type*}
    [Fintype n] [DecidableEq n] (L : Matrix m n F) :
    ∃ P : Matrix n n F, (∀ i, Matrix.vecMul (L i) P = 0) ∧
      ∀ v : n → A, (∀ i, dotProduct (L.map ι i) v = 0) → v = P.map ι *ᵥ v := by
  classical
  obtain ⟨b, hbR, hspan, hli⟩ := exists_linearIndependent F (Set.range L)
  haveI : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  let L' : Matrix b n F := fun x => x.1
  obtain ⟨P, hP, hPv⟩ := exists_kerProj_fin ι L'
  refine ⟨P, fun i => ?_, fun v hv => hPv v ?_⟩
  · have hb : b ⊆ LinearMap.ker (Matrix.vecMulLinear P) := by
      intro x hx
      show Matrix.vecMul x P = 0
      funext j
      have h := congrFun (congrFun hP ⟨x, hx⟩) j
      rw [Matrix.mul_apply] at h
      simpa [Matrix.vecMul, dotProduct] using h
    have hi : L i ∈ Submodule.span F b := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.span_le.2 hb) hi
  · funext x
    obtain ⟨i, hi⟩ := hbR x.2
    have := hv i
    simp only [Matrix.mulVec, Pi.zero_apply]
    convert this using 2
    funext j
    rw [Matrix.map_apply, Matrix.map_apply]
    show ι ((x : n → F) j) = ι (L i j)
    rw [hi]


theorem hasse_zero_eq {R : Type*} [CommRing R] (f : PowerSeries R) : hasse 0 f = f := by
  ext b
  simp [hasse]

/-- The Taylor map `J : O → T_l`, `f ↦ ∑_a 𝒟^{[a]} f ε^a`, as a ring map. -/
def taylorJ (l : ℕ) : PowerSeries Fq →+* TlQ (OmT Fq) l where
  toFun f := tlQ l (taylorCo l f)
  map_one' := by
    rw [← tlQ_delta]
    congr 1
    funext a
    simp only [taylorCo, hasse_one]
    split_ifs <;> simp
  map_mul' f g := by
    have : taylorCo l (f * g) = fun a => ∑ _i ∈ ({()} : Finset Unit),
        tlMul l (taylorCo l f) (taylorCo l g) a := by
      funext a
      simp [taylorCo_mul]
    rw [this, tlQ_sum_tlMul]
    simp
  map_zero' := by
    rw [← tlQ_zero]
    congr 1
    funext a
    simp [taylorCo, hasse_apply_zero]
  map_add' f g := by
    rw [← tlQ_add]
    congr 1
    funext a
    simp [taylorCo, hasse_add']

theorem taylorJ_apply (l : ℕ) (f : PowerSeries Fq) :
    taylorJ l f = tlQ l (taylorCo l f) := rfl

theorem taylorMat_eq_map {r : ℕ} (l : ℕ) (M : Matrix (Fin r) (Fin r) (PowerSeries Fq)) :
    taylorMat l M = M.map (taylorJ l) := rfl

theorem taylorCo_add (l : ℕ) (f g : PowerSeries Fq) (a : Fin l) :
    taylorCo l (f + g) a = taylorCo l f a + taylorCo l g a := by
  simp [taylorCo, hasse_add']

/-- Nonzero elements of `O` have invertible Taylor images. -/
theorem isUnit_taylorJ (l : ℕ) {f : PowerSeries Fq} (hf : f ≠ 0) : IsUnit (taylorJ l f) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · haveI : Subsingleton (TlQ (OmT Fq) 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    exact isUnit_of_subsingleton _
  · rw [taylorJ_apply, tlQ]
    refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show (0 : ℕ) = (⟨0, hl⟩ : Fin l).1 from rfl, coeff_tlPS]
    simp only [taylorCo, hasse_zero_eq]
    rw [map_ne_zero]
    intro h
    exact hf (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Fq) (by rw [map_zero]; simpa using h))

/-- Coefficient form of the commutator `C M - M C`. -/
theorem sum_commCoeff {R : Type*} [CommRing R] {r : ℕ} (M C : Matrix (Fin r) (Fin r) R)
    (p q : Fin r) :
    ∑ x : Fin r × Fin r, ((if x.1 = p then M x.2 q else 0) - (if x.2 = q then M p x.1 else 0)) *
      C x.1 x.2 = (C * M - M * C) p q := by
  simp only [Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (f := fun x y => if y = q then M p x * C x y else 0)]
  simp [Finset.sum_ite_eq', mul_comm]

theorem tlQ_surjective {R : Type*} [CommRing R] (l : ℕ) (z : TlQ R l) : ∃ w, tlQ l w = z := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨_, tlQ_coeff l φ⟩

/-- **`𝒜_λ` is spanned by Taylor images of integral centralizer matrices**: there are finitely
many matrices `d k` over `O` commuting with the endomorphism matrices such that every element of
`𝒜_λ` is a `T_l`-combination of their Taylor images (kernels commute with the base change
`Frac O → T_l` induced by `J`). -/
theorem algLam_decomp (D : TData Fq K₀ ℓ) (l : ℕ) (lam : Fin ℓ) :
    ∃ d : Fin (D.ψ lam).r × Fin (D.ψ lam).r →
        Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq),
      (∀ k, ∀ M ∈ endMats D lam, M * d k = d k * M) ∧
      ∀ X ∈ algLam D l lam, ∃ y : Fin (D.ψ lam).r × Fin (D.ψ lam).r → TlQ (OmT Fq) l,
        X = ∑ k, y k • taylorMat l (d k) := by
  classical
  set r := (D.ψ lam).r
  let O := PowerSeries Fq
  let F := FractionRing O
  have hu : ∀ y : nonZeroDivisors O, IsUnit (taylorJ l (y : O)) := fun y =>
    isUnit_taylorJ l (nonZeroDivisors.coe_ne_zero y)
  let ι : F →+* TlQ (OmT Fq) l := IsLocalization.lift hu
  have hι : ∀ x : O, ι (algebraMap O F x) = taylorJ l x := IsLocalization.lift_eq hu
  let coefM : Matrix (Fin r) (Fin r) O → (Fin r × Fin r) → (Fin r × Fin r) → O :=
    fun M pq x => (if x.1 = pq.1 then M x.2 pq.2 else 0) - (if x.2 = pq.2 then M pq.1 x.1 else 0)
  let L : Matrix (endMats D lam × (Fin r × Fin r)) (Fin r × Fin r) F :=
    fun i x => algebraMap O F (coefM i.1.1 i.2 x)
  obtain ⟨P, hProw, hPv⟩ := exists_kerProj ι L
  -- clear denominators
  obtain ⟨δ, hδ⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
    (Finset.univ : Finset ((Fin r × Fin r) × (Fin r × Fin r))) (fun x => P x.1 x.2)
  have hint : ∀ x : (Fin r × Fin r) × (Fin r × Fin r), ∃ a : O,
      algebraMap O F a = (δ : O) • P x.1 x.2 := fun x => hδ x (Finset.mem_univ _)
  choose d' hd' using hint
  let d : Fin r × Fin r → Matrix (Fin r) (Fin r) O := fun k i j => d' ((i, j), k)
  have hδ0 : (δ : O) ≠ 0 := nonZeroDivisors.coe_ne_zero δ
  have hgenF : ∀ (M : Matrix (Fin r) (Fin r) O)
      (C : Matrix (Fin r) (Fin r) F) (pq : Fin r × Fin r),
      ∑ x, algebraMap O F (coefM M pq x) * C x.1 x.2 =
        (C * M.map (algebraMap O F) - M.map (algebraMap O F) * C) pq.1 pq.2 := by
    intro M C pq
    rw [← sum_commCoeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [coefM, map_sub, apply_ite (algebraMap O F), map_zero, Matrix.map_apply]
  have hgenT : ∀ (M : Matrix (Fin r) (Fin r) O)
      (C : Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l)) (pq : Fin r × Fin r),
      ∑ x, taylorJ l (coefM M pq x) * C x.1 x.2 =
        (C * M.map (taylorJ l) - M.map (taylorJ l) * C) pq.1 pq.2 := by
    intro M C pq
    rw [← sum_commCoeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [coefM, map_sub, apply_ite (taylorJ l), map_zero, Matrix.map_apply]
  refine ⟨d, fun k M hM => ?_, fun X hX => ?_⟩
  · apply Matrix.map_injective (IsFractionRing.injective O F)
    show (M * d k).map (algebraMap O F) = (d k * M).map (algebraMap O F)
    rw [Matrix.map_mul, Matrix.map_mul]
    have hdk : (d k).map (algebraMap O F) = (δ : O) • Matrix.of fun i j => P (i, j) k := by
      ext i j
      rw [Matrix.smul_apply, Matrix.of_apply]
      exact hd' ((i, j), k)
    rw [hdk, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [eq_comm, ← sub_eq_zero]
    ext p q
    have := congrFun (hProw (⟨M, hM⟩, (p, q))) k
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, L] at this
    have h2 := hgenF M (Matrix.of fun i j => P (i, j) k) (p, q)
    simp only [Matrix.of_apply, Prod.mk.eta] at h2
    rw [Matrix.zero_apply, ← h2]
    exact this
  · rw [algLam, Subalgebra.mem_centralizer_iff] at hX
    have hv := hPv (fun x => X x.1 x.2) (fun i => by
      have h := hX _ ⟨i.1.1, i.1.2, rfl⟩
      show ∑ x, ι (algebraMap O F (coefM i.1.1 i.2 x)) * X x.1 x.2 = 0
      simp only [hι]
      rw [hgenT i.1.1 X i.2, ← taylorMat_eq_map, h, sub_self]
      rfl)
    obtain ⟨u, hu'⟩ := isUnit_taylorJ l hδ0
    refine ⟨fun k => (↑u⁻¹ : TlQ (OmT Fq) l) * X k.1 k.2, ?_⟩
    ext i j
    have := congrFun hv (i, j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this
    rw [this, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : taylorMat l (d k) i j = ↑u * ι (P (i, j) k) := by
      rw [taylorMat_eq_map, Matrix.map_apply, ← hι, hd', Algebra.smul_def, map_mul, hι, hu']
    rw [Matrix.smul_apply, h1, smul_eq_mul]
    have hinv : (↑u⁻¹ : TlQ (OmT Fq) l) * ↑u = 1 := Units.inv_mul u
    linear_combination (-(X k.1 k.2 * ι (P (i, j) k))) * hinv

/-! ##### Split of `algLam_split` (opus-cm)

`algLam_split` is assembled from three pieces: the endomorphism matrices commute
(`endMats_comm`, from `isMorphG_endo_comm`), each is annihilated by a polynomial over `O` that is
separable over `K_T` (`endMats_sep`, Drinfeld input: `hsep`), and the pure algebra statement
`centralizer_isSplitAlg` (a commuting family of matrices over `O` with separable annihilators has a
split centralizer after Taylor expansion: Hensel over `T_l`). -/

open Matrix in
/-- An endomorphism matrix acts on Tate coordinates. -/
theorem endMats_act (D : TData Fq K₀ ℓ) (lam : Fin ℓ)
    {M : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)} (hM : M ∈ endMats D lam) :
    ∃ e : ℕ → K₀, IsMorphG (D.ψ lam) (D.ψ lam) e ∧ ∀ α, mapPoly (Fq := Fq)
      (AlgebraicClosure K₀) e (tateComb (D.ψ lam) (D.ω lam) α) =
        tateComb (D.ψ lam) (D.ω lam) (M *ᵥ α) := by
  obtain ⟨e, he, hMe⟩ := hM
  refine ⟨e, he, fun α => ?_⟩
  rw [mapPoly_tateComb (D.ψ lam) (D.hs lam) he]
  simp_rw [hMe, actPS_tateComb (D.ψ lam) (D.ω lam) (D.hω lam)]
  rw [tateComb_finset_sum]
  congr 1
  funext k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Matrix in
/-- **The endomorphism matrices commute** (endomorphisms of `ψ_λ` commute,
`isMorphG_endo_comm`; matrices by uniqueness of Tate coordinates). PROVED via opus-ts1's
`hasTateMat_comm` (`PhaseCTwistsep`). -/
theorem endMats_comm (D : TData Fq K₀ ℓ) (lam : Fin ℓ) :
    ∀ M ∈ endMats D lam, ∀ N ∈ endMats D lam, M * N = N * M := by
  rintro M ⟨e, he, hMe⟩ N ⟨e', he', hNe⟩
  exact hasTateMat_comm (D.hs lam) (D.hω lam) (D.hωb lam) he he' hMe hNe

/-- **Separable annihilators of the endomorphism matrices** (PROVED via opus-ts1's
`hasTateMat_annihilator_sep`, `PhaseCTwistsep`) (§`sec:galois`, "`E_T` is
separable"). Route: for `M ∈ endMats` with endomorphism `e`, `d e = e 0 ∈ endField ψ_λ` is separable
over `k` (`hsep`); let `P_A ∈ 𝔽_q[T][x]` be its minimal polynomial over `k` with denominators
cleared. `P_A(e) = ∑ a_i(ψ_T) ∘ e^{∘i}` is an endomorphism (`isMorphG_add`, `isMorphG_comp_any`,
`isMorphG_phiPow`) with differential `P_A(θ)(d e) = 0`, hence `P_A(e) = 0`
(`IsMorphG.coeff_zero_ne_zero`). The matrix map `End → M_r(O)` is a ring map sending `ψ_T` to `t`
(`actPS` of `X`, uniqueness of Tate coordinates), so `P(M) = 0` for `P = P_A(T ↦ t) ∈ O[x]`, whose
image in `K_T[x]` is separable (`Polynomial.Separable.map` along `k → Frac O`, `T ↦ t`). -/
theorem endMats_sep (D : TData Fq K₀ ℓ) (lam : Fin ℓ) :
    ∀ M ∈ endMats D lam, ∃ P : Polynomial (PowerSeries Fq),
      (P.map (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).Separable ∧
        Polynomial.aeval M P = 0 := by
  rintro M ⟨e, he, hMe⟩
  exact hasTateMat_annihilator_sep (D.hs lam) (D.hsep lam) (D.hω lam) (D.hωb lam) he hMe

/-! ##### Helpers for `exists_idempotents_of_sep` and `isSplitAlg_of_idempotents` (opus-cs)

`poly_eq_zero_of_unit_roots` and `exists_lagrange_idempotents` are opus-cm's (scratch, copied). -/

/-- A matrix commutes with the block indicator diagonals iff it is block diagonal. -/
theorem blockDiag_iff_comm_diag {R : Type*} [CommRing R] {r d : ℕ} {s : Fin d → ℕ}
    (eq : Fin r ≃ Σ j, Fin (s j)) (N : Matrix (Fin r) (Fin r) R) :
    (∀ a, Matrix.diagonal (fun i => if (eq i).1 = a then (1 : R) else 0) * N =
        N * Matrix.diagonal (fun i => if (eq i).1 = a then (1 : R) else 0)) ↔
      ∃ B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R,
        N = Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) := by
  classical
  constructor
  · intro h
    have h0 : ∀ i k, (eq i).1 ≠ (eq k).1 → N i k = 0 := by
      intro i k hik
      have := congrFun (congrFun (h (eq i).1) i) k
      simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hik] using this
    refine ⟨fun j => Matrix.of fun x y => N (eq.symm ⟨j, x⟩) (eq.symm ⟨j, y⟩), ?_⟩
    have h0' : ∀ u v : Σ j, Fin (s j), u.1 ≠ v.1 → N (eq.symm u) (eq.symm v) = 0 :=
      fun u v huv => h0 _ _ (by simpa using huv)
    ext i k
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    conv_lhs => rw [← eq.symm_apply_apply i, ← eq.symm_apply_apply k]
    generalize eq i = u
    generalize eq k = v
    rcases u with ⟨j, x⟩
    rcases v with ⟨j', y⟩
    by_cases hj : j = j'
    · subst hj
      simp [Matrix.blockDiagonal'_apply]
    · rw [h0' _ _ hj]
      simp [Matrix.blockDiagonal'_apply, hj]
  · rintro ⟨B, rfl⟩ a
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    generalize eq i = u
    generalize eq k = v
    rcases u with ⟨j, x⟩
    rcases v with ⟨j', y⟩
    by_cases hj : j = j'
    · subst hj
      simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, hj]

/-- `T_l` is nontrivial for `l > 0`. -/
theorem tl_nontrivial {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) : Nontrivial (Central.Tl Ω l) := by
  refine Ideal.Quotient.nontrivial_iff.2 ?_
  rw [Ne, Ideal.span_singleton_eq_top]
  intro h
  have := PowerSeries.isUnit_iff_constantCoeff.1 h
  simp [hl.ne'] at this

/-- `T_l` is local for `l > 0`. -/
theorem tl_isLocalRing {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) :
    IsLocalRing (Central.Tl Ω l) := by
  letI := tl_nontrivial (Ω := Ω) hl
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

open Matrix Module in
/-- Block form for a complete family of orthogonal idempotents indexed by `Fin d`, over a local
ring `T`. -/
theorem isSplit_of_idempotents_local {T : Type*} [CommRing T] [IsLocalRing T] {r d : ℕ}
    (e : Fin d → Matrix (Fin r) (Fin r) T)
    (horth : ∀ a b, e a * e b = if a = b then e a else 0) (hsum : ∑ a, e a = 1) :
    ∃ (s : Fin d → ℕ) (eq : Fin r ≃ Σ j, Fin (s j)) (Q : Matrix (Fin r) (Fin r) T),
      IsUnit Q.det ∧ ∀ M : Matrix (Fin r) (Fin r) T, (∀ a, e a * M = M * e a) ↔
        ∃ B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) T,
          M = Q * Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) * Q⁻¹ := by
  classical
  let V := Fin r → T
  let W : Fin d → Submodule T V := fun a => LinearMap.range (Matrix.mulVecLin (e a))
  have hee : ∀ a b (v : V), e a *ᵥ (e b *ᵥ v) = if a = b then e a *ᵥ v else 0 := by
    intro a b v
    rw [Matrix.mulVec_mulVec, horth]
    by_cases h : a = b <;> simp [h]
  have hW : ∀ a b (w : V), w ∈ W b → e a *ᵥ w = if a = b then w else 0 := by
    rintro a b _ ⟨v, rfl⟩
    show e a *ᵥ (e b *ᵥ v) = if a = b then e b *ᵥ v else 0
    rw [hee]
    split_ifs with h
    · subst h; rfl
    · rfl
  let L : V ≃ₗ[T] (∀ a, W a) :=
    { toFun := fun v a => ⟨e a *ᵥ v, v, rfl⟩
      map_add' := fun v w => by
        funext a
        exact Subtype.ext (show e a *ᵥ (v + w) = e a *ᵥ v + e a *ᵥ w from Matrix.mulVec_add _ _ _)
      map_smul' := fun c v => by
        funext a
        exact Subtype.ext (show e a *ᵥ (c • v) = c • (e a *ᵥ v) from Matrix.mulVec_smul _ _ _)
      invFun := fun w => ∑ a, (w a : V)
      left_inv := fun v => by
        show ∑ a, e a *ᵥ v = v
        rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
      right_inv := fun w => by
        funext a
        apply Subtype.ext
        show e a *ᵥ ∑ b, (w b : V) = w a
        rw [Matrix.mulVec_sum, Finset.sum_eq_single a]
        · rw [hW a a _ (w a).2, if_pos rfl]
        · intro b _ hb
          rw [hW a b _ (w b).2, if_neg (Ne.symm hb)]
        · intro h
          exact absurd (Finset.mem_univ a) h }
  have hproj : ∀ a, Projective T (W a) := fun a =>
    Projective.of_split (W a).subtype (Matrix.mulVecLin (e a)).rangeRestrict (by
      ext w : 1
      apply Subtype.ext
      show e a *ᵥ (w : V) = w
      rw [hW a a _ w.2, if_pos rfl])
  have hfree : ∀ a, Free T (W a) := fun a => by
    haveI := hproj a
    exact free_of_flat_of_isLocalRing
  let s : Fin d → ℕ := fun a => finrank T (W a)
  let b : ∀ a, Basis (Fin (s a)) T (W a) := fun a => by
    haveI := hfree a
    exact Module.finBasis T (W a)
  let bV : Basis (Σ j, Fin (s j)) T V := (Pi.basis b).map L.symm
  have hbV : ∀ u, bV u ∈ W u.1 := by
    rintro ⟨j, x⟩
    show (∑ a, ((Pi.basis b ⟨j, x⟩) a : V)) ∈ W j
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Pi.basis_apply]
    by_cases h : a = j
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h]
      exact (W j).zero_mem
  let eq : Fin r ≃ Σ j, Fin (s j) := (Pi.basisFun T (Fin r)).indexEquiv bV
  let Q : Matrix (Fin r) (Fin r) T := Matrix.of fun i k => bV (eq k) i
  have hQ : Q = (Pi.basisFun T (Fin r)).toMatrix (bV.reindex eq.symm) := by
    ext i k
    simp [Q, Basis.toMatrix_apply]
  have hQu : IsUnit Q.det := by
    rw [hQ]
    letI := Basis.invertibleToMatrix (Pi.basisFun T (Fin r)) (bV.reindex eq.symm)
    exact Matrix.isUnit_det_of_invertible _
  let D : Fin d → Matrix (Fin r) (Fin r) T :=
    fun a => Matrix.diagonal (fun i => if (eq i).1 = a then (1 : T) else 0)
  have heQ : ∀ a, e a * Q = Q * D a := by
    intro a
    ext i k
    rw [Matrix.mul_diagonal]
    have h := congrFun (hW a (eq k).1 (bV (eq k)) (hbV _)) i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply]
    rw [h]
    by_cases ha : a = (eq k).1
    · rw [if_pos ha, if_pos ha.symm, mul_one]
    · rw [if_neg ha, if_neg (Ne.symm ha), mul_zero]
      rfl
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQu
  have hQQ' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQu
  have hD : ∀ a, D a = Q⁻¹ * e a * Q := by
    intro a
    rw [Matrix.mul_assoc, heQ, ← Matrix.mul_assoc, hQQ', Matrix.one_mul]
  have hconj : ∀ X Y : Matrix (Fin r) (Fin r) T, Q⁻¹ * X * Q = Q⁻¹ * Y * Q ↔ X = Y := by
    intro X Y
    constructor
    · intro h
      have hX : ∀ Z : Matrix (Fin r) (Fin r) T, Q * (Q⁻¹ * Z * Q) * Q⁻¹ = Z := by
        intro Z
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Q⁻¹, hQQ, Matrix.one_mul, Matrix.mul_one]
      rw [← hX X, h, hX]
    · rintro rfl; rfl
  refine ⟨s, eq, Q, hQu, fun M => ?_⟩
  have h1 : (∀ a, e a * M = M * e a) ↔ ∀ a, D a * (Q⁻¹ * M * Q) = (Q⁻¹ * M * Q) * D a := by
    refine forall_congr' fun a => ?_
    rw [hD]
    have e1 : Q⁻¹ * e a * Q * (Q⁻¹ * M * Q) = Q⁻¹ * (e a * M) * Q := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q⁻¹, hQQ, Matrix.one_mul]
    have e2 : Q⁻¹ * M * Q * (Q⁻¹ * e a * Q) = Q⁻¹ * (M * e a) * Q := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q⁻¹, hQQ, Matrix.one_mul]
    rw [e1, e2, hconj]
  rw [h1, blockDiag_iff_comm_diag eq]
  refine exists_congr fun B => ?_
  constructor
  · intro h
    rw [← h]
    simp only [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQQ, Matrix.mul_one]
  · intro h
    rw [h]
    simp only [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
    rw [Matrix.mul_assoc, hQQ', Matrix.mul_one]

/-- **Block form of a complete family of orthogonal idempotents** over `T_l`. -/
theorem isSplitAlg_of_idempotents_gen {Ω : Type*} [Field Ω] (l : ℕ) {r : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (e : ι → Matrix (Fin r) (Fin r) (Central.Tl Ω l))
    (horth : ∀ a b, e a * e b = if a = b then e a else 0) (hsum : ∑ a, e a = 1) :
    Central.IsSplitAlg l (Subalgebra.centralizer (Central.Tl Ω l) (Set.range e)) := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · haveI : Subsingleton (Central.Tl Ω 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    refine ⟨1, fun _ => r, (Equiv.uniqueSigma (fun _ : Fin 1 => Fin r)).symm, 1,
      isUnit_of_subsingleton _, fun M => ?_⟩
    exact ⟨fun _ => ⟨fun _ => 0, Subsingleton.elim _ _⟩,
      fun _ => (Subalgebra.mem_centralizer_iff _).2 fun _ _ => Subsingleton.elim _ _⟩
  haveI := tl_isLocalRing (Ω := Ω) hl
  let σ := Fintype.equivFin ι
  let e' : Fin (Fintype.card ι) → Matrix (Fin r) (Fin r) (Central.Tl Ω l) := fun a => e (σ.symm a)
  have horth' : ∀ a b, e' a * e' b = if a = b then e' a else 0 := by
    intro a b
    simp only [e', horth, σ.symm.injective.eq_iff]
  have hsum' : ∑ a, e' a = 1 := by
    rw [← hsum]
    exact Equiv.sum_comp σ.symm e
  obtain ⟨s, eq, Q, hQu, hM⟩ := isSplit_of_idempotents_local e' horth' hsum'
  refine ⟨Fintype.card ι, s, eq, Q, hQu, fun M => ?_⟩
  rw [Subalgebra.mem_centralizer_iff, ← hM, Set.forall_mem_range]
  constructor
  · intro h a
    exact h _
  · intro h a
    simpa [e'] using h (σ a)

open Polynomial in
/-- A polynomial of degree `< n` vanishing at `n` points with unit differences is zero. -/
theorem poly_eq_zero_of_unit_roots {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (g : R[X]) (ρ : Fin n → R), (∀ i j, i ≠ j → IsUnit (ρ i - ρ j)) →
      g.degree < n → (∀ i, g.eval (ρ i) = 0) → g = 0 := by
  intro n
  induction n with
  | zero =>
    intro g ρ _ hdeg _
    simpa using hdeg
  | succ n ih =>
    intro g ρ hρ hdeg hroot
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    set a := ρ (Fin.last n)
    have hga : g.IsRoot a := hroot _
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hga
    set h := g /ₘ (X - C a)
    by_cases hh : h = 0
    · rw [← hfac, hh, mul_zero]
    have hdh : h.degree < n := by
      have := hdeg
      rw [← hfac, mul_comm, (monic_X_sub_C a).degree_mul, degree_X_sub_C] at this
      rw [degree_eq_natDegree hh] at this ⊢
      have h2 : h.natDegree + 1 < n + 1 := by exact_mod_cast this
      exact_mod_cast (by omega : h.natDegree < n)
    have h0 := ih h (fun i => ρ i.castSucc) (fun i j hij => hρ _ _ (fun h => hij
      (Fin.castSucc_injective _ h))) hdh (fun i => by
        have hg := hroot i.castSucc
        rw [← hfac, eval_mul, eval_sub, eval_X, eval_C] at hg
        have hu := hρ i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)
        exact (hu.mul_right_eq_zero).1 hg)
    exact absurd h0 hh

open Polynomial in
/-- **Lagrange idempotents.** If `∏_k (N - ρ_k) = 0` with all `ρ_k - ρ_m` (`k ≠ m`) units, then
`N = ∑ ρ_k e_k` for a complete family of orthogonal idempotents `e_k ∈ R[N]`. -/
theorem exists_lagrange_idempotents {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (N : A)
    {n : ℕ} (ρ : Fin n → R) (hρ : ∀ i j, i ≠ j → IsUnit (ρ i - ρ j))
    (hN : aeval N (∏ k, (X - C (ρ k))) = 0) :
    ∃ e : Fin n → A, (∀ k, e k ∈ Algebra.adjoin R {N}) ∧
      (∀ a b, e a * e b = if a = b then e a else 0) ∧ ∑ k, e k = 1 ∧
        N = ∑ k, ρ k • e k := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (1 : A) = 0 := by simpa using hN
    have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    exact ⟨Fin.elim0, fun k => k.elim0, fun a => a.elim0, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton A := by
      refine ⟨fun x y => ?_⟩
      rw [← one_mul x, ← one_mul y, ← map_one (algebraMap R A), Subsingleton.elim (1 : R) 0,
        map_zero, zero_mul, zero_mul]
    refine ⟨fun _ => 0, fun _ => Subalgebra.zero_mem _, fun _ _ => Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set f : R[X] := ∏ k, (X - C (ρ k)) with hf
  let q : Fin n → R[X] := fun k => ∏ m ∈ Finset.univ.erase k, (X - C (ρ m))
  have hv : ∀ k, IsUnit (∏ m ∈ Finset.univ.erase k, (ρ k - ρ m)) := fun k =>
    IsUnit.prod_iff.2 (fun m hm => hρ k m (Finset.ne_of_mem_erase hm).symm)
  let u : Fin n → R := fun k => ↑(hv k).unit⁻¹
  have huv : ∀ k, u k * ∏ m ∈ Finset.univ.erase k, (ρ k - ρ m) = 1 := fun k =>
    (hv k).val_inv_mul
  let L : Fin n → R[X] := fun k => C (u k) * q k
  have hq_eval : ∀ k j, (q k).eval (ρ j) =
      if j = k then ∏ m ∈ Finset.univ.erase k, (ρ k - ρ m) else 0 := by
    intro k j
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩) (sub_self _)
  have hq_deg : ∀ k, (q k).degree < n := by
    intro k
    have hmon : (q k).Monic := monic_prod_of_monic _ _ fun m _ => monic_X_sub_C (ρ m)
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_prod_of_monic _ _ fun m _ =>
      monic_X_sub_C (ρ m)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : n - 1 < n)
  have hsumL : ∑ k, L k = 1 := by
    rw [← sub_eq_zero]
    refine poly_eq_zero_of_unit_roots n _ ρ hρ ?_ fun j => ?_
    · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k _ => ?_
        exact lt_of_le_of_lt (show (C (u k) * q k).degree ≤ (q k).degree by
          rw [← smul_eq_C_mul]; exact degree_smul_le _ _) (hq_deg k)
      · rw [degree_one]
        exact_mod_cast hn
    · simp only [L, eval_sub, eval_finsetSum, eval_mul, eval_C, hq_eval, eval_one]
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk), mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, huv, sub_self]
  have hfq : ∀ k, (X - C (ρ k)) * q k = f := fun k =>
    Finset.mul_prod_erase _ (fun m => X - C (ρ m)) (Finset.mem_univ k)
  have hLL : ∀ k m, k ≠ m → f ∣ L k * L m := by
    intro k m hkm
    have h1 : q m = (X - C (ρ k)) * ∏ j ∈ (Finset.univ.erase m).erase k, (X - C (ρ j)) :=
      (Finset.mul_prod_erase _ (fun j => X - C (ρ j))
        (Finset.mem_erase.2 ⟨hkm, Finset.mem_univ k⟩)).symm
    refine ⟨C (u k) * C (u m) * ∏ j ∈ (Finset.univ.erase m).erase k, (X - C (ρ j)), ?_⟩
    simp only [L, h1, ← hfq k]
    ring
  have hXL : ∀ k, (X - C (ρ k)) * L k = C (u k) * f := by
    intro k
    simp only [L, ← hfq k]
    ring
  let e : Fin n → A := fun k => aeval N (L k)
  have hf0 : ∀ g : R[X], aeval N (f * g) = 0 := fun g => by rw [map_mul, hN, zero_mul]
  have hsum : ∑ k, e k = 1 := by
    simp only [e, ← map_sum, hsumL, map_one]
  have horth0 : ∀ k m, k ≠ m → e k * e m = 0 := by
    intro k m hkm
    obtain ⟨g, hg⟩ := hLL k m hkm
    simp only [e, ← map_mul, hg, hf0]
  have hidem : ∀ k, e k * e k = e k := by
    intro k
    conv_rhs => rw [← mul_one (e k), ← hsum, Finset.mul_sum]
    rw [Finset.sum_eq_single k (fun m _ hm => horth0 k m (Ne.symm hm))
      (fun h => absurd (Finset.mem_univ k) h)]
  have hNe : ∀ k, N * e k = ρ k • e k := by
    intro k
    have h : aeval N (X - C (ρ k)) * e k = 0 := by
      rw [show e k = aeval N (L k) from rfl, ← map_mul, hXL, mul_comm, hf0]
    simp only [map_sub, aeval_X, aeval_C] at h
    rw [sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact h
  refine ⟨e, fun k => aeval_mem_adjoin_singleton R N, fun a b => ?_, hsum, ?_⟩
  · split_ifs with h
    · rw [h, hidem]
    · exact horth0 a b h
  · conv_lhs => rw [← mul_one N, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hNe k

/-- The residue map `T_l → Ω` (`l ≥ 1`), the constant coefficient. -/
def tlRes {Ω : Type*} [CommRing Ω] {l : ℕ} (hl : 0 < l) : Central.Tl Ω l →+* Ω :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [zero_pow hl.ne']

theorem tlRes_mk {Ω : Type*} [CommRing Ω] {l : ℕ} (hl : 0 < l) (φ : PowerSeries Ω) :
    tlRes hl (Ideal.Quotient.mk _ φ) = PowerSeries.constantCoeff φ :=
  Ideal.Quotient.lift_mk _ _ _

theorem isUnit_of_tlRes {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (x : Central.Tl Ω l)
    (hx : tlRes hl x ≠ 0) : IsUnit x := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [tlRes_mk] at hx
  exact IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hx))

theorem tlRes_surjective {Ω : Type*} [CommRing Ω] {l : ℕ} (hl : 0 < l) :
    Function.Surjective (tlRes (Ω := Ω) hl) := fun c =>
  ⟨Ideal.Quotient.mk _ (PowerSeries.C c), by rw [tlRes_mk]; simp⟩

/-- The kernel of the residue map is nilpotent of order `≤ l`. -/
theorem ker_tlRes_pow {Ω : Type*} [CommRing Ω] {l : ℕ} (hl : 0 < l) :
    RingHom.ker (tlRes (Ω := Ω) hl) ^ l = 0 := by
  have hle : RingHom.ker (tlRes (Ω := Ω) hl) ≤
      Ideal.span {Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries Ω)} := by
    intro x hx
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, tlRes_mk] at hx
    obtain ⟨ψ, rfl⟩ := PowerSeries.X_dvd_iff.2 hx
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine le_bot_iff.1 ((Ideal.pow_right_mono hle l).trans ?_)
  rw [Ideal.span_singleton_pow, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
  simp

/-- A ring is adically complete for an ideal with a vanishing power. -/
theorem isAdicComplete_of_pow_eq_zero {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (hn : I ^ n = 0) : IsAdicComplete I R where
  haus' x hx := by
    have h := hx n
    rw [hn, zero_smul, Ideal.zero_eq_bot, SModEq.bot] at h
    exact h
  prec' f hf := by
    refine ⟨f n, fun m => ?_⟩
    by_cases h : m ≤ n
    · exact hf h
    have h' := hf (show n ≤ m by omega)
    rw [hn, zero_smul, Ideal.zero_eq_bot, SModEq.bot] at h'
    rw [h']

open Polynomial in
/-- **Hensel over `T_l`.** A monic polynomial over `T_l` whose reduction is separable splits into
linear factors `X - ρ_k` with all `ρ_k - ρ_m` (`k ≠ m`) units. -/
theorem tl_hensel_roots {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {l : ℕ} (hl : 0 < l)
    (f : (Central.Tl Ω l)[X]) (hf : f.Monic) (hsep : (f.map (tlRes hl)).Separable) :
    ∃ (n : ℕ) (ρ : Fin n → Central.Tl Ω l), (∀ i j, i ≠ j → IsUnit (ρ i - ρ j)) ∧
      f = ∏ k, (X - C (ρ k)) := by
  classical
  haveI := tl_nontrivial (Ω := Ω) hl
  set π := tlRes (Ω := Ω) hl with hπ
  haveI : IsAdicComplete (RingHom.ker π) (Central.Tl Ω l) :=
    isAdicComplete_of_pow_eq_zero _ l (ker_tlRes_pow hl)
  set g := f.map π with hg
  have hgm : g.Monic := hf.map π
  set S := g.roots.toFinset
  have hnod : g.roots.Nodup := nodup_roots hsep
  have hcard : S.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnod, IsAlgClosed.card_roots_eq_natDegree,
      hf.natDegree_map]
  let r : Fin S.card → Ω := fun k => (S.equivFin.symm k : Ω)
  have hr_inj : Function.Injective r := fun a b h => S.equivFin.symm.injective (Subtype.ext h)
  have hr_root : ∀ k, g.IsRoot (r k) := fun k => by
    have := (S.equivFin.symm k).2
    rw [Multiset.mem_toFinset, mem_roots hgm.ne_zero] at this
    exact this
  have hlift : ∀ k, ∃ a, f.IsRoot a ∧ π a = r k := by
    intro k
    obtain ⟨a₀, ha₀⟩ := tlRes_surjective hl (r k)
    have h1 : f.eval a₀ ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, ← eval₂_at_apply, ← eval_map, ha₀]
      exact hr_root k
    have h2 : IsUnit (f.derivative.eval a₀) := by
      apply isUnit_of_tlRes hl
      rw [← hπ, ← eval₂_at_apply, ← eval_map, ← derivative_map, ha₀]
      have := hsep.aeval_derivative_ne_zero (x := r k) (by
        rw [aeval_def, Algebra.algebraMap_self, ← eval_map, Polynomial.map_id]
        exact hr_root k)
      rwa [aeval_def, Algebra.algebraMap_self, ← eval_map, Polynomial.map_id] at this
    obtain ⟨a, ha, hrel⟩ := HenselianRing.is_henselian f hf a₀ h1 (h2.map _)
    refine ⟨a, ha, ?_⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hrel
    rw [hrel, ha₀]
  choose ρ hρroot hρr using hlift
  have hunit : ∀ i j, i ≠ j → IsUnit (ρ i - ρ j) := fun i j hij =>
    isUnit_of_tlRes hl _ (by rw [map_sub, hρr, hρr, sub_ne_zero]; exact hr_inj.ne hij)
  refine ⟨S.card, ρ, hunit, ?_⟩
  have hprod : (∏ k, (X - C (ρ k))).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hdf : f.degree = (S.card : WithBot ℕ) := by rw [degree_eq_natDegree hf.ne_zero, hcard]
  have hdp : (∏ k, (X - C (ρ k))).degree = (S.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hprod.ne_zero, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_unit_roots S.card _ ρ hunit ?_ fun j => ?_
  · have := degree_sub_lt_left (hdf.trans hdp.symm) hf.ne_zero
      (by rw [hf.leadingCoeff, hprod.leadingCoeff])
    rwa [hdf] at this
  · rw [eval_sub, hρroot j, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), sub_zero]

/-- **(M-L, pure algebra) Lagrange idempotents of one matrix** (Hensel over `T_l`). For a matrix
`M` over `O` annihilated by `P ∈ O[x]` separable over `K_T`, the Taylor image `J M` is a
combination `∑ ρ_k e_k` of a complete family of orthogonal idempotents `e_k ∈ T_l[J M]`. Route:
`P.map taylorJ` annihilates `J M` (`taylorJ` is a ring map), has unit leading coefficient
(`isUnit_taylorJ`) and reduction mod `ε` equal to the image of `P` in `Ω[x]`, which is separable
(`Polynomial.Separable.map`), hence has simple roots in `Ω`; by Hensel lifting over the nilpotent
thickening `T_l = Ω[ε]/ε^l` it factors as `c ∏_k (x - ρ_k)` with all `ρ_k - ρ_m` (`k ≠ m`) units,
and `e_k = ∏_{m ≠ k} (J M - ρ_m)/(ρ_k - ρ_m)` (Lagrange interpolation: `∑ e_k = 1`,
`(J M - ρ_k) e_k = 0`, `e_k e_m = 0` for `k ≠ m` since `∏_m (J M - ρ_m) = 0`). -/
theorem exists_idempotents_of_sep (l : ℕ) {r : ℕ} (M : Matrix (Fin r) (Fin r) (PowerSeries Fq))
    (P : Polynomial (PowerSeries Fq))
    (hP : (P.map (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).Separable)
    (hM : Polynomial.aeval M P = 0) :
    ∃ (d : ℕ) (e : Fin d → Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l)) (ρ : Fin d → TlQ (OmT Fq) l),
      (∀ k, e k ∈ Algebra.adjoin (TlQ (OmT Fq) l) {taylorMat l M}) ∧
      (∀ a b, e a * e b = if a = b then e a else 0) ∧ ∑ k, e k = 1 ∧
        taylorMat l M = ∑ k, ρ k • e k := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · haveI : Subsingleton (TlQ (OmT Fq) 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun a => a.elim0, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  haveI := tl_nontrivial (Ω := OmT Fq) hl
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hP
    exact Polynomial.not_separable_zero hP
  let J := taylorJ (Fq := Fq) l
  let π := tlRes (Ω := OmT Fq) hl
  have hγ : Function.Injective (π.comp J) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => by_contra fun h0 => ?_
    exact ((isUnit_taylorJ l h0).map π).ne_zero hf
  have hγu : ∀ y : nonZeroDivisors (PowerSeries Fq), IsUnit ((π.comp J) (y : PowerSeries Fq)) :=
    fun y => (isUnit_taylorJ l (nonZeroDivisors.coe_ne_zero y)).map π
  obtain ⟨γ', hγ'⟩ : ∃ γ' : FractionRing (PowerSeries Fq) →+* OmT Fq,
      γ'.comp (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq))) = π.comp J :=
    ⟨IsLocalization.lift hγu, IsLocalization.lift_comp hγu⟩
  have hu : IsUnit (J P.leadingCoeff) := isUnit_taylorJ l (Polynomial.leadingCoeff_ne_zero.2 hP0)
  let f := Polynomial.C (↑hu.unit⁻¹ : TlQ (OmT Fq) l) * P.map J
  have hlc : (P.map J).leadingCoeff = J P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero
  have hfm : f.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [hlc]; exact hu.val_inv_mul)
  have hfsep : (f.map π).Separable := by
    simp only [f, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    have h1 : (P.map (π.comp J)).Separable := by
      rw [← hγ', ← Polynomial.map_map]
      exact hP.map
    have h2 : IsUnit (π ↑hu.unit⁻¹) := (Units.isUnit _).map π
    refine ((Polynomial.separable_C _).2 h2).mul h1 ?_
    exact ⟨Polynomial.C ↑h2.unit⁻¹, 0, by
      rw [zero_mul, add_zero, ← Polynomial.C_mul, IsUnit.val_inv_mul, Polynomial.C_1]⟩
  obtain ⟨n, ρ, hρ, hfac⟩ := tl_hensel_roots hl f hfm hfsep
  have hkey : Polynomial.aeval (taylorMat l M) (P.map J) = (Polynomial.aeval M P).map J := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, taylorMat_eq_map]
    change _ = J.mapMatrix _
    rw [Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun x => Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  have hf0 : Polynomial.aeval (taylorMat l M) f = 0 := by
    simp only [f, map_mul, Polynomial.aeval_C, hkey, hM, Matrix.map_zero _ (map_zero J), mul_zero]
  obtain ⟨e, heA, horth, hsum, hN⟩ :=
    exists_lagrange_idempotents (taylorMat l M) ρ hρ (by rw [← hfac]; exact hf0)
  exact ⟨n, e, ρ, heA, horth, hsum, hN⟩

/-- **(M-L, pure algebra) Block form of a complete family of orthogonal idempotents.** The
centralizer in `M_r(T_l)` of a complete family of orthogonal idempotents is split. Route: for
`l = 0` everything is trivial; for `l > 0`, `T_l` is local, so each `e_a T_l^r` (a direct summand,
hence finitely generated projective) is free of some rank `s_a` (`Module.free_of_flat_of_isLocalRing`);
the bases combine (`DirectSum.IsInternal.collectedBasis`) into a basis of `T_l^r` indexed by
`Σ a, Fin (s a)`, whose matrix is `Q`; in this basis `e_a` is the `a`-th block identity, and a matrix
commutes with all `e_a` iff it preserves each `e_a T_l^r`, i.e. iff it is block diagonal. -/
theorem isSplitAlg_of_idempotents (l : ℕ) {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l))
    (horth : ∀ a b, e a * e b = if a = b then e a else 0) (hsum : ∑ a, e a = 1) :
    Central.IsSplitAlg l (Subalgebra.centralizer (TlQ (OmT Fq) l) (Set.range e)) :=
  isSplitAlg_of_idempotents_gen l e horth hsum

/-- Scalar multiples preserve commutation. -/
theorem smul_matrix_comm {R : Type*} [CommRing R] {n : Type*} [Fintype n] (c : R)
    (A X : Matrix n n R) (h : A * X = X * A) : (c • A) * X = X * (c • A) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

open scoped IsMulCommutative in
/-- **Split centralizers** (assembled from `exists_idempotents_of_sep` and
`isSplitAlg_of_idempotents`). A commuting family `S` of matrices over `O`, each annihilated by a
polynomial over `O` that is separable over `K_T`, has a split centralizer in `M_r(T_l)` after
Taylor expansion. The `K_T`-span of `S` is spanned by finitely many `M_x ∈ S`
(`exists_linearIndependent`), so commuting with all `J M_x` suffices (via the extension
`Frac O → T_l` of `taylorJ`); the products of the Lagrange idempotents of the `J M_x` (computed in
the commutative algebra generated by the `J M_x`) form a complete orthogonal family with the same
centralizer. -/
theorem centralizer_isSplitAlg (l : ℕ) {r : ℕ}
    (S : Set (Matrix (Fin r) (Fin r) (PowerSeries Fq)))
    (hcomm : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M)
    (hsep : ∀ M ∈ S, ∃ P : Polynomial (PowerSeries Fq),
      (P.map (algebraMap (PowerSeries Fq) (FractionRing (PowerSeries Fq)))).Separable ∧
        Polynomial.aeval M P = 0) :
    Central.IsSplitAlg l (Subalgebra.centralizer (TlQ (OmT Fq) l) (taylorMat l '' S)) := by
  classical
  let O := PowerSeries Fq
  let F := FractionRing O
  have hu : ∀ y : nonZeroDivisors O, IsUnit (taylorJ l (y : O)) := fun y =>
    isUnit_taylorJ l (nonZeroDivisors.coe_ne_zero y)
  let ι : F →+* (TlQ (OmT Fq) l) := IsLocalization.lift hu
  have hι : ∀ x : O, ι (algebraMap O F x) = taylorJ l x := IsLocalization.lift_eq hu
  let mF : Matrix (Fin r) (Fin r) O → Matrix (Fin r) (Fin r) F := fun M => M.map (algebraMap O F)
  have hmap : ∀ M, (mF M).map ι = taylorMat l M := fun M => by
    ext i j
    simp only [mF, Matrix.map_apply, hι, taylorMat_eq_map]
  -- a finite subfamily spanning `S`
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent F (mF '' S)
  haveI : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hpre : ∀ x : b, ∃ M ∈ S, mF M = x := fun x => hbS x.2
  choose Ms hMsS hMs using hpre
  have hred : ∀ X : Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l),
      (∀ x : b, taylorMat l (Ms x) * X = X * taylorMat l (Ms x)) →
      ∀ M ∈ S, taylorMat l M * X = X * taylorMat l M := by
    intro X hX M hM
    let W : Submodule F (Matrix (Fin r) (Fin r) F) :=
      { carrier := {Y | Y.map ι * X = X * Y.map ι}
        add_mem' := fun {Y Z} hY hZ => by
          simp only [Set.mem_setOf_eq] at hY hZ ⊢
          rw [Matrix.map_add _ (map_add ι), Matrix.add_mul, Matrix.mul_add, hY, hZ]
        zero_mem' := by
          simp only [Set.mem_setOf_eq]
          rw [Matrix.map_zero _ (map_zero ι), Matrix.zero_mul, Matrix.mul_zero]
        smul_mem' := fun c {Y} hY => by
          simp only [Set.mem_setOf_eq] at hY ⊢
          have hc : (c • Y).map ι = ι c • Y.map ι := by
            ext i j
            simp [Matrix.map_apply, Matrix.smul_apply, map_mul]
          rw [hc]
          exact smul_matrix_comm _ _ _ hY }
    have hbW : b ⊆ W := fun Y hY => by
      show Y.map ι * X = X * Y.map ι
      have h1 : Y.map ι = taylorMat l (Ms ⟨Y, hY⟩) := by
        rw [← hmap]
        exact congrArg (fun Z => Z.map ι) (hMs ⟨Y, hY⟩).symm
      rw [h1]
      exact hX ⟨Y, hY⟩
    have hMW : mF M ∈ W := by
      refine (Submodule.span_le.2 hbW) ?_
      rw [hspan]
      exact Submodule.subset_span ⟨M, hM, rfl⟩
    have h := hMW
    simp only [W, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, hmap] at h
    exact h
  -- Lagrange idempotents of each `J M_x`
  choose P hPsep hPM using fun x : b => hsep (Ms x) (hMsS x)
  choose d e ρ heA horth hsum hN using fun x : b =>
    exists_idempotents_of_sep l (Ms x) (P x) (hPsep x) (hPM x)
  -- the commutative algebra generated by the `J M_x`
  let Nset : Set (Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l)) :=
    Set.range fun x : b => taylorMat l (Ms x)
  have hNcomm : Nset.Pairwise Commute := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    show taylorMat l (Ms x) * taylorMat l (Ms y) = taylorMat l (Ms y) * taylorMat l (Ms x)
    rw [← taylorMat_mul, ← taylorMat_mul, hcomm _ (hMsS x) _ (hMsS y)]
  let B := Algebra.adjoin (TlQ (OmT Fq) l) Nset
  haveI : IsMulCommutative B := Algebra.isMulCommutative_adjoin (TlQ (OmT Fq) l) hNcomm
  have heB : ∀ x k, e x k ∈ B := fun x k =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.2
      (Set.mem_range_self (f := fun x : b => taylorMat l (Ms x)) x)) (heA x k)
  let eB : ∀ x : b, Fin (d x) → B := fun x k => ⟨e x k, heB x k⟩
  have hBorth : ∀ x k k', eB x k * eB x k' = if k = k' then eB x k else 0 := by
    intro x k k'
    apply Subtype.ext
    rw [Subalgebra.coe_mul, horth]
    split_ifs <;> rfl
  have hBsum : ∀ x, ∑ k, eB x k = 1 := by
    intro x
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum x
  let p : (∀ x : b, Fin (d x)) → B := fun t => ∏ x, eB x (t x)
  let E : (∀ x : b, Fin (d x)) → Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l) := fun t =>
    (p t : Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l))
  have hporth : ∀ t t', p t * p t' = if t = t' then p t else 0 := by
    intro t t'
    simp only [p]
    rw [← Finset.prod_mul_distrib]
    simp only [hBorth]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  have hpsum : ∑ t, p t = 1 := by
    simp only [p]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [hBsum]
  have hEorth : ∀ t t', E t * E t' = if t = t' then E t else 0 := by
    intro t t'
    simp only [E]
    rw [← Subalgebra.coe_mul, hporth]
    split_ifs <;> rfl
  have hEsum : ∑ t, E t = 1 := by
    simp only [E]
    rw [← AddSubmonoidClass.coe_finsetSum, hpsum]
    rfl
  have hkey : ∀ x k t, eB x k * p t = if t x = k then p t else 0 := by
    intro x k t
    simp only [p]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← mul_assoc, hBorth]
    by_cases h : t x = k
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  have hek : ∀ x k, e x k = ∑ t, if t x = k then E t else 0 := by
    intro x k
    have h1 : eB x k = ∑ t, if t x = k then p t else 0 := by
      rw [← mul_one (eB x k), ← hpsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => hkey x k t
    have h2 := congrArg (fun z : B => (z : Matrix (Fin r) (Fin r) (TlQ (OmT Fq) l))) h1
    rw [AddSubmonoidClass.coe_finsetSum] at h2
    refine h2.trans (Finset.sum_congr rfl fun t _ => ?_)
    split_ifs <;> rfl
  have hcent : Subalgebra.centralizer (TlQ (OmT Fq) l) (taylorMat l '' S) =
      Subalgebra.centralizer (TlQ (OmT Fq) l) (Set.range E) := by
    ext X
    simp only [Subalgebra.mem_centralizer_iff]
    constructor
    · rintro hX _ ⟨t, rfl⟩
      have hXN : ∀ y ∈ Nset, Commute X y := by
        rintro _ ⟨x, rfl⟩
        exact (hX _ ⟨Ms x, hMsS x, rfl⟩).symm
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (p t).2 hXN).symm.eq
    · rintro hX _ ⟨M, hM, rfl⟩
      refine hred X (fun x => ?_) M hM
      have hek' : ∀ k, e x k * X = X * e x k := by
        intro k
        rw [hek x k, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs
        · exact hX _ ⟨t, rfl⟩
        · rw [Matrix.zero_mul, Matrix.mul_zero]
      rw [hN x, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact smul_matrix_comm _ _ _ (hek' k)
  rw [hcent]
  exact isSplitAlg_of_idempotents l E hEorth hEsum

/-- **Z5a-2 (M-L). `𝒜_λ` is split** (§`sec:galois`, "Taylor expansions of Galois matrices":
`E_T` is separable (`hsep`), its primitive factors split over `Ω` and their simple roots lift
uniquely modulo `ε^l` (Hensel), and `V_ψ` is free over `E_T`, so the centralizer is
`M_{r'}(E ⊗ T_l) ≅ ∏_η M_{r'}(T_l)`). -/
theorem algLam_split (D : TData Fq K₀ ℓ) (l : ℕ) (lam : Fin ℓ) :
    Central.IsSplitAlg l (algLam D l lam) :=
  centralizer_isSplitAlg l (endMats D lam) (endMats_comm D lam) (endMats_sep D lam)

/-! ##### Helpers for `rhoG_open` (opus-cm): base change to `K₁` and the tower map of a matrix -/

theorem addCompG_map' {R S : Type*} [Field R] [Field S] (φ : R →+* S) (Q : ℕ) (a b : ℕ → R) :
    addCompG Q (fun i => φ (a i)) (fun i => φ (b i)) = fun n => φ (addCompG Q a b n) := by
  funext n
  simp [addCompG, map_sum, map_mul, map_pow]

theorem isInterSeq_map' {R S Φ : Type*} [Field R] [Field S] [FunLike Φ R S] [RingHomClass Φ R S]
    (φ : Φ) {Q : ℕ}
    {c c' e : ℕ → R} (h : IsInterSeq Q c c' e) :
    IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i)) := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => by simp [hN i hi]⟩, ?_⟩
  have h3 := addCompG_map' (φ : R →+* S) Q
  simp only [RingHom.coe_coe] at h3
  rw [h3, h3, h2]

theorem isInterSeq_of_map' {R S : Type*} [Field R] [Field S] (φ : R →+* S) {Q : ℕ}
    {c c' e : ℕ → R}
    (h : IsInterSeq Q (fun i => φ (c i)) (fun i => φ (c' i)) (fun i => φ (e i))) :
    IsInterSeq Q c c' e := by
  obtain ⟨⟨N, hN⟩, h2⟩ := h
  refine ⟨⟨N, fun i hi => (map_eq_zero φ).1 (hN i hi)⟩, ?_⟩
  rw [addCompG_map', addCompG_map'] at h2
  funext n
  exact φ.injective (congrFun h2 n)

/-- Base change of Drinfeld data along a field extension. -/
def ddMap {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K] [Algebra (RatFunc Fq) K']
    (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) : DrinfeldData Fq K' where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => f (ψ.κ j)
  κ_alg := fun j => (ψ.κ_alg j).algHom f
  κ_top := (map_ne_zero f).2 ψ.κ_top
  κ_supp := fun j hj => by simp [ψ.κ_supp j hj]

theorem ddMap_phiCoeffsG {K K' : Type*} [Field K] [Field K'] [Algebra (RatFunc Fq) K]
    [Algebra (RatFunc Fq) K'] (f : K →ₐ[RatFunc Fq] K') (ψ : DrinfeldData Fq K) (j : ℕ) :
    (ddMap f ψ).phiCoeffsG j = f (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp [theta]
  · rfl

theorem evalAdd_eq_range {K Ω₂ : Type*} [Field K] [Field Ω₂] [Algebra K Ω₂] (Q : ℕ)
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
theorem evalAdd_algHom {K Ω Ω' Φ : Type*} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω]
    [Algebra K Ω'] [FunLike Φ Ω Ω'] [AlgHomClass Φ K Ω Ω'] (φ : Φ) (Q : ℕ) {a : ℕ → K} {N : ℕ} (ha : ∀ i, N < i → a i = 0)
    (x : Ω) : φ (evalAdd Q a x) = evalAdd Q a (φ x) := by
  rw [evalAdd_eq_range Q ha, evalAdd_eq_range Q ha, map_sum]
  simp [map_mul, map_pow, AlgHomClass.commutes]

theorem evalAdd_tower {K₀' K₁' Ω : Type*} [Field K₀'] [Field K₁'] [Field Ω] [Algebra K₀' K₁']
    [Algebra K₀' Ω] [Algebra K₁' Ω] [IsScalarTower K₀' K₁' Ω] (Q : ℕ) (a : ℕ → K₀') (x : Ω) :
    evalAdd Q (fun i => algebraMap K₀' K₁' (a i)) x = evalAdd Q a x := by
  unfold evalAdd
  simp [← IsScalarTower.algebraMap_apply]

theorem tateComb_tateCoord (D : TData Fq K₀ ℓ) (lam : Fin ℓ) {y : ℕ → AlgebraicClosure K₀}
    (hy : y ∈ TateTower (AlgebraicClosure K₀) (D.ψ lam)) :
    tateComb (D.ψ lam) (D.ω lam) (tateCoord (D.ψ lam) (D.ω lam) y) = y := by
  have hex := tate_repr (D.ψ lam) (D.hs lam) (D.ω lam) (D.hω lam) (D.hωb lam) y hy
  unfold tateCoord
  rw [dif_pos hex]
  exact hex.choose_spec

theorem actPS_apply_eq_zero (ψ : DrinfeldData Fq K₀) {a : PowerSeries Fq} {c : ℕ}
    (ha : ∀ m ≤ c, PowerSeries.coeff m a = 0) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ a y c = 0 := by
  unfold actPS
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ha j (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- An endomorphism maps towers to towers. -/
theorem mapPoly_mem (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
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
theorem exists_endMat (D : TData Fq K₀ ℓ) (lam : Fin ℓ) {e : ℕ → K₀}
    (he : IsMorphG (D.ψ lam) (D.ψ lam) e) :
    ∃ M ∈ endMats D lam, ∀ α, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
      (tateComb (D.ψ lam) (D.ω lam) α) = tateComb (D.ψ lam) (D.ω lam) (M *ᵥ α) := by
  let M : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq) := fun j' j =>
    tateCoord (D.ψ lam) (D.ω lam) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (D.ω lam j)) j'
  have hM : ∀ j, mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (D.ω lam j) =
      tateComb (D.ψ lam) (D.ω lam) (fun j' => M j' j) := fun j =>
    (tateComb_tateCoord D lam (mapPoly_mem (D.ψ lam) (D.hs lam) he (D.hω lam j))).symm
  refine ⟨M, ⟨e, he, hM⟩, fun α => ?_⟩
  rw [mapPoly_tateComb (D.ψ lam) (D.hs lam) he]
  simp_rw [hM, actPS_tateComb (D.ψ lam) (D.ω lam) (D.hω lam)]
  rw [tateComb_finset_sum]
  congr 1
  funext k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Matrix in
/-- The tower map of a matrix `g` over `O` commuting with the endomorphism matrices, with unit
determinant, is a tower automorphism. -/
theorem matTower_isTowerAut (D : TData Fq K₀ ℓ) (lam : Fin ℓ)
    (g : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq))
    (hg : ∀ M ∈ endMats D lam, M * g = g * M) (hu : IsUnit g.det) :
    IsTowerAut (AlgebraicClosure K₀) (D.ψ lam)
      (fun y => tateComb (D.ψ lam) (D.ω lam) (g *ᵥ tateCoord (D.ψ lam) (D.ω lam) y)) := by
  have hcc : ∀ α, tateCoord (D.ψ lam) (D.ω lam) (tateComb (D.ψ lam) (D.ω lam) α) = α := fun α =>
    tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam) rfl
  have hginv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have hginv' : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  refine ⟨⟨fun y _ => tateComb_mem (D.ψ lam) (D.ω lam) (D.hω lam) _, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x hx y hy => ?_, fun e he x hx => ?_⟩
  · have h := congrArg (fun z => g⁻¹ *ᵥ tateCoord (D.ψ lam) (D.ω lam) z) hxy
    simp only [hcc, Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec] at h
    rw [← tateComb_tateCoord D lam hx, ← tateComb_tateCoord D lam hy, h]
  · refine ⟨tateComb (D.ψ lam) (D.ω lam) (g⁻¹ *ᵥ tateCoord (D.ψ lam) (D.ω lam) y), tateComb_mem (D.ψ lam) (D.ω lam) (D.hω lam) _, ?_⟩
    simp only [hcc, Matrix.mulVec_mulVec, hginv', Matrix.one_mulVec]
    exact tateComb_tateCoord D lam hy
  · have : tateCoord (D.ψ lam) (D.ω lam) (x + y) = tateCoord (D.ψ lam) (D.ω lam) x + tateCoord (D.ψ lam) (D.ω lam) y := by
      apply tateCoord_eq (D.ψ lam) (D.ω lam) (D.hω lam) (D.hωb lam)
      rw [tateComb_add, tateComb_tateCoord D lam hx, tateComb_tateCoord D lam hy]
    simp only [this, Matrix.mulVec_add, tateComb_add]
  · obtain ⟨M, hM, hMe⟩ := exists_endMat D lam he
    have hxc := tateComb_tateCoord D lam hx
    show tateComb (D.ψ lam) (D.ω lam) (g *ᵥ tateCoord (D.ψ lam) (D.ω lam)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e x)) = mapPoly (Fq := Fq) (AlgebraicClosure K₀) e
        (tateComb (D.ψ lam) (D.ω lam) (g *ᵥ tateCoord (D.ψ lam) (D.ω lam) x))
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
theorem rhoG_open (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (lam : Fin ℓ) :
    ∃ b : ℕ, ∀ g : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq),
      (∀ M ∈ endMats D lam, M * g = g * M) →
      (∀ j' j, ∀ m < b, PowerSeries.coeff m (g j' j - if j' = j then 1 else 0) = 0) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) ∧
        Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ) = g := by
  classical
  set ψ := D.ψ lam with hψ
  set ω := D.ω lam
  let L := AlgebraicClosure K₀
  let L₁ := AlgebraicClosure K₁
  let Q := Fintype.card Fq
  -- `K₁` is finitely generated
  have hfg₁ : (⊤ : IntermediateField (RatFunc Fq) K₁).FG := by
    haveI := IntermediateField.fg_top_iff.1 D.hfg
    haveI : Algebra.EssFiniteType K₀ K₁ := inferInstance
    haveI : Algebra.EssFiniteType (RatFunc Fq) K₁ := Algebra.EssFiniteType.comp _ K₀ _
    exact IntermediateField.fg_top _ _
  -- base change of `ψ`
  let f : K₀ →ₐ[RatFunc Fq] K₁ := IsScalarTower.toAlgHom (RatFunc Fq) K₀ K₁
  let ψ₁ : DrinfeldData Fq K₁ := ddMap f ψ
  have hphi₁ : ∀ j, ψ₁.phiCoeffsG j = algebraMap K₀ K₁ (ψ.phiCoeffsG j) := fun j =>
    ddMap_phiCoeffsG f ψ j
  have hs₁ : ψ₁.s = 1 := D.hs lam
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
    have h := isInterSeq_map' τ he
    simp only [hphi₁, hτK] at h
    obtain ⟨a, ha⟩ := D.hHom lam lam _ h i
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
  have hG₀ : IsTowerAut L ψ G₀ := matTower_isTowerAut D lam g hg hu
  have hG₀fix : ∀ y ∈ TateTower L ψ, ∀ c < b + 1, G₀ y c = y c := by
    intro y hy c hc
    have : G₀ y - y = tateComb ψ ω ((g - 1) *ᵥ tateCoord ψ ω y) := by
      rw [Matrix.sub_mulVec, tateComb_sub, Matrix.one_mulVec, tateComb_tateCoord D lam hy]
    have h2 := congrFun this c
    rw [Pi.sub_apply, sub_eq_iff_eq_add] at h2
    rw [h2, add_eq_right]
    simp only [tateComb, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => actPS_apply_eq_zero ψ (fun m hm => ?_) _
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := hg1 j i x.1 (by have := Finset.HasAntidiagonal.antidiagonal.fst_le hx; omega)
    rw [Matrix.sub_apply, Matrix.one_apply, this, zero_mul]
  -- transport of towers
  have hev : ∀ (x : L₁), τ (evalAdd Q ψ₁.phiCoeffsG x) = evalAdd Q ψ.phiCoeffsG (τ x) := by
    intro x
    rw [evalAdd_algHom τ Q (N := ψ.r) (fun i hi => ?_)]
    · have : ψ₁.phiCoeffsG = fun i => algebraMap K₀ K₁ (ψ.phiCoeffsG i) := funext hphi₁
      rw [this, evalAdd_tower]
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
      have he' := isInterSeq_map' (algebraMap K₁ L) he.2.2
      simp only [hphi₁, ← IsScalarTower.algebraMap_apply] at he'
      have hex : ∀ i, ∃ a : K₀, algebraMap K₀ K₁ a = e i := by
        intro i
        obtain ⟨a, ha⟩ := D.hHom lam lam _ he' i
        refine ⟨a, (algebraMap K₁ L).injective ?_⟩
        rw [← ha, ← IsScalarTower.algebraMap_apply]
      choose e₀ he₀ using hex
      have he₀m : IsMorphG ψ ψ e₀ := by
        refine ⟨D.hs lam, D.hs lam, isInterSeq_of_map' (algebraMap K₀ K₁) ?_⟩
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
        rw [evalAdd_algHom τ _ hN]
        have : e = fun i => algebraMap K₀ K₁ (e₀ i) := funext fun i => (he₀ i).symm
        rw [this, evalAdd_tower]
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
      rw [hT]; simpa using D.hω lam j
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
        tateCoord_eq ψ ω (D.hω lam) (D.hωb lam) (tateComb_single ψ ω j)]
      congr 2
      funext i
      simp [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply, rhoG]
    rw [hσω, tateCoord_eq ψ ω (D.hω lam) (D.hωb lam) rfl]

/-- **Z5a-3b (M-L). Taylor density in `𝒜_λ`** (§`sec:galois`, "Taylor expansions of Galois
matrices": the Taylor images of a `K_T`-basis of the centralizer `C` of the endomorphism matrices
in `M_r(K_T)` form a `T_l`-basis of `𝒜_λ` (a nonzero minor stays a unit), and the basis
coordinates of `1 + t^b (C ∩ M_r(O))` have Taylor images dense by `taylor_density`; an open
subset of the irreducible `𝒜_λ^×`). -/
theorem taylorMat_dense (D : TData Fq K₀ ℓ) (l b : ℕ) (lam : Fin ℓ)
    (Φ : MvPolynomial (Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l) (OmT Fq))
    (hΦ : ∀ g : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq),
      (∀ M ∈ endMats D lam, M * g = g * M) →
      (∀ j' j, ∀ m < b, PowerSeries.coeff m (g j' j - if j' = j then 1 else 0) = 0) →
      MvPolynomial.eval (fun x => taylorCo l (g x.1 x.2.1) x.2.2) Φ = 0)
    (f : Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l → OmT Fq)
    (hfA : (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))) ∈ algLam D l lam)
    (hfU : IsUnit (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))).det) :
    MvPolynomial.eval f Φ = 0 := by
  classical
  obtain ⟨d, hdc, hdec⟩ := algLam_decomp D l lam
  obtain ⟨y, hy⟩ := hdec _ hfA
  obtain ⟨y1, hy1⟩ := hdec 1 (Subalgebra.one_mem _)
  have hw : ∀ k, ∃ w, tlQ l w = y k - y1 k := fun k => tlQ_surjective l _
  choose w hw using hw
  -- the affine parametrisation `u ↦ 1 + ∑ u_k J(d_k)`
  let pt : (Fin (D.ψ lam).r × Fin (D.ψ lam).r → Fin l → OmT Fq) → Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l → OmT Fq := fun u x =>
    taylorCo l ((1 : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) x.1 x.2.1) x.2.2 +
      ∑ k, tlMul l (u k) (taylorCo l (d k x.1 x.2.1)) x.2.2
  have hpt : ∀ u p q, tlQ l (fun a => pt u (p, q, a)) =
      (1 : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (TlQ (OmT Fq) l)) p q +
        ∑ k, tlQ l (u k) * taylorMat l (d k) p q := by
    intro u p q
    show tlQ l (fun a => taylorCo l ((1 : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) p q) a +
      ∑ k, tlMul l (u k) (taylorCo l (d k p q)) a) = _
    rw [tlQ_add, tlQ_sum_tlMul]
    congr 1
    rw [← taylorJ_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hfw : f = pt w := by
    funext x
    obtain ⟨p, q, a⟩ := x
    have h := congrArg (fun z => z p q) hy
    have h1 := congrArg (fun z => z p q) hy1
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h h1
    have : tlQ l (fun a => f (p, q, a)) = tlQ l (fun a => pt w (p, q, a)) := by
      rw [hpt, h]
      simp only [hw, sub_mul, Finset.sum_sub_distrib, ← h1]
      ring
    exact congrFun (tlQ_injective l this) a
  let G : Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l → MvPolynomial ((Fin (D.ψ lam).r × Fin (D.ψ lam).r) × Fin l) (OmT Fq) := fun x =>
    MvPolynomial.C (taylorCo l ((1 : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq)) x.1 x.2.1) x.2.2) +
      ∑ k, tlMul l (fun a' => MvPolynomial.X (k, a'))
        (fun a' => MvPolynomial.C (taylorCo l (d k x.1 x.2.1) a')) x.2.2
  have hevG : ∀ v, MvPolynomial.eval v (MvPolynomial.bind₁ G Φ) =
      MvPolynomial.eval (pt fun k a => v (k, a)) Φ := by
    intro v
    have := MvPolynomial.aeval_bind₁ v G Φ
    simp only [MvPolynomial.aeval_eq_eval] at this
    rw [this]
    refine congrArg (fun w => MvPolynomial.eval w Φ) ?_
    funext x
    simp only [G, pt, map_add, map_sum, tlMul_map, MvPolynomial.eval_C, Function.comp_def,
      MvPolynomial.eval_X]
  have hlat : ∀ c : Fin (D.ψ lam).r × Fin (D.ψ lam).r → PowerSeries Fq,
      (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) →
      MvPolynomial.eval (toOm Fq ∘ taylorPt l c) (MvPolynomial.bind₁ G Φ) = 0 := by
    intro c hc
    let g : Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (PowerSeries Fq) := 1 + ∑ k, c k • d k
    have hg := hΦ g (fun M hM => by
      simp only [g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hdc _ M hM])
      (fun p q m hm => by
        simp only [g, Matrix.add_apply, Matrix.one_apply, add_sub_cancel_left, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hc k x.1 (lt_of_le_of_lt (Finset.HasAntidiagonal.antidiagonal.fst_le hx) hm), zero_mul])
    rw [hevG, ← hg]
    refine congrArg (fun w => MvPolynomial.eval w Φ) ?_
    funext x
    obtain ⟨p, q, a⟩ := x
    simp only [pt, g, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      taylorCo_add, taylorCo_sum, taylorCo_mul]
    rfl
  have hzero : MvPolynomial.bind₁ G Φ = 0 := by
    apply eq_zero_of_eval_range (toOm Fq)
    intro v
    refine zariski_extend (toOm Fq)
      {s | ∃ c : Fin (D.ψ lam).r × Fin (D.ψ lam).r → PowerSeries Fq,
        (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) ∧ s = taylorPt l c} Set.univ ?_ _ ?_ v
      (Set.mem_univ _)
    · intro Ψ hΨ p _
      exact taylor_density l b Ψ (fun c hc => hΨ _ ⟨c, hc, rfl⟩) p
    · rintro s ⟨c, hc, rfl⟩
      exact hlat c hc
  have := hevG (fun x => w x.1 x.2)
  rw [hzero, map_zero] at this
  rw [hfw]
  exact this.symm

/-- **Z5a-3. Galois linear parts are dense in `𝒜_λ^×`** (from `rhoG_open` and `taylorMat_dense`) (Pink's theorem `H_Pink` over the
finitely generated field `K₁` (`hHom` gives Pink's hypothesis), and `taylor_density` for the
coordinates in a `K_T`-basis of the centralizer of `End(ψ_λ)` in `M_r(K_T)`, whose Taylor images
form a `T_l`-basis of `𝒜_λ` since a nonzero minor stays a unit). -/
theorem galSet_linQ_dense (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ)
    (lam : Fin ℓ) (Φ : MvPolynomial (Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l) (OmT Fq))
    (hΦ : ∀ p ∈ galSet D K₁ l,
      MvPolynomial.eval (fun x => p (.inl (⟨lam, x.1, x.2.1⟩, x.2.2))) Φ = 0)
    (f : Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l → OmT Fq)
    (hfA : (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))) ∈ algLam D l lam)
    (hfU : IsUnit (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))).det) :
    MvPolynomial.eval f Φ = 0 := by
  obtain ⟨b, hb⟩ := rhoG_open hP D K₁ lam
  refine taylorMat_dense D l b lam Φ (fun g hg hg1 => ?_) f hfA hfU
  obtain ⟨σ, hσ, hρ⟩ := hb g hg hg1
  have := hΦ _ ⟨σ, hσ, rfl⟩
  rw [← hρ]
  exact this

theorem tlQ_sub {R : Type*} [CommRing R] (l : ℕ) (f g : Fin l → R) :
    tlQ l (fun a => f a - g a) = tlQ l f - tlQ l g := by
  rw [eq_sub_iff_add_eq, ← tlQ_add]
  simp

/-- Entries of the commutator `linQ p λ * N - N * linQ p λ` are polynomial in `p`. -/
theorem linQ_comm_coord {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (nL : Fin ℓ → ℕ) (l : ℕ) (lam : Fin ℓ) (n : Fin (ψ lam).r → Fin (ψ lam).r → Fin l → Ω)
    (j' j : Fin (ψ lam).r) :
    ∃ Φ : Fin l → MvPolynomial (GVar ψ nL l) Ω, ∀ p : GVar ψ nL l → Ω,
      (linQ ψ nL l p lam * Matrix.of (fun i i' => tlQ l (n i i'))) j' j -
        (Matrix.of (fun i i' => tlQ l (n i i')) * linQ ψ nL l p lam) j' j =
        tlQ l (fun a => MvPolynomial.eval p (Φ a)) := by
  refine ⟨fun a => ∑ i, tlMul l (fun a' => MvPolynomial.X (.inl (⟨lam, j', i⟩, a')))
      (fun a' => MvPolynomial.C (n i j a')) a -
    ∑ i, tlMul l (fun a' => MvPolynomial.C (n j' i a'))
      (fun a' => MvPolynomial.X (.inl (⟨lam, i, j⟩, a'))) a, fun p => ?_⟩
  simp only [map_sub, map_sum, tlMul_map, Function.comp_def, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  rw [tlQ_sub, tlQ_sum_tlMul, tlQ_sum_tlMul]
  simp only [Matrix.mul_apply, linQ, Matrix.of_apply]

/-- **The linear parts of `H̃` lie in `𝒜_λ`** (the commutation equations are polynomial). -/
theorem Htil_linQ_mem_algLam (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) (lam : Fin ℓ) :
    ∀ p ∈ Htil D K₁ l, linQ D.ψ D.nL l p lam ∈ algLam D l lam := by
  intro p hp
  rw [algLam, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨M, hM, rfl⟩
  ext j' j
  obtain ⟨Φ, hΦ⟩ := linQ_comm_coord (Ω := OmT Fq) D.ψ D.nL l lam
    (fun i i' => taylorCo l (M i i')) j' j
  have hz : ∀ a, MvPolynomial.eval p (Φ a) = 0 := by
    intro a
    refine mem_zcl.1 hp.1 (Φ a) ?_
    rintro s ⟨σ, -, rfl⟩
    have h1 := hΦ (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)
    have h2 := congrFun (congrFun (taylorMat_rhoG_comm D l σ lam M hM) j') j
    rw [linQ_galPt] at h1
    change (taylorMat l (Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ)) * taylorMat l M) j' j -
      (taylorMat l M * taylorMat l (Matrix.of (rhoG (D.ψ lam) (D.ω lam) σ))) j' j = _ at h1
    rw [h2, sub_self, ← tlQ_zero] at h1
    exact (congrFun (tlQ_injective l h1) a).symm
  have h := hΦ p
  simp only [hz, tlQ_zero, sub_eq_zero] at h
  exact h.symm

/-- **Z5a (M-L). The one-module closure** (§`sec:galois`, "Taylor expansions of Galois
matrices", second paragraph). For each `λ` the `T_l`-span `𝒜_λ` of the Taylor images of
`End_{E_T}(V_{ψ_λ})` is a split `T_l`-algebra (`E_T` separable: its factors split over `Ω` and
their roots lift modulo `ε^l` by Hensel), contains the `λ`-linear parts of `H̃` (it contains
those of the Galois points and is cut out by linear equations), and the `λ`-linear parts of the
Galois points of any finite extension are Zariski dense in its unit group (Pink's theorem
`H_Pink`, applied over `K₁`, plus Taylor density `taylor_density` of the coordinates in a
`K_T`-basis of `End_{E_T}(V)`). -/
theorem linQ_closure_alg (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ)
    (lam : Fin ℓ) :
    ∃ A : Subalgebra (TlQ (OmT Fq) l)
        (Matrix (Fin (D.ψ lam).r) (Fin (D.ψ lam).r) (TlQ (OmT Fq) l)),
      Central.IsSplitAlg l A ∧ (∀ p ∈ Htil D K₁ l, linQ D.ψ D.nL l p lam ∈ A) ∧
      ∀ Φ : MvPolynomial (Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l) (OmT Fq),
        (∀ p ∈ galSet D K₁ l,
          MvPolynomial.eval (fun x => p (.inl (⟨lam, x.1, x.2.1⟩, x.2.2))) Φ = 0) →
        ∀ f : Fin (D.ψ lam).r × Fin (D.ψ lam).r × Fin l → OmT Fq,
          (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))) ∈ A →
          IsUnit (Matrix.of fun j' j => tlQ l (fun a => f (j', j, a))).det →
          MvPolynomial.eval f Φ = 0 := by
  exact ⟨algLam D l lam, algLam_split D l lam, Htil_linQ_mem_algLam D K₁ l lam,
    fun Φ hΦ f hfA hfU => galSet_linQ_dense hP D K₁ l lam Φ hΦ f hfA hfU⟩

/-- The group law is polynomial. -/
theorem gmul_poly {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (l : ℕ) : ∃ F : GVar ψ nL l → MvPolynomial (GVar ψ nL l ⊕ GVar ψ nL l) Ω,
      ∀ p q v, gmul ψ nL l p q v = MvPolynomial.eval (Sum.elim p q) (F v) := by
  refine ⟨gmul ψ nL l (fun v => MvPolynomial.X (Sum.inl v)) (fun v => MvPolynomial.X (Sum.inr v)),
    fun p q v => ?_⟩
  have := congrFun (gmul_map ψ nL l (MvPolynomial.eval (Sum.elim p q))
    (fun v => MvPolynomial.X (Sum.inl v)) (fun v => MvPolynomial.X (Sum.inr v))) v
  have h1 : (MvPolynomial.eval (Sum.elim p q) ∘ fun v => MvPolynomial.X (Sum.inl v)) = p :=
    funext fun v => by simp
  have h2 : (MvPolynomial.eval (Sum.elim p q) ∘ fun v => MvPolynomial.X (Sum.inr v)) = q :=
    funext fun v => by simp
  rw [h1, h2] at this
  exact this.symm

/-- The constant term `T_l → R` (`l ≥ 1`). -/
def tlConst {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) : TlQ R l →+* R :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [zero_pow hl.ne']

theorem tlConst_tlQ {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) (f : Fin l → R) :
    tlConst hl (tlQ l f) = f ⟨0, hl⟩ := by
  simp [tlConst, tlQ, tlPS, finExt, hl]

theorem isUnit_of_tlConst {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (x : TlQ Ω l)
    (hx : tlConst hl x ≠ 0) : IsUnit x := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
  exact isUnit_iff_ne_zero.2 hx

/-- `GLset` is the set of points with invertible `T_l`-linear parts. -/
theorem mem_GLset_iff_isUnit {Ω : Type*} [Field Ω] (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (nL : Fin ℓ → ℕ) (l : ℕ) (p : GVar ψ nL l → Ω) :
    p ∈ GLset ψ nL l ↔ ∀ lam, IsUnit (linQ ψ nL l p lam).det := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : Subsingleton (TlQ Ω 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    exact ⟨fun _ _ => isUnit_of_subsingleton _, fun _ _ a0 => a0.elim0⟩
  have hmap : ∀ lam, (tlConst hl).mapMatrix (linQ ψ nL l p lam) =
      Matrix.of fun j' j : Fin (ψ lam).r => p (.inl (⟨lam, j', j⟩, ⟨0, hl⟩)) := fun lam => by
    ext j' j
    simp [linQ, tlConst_tlQ]
  constructor
  · intro h lam
    refine isUnit_of_tlConst hl _ ?_
    rw [RingHom.map_det, hmap]
    exact h lam ⟨0, hl⟩ rfl
  · intro h lam a0 ha0
    have : a0 = ⟨0, hl⟩ := Fin.ext ha0
    subst this
    rw [← hmap, ← RingHom.map_det]
    exact ((h lam).map (tlConst hl)).ne_zero

/-- Powers in the Taylor group. -/
def gpow (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ) {R : Type*} [CommRing R]
    (h : GVar ψ nL l → R) (n : ℕ) : GVar ψ nL l → R :=
  (gmul ψ nL l h)^[n] (idPtR ψ nL l 0)

theorem linQ_gpow (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ) {R : Type*}
    [CommRing R] (h : GVar ψ nL l → R) (lam : Fin ℓ) (n : ℕ) :
    linQ ψ nL l (gpow ψ nL l h n) lam = linQ ψ nL l h lam ^ n := by
  induction n with
  | zero => exact linQ_one ψ nL l lam
  | succ n ih =>
    rw [gpow, Function.iterate_succ_apply', ← gpow, linQ_gmul, ih, pow_succ']

theorem Htil_gpow (D : TData Fq K₀ ℓ) (K₁ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) {h : GVar D.ψ D.nL l → OmT Fq} (hh : h ∈ Htil D K₁ l) (n : ℕ) :
    gpow D.ψ D.nL l h n ∈ Htil D K₁ l := by
  induction n with
  | zero => exact Htil_one D K₁ l
  | succ n ih =>
    rw [gpow, Function.iterate_succ_apply', ← gpow]
    exact Htil_mul D K₁ l _ hh _ ih

/-- **Z5 (L). A central element with `z - 1` invertible** (proof of Proposition `translate`, first
paragraph; uses the one-module closure of "Taylor expansions of Galois matrices"). After a finite
extension `K₂ ⊇ K₁` there is `z ∈ H̃(K₂)` whose linear part commutes with the linear parts of all
Galois points of `Aut(L̄/K₂)` and whose constant blocks minus `1` are invertible.
Route: (a) finite-index reduction: the inverse image of the identity component of `H̃` is a closed
subgroup of finite index, take `K₂` its fixed field, so `H̃(K₂)` is connected; (b) one-module
closure = unit group of `End_{E_T}(V_ψ) ⊗ T_l` (`H_Pink`, `taylor_density`, Hensel for the
separable `E_T`); (c) `H₀` (reduction mod `ε` of the linear part) is a connected subgroup of
`∏ GL` projecting onto each factor, hence reductive; its connected centre maps to nontrivial
scalars on each factor (derived group has trivial determinant); pick a torus point with all
scalars `≠ 1`, lift to `h ∈ H`; in split coordinates `h = s + n` with `s` central scalar and
`n ∈ (ε)`; `z = h^P`, `P` a power of `p` with `P ≥ l`, is `s^P`, central, and `z - 1 = (s - 1)^P`
is invertible. -/
theorem exists_central (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ) :
    ∃ K₂ : IntermediateField K₀ (AlgebraicClosure K₀), K₁ ≤ K₂ ∧ FiniteDimensional K₀ K₂ ∧
      ∃ z ∈ Htil D K₂ l,
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ y ∈ K₂, σ y = y) →
          ∀ i, gmul D.ψ D.nL l z (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) (.inl i) =
            gmul D.ψ D.nL l (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) z (.inl i)) ∧
        ∀ lam (a0 : Fin l), a0.1 = 0 →
          (Matrix.of fun j' j : Fin (D.ψ lam).r =>
            z (.inl (⟨lam, j', j⟩, a0)) - if j' = j then 1 else 0).det ≠ 0 := by
  classical
  refine ⟨K₁, le_rfl, inferInstance, ?_⟩
  rcases Nat.eq_zero_or_pos l with hl0 | hl
  · subst hl0
    exact ⟨_, Htil_one D K₁ 0, fun _ _ i => i.2.elim0, fun _ a0 => a0.elim0⟩
  choose A hAsplit hHA hdense using fun lam => linQ_closure_alg hP D K₁ l lam
  obtain ⟨h, hH, hc⟩ := Central.exists_central_lift (Ω := OmT Fq) (fun lam => (D.ψ lam).r) l
    (fun lam j' j a => (.inl (⟨lam, j', j⟩, a) : GVar D.ψ D.nL l)) (gmul D.ψ D.nL l)
    (gmul_poly D.ψ D.nL l) (idPtR D.ψ D.nL l 0) (gmul_assoc D.ψ D.nL l)
    (gmul_one_left D.ψ D.nL l) (gmul_one_right D.ψ D.nL l) (fun p q lam => linQ_gmul D.ψ D.nL l p q lam)
    (Htil D K₁ l) (Htil_one D K₁ l) (Htil_mul D K₁ l) (Htil_inv D K₁ l)
    (fun p hp => (mem_GLset_iff_isUnit D.ψ D.nL l p).1 hp.2)
    (fun p hp hu => by
      rw [← Htil_closed D K₁ l]
      exact ⟨hp, (mem_GLset_iff_isUnit D.ψ D.nL l p).2 hu⟩)
    A hAsplit (fun p hp lam => hHA lam p hp) (fun lam Φ hΦ => hdense lam Φ fun p hp => hΦ p (galSet_subset_Htil D K₁ l hp))
  choose c hcA hcomm hcN hcU using hc
  -- the characteristic
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (OmT Fq) (ringChar Fq) :=
    charP_of_injective_ringHom ((algebraMap (LaurentSeries Fq) (OmT Fq)).comp
      (HahnSeries.C : Fq →+* LaurentSeries Fq)).injective _
  have : Nontrivial (TlQ (OmT Fq) l) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun htop => ?_
    have := (Ideal.span_singleton_eq_top.1 htop).map (PowerSeries.constantCoeff)
    simp [zero_pow hl.ne'] at this
  have : CharP (TlQ (OmT Fq) l) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap (OmT Fq) (TlQ (OmT Fq) l)).injective _
  obtain ⟨k, hk⟩ : ∃ k, l ≤ ringChar Fq ^ k :=
    ⟨l, (Nat.lt_pow_self hp.one_lt).le⟩
  let P := ringChar Fq ^ k
  have hzlin : ∀ lam, linQ D.ψ D.nL l (gpow D.ψ D.nL l h P) lam = c lam ^ P := by
    intro lam
    rw [linQ_gpow]
    rcases isEmpty_or_nonempty (Fin (D.ψ lam).r) with he | he
    · exact Subsingleton.elim _ _
    exact Central.add_pow_central (ringChar Fq) k (hcomm lam _ (hHA lam h hH))
      (Central.pow_eq_zero_of_mem_span_X _ (hcN lam) hk)
  refine ⟨gpow D.ψ D.nL l h P, Htil_gpow D K₁ l hH P, fun σ hσ i => ?_, fun lam a0 ha0 => ?_⟩
  · have hg := galSet_subset_Htil D K₁ l ⟨σ, hσ, rfl⟩
    obtain ⟨⟨lam, j', j⟩, a⟩ := i
    have hlin : linQ D.ψ D.nL l (gmul D.ψ D.nL l (gpow D.ψ D.nL l h P)
        (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)) lam =
        linQ D.ψ D.nL l (gmul D.ψ D.nL l (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)
          (gpow D.ψ D.nL l h P)) lam := by
      rw [linQ_gmul, linQ_gmul, hzlin]
      exact ((hcomm lam _ (hHA lam _ hg)).pow_left P).eq
    have := congrFun (congrFun hlin j') j
    simp only [linQ, Matrix.of_apply] at this
    exact congrFun (tlQ_injective l this) a
  · have : a0 = ⟨0, hl⟩ := Fin.ext ha0
    subst this
    have hmap : (tlConst (R := OmT Fq) hl).mapMatrix (linQ D.ψ D.nL l (gpow D.ψ D.nL l h P) lam - 1) =
        Matrix.of fun j' j : Fin (D.ψ lam).r =>
          gpow D.ψ D.nL l h P (.inl (⟨lam, j', j⟩, ⟨0, hl⟩)) - if j' = j then 1 else 0 := by
      ext j' j
      simp [linQ, tlConst_tlQ, Matrix.one_apply]
    rw [← hmap, ← RingHom.map_det, hzlin]
    rcases isEmpty_or_nonempty (Fin (D.ψ lam).r) with he | he
    · simp [Matrix.det_isEmpty]
    rw [← one_pow P, ← sub_pow_char_pow_of_commute (ringChar Fq) k (Commute.one_right _),
      Matrix.det_pow, map_pow]
    exact pow_ne_zero _ ((hcU lam).map (tlConst hl)).ne_zero

/-- The action of a `T_l`-matrix `M` (entries `M j i : Fin l → Ω`) on `N` columns of length `r`
over `T_l`, in Taylor coordinates. -/
def tlAct {R : Type*} [CommRing R] {N r l : ℕ} (M : Fin r → Fin r → Fin l → R)
    (w : (Fin N × Fin r) × Fin l → R) : (Fin N × Fin r) × Fin l → R :=
  fun p => ∑ i : Fin r, tlMul l (M p.1.2 i) (fun a' => w ((p.1.1, i), a')) p.2

/-- The matrix of `tlAct M` on `Ω^{(N × r) × l}`. -/
def tlMat {R : Type*} [CommRing R] {N r l : ℕ} (M : Fin r → Fin r → Fin l → R) :
    Matrix ((Fin N × Fin r) × Fin l) ((Fin N × Fin r) × Fin l) R :=
  fun p q => if p.1.1 = q.1.1 ∧ q.2.1 ≤ p.2.1 then M p.1.2 q.1.2
    ⟨p.2.1 - q.2.1, by omega⟩ else 0

theorem tlAct_eq_tlMat {R : Type*} [CommRing R] {N r l : ℕ} (M : Fin r → Fin r → Fin l → R)
    (w : (Fin N × Fin r) × Fin l → R) (p) :
    tlAct M w p = ∑ q, tlMat (N := N) M p q * w q := by
  obtain ⟨⟨k, j⟩, a⟩ := p
  simp only [tlAct, tlMat]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [tlMul_eq_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [true_and]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a' _ => ?_
    rw [if_neg (by tauto), zero_mul]
  · simp

/-- **Z6 (S-M). Invertible `T_l`-matrices act invertibly on Taylor coordinates.** If the constant
term of `M` is invertible, so is `tlMat M`. Route: order the index by `a`; `tlMat M` is block lower
triangular with diagonal blocks `1_N ⊗ M(0)` (`Matrix.det_of_lowerTriangular`-type block lemma,
or exhibit the inverse `T_l`-matrix: `M = M(0)(1 + ε M')`, geometric series). -/
theorem tlMat_det_ne_zero {Ω : Type*} [Field Ω] {N r l : ℕ} (M : Fin r → Fin r → Fin l → Ω)
    (hM : ∀ a0 : Fin l, a0.1 = 0 → (Matrix.of fun j i => M j i a0).det ≠ 0) :
    (tlMat (N := N) M).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hw0
  have hact : ∀ p, tlAct M w p = 0 := fun p => by
    rw [tlAct_eq_tlMat]
    exact congrFun hw p
  have key : ∀ n : ℕ, ∀ (k : Fin N) (i : Fin r) (a : Fin l), a.1 = n → w ((k, i), a) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k i a ha
      have hl : 0 < l := by have := a.2; omega
      have heq : ∀ j, ∑ i', M j i' ⟨0, hl⟩ * w ((k, i'), a) = 0 := by
        intro j
        have h := hact ((k, j), a)
        simp only [tlAct] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [tlMul_eq_sum, Finset.sum_eq_single a]
        · rw [if_pos le_rfl]
          congr 2
          ext
          simp
        · intro a' _ ha'
          split_ifs with h1
          · have : a'.1 < a.1 := lt_of_le_of_ne h1 (fun h' => ha' (Fin.ext h'))
            rw [ih a'.1 (by omega) k i' a' rfl, mul_zero]
          · rw [zero_mul]
        · simp
      by_contra hne
      have hv : ∃ v ≠ 0, Matrix.mulVec (Matrix.of fun j i => M j i ⟨0, hl⟩) v = 0 :=
        ⟨fun i' => w ((k, i'), a), fun h => hne (congrFun h i),
          funext fun j => by simpa [Matrix.mulVec, dotProduct] using heq j⟩
      exact hM ⟨0, hl⟩ rfl (Matrix.exists_mulVec_eq_zero_iff.1 hv)
  funext p
  exact key p.2.1 p.1.1 p.1.2 p.2 rfl

end Central

instance laurentSeries_infinite : Infinite (LaurentSeries Fq) :=
  Infinite.of_injective (fun n : ℕ => HahnSeries.single (n : ℤ) (1 : Fq)) fun m n h => by
    have := congrArg (fun f : LaurentSeries Fq => f.coeff (m : ℤ)) h
    by_contra hmn
    simp [HahnSeries.coeff_single, Nat.cast_inj, hmn, Ne.symm hmn] at this

/-! ### Dense projections of `U` (from Z1-Z6 and `taylor_density`) -/

section Dense

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-- **Projections of `U` are Zariski dense** (proof of Proposition `translate`, end of the second
paragraph: "Lemma `kum` and Taylor density give surjectivity of the projection of `U`"; density is
all that is used later). -/
theorem Uset_proj_dense (hP : H_Pink.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (l : ℕ)
    (z : GVar D.ψ D.nL l → OmT Fq) (hz : z ∈ Htil D K₂ l)
    (hcomm : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ y ∈ K₂, σ y = y) →
      ∀ i, gmul D.ψ D.nL l z (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) (.inl i) =
        gmul D.ψ D.nL l (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ) z (.inl i))
    (hinv : ∀ lam (a0 : Fin l), a0.1 = 0 →
      (Matrix.of fun j' j : Fin (D.ψ lam).r =>
        z (.inl (⟨lam, j', j⟩, a0)) - if j' = j then 1 else 0).det ≠ 0)
    (lam : Fin ℓ) (Φ : MvPolynomial ((Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l) (OmT Fq))
    (hΦ : ∀ u ∈ Uset D K₂ l, MvPolynomial.eval (projLam D lam u) Φ = 0) : Φ = 0 := by
  classical
  obtain ⟨b, hb⟩ := kummer_galPt hP D K₂ lam
  let M : Fin (D.ψ lam).r → Fin (D.ψ lam).r → Fin l → OmT Fq :=
    fun j i a' => z (.inl (⟨lam, j, i⟩, a')) - if j = i ∧ a'.1 = 0 then 1 else 0
  let F : (Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l →
      MvPolynomial ((Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l) (OmT Fq) :=
    fun p => MvPolynomial.C 0 +
      ∑ q, MvPolynomial.C (tlMat (N := D.nL lam) M p q) * MvPolynomial.X q
  have hevF : ∀ w, MvPolynomial.eval w (MvPolynomial.bind₁ F Φ) =
      MvPolynomial.eval (tlAct M w) Φ := by
    intro w
    have := MvPolynomial.aeval_bind₁ w F Φ
    simp only [MvPolynomial.aeval_eq_eval] at this
    rw [this]
    refine congrArg (fun w => MvPolynomial.eval w Φ) ?_
    funext p
    simp [F, tlAct_eq_tlMat]
  have hlat : ∀ c : Fin (D.nL lam) × Fin (D.ψ lam).r → PowerSeries Fq,
      (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) →
      MvPolynomial.eval (toOm Fq ∘ taylorPt l c) (MvPolynomial.bind₁ F Φ) = 0 := by
    intro c hc
    obtain ⟨σ, hσ, hρ, hcoc⟩ := hb c hc
    let g := toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ
    have hg : g ∈ Htil D K₂ l := galSet_subset_Htil D K₂ l ⟨σ, hσ, rfl⟩
    have hu := Uset_of_same_lin D K₂ l _ _ (Htil_mul D K₂ l z hz g hg)
      (Htil_mul D K₂ l g hg z hz) (hcomm σ hσ)
    rw [hevF, ← hΦ _ hu]
    refine congrArg (fun w => MvPolynomial.eval w Φ) ?_
    have hglin : ∀ j i (a' : Fin l), g (.inl (⟨lam, j, i⟩, a')) =
        if j = i ∧ a'.1 = 0 then 1 else 0 := by
      intro j i a'
      simp only [g, Function.comp, galPt, hρ]
      by_cases hji : j = i
      · simp only [hji, if_true, true_and, hasse_one]
        split_ifs <;> simp
      · simp [hji, hasse_apply_zero]
    have hgc : ∀ k i (a' : Fin l), g (.inr (⟨lam, k, i⟩, a')) =
        (toOm Fq ∘ taylorPt l c) ((k, i), a') := by
      intro k i a'
      simp only [g, Function.comp, galPt, hcoc, taylorPt]
    funext p
    obtain ⟨⟨k, j⟩, a⟩ := p
    simp only [projLam, tlAct, gmul, hgc]
    have h1 : ∀ i, (fun a' => g (.inl (⟨lam, j, i⟩, a'))) =
        fun a' : Fin l => if j = i ∧ a'.1 = 0 then (1 : OmT Fq) else 0 := fun i => by
      funext a'; exact hglin j i a'
    have h2 : ∀ i, M j i = (fun a' => z (.inl (⟨lam, j, i⟩, a'))) -
        fun a' : Fin l => if j = i ∧ a'.1 = 0 then (1 : OmT Fq) else 0 := fun i => rfl
    have e1 := sum_tlMul_delta_left l (fun i a' => z (.inr (⟨lam, k, i⟩, a'))) j a
    have e2 := sum_tlMul_delta_left l (fun i a' => (toOm Fq ∘ taylorPt l c) ((k, i), a')) j a
    simp only [h1, h2, tlMul_sub_left, Finset.sum_sub_distrib, e1, e2]
    ring
  have hzero : MvPolynomial.bind₁ F Φ = 0 := by
    apply eq_zero_of_eval_range (toOm Fq)
    intro v
    refine zariski_extend (toOm Fq)
      {s | ∃ c : Fin (D.nL lam) × Fin (D.ψ lam).r → PowerSeries Fq,
        (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) ∧ s = taylorPt l c} Set.univ ?_ _ ?_ v
      (Set.mem_univ _)
    · intro Ψ hΨ p _
      exact taylor_density l b Ψ (fun c hc => hΨ _ ⟨c, hc, rfl⟩) p
    · rintro s ⟨c, hc, rfl⟩
      exact hlat c hc
  by_contra hne
  refine affine_subst_ne_zero Φ hne 0 (tlMat (N := D.nL lam) M) ?_ ?_
  · rw [isUnit_iff_ne_zero]
    refine tlMat_det_ne_zero M fun a0 ha0 => ?_
    have := hinv lam a0 ha0
    simpa [M, ha0] using this
  · simpa [F] using hzero

end Dense

/-! ### Sorried piece 7 and the assembly -/

section Main

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀] {ℓ : ℕ}

/-- `U` contains `0` and is closed under negation. -/
theorem Uset_zero (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    (0 : CIdx D.ψ D.nL × Fin l → OmT Fq) ∈ Uset D K₂ l :=
  Htil_one D K₂ l

theorem Uset_neg_mem (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) {v : CIdx D.ψ D.nL × Fin l → OmT Fq} (hv : v ∈ Uset D K₂ l) : -v ∈ Uset D K₂ l := by
  have := Uset_of_same_lin D K₂ l _ _ (Htil_one D K₂ l) hv (fun _ => rfl)
  convert this using 1
  funext i
  simp [idPtR]

/-- `U` as an additive subgroup. -/
def UsetAdd (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    AddSubgroup (CIdx D.ψ D.nL × Fin l → OmT Fq) where
  carrier := Uset D K₂ l
  zero_mem' := Uset_zero D K₂ l
  add_mem' := Uset_add_mem D K₂ l
  neg_mem' := Uset_neg_mem D K₂ l

/-- `U` is Zariski closed in the translation coordinates. -/
theorem Uset_closed (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) : zcl (Uset D K₂ l) ⊆ Uset D K₂ l := by
  intro v hv
  refine ⟨?_, GLset_idPtR D.ψ D.nL l v⟩
  have hF : ∀ y : CIdx D.ψ D.nL × Fin l → OmT Fq, (fun i => MvPolynomial.eval y
      (idPtR D.ψ D.nL l MvPolynomial.X i)) = idPtR D.ψ D.nL l y := fun y => by
    have := idPtR_map D.ψ D.nL l (MvPolynomial.eval y) MvPolynomial.X
    rw [show (MvPolynomial.eval y ∘ MvPolynomial.X) = y from funext fun _ => by simp] at this
    exact this
  have := zcl_polymap (fun i => idPtR D.ψ D.nL l MvPolynomial.X i) (Uset D K₂ l)
    (galSet D K₂ l) (fun s hs => by rw [hF]; exact hs.1) v hv
  rwa [hF] at this

/-- The action of a point of `H̃` on translations: `(g, c)(1, u) = (g, c + g u)`. -/
def gact (D : TData Fq K₀ ℓ) {l : ℕ} (p : GVar D.ψ D.nL l → OmT Fq)
    (u : CIdx D.ψ D.nL × Fin l → OmT Fq) : CIdx D.ψ D.nL × Fin l → OmT Fq :=
  fun i => gmul D.ψ D.nL l p (idPtR D.ψ D.nL l u) (.inr i) - p (.inr i)

/-- `U` is stable under the linear parts of `H̃` (conjugation). -/
theorem Uset_gact (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ)
    {p : GVar D.ψ D.nL l → OmT Fq} (hp : p ∈ Htil D K₂ l) {u : CIdx D.ψ D.nL × Fin l → OmT Fq}
    (hu : u ∈ Uset D K₂ l) : gact D p u ∈ Uset D K₂ l := by
  refine Uset_of_same_lin D K₂ l _ _ (Htil_mul D K₂ l p hp _ hu) hp fun i => ?_
  conv_rhs => rw [← gmul_one_right D.ψ D.nL l p]
  exact gmul_inl_congr D.ψ D.nL l _ _ _ _ (fun _ => rfl) (fun _ => rfl) i

/-- One-variable additive polynomials over an infinite field of characteristic `p` have only
`p`-power exponents (helper for Z7a', opus-zp): Taylor expansion and Lucas. -/
theorem additive_poly_coeff_pow {Ω : Type*} [Field Ω] [Infinite Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (f : Polynomial Ω) (hadd : ∀ x y, f.eval (x + y) = f.eval x + f.eval y) (n : ℕ)
    (hn : f.coeff n ≠ 0) : n = p ^ multiplicity p n := by
  have h0 : f.coeff 0 = 0 := by
    have := hadd 0 0
    rw [add_zero, left_eq_add] at this
    rw [Polynomial.coeff_zero_eq_eval_zero, this]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn h0)
  refine Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hn0 fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have ht : ∀ y, Polynomial.taylor y f = f + Polynomial.C (f.eval y) := fun y =>
    Polynomial.funext fun x => by
      rw [Polynomial.taylor_eval, Polynomial.eval_add, Polynomial.eval_C, hadd]
  have hh : Polynomial.hasseDeriv i f = Polynomial.C (f.coeff i) := by
    refine Polynomial.funext fun y => ?_
    rw [← Polynomial.taylor_coeff, ht, Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg (by omega), add_zero, Polynomial.eval_C]
  have hc := congrArg (fun g : Polynomial Ω => g.coeff (n - i)) hh
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C, if_neg (show n - i ≠ 0 by omega)]
    at hc
  rw [show n - i + i = n by omega] at hc
  have : ((n.choose i : ℕ) : Ω) = 0 := (mul_eq_zero.1 hc).resolve_right hn
  rw [CharP.cast_eq_zero_iff Ω p] at this
  exact Nat.modEq_zero_iff_dvd.2 this

/-- **Z7a' (M). Additive polynomials are `p`-polynomials** (proof of Proposition `translate`,
third paragraph: "Such polynomials are sums of single-coordinate `p`-powers with scalar
coefficients, by restricting to coordinate axes and using the binomial theorem"). Route: over an
infinite field `P(X + Y) = P(X) + P(Y)` as polynomials (`MvPolynomial.funext`); so
`P(x) = ∑_κ P(x_κ e_κ)` and `P(0) = 0`; for a one-variable additive polynomial `∑ c_n X^n`, each
`n` with `c_n ≠ 0` is a power of `p` (otherwise some `binom(n, k)`, `0 < k < n`, is nonzero mod `p`
(Lucas / `Nat.Prime.dvd_choose_pow_iff`-type lemmas), giving a nonzero coefficient of `X^k Y^{n-k}`
in `P(X + Y) - P(X) - P(Y)`); take `p^E ≥ totalDegree P`. -/
theorem additive_is_pPoly {Ω κ : Type*} [Field Ω] [Infinite Ω] [Fintype κ] (p : ℕ)
    [Fact p.Prime] [CharP Ω p] (P : MvPolynomial κ Ω)
    (hadd : ∀ y z : κ → Ω, MvPolynomial.eval (y + z) P = MvPolynomial.eval y P +
      MvPolynomial.eval z P) :
    ∃ (E : ℕ) (a : κ → Fin (E + 1) → Ω), ∀ u : κ → Ω,
      MvPolynomial.eval u P = ∑ i, ∑ e : Fin (E + 1), a i e * u i ^ (p ^ e.1) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let f : κ → Polynomial Ω := fun i =>
    MvPolynomial.aeval (fun j => if j = i then Polynomial.X else 0) P
  have hf : ∀ i t, (f i).eval t = MvPolynomial.eval (Pi.single i t) P := by
    intro i t
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    show (Polynomial.aeval t).comp (MvPolynomial.aeval _) P = _
    rw [MvPolynomial.comp_aeval]
    show (MvPolynomial.aeval _) P = (MvPolynomial.aeval _) P
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hfadd : ∀ i x y, (f i).eval (x + y) = (f i).eval x + (f i).eval y := by
    intro i x y
    rw [hf, hf, hf, Pi.single_add, hadd]
  let A : (κ → Ω) →+ Ω := AddMonoidHom.mk' (fun y => MvPolynomial.eval y P) hadd
  set E := ∑ i, (f i).natDegree
  refine ⟨E, fun i e => (f i).coeff (p ^ e.1), fun u => ?_⟩
  have hu : MvPolynomial.eval u P = ∑ i, (f i).eval (u i) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    show A _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hf i (u i)).symm
  rw [hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinj : Function.Injective fun e : Fin (E + 1) => p ^ e.1 :=
    fun a b h => Fin.ext (Nat.pow_right_injective hp1 h)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
    ← Finset.sum_image (f := fun n => (f i).coeff n * u i ^ n) (fun a _ b _ h => hinj h)]
  refine Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_)
  · rw [Polynomial.mem_support_iff] at hn
    have hpow := additive_poly_coeff_pow p (f i) (hfadd i) n hn
    refine Finset.mem_image.2 ⟨⟨multiplicity p n, ?_⟩, Finset.mem_univ _, hpow.symm⟩
    have h1 : multiplicity p n < p ^ multiplicity p n := Nat.lt_pow_self hp1
    have h2 : n ≤ (f i).natDegree := Polynomial.le_natDegree_of_ne_zero hn
    have h3 : (f i).natDegree ≤ E :=
      Finset.single_le_sum (f := fun i => (f i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · rw [Polynomial.notMem_support_iff] at hn
    rw [hn, zero_mul]

/-- **Z7a. A proper closed additive subgroup is killed by a nonzero `p`-polynomial**
(proof of Proposition `translate`, third paragraph): a nonzero polynomial of least degree
vanishing on `U` is additive (`additive_of_min_vanish`), hence a `p`-polynomial
(`additive_is_pPoly`). -/
theorem exists_pPoly_vanishing {Ω κ : Type*} [Field Ω] [Infinite Ω] [Fintype κ] (p : ℕ)
    [Fact p.Prime] [CharP Ω p] (U : AddSubgroup (κ → Ω)) (hcl : zcl (U : Set (κ → Ω)) ⊆ U)
    (hU : (U : Set (κ → Ω)) ≠ Set.univ) :
    ∃ (E : ℕ) (a : κ → Fin (E + 1) → Ω), a ≠ 0 ∧
      ∀ u ∈ U, ∑ i, ∑ e : Fin (E + 1), a i e * u i ^ (p ^ e.1) = 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v ∉ (U : Set (κ → Ω)) := by
    by_contra h
    push Not at h
    exact hU (Set.eq_univ_of_forall h)
  have hv' : v ∉ zcl (U : Set (κ → Ω)) := fun h => hv (hcl h)
  rw [mem_zcl] at hv'
  push Not at hv'
  obtain ⟨Φ, hΦU, hΦv⟩ := hv'
  have hex : ∃ n, ∃ Q : MvPolynomial κ Ω, Q ≠ 0 ∧ (∀ u ∈ U, MvPolynomial.eval u Q = 0) ∧
      Q.totalDegree = n :=
    ⟨_, Φ, fun h => hΦv (by rw [h, map_zero]), hΦU, rfl⟩
  obtain ⟨P, hP0, hPU, hPdeg⟩ := Nat.find_spec hex
  have hmin : ∀ Q : MvPolynomial κ Ω, Q ≠ 0 → (∀ u ∈ U, MvPolynomial.eval u Q = 0) →
      P.totalDegree ≤ Q.totalDegree := fun Q hQ hQU => by
    rw [hPdeg]
    exact Nat.find_min' hex ⟨Q, hQ, hQU, rfl⟩
  have hadd := additive_of_min_vanish U P hP0 hPU hmin
  obtain ⟨E, a, ha⟩ := additive_is_pPoly p P hadd
  refine ⟨E, a, fun h0 => hP0 ?_, fun u hu => by rw [← ha u]; exact hPU u hu⟩
  refine MvPolynomial.funext fun u => ?_
  rw [ha u, h0, map_zero]
  simp

/-! #### Z7b split (opus-zn): the Galois action on `p`-polynomial coefficients

Generic linear algebra in `PhaseCPPoly.lean` (`PPoly.pAnn_eq_bot_of_classes`); here the
Drinfeld-specific inputs: the matrices of the linear parts of Galois points (`linMat`, block
diagonal for the classes `λ`), stability of `U` (`Uset_linMat`), no nonzero `p`-polynomial in one
class vanishes on `U` (`pAnn_single_class`, from `hdense`), and the representation-theoretic core
(`no_common_constituent`, Lemma `twistsep`). -/

theorem gact_apply (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq)
    (u : CIdx D.ψ D.nL × Fin l → OmT Fq) (lam : Fin ℓ) (k : Fin (D.nL lam)) (j : Fin (D.ψ lam).r)
    (a : Fin l) : gact D g u (⟨lam, k, j⟩, a) = ∑ i : Fin (D.ψ lam).r,
      tlMul l (fun a' => g (.inl (⟨lam, j, i⟩, a'))) (fun a' => u (⟨lam, k, i⟩, a')) a := by
  simp only [gact, gmul, idPtR, add_sub_cancel_left]

/-- The action `u ↦ ρ(g) u` of the linear part of `g` on translations, as a linear map. -/
def gactₗ (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq) :
    (CIdx D.ψ D.nL × Fin l → OmT Fq) →ₗ[OmT Fq] (CIdx D.ψ D.nL × Fin l → OmT Fq) where
  toFun := gact D g
  map_add' u v := by
    funext ⟨⟨lam, k, j⟩, a⟩
    simp only [gact_apply, Pi.add_apply, tlMul_eq_sum, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext ⟨⟨lam, k, j⟩, a⟩
    simp only [gact_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, tlMul_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
    ring

/-- The matrix of `gactₗ D g`. -/
def linMat (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq) :
    CIdx D.ψ D.nL × Fin l → CIdx D.ψ D.nL × Fin l → OmT Fq :=
  LinearMap.toMatrix' (gactₗ D g)

theorem gact_eq_linMat (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq)
    (u : CIdx D.ψ D.nL × Fin l → OmT Fq) :
    gact D g u = fun i => ∑ j, linMat D g i j * u j := by
  funext i
  have := congrFun (LinearMap.toMatrix'_mulVec (gactₗ D g) u) i
  exact this.symm

/-- **(S) `linMat` is block diagonal for the classes `λ`.** -/
theorem linMat_block (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq)
    (i j : CIdx D.ψ D.nL × Fin l) (hij : i.1.1 ≠ j.1.1) : linMat D g i j = 0 := by
  classical
  obtain ⟨⟨lam, k, j'⟩, a⟩ := i
  rw [linMat, LinearMap.toMatrix'_apply]
  show gact D g _ _ = 0
  rw [gact_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (fun a' : Fin l => (Pi.single j (1 : OmT Fq) : CIdx D.ψ D.nL × Fin l → OmT Fq)
      (⟨lam, k, i⟩, a')) = fun _ => 0 := by
    funext a'
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact hij rfl
  rw [this, tlMul_zero_right]

/-- The matrices of the linear parts of the Galois points of `Aut(L̄/K₂)`. -/
def galLin (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) (l : ℕ) :
    Set (CIdx D.ψ D.nL × Fin l → CIdx D.ψ D.nL × Fin l → OmT Fq) :=
  {M | ∃ g ∈ galSet D K₂ l, M = linMat D g}

/-- `U` is stable under the linear parts of the Galois points (`Uset_gact`). -/
theorem Uset_linMat (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) : ∀ M ∈ galLin D K₂ l, ∀ u ∈ Uset D K₂ l, (fun i => ∑ j, M i j * u j) ∈ Uset D K₂ l := by
  rintro M ⟨g, hg, rfl⟩ u hu
  rw [← gact_eq_linMat]
  exact Uset_gact D K₂ l (galSet_subset_Htil D K₂ l hg) hu

/-- **Z7b-1 (M). No nonzero `p`-polynomial in the coordinates of one class vanishes on `U`**
(proof of Proposition `translate`, last paragraph: "since `U` projects onto each class"; from the
density of the projection `projLam` and uniqueness of `p`-polynomial coefficients). -/
theorem pAnn_single_class (D : TData Fq K₀ ℓ) (K₂ : IntermediateField K₀ (AlgebraicClosure K₀))
    (l : ℕ) (hdense : ∀ lam (Φ : MvPolynomial ((Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l) (OmT Fq)),
      (∀ u ∈ Uset D K₂ l, MvPolynomial.eval (projLam D lam u) Φ = 0) → Φ = 0)
    (E : ℕ) (lam : Fin ℓ) (a : CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq)
    (ha : a ∈ PPoly.pAnn (ringChar Fq) E (Uset D K₂ l))
    (hcls : PPoly.clsProj (fun i : CIdx D.ψ D.nL × Fin l => i.1.1) lam a = a) : a = 0 := by
  classical
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  let b : (Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l → Fin (E + 1) → OmT Fq :=
    fun q e => a (⟨lam, q.1⟩, q.2) e
  let emb : (Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l → CIdx D.ψ D.nL × Fin l :=
    fun q => (⟨lam, q.1⟩, q.2)
  have hemb : Function.Injective emb := by
    rintro ⟨q1, q2⟩ ⟨q1', q2'⟩ h
    simp only [emb, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    rw [h.1, h.2]
  have hoff : ∀ x : CIdx D.ψ D.nL × Fin l, x.1.1 ≠ lam → ∀ e, a x e = 0 := by
    intro x hx e
    rw [← hcls]
    simp [PPoly.clsProj, hx]
  have key : ∀ u, PPoly.pEval (ringChar Fq) a u =
      PPoly.pEval (ringChar Fq) b (projLam D lam u) := by
    intro u
    refine (Fintype.sum_of_injective emb hemb _ _ ?_ fun q => rfl).symm
    rintro ⟨⟨lam', kj⟩, a'⟩ hx
    have hne : lam' ≠ lam := by
      rintro rfl
      exact hx ⟨(kj, a'), rfl⟩
    exact Finset.sum_eq_zero fun e _ => by rw [hoff _ hne e, zero_mul]
  have hb : b = 0 := by
    refine (PPoly.pPoly_eq_zero_iff hp.one_lt b).1 (hdense lam _ fun u hu => ?_)
    rw [PPoly.eval_pPoly, ← key]
    exact ha u hu
  funext ⟨⟨lam', kj⟩, a'⟩ e
  by_cases hx : lam' = lam
  · subst hx
    exact congrFun (congrFun hb (kj, a')) e
  · exact hoff _ hx e

/-- **(S) `linMat` is block diagonal for the copies `k` within one class.** -/
theorem linMat_block_k (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq) (lam : Fin ℓ)
    (k k' : Fin (D.nL lam)) (j i : Fin (D.ψ lam).r) (a a' : Fin l) (hk : k ≠ k') :
    linMat D g (⟨lam, k, j⟩, a) (⟨lam, k', i⟩, a') = 0 := by
  classical
  rw [linMat, LinearMap.toMatrix'_apply]
  show gact D g _ _ = 0
  rw [gact_apply]
  refine Finset.sum_eq_zero fun i' _ => ?_
  have : (fun a'' : Fin l => (Pi.single (⟨lam, k', i⟩, a') (1 : OmT Fq) :
      CIdx D.ψ D.nL × Fin l → OmT Fq) (⟨lam, k, i'⟩, a'')) = fun _ => 0 := by
    funext a''
    refine Pi.single_eq_of_ne ?_ _
    intro h
    simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    exact hk h.1.1
  rw [this, tlMul_zero_right]

/-- The diagonal block `(λ, k)` of a matrix on translation coordinates. -/
def diagBlk (D : TData Fq K₀ ℓ) {l : ℕ} (M : CIdx D.ψ D.nL × Fin l → CIdx D.ψ D.nL × Fin l → OmT Fq)
    (lam : Fin ℓ) (k : Fin (D.nL lam)) :
    Fin (D.ψ lam).r × Fin l → Fin (D.ψ lam).r × Fin l → OmT Fq :=
  fun x y => M (⟨lam, k, x.1⟩, x.2) (⟨lam, k, y.1⟩, y.2)

/-- The diagonal blocks of `linMat D g` are the Taylor matrices of the `λ`-block of `g` acting on
`T_l^{r_λ}` (independent of `k`). -/
theorem diagBlk_linMat (D : TData Fq K₀ ℓ) {l : ℕ} (g : GVar D.ψ D.nL l → OmT Fq) (lam : Fin ℓ)
    (k : Fin (D.nL lam)) (x y : Fin (D.ψ lam).r × Fin l) :
    diagBlk D (linMat D g) lam k x y =
      if h : y.2.1 ≤ x.2.1 then g (.inl (⟨lam, x.1, y.1⟩, ⟨x.2.1 - y.2.1, by omega⟩)) else 0 := by
  classical
  obtain ⟨j, a⟩ := x
  obtain ⟨i, a'⟩ := y
  simp only [diagBlk, linMat, LinearMap.toMatrix'_apply]
  show gact D g _ _ = _
  rw [gact_apply]
  simp only [tlMul_eq_sum, Pi.single_apply, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq,
    true_and, mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single a']
  · simp only [ite_true]
    split_ifs <;> rfl
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The component `(λ, k, e)` of a coefficient vector. -/
def coeffComp (D : TData Fq K₀ ℓ) {l E : ℕ} (lam : Fin ℓ) (k : Fin (D.nL lam)) (e : Fin (E + 1)) :
    (CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq) →ₗ[OmT Fq] (Fin (D.ψ lam).r × Fin l → OmT Fq)
    where
  toFun a := fun x => a (⟨lam, k, x.1⟩, x.2) e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **(S) The components are equivariant** (`twistAct` on the component `(λ, k, e)` is the
twisted dual action `twB` of the diagonal block). -/
theorem coeffComp_twistAct (D : TData Fq K₀ ℓ) {l E : ℕ} (g : GVar D.ψ D.nL l → OmT Fq)
    (lam : Fin ℓ) (k : Fin (D.nL lam)) (e : Fin (E + 1))
    (a : CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq) :
    coeffComp D lam k e (PPoly.twistAct (ringChar Fq) (linMat D g) a) =
      PPoly.twB (ringChar Fq) e.1 (diagBlk D (linMat D g) lam k) (coeffComp D lam k e a) := by
  classical
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  funext y
  let emb : Fin (D.ψ lam).r × Fin l → CIdx D.ψ D.nL × Fin l := fun x => (⟨lam, k, x.1⟩, x.2)
  have hemb : Function.Injective emb := by
    rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ h
    simp only [emb, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    rw [h.1, h.2]
  refine (Fintype.sum_of_injective emb hemb _ _ ?_ fun x => rfl).symm
  rintro ⟨⟨lam', k', i⟩, a'⟩ hx
  have h0 : linMat D g (⟨lam', k', i⟩, a') (⟨lam, k, y.1⟩, y.2) = 0 := by
    by_cases hl : lam' = lam
    · subst hl
      refine linMat_block_k D g lam' k' k i y.1 a' y.2 fun hk => hx ⟨(i, a'), ?_⟩
      rw [hk]
    · exact linMat_block D g _ _ hl
  rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

/-- The Galois matrix `ρ_λ(σ)` over `Ω` (coordinates in the Tate basis `ω_λ`). -/
def rhoOm (D : TData Fq K₀ ℓ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (lam : Fin ℓ) :
    Fin (D.ψ lam).r → Fin (D.ψ lam).r → OmT Fq :=
  fun j i => toOm Fq (HahnSeries.ofPowerSeries ℤ Fq (rhoG (D.ψ lam) (D.ω lam) σ j i))

/-- **Z7b-2'' (L). Lemma `twistsep`, representation form.** For classes `λ ≠ μ` and exponents
`e, e'`, no simple subspace of `Ω^{r_λ}` stable under the twisted dual action
`c ↦ (ρ_λ(σ)^{(p^e)})^T c` of `Aut(L̄/K₂)` embeds equivariantly into `Ω^{r_μ}` with the action
`c ↦ (ρ_μ(σ)^{(p^{e'})})^T c`. Route (§`sec:galois`): `V_ψ ⊗ Ω = ⊕_η V_{ψ,η}` (`E_T` separable,
its factors split over `Ω`), each `V_{ψ,η}` irreducible on the Galois group of every finite
extension (`H_Pink`, open image, and Taylor density); so a simple subspace of the twisted dual is a
twisted dual `V_{ψ_λ,η}^{∨,(p^e)}`, and an equivariant embedding gives
`V_{ψ_λ,η}^{(p^e)} ≅ V_{ψ_μ,η'}^{(p^{e'})}` on `Aut(L̄/K₂)`, contradicting Lemma `twistsep`: untwist
to `V_{ψ',η'}^{(1/m)}`, the converse construction of §`sec:norm` (`m`-th roots of the towers) gives a
nonzero equivariant map `V_ψ → V_χ ⊗ Ω`, `H_Tate.nonzero_morphism` an isogeny over a finite
extension, contradicting `hiso` (`m = 1`) or `hsep` via `not_sep_of_pow_eq_theta` (`m > 1`). -/
theorem twistsep_rep (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂]
    (lam mu : Fin ℓ) (hne : lam ≠ mu) (e e' : ℕ)
    (T : Submodule (OmT Fq) (Fin (D.ψ lam).r → OmT Fq)) (hT0 : T ≠ ⊥)
    (hTst : ∀ σ ∈ {σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ | ∀ y ∈ K₂, σ y = y},
      ∀ w ∈ T, PPoly.twB (ringChar Fq) e (rhoOm D σ lam) w ∈ T)
    (hTmin : ∀ T' ≤ T, (∀ σ ∈ {σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ |
      ∀ y ∈ K₂, σ y = y}, ∀ w ∈ T', PPoly.twB (ringChar Fq) e (rhoOm D σ lam) w ∈ T') →
      T' = ⊥ ∨ T' = T)
    (f : T →ₗ[OmT Fq] (Fin (D.ψ mu).r → OmT Fq)) (hf : Function.Injective f)
    (hfeq : ∀ σ (hσ : σ ∈ {σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ |
      ∀ y ∈ K₂, σ y = y}) w (hw : w ∈ T),
      f ⟨PPoly.twB (ringChar Fq) e (rhoOm D σ lam) w, hTst σ hσ w hw⟩ =
        PPoly.twB (ringChar Fq) e' (rhoOm D σ mu) (f ⟨w, hw⟩)) : False :=
  -- proof in `PhaseCTwistsep.lean` (`hTmin` is not needed: semisimplicity, `twB_complement`)
  twistsep_rep_core hP hT ⟨D.hfg, D.ψ, D.hs, D.hHom, D.hsep, D.hiso, D.ω, D.hω, D.hωb⟩ K₂ lam mu
    hne e e' T hT0 hTst f hf hfeq

/-- The diagonal blocks of the Galois points are block lower triangular in the Taylor levels,
with diagonal blocks `ρ_λ(σ)`. -/
theorem diagBlk_galPt_low (D : TData Fq K₀ ℓ) {l : ℕ}
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (lam : Fin ℓ) (k : Fin (D.nL lam)) :
    (∀ x (a : Fin l) y (a' : Fin l), a.1 < a'.1 →
      diagBlk D (linMat D (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)) lam k (x, a) (y, a') = 0) ∧
    ∀ x y (a : Fin l),
      diagBlk D (linMat D (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)) lam k (x, a) (y, a) =
        rhoOm D σ lam x y := by
  refine ⟨fun x a y a' h => ?_, fun x y a => ?_⟩
  · rw [diagBlk_linMat, dif_neg (by simp only; omega)]
  · rw [diagBlk_linMat, dif_pos le_rfl]
    have h0 : ∀ f : PowerSeries Fq, hasse 0 f = f := fun f => by
      ext n
      simp [hasse, PowerSeries.coeff_mk]
    simp only [Function.comp, galPt, Nat.sub_self, h0, rhoOm]

/-- **Z7b-2' (M, from Z7b-2''). Lemma `twistsep` on Taylor coefficient blocks.** For classes `λ ≠ μ`, no simple
subspace `T` of the class-`λ` block `Ω^{r_λ × l}`, stable under the twisted dual action
`c ↦ (ρ_λ(σ)^{(p^e)})^T c` of the Taylor matrices of the Galois points of `Aut(L̄/K₂)`
(`diagBlk_linMat`), embeds equivariantly into the class-`μ` block with the action twisted by
`p^{e'}`. Route: filtering `T_l^{r}` by powers of `ε` (the Taylor matrix is `ρ` modulo `ε`), the
simple constituents of the twisted duals are the twisted duals of the `V_{ψ,η}` (`η : E_ψ → Ω`),
irreducible on the Galois group of every finite extension by `H_Pink` and Taylor density (the
one-module closure is the full unit group of the Taylor algebra; Hensel lifting of the factors of
`E_T`); a common constituent `V_{ψ_λ,η}^{(p^a)} ≅ V_{ψ_μ,η'}^{(p^{a'})}` contradicts Lemma `twistsep`:
untwisting, the converse construction of §`sec:norm` (`m`-th roots of the towers) gives a nonzero
equivariant map of Tate modules, `H_Tate.nonzero_morphism` an isogeny over a finite extension,
contradicting `hiso` (`m = 1`) or `hsep` via `not_sep_of_pow_eq_theta` (`m > 1`). -/
theorem no_twisted_block_iso (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (l : ℕ)
    (lam mu : Fin ℓ) (hne : lam ≠ mu) (k : Fin (D.nL lam)) (k' : Fin (D.nL mu)) (e e' : ℕ)
    (T : Submodule (OmT Fq) (Fin (D.ψ lam).r × Fin l → OmT Fq)) (hT0 : T ≠ ⊥)
    (hTst : ∀ M ∈ galLin D K₂ l, ∀ w ∈ T,
      PPoly.twB (ringChar Fq) e (diagBlk D M lam k) w ∈ T)
    (hTmin : ∀ T' ≤ T, (∀ M ∈ galLin D K₂ l, ∀ w ∈ T',
      PPoly.twB (ringChar Fq) e (diagBlk D M lam k) w ∈ T') → T' = ⊥ ∨ T' = T)
    (f : T →ₗ[OmT Fq] (Fin (D.ψ mu).r × Fin l → OmT Fq)) (hf : Function.Injective f)
    (hfeq : ∀ M (hM : M ∈ galLin D K₂ l) w (hw : w ∈ T),
      f ⟨PPoly.twB (ringChar Fq) e (diagBlk D M lam k) w, hTst M hM w hw⟩ =
        PPoly.twB (ringChar Fq) e' (diagBlk D M mu k') (f ⟨w, hw⟩)) : False := by
  classical
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  let I := {σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀ | ∀ y ∈ K₂, σ y = y}
  let Mσ : (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) →
      CIdx D.ψ D.nL × Fin l → CIdx D.ψ D.nL × Fin l → OmT Fq :=
    fun σ => linMat D (toOm Fq ∘ galPt D.ψ D.ω D.nL D.x l σ)
  have hMσ : ∀ σ ∈ I, Mσ σ ∈ galLin D K₂ l := fun σ hσ => ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
  have hgal : ∀ M ∈ galLin D K₂ l, ∃ σ ∈ I, M = Mσ σ := by
    rintro M ⟨g, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  -- the top level of `T`
  obtain ⟨m₁, hvan₁, c₁, hc₁T, hc₁⟩ := PPoly.exists_top_level T hT0
  -- extend `f` and take the top level of its image
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  have hFf : ∀ w (hw : w ∈ T), F w = f ⟨w, hw⟩ := fun w hw => by
    rw [← hF]
    rfl
  let T₂ := LinearMap.range f
  have hT₂0 : T₂ ≠ ⊥ := by
    intro h
    obtain ⟨c, hcT, hc0⟩ := (Submodule.ne_bot_iff T).1 hT0
    have : f ⟨c, hcT⟩ ∈ T₂ := LinearMap.mem_range_self f _
    rw [h, Submodule.mem_bot, ← map_zero f] at this
    exact hc0 (congrArg Subtype.val (hf this))
  obtain ⟨m₂, hvan₂, d, hdT₂, hd⟩ := PPoly.exists_top_level T₂ hT₂0
  obtain ⟨⟨c₂, hc₂T⟩, rfl⟩ := hdT₂
  obtain ⟨T₁, hT₁0, hT₁st, hT₁min, f₁, hf₁, hf₁eq⟩ := PPoly.simple_transfer_gen I
    (fun σ => PPoly.twB (ringChar Fq) e (diagBlk D (Mσ σ) lam k))
    (fun σ => PPoly.twB (ringChar Fq) e (rhoOm D σ lam))
    (fun σ => PPoly.twB (ringChar Fq) e' (rhoOm D σ mu)) T
    (fun σ hσ w hw => hTst _ (hMσ σ hσ) w hw)
    (fun T' hT'T hT' => hTmin T' hT'T fun M hM w hw => by
      obtain ⟨σ, hσ, rfl⟩ := hgal M hM
      exact hT' σ hσ w hw)
    (PPoly.lvl m₁) ((PPoly.lvl m₂).comp F)
    (fun σ _ w hw => PPoly.lvl_twB (ringChar Fq) e _ _ (diagBlk_galPt_low D σ lam k).1
      (diagBlk_galPt_low D σ lam k).2 m₁ w (hvan₁ w hw))
    (fun σ hσ w hw => by
      have hw' := hTst _ (hMσ σ hσ) w hw
      simp only [LinearMap.comp_apply]
      rw [hFf _ hw', hFf w hw, hfeq _ (hMσ σ hσ) w hw]
      exact PPoly.lvl_twB (ringChar Fq) e' _ _ (diagBlk_galPt_low D σ mu k').1
        (diagBlk_galPt_low D σ mu k').2 m₂ _ (hvan₂ _ (LinearMap.mem_range_self f _)))
    ⟨c₁, hc₁T, hc₁⟩ ⟨c₂, hc₂T, by simpa [hFf c₂ hc₂T] using hd⟩
  exact twistsep_rep hP hT D K₂ lam mu hne e e' T₁ hT₁0 hT₁st hT₁min f₁ hf₁ hf₁eq

/-- **Z7b-2 (M, from Z7b-2'). No simple Galois-stable space of `p`-polynomial coefficients projects injectively
onto two classes** (proof of Proposition `translate`, last paragraph, and Lemma `twistsep`).
Route: the class-`λ` coefficient space is `⊕_{k, e ≤ E}` of the Frobenius twists `(p^e)` of the
duals of the column spaces `T_l^{r_λ}` (action `a_e ↦ (ρ^{(p^e)})^T a_e`, `PPoly.twistAct`);
filtering by powers of `ε` its simple constituents are the twisted duals of the `V_{ψ_λ,η}`
(Taylor coordinates of `ρ` are `ρ` modulo `ε`), irreducible on the Galois group of every finite
extension by `H_Pink` and Taylor density (one-module closure); an injective equivariant image of the
simple `S` in both classes gives a common constituent `V_{ψ_λ,η}^{(p^a)} ≅ V_{ψ_μ,η'}^{(p^{a'})}`
over `Aut(L̄/K₂)`, contradicting Lemma `twistsep`: after untwisting, the converse construction of
§`sec:norm` gives a nonzero equivariant map of Tate modules, `H_Tate.nonzero_morphism` an isogeny
over a finite extension, contradicting `hiso` (`m = 1`) or `not_sep_of_pow_eq_theta` with `hsep`
(`m > 1`). -/
theorem no_common_constituent (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (l E : ℕ)
    (S : Submodule (OmT Fq) (CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq))
    (hS : PPoly.IsSimpleStable (ringChar Fq) (galLin D K₂ l) S) (lam mu : Fin ℓ)
    (hne : lam ≠ mu) :
    ¬ (Set.InjOn (PPoly.clsProj (fun i : CIdx D.ψ D.nL × Fin l => i.1.1) lam)
        (S : Set (CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq)) ∧
      Set.InjOn (PPoly.clsProj (fun i : CIdx D.ψ D.nL × Fin l => i.1.1) mu)
        (S : Set (CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq))) := by
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨a, haS, ha0⟩ := (Submodule.ne_bot_iff S).1 hS.1
  -- a nonzero component of `a` in the class `c`
  have hcomp : ∀ c : Fin ℓ, Set.InjOn (PPoly.clsProj (fun i : CIdx D.ψ D.nL × Fin l => i.1.1) c)
      (S : Set (CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq)) →
      ∃ (k : Fin (D.nL c)) (e : Fin (E + 1)), coeffComp D c k e a ≠ 0 := by
    intro c hc
    have hne0 : PPoly.clsProj (fun i : CIdx D.ψ D.nL × Fin l => i.1.1) c a ≠ 0 := by
      intro h
      refine ha0 (hc haS S.zero_mem ?_)
      rw [h]
      funext i e
      simp [PPoly.clsProj]
    by_contra hall
    push Not at hall
    refine hne0 (funext fun ⟨⟨c', k, j⟩, a'⟩ => funext fun e => ?_)
    by_cases hcc : c' = c
    · subst hcc
      have := congrFun (hall k e) (j, a')
      simpa [PPoly.clsProj, coeffComp] using this
    · simp [PPoly.clsProj, hcc]
  obtain ⟨k, e, hk⟩ := hcomp lam h1
  obtain ⟨k', e', hk'⟩ := hcomp mu h2
  obtain ⟨T, hT0, hTst, hTmin, f, hf, hfeq⟩ := PPoly.simple_transfer (ringChar Fq)
    (galLin D K₂ l) S hS (fun M => PPoly.twB (ringChar Fq) e.1 (diagBlk D M lam k))
    (fun M => PPoly.twB (ringChar Fq) e'.1 (diagBlk D M mu k'))
    (coeffComp D lam k e) (coeffComp D mu k' e')
    (by rintro M ⟨g, -, rfl⟩ b; exact coeffComp_twistAct D g lam k e b)
    (by rintro M ⟨g, -, rfl⟩ b; exact coeffComp_twistAct D g mu k' e' b)
    ⟨a, haS, hk⟩ ⟨a, haS, hk'⟩
  exact no_twisted_block_iso hP hT D K₂ l lam mu hne k k' e.1 e'.1 T hT0 hTst hTmin f hf hfeq

/-- **Z7b (L). No nonzero `p`-polynomial vanishes on `U`** (proof of Proposition `translate`, last
paragraph, and Lemma `twistsep`). Route: the coefficient vectors `a` (for fixed `E`) of the
`p`-polynomials vanishing on `U` form a finite-dimensional `Ω`-space `𝒜`, stable under `H` acting by
`a_e ↦ (g⁻¹)^{(p^e), T} a_e` (`Uset_gact`, `Htil_inv`); by `hdense` a nonzero `a ∈ 𝒜` has nonzero
components in at least two classes `λ ≠ μ` (a component supported on one class vanishes on the
dense projection `projLam`); so a simple `H`-submodule of `𝒜` embeds into the spaces of both classes,
which are sums of Frobenius twists of duals of the column spaces `T_l^{r}`; filtering by powers of
`ε` (simple factors `V_{ψ,η}`, one-module closure from `H_Pink`) gives a common constituent
`V_{ψ_λ,η}^{(p^a)} ≅ V_{ψ_μ,η'}^{(p^{a'})}` on the Galois group of a finite extension, contradicting
Lemma `twistsep` (`H_Tate.nonzero_morphism`, the converse construction of §`sec:norm`,
`not_sep_of_pow_eq_theta`, `hiso`). -/
theorem no_pPoly_vanishing (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (l : ℕ)
    (hdense : ∀ lam (Φ : MvPolynomial ((Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l) (OmT Fq)),
      (∀ u ∈ Uset D K₂ l, MvPolynomial.eval (projLam D lam u) Φ = 0) → Φ = 0)
    (E : ℕ) (a : CIdx D.ψ D.nL × Fin l → Fin (E + 1) → OmT Fq)
    (ha : ∀ u ∈ Uset D K₂ l, ∑ i, ∑ e : Fin (E + 1), a i e * u i ^ (ringChar Fq ^ e.1) = 0) :
    a = 0 := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (OmT Fq) (ringChar Fq) :=
    charP_of_injective_ringHom ((algebraMap (LaurentSeries Fq) (OmT Fq)).comp
      (HahnSeries.C : Fq →+* LaurentSeries Fq)).injective _
  have hbot := PPoly.pAnn_eq_bot_of_classes (ringChar Fq) (fun i : CIdx D.ψ D.nL × Fin l => i.1.1)
    E (Uset D K₂ l) (galLin D K₂ l)
    (by rintro M ⟨g, -, rfl⟩ i j hij; exact linMat_block D g i j hij)
    (Uset_linMat D K₂ l) (fun lam a ha hcls => pAnn_single_class D K₂ l hdense E lam a ha hcls)
    (fun S hS lam mu hne => no_common_constituent hP hT D K₂ l E S hS lam mu hne)
  have : a ∈ PPoly.pAnn (ringChar Fq) E (Uset D K₂ l) := ha
  rw [hbot] at this
  exact this

/-- **Z7. `U = V` from dense projections** (proof of Proposition `translate`, last two
paragraphs), assembled from `exists_pPoly_vanishing` and `no_pPoly_vanishing`. -/
theorem Uset_eq_univ_of_dense (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₂ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₂] (l : ℕ)
    (hdense : ∀ lam (Φ : MvPolynomial ((Fin (D.nL lam) × Fin (D.ψ lam).r) × Fin l) (OmT Fq)),
      (∀ u ∈ Uset D K₂ l, MvPolynomial.eval (projLam D lam u) Φ = 0) → Φ = 0) :
    Uset D K₂ l = Set.univ := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (OmT Fq) (ringChar Fq) :=
    charP_of_injective_ringHom ((algebraMap (LaurentSeries Fq) (OmT Fq)).comp
      (HahnSeries.C : Fq →+* LaurentSeries Fq)).injective _
  by_contra hU
  obtain ⟨E, a, ha0, ha⟩ := exists_pPoly_vanishing (ringChar Fq) (UsetAdd D K₂ l)
    (Uset_closed D K₂ l) hU
  exact ha0 (no_pPoly_vanishing hP hT D K₂ l hdense E a ha)

/-- **Proposition `translate`**: `U = V` (for the Galois points of any finite extension `K₁`). -/
theorem translate_prop (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (D : TData Fq K₀ ℓ)
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ) :
    Uset D K₁ l = Set.univ := by
  obtain ⟨K₂, hK, hfd, z, hz, hcomm, hinv⟩ := exists_central hP D K₁ l
  have := hfd
  have h2 := Uset_eq_univ_of_dense hP hT D K₂ l
    fun lam Φ hΦ => Uset_proj_dense hP D K₂ l z hz hcomm hinv lam Φ hΦ
  exact Set.eq_univ_of_univ_subset (h2 ▸ Uset_anti D hK l)

/-- **`translate_core` (statement of `PhaseCColumns.translate_core`), proved from Proposition
`translate`** (with `b = 0`). -/
theorem translate_core_proof (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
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
    (K₁ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ K₁] (l : ℕ) :
    ∃ b : ℕ, ∀ Ψ : MvPolynomial (GVar ψ nL l) (LaurentSeries Fq),
      (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) →
        MvPolynomial.eval (galPt ψ ω nL x l σ) Ψ = 0) →
      ∀ c : CIdx ψ nL → PowerSeries Fq, (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) →
        MvPolynomial.eval (idPt ψ nL l (taylorPt l c)) Ψ = 0 := by
  let D : TData Fq K₀ ℓ := ⟨hfg, ψ, hs, hHom, hsep, hiso, ω, hω, hωb, nL, α, hα, x, hx0, hx⟩
  refine ⟨0, fun Ψ hΨ c _ => ?_⟩
  have hU := translate_prop hP hT D K₁ l
  have hmem : idPtR D.ψ D.nL l (toOm Fq ∘ taylorPt l c) ∈ Htil D K₁ l := by
    have : toOm Fq ∘ taylorPt l c ∈ Uset D K₁ l := hU ▸ Set.mem_univ _
    exact this
  have key : ∀ p : GVar ψ nL l → LaurentSeries Fq,
      MvPolynomial.eval (toOm Fq ∘ p) (MvPolynomial.map (toOm Fq) Ψ) =
        toOm Fq (MvPolynomial.eval p Ψ) := fun p => by
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left]
    rfl
  apply (toOm Fq).injective
  rw [map_zero, ← key, idPt_eq_idPtR, idPtR_map]
  refine mem_zcl.1 hmem.1 _ ?_
  rintro s ⟨σ, hσ, rfl⟩
  rw [key, hΨ σ hσ, map_zero]

end Main

end

end Columns

end DenisAxSchanuel
