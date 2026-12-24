module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCKummerRow
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCNorthcott
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCNorthcottFrame

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Phase C wave 3: split of `kummer_span` (the spanning part of Lemma `kum`)

Preprint `main.tex`, §`sec:galois`, subsection "One module", proof of Lemma `kum`, first three
paragraphs. The statement `kummer_span` lives in `Drinfeld/PhaseCKummer.lean` (by opus-c2); this
file proves it as `kummer_span_proof` (same statement) from named pieces.

## Route decision for the finiteness step (no projective geometry)

The preprint bounds the pole orders of the elements `y_m ∈ K₀` on a normal projective model of
`K₀` and uses finiteness of global sections (Hartshorne III.5). Poonen's Mordell-Weil theorem
(`ψ(K₀) ≅ torsion ⊕ free of countable rank`) is no shortcut: its proof rests on the same kind of
Northcott finiteness, and countable rank alone does not give finiteness of the `y_m`. We replace
the projective model by an **affine valuative Northcott frame** (`NorthcottFrame`):

* a subring `P ⊆ K₀` (a Noether normalization `𝔽_q[z_1, …, z_n]` of the `𝔽_q`-algebra generated
  by the given finitely many elements and generators of `K₀`, Mathlib
  `exists_finite_inj_algHom_of_fg`), over which the given elements are integral;
* finitely many subrings `O_i ⊆ K₀` with elements `u_i ∈ O_i` (the degree-in-`z_i` valuation rings
  of `𝔽_q(z)` and `u_i = z_i⁻¹`) such that every `a ∈ K₀` becomes integral over `O_i` after
  multiplication by a power of `u_i`;
* *Northcott*: `{y | y integral over P, u_i^B y integral over O_i for all i}` is finite (the
  minimal polynomial of `y` over `𝔽_q(z)` has coefficients in `𝔽_q[z]` of degree `≤ jB` in every
  `z_i`, and degree `≤ [K₀ : 𝔽_q(z)]`).

The growth estimate is then done one valuation subring at a time (`kum_val_bound`: leading term
dominance of `ψ_T` and an ordered-group computation), and integral closures are intersections
of valuation subrings (Mathlib `Subring.eq_iInf_of_isIntegrallyClosedIn`). This gives the clean
Drinfeld-module statement `drinfeld_division_finite`, which is all the finiteness Lemma `kum`
needs.

## Split

Write `Ω = AlgebraicClosure K₀`, `M = (T_T ψ)^d`, `W = cocycImage ψ x`, `O = 𝔽_q⟦T⟧`.

* `kum_tower_fg` (M): `T_T ψ` is a finitely generated `O`-module (successive approximation,
  `tower_div`, finiteness of `ker ψ_T`).
* `kummer_span_of_full` (E): if `oSpan W ⊇ T^{c₀} M` then `kummer_span`'s conclusion.
* `kum_commutant_stable` (M, from `H_Pink`): `T^{c₁} X (W) ⊆ W` for every commutant
  endomorphism `X` (`1 + T^{c₁} X` is a tower automorphism, `cocyc_conj`).
* `kum_row_of_stable` (L, algebra): an `O`-submodule of `M` stable under `T^{c₁} X` for all
  commutant `X` and of infinite colength is killed by a nonzero row over `R ⊗ O` (`KumRow`).
  Route: `R` free of finite rank over `A` (basis `e_s`), `E_T = R ⊗ K_T` a product of fields,
  matrix units over each deficient field factor (preprint, first paragraph of the proof).
* `kum_full_of_noRow` (E/M): the two previous items give `T^{c₀} M ⊆ oSpan W` if no row exists.
* `kum_row_descent` (M/L): a row gives `y_m ∈ K₀` with
  `ψ_{T^m}(y_m) = ψ_{T^b}(∑_i a_{im}(α_i))` (central scalar `1 + T^b`, Galois descent of
  separable fixed points).
* `rowEval_eq_sum` (E): `∑_i a_{im}(α_i) = ∑_{j<m} ψ_T^j(γ_j)` with `γ_j` in a fixed finite set.
* `drinfeld_division_finite` (M): the Northcott-type finiteness, from
  `exists_northcottFrame` (M), `kum_val_bound` (M) and integrality (`kum_integral_of_iter`, E).
* `kum_noRow_of_descent` (M): repetition `y_{m'} = y_{m''}`, `hα` and `R`-independence
  (`polyEndo_exists`, M) contradict a finite `t`-adic order.
* `kum_noRow`, `kum_full`, `kummer_span_proof` (E): assembly.
-/

universe w

namespace DenisAxSchanuel

open Classical

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Definitions -/

section Defs

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- The `𝔽_q⟦T⟧`-span (finite combinations, coordinatewise `actPS`) of a set of vectors. -/
def oSpan (ψ : DrinfeldData Fq K₀) {d : ℕ} (W : Set (Fin d → ℕ → Ω)) : Set (Fin d → ℕ → Ω) :=
  {v | ∃ (N : ℕ) (a : Fin N → PowerSeries Fq) (wv : Fin N → Fin d → ℕ → Ω),
    (∀ k, wv k ∈ W) ∧ v = fun i => ∑ k, actPS Ω ψ (a k) (wv k i)}

/-- `Q(ψ_T)(z) = ∑_j Q_j ψ_T^j(z)` for a polynomial `Q ∈ 𝔽_q[T]`. -/
def polyEvalT (ψ : DrinfeldData Fq K₀) (Q : Polynomial Fq) (z : Ω) : Ω :=
  ∑ j ∈ Q.support, algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (Q.coeff j)) *
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z

/-- A nonzero row `(a_i) ∈ (R ⊗ O)^d` killing `W`: `a_i = ∑_s P_{is} e_s` for `A`-independent
endomorphisms `e_s` (`R ⊗ O` acts on towers by `actPS` after `mapPoly`). -/
structure KumRow (ψ : DrinfeldData Fq K₀) {d : ℕ} (W : Set (Fin d → ℕ → Ω)) where
  S : ℕ
  e : Fin S → ℕ → K₀
  e_morph : ∀ s, IsMorphG ψ ψ (e s)
  e_indep : ∀ Q : Fin S → Polynomial Fq,
    (∀ z : Ω, ∑ s, polyEvalT ψ (Q s) (evalAdd (Fintype.card Fq) (e s) z) = 0) → ∀ s, Q s = 0
  P : Fin d → Fin S → PowerSeries Fq
  P_ne : ∃ i s, P i s ≠ 0
  rel : ∀ v ∈ W, ∑ i, ∑ s, actPS Ω ψ (P i s) (mapPoly (Fq := Fq) Ω (e s) (v i)) = 0

/-- The truncated row applied to `α ∈ K₀^d`: `∑_i a_{im}(α_i)`, `a_{im} = ∑_s (P_{is} mod T^m) e_s`. -/
def rowEval (ψ : DrinfeldData Fq K₀) {S d : ℕ} (e : Fin S → ℕ → K₀)
    (P : Fin d → Fin S → PowerSeries Fq) (m : ℕ) (α : Fin d → K₀) : K₀ :=
  ∑ i, ∑ s, polyEvalT (Ω := K₀) ψ (PowerSeries.trunc m (P i s))
    (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) (e s) (α i))

/-- An additive endomorphism of `T_T ψ` commuting with every endomorphism of `ψ` over `K₀`
(the commutant of `R` in `End(T_T ψ)`). -/
structure IsTowerEnd (ψ : DrinfeldData Fq K₀) (X : (ℕ → Ω) → (ℕ → Ω)) : Prop where
  maps : ∀ y ∈ TateTower Ω ψ, X y ∈ TateTower Ω ψ
  add : ∀ y ∈ TateTower Ω ψ, ∀ z ∈ TateTower Ω ψ, X (y + z) = X y + X z
  comm : ∀ e : ℕ → K₀, IsMorphG ψ ψ e → ∀ y ∈ TateTower Ω ψ,
    X (mapPoly (Fq := Fq) Ω e y) = mapPoly (Fq := Fq) Ω e (X y)

end Defs

/-- An affine valuative Northcott frame for `K₀` adapted to a finite set `S` (see the module
docstring). -/
structure NorthcottFrame (K₀ : Type*) [Field K₀] (S : Finset K₀) where
  P : Subring K₀
  n : ℕ
  O : Fin n → Subring K₀
  u : Fin n → K₀
  u_mem : ∀ i, u i ∈ O i
  S_int : ∀ a ∈ S, IsIntegral P a
  clear : ∀ (i : Fin n) (a : K₀), ∃ A : ℕ, IsIntegral (O i) (u i ^ A * a)
  finite : ∀ B : ℕ, {y : K₀ | IsIntegral P y ∧ ∀ i, IsIntegral (O i) (u i ^ B * y)}.Finite

/-! ### Northcott-type finiteness for division chains in `ψ(K₀)` -/

section Northcott

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- **(M) Existence of a Northcott frame.** Route: let `R = 𝔽_q[S ∪ {θ} ∪ G]` where `G` generates
`K₀` over `k` (`hfg`), so `Frac R = K₀`; Noether normalization (Mathlib
`exists_finite_inj_algHom_of_fg`) gives `P = 𝔽_q[z_1, …, z_n] ⊆ R` with `R` finite over `P`, so
`K₀` is finite over `F = 𝔽_q(z)`; `O_i` is the valuation ring of `-deg_{z_i}` on `F` and
`u_i = z_i⁻¹`. Northcott: minimal polynomials over `F` of elements integral over `P` have
coefficients in `P` (integrally closed), of `z_i`-degree `≤ jB` by integrality over `O_i`; finitely
many such polynomials of degree `≤ [K₀ : F]`, each with finitely many roots. -/
theorem exists_northcottFrame
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG) (S : Finset K₀) :
    Nonempty (NorthcottFrame K₀ S) := by
  obtain ⟨P, n, O, u, hu, hS, hcl, hfin⟩ := nc_exists_frame hfg S
  exact ⟨⟨P, n, O, u, hu, hS, hcl, hfin⟩⟩

/-- **(M) Growth of `ψ_T` at one valuation.** For a valuation subring `V ∋ u` in which
`u^A` clears the coefficients of `ψ_T`, the inverse of its leading coefficient and the finite set
`G`, every solution of `ψ_{T^m}(y) = ψ_{T^b}(∑_{j<m} ψ_T^j(γ_j))` with `γ_j ∈ G` satisfies
`u^B y ∈ V` with `B = 3 A D^b + 2 A`, `D = q^r`. Proof: with `ε = w(u) ≥ 0`, if `w(y) < -2Aε`
the leading term dominates and `w(ψ_{T^m} y) ≤ D^m (w(y) + Aε)`; the right side has
`w ≥ -3 A D^{m+b} ε`; cancel `D^m`. -/
theorem kum_val_bound (ψ : DrinfeldData Fq K₀) (V : ValuationSubring K₀) (u : K₀) (hu : u ∈ V)
    (A : ℕ) (G : Finset K₀) (hcoef : ∀ j, u ^ A * ψ.phiCoeffsG j ∈ V)
    (hinv : u ^ A * (ψ.phiCoeffsG ψ.r)⁻¹ ∈ V) (hG : ∀ g ∈ G, u ^ A * g ∈ V) (b : ℕ)
    (y : K₀) (m : ℕ) (γ : ℕ → K₀) (hγ : ∀ j, γ j ∈ G)
    (hy : (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] y =
      (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[b]
        (∑ j ∈ Finset.range m, (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (γ j))) :
    u ^ (3 * A * (Fintype.card Fq ^ ψ.r) ^ b + 2 * A) * y ∈ V :=
  nc_val_bound ψ V u hu A G hcoef hinv hG b y m γ hγ hy

/-- `ψ_T` preserves integrality over `P` when its coefficients are integral. -/
theorem kum_integral_kT (ψ : DrinfeldData Fq K₀) (P : Subring K₀)
    (hcoef : ∀ j, IsIntegral P (ψ.phiCoeffsG j)) {z : K₀} (hz : IsIntegral P z) :
    IsIntegral P (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG z) := by
  rw [kum_evalAdd_eq (Ω := K₀)]
  refine IsIntegral.sum _ fun i _ => ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact (hcoef i).mul (hz.pow _)

theorem kum_integral_kT_iter (ψ : DrinfeldData Fq K₀) (P : Subring K₀)
    (hcoef : ∀ j, IsIntegral P (ψ.phiCoeffsG j)) (m : ℕ) {z : K₀} (hz : IsIntegral P z) :
    IsIntegral P ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] z) := by
  induction m generalizing z with
  | zero => simpa using hz
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (kum_integral_kT ψ P hcoef hz)

/-- **(E) Integrality descends along `ψ_T`.** If the coefficients of `ψ_T` and the inverse of its
leading coefficient are integral over `P`, and `ψ_T^m(y)` is integral over `P`, so is `y`. -/
theorem kum_integral_of_iter (ψ : DrinfeldData Fq K₀) (P : Subring K₀)
    (hcoef : ∀ j, IsIntegral P (ψ.phiCoeffsG j)) (hinv : IsIntegral P (ψ.phiCoeffsG ψ.r)⁻¹)
    (m : ℕ) (y : K₀)
    (hy : IsIntegral P ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] y)) :
    IsIntegral P y := by
  induction m generalizing y with
  | zero => simpa using hy
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hy
    have h1 := ih _ hy
    have hr0 : ψ.r ≠ 0 := Nat.pos_iff_ne_zero.mp ψ.r_pos
    have hcr : ψ.phiCoeffsG ψ.r ≠ 0 := by
      simp only [DrinfeldData.phiCoeffsG, hr0, ite_false]; exact ψ.κ_top
    have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
    let C := integralClosure P K₀
    let c : ℕ → C := fun i => ⟨ψ.phiCoeffsG i * (ψ.phiCoeffsG ψ.r)⁻¹, (hcoef i).mul hinv⟩
    let p0 : Polynomial C := ∑ i ∈ Finset.range ψ.r,
      Polynomial.C (c i) * Polynomial.X ^ (Fintype.card Fq ^ i)
    have hdeg : p0.degree < ((Fintype.card Fq ^ ψ.r : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi => ?_
      refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right hq (Finset.mem_range.mp hi))
    have hmon := Polynomial.monic_X_pow_add hdeg
    have hnat : (Polynomial.X ^ (Fintype.card Fq ^ ψ.r) + p0).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
        rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow]
      exact (pow_pos (by omega) _).ne'
    have heval : Polynomial.aeval y (Polynomial.X ^ (Fintype.card Fq ^ ψ.r) + p0) =
        (ψ.phiCoeffsG ψ.r)⁻¹ * evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG y := by
      rw [kum_evalAdd_eq (Ω := K₀), Finset.sum_range_succ, map_add, Polynomial.aeval_X_pow]
      have h2 : Polynomial.aeval y p0 = ∑ i ∈ Finset.range ψ.r,
          ψ.phiCoeffsG i * (ψ.phiCoeffsG ψ.r)⁻¹ * y ^ (Fintype.card Fq ^ i) := by
        simp only [p0, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        rfl
      rw [h2, mul_add, Finset.mul_sum, add_comm]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · field_simp
    refine isIntegral_trans (A := C) y (IsIntegral.of_aeval_monic hmon hnat ?_)
    rw [heval]
    have hmem : (ψ.phiCoeffsG ψ.r)⁻¹ *
        evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG y ∈ C := hinv.mul h1
    exact isIntegral_algebraMap (R := C) (A := K₀) (x := (⟨_, hmem⟩ : C))

/-- An element lying in every valuation subring that contains the integral closure of `O` is
integral over `O` (Mathlib `Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn`). -/
theorem integral_of_forall_valuationSubring (O : Subring K₀) (y : K₀)
    (h : ∀ V : ValuationSubring K₀, (∀ a : K₀, IsIntegral O a → a ∈ V) → y ∈ V) :
    IsIntegral O y := by
  by_contra hy
  have : IsIntegrallyClosedIn (integralClosure O K₀).toSubring K₀ :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure O K₀) K₀)
  obtain ⟨V, hRV, hyV⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure O K₀).toSubring)
      (x := y) hy
  exact hyV (h V fun a ha => hRV ha)

/-- Raising the clearing exponent keeps integrality. -/
theorem integral_pow_mul_mono (O : Subring K₀) {u : K₀} (hu : u ∈ O) {A A' : ℕ} (hA : A ≤ A')
    {a : K₀} (ha : IsIntegral O (u ^ A * a)) : IsIntegral O (u ^ A' * a) := by
  have hu' : IsIntegral O u := isIntegral_algebraMap (R := O) (A := K₀) (x := (⟨u, hu⟩ : O))
  have : u ^ A' * a = u ^ (A' - A) * (u ^ A * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hA]
  rw [this]
  exact (hu'.pow _).mul ha

/-- **(M) Division chains in `ψ(K₀)` with bounded defect are finite.** For `K₀` finitely
generated over `k`, a finite set `G ⊆ K₀` and `b ∈ ℕ`, the set of `y ∈ K₀` with
`ψ_{T^m}(y) = ψ_{T^b}(∑_{j<m} ψ_T^j(γ_j))` for some `m` and `γ_j ∈ G` is finite. This replaces the
bounded-pole argument of the preprint (proof of Lemma `kum`, third paragraph). -/
theorem drinfeld_division_finite (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (G : Finset K₀) (b : ℕ) :
    {y : K₀ | ∃ (m : ℕ) (γ : ℕ → K₀), (∀ j, γ j ∈ G) ∧
      (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] y =
        (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[b]
          (∑ j ∈ Finset.range m,
            (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (γ j))}.Finite := by
  classical
  set D := Fintype.card Fq ^ ψ.r
  let S : Finset K₀ :=
    (Finset.range (ψ.r + 1)).image ψ.phiCoeffsG ∪ {(ψ.phiCoeffsG ψ.r)⁻¹} ∪ G
  obtain ⟨F⟩ := exists_northcottFrame hfg S
  have hcS : ∀ j, ψ.phiCoeffsG j ∈ S ∨ ψ.phiCoeffsG j = 0 := by
    intro j
    by_cases hj : j ≤ ψ.r
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)))
    · right
      have hj0 : j ≠ 0 := by have := ψ.r_pos; omega
      simp only [DrinfeldData.phiCoeffsG, hj0, ite_false]
      exact ψ.κ_supp j (Or.inr (by omega))
  have hinvS : (ψ.phiCoeffsG ψ.r)⁻¹ ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hGS : ∀ g ∈ G, g ∈ S := fun g hg => Finset.mem_union_right _ hg
  have hcoefP : ∀ j, IsIntegral F.P (ψ.phiCoeffsG j) := by
    intro j
    rcases hcS j with h | h
    · exact F.S_int _ h
    · rw [h]; exact isIntegral_zero
  choose Af hAf using F.clear
  let A : ℕ := (Finset.univ ×ˢ S).sup fun p => Af p.1 p.2
  have hA : ∀ i, ∀ a ∈ S, IsIntegral (F.O i) (F.u i ^ A * a) := fun i a ha =>
    integral_pow_mul_mono (F.O i) (F.u_mem i)
      (Finset.le_sup (f := fun p : Fin F.n × K₀ => Af p.1 p.2) (b := (i, a))
        (Finset.mem_product.mpr ⟨Finset.mem_univ i, ha⟩)) (hAf i a)
  refine (F.finite (3 * A * D ^ b + 2 * A)).subset ?_
  rintro y ⟨m, γ, hγ, hy⟩
  refine ⟨?_, fun i => ?_⟩
  · refine kum_integral_of_iter ψ F.P hcoefP (F.S_int _ hinvS) m y ?_
    rw [hy]
    refine kum_integral_kT_iter ψ F.P hcoefP b (IsIntegral.sum _ fun j _ => ?_)
    exact kum_integral_kT_iter ψ F.P hcoefP j (F.S_int _ (hGS _ (hγ j)))
  · refine integral_of_forall_valuationSubring (F.O i) _ fun V hV => ?_
    have hu : F.u i ∈ V := hV _ (isIntegral_algebraMap (R := F.O i) (A := K₀)
      (x := (⟨F.u i, F.u_mem i⟩ : F.O i)))
    refine kum_val_bound ψ V (F.u i) hu A G (fun j => ?_) (hV _ (hA i _ hinvS))
      (fun g hg => hV _ (hA i _ (hGS g hg))) b y m γ hγ hy
    rcases hcS j with h | h
    · exact hV _ (hA i _ h)
    · rw [h, mul_zero]; exact V.zero_mem

end Northcott

/-! ### The row argument -/

section Row

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- `(P mod T^m)(ψ_T)(z) = ∑_{j<m} P_j ψ_T^j(z)`. -/
theorem polyEvalT_trunc (ψ : DrinfeldData Fq K₀) (P : PowerSeries Fq) (m : ℕ) (z : K₀) :
    polyEvalT (Ω := K₀) ψ (PowerSeries.trunc m P) z = ∑ j ∈ Finset.range m,
      algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j P)) *
        (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z := by
  unfold polyEvalT
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_) |>.trans
    (Finset.sum_congr rfl fun j hj => ?_)
  · rw [Polynomial.mem_support_iff, PowerSeries.coeff_trunc] at hj
    by_contra h
    exact hj (if_neg (by simpa using h))
  · rw [Polynomial.notMem_support_iff.mp hj]; simp
  · rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hj)]

/-- **(E)** The truncated row is a bounded-defect sum: `∑_i a_{im}(α_i) = ∑_{j<m} ψ_T^j(γ_j)`
with `γ_j = ∑_{i,s} (coeff_j P_{is}) e_s(α_i)` in a fixed finite set. -/
theorem rowEval_eq_sum (ψ : DrinfeldData Fq K₀) {S d : ℕ} (e : Fin S → ℕ → K₀)
    (P : Fin d → Fin S → PowerSeries Fq) (α : Fin d → K₀) :
    ∃ G : Finset K₀, ∀ m, ∃ γ : ℕ → K₀, (∀ j, γ j ∈ G) ∧
      rowEval ψ e P m α = ∑ j ∈ Finset.range m,
        (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (γ j) := by
  classical
  let g : (Fin d → Fin S → Fq) → K₀ := fun f => ∑ i, ∑ s,
    algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) (f i s)) *
      evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) (e s) (α i)
  refine ⟨Finset.univ.image g, fun m => ⟨fun j => g fun i s => PowerSeries.coeff j (P i s),
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  simp only [rowEval, polyEvalT_trunc, g, kum_iter_sum (Ω := K₀), kum_iter_smul (Ω := K₀)]
  rw [eq_comm]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

/-! #### The composition algebra of additive polynomials (for `polyEndo_exists`) -/

section KE

/-- Finite support of a coefficient sequence. -/
def KeFS {C : Type*} [Zero C] (a : ℕ → C) : Prop := ∃ N, ∀ i, N < i → a i = 0

theorem ke_fs_add {a b : ℕ → K₀} (ha : KeFS a) (hb : KeFS b) : KeFS (a + b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  exact ⟨A + B, fun i hi => by simp [hA i (by omega), hB i (by omega)]⟩

theorem ke_fs_zero : KeFS (0 : ℕ → K₀) := ⟨0, fun _ _ => rfl⟩

theorem ke_fs_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → K₀) (hf : ∀ k ∈ s, KeFS (f k)) :
    KeFS (∑ k ∈ s, f k) :=
  Finset.sum_induction _ KeFS (fun _ _ h h' => ke_fs_add h h') ke_fs_zero hf

theorem ke_fs_smul (c : K₀) {a : ℕ → K₀} (ha : KeFS a) : KeFS (fun n => c * a n) := by
  obtain ⟨A, hA⟩ := ha
  exact ⟨A, fun i hi => by simp [hA i hi]⟩

theorem ke_supp_comp {a b : ℕ → K₀} {A B : ℕ} (ha : ∀ i, A < i → a i = 0)
    (hb : ∀ i, B < i → b i = 0) : ∀ n, A + B < n → addCompG (Fintype.card Fq) a b n = 0 := by
  have hq0 : ∀ i, Fintype.card Fq ^ i ≠ 0 := fun i => pow_ne_zero _ Fintype.card_ne_zero
  intro n hn
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hiA : A < i
  · rw [ha i hiA, zero_mul]
  · rw [hb (n - i) (by omega), zero_pow (hq0 i), mul_zero]

theorem ke_fs_comp {a b : ℕ → K₀} (ha : KeFS a) (hb : KeFS b) :
    KeFS (addCompG (Fintype.card Fq) a b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  exact ⟨A + B, ke_supp_comp (Fq := Fq) hA hB⟩

theorem ke_phi_supp (ψ : DrinfeldData Fq K₀) : ∀ i, ψ.r < i → ψ.phiCoeffsG i = 0 := by
  intro i hi
  have hi0 : i ≠ 0 := by omega
  simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
  exact ψ.κ_supp i (Or.inr hi)

theorem ke_fs_phi (ψ : DrinfeldData Fq K₀) : KeFS ψ.phiCoeffsG := ⟨ψ.r, ke_phi_supp ψ⟩

theorem ke_fs_pow (ψ : DrinfeldData Fq K₀) (j : ℕ) :
    KeFS (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j) := by
  induction j with
  | zero => exact ⟨0, fun i hi => by simp [addCompPowG, addIdG, hi.ne']⟩
  | succ j ih => exact ke_fs_comp (ke_fs_phi ψ) ih

variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

theorem ke_eval_add {a b : ℕ → K₀} (ha : KeFS a) (hb : KeFS b) (z : Ω) :
    evalAdd (Fintype.card Fq) (a + b) z =
      evalAdd (Fintype.card Fq) a z + evalAdd (Fintype.card Fq) b z := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  rw [endo_eval_sum (Fq := Fq) (Ω := Ω) (N := A + B) (e := a + b)
      (fun i hi => by simp [hA i (by omega), hB i (by omega)]),
    endo_eval_sum (Fq := Fq) (Ω := Ω) (N := A + B) (e := a) (fun i hi => hA i (by omega)),
    endo_eval_sum (Fq := Fq) (Ω := Ω) (N := A + B) (e := b) (fun i hi => hB i (by omega)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem ke_eval_zero (z : Ω) : evalAdd (Fintype.card Fq) (0 : ℕ → K₀) z = 0 := by
  simp [evalAdd]

theorem ke_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → K₀) (hf : ∀ k ∈ s, KeFS (f k))
    (z : Ω) : evalAdd (Fintype.card Fq) (∑ k ∈ s, f k) z =
      ∑ k ∈ s, evalAdd (Fintype.card Fq) (f k) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ke_eval_zero z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ke_eval_add (hf i (Finset.mem_insert_self i s))
        (ke_fs_sum s f fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

theorem ke_eval_smul [IsScalarTower (RatFunc Fq) K₀ Ω] (c : Fq) {a : ℕ → K₀} (ha : KeFS a)
    (z : Ω) : evalAdd (Fintype.card Fq)
      (fun n => algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) c) * a n) z =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * evalAdd (Fintype.card Fq) a z := by
  obtain ⟨A, hA⟩ := ha
  rw [endo_eval_sum (Fq := Fq) (Ω := Ω) (N := A) (fun i hi => by simp [hA i hi]),
    endo_eval_sum (Fq := Fq) (Ω := Ω) hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc]

theorem ke_eval_pow (ψ : DrinfeldData Fq K₀) (j : ℕ) (z : Ω) :
    evalAdd (Fintype.card Fq) (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j) z =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z := by
  induction j generalizing z with
  | zero =>
    rw [endo_eval_sum (Fq := Fq) (Ω := Ω) (N := 0)
      (fun i hi => by simp [addCompPowG, addIdG, hi.ne'])]
    simp [addCompPowG, addIdG]
  | succ j ih =>
    obtain ⟨N, hN⟩ := ke_fs_pow ψ j
    show evalAdd _ (addCompG _ _ _) z = _
    rw [evalAdd_addCompG_K (ke_phi_supp ψ) hN, ih, Function.iterate_succ_apply']

theorem ke_phi_polyEvalT (ψ : DrinfeldData Fq K₀) (Q : Polynomial Fq) (w : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (polyEvalT ψ Q w) =
      polyEvalT ψ Q (evalAdd (Fintype.card Fq) ψ.phiCoeffsG w) := by
  have h1 := kum_iter_sum (Ω := Ω) ψ 1 Q.support (fun j =>
    algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (Q.coeff j)) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] w)
  simp only [Function.iterate_one] at h1
  simp only [polyEvalT]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kum_evalAdd_smul, ← Function.iterate_succ_apply' (f := fun z : Ω =>
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG z), Function.iterate_succ_apply]

/-- The coefficient sequence of `∑_s Q_s(ψ_T) ∘ e_s`. -/
def kePolyEndo (ψ : DrinfeldData Fq K₀) {S : ℕ} (e : Fin S → ℕ → K₀) (Q : Fin S → Polynomial Fq) :
    ℕ → K₀ :=
  ∑ s, ∑ j ∈ (Q s).support, fun n =>
    algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) ((Q s).coeff j)) *
      addCompG (Fintype.card Fq) (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j) (e s) n

theorem ke_polyEndo_fs (ψ : DrinfeldData Fq K₀) {S : ℕ} (e : Fin S → ℕ → K₀)
    (Q : Fin S → Polynomial Fq) (he : ∀ s, KeFS (e s)) : KeFS (kePolyEndo ψ e Q) :=
  ke_fs_sum _ _ fun s _ => ke_fs_sum _ _ fun j _ =>
    ke_fs_smul _ (ke_fs_comp (ke_fs_pow ψ j) (he s))

theorem ke_polyEndo_eval [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) {S : ℕ}
    (e : Fin S → ℕ → K₀) (Q : Fin S → Polynomial Fq) (he : ∀ s, KeFS (e s)) (z : Ω) :
    evalAdd (Fintype.card Fq) (kePolyEndo ψ e Q) z =
      ∑ s, polyEvalT ψ (Q s) (evalAdd (Fintype.card Fq) (e s) z) := by
  have hft : ∀ s j, KeFS (fun n =>
      algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) ((Q s).coeff j)) *
        addCompG (Fintype.card Fq) (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j) (e s) n) :=
    fun s j => ke_fs_smul _ (ke_fs_comp (ke_fs_pow ψ j) (he s))
  simp only [kePolyEndo]
  rw [ke_eval_sum _ _ (fun s _ => ke_fs_sum _ _ fun j _ => hft s j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ke_eval_sum _ _ (fun j _ => hft s j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨Nj, hNj⟩ := ke_fs_pow ψ j
  obtain ⟨Ns, hNs⟩ := he s
  rw [ke_eval_smul _ (ke_fs_comp (ke_fs_pow ψ j) (he s)), evalAdd_addCompG_K hNj hNs,
    ke_eval_pow]

theorem ke_phi_sum (ψ : DrinfeldData Fq K₀) {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (∑ k ∈ s, f k) =
      ∑ k ∈ s, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (f k) := by
  have h1 := kum_iter_sum (Ω := Ω) ψ 1 s f
  simpa only [Function.iterate_one] using h1

/-- Coefficient extensionality: finitely supported additive polynomials agreeing on `K̄₀` are
equal. -/
theorem ke_ext {a b : ℕ → K₀} (ha : KeFS a) (hb : KeFS b)
    (h : ∀ z : AlgebraicClosure K₀, evalAdd (Fintype.card Fq) a z = evalAdd (Fintype.card Fq) b z) :
    a = b := by
  classical
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  set N := A + B
  have hq2 : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  set ι := algebraMap K₀ (AlgebraicClosure K₀)
  let p : Polynomial (AlgebraicClosure K₀) := ∑ i ∈ Finset.range (N + 1),
    Polynomial.C (ι (a i - b i)) * Polynomial.X ^ (Fintype.card Fq ^ i)
  have hp : p = 0 := by
    refine Polynomial.funext fun z => ?_
    have h1 := h z
    rw [endo_eval_sum (Fq := Fq) (N := N) (fun i hi => hA i (by omega)),
      endo_eval_sum (Fq := Fq) (N := N) (fun i hi => hB i (by omega))] at h1
    simp only [p, ι, map_sub, sub_mul, Finset.sum_sub_distrib,
      Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [h1, sub_self]
  funext i
  by_cases hi : N < i
  · rw [hA i (by omega), hB i (by omega)]
  · have hc := congrArg (fun p : Polynomial (AlgebraicClosure K₀) =>
      p.coeff (Fintype.card Fq ^ i)) hp
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i (fun k _ hk => if_neg fun h' => hk
        (Nat.pow_right_injective hq2 h').symm) (fun h' => absurd (Finset.mem_range.mpr
        (by omega)) h'), if_pos rfl] at hc
    exact sub_eq_zero.mp (ι.injective (by rw [hc, map_zero]))

end KE

/-- **(M)** `Q(ψ) ∘ e_s` summed over `s` is an endomorphism given by a coefficient sequence, and
evaluation commutes with this presentation (composition algebra of additive polynomials:
`addCompG`, `endo_comm_psiT`, `evalAdd_addCompG_K`). -/
theorem polyEndo_exists (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {S : ℕ} (e : Fin S → ℕ → K₀)
    (he : ∀ s, IsMorphG ψ ψ (e s)) (Q : Fin S → Polynomial Fq) :
    ∃ E : ℕ → K₀, IsMorphG ψ ψ E ∧
      (∀ z : K₀, evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) E z =
        ∑ s, polyEvalT (Ω := K₀) ψ (Q s) (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) (e s) z)) ∧
      (∀ z : AlgebraicClosure K₀, evalAdd (Fintype.card Fq) E z =
        ∑ s, polyEvalT ψ (Q s) (evalAdd (Fintype.card Fq) (e s) z)) := by
  have hfe : ∀ s, KeFS (e s) := fun s => (he s).2.2.1
  have hfE := ke_polyEndo_fs ψ e Q hfe
  refine ⟨kePolyEndo ψ e Q, ⟨hs, hs, hfE, ?_⟩, fun z => ke_polyEndo_eval ψ e Q hfe z,
    fun z => ke_polyEndo_eval ψ e Q hfe z⟩
  obtain ⟨NE, hNE⟩ := hfE
  refine ke_ext (Fq := Fq) (ke_fs_comp ⟨NE, hNE⟩ (ke_fs_phi ψ)) (ke_fs_comp (ke_fs_phi ψ) ⟨NE, hNE⟩)
    fun z => ?_
  rw [evalAdd_addCompG_K hNE (ke_phi_supp ψ), evalAdd_addCompG_K (ke_phi_supp ψ) hNE,
    ke_polyEndo_eval ψ e Q hfe, ke_polyEndo_eval ψ e Q hfe, ke_phi_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ke_phi_polyEvalT, endo_comm_psiT ψ hs (he s)]

/-! #### Galois descent helpers (for `kum_row_descent`) -/

section KD

/-- `ψ_T` as a polynomial over `K₀`. -/
def kdPf (ψ : DrinfeldData Fq K₀) : Polynomial K₀ :=
  ∑ i ∈ Finset.range (ψ.r + 1), Polynomial.C (ψ.phiCoeffsG i) * Polynomial.X ^ (Fintype.card Fq ^ i)

/-- `ψ_{T^n}` as a polynomial over `K₀`. -/
def kdIter (ψ : DrinfeldData Fq K₀) : ℕ → Polynomial K₀
  | 0 => Polynomial.X
  | n + 1 => (kdPf ψ).comp (kdIter ψ n)

theorem kd_card_eq_zero : ((Fintype.card Fq : ℕ) : K₀) = 0 := by
  have h := map_natCast ((algebraMap (RatFunc Fq) K₀).comp (algebraMap Fq (RatFunc Fq)))
    (Fintype.card Fq)
  rw [FiniteField.cast_card_eq_zero, map_zero] at h
  exact h.symm

theorem kd_derivative_Pf (ψ : DrinfeldData Fq K₀) :
    Polynomial.derivative (kdPf ψ) = Polynomial.C (theta Fq K₀) := by
  simp only [kdPf, map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · simp [DrinfeldData.phiCoeffsG]
  · rw [Nat.cast_pow, kd_card_eq_zero (Fq := Fq), zero_pow (Nat.succ_ne_zero i), mul_zero,
      map_zero, zero_mul]

theorem kd_derivative_iter (ψ : DrinfeldData Fq K₀) (n : ℕ) :
    Polynomial.derivative (kdIter ψ n) = Polynomial.C (theta Fq K₀ ^ n) := by
  induction n with
  | zero => simp [kdIter]
  | succ n ih =>
    rw [kdIter, Polynomial.derivative_comp, ih, kd_derivative_Pf, Polynomial.C_comp,
      ← Polynomial.C_mul, pow_succ]

variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

theorem kd_aeval_Pf (ψ : DrinfeldData Fq K₀) (u : Ω) :
    Polynomial.aeval u (kdPf ψ) = evalAdd (Fintype.card Fq) ψ.phiCoeffsG u := by
  rw [kum_evalAdd_eq]
  simp [kdPf, map_sum]

theorem kd_aeval_iter (ψ : DrinfeldData Fq K₀) (n : ℕ) (u : Ω) :
    Polynomial.aeval u (kdIter ψ n) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] u := by
  induction n with
  | zero => simp [kdIter]
  | succ n ih => rw [kdIter, Polynomial.aeval_comp, ih, kd_aeval_Pf, Function.iterate_succ_apply']

/-- A point `u` with `ψ_{T^n}(u) ∈ K₀` is separable over `K₀` (`ψ_{T^n}` has derivative `θ^n`). -/
theorem kd_isSeparable (ψ : DrinfeldData Fq K₀) (n : ℕ) (a : K₀) {u : Ω}
    (hu : (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] u = algebraMap K₀ Ω a) :
    IsSeparable K₀ u := by
  have hθ : theta Fq K₀ ^ n ≠ 0 := pow_ne_zero _ (by simp [theta, RatFunc.X_ne_zero])
  have hsep : (kdIter ψ n - Polynomial.C a).Separable := by
    rw [Polynomial.separable_def, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      kd_derivative_iter]
    refine ⟨0, Polynomial.C (theta Fq K₀ ^ n)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hθ, Polynomial.C_1]
  have h0 : Polynomial.aeval u (kdIter ψ n - Polynomial.C a) = 0 := by
    rw [map_sub, kd_aeval_iter, hu, Polynomial.aeval_C, sub_self]
  exact Polynomial.Separable.of_dvd hsep (minpoly.dvd _ _ h0)

/-- `K₀`-automorphisms commute with additive polynomials over `K₀`. -/
theorem kd_alg_evalAdd {e : ℕ → K₀} (he : KeFS e) (σ : Ω ≃ₐ[K₀] Ω) (w : Ω) :
    σ (evalAdd (Fintype.card Fq) e w) = evalAdd (Fintype.card Fq) e (σ w) := by
  obtain ⟨N, hN⟩ := he
  rw [endo_eval_sum (Fq := Fq) hN, endo_eval_sum (Fq := Fq) hN, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AlgEquiv.commutes]

theorem kd_alg_iter (ψ : DrinfeldData Fq K₀) (σ : Ω ≃ₐ[K₀] Ω) (j : ℕ) (w : Ω) :
    σ ((fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] w) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (σ w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, kum_evalAdd_alg]

theorem kd_alg_actPS [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀)
    (σ : Ω ≃ₐ[K₀] Ω) (a : PowerSeries Fq) (y : ℕ → Ω) (m : ℕ) :
    σ (actPS Ω ψ a y m) = actPS Ω ψ a (fun l => σ (y l)) m := by
  simp only [actPS, map_sum, map_mul, kd_alg_iter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ Ω, AlgEquiv.commutes]

theorem kd_iter_actPS (ψ : DrinfeldData Fq K₀) (n : ℕ) (a : PowerSeries Fq) (y : ℕ → Ω)
    (m : ℕ) : (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] (actPS Ω ψ a y m) =
      actPS Ω ψ a (fun l => (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] (y l)) m := by
  simp only [actPS, kum_iter_sum, kum_iter_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

theorem kd_algebraMap_evalAdd {e : ℕ → K₀} (he : KeFS e) (w : K₀) :
    algebraMap K₀ Ω (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) e w) =
      evalAdd (Fintype.card Fq) e (algebraMap K₀ Ω w) := by
  obtain ⟨N, hN⟩ := he
  rw [endo_eval_sum (Fq := Fq) (Ω := K₀) hN, endo_eval_sum (Fq := Fq) hN, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Algebra.algebraMap_self, RingHom.id_apply]

theorem kd_algebraMap_iter (ψ : DrinfeldData Fq K₀) (j : ℕ) (w : K₀) :
    algebraMap K₀ Ω ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] w) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (algebraMap K₀ Ω w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      kd_algebraMap_evalAdd (ke_fs_phi ψ)]

theorem kd_algebraMap_polyEvalT [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀)
    (Q : Polynomial Fq) (w : K₀) :
    algebraMap K₀ Ω (polyEvalT (Ω := K₀) ψ Q w) = polyEvalT ψ Q (algebraMap K₀ Ω w) := by
  simp only [polyEvalT, map_sum, map_mul, kd_algebraMap_iter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ Ω]

/-- Morphisms map towers to towers. -/
theorem kd_mapPoly_mem (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    mapPoly (Fq := Fq) Ω e y ∈ TateTower Ω ψ := by
  obtain ⟨N, hN⟩ := he.2.2.1
  refine ⟨?_, fun m => ?_⟩
  · show evalAdd _ _ (evalAdd _ e (y 0)) = 0
    rw [← endo_comm_psiT ψ hs he, hy.1]
    have h := endo_eval_add (Fq := Fq) (Ω := Ω) hN 0 0
    rw [add_zero] at h
    exact (left_eq_add.mp h)
  · show evalAdd _ _ (evalAdd _ e (y (m + 1))) = evalAdd _ e (y m)
    rw [← endo_comm_psiT ψ hs he, hy.2 m]

end KD

/-- A separable element of `K̄₀` fixed by every `K₀`-automorphism lies in `K₀`. -/
theorem kd_mem_of_fixed {y : AlgebraicClosure K₀} (hsep : IsSeparable K₀ y)
    (hfix : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, σ y = y) :
    y ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) := by
  classical
  have hint : IsIntegral K₀ y := hsep.isIntegral
  have hsplit : ((minpoly K₀ y).map (algebraMap K₀ (AlgebraicClosure K₀))).Splits :=
    IsAlgClosed.splits _
  have hroot : ∀ r ∈ (minpoly K₀ y).rootSet (AlgebraicClosure K₀), r = y := by
    intro r hr
    have hr0 : Polynomial.aeval r (minpoly K₀ y) = 0 :=
      (Polynomial.mem_rootSet.mp hr).2
    have hpr : minpoly K₀ r = minpoly K₀ y :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr0
        (minpoly.monic hint)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K₀) (E := AlgebraicClosure K₀)).mp hpr
    rw [← hσ]
    exact hfix σ
  have hcard := Polynomial.card_rootSet_eq_natDegree hsep hsplit
  have hle : Fintype.card ((minpoly K₀ y).rootSet (AlgebraicClosure K₀)) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext ((hroot a a.2).trans (hroot b b.2).symm)
  have hpos := minpoly.natDegree_pos hint
  have h1 : (minpoly K₀ y).natDegree = 1 := by omega
  obtain ⟨t, ht⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨t, ht⟩

section KD2

variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

theorem kd_tower_sum (ψ : DrinfeldData Fq K₀) {ι : Type*} (s : Finset ι) (f : ι → ℕ → Ω)
    (hf : ∀ k ∈ s, f k ∈ TateTower Ω ψ) : ∑ k ∈ s, f k ∈ TateTower Ω ψ :=
  Finset.sum_induction _ (· ∈ TateTower Ω ψ) (fun _ _ h h' => tateTower_add h h')
    ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩ hf

theorem kd_iter_sub (ψ : DrinfeldData Fq K₀) (j : ℕ) (u v : Ω) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (u - v) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] u -
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] v := by
  simp only [← kumHom_pow_apply, map_sub]

theorem kd_actPS_sub (ψ : DrinfeldData Fq K₀) (a : PowerSeries Fq) (u v : ℕ → Ω) :
    actPS Ω ψ a (u - v) = actPS Ω ψ a u - actPS Ω ψ a v := by
  rw [eq_sub_iff_add_eq, ← actPS_add_right, sub_add_cancel]

theorem kd_evalAdd_sub {e : ℕ → K₀} (he : KeFS e) (u v : Ω) :
    evalAdd (Fintype.card Fq) e (u - v) =
      evalAdd (Fintype.card Fq) e u - evalAdd (Fintype.card Fq) e v := by
  obtain ⟨N, hN⟩ := he
  rw [eq_sub_iff_add_eq, ← endo_eval_add hN, sub_add_cancel]

/-- One term of the twisted cocycle: `a(e(σ y - y)) = σ(a(e(y))) - a(e(y))` levelwise. -/
theorem kd_term [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) {e : ℕ → K₀}
    (he : KeFS e) (σ : Ω ≃ₐ[K₀] Ω) (a : PowerSeries Fq) (y : ℕ → Ω) (m : ℕ) :
    actPS Ω ψ a (mapPoly (Fq := Fq) Ω e (fun l => σ (y l) - y l)) m =
      σ (actPS Ω ψ a (mapPoly (Fq := Fq) Ω e y) m) - actPS Ω ψ a (mapPoly (Fq := Fq) Ω e y) m := by
  have h1 : mapPoly (Fq := Fq) Ω e (fun l => σ (y l) - y l) =
      (fun l => σ (mapPoly (Fq := Fq) Ω e y l)) - mapPoly (Fq := Fq) Ω e y := by
    funext l
    simp only [mapPoly, Pi.sub_apply]
    rw [kd_evalAdd_sub he, kd_alg_evalAdd he]
  rw [h1, kd_actPS_sub, Pi.sub_apply, kd_alg_actPS]

/-- Along division towers, `ψ_T^j(x_{m+j}) = x_m`. -/
theorem kd_div_iter (ψ : DrinfeldData Fq K₀) {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) (i : Fin d) (j m : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (x i (m + j)) = x i m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', show m + (j + 1) = (m + 1) + j by omega, ih]
    exact hx.2 i m

theorem kd_div_top (ψ : DrinfeldData Fq K₀) {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) (i : Fin d) (m : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m + 1] (x i m) =
      algebraMap K₀ Ω (α i) := by
  rw [Function.iterate_succ_apply', show x i m = x i (0 + m) by simp, kd_div_iter ψ hx]
  exact hx.1 i

/-- `ψ_{T^{m+1}}` of one row term at level `m` is the truncated row applied to `α`. -/
theorem kd_term_top [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {e : ℕ → K₀} (he : IsMorphG ψ ψ e) {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) (i : Fin d) (a : PowerSeries Fq) (m : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m + 1]
        (actPS Ω ψ a (mapPoly (Fq := Fq) Ω e (x i)) m) =
      algebraMap K₀ Ω (polyEvalT (Ω := K₀) ψ (PowerSeries.trunc (m + 1) a)
        (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) e (α i))) := by
  rw [kd_iter_actPS, polyEvalT_trunc, map_sum]
  simp only [actPS]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, kd_algebraMap_iter, kd_algebraMap_evalAdd he.2.2.1,
    ← IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ Ω]
  simp only [mapPoly]
  rw [← endo_iter_comm ψ hs he, kd_div_top ψ hx]

end KD2

/-- **(M/L) Galois descent for a row** (preprint, proof of Lemma `kum`, second paragraph). With
`z = ∑_i a_i c_i`, which vanishes on `ker ρ`, a central scalar `g₀ = 1 + T^b` (from
`kummer_scalars` with `u = 1`) gives `T^b z(g) = (g - 1) z(g₀)`; then
`y_m = ψ_{T^b}(∑_i a_{im}(x_{i,m-1})) - ζ_m` is separable over `K₀` and fixed by every
automorphism, so lies in `K₀`, and `ψ_{T^m}(y_m) = ψ_{T^b}(∑_i a_{im}(α_i))`. -/
theorem kum_row_descent (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hEnd : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (α : Fin d → K₀) (x : Fin d → ℕ → AlgebraicClosure K₀) (hx : IsDivTowers ψ α x)
    (ρ : KumRow ψ (cocycImage ψ x)) :
    ∃ (b : ℕ) (y : ℕ → K₀), ∀ m,
      (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] (y m) =
        (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[b] (rowEval ψ ρ.e ρ.P m α) := by
  classical
  obtain ⟨c, hc⟩ := kummer_scalars hP K₀ hfg ψ hs hEnd
  obtain ⟨γ₀, hγ₀⟩ := hc 1
  simp only [mul_one] at hγ₀
  have hfe : ∀ s, KeFS (ρ.e s) := fun s => (ρ.e_morph s).2.2.1
  -- the untwisted sum `Z` and the twisted cocycle `zc`
  let Zs : ℕ → AlgebraicClosure K₀ := ∑ i, ∑ s,
    actPS (AlgebraicClosure K₀) ψ (ρ.P i s) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (ρ.e s) (x i))
  let zc : (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) → ℕ → AlgebraicClosure K₀ :=
    fun σ => ∑ i, ∑ s, actPS (AlgebraicClosure K₀) ψ (ρ.P i s)
      (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (ρ.e s) (cocyc x σ i))
  have hA : ∀ σ m, zc σ m = σ (Zs m) - Zs m := by
    intro σ m
    simp only [zc, Zs, Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    exact kd_term ψ (hfe s) σ (ρ.P i s) (x i) m
  have hB : ∀ k ∈ towerKer (Ω := AlgebraicClosure K₀) ψ, zc k = 0 :=
    fun k hk => ρ.rel _ ⟨k, hk, rfl⟩
  have hC : ∀ σ, zc σ ∈ TateTower (AlgebraicClosure K₀) ψ := fun σ =>
    kd_tower_sum ψ _ _ fun i _ => kd_tower_sum ψ _ _ fun s _ =>
      actPS_mem ψ _ (kd_mapPoly_mem ψ hs (ρ.e_morph s) (cocyc_mem hx σ i))
  have hD : ∀ k ∈ towerKer (Ω := AlgebraicClosure K₀) ψ, ∀ τ, zc (k * τ) = zc τ := by
    intro k hk τ
    funext m
    have h1 := congrFun (hk (zc τ) (hC τ)) m
    have h2 := congrFun (hB k hk) m
    rw [hA (k * τ) m, hA τ m, AlgEquiv.mul_apply]
    rw [hA] at h1 h2
    rw [map_sub] at h1
    rw [Pi.zero_apply] at h2
    linear_combination h1 + h2
  have hE : ∀ σ, γ₀ * σ * γ₀⁻¹ * σ⁻¹ ∈ towerKer (Ω := AlgebraicClosure K₀) ψ := by
    intro σ t ht
    funext l
    have hu := towerMap_mem σ⁻¹ ht
    have hv := towerMap_mem γ₀⁻¹ hu
    have hσv := towerMap_mem σ hv
    have h1 := congrFun (hγ₀ _ hσv) l
    have h2 := congrFun (hγ₀ _ hv) l
    try simp only at h1 h2
    simp only [AlgEquiv.mul_apply]
    rw [h1, ← kd_alg_actPS, ← h2]
    rw [show γ₀ (γ₀⁻¹ (σ⁻¹ (t l))) = σ⁻¹ (t l) from γ₀.apply_symm_apply _]
    exact σ.apply_symm_apply _
  -- the fixed elements
  let Y : ℕ → AlgebraicClosure K₀ := fun m => (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[c] (Zs m) - zc γ₀ m
  have hfix : ∀ m, ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, σ (Y m) = Y m := by
    intro m σ
    have hcomm : zc (γ₀ * σ) = zc (σ * γ₀) := by
      rw [show γ₀ * σ = (γ₀ * σ * γ₀⁻¹ * σ⁻¹) * (σ * γ₀) by group, hD _ (hE σ)]
    have h1 := congrFun hcomm m
    have h2 := congrFun (hγ₀ _ (hC σ)) m
    try simp only at h2
    rw [actPS_add_left, actPS_one, Pi.add_apply, actPS_X_pow (hC σ)] at h2
    rw [hA, hA, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
    rw [hA σ m, map_sub] at h2
    simp only [Y]
    rw [hA γ₀ m, map_sub, map_sub]
    rw [kd_iter_sub, ← kd_alg_iter] at h2
    linear_combination h1 - h2
  have htop : ∀ m, (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m + 1] (Zs m) = algebraMap K₀ (AlgebraicClosure K₀) (rowEval ψ ρ.e ρ.P (m + 1) α) := by
    intro m
    simp only [Zs, Finset.sum_apply, kum_iter_sum, rowEval, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    exact kd_term_top ψ hs (ρ.e_morph s) hx i (ρ.P i s) m
  have hYtop : ∀ m, (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m + 1] (Y m) = algebraMap K₀ (AlgebraicClosure K₀)
      ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[c] (rowEval ψ ρ.e ρ.P (m + 1) α)) := by
    intro m
    simp only [Y]
    rw [kd_iter_sub, tower_iter_zero (hC γ₀) (Nat.lt_succ_self m), sub_zero,
      ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, htop,
      kd_algebraMap_iter]
  have hmem : ∀ m, ∃ t : K₀, algebraMap K₀ (AlgebraicClosure K₀) t = Y m := fun m =>
    kd_mem_of_fixed (kd_isSeparable ψ (m + 1) _ (hYtop m)) (hfix m)
  choose t ht using hmem
  refine ⟨c, fun n => Nat.casesOn n 0 t, fun n => ?_⟩
  cases n with
  | zero => simp [rowEval, polyEvalT, kum_iter_zero]
  | succ m =>
    apply (algebraMap K₀ (AlgebraicClosure K₀)).injective
    show algebraMap K₀ (AlgebraicClosure K₀) (_^[m + 1] (t m)) = _
    rw [kd_algebraMap_iter, ht, hYtop]

theorem kumnr_pe_add {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    (ψ : DrinfeldData Fq K₀) (Q Q' : Polynomial Fq) (z : Ω) :
    polyEvalT ψ (Q + Q') z = polyEvalT ψ Q z + polyEvalT ψ Q' z := by
  exact Polynomial.sum_add_index (p := Q) (q := Q')
    (f := fun j c => algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z)
    (fun i => by simp) (fun i c c' => by simp [add_mul])

theorem kumnr_pe_sub {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    (ψ : DrinfeldData Fq K₀) (Q Q' : Polynomial Fq) (z : Ω) :
    polyEvalT ψ (Q - Q') z = polyEvalT ψ Q z - polyEvalT ψ Q' z := by
  have h := kumnr_pe_add ψ (Q - Q') Q' z
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem kumnr_pe_monomial {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    (ψ : DrinfeldData Fq K₀) (n : ℕ) (c : Fq) (z : Ω) :
    polyEvalT ψ (Polynomial.monomial n c) z =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) *
        (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] z := by
  exact Polynomial.sum_monomial_index (n := n) (a := c)
    (f := fun j c => algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z) (by simp)

/-- `(T^D Q)(ψ_T) = ψ_T^D ∘ Q(ψ_T)`. -/
theorem kumnr_pe_X_pow_mul {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    (ψ : DrinfeldData Fq K₀) (D : ℕ) (Q : Polynomial Fq) (z : Ω) :
    polyEvalT ψ (Polynomial.X ^ D * Q) z =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[D] (polyEvalT ψ Q z) := by
  induction Q using Polynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, kumnr_pe_add, kumnr_pe_add, hp, hp', kum_iter_add]
  | monomial n c =>
    rw [Polynomial.X_pow_mul_monomial, kumnr_pe_monomial, kumnr_pe_monomial, kum_iter_smul,
      ← Function.iterate_add_apply, add_comm]

theorem kumnr_iter_sub {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    (ψ : DrinfeldData Fq K₀) (j : ℕ) (u v : Ω) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (u - v) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] u -
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] v := by
  simp only [← kumHom_pow_apply, map_sub]

/-- **(M) The contradiction** (preprint, proof of Lemma `kum`, fourth paragraph): finitely many
`y_m` give `y_{m'} = y_{m''}` with `m' < m''` large; then
`T^b (a_{i,m''} - T^{m''-m'} a_{i,m'})` kills `α` (an endomorphism by `polyEndo_exists`), so it is
zero by `hα`, hence `trunc_{m''} P_{is} = T^{m''-m'} trunc_{m'} P_{is}` by `e_indep`, contradicting
the finite `T`-adic order of a nonzero `P_{is}`. -/
theorem kum_noRow_of_descent (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {d : ℕ} (α : Fin d → K₀)
    (hα : ∀ e : Fin d → ℕ → K₀, (∀ i, IsMorphG ψ ψ (e i)) →
      ∑ i, evalAdd (Fintype.card Fq) (e i) (α i) = (0 : K₀) → ∀ i, e i = 0)
    {W : Set (Fin d → ℕ → AlgebraicClosure K₀)} (ρ : KumRow ψ W) (b : ℕ) (y : ℕ → K₀)
    (hy : ∀ m, (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] (y m) =
        (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[b] (rowEval ψ ρ.e ρ.P m α))
    (hfin : (Set.range y).Finite) : False := by
  obtain ⟨i0, s0, hP0⟩ := ρ.P_ne
  have hex : ∃ j, PowerSeries.coeff j (ρ.P i0 s0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (PowerSeries.ext fun j => by simp [h j])
  -- an infinite fibre of `y`
  obtain ⟨c, hc⟩ : ∃ c, {m | y m = c}.Infinite := by
    have : Finite (Set.range y) := hfin.to_subtype
    obtain ⟨⟨c, hcm⟩, hc⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization y)
    refine ⟨c, ?_⟩
    have h2 := Set.infinite_coe_iff.1 hc
    convert h2 using 1
    ext m
    simp [Set.rangeFactorization, Subtype.ext_iff]
  obtain ⟨m1, hm1, hvm1⟩ := hc.exists_gt (Nat.find hex)
  obtain ⟨m2, hm2, hm12⟩ := hc.exists_gt m1
  change y m1 = c at hm1
  change y m2 = c at hm2
  set D := m2 - m1 with hD
  set f := (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) with hf
  let Q : Fin d → Fin ρ.S → Polynomial Fq := fun i s =>
    Polynomial.X ^ b * (PowerSeries.trunc m2 (ρ.P i s) - Polynomial.X ^ D * PowerSeries.trunc m1 (ρ.P i s))
  choose E hE hEK hEΩ using fun i => polyEndo_exists ψ hs ρ.e ρ.e_morph (Q i)
  have hsum : ∑ i, evalAdd (Fintype.card Fq) (E i) (α i) = (0 : K₀) := by
    simp only [hEK, Q, kumnr_pe_X_pow_mul, kumnr_pe_sub, kumnr_iter_sub]
    simp only [Finset.sum_sub_distrib]
    simp only [← kum_iter_sum, ← Function.iterate_add_apply]
    have h1 := hy m2
    have h2 := hy m1
    simp only [rowEval] at h1 h2
    rw [← h1, add_comm b D, Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply, hm1, hm2,
      show D + m1 = m2 by omega, sub_self]
  have hE0 := hα E hE hsum
  have hQ0 : ∀ i s, Q i s = 0 := by
    intro i
    refine ρ.e_indep (Q i) fun z => ?_
    rw [← hEΩ i z, hE0 i]
    simp [evalAdd]
  have hQ := hQ0 i0 s0
  simp only [Q, mul_eq_zero, pow_eq_zero_iff', Polynomial.X_ne_zero, false_and, false_or,
    sub_eq_zero] at hQ
  have hcoef := congrArg (fun p : Polynomial Fq => p.coeff (Nat.find hex)) hQ
  simp only [PowerSeries.coeff_trunc, Polynomial.coeff_X_pow_mul', show Nat.find hex < m2 by omega, ↓reduceIte] at hcoef
  have hne := Nat.find_spec hex
  split_ifs at hcoef with h3 h4
  · exact hne (hcoef.trans (not_not.1 (Nat.find_min hex (show Nat.find hex - D < Nat.find hex by omega))))
  · exact hne hcoef
  · exact hne hcoef

/-- **(E) No row kills `W`.** -/
theorem kum_noRow (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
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
    IsEmpty (KumRow ψ (cocycImage ψ x)) := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨b, y, hy⟩ := kum_row_descent hP K₀ hfg ψ hs hEnd α x hx ρ
  obtain ⟨G, hG⟩ := rowEval_eq_sum ψ ρ.e ρ.P α
  refine kum_noRow_of_descent ψ hs α hα ρ b y hy ?_
  refine (drinfeld_division_finite hfg ψ G b).subset ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨γ, hγG, hγ⟩ := hG m
  exact ⟨m, γ, hγG, by rw [hy m, hγ]⟩

end Row

/-! ### Spanning -/

section Span

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-! #### Commutant endomorphisms commute with the `𝔽_q⟦T⟧`-action -/

section KC

variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]


theorem kc_phi_supp (ψ : DrinfeldData Fq K₀) : ∀ i, ψ.r < i → ψ.phiCoeffsG i = 0 := by
  intro i hi
  have hi0 : i ≠ 0 := by omega
  simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
  exact ψ.κ_supp i (Or.inr hi)

/-- `ψ_T` is an endomorphism of `ψ`. -/
theorem kc_phi_morph (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) : IsMorphG ψ ψ ψ.phiCoeffsG :=
  ⟨hs, hs, ⟨ψ.r, kc_phi_supp ψ⟩, rfl⟩

/-- The constant endomorphism `c ∈ 𝔽_q`. -/
def kcConst (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] (c : Fq) : ℕ → K₀ :=
  fun n => if n = 0 then algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) c) else 0

theorem kc_const_supp (c : Fq) : ∀ i, 0 < i → kcConst K₀ c i = 0 := by
  intro i hi
  simp [kcConst, hi.ne']

theorem kc_const_morph (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) (c : Fq) :
    IsMorphG ψ ψ (kcConst K₀ c) := by
  refine ⟨hs, hs, ⟨0, kc_const_supp c⟩, ?_⟩
  funext n
  simp only [addCompG]
  have hq0 : ∀ i, Fintype.card Fq ^ i ≠ 0 := fun i => pow_ne_zero _ Fintype.card_ne_zero
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [kc_const_supp c i (by omega), zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_eq_single n (fun i hi hin => by
      rw [kc_const_supp c (n - i) (by simp at hi; omega), zero_pow (hq0 i), mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  simp only [kcConst, Nat.sub_zero, Nat.sub_self, ite_true, pow_zero, pow_one]
  rw [← map_pow, ← map_pow, FiniteField.pow_card_pow, mul_comm]

theorem kc_const_eval [IsScalarTower (RatFunc Fq) K₀ Ω] (c : Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (kcConst K₀ c) z =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * z := by
  rw [endo_eval_sum (Ω := Ω) (N := 0) (fun i hi => kc_const_supp c i hi)]
  simp [kcConst, IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ Ω]

theorem kc_actPS_C [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) (c : Fq)
    (y : ℕ → Ω) : actPS Ω ψ (PowerSeries.C c) y = mapPoly (Fq := Fq) Ω (kcConst K₀ c) y := by
  funext m
  simp only [mapPoly, kc_const_eval, actPS]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_C, hj]
  · simp

theorem kc_actPS_X (ψ : DrinfeldData Fq K₀) {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    actPS Ω ψ PowerSeries.X y = mapPoly (Fq := Fq) Ω ψ.phiCoeffsG y := by
  funext m
  have h := actPS_X_pow hy 1 m
  rw [pow_one] at h
  rw [h]; rfl

/-- A commutant endomorphism commutes with every `actPS a` on towers. -/
theorem kc_end_actPS [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) (m : ℕ) :
    ∀ (a : PowerSeries Fq) (y : ℕ → Ω), y ∈ TateTower Ω ψ →
      X (actPS Ω ψ a y) m = actPS Ω ψ a (X y) m := by
  have hred : ∀ m, (∀ (a : PowerSeries Fq) (y : ℕ → Ω), y ∈ TateTower Ω ψ →
      evalAdd (Fintype.card Fq) ψ.phiCoeffsG (X (actPS Ω ψ a y) m) =
        evalAdd (Fintype.card Fq) ψ.phiCoeffsG (actPS Ω ψ a (X y) m)) →
      ∀ (a : PowerSeries Fq) (y : ℕ → Ω), y ∈ TateTower Ω ψ →
        X (actPS Ω ψ a y) m = actPS Ω ψ a (X y) m := by
    intro m hk a y hy
    set a' := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) a
    have ha : a = PowerSeries.X * a' + PowerSeries.C (PowerSeries.constantCoeff a) := by
      rw [mul_comm]; exact PowerSeries.eq_shift_mul_X_add_const a
    have hXy := hX.maps y hy
    have h1 : actPS Ω ψ a y = mapPoly (Fq := Fq) Ω ψ.phiCoeffsG (actPS Ω ψ a' y) +
        mapPoly (Fq := Fq) Ω (kcConst K₀ (PowerSeries.constantCoeff a)) y := by
      conv_lhs => rw [ha]
      rw [actPS_add_left, actPS_mul _ _ hy, kc_actPS_X ψ (actPS_mem ψ a' hy), kc_actPS_C]
    have h2 : actPS Ω ψ a (X y) = mapPoly (Fq := Fq) Ω ψ.phiCoeffsG (actPS Ω ψ a' (X y)) +
        mapPoly (Fq := Fq) Ω (kcConst K₀ (PowerSeries.constantCoeff a)) (X y) := by
      conv_lhs => rw [ha]
      rw [actPS_add_left, actPS_mul _ _ hXy, kc_actPS_X ψ (actPS_mem ψ a' hXy), kc_actPS_C]
    have hm1 : mapPoly (Fq := Fq) Ω ψ.phiCoeffsG (actPS Ω ψ a' y) ∈ TateTower Ω ψ := by
      rw [← kc_actPS_X ψ (actPS_mem ψ a' hy)]; exact actPS_mem ψ _ (actPS_mem ψ a' hy)
    have hm2 : mapPoly (Fq := Fq) Ω (kcConst K₀ (PowerSeries.constantCoeff a)) y ∈
        TateTower Ω ψ := by
      rw [← kc_actPS_C]; exact actPS_mem ψ _ hy
    rw [h1, h2, hX.add _ hm1 _ hm2, hX.comm _ (kc_phi_morph ψ hs) _ (actPS_mem ψ a' hy),
      hX.comm _ (kc_const_morph ψ hs _) _ hy]
    simp only [Pi.add_apply, mapPoly]
    rw [hk a' y hy]
  induction m with
  | zero =>
    refine hred 0 fun a y hy => ?_
    rw [(hX.maps _ (actPS_mem ψ a hy)).1, (actPS_mem ψ a (hX.maps y hy)).1]
  | succ k ih =>
    refine hred (k + 1) fun a y hy => ?_
    rw [(hX.maps _ (actPS_mem ψ a hy)).2, (actPS_mem ψ a (hX.maps y hy)).2]
    exact ih a y hy

theorem kc_end_actPS' [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) (a : PowerSeries Fq) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : X (actPS Ω ψ a y) = actPS Ω ψ a (X y) :=
  funext fun m => kc_end_actPS ψ hs hX m a y hy

/-- A commutant endomorphism preserves vanishing at the levels `< k`. -/
theorem kc_end_vanish [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) {k : ℕ} {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) (hy0 : ∀ m < k, y m = 0) : ∀ m < k, X y m = 0 := by
  obtain ⟨y', hy', -, rfl⟩ := tower_div ψ hs k 0 hy (fun m hm => hy0 m (by omega))
  intro m hm
  rw [kc_end_actPS' ψ hs hX _ hy', actPS_X_pow (hX.maps _ hy')]
  exact tower_iter_zero (hX.maps _ hy') hm

end KC

/-- **(M, from `H_Pink`)** For some `c₁`, `T^{c₁} X (W) ⊆ W` for every commutant endomorphism `X`:
`1 + T^{c₁} X` is a tower automorphism (inverse by the `T`-adic geometric series) fixing the
first `c₁` levels, so it is some `γ` by `H_Pink`, and `γ w - w = c(γ δ γ⁻¹ δ⁻¹)` (`cocyc_conj`). -/
theorem kum_commutant_stable (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hEnd : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (α : Fin d → K₀) (x : Fin d → ℕ → AlgebraicClosure K₀) (hx : IsDivTowers ψ α x) :
    ∃ c₁ : ℕ, ∀ X : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀), IsTowerEnd ψ X →
      ∀ v ∈ cocycImage ψ x,
        (fun i => actPS (AlgebraicClosure K₀) ψ (PowerSeries.X ^ c₁) (X (v i))) ∈
          cocycImage ψ x := by
  obtain ⟨b, hb⟩ := hP K₀ hfg ψ hs hEnd
  set c := b + 1 with hc
  refine ⟨c, fun X hX v hv => ?_⟩
  have hsubT : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, y - z ∈ TateTower (AlgebraicClosure K₀) ψ :=
    fun y hy z hz => by rw [sub_eq_add_neg]; exact tateTower_add hy (tateTower_neg hz)
  set Y : (ℕ → (AlgebraicClosure K₀)) → (ℕ → (AlgebraicClosure K₀)) := fun y => actPS (AlgebraicClosure K₀) ψ (PowerSeries.X ^ c) (X y) with hYdef
  have hYmem : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, Y y ∈ TateTower (AlgebraicClosure K₀) ψ :=
    fun y hy => actPS_mem ψ _ (hX.maps y hy)
  have hYadd : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, Y (y + z) = Y y + Y z := by
    intro y hy z hz
    simp only [hYdef]
    rw [hX.add y hy z hz, actPS_add_right]
  have hYsub : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, Y (y - z) = Y y - Y z := by
    intro y hy z hz
    have h := hYadd (y - z) (hsubT y hy z hz) z hz
    rw [sub_add_cancel] at h
    rw [h]; abel
  have hYlow : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ m < c, Y y m = 0 := by
    intro y hy m hm
    simp only [hYdef]
    rw [actPS_X_pow (hX.maps _ hy)]
    exact tower_iter_zero (hX.maps _ hy) hm
  have hYagree : ∀ k, ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, (∀ m < k, y m = z m) →
      ∀ m < k + c, Y y m = Y z m := by
    intro k y hy z hz h m hm
    have hd := hsubT y hy z hz
    have hv0 := kc_end_vanish ψ hs hX (k := k) hd (fun l hl => by simp [h l hl])
    rw [← sub_eq_zero, ← Pi.sub_apply, ← hYsub y hy z hz]
    simp only [hYdef]
    rw [actPS_X_pow (hX.maps _ hd)]
    by_cases hmc : m < c
    · exact tower_iter_zero (hX.maps _ hd) hmc
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hmc)
      rw [add_comm c l, tower_iter (hX.maps _ hd) c l]
      exact hv0 l (by omega)
  set g : (ℕ → (AlgebraicClosure K₀)) → (ℕ → (AlgebraicClosure K₀)) := fun y => y + Y y with hgdef
  have hinj : ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, g x = g y → x = y := by
    intro x hx y hy hxy
    have hn : ∀ n, ∀ m < n, x m = y m := by
      intro n
      induction n with
      | zero => intro m hm; omega
      | succ n ih =>
        intro m hm
        have h1 := congrFun hxy m
        have h2 := hYagree n x hx y hy ih m (by omega)
        simp only [hgdef, Pi.add_apply] at h1
        rw [h2] at h1
        exact add_right_cancel h1
    funext m
    exact hn (m + 1) m (by omega)
  have hsurj : ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, ∃ y ∈ TateTower (AlgebraicClosure K₀) ψ, g y = z := by
    intro z hz
    let u : ℕ → (ℕ → (AlgebraicClosure K₀)) := fun n => Nat.rec z (fun _ w => z - Y w) n
    have hu0 : u 0 = z := rfl
    have huS : ∀ n, u (n + 1) = z - Y (u n) := fun n => rfl
    have huT : ∀ n, u n ∈ TateTower (AlgebraicClosure K₀) ψ := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih => rw [huS]; exact hsubT z hz _ (hYmem _ ih)
    have hustep : ∀ n, ∀ m < n + 1, u (n + 1) m = u n m := by
      intro n
      induction n with
      | zero =>
        intro m hm
        rw [huS, hu0, Pi.sub_apply, hYlow z hz m (by omega), sub_zero]
      | succ n ih =>
        intro m hm
        rw [huS (n + 1), huS n, Pi.sub_apply, Pi.sub_apply,
          hYagree (n + 1) _ (huT (n + 1)) _ (huT n) ih m (by omega)]
    have hstab : ∀ m k, u (m + k) m = u m m := by
      intro m k
      induction k with
      | zero => rfl
      | succ k ih => rw [← add_assoc, hustep (m + k) m (by omega), ih]
    let y : ℕ → (AlgebraicClosure K₀) := fun m => u m m
    have hyu : ∀ n, ∀ m < n + 1, y m = u n m := by
      intro n m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
      exact (hstab m k).symm
    have hyT : y ∈ TateTower (AlgebraicClosure K₀) ψ := by
      refine ⟨hz.1, fun m => ?_⟩
      show evalAdd _ _ (u (m + 1) (m + 1)) = u m m
      rw [(huT (m + 1)).2 m, hustep m m (by omega)]
    refine ⟨y, hyT, funext fun m => ?_⟩
    simp only [hgdef, Pi.add_apply]
    rw [hYagree (m + 1) y hyT (u m) (huT m) (hyu m) m (by omega), hyu (m + 1) m (by omega),
      huS, Pi.sub_apply, sub_add_cancel]
  have hgaut : IsTowerAut (AlgebraicClosure K₀) ψ g := by
    refine ⟨⟨fun y hy => tateTower_add hy (hYmem y hy), fun x hx y hy h => hinj x hx y hy h,
      fun z hz => hsurj z hz⟩, fun x hx y hy => ?_, fun e he x hx => ?_⟩
    · simp only [hgdef]
      rw [hYadd x hx y hy]; abel
    · obtain ⟨N, hN⟩ := he.2.2.1
      simp only [hgdef, hYdef]
      rw [hX.comm e he x hx, actPS_comm_endo ψ hs he]
      funext m
      simp only [Pi.add_apply, mapPoly]
      rw [endo_eval_add hN]
  have hfix : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ m < b, g y m = y m := by
    intro y hy m hm
    simp only [hgdef, Pi.add_apply]
    rw [hYlow y hy m (by omega), add_zero]
  obtain ⟨σ, hσ⟩ := hb g hgaut hfix
  obtain ⟨δ, hδ, rfl⟩ := hv
  have hconj : (fun i => Y (cocyc x δ i)) = cocyc x (σ * δ * σ⁻¹) + -cocyc x δ := by
    rw [cocyc_conj hx σ hδ]
    funext i m
    have h := congrFun (hσ _ (cocyc_mem hx δ i)) m
    simp only [hgdef, Pi.add_apply] at h
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [← h]; ring
  change (fun i => Y (cocyc x δ i)) ∈ cocycImage ψ x
  rw [hconj]
  exact cocycImage_add hx ⟨_, towerKer_conj σ hδ, rfl⟩ (cocycImage_neg hx ⟨δ, hδ, rfl⟩)

/-- **(L) Algebra: a stable submodule of infinite colength has a row.** Let `S ⊆ M` be an
`𝔽_q⟦T⟧`-submodule with `T^{c₁} X (S) ⊆ S` for every commutant endomorphism `X`, containing no
`T^{c₀} M`. Then a nonzero row over `R ⊗ O` kills `S`. Route (preprint, proof of Lemma `kum`,
first paragraph): `R` is free of finite rank over `A = 𝔽_q[T]` (basis `e_s`, injectivity of
`R ⊗ O → End(T_T ψ)`); `V = T_T ψ ⊗ K_T` and `E_T = R ⊗ K_T` is a product of fields (`K_T / k`
separable); the `K_T`-span of `S` is `End_{E_T}(V)`-stable; on a deficient field factor matrix
units move rows, so a nonzero functional kills all rows; extend by zero and clear powers of `T`. -/
theorem kum_row_of_stable (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {d : ℕ}
    (S : Set (Fin d → ℕ → AlgebraicClosure K₀))
    (hmem : ∀ v ∈ S, ∀ i, v i ∈ TateTower (AlgebraicClosure K₀) ψ)
    (h0 : 0 ∈ S) (hadd : ∀ v ∈ S, ∀ v' ∈ S, v + v' ∈ S)
    (hact : ∀ (a : PowerSeries Fq), ∀ v ∈ S, (fun i => actPS (AlgebraicClosure K₀) ψ a (v i)) ∈ S)
    (c₁ : ℕ)
    (hX : ∀ X : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀), IsTowerEnd ψ X →
      ∀ v ∈ S, (fun i => actPS (AlgebraicClosure K₀) ψ (PowerSeries.X ^ c₁) (X (v i))) ∈ S)
    (hnot : ¬ ∃ c₀ : ℕ, ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
      (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < c₀, y i m = 0) → y ∈ S) :
    Nonempty (KumRow ψ S) := by
  classical
  let B := endAlg (AlgebraicClosure K₀) ψ
  let S' : Set (Fin d → Tw (AlgebraicClosure K₀) ψ) := {u | (fun i => (u i).1) ∈ S}
  have hX' : ∀ X : Tw (AlgebraicClosure K₀) ψ →ₗ[B] Tw (AlgebraicClosure K₀) ψ, ∀ u ∈ S',
      (fun i => (PowerSeries.X : PowerSeries Fq) ^ c₁ • X (u i)) ∈ S' := by
    intro X u hu
    let Xt : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀) := fun y =>
      if h : y ∈ TateTower (AlgebraicClosure K₀) ψ then (X ⟨y, h⟩).1 else 0
    have hXt : IsTowerEnd ψ Xt := by
      refine ⟨fun y hy => ?_, fun y hy z hz => ?_, fun e he y hy => ?_⟩
      · simp only [Xt, dif_pos hy]; exact (X _).2
      · simp only [Xt, dif_pos hy, dif_pos hz, dif_pos (tateTower_add hy hz)]
        exact congrArg Subtype.val (X.map_add ⟨y, hy⟩ ⟨z, hz⟩)
      · simp only [Xt, dif_pos hy, dif_pos (mapPoly_mem_tower _ ψ he hy)]
        exact congrArg Subtype.val
          (X.map_smul (⟨endoLin _ ψ e he, endoLin_mem_endAlg _ ψ e he⟩ : B) ⟨y, hy⟩)
    have := hX Xt hXt _ hu
    show (fun i => (((PowerSeries.X : PowerSeries Fq) ^ c₁ • X (u i) : Tw _ ψ) : ℕ → _)) ∈ S
    convert this using 2 with i
    simp only [Xt, Tw.coe_smul]
    congr 1
    split_ifs with h
    · rfl
    · exact absurd (u i).2 h
  have hnot' : ∀ c : ℕ, ∃ y : Fin d → Tw (AlgebraicClosure K₀) ψ, y ∉ S' ∧
      ∃ y' : Fin d → Tw (AlgebraicClosure K₀) ψ, y = (PowerSeries.X : PowerSeries Fq) ^ c • y' := by
    intro c
    by_contra hc
    apply hnot
    refine ⟨c, fun y hy hy0 => ?_⟩
    by_contra hyS
    apply hc
    choose y' hy' _ hyeq using fun i => tower_div ψ hs c 0 (hy i) (by simpa using hy0 i)
    refine ⟨fun i => ⟨y i, hy i⟩, hyS, fun i => ⟨y' i, hy' i⟩, ?_⟩
    funext i
    exact Subtype.ext (hyeq i).symm
  obtain ⟨l, hl0, hl⟩ := exists_row_of_stable_abstract (O := PowerSeries Fq) (B := B)
    (endAlg_comm _ ψ) PowerSeries.X S' h0
    (fun u hu u' hu' => hadd _ hu _ hu') c₁ hX' hnot'
    (fun L hL => endAlg_P2 ψ hs L hL) (fun w hw => endAlg_P3 ψ hs w hw)
  obtain ⟨Sn, e, he, hind, k, hk⟩ := endAlg_basis ψ hs
  choose P hP using fun i => hk (l i) (l i).2
  -- `T^k` acts injectively on towers
  have htf : ∀ z : Tw (AlgebraicClosure K₀) ψ,
      (PowerSeries.X : PowerSeries Fq) ^ k • z = 0 → z = 0 := by
    intro z hz
    refine Subtype.ext (funext fun m => ?_)
    have h1 := congrFun (congrArg Subtype.val hz) (m + k)
    rw [Tw.coe_smul, actPS_X_pow z.2, tower_iter z.2] at h1
    exact h1
  refine ⟨⟨Sn, e, he, fun Q hQ => hind Q hQ, P, ?_, fun v hv => ?_⟩⟩
  · by_contra hP0
    push Not at hP0
    apply hl0
    funext i
    refine Subtype.ext (LinearMap.ext fun y => htf _ ?_)
    have h := congrArg (fun f : Module.End (PowerSeries Fq) (Tw (AlgebraicClosure K₀) ψ) => f y)
      (hP i)
    simp only [hP0 i, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply,
      LinearMap.smul_apply] at h
    simpa using h
  · let u : Fin d → Tw (AlgebraicClosure K₀) ψ := fun i => ⟨v i, hmem v hv i⟩
    have hu : u ∈ S' := hv
    have h := congrArg (fun z : Tw (AlgebraicClosure K₀) ψ => (PowerSeries.X : PowerSeries Fq) ^ k • z)
      (hl u hu)
    simp only [smul_zero, Finset.smul_sum] at h
    have h2 : ∀ i, (PowerSeries.X : PowerSeries Fq) ^ k • (l i • u i) =
        ∑ s, P i s • endoLin (AlgebraicClosure K₀) ψ (e s) (he s) (u i) := by
      intro i
      have := congrArg (fun f : Module.End (PowerSeries Fq) (Tw (AlgebraicClosure K₀) ψ) => f (u i))
        (hP i)
      show (PowerSeries.X : PowerSeries Fq) ^ k •
        (l i : Module.End (PowerSeries Fq) (Tw (AlgebraicClosure K₀) ψ)) (u i) = _
      simpa using this
    simp only [h2] at h
    have h3 := congrArg Subtype.val h
    simpa [u] using h3

/-! #### Helpers for `kum_full_of_noRow` (opus-c6) -/

theorem kumfl_isMorphG_phi (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) :
    IsMorphG ψ ψ ψ.phiCoeffsG := by
  refine ⟨hs, hs, ⟨ψ.r, fun i hi => ?_⟩, rfl⟩
  have hi0 : i ≠ 0 := by omega
  simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
  exact ψ.κ_supp i (Or.inr hi)

/-- The constant endomorphism `c Z`, `c ∈ 𝔽_q`. -/
def kumflConst (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] (c : Fq) : ℕ → K₀ :=
  fun i => if i = 0 then algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) c) else 0

theorem kumfl_isMorphG_const (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) (c : Fq) :
    IsMorphG ψ ψ (kumflConst K₀ c) := by
  refine ⟨hs, hs, ⟨0, fun i hi => by simp [kumflConst]; omega⟩, ?_⟩
  funext n
  simp only [addCompG]
  rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [kumflConst, hi]) (by simp),
    Finset.sum_eq_single n (fun i hi hin => by
      rw [Finset.mem_range] at hi
      simp [kumflConst, show n - i ≠ 0 by omega]) (by simp)]
  simp only [kumflConst, ite_true, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one]
  rw [← map_pow, ← map_pow, FiniteField.pow_card_pow, mul_comm]

theorem kumfl_evalAdd_const {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]
    [IsScalarTower (RatFunc Fq) K₀ Ω] (c : Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (kumflConst K₀ c) z =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * z := by
  unfold evalAdd
  rw [finsum_eq_single _ 0 (fun i hi => by simp [kumflConst, hi])]
  simp [kumflConst, ← IsScalarTower.algebraMap_apply]

variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- Levels of iterates of `mapPoly ψ_T`. -/
theorem kumfl_iter_mapPoly (ψ : DrinfeldData Fq K₀) (n : ℕ) (y : ℕ → Ω) (m : ℕ) :
    (mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] y m =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[n] (y m) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl

theorem kumfl_mapPoly_phi_mem (ψ : DrinfeldData Fq K₀) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : mapPoly (Fq := Fq) Ω ψ.phiCoeffsG y ∈ TateTower Ω ψ := by
  have : mapPoly (Fq := Fq) Ω ψ.phiCoeffsG y = actPS Ω ψ (PowerSeries.X ^ 1) y := by
    funext m
    rw [actPS_X_pow hy 1 m]
    rfl
  rw [this]
  exact actPS_mem ψ _ hy

theorem kumfl_iter_mapPoly_mem (ψ : DrinfeldData Fq K₀) (n : ℕ) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : (mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] y ∈ TateTower Ω ψ := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact kumfl_mapPoly_phi_mem ψ ih

/-- `actPS (T^n) = (mapPoly ψ_T)^n` on towers. -/
theorem kumfl_actPS_X_pow (ψ : DrinfeldData Fq K₀) (n : ℕ) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) :
    actPS Ω ψ (PowerSeries.X ^ n) y = (mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] y := by
  funext m
  rw [actPS_X_pow hy, kumfl_iter_mapPoly]

/-- `actPS (c T^n) = (c Z) ∘ (mapPoly ψ_T)^n` on towers. -/
theorem kumfl_actPS_monomial [IsScalarTower (RatFunc Fq) K₀ Ω] (ψ : DrinfeldData Fq K₀)
    (n : ℕ) (c : Fq) {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    actPS Ω ψ ((Polynomial.monomial n c : Polynomial Fq) : PowerSeries Fq) y =
      mapPoly (Fq := Fq) Ω (kumflConst K₀ c) ((mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] y) := by
  funext m
  simp only [mapPoly, kumfl_evalAdd_const, kumfl_iter_mapPoly, actPS, Polynomial.coeff_coe,
    Polynomial.coeff_monomial]
  by_cases hnm : n ≤ m
  · rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj]) (by simp; omega)]
    simp
  · rw [Finset.sum_eq_zero (fun j hj => by
      simp only [Finset.mem_range] at hj
      simp [show n ≠ j by omega]), tower_iter_zero hy (by omega), mul_zero]

theorem kumfl_X_zero {ψ : DrinfeldData Fq K₀} {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) :
    X 0 = 0 := by
  have h0 : (0 : ℕ → Ω) ∈ TateTower Ω ψ := ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩
  have h := hX.add 0 h0 0 h0
  rw [add_zero] at h
  exact (left_eq_add.mp h).symm ▸ rfl

theorem kumfl_X_sum {ψ : DrinfeldData Fq K₀} {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X)
    {ι : Type*} (s : Finset ι) (g : ι → ℕ → Ω) (hg : ∀ i, g i ∈ TateTower Ω ψ) :
    X (∑ i ∈ s, g i) = ∑ i ∈ s, X (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kumfl_X_zero hX]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hX.add _ (hg i) _
      (Finset.sum_induction _ (· ∈ TateTower Ω ψ) (fun _ _ h h' => tateTower_add h h')
        ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩ (fun k _ => hg k)), ih]

theorem kumfl_X_iter {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1) {X : (ℕ → Ω) → (ℕ → Ω)}
    (hX : IsTowerEnd ψ X) (n : ℕ) {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    X ((mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] y) = (mapPoly (Fq := Fq) Ω ψ.phiCoeffsG)^[n] (X y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hX.comm _ (kumfl_isMorphG_phi ψ hs) _ (kumfl_iter_mapPoly_mem ψ n hy), ih]

theorem kumfl_X_actPS_poly [IsScalarTower (RatFunc Fq) K₀ Ω] {ψ : DrinfeldData Fq K₀}
    (hs : ψ.s = 1) {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) (p : Polynomial Fq)
    {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    X (actPS Ω ψ (p : PowerSeries Fq) y) = actPS Ω ψ (p : PowerSeries Fq) (X y) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    rw [Polynomial.coe_add, actPS_add_left, actPS_add_left,
      hX.add _ (actPS_mem ψ _ hy) _ (actPS_mem ψ _ hy), hp, hp']
  | monomial n c =>
    rw [kumfl_actPS_monomial ψ n c hy, kumfl_actPS_monomial ψ n c (hX.maps y hy),
      hX.comm _ (kumfl_isMorphG_const ψ hs c) _ (kumfl_iter_mapPoly_mem ψ n hy),
      kumfl_X_iter hs hX n hy]

/-- Commutant endomorphisms are `𝔽_q⟦T⟧`-linear on towers. -/
theorem kumfl_X_actPS [IsScalarTower (RatFunc Fq) K₀ Ω] {ψ : DrinfeldData Fq K₀}
    (hs : ψ.s = 1) {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X) (a : PowerSeries Fq)
    {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) :
    X (actPS Ω ψ a y) = actPS Ω ψ a (X y) := by
  funext m
  set p : Polynomial Fq := PowerSeries.trunc (m + 1) a
  set b : PowerSeries Fq := PowerSeries.mk fun j => PowerSeries.coeff (j + (m + 1)) a
  have hab : a = (p : PowerSeries Fq) + PowerSeries.X ^ (m + 1) * b := by
    ext j
    simp only [p, b, map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    by_cases hj : j < m + 1
    · simp [hj, show ¬ m + 1 ≤ j by omega]
    · simp [hj, show m + 1 ≤ j by omega, Nat.sub_add_cancel (show m + 1 ≤ j by omega)]
  have hbm : actPS Ω ψ b y ∈ TateTower Ω ψ := actPS_mem ψ b hy
  have hXy := hX.maps y hy
  conv_lhs => rw [hab, actPS_add_left, actPS_mul _ _ hy]
  rw [hX.add _ (actPS_mem ψ _ hy) _ (actPS_mem ψ _ hbm), kumfl_X_actPS_poly hs hX p hy,
    kumfl_actPS_X_pow ψ _ hbm, kumfl_X_iter hs hX _ hbm, Pi.add_apply, kumfl_iter_mapPoly,
    tower_iter_zero (hX.maps _ hbm) (by omega), add_zero]
  refine kumfg_actPS_congr Ω ψ _ m fun j hj => ?_
  simp [p, Polynomial.coeff_coe, PowerSeries.coeff_trunc, show j < m + 1 by omega]

theorem kumfl_actPS_sum (ψ : DrinfeldData Fq K₀) (c : PowerSeries Fq) {ι : Type*}
    (s : Finset ι) (g : ι → ℕ → Ω) :
    actPS Ω ψ c (∑ i ∈ s, g i) = ∑ i ∈ s, actPS Ω ψ c (g i) :=
  map_sum (AddMonoidHom.mk' (actPS Ω ψ c) (actPS_add_right ψ c)) g s

theorem kumfl_oSpan_mem {ψ : DrinfeldData Fq K₀} {d : ℕ} {W : Set (Fin d → ℕ → Ω)}
    (hW : ∀ v ∈ W, ∀ i, v i ∈ TateTower Ω ψ) {v : Fin d → ℕ → Ω} (hv : v ∈ oSpan ψ W) (i : Fin d) :
    v i ∈ TateTower Ω ψ := by
  obtain ⟨N, a, wv, hwv, rfl⟩ := hv
  exact Finset.sum_induction _ (· ∈ TateTower Ω ψ) (fun _ _ h h' => tateTower_add h h')
    ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩ (fun k _ => actPS_mem ψ _ (hW _ (hwv k) i))

theorem kumfl_oSpan_zero (ψ : DrinfeldData Fq K₀) {d : ℕ} (W : Set (Fin d → ℕ → Ω)) :
    (0 : Fin d → ℕ → Ω) ∈ oSpan ψ W :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by funext i; simp⟩

theorem kumfl_oSpan_add {ψ : DrinfeldData Fq K₀} {d : ℕ} {W : Set (Fin d → ℕ → Ω)}
    {v v' : Fin d → ℕ → Ω} (hv : v ∈ oSpan ψ W) (hv' : v' ∈ oSpan ψ W) : v + v' ∈ oSpan ψ W := by
  obtain ⟨N, a, wv, hwv, rfl⟩ := hv
  obtain ⟨N', a', wv', hwv', rfl⟩ := hv'
  refine ⟨N + N', Fin.append a a', Fin.append wv wv', fun k => ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]; exact hwv k
    · rw [Fin.append_right]; exact hwv' k
  · funext i
    simp [Fin.sum_univ_add]

theorem kumfl_oSpan_act {ψ : DrinfeldData Fq K₀} {d : ℕ} {W : Set (Fin d → ℕ → Ω)}
    (hW : ∀ v ∈ W, ∀ i, v i ∈ TateTower Ω ψ) (c : PowerSeries Fq) {v : Fin d → ℕ → Ω}
    (hv : v ∈ oSpan ψ W) : (fun i => actPS Ω ψ c (v i)) ∈ oSpan ψ W := by
  obtain ⟨N, a, wv, hwv, rfl⟩ := hv
  refine ⟨N, fun k => c * a k, wv, hwv, ?_⟩
  funext i
  rw [kumfl_actPS_sum]
  exact Finset.sum_congr rfl fun k _ => (actPS_mul _ _ (hW _ (hwv k) i)).symm

theorem kumfl_subset_oSpan (ψ : DrinfeldData Fq K₀) {d : ℕ} {W : Set (Fin d → ℕ → Ω)}
    {v : Fin d → ℕ → Ω} (hv : v ∈ W) : v ∈ oSpan ψ W :=
  ⟨1, fun _ => 1, fun _ => v, fun _ => hv, by funext i; simp [actPS_one]⟩

theorem kumfl_oSpan_X [IsScalarTower (RatFunc Fq) K₀ Ω] {ψ : DrinfeldData Fq K₀} (hs : ψ.s = 1)
    {d : ℕ} {W : Set (Fin d → ℕ → Ω)} (hW : ∀ v ∈ W, ∀ i, v i ∈ TateTower Ω ψ) (c₁ : ℕ)
    {X : (ℕ → Ω) → (ℕ → Ω)} (hX : IsTowerEnd ψ X)
    (hc₁ : ∀ v ∈ W, (fun i => actPS Ω ψ (PowerSeries.X ^ c₁) (X (v i))) ∈ W)
    {v : Fin d → ℕ → Ω} (hv : v ∈ oSpan ψ W) :
    (fun i => actPS Ω ψ (PowerSeries.X ^ c₁) (X (v i))) ∈ oSpan ψ W := by
  obtain ⟨N, a, wv, hwv, rfl⟩ := hv
  refine ⟨N, a, fun k i => actPS Ω ψ (PowerSeries.X ^ c₁) (X (wv k i)), fun k => hc₁ _ (hwv k), ?_⟩
  funext i
  have hw : ∀ k, wv k i ∈ TateTower Ω ψ := fun k => hW _ (hwv k) i
  rw [kumfl_X_sum hX _ _ (fun k => actPS_mem ψ _ (hw k)), kumfl_actPS_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kumfl_X_actPS hs hX _ (hw k), ← actPS_mul _ _ (hX.maps _ (hw k)),
    ← actPS_mul _ _ (hX.maps _ (hw k)), mul_comm]

/-- A row killing the span kills `W`. -/
def kumflRowRestrict {ψ : DrinfeldData Fq K₀} {d : ℕ} {W : Set (Fin d → ℕ → Ω)}
    (ρ : KumRow ψ (oSpan ψ W)) : KumRow ψ W :=
  { ρ with rel := fun v hv => ρ.rel v (kumfl_subset_oSpan ψ hv) }

/-- **(E/M)** If no row kills `W`, the `𝔽_q⟦T⟧`-span of `W` contains `T^{c₀} M`. From
`kum_commutant_stable` (commutant endomorphisms are `𝔽_q⟦T⟧`-linear, so the stability passes to
`oSpan W`) and `kum_row_of_stable` (a row killing `oSpan W` kills `W`). -/
theorem kum_full_of_noRow (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hEnd : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (α : Fin d → K₀) (x : Fin d → ℕ → AlgebraicClosure K₀) (hx : IsDivTowers ψ α x)
    (hno : IsEmpty (KumRow ψ (cocycImage ψ x))) :
    ∃ c₀ : ℕ, ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
      (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < c₀, y i m = 0) →
      y ∈ oSpan ψ (cocycImage ψ x) := by
  obtain ⟨c₁, hc₁⟩ := kum_commutant_stable hP K₀ hfg ψ hs hEnd α x hx
  have hW : ∀ v ∈ cocycImage ψ x, ∀ i, v i ∈ TateTower (AlgebraicClosure K₀) ψ := by
    rintro v ⟨σ, -, rfl⟩ i
    exact cocyc_mem hx σ i
  by_contra hnot
  obtain ⟨ρ⟩ := kum_row_of_stable ψ hs (oSpan ψ (cocycImage ψ x))
    (fun v hv i => kumfl_oSpan_mem hW hv i) (kumfl_oSpan_zero ψ _)
    (fun v hv v' hv' => kumfl_oSpan_add hv hv') (fun a v hv => kumfl_oSpan_act hW a hv) c₁
    (fun X hX v hv => kumfl_oSpan_X hs hW c₁ hX (hc₁ X hX) hv) hnot
  exact hno.false (kumflRowRestrict ρ)

/-- **(E)** From a full span to `kummer_span`'s conclusion, using `kum_tower_fg`. -/
theorem kummer_span_of_full (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {d : ℕ}
    (W : Set (Fin d → ℕ → AlgebraicClosure K₀))
    (hW : ∀ v ∈ W, ∀ i, v i ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hfull : ∃ c₀ : ℕ, ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
      (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < c₀, y i m = 0) →
      y ∈ oSpan ψ W) :
    ∃ (N : ℕ) (wv : Fin N → Fin d → ℕ → AlgebraicClosure K₀) (c₀ : ℕ),
      (∀ k, wv k ∈ W) ∧
      ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
        (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < c₀, y i m = 0) →
        ∃ a : Fin N → PowerSeries Fq, ∀ i, y i = ∑ k, actPS _ ψ (a k) (wv k i) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hfull
  obtain ⟨N, e, he, hgen⟩ := kum_tower_fg ψ hs
  have hT0 : (0 : ℕ → AlgebraicClosure K₀) ∈ TateTower (AlgebraicClosure K₀) ψ :=
    ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩
  let v : Fin d × Fin N → Fin d → ℕ → AlgebraicClosure K₀ := fun p i =>
    if i = p.1 then actPS _ ψ (PowerSeries.X ^ c₀) (e p.2) else 0
  have hv : ∀ p, v p ∈ oSpan ψ W := by
    intro p
    refine hc₀ _ (fun i => ?_) (fun i m hm => ?_)
    · by_cases hi : i = p.1
      · simp only [v, hi, ite_true]; exact actPS_mem ψ _ (he p.2)
      · simp only [v, hi, ite_false]; exact hT0
    · by_cases hi : i = p.1
      · simp only [v, hi, ite_true]
        rw [actPS_X_pow (he p.2)]
        exact tower_iter_zero (he p.2) hm
      · simp only [v, hi, ite_false]; rfl
  choose N' a' w' hw' heq using hv
  let ι := Σ p : Fin d × Fin N, Fin (N' p)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => w' (eqv.symm k).1 (eqv.symm k).2, c₀,
    fun k => hw' _ _, fun y hy hy0 => ?_⟩
  -- divide by `T^{c₀}` and expand in the generators
  have hdiv : ∀ i, ∃ y' ∈ TateTower (AlgebraicClosure K₀) ψ,
      actPS _ ψ (PowerSeries.X ^ c₀) y' = y i := by
    intro i
    obtain ⟨y', hy', -, h⟩ := tower_div ψ hs c₀ 0 (hy i) (fun m hm => hy0 i m (by omega))
    exact ⟨y', hy', h⟩
  choose y' hy' hyeq using hdiv
  choose bc hbc using fun i => hgen (y' i) (hy' i)
  let act : PowerSeries Fq → (ℕ → AlgebraicClosure K₀) →+ (ℕ → AlgebraicClosure K₀) :=
    fun c => AddMonoidHom.mk' (actPS _ ψ c) (actPS_add_right ψ c)
  have hact : ∀ c z, act c z = actPS _ ψ c z := fun _ _ => rfl
  have hwT : ∀ p k' i, w' p k' i ∈ TateTower (AlgebraicClosure K₀) ψ :=
    fun p k' i => hW _ (hw' p k') i
  refine ⟨fun k => bc (eqv.symm k).1.1 (eqv.symm k).1.2 * a' (eqv.symm k).1 (eqv.symm k).2,
    fun i => ?_⟩
  -- the sum over `Fin (card ι)` is the sum over `ι`
  rw [show (∑ k : Fin (Fintype.card ι), actPS _ ψ
      (bc (eqv.symm k).1.1 (eqv.symm k).1.2 * a' (eqv.symm k).1 (eqv.symm k).2)
      (w' (eqv.symm k).1 (eqv.symm k).2 i)) =
      ∑ q : ι, actPS _ ψ (bc q.1.1 q.1.2 * a' q.1 q.2) (w' q.1 q.2 i) from
    eqv.symm.sum_comp (fun q : ι => actPS _ ψ (bc q.1.1 q.1.2 * a' q.1 q.2) (w' q.1 q.2 i)),
    Fintype.sum_sigma, Fintype.sum_prod_type]
  -- only `p.1 = i` contributes
  have hterm : ∀ i₀ k, ∑ k' : Fin (N' (i₀, k)),
      actPS _ ψ (bc i₀ k * a' (i₀, k) k') (w' (i₀, k) k' i) =
      actPS _ ψ (bc i₀ k) (v (i₀, k) i) := by
    intro i₀ k
    rw [congrFun (heq (i₀, k)) i, ← hact, map_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hact, actPS_mul _ _ (hwT _ _ _)]
  simp only [hterm]
  rw [Finset.sum_eq_single i (fun i₀ _ hne => Finset.sum_eq_zero fun k _ => by
      simp only [v, Ne.symm hne, ite_false]
      rw [← hact, map_zero]) (fun h => absurd (Finset.mem_univ i) h)]
  simp only [v, ite_true]
  rw [← hyeq i, hbc i, actPS_X_pow_sum ψ hs c₀ _ _ he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, actPS_mul _ _ (he k)]

/-- **`kummer_span`** (statement of `Drinfeld/PhaseCKummer.lean`), proved from the pieces above. -/
theorem kummer_span_proof (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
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
    ∃ (N : ℕ) (wv : Fin N → Fin d → ℕ → AlgebraicClosure K₀) (c₀ : ℕ),
      (∀ k, wv k ∈ cocycImage ψ x) ∧
      ∀ y : Fin d → ℕ → AlgebraicClosure K₀,
        (∀ i, y i ∈ TateTower (AlgebraicClosure K₀) ψ) → (∀ i, ∀ m < c₀, y i m = 0) →
        ∃ a : Fin N → PowerSeries Fq, ∀ i, y i = ∑ k, actPS _ ψ (a k) (wv k i) :=
  kummer_span_of_full ψ hs _ (fun _ ⟨σ, _, hσ⟩ i => hσ ▸ cocyc_mem hx σ i)
    (kum_full_of_noRow hP K₀ hfg ψ hs hEnd α x hx (kum_noRow hP K₀ hfg ψ hs hEnd α hα x hx))

/-- **Assembly of Lemma `kum`** from `kummer_scalars`, `kummer_span_proof` and the elementary lemmas. -/
theorem kummer_of_parts (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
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
  -- `T^{c₁} a · w` lies in `W` for every `w ∈ W`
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

end Span

end

end DenisAxSchanuel
