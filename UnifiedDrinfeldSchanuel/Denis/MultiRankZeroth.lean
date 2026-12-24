module

public import UnifiedDrinfeldSchanuel.Denis.MultiRank
public import UnifiedDrinfeldSchanuel.Foundations.DefsB
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `prop:zeroth` and `lem:ghost` for several Carlitz ranks (PB-F1, PB-F2)

Preprint (master `main.tex`), §`sec:scalar`: Lemmas `lem:weights`, `lem:fixed`, `lem:norat`,
Proposition `prop:zeroth`, Lemma `lem:ghost`.

The proof is split into an **abstract difference-algebra core** (sections `Abstract`), which is
independent of Carlitz modules, and **concrete leaves** about `σ = σ_Q` on `M(t)` and `M((t))`.

## Abstract core (`B` a field, `σ : B →+* B`)

* `tauHom σ α β`: the endomorphism of `B[X_v]` acting by `σ` on coefficients and by
  `X_v ↦ α_v X_v + β_v`.
* `aeval_tauHom`: if `σ_F (x_v) = α_v x_v + β_v` in an extension `F`, then evaluation at `x`
  intertwines `tauHom` with `σ_F`; so the ideal of relations is `tauHom`-stable.
* `exists_eigen_of_not_algebraicIndependent`: (minimal leading monomial) a dependent family
  has a nonzero relation `P` with `tauHom P = C z · P`.
* `eigen_shape`: (minimal total degree, Hasse derivatives) a nonconstant eigenpolynomial of
  minimal total degree is `Q(0) + ∑ e_{v,k} X_v^{p^k}` with `α_v^{p^k} σ(e_{v,k}) = z e_{v,k}`;
  comparing constant terms gives an inhomogeneous relation.
* `exists_relation_of_dependent`: the combination for variables `V0 ⊕ V1`, where the `V0`
  variables are homogeneous solutions (`β = 0`) whose multipliers satisfy the weights property.
* `peel_p_pow`: reduction of `∑ c_i b_i^{p^v} = σ g - A^{p^v} g` to `v = 0`.

## Concrete leaves

`frobQ`, `sigB`, `sigL` (`σ_Q` on `M`, `M(t)`, `M((t))`), `aRF`, `bRF`, `dRF`, and the leaves
`weights_rf` (`lem:weights`), `frob_fSeries` (eq. `sigmaf`), `fixed_frac` (`lem:fixed`),
`ratFunc_p_exp` (the `p`-expansion of `M(t)`), `no_fixed_relation` (minimal-support argument
and `lem:norat`), `logCoord_frob_multi` (eq. `ghost`), `ghost_no_identity_multi`
(`lem:ghost`(a)).
-/

namespace DenisAxSchanuel

namespace MRZ

open MvPolynomial
open scoped RatFunc

/-! ### Abstract difference algebra -/

section Abstract

variable {B : Type*} [Field B] {V : Type*}

/-- `τ`: `σ` on coefficients, `X_v ↦ α_v X_v + β_v`. -/
noncomputable def tauHom (σ : B →+* B) (α β : V → B) : MvPolynomial V B →+* MvPolynomial V B :=
  eval₂Hom (C.comp σ) (fun v => C (α v) * X v + C (β v))

theorem aeval_tauHom {F : Type*} [Field F] [Algebra B F] (σ : B →+* B) (σF : F →+* F)
    (hσF : ∀ b, σF (algebraMap B F b) = algebraMap B F (σ b)) (α β : V → B) (x : V → F)
    (hx : ∀ v, σF (x v) = algebraMap B F (α v) * x v + algebraMap B F (β v))
    (P : MvPolynomial V B) :
    aeval x (tauHom σ α β P) = σF (aeval x P) := by
  have h : ((aeval x : MvPolynomial V B →ₐ[B] F) : MvPolynomial V B →+* F).comp (tauHom σ α β) =
      σF.comp (aeval x : MvPolynomial V B →ₐ[B] F) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [tauHom, hσF]
    · intro v
      simp [tauHom, hx]
  exact DFunLike.congr_fun h P

open scoped MonomialOrder in
/-- `τ` on a monomial: degree and leading coefficient (any monomial order). -/
lemma mrz_tau_monomial (m : MonomialOrder V) (σ : B →+* B) (α β : V → B) (hα : ∀ v, α v ≠ 0)
    (d : V →₀ ℕ) (c : B) (hc : c ≠ 0) :
    m.degree (tauHom σ α β (monomial d c)) = d ∧
      m.leadingCoeff (tauHom σ α β (monomial d c)) = (d.prod fun v k => α v ^ k) * σ c := by
  classical
  set f : V → MvPolynomial V B := fun v => C (α v) * X v + C (β v) with hfdef
  have hf : ∀ v, m.degree (f v) = Finsupp.single v 1 ∧ m.leadingCoeff (f v) = α v := by
    intro v
    have hmon : C (α v) * X v = monomial (Finsupp.single v 1) (α v) := by
      rw [X, C_mul_monomial, mul_one]
    have hlt : m.degree (C (β v) : MvPolynomial V B) ≺[m]
        m.degree (C (α v) * X v : MvPolynomial V B) := by
      rw [hmon, m.degree_C, m.degree_monomial, if_neg (hα v), map_zero,
        MonomialOrder.toSyn_lt_iff_ne_zero, Ne, MonomialOrder.toSyn_eq_zero_iff]
      exact Finsupp.single_ne_zero.mpr one_ne_zero
    refine ⟨?_, ?_⟩
    · simp only [hfdef]
      rw [m.degree_add_of_lt hlt, hmon, m.degree_monomial, if_neg (hα v)]
    · simp only [hfdef]
      rw [m.leadingCoeff_add_of_lt hlt, hmon, m.leadingCoeff_monomial]
  have hf0 : ∀ v, f v ≠ 0 := fun v h => by
    have := (hf v).2; rw [h, m.leadingCoeff_zero] at this; exact hα v this.symm
  have htau : tauHom σ α β (monomial d c) = C (σ c) * ∏ v ∈ d.support, f v ^ d v := by
    simp [tauHom, eval₂_monomial, Finsupp.prod, hfdef]
  have hσc : (C (σ c) : MvPolynomial V B) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact (map_ne_zero σ).mpr hc
  have hprod0 : (∏ v ∈ d.support, f v ^ d v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hf0 v)
  rw [htau]
  refine ⟨?_, ?_⟩
  · rw [m.degree_mul hσc hprod0, m.degree_C, zero_add,
      m.degree_prod (fun v _ => pow_ne_zero _ (hf0 v))]
    simp_rw [m.degree_pow, (hf _).1]
    conv_rhs => rw [← Finsupp.sum_single d]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp
  · rw [m.leadingCoeff_mul, m.leadingCoeff_C, mul_comm, Finsupp.prod]
    congr 1
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, m.leadingCoeff_mul, ih,
        m.leadingCoeff_pow, (hf a).2]

open scoped MonomialOrder in
/-- `τ` preserves degree, and multiplies the leading coefficient by the weight. -/
lemma mrz_tau_degree (m : MonomialOrder V) (σ : B →+* B) (α β : V → B) (hα : ∀ v, α v ≠ 0) :
    ∀ G : MvPolynomial V B, G ≠ 0 → m.degree (tauHom σ α β G) = m.degree G ∧
      m.leadingCoeff (tauHom σ α β G) =
        ((m.degree G).prod fun v k => α v ^ k) * σ (m.leadingCoeff G) := by
  classical
  suffices h : ∀ a : m.syn, ∀ G : MvPolynomial V B, m.toSyn (m.degree G) = a → G ≠ 0 →
      m.degree (tauHom σ α β G) = m.degree G ∧
      m.leadingCoeff (tauHom σ α β G) =
        ((m.degree G).prod fun v k => α v ^ k) * σ (m.leadingCoeff G) from
    fun G hG => h _ G rfl hG
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro G hGa hG
  have hlc : m.leadingCoeff G ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hG
  have hmon := mrz_tau_monomial m σ α β hα (m.degree G) (m.leadingCoeff G) hlc
  have hsplit : G = m.leadingTerm G + (G - m.leadingTerm G) := by ring
  by_cases hR : G - m.leadingTerm G = 0
  · have hGt : G = m.leadingTerm G := by rw [sub_eq_zero] at hR; exact hR
    rw [show tauHom σ α β G = tauHom σ α β (monomial (m.degree G) (m.leadingCoeff G)) by
      rw [← MonomialOrder.leadingTerm, ← hGt]]
    exact hmon
  · have hd0 := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hR
    have hRlt := m.degree_sub_leadingTerm_lt_degree hd0
    obtain ⟨ihd, -⟩ := ih _ (hGa ▸ hRlt) _ rfl hR
    have hlt' : m.degree (tauHom σ α β (G - m.leadingTerm G)) ≺[m]
        m.degree (tauHom σ α β (m.leadingTerm G)) := by
      rw [ihd, MonomialOrder.leadingTerm, hmon.1]; exact hRlt
    rw [show tauHom σ α β G = tauHom σ α β (m.leadingTerm G) +
        tauHom σ α β (G - m.leadingTerm G) by rw [← map_add, ← hsplit]]
    rw [m.degree_add_of_lt hlt', m.leadingCoeff_add_of_lt hlt',
      MonomialOrder.leadingTerm]
    exact hmon

open scoped MonomialOrder in
/-- Minimal leading monomial (proof of `prop:zeroth`, first paragraph): a dependent family
satisfying first-order difference equations has a nonzero relation which is an eigenvector of
`tauHom`. -/
theorem exists_eigen_of_not_algebraicIndependent [Finite V] {F : Type*} [Field F] [Algebra B F]
    (σ : B →+* B) (σF : F →+* F) (hσF : ∀ b, σF (algebraMap B F b) = algebraMap B F (σ b))
    (α β : V → B) (hα : ∀ v, α v ≠ 0) (x : V → F)
    (hx : ∀ v, σF (x v) = algebraMap B F (α v) * x v + algebraMap B F (β v))
    (hdep : ¬ AlgebraicIndependent B x) :
    ∃ P : MvPolynomial V B, P ≠ 0 ∧ aeval x P = 0 ∧ ∃ z : B, z ≠ 0 ∧
      tauHom σ α β P = C z * P := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  letI : LinearOrder V := LinearOrder.lift' e e.injective
  haveI : WellFoundedGT V := Finite.to_wellFoundedGT
  let m : MonomialOrder V := MonomialOrder.lex
  have hS : ∃ P : MvPolynomial V B, P ≠ 0 ∧ aeval x P = 0 := by
    by_contra h
    push Not at h
    apply hdep
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    exact h P hP0 hP
  let s : Set m.syn := {a | ∃ P : MvPolynomial V B, P ≠ 0 ∧ aeval x P = 0 ∧
    m.toSyn (m.degree P) = a}
  obtain ⟨P0, hP00, hP0x⟩ := hS
  obtain ⟨a, ⟨P, hP, hPx, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := m.syn)).has_min s ⟨_, P0, hP00, hP0x, rfl⟩
  have hlc : m.leadingCoeff P ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hP
  obtain ⟨hdeg, hlcτ⟩ := mrz_tau_degree m σ α β hα P hP
  set w : B := (m.degree P).prod fun v k => α v ^ k with hw
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hα v)
  set z : B := w * σ (m.leadingCoeff P) / m.leadingCoeff P with hz
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hw0 ((map_ne_zero σ).mpr hlc)) hlc
  refine ⟨P, hP, hPx, z, hz0, ?_⟩
  by_contra hne
  set R := tauHom σ α β P - C z * P with hR
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hRx : aeval x R = 0 := by
    rw [hR, map_sub, map_mul, aeval_tauHom σ σF hσF α β x hx, hPx, map_zero, mul_zero,
      sub_zero]
  have hCz : (C z : MvPolynomial V B) * P ≠ 0 :=
    mul_ne_zero (by rwa [Ne, C_eq_zero]) hP
  have hdegz : m.degree (C z * P) = m.degree P := by
    rw [m.degree_mul (by rwa [Ne, C_eq_zero]) hP, m.degree_C, zero_add]
  have hlcz : m.leadingCoeff (C z * P) = m.leadingCoeff (tauHom σ α β P) := by
    rw [m.leadingCoeff_mul, m.leadingCoeff_C, hlcτ, hz]
    field_simp
  have hlt_eq : m.leadingTerm (tauHom σ α β P) = m.leadingTerm (C z * P) := by
    rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, hdeg, hdegz, hlcz]
  have hRlt : m.degree R ≺[m] m.degree P := by
    by_cases hd0 : m.degree P = 0
    · exfalso
      apply hR0
      have h1 := m.eq_C_of_degree_eq_zero (hdeg.trans hd0)
      have h2 := m.eq_C_of_degree_eq_zero (hdegz.trans hd0)
      rw [hR, h1, h2, hlcz, sub_self]
    · have hR' : R = (tauHom σ α β P - m.leadingTerm (tauHom σ α β P)) -
          (C z * P - m.leadingTerm (C z * P)) := by rw [hR, hlt_eq]; ring
      rw [hR']
      refine lt_of_le_of_lt m.degree_sub_le (max_lt ?_ ?_)
      · have := m.degree_sub_leadingTerm_lt_degree (f := tauHom σ α β P) (by rwa [hdeg])
        rwa [hdeg] at this
      · have := m.degree_sub_leadingTerm_lt_degree (f := C z * P) (by rwa [hdegz])
        rwa [hdegz] at this
  exact hmin _ ⟨R, hR0, hRx, rfl⟩ hRlt

/-! Hasse derivatives on `B[X_v]` (generalised from the private `hasseDMv` in
`Denis/Basic.lean`, `Fin n` replaced by a general index type). -/

/-- The Hasse derivative of order `j` in the variable `i`. -/
noncomputable def mrzHasse {R : Type*} [CommSemiring R] {V : Type*} (i : V) (j : ℕ)
    (G : MvPolynomial V R) : MvPolynomial V R :=
  ∑ γ ∈ G.support,
    if j ≤ γ i then
      MvPolynomial.monomial (γ - Finsupp.single i j) ((Nat.choose (γ i) j : R) * G.coeff γ)
    else 0

lemma mrzHasse_coeff {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    (G : MvPolynomial V R) (δ : V →₀ ℕ) :
    (mrzHasse i j G).coeff δ = (Nat.choose (δ i + j) j : R) * G.coeff (δ + Finsupp.single i j) := by
  rw [mrzHasse, MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ G.support,
      (if j ≤ γ i then
        MvPolynomial.monomial (γ - Finsupp.single i j) ((Nat.choose (γ i) j : R) * G.coeff γ)
       else 0).coeff δ =
      if γ = δ + Finsupp.single i j then
        (Nat.choose (δ i + j) j : R) * G.coeff (δ + Finsupp.single i j)
      else 0 := fun γ _ => by
    by_cases hle : j ≤ γ i <;> by_cases heq : γ = δ + Finsupp.single i j
    · subst heq
      rw [if_pos hle, if_pos rfl, MvPolynomial.coeff_monomial]
      have hsub : δ + Finsupp.single i j - Finsupp.single i j = δ := by
        ext k
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [if_pos hsub]
      have hδi : (δ + Finsupp.single i j) i = δ i + j := by simp
      rw [hδi]
    · rw [if_pos hle, MvPolynomial.coeff_monomial]
      have hne : γ - Finsupp.single i j ≠ δ := by
        intro h'
        apply heq
        ext k
        have hk := congr_arg (fun g : V →₀ ℕ => g k) h'
        by_cases hki : k = i
        · subst hki
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hk ⊢
          omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hki, add_zero, tsub_zero] at hk ⊢
          exact hk
      rw [if_neg hne, if_neg heq]
    · subst heq
      exact absurd (by simp) hle
    · rw [if_neg hle, if_neg heq]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : δ + Finsupp.single i j ∈ G.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

lemma mrzHasse_add {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    (G1 G2 : MvPolynomial V R) :
    mrzHasse i j (G1 + G2) = mrzHasse i j G1 + mrzHasse i j G2 := by
  ext δ
  simp [mrzHasse_coeff, mul_add]

lemma mrzHasse_C_mul {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    (r : R) (G : MvPolynomial V R) :
    mrzHasse i j (MvPolynomial.C r * G) = MvPolynomial.C r * mrzHasse i j G := by
  ext δ
  simp [mrzHasse_coeff, MvPolynomial.coeff_C_mul]
  ring

lemma mrzHasse_monomial {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (k : ℕ)
    (γ : V →₀ ℕ) (c : R) :
    mrzHasse i k (MvPolynomial.monomial γ c) =
      if k ≤ γ i then
        MvPolynomial.monomial (γ - Finsupp.single i k) ((Nat.choose (γ i) k : R) * c)
      else 0 := by
  classical
  by_cases hk : k ≤ γ i
  · rw [if_pos hk]
    ext δ
    rw [mrzHasse_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hδ : δ = γ - Finsupp.single i k
    · subst hδ
      have hsum : (γ - Finsupp.single i k) + Finsupp.single i k = γ := by
        ext j
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Nat.sub_add_cancel hk]
        · simp [Finsupp.single_apply, hji]
      rw [hsum, if_pos rfl]
      have hdi : (γ - Finsupp.single i k) i = γ i - k := by simp
      rw [hdi, Nat.sub_add_cancel hk]
      simp
    · rw [if_neg (Ne.symm hδ)]
      by_cases hγ : γ = δ + Finsupp.single i k
      · subst hγ
        have hδeq : (δ + Finsupp.single i k) - Finsupp.single i k = δ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Finsupp.single_apply, hji]
        exact False.elim (hδ hδeq.symm)
      · simp [hγ]
  · rw [if_neg hk]
    ext δ
    rw [mrzHasse_coeff, MvPolynomial.coeff_monomial]
    by_cases hγ : γ = δ + Finsupp.single i k
    · subst hγ
      have hle : k ≤ (δ + Finsupp.single i k) i := by simp
      exact absurd hle hk
    · simp [hγ]

lemma mrzHasse_monomial_mul {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    (γ δ : V →₀ ℕ) (c d : R) :
    mrzHasse i j (MvPolynomial.monomial γ c * MvPolynomial.monomial δ d) =
      ∑ k ∈ Finset.range (j + 1),
        mrzHasse i k (MvPolynomial.monomial γ c) *
          mrzHasse i (j - k) (MvPolynomial.monomial δ d) := by
  classical
  have hterm : ∀ k ∈ Finset.range (j + 1),
      mrzHasse i k (MvPolynomial.monomial γ c) *
        mrzHasse i (j - k) (MvPolynomial.monomial δ d) =
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d)) := by
    intro k hk
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mrzHasse_monomial, mrzHasse_monomial]
    by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
      have hsubadd : (γ - Finsupp.single i k) + (δ - Finsupp.single i (j - k)) =
          γ + δ - Finsupp.single i j := by
        ext x
        by_cases hxi : x = i
        · subst hxi
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_apply, hxi]
      rw [MvPolynomial.monomial_mul_monomial, hsubadd]
      congr 1
      push_cast
      ring
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      simp [Nat.choose_eq_zero_of_lt (by omega : δ i < j - k)]
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      simp [Nat.choose_eq_zero_of_lt (by omega : γ i < k)]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      simp
  have hmono : (∑ k ∈ Finset.range (j + 1),
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) =
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        (∑ k ∈ Finset.range (j + 1),
          ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
           (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) := by
    ext μ
    simp [MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, hmono]
  by_cases hj : j ≤ (γ + δ) i
  · rw [MvPolynomial.monomial_mul_monomial, mrzHasse_monomial, if_pos hj]
    congr 1
    have hsum : (∑ k ∈ Finset.range (j + 1),
          ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
           (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) =
        (((∑ k ∈ Finset.range (j + 1),
          (if k ≤ γ i then Nat.choose (γ i) k else 0) *
          (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0)) : ℕ) : R) * (c * d) := by
      push_cast
      rw [Finset.sum_mul]
    rw [hsum]
    have hnat : (∑ k ∈ Finset.range (j + 1),
        (if k ≤ γ i then Nat.choose (γ i) k else 0) *
        (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0)) =
        Nat.choose ((γ + δ) i) j := by
      have htermn : ∀ k ∈ Finset.range (j + 1),
          (if k ≤ γ i then Nat.choose (γ i) k else 0) *
          (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) =
          Nat.choose (γ i) k * Nat.choose (δ i) (j - k) := by
        intro k _
        by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
        · simp [h1, h2]
        · have hlt : δ i < j - k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt]
        · have hlt : γ i < k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt]
        · have hlt1 : γ i < k := by omega
          have hlt2 : δ i < j - k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      rw [Finset.sum_congr rfl htermn]
      have hv := Nat.add_choose_eq (γ i) (δ i) j
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
      simpa using hv.symm
    rw [hnat]
  · rw [MvPolynomial.monomial_mul_monomial, mrzHasse_monomial, if_neg hj]
    have hzero : ∀ k ∈ Finset.range (j + 1),
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d)) = 0 := by
      intro k hk
      have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
      · exfalso; apply hj
        rw [Finsupp.add_apply]
        omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_eq_zero hzero]
    simp

lemma mrzHasse_zero {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ) :
    mrzHasse i j (0 : MvPolynomial V R) = 0 := by
  ext δ
  simp [mrzHasse_coeff]

lemma mrzHasse_sum {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V R) :
    mrzHasse i j (∑ x ∈ s, f x) = ∑ x ∈ s, mrzHasse i j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mrzHasse_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mrzHasse_add, ih]

lemma mrzHasse_mul {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ)
    (G1 G2 : MvPolynomial V R) :
    mrzHasse i j (G1 * G2) =
      ∑ k ∈ Finset.range (j + 1), mrzHasse i k G1 * mrzHasse i (j - k) G2 := by
  classical
  have hstep1 : mrzHasse i j (G1 * G2) =
      ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
        mrzHasse i j (MvPolynomial.monomial γ (G1.coeff γ) *
          MvPolynomial.monomial δ (G2.coeff δ)) := by
    conv_lhs => rw [G1.as_sum, G2.as_sum]
    rw [Finset.sum_mul_sum, mrzHasse_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [mrzHasse_sum]
  rw [hstep1]
  have hswap : (∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
      ∑ k ∈ Finset.range (j + 1),
        mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
          mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
      ∑ k ∈ Finset.range (j + 1),
        (∑ γ ∈ G1.support, mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ))) *
        (∑ δ ∈ G2.support, mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) := by
    have hL1 : (∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
        ∑ k ∈ Finset.range (j + 1),
          mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
        ∑ γ ∈ G1.support, ∑ k ∈ Finset.range (j + 1), ∑ δ ∈ G2.support,
          mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      exact Finset.sum_comm
    have hL2 : (∑ γ ∈ G1.support, ∑ k ∈ Finset.range (j + 1), ∑ δ ∈ G2.support,
          mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
        ∑ k ∈ Finset.range (j + 1), ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
          mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) :=
      Finset.sum_comm
    have hR : (∑ k ∈ Finset.range (j + 1),
        (∑ γ ∈ G1.support, mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ))) *
        (∑ δ ∈ G2.support, mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)))) =
        ∑ k ∈ Finset.range (j + 1), ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
          mrzHasse i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            mrzHasse i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul_sum]
    exact hL1.trans (hL2.trans hR.symm)
  simp_rw [mrzHasse_monomial_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mrzHasse_sum, ← mrzHasse_sum, ← G1.as_sum, ← G2.as_sum]

lemma mrzHasse_zero_order {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V)
    (G : MvPolynomial V R) : mrzHasse i 0 G = G := by
  ext δ
  rw [mrzHasse_coeff]
  have h1 : (δ i + 0) = δ i := by omega
  rw [h1, Nat.choose_zero_right, Nat.cast_one, Finsupp.single_zero, add_zero, one_mul]

lemma mrzHasse_X {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i k : V) (j : ℕ) :
    mrzHasse i j (MvPolynomial.X k) =
      if j = 0 then MvPolynomial.X k
      else if j = 1 ∧ k = i then (1 : MvPolynomial V R)
      else 0 := by
  classical
  have hX : (MvPolynomial.X k : MvPolynomial V R) =
      MvPolynomial.monomial (Finsupp.single k 1) (1 : R) := by
    have h := MvPolynomial.X_pow_eq_monomial (R := R) (n := k) (e := 1)
    simpa using h
  rw [hX, mrzHasse_monomial]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · by_cases hji : j = 1 ∧ k = i
    · obtain ⟨rfl, rfl⟩ := hji
      simp [hj0]
    · rw [if_neg hj0, if_neg hji]
      by_cases hle : j ≤ (Finsupp.single k 1) i
      · -- impossible unless j=1,k=i or j=0
        exfalso
        by_cases hki : k = i
        · subst hki
          simp only [Finsupp.single_eq_same] at hle
          have hj1 : j = 1 := by omega
          exact hji ⟨hj1, rfl⟩
        · simp [Finsupp.single_apply, hki] at hle
          omega
      · simp [hle]

lemma mrzHasse_C {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V) (j : ℕ) (r : R) :
    mrzHasse i j (MvPolynomial.C r : MvPolynomial V R) =
      if j = 0 then MvPolynomial.C r else 0 := by
  have hC : (MvPolynomial.C r : MvPolynomial V R) =
      MvPolynomial.monomial (0 : V →₀ ℕ) r := by
    exact congrFun MvPolynomial.monomial_zero' r |>.symm
  rw [hC, mrzHasse_monomial]
  by_cases hj : j = 0
  · subst hj
    have hle : 0 ≤ (0 : V →₀ ℕ) i := by omega
    rw [if_pos hle, if_pos rfl]
    simp
  · rw [if_neg hj]
    have hnot : ¬ j ≤ (0 : V →₀ ℕ) i := by simp [hj]
    rw [if_neg hnot]

lemma mrzHasse_linearMap {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] (i : V)
    (α : V → R) (b : V → R) (σ : R →+* R) (G : MvPolynomial V R) :
    let L : MvPolynomial V R →+* MvPolynomial V R :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ)
        (fun k => MvPolynomial.C (α k) * MvPolynomial.X k + MvPolynomial.C (b k))
    ∀ j : ℕ, mrzHasse i j (L G) = MvPolynomial.C (α i ^ j) * L (mrzHasse i j G) := by
  classical
  let v : V → MvPolynomial V R :=
    fun k => MvPolynomial.C (α k) * MvPolynomial.X k + MvPolynomial.C (b k)
  let L : MvPolynomial V R →+* MvPolynomial V R :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) v
  have hLX : ∀ k, L (MvPolynomial.X k) = v k := fun k => by simp [L]
  have hLC : ∀ r, L (MvPolynomial.C r) = MvPolynomial.C (σ r) := fun r => by simp [L]
  have hv (k : V) : ∀ j, mrzHasse i j (v k) =
      MvPolynomial.C (α i ^ j) * L (mrzHasse i j (MvPolynomial.X k)) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [mrzHasse_zero_order, mrzHasse_zero_order, pow_zero, map_one, one_mul, hLX k]
    · by_cases hji : j = 1 ∧ k = i
      · obtain ⟨rfl, rfl⟩ := hji
        simp [v, mrzHasse_add, mrzHasse_C_mul, mrzHasse_C, mrzHasse_X, hLC, pow_one]
      · simp [v, mrzHasse_add, mrzHasse_C_mul, mrzHasse_C, mrzHasse_X, hj0, hji]
  change ∀ j, mrzHasse i j (L G) = MvPolynomial.C (α i ^ j) * L (mrzHasse i j G)
  induction G using MvPolynomial.induction_on with
  | C r =>
    intro j
    rw [hLC r, mrzHasse_C, mrzHasse_C]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, if_pos rfl]
      simp [hLC r]
    · rw [if_neg hj0, if_neg hj0, map_zero, mul_zero]
  | add G1 G2 ih1 ih2 =>
    intro j
    rw [map_add, mrzHasse_add, mrzHasse_add, map_add, mul_add, ih1 j, ih2 j]
  | mul_X G k ih =>
    intro j
    rw [map_mul, mrzHasse_mul]
    have hstep : ∀ l ∈ Finset.range (j + 1),
        mrzHasse i l (L G) * mrzHasse i (j - l) (L (MvPolynomial.X k)) =
        MvPolynomial.C (α i ^ j) * L (mrzHasse i l G * mrzHasse i (j - l) (MvPolynomial.X k)) := by
      intro l hl
      have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [ih l, hLX k, hv k (j - l), map_mul]
      have hCa : (MvPolynomial.C (α i ^ l) * MvPolynomial.C (α i ^ (j - l)) :
          MvPolynomial V R) = MvPolynomial.C (α i ^ j) := by
        rw [← map_mul (MvPolynomial.C : R →+* MvPolynomial V R),
          ← pow_add, Nat.add_sub_of_le hl_le]
      calc MvPolynomial.C (α i ^ l) * L (mrzHasse i l G) *
            (MvPolynomial.C (α i ^ (j - l)) * L (mrzHasse i (j - l) (MvPolynomial.X k)))
          = (MvPolynomial.C (α i ^ l) * MvPolynomial.C (α i ^ (j - l))) *
              (L (mrzHasse i l G) * L (mrzHasse i (j - l) (MvPolynomial.X k))) := by ring
        _ = MvPolynomial.C (α i ^ j) *
              (L (mrzHasse i l G) * L (mrzHasse i (j - l) (MvPolynomial.X k))) := by rw [hCa]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← map_sum]
    rw [← mrzHasse_mul]

lemma mrz_exists_mem_support_sum_eq_totalDegree {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ γ ∈ p.support, γ.sum (fun _ k => k) = p.totalDegree := by
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hp
    ext γ
    exact MvPolynomial.notMem_support_iff.mp (by rw [h]; simp)
  obtain ⟨γ, hγ, hsup⟩ := Finset.exists_mem_eq_sup p.support hne
    (fun m : σ →₀ ℕ => m.sum (fun _ k => k))
  refine ⟨γ, hγ, ?_⟩
  rw [MvPolynomial.totalDegree]
  exact hsup.symm

/-- If the interior binomial coefficients of `δ` vanish in characteristic `p`, then `δ` is a
power of `p` (generalised from `d4_pow_of_choose_zero` in `Denis/Basic.lean`). -/
lemma mrz_pow_of_choose_zero {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (δ : ℕ) (hδ_pos : 0 < δ)
    (hch_zero : ∀ j : ℕ, 0 < j → j < δ → (Nat.choose δ j : R) = 0) :
    ∃ v : ℕ, δ = p ^ v := by
  -- Use `Nat.Prime.dvd_choose_self` / factorization: if `δ` is not a power of `p`,
  -- write `δ = p^v * m` with `p ∤ m`, `m > 1`; then `p ∤ choose δ (p^v)` by Lucas.
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  refine ⟨δ.factorization p, ?_⟩
  by_contra hne
  let v := δ.factorization p
  have hdvd : p ^ v ∣ δ := Nat.ordProj_dvd δ p
  let m := δ / p ^ v
  have hδ_eq' : δ = p ^ v * m := (Nat.mul_div_cancel' hdvd).symm
  have hm_gt1 : 1 < m := by
    have hpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hδ_pos hdvd) (pow_pos hp_pos v)
    have hm_ne1 : m ≠ 1 := fun h1 => hne (by calc δ = p ^ v * m := hδ_eq'
      _ = p ^ v := by rw [h1, mul_one])
    omega
  have hpv_lt : p ^ v < δ := by
    calc p ^ v = p ^ v * 1 := (mul_one _).symm
      _ < p ^ v * m := Nat.mul_lt_mul_of_pos_left hm_gt1 (pow_pos hp_pos v)
      _ = δ := hδ_eq'.symm
  have hchoose0 : (Nat.choose δ (p ^ v) : R) = 0 :=
    hch_zero (p ^ v) (pow_pos hp_pos v) hpv_lt
  have hpdvd : p ∣ Nat.choose δ (p ^ v) :=
    (CharP.cast_eq_zero_iff R p _).mp hchoose0
  have hp_ndvd_m : ¬ p ∣ m := fun hpm => by
    have hord := Nat.ordCompl_dvd δ p
    exact Nat.not_dvd_ordCompl (Fact.out : Nat.Prime p) hδ_pos.ne' hpm
  -- Lucas: `choose (p^v * m) (p^v) ≡ m (mod p)`.
  have hlucas : ¬ p ∣ Nat.choose (p ^ v * m) (p ^ v) := by
    have hcoef : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ v * m)).coeff (p ^ v) =
        (Nat.choose (p ^ v * m) (p ^ v) : ZMod p) :=
      Polynomial.coeff_X_add_one_pow (ZMod p) (p ^ v * m) (p ^ v)
    have h1 : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ v * m)).coeff (p ^ v) =
        (m : ZMod p) := by
      rw [pow_mul, add_pow_char_pow, one_pow]
      have hsum : ((Polynomial.X ^ p ^ v + 1 : Polynomial (ZMod p)) ^ m) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : Polynomial (ZMod p)) *
            Polynomial.X ^ (p ^ v * k) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, ← pow_mul]; ring
      rw [hsum]
      have hcoeffsum : ((∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : Polynomial (ZMod p)) * Polynomial.X ^ (p ^ v * k)).coeff (p ^ v)) =
          ∑ k ∈ Finset.range (m + 1),
            (((Nat.choose m k : Polynomial (ZMod p)) * Polynomial.X ^ (p ^ v * k)).coeff (p ^ v)) := by
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [hcoeffsum, Finset.sum_eq_single 1]
      · simp [Polynomial.coeff_X_pow]
      · intro k _ hk
        simp [Polynomial.coeff_X_pow, show p ^ v ≠ p ^ v * k from fun heq =>
          hk (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos v) (by linarith))]
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    intro hdvd2
    have hzm2 : (Nat.choose (p ^ v * m) (p ^ v) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
    have hm0 : (m : ZMod p) = 0 := h1.symm.trans (hcoef.trans hzm2)
    exact (ZMod.natCast_eq_zero_iff m p).not.mpr hp_ndvd_m hm0
  exact hlucas (by rwa [hδ_eq'] at hpdvd)

/-- Shape of a nonconstant eigenpolynomial of minimal total degree (Hasse derivatives and
`d4_pow_of_choose_zero`), followed by comparison of constant terms. -/
theorem eigen_shape [Fintype V] (p : ℕ) [Fact p.Prime] [CharP B p] (σ : B →+* B)
    (α β : V → B) (hα : ∀ v, α v ≠ 0) (Q : MvPolynomial V B) (hQ : 0 < Q.totalDegree) (z : B)
    (hQz : tauHom σ α β Q = C z * Q)
    (hmin : ∀ (Q' : MvPolynomial V B) (z' : B), 0 < Q'.totalDegree →
      tauHom σ α β Q' = C z' * Q' → Q.totalDegree ≤ Q'.totalDegree) :
    ∃ (D : ℕ) (e : V × ℕ → B),
      (∃ y ∈ (Finset.univ : Finset V) ×ˢ Finset.range D, e y ≠ 0) ∧
      (∀ y, α y.1 ^ (p ^ y.2) * σ (e y) = z * e y) ∧
      ∑ y ∈ (Finset.univ : Finset V) ×ˢ Finset.range D, σ (e y) * β y.1 ^ (p ^ y.2) =
        σ (-Q.coeff 0) - z * (-Q.coeff 0) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hτhasse : ∀ (i : V) (j : ℕ) (G : MvPolynomial V B),
      mrzHasse i j (tauHom σ α β G) = C (α i ^ j) * tauHom σ α β (mrzHasse i j G) :=
    fun i j G => mrzHasse_linearMap i α β σ G j
  have hQne : Q ≠ 0 := by rintro rfl; simp at hQ
  have hDeq : ∀ i j, C (α i ^ j) * tauHom σ α β (mrzHasse i j Q) = C z * mrzHasse i j Q :=
    fun i j => by rw [← hτhasse, hQz, mrzHasse_C_mul]
  have hdeg_lt : ∀ i j, 0 < j → mrzHasse i j Q ≠ 0 →
      (mrzHasse i j Q).totalDegree < Q.totalDegree := fun i j hj h0 => by
    obtain ⟨δ, hδ, hδd⟩ := mrz_exists_mem_support_sum_eq_totalDegree h0
    rw [← hδd]
    have hQ_c_ne : Q.coeff (δ + Finsupp.single i j) ≠ 0 := by
      have hne := MvPolynomial.mem_support_iff.mp hδ
      rw [mrzHasse_coeff] at hne
      exact right_ne_zero_of_mul hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQ_c_ne)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by simp)] at hle
    omega
  have hconst : ∀ i j, 0 < j → mrzHasse i j Q = C ((mrzHasse i j Q).coeff 0) := fun i j hj => by
    apply totalDegree_eq_zero_iff_eq_C.mp
    by_contra hpos
    have hD0 : mrzHasse i j Q ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
    have heig : tauHom σ α β (mrzHasse i j Q) = C (z / α i ^ j) * mrzHasse i j Q := by
      have h1 := congr_arg (fun H => C (α i ^ j)⁻¹ * H) (hDeq i j)
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (hα i)), map_one,
        one_mul] at h1
      rw [h1, div_eq_inv_mul]
    exact absurd (hmin _ _ (Nat.pos_of_ne_zero hpos) heig) (not_le.mpr (hdeg_lt i j hj hD0))
  have hc0 : ∀ i n, (mrzHasse i n Q).coeff 0 = Q.coeff (Finsupp.single i n) := fun i n => by
    rw [mrzHasse_coeff]; simp
  -- every nonconstant monomial of `Q` is a pure power
  have hsingle : ∀ γ, Q.coeff γ ≠ 0 → γ ≠ 0 → ∃ i, 0 < γ i ∧ γ = Finsupp.single i (γ i) := by
    intro γ hQγ hγ0
    obtain ⟨i, hi⟩ : ∃ i, 0 < γ i := by
      by_contra hnone; push Not at hnone
      exact hγ0 (Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hnone k))
    refine ⟨i, hi, ?_⟩
    have hδ_supp : γ - Finsupp.single i (γ i) ∈ (mrzHasse i (γ i) Q).support := by
      rw [MvPolynomial.mem_support_iff, mrzHasse_coeff]
      have hadd : (γ - Finsupp.single i (γ i)) + Finsupp.single i (γ i) = γ := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [Finsupp.single_apply, Ne.symm hki]
      rw [hadd, show (γ - Finsupp.single i (γ i)) i = 0 by simp, zero_add,
        Nat.choose_self, Nat.cast_one, one_mul]
      exact hQγ
    have hδ_eq0 : γ - Finsupp.single i (γ i) = 0 := by
      rw [hconst i (γ i) hi] at hδ_supp
      have hmem := MvPolynomial.mem_support_iff.mp hδ_supp
      by_contra hne0
      apply hmem
      rw [MvPolynomial.coeff_C]
      simp [Ne.symm hne0]
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · have hk := congr_arg (fun g : V →₀ ℕ => g k) hδ_eq0
      simpa [Finsupp.single_apply, Ne.symm hki] using hk
  -- the exponents are powers of `p`
  have hpow : ∀ i n, 0 < n → Q.coeff (Finsupp.single i n) ≠ 0 → ∃ k, n = p ^ k := by
    intro i n hn hne
    refine mrz_pow_of_choose_zero (R := B) p n hn fun j hj hlt => ?_
    have hQδ := congr_arg (fun G => G.coeff (Finsupp.single i (n - j))) (hconst i j hj)
    rw [mrzHasse_coeff, show Finsupp.single i (n - j) + Finsupp.single i j =
        Finsupp.single i n by rw [← Finsupp.single_add, Nat.sub_add_cancel hlt.le]] at hQδ
    have hne0 : Finsupp.single i (n - j) ≠ 0 := fun heq => by
      have := congr_arg (fun g : V →₀ ℕ => g i) heq; simp at this; omega
    rw [MvPolynomial.coeff_C, if_neg hne0.symm] at hQδ
    rw [show (Finsupp.single i (n - j)) i + j = n by simp; omega] at hQδ
    exact (mul_eq_zero.mp hQδ).resolve_right hne
  set D := Q.totalDegree + 1 with hD
  set S : Finset (V × ℕ) := (Finset.univ : Finset V) ×ˢ Finset.range D with hS
  set e : V × ℕ → B := fun y => Q.coeff (Finsupp.single y.1 (p ^ y.2)) with he
  have hppos : ∀ k, p ^ k ≠ 0 := fun k => pow_ne_zero _ (by omega)
  have hsingle_inj : ∀ (y : V × ℕ) (i : V) (k : ℕ),
      Finsupp.single y.1 (p ^ y.2) = Finsupp.single i (p ^ k) ↔ y = (i, k) := by
    rintro ⟨i', k'⟩ i k
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      rcases (Finsupp.single_eq_single_iff _ _ _ _).mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨h1, Nat.pow_right_injective hp2 h2⟩
      · exact absurd h1 (hppos k')
    · rintro ⟨rfl, rfl⟩; rfl
  -- the nonconstant monomials of `Q` are among the `X_i^{p^k}`, `k < D`
  have hmono : ∀ γ, Q.coeff γ ≠ 0 → γ ≠ 0 → ∃ y ∈ S, γ = Finsupp.single y.1 (p ^ y.2) := by
    intro γ hQγ hγ0
    obtain ⟨i, hi, hγ⟩ := hsingle γ hQγ hγ0
    obtain ⟨k, hk⟩ := hpow i (γ i) hi (by rw [← hγ]; exact hQγ)
    refine ⟨(i, k), ?_, by rw [hγ, ← hk]⟩
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQγ)
    rw [hγ, Finsupp.sum_single_index rfl, hk] at hle
    have : k < p ^ k := Nat.lt_pow_self (by omega)
    simp only [hS, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    omega
  have hshape : Q = C (Q.coeff 0) + ∑ y ∈ S, monomial (Finsupp.single y.1 (p ^ y.2)) (e y) := by
    ext1 γ
    rw [MvPolynomial.coeff_add, coeff_C, coeff_sum]
    simp_rw [coeff_monomial]
    by_cases hγ0 : γ = 0
    · subst hγ0
      rw [if_pos rfl, Finset.sum_eq_zero, add_zero]
      intro y _
      rw [if_neg]
      intro h
      have := congr_arg (fun g : V →₀ ℕ => g y.1) h
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
      exact hppos _ this
    · rw [if_neg (Ne.symm hγ0), zero_add]
      by_cases hQγ : Q.coeff γ = 0
      · rw [hQγ, Finset.sum_eq_zero]
        intro y _
        split_ifs with h
        · rw [he]; simp only; rw [h, hQγ]
        · rfl
      · obtain ⟨⟨i, k⟩, hy, rfl⟩ := hmono γ hQγ hγ0
        simp_rw [hsingle_inj]
        rw [Finset.sum_ite_eq' S (i, k), if_pos hy]
  -- nonvanishing
  have hne : ∃ y ∈ S, e y ≠ 0 := by
    obtain ⟨γ, hγ, hγd⟩ := mrz_exists_mem_support_sum_eq_totalDegree hQne
    have hγ0 : γ ≠ 0 := by
      rintro rfl; simp at hγd; omega
    obtain ⟨y, hy, rfl⟩ := hmono γ (mem_support_iff.mp hγ) hγ0
    exact ⟨y, hy, mem_support_iff.mp hγ⟩
  -- eigen-conditions from the Hasse derivatives of order `p^k`
  have heig : ∀ y, α y.1 ^ (p ^ y.2) * σ (e y) = z * e y := by
    rintro ⟨i, k⟩
    have h := hDeq i (p ^ k)
    rw [hconst i (p ^ k) (Nat.pos_of_ne_zero (hppos k)), hc0] at h
    simp only [tauHom, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply,
      ← map_mul] at h
    exact C_injective _ _ h
  -- constant terms
  have hcc : ∀ G : MvPolynomial V B, constantCoeff (tauHom σ α β G) = eval₂ σ β G := by
    intro G
    have h : (constantCoeff : MvPolynomial V B →+* B).comp (tauHom σ α β) = eval₂Hom σ β := by
      apply MvPolynomial.ringHom_ext
      · intro b; simp [tauHom]
      · intro v; simp [tauHom]
    exact DFunLike.congr_fun h G
  have h0 := congr_arg constantCoeff hQz
  rw [hcc, map_mul, constantCoeff_C] at h0
  conv_lhs at h0 => rw [hshape]
  rw [eval₂_add, eval₂_C, ← coe_eval₂Hom, map_sum] at h0
  have hps : ∀ x : V × ℕ, (Finsupp.single x.1 (p ^ x.2)).prod (fun n e => β n ^ e) =
      β x.1 ^ p ^ x.2 := fun x => Finsupp.prod_single_index (pow_zero _)
  simp only [coe_eval₂Hom, eval₂_monomial, hps] at h0
  refine ⟨D, e, hne, heig, ?_⟩
  simp only [constantCoeff_eq] at h0
  rw [map_neg]
  linear_combination h0

/-- The outer action on `B[X_{V1}][X_{V0}]`: `tauHom` on coefficients, `X_v ↦ α0_v X_v`. -/
noncomputable def mrzOuter {V0 V1 : Type*} (σ : B →+* B) (α0 : V0 → B) (α1 β1 : V1 → B) :
    MvPolynomial V0 (MvPolynomial V1 B) →+* MvPolynomial V0 (MvPolynomial V1 B) :=
  eval₂Hom (C.comp (tauHom σ α1 β1)) (fun v => C (C (α0 v)) * X v)

lemma mrzOuter_monomial {V0 V1 : Type*} (σ : B →+* B) (α0 : V0 → B) (α1 β1 : V1 → B)
    (γ : V0 →₀ ℕ) (c : MvPolynomial V1 B) :
    mrzOuter σ α0 α1 β1 (monomial γ c) =
      monomial γ (C (γ.prod fun v k => α0 v ^ k) * tauHom σ α1 β1 c) := by
  classical
  rw [mrzOuter, coe_eval₂Hom, eval₂_monomial, monomial_eq, Finsupp.prod, Finsupp.prod,
    Finsupp.prod]
  simp only [RingHom.coe_comp, Function.comp_apply, mul_pow, Finset.prod_mul_distrib, map_prod,
    map_pow, map_mul]
  ring

lemma mrzOuter_coeff {V0 V1 : Type*} (σ : B →+* B) (α0 : V0 → B) (α1 β1 : V1 → B)
    (G : MvPolynomial V0 (MvPolynomial V1 B)) (γ : V0 →₀ ℕ) :
    (mrzOuter σ α0 α1 β1 G).coeff γ =
      C (γ.prod fun v k => α0 v ^ k) * tauHom σ α1 β1 (G.coeff γ) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum]
  simp_rw [mrzOuter_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero, mul_zero]

lemma mrz_sumAlgEquiv_tauHom {V0 V1 : Type*} (σ : B →+* B) (α0 : V0 → B) (α1 β1 : V1 → B)
    (P : MvPolynomial (V0 ⊕ V1) B) :
    sumAlgEquiv B V0 V1 (tauHom σ (Sum.elim α0 α1) (Sum.elim 0 β1) P) =
      mrzOuter σ α0 α1 β1 (sumAlgEquiv B V0 V1 P) := by
  have h : ((sumAlgEquiv B V0 V1 : _ ≃ₐ[B] _) : MvPolynomial (V0 ⊕ V1) B →+* _).comp
      (tauHom σ (Sum.elim α0 α1) (Sum.elim 0 β1)) =
      (mrzOuter σ α0 α1 β1).comp
        ((sumAlgEquiv B V0 V1 : _ ≃ₐ[B] _) : MvPolynomial (V0 ⊕ V1) B →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [tauHom, mrzOuter, sumAlgEquiv_C_inl]
    · rintro (v | v)
      · simp [tauHom, mrzOuter, sumAlgEquiv_C_inl, sumAlgEquiv_X_inl]
      · simp [tauHom, mrzOuter, sumAlgEquiv_C_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun h P

/-- Splitting off the homogeneous variables (proof of `prop:zeroth`, second paragraph): write
`P = ∑_γ X_{V0}^γ P_γ` with `P_γ ∈ B[X_{V1}]`; each `P_γ` is a `tauHom`-eigenvector, and if all of
them were constants the weights property would force `P` to be a monomial in the `X_{V0}`,
which does not vanish at `ω`. -/
theorem exists_V1_eigen {V0 V1 : Type*} [Fintype V0] [Fintype V1]
    {F : Type*} [Field F] [Algebra B F] (σ : B →+* B)
    (α0 : V0 → B) (α1 β1 : V1 → B) (hα0 : ∀ v, α0 v ≠ 0)
    (hw : ∀ (γ δ : V0 →₀ ℕ) (h : B), h ≠ 0 →
      (γ.prod fun v k => α0 v ^ k) * σ h = (δ.prod fun v k => α0 v ^ k) * h → γ = δ)
    (ω : V0 → F) (hω0 : ∀ v, ω v ≠ 0) (y : V1 → F)
    (P : MvPolynomial (V0 ⊕ V1) B) (hP : P ≠ 0) (hPx : aeval (Sum.elim ω y) P = 0) (z : B)
    (hPz : tauHom σ (Sum.elim α0 α1) (Sum.elim 0 β1) P = C z * P) :
    ∃ (Q : MvPolynomial V1 B) (z' : B), 0 < Q.totalDegree ∧ tauHom σ α1 β1 Q = C z' * Q := by
  classical
  set Φ := sumAlgEquiv B V0 V1 with hΦ
  set G := Φ P with hG
  have hG0 : G ≠ 0 := by
    rw [hG, Ne, map_eq_zero_iff Φ Φ.injective]; exact hP
  have hGz : mrzOuter σ α0 α1 β1 G = C (C z) * G := by
    rw [hG, ← mrz_sumAlgEquiv_tauHom, hPz, map_mul, sumAlgEquiv_C_inl]
  set w : (V0 →₀ ℕ) → B := fun γ => γ.prod fun v k => α0 v ^ k with hwdef
  have hw0 : ∀ γ, w γ ≠ 0 := fun γ =>
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hα0 v)
  have hcoef : ∀ γ, C (w γ) * tauHom σ α1 β1 (G.coeff γ) = C z * G.coeff γ := fun γ => by
    have := congr_arg (fun H => H.coeff γ) hGz
    rw [mrzOuter_coeff, coeff_C_mul] at this
    exact this
  by_cases hex : ∃ γ, 0 < (G.coeff γ).totalDegree
  · obtain ⟨γ, hγ⟩ := hex
    refine ⟨G.coeff γ, z / w γ, hγ, ?_⟩
    have h1 := congr_arg (fun H => C (w γ)⁻¹ * H) (hcoef γ)
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hw0 γ), map_one, one_mul] at h1
    rw [h1, div_eq_inv_mul]
  · exfalso
    push Not at hex
    have hconst : ∀ γ, G.coeff γ = C ((G.coeff γ).coeff 0) := fun γ =>
      totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hex γ))
    set c : (V0 →₀ ℕ) → B := fun γ => (G.coeff γ).coeff 0 with hc
    have hceq : ∀ γ, w γ * σ (c γ) = z * c γ := fun γ => by
      have := hcoef γ
      rw [hconst γ] at this
      simp only [tauHom, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply,
        ← map_mul] at this
      exact C_injective _ _ this
    have hcne : ∀ γ ∈ G.support, c γ ≠ 0 := fun γ hγ h0 => by
      have := mem_support_iff.mp hγ
      rw [hconst γ] at this
      exact this (by rw [show (G.coeff γ).coeff 0 = c γ from rfl, h0, map_zero])
    obtain ⟨γ0, hγ0'⟩ := ne_zero_iff.mp hG0
    have hγ0 : γ0 ∈ G.support := mem_support_iff.mpr hγ0'
    have hsupp : ∀ δ ∈ G.support, δ = γ0 := fun δ hδ => by
      refine (hw γ0 δ (c γ0 / c δ) (div_ne_zero (hcne γ0 hγ0) (hcne δ hδ)) ?_).symm
      have hσδ : σ (c δ) ≠ 0 := (map_ne_zero σ).mpr (hcne δ hδ)
      rw [map_div₀, mul_div_assoc', mul_div_assoc', div_eq_div_iff hσδ (hcne δ hδ)]
      linear_combination c δ * hceq γ0 - c γ0 * hceq δ
    have hGmon : G = monomial γ0 (C (c γ0)) := by
      ext1 δ
      rw [coeff_monomial]
      split_ifs with h
      · subst h; exact hconst γ0
      · by_contra hne
        exact (Ne.symm h) (hsupp δ (mem_support_iff.mpr hne))
    have hPmon : P = C (c γ0) * ∏ v ∈ γ0.support, X (Sum.inl v) ^ γ0 v := by
      apply Φ.injective
      rw [← hG, hGmon, map_mul, map_prod, sumAlgEquiv_C_inl, monomial_eq, Finsupp.prod]
      simp only [map_pow, hΦ, sumAlgEquiv_X_inl]
    rw [hPmon] at hPx
    simp only [map_mul, aeval_C, map_prod, map_pow, aeval_X, Sum.elim_inl] at hPx
    rcases mul_eq_zero.mp hPx with h | h
    · exact hcne γ0 hγ0 ((map_eq_zero_iff _ (algebraMap B F).injective).mp h)
    · exact (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hω0 v)) h

/-- The combination used for `prop:zeroth` and `lem:ghost`(b): variables `V0` are homogeneous
solutions (`σ ω_v = α0_v ω_v`, `ω_v ≠ 0`) whose multipliers have the weights property, variables
`V1` satisfy `σ y_v = α1_v y_v + β1_v`. A dependence yields an inhomogeneous relation among the
`β1`. -/
theorem exists_relation_of_dependent {V0 V1 : Type*} [Fintype V0] [Fintype V1]
    (p : ℕ) [Fact p.Prime] [CharP B p]
    {F : Type*} [Field F] [Algebra B F] (σ : B →+* B) (σF : F →+* F)
    (hσF : ∀ b, σF (algebraMap B F b) = algebraMap B F (σ b))
    (α0 : V0 → B) (α1 β1 : V1 → B) (hα0 : ∀ v, α0 v ≠ 0) (hα1 : ∀ v, α1 v ≠ 0)
    (hw : ∀ (γ δ : V0 →₀ ℕ) (h : B), h ≠ 0 →
      (γ.prod fun v k => α0 v ^ k) * σ h = (δ.prod fun v k => α0 v ^ k) * h → γ = δ)
    (ω : V0 → F) (hω0 : ∀ v, ω v ≠ 0) (hω : ∀ v, σF (ω v) = algebraMap B F (α0 v) * ω v)
    (y : V1 → F) (hy : ∀ v, σF (y v) = algebraMap B F (α1 v) * y v + algebraMap B F (β1 v))
    (hdep : ¬ AlgebraicIndependent B (Sum.elim ω y)) :
    ∃ (D : ℕ) (e : V1 × ℕ → B) (z g : B),
      (∃ x ∈ (Finset.univ : Finset V1) ×ˢ Finset.range D, e x ≠ 0) ∧
      (∀ x, α1 x.1 ^ (p ^ x.2) * σ (e x) = z * e x) ∧
      ∑ x ∈ (Finset.univ : Finset V1) ×ˢ Finset.range D, σ (e x) * β1 x.1 ^ (p ^ x.2) =
        σ g - z * g := by
  classical
  have hx : ∀ v, σF (Sum.elim ω y v) = algebraMap B F (Sum.elim α0 α1 v) * Sum.elim ω y v +
      algebraMap B F (Sum.elim (0 : V0 → B) β1 v) := by
    rintro (v | v)
    · simp [hω]
    · simp [hy]
  obtain ⟨P, hP, hPx, z0, -, hPz⟩ := exists_eigen_of_not_algebraicIndependent σ σF hσF
    (Sum.elim α0 α1) (Sum.elim 0 β1) (by rintro (v | v) <;> simp [hα0, hα1]) _ hx hdep
  obtain ⟨Q0, z1, hQ0, hQ0z⟩ := exists_V1_eigen σ α0 α1 β1 hα0 hw ω hω0 y P hP hPx z0 hPz
  -- A nonconstant eigenpolynomial of minimal total degree.
  have hex : ∃ d, ∃ (Q : MvPolynomial V1 B) (z' : B), 0 < Q.totalDegree ∧
      tauHom σ α1 β1 Q = C z' * Q ∧ Q.totalDegree = d := ⟨_, Q0, z1, hQ0, hQ0z, rfl⟩
  obtain ⟨Q, z', hQ, hQz, hQd⟩ := Nat.find_spec hex
  have hmin : ∀ (Q' : MvPolynomial V1 B) (z'' : B), 0 < Q'.totalDegree →
      tauHom σ α1 β1 Q' = C z'' * Q' → Q.totalDegree ≤ Q'.totalDegree := by
    intro Q' z'' hQ' hQ'z
    rw [hQd]
    exact Nat.find_min' hex ⟨Q', z'', hQ', hQ'z, rfl⟩
  obtain ⟨D, e, hne, heig, hsum⟩ := eigen_shape p σ α1 β1 hα1 Q hQ z' hQz hmin
  exact ⟨D, e, z', -Q.coeff 0, hne, heig, hsum⟩

/-- `p`-power peeling (proof of `prop:zeroth`, reduction to `v = 0`). `B` has a `p`-basis
`1, t, …, t^{p-1}` over `B^p` and `σ t = t`. -/
theorem peel_p_pow (p : ℕ) [Fact p.Prime] [CharP B p] (σ : B →+* B) (t : B) (ht : σ t = t)
    (hexp : ∀ x : B, ∃ xl : Fin p → B, x = ∑ l : Fin p, t ^ (l : ℕ) * xl l ^ p)
    (huniq : ∀ xl yl : Fin p → B,
      ∑ l : Fin p, t ^ (l : ℕ) * xl l ^ p = ∑ l : Fin p, t ^ (l : ℕ) * yl l ^ p → xl = yl)
    {ι : Type*} [Fintype ι] (b : ι → B) (A : B) (v : ℕ) (c : ι → B) (hc : ∃ i, c i ≠ 0)
    (hfix : ∀ i, σ (c i) = c i) (g : B)
    (h : ∑ i, c i * b i ^ (p ^ v) = σ g - A ^ (p ^ v) * g) :
    ∃ c' : ι → B, (∃ i, c' i ≠ 0) ∧ (∀ i, σ (c' i) = c' i) ∧
      ∃ g' : B, ∑ i, c' i * b i = σ g' - A * g' := by
  classical
  induction v generalizing c g with
  | zero => exact ⟨c, hc, hfix, g, by simpa using h⟩
  | succ v ih =>
    choose cl hcl using fun i => hexp (c i)
    obtain ⟨gl, hgl⟩ := hexp g
    have hσsum : ∀ xl : Fin p → B, σ (∑ l : Fin p, t ^ (l : ℕ) * xl l ^ p) =
        ∑ l : Fin p, t ^ (l : ℕ) * (σ (xl l)) ^ p := fun xl => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, map_pow, ht]
    -- Componentwise identity.
    have hL : ∑ i, c i * b i ^ (p ^ (v + 1)) =
        ∑ l : Fin p, t ^ (l : ℕ) * (∑ i, cl i l * b i ^ (p ^ v)) ^ p := by
      have : ∀ i, c i * b i ^ (p ^ (v + 1)) =
          ∑ l : Fin p, t ^ (l : ℕ) * (cl i l * b i ^ (p ^ v)) ^ p := fun i => by
        conv_lhs => rw [hcl i]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pow_succ, pow_mul, mul_pow]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, sum_pow_char]
    have hR : σ g - A ^ (p ^ (v + 1)) * g =
        ∑ l : Fin p, t ^ (l : ℕ) * (σ (gl l) - A ^ (p ^ v) * gl l) ^ p := by
      conv_lhs => rw [hgl, hσsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [sub_pow_char, mul_pow, ← pow_mul, ← pow_succ]; ring
    have hcomp := huniq _ _ (hL.symm.trans (h.trans hR))
    have hfixl : ∀ i l, σ (cl i l) = cl i l := fun i l => by
      have := huniq (fun l => σ (cl i l)) (cl i) (by rw [← hσsum, ← hcl i, hfix i])
      exact congr_fun this l
    obtain ⟨i0, hi0⟩ := hc
    obtain ⟨l0, hl0⟩ : ∃ l, cl i0 l ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hi0
      rw [hcl i0]
      simp [hall, zero_pow (Fact.out : p.Prime).ne_zero]
    exact ih (fun i => cl i l0) ⟨i0, hl0⟩ (fun i => hfixl i l0) (gl l0) (congr_fun hcomp l0)

end Abstract


/-! ### Concrete objects: `σ_Q` on `M`, `M(t)`, `M((t))` -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

omit [CinfField Fq M] in
lemma charP_M : CharP M (ringChar Fq) := by
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  exact (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) M) (ringChar Fq)).mp hch

variable (Fq M) in
/-- `σ_Q : x ↦ x^{q^s}` on `M`. -/
noncomputable def frobQ (s : ℕ) : M →+* M where
  toFun x := x ^ (Fintype.card Fq ^ s)
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  map_add' a b := by
    have : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    haveI := charP_M (Fq := Fq) (M := M)
    change (a + b) ^ (Fintype.card Fq ^ s) = a ^ (Fintype.card Fq ^ s) + b ^ (Fintype.card Fq ^ s)
    rw [hk, ← pow_mul, add_pow_char_pow]

lemma frobQ_apply (s : ℕ) (x : M) : frobQ Fq M s x = x ^ (Fintype.card Fq ^ s) := rfl

lemma frobQ_bijective (s : ℕ) : Function.Bijective (frobQ Fq M s) := by
  refine ⟨(frobQ Fq M s).injective, fun y => ?_⟩
  haveI : IsAlgClosed M := CinfField.algClosed (Fq := Fq)
  have hdeg : (Polynomial.X ^ (Fintype.card Fq ^ s) - Polynomial.C y).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (pow_pos Fintype.card_pos s)]
    exact_mod_cast pow_ne_zero _ Fintype.card_ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨x, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
  exact hx

variable (Fq M) in
/-- `σ_Q` on `M(t)` (coefficientwise). -/
noncomputable def sigB (s : ℕ) : RatFunc M →+* RatFunc M :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (frobQ Fq M s))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (frobQ Fq M s).injective))

variable (Fq M) in
/-- `σ_Q` on `M((t))` (coefficientwise). -/
noncomputable def sigL (s : ℕ) : LaurentSeries M →+* LaurentSeries M :=
  D6a.frobRH (frobQ Fq M s)

lemma sigL_algebraMap (s : ℕ) (r : RatFunc M) :
    sigL Fq M s (algebraMap (RatFunc M) (LaurentSeries M) r) =
      algebraMap (RatFunc M) (LaurentSeries M) (sigB Fq M s r) :=
  (D6a.algebraMap_sigT (frobQ Fq M s) (frobQ Fq M s).injective r).symm

lemma sigL_ofPowerSeries (s : ℕ) (f : PowerSeries M) :
    sigL Fq M s (HahnSeries.ofPowerSeries ℤ M f) =
      HahnSeries.ofPowerSeries ℤ M (coeffPow (Fintype.card Fq ^ s) f) := by
  rw [sigL, D6a.frobRH_ofPS]
  congr 1
  ext n
  simp [coeffPow, frobQ_apply]

lemma sigB_algebraMap_poly (s : ℕ) (P : Polynomial M) :
    sigB Fq M s (algebraMap (Polynomial M) (RatFunc M) P) =
      algebraMap (Polynomial M) (RatFunc M) (P.map (frobQ Fq M s)) := by
  have := D6a.sigT_div (frobQ Fq M s) (frobQ Fq M s).injective P 1
  simp only [map_one, div_one, Polynomial.map_one] at this
  exact this

variable (Fq M) in
/-- `a_r(t) = ∏_{j < m} (t - θ^{q_r^j})` in `M(t)`. -/
noncomputable def aRF (r m : ℕ) : RatFunc M :=
  algebraMap (Polynomial M) (RatFunc M) (aPoly (Fq := Fq) (K := M) r m)

variable (Fq) in
/-- `b_{r,u}(t) = ∑_{j<m} e_r(u)^{q_r^j} ∏_{l=j+1}^{m-1} (t - θ^{q_r^l})` in `M(t)`. -/
noncomputable def bRF (r m : ℕ) (hr : 0 < r) (u : M) : RatFunc M :=
  algebraMap (Polynomial M) (RatFunc M)
    (∑ j ∈ Finset.range m, Polynomial.C
        ((carlitzRankData (Fq := Fq) (K := M) r hr).expVal u ^ ((Fintype.card Fq ^ r) ^ j)) *
      ∏ l ∈ Finset.Ico (j + 1) m,
        (Polynomial.X - Polynomial.C (theta Fq M ^ ((Fintype.card Fq ^ r) ^ l))))

variable (Fq M) in
/-- `d_{r,m'}(t) = (-1)^{m'-1} ∑_{j<m} (t - θ^{q_r^j})^{-m'}` in `M(t)` (eq. `ghost`). -/
noncomputable def dRF (r m m' : ℕ) : RatFunc M :=
  (-1) ^ (m' - 1) * ∑ j ∈ Finset.range m,
    (algebraMap (Polynomial M) (RatFunc M)
      (Polynomial.X - Polynomial.C (theta Fq M ^ ((Fintype.card Fq ^ r) ^ j))))⁻¹ ^ m'

/-- Membership in the fraction field of `M⟨t⟩` inside `M((t))`. -/
def IsFracRestricted (x : LaurentSeries M) : Prop :=
  ∃ a b : PowerSeries M, PowerSeries.IsRestricted 1 a ∧ PowerSeries.IsRestricted 1 b ∧ b ≠ 0 ∧
    x * HahnSeries.ofPowerSeries ℤ M b = HahnSeries.ofPowerSeries ℤ M a

/-- Eq. `sigmaf`: `σ_Q f_{r,u} = a_r f_{r,u} + b_{r,u}` in `M((t))`, `Q = q^{r m}`. -/
theorem frob_fSeries (r m : ℕ) (hr : 0 < r) (u : M) :
    sigL Fq M (r * m) (HahnSeries.ofPowerSeries ℤ M
        ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u)) =
      algebraMap (RatFunc M) (LaurentSeries M) (aRF Fq M r m) *
          HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) +
        algebraMap (RatFunc M) (LaurentSeries M) (bRF Fq r m hr u) := by
  rw [sigL_ofPowerSeries, fSeries_rank_frob, aRF, bRF, D6a.algebraMap_poly_laurent,
    D6a.algebraMap_poly_laurent, map_add, map_mul]
  congr 2
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  rfl

private lemma mrz_coeffPow_coe_poly (s : ℕ) (P : Polynomial M) :
    coeffPow (Fintype.card Fq ^ s) (P : PowerSeries M) =
      ((P.map (frobQ Fq M s) : Polynomial M) : PowerSeries M) := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  rfl

/-- `lem:weights` in `M(t)`, monomial form: blocks `k` of distinct ranks `ρ k ∣ s`. -/
theorem weights_rf {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (s : ℕ) (hs : 0 < s) (hdvd : ∀ k, ρ k ∣ s)
    (γ δ : κ →₀ ℕ) (h : RatFunc M) (hh : h ≠ 0)
    (heq : (γ.prod fun k e => aRF Fq M (ρ k) (s / ρ k) ^ e) * sigB Fq M s h =
      (δ.prod fun k e => aRF Fq M (ρ k) (s / ρ k) ^ e) * h) : γ = δ := by
  classical
  set f := frobQ Fq M s with hf
  set A : κ → Polynomial M := fun k => aPoly (Fq := Fq) (K := M) (ρ k) (s / ρ k) with hA
  set P := h.num with hPdef
  set R := h.denom with hRdef
  have hR : R ≠ 0 := RatFunc.denom_ne_zero h
  have hP : P ≠ 0 := RatFunc.num_ne_zero hh
  have hfinj : Function.Injective (Polynomial.map f) := Polynomial.map_injective _ f.injective
  have hσR : R.map f ≠ 0 := fun h0 => hR (hfinj (by rw [h0, Polynomial.map_zero]))
  let ι := algebraMap (Polynomial M) (RatFunc M)
  have hιinj : Function.Injective ι := IsFractionRing.injective (Polynomial M) (RatFunc M)
  have hRne : ι R ≠ 0 := fun h0 => hR (hιinj (by rw [h0, map_zero]))
  have hσRne : ι (R.map f) ≠ 0 := fun h0 => hσR (hιinj (by rw [h0, map_zero]))
  have hhPR : h = ι P / ι R := (RatFunc.num_div_denom h).symm
  have hσh : sigB Fq M s h = ι (P.map f) / ι (R.map f) := by
    rw [hhPR, map_div₀, sigB_algebraMap_poly, sigB_algebraMap_poly]
  have hprod : ∀ γ : κ →₀ ℕ, (γ.prod fun k e => aRF Fq M (ρ k) (s / ρ k) ^ e) =
      ι (∏ k, A k ^ γ k) := by
    intro γ
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp [aRF, A, ι, map_pow]
  have hpoly : (∏ k, A k ^ γ k) * P.map f * R = (∏ k, A k ^ δ k) * P * R.map f := by
    apply hιinj
    rw [hprod, hprod, hσh, hhPR] at heq
    simp only [map_mul]
    field_simp at heq
    linear_combination heq
  -- cancel the common factor `∏ A^{min}`
  have hsplit : ∀ x y : ℕ, x = min x y + (x - y) := fun x y => by omega
  have hmin0 : (∏ k, A k ^ min (γ k) (δ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _
      (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)
  have hcancel : P.map f * R * ∏ k, A k ^ (γ k - δ k) = P * R.map f * ∏ k, A k ^ (δ k - γ k) := by
    apply mul_left_cancel₀ hmin0
    have e1 : (∏ k, A k ^ γ k) = (∏ k, A k ^ min (γ k) (δ k)) * ∏ k, A k ^ (γ k - δ k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [← pow_add, ← hsplit]
    have e2 : (∏ k, A k ^ δ k) = (∏ k, A k ^ min (γ k) (δ k)) * ∏ k, A k ^ (δ k - γ k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [← pow_add, min_comm, ← hsplit]
    rw [e1, e2] at hpoly
    linear_combination hpoly
  -- apply `weights_multi_eq_zero`
  let d : ℕ → ℤ := fun r =>
    if hr : ∃ k, ρ k = r then (δ hr.choose : ℤ) - γ hr.choose else 0
  have hd : ∀ k, d (ρ k) = (δ k : ℤ) - γ k := by
    intro k
    have hex : ∃ k', ρ k' = ρ k := ⟨k, rfl⟩
    simp only [d, hex, dite_true]
    rw [hinj hex.choose_spec]
  have hd1 : ∀ k, (d (ρ k)).toNat = δ k - γ k := fun k => by rw [hd]; omega
  have hd2 : ∀ k, (-d (ρ k)).toNat = γ k - δ k := fun k => by rw [hd]; omega
  have hmain := weights_multi_eq_zero (Fq := Fq) (K := M) (Finset.univ.image ρ)
    (by
      intro r hr
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
      exact hρ k) s hs
    (by
      intro r hr
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
      exact hdvd k) d P R hP hR
    (by
      rw [Finset.prod_image (fun x _ y _ hxy => hinj hxy),
        Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
      have hc := congrArg (fun F : Polynomial M => (F : PowerSeries M)) hcancel
      simp only [Polynomial.coe_mul] at hc
      rw [show Fintype.card Fq ^ s = Fintype.card Fq ^ s from rfl,
        mrz_coeffPow_coe_poly, mrz_coeffPow_coe_poly]
      simp only [hd1, hd2]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply,
        ← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hc ⊢
      convert hc using 2 <;>
        simp [A, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod])
  ext k
  have := hmain (ρ k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  rw [hd] at this
  omega

lemma mrz_exists_ne_zero_mulVec_of_ext {F κ : Type*} [Field F] [Field κ] [Algebra F κ]
    {m n : ℕ} (Amat : Matrix (Fin m) (Fin n) F)
    (v : Fin n → κ) (hv : v ≠ 0)
    (hMv : (Amat.map (algebraMap F κ)).mulVec v = 0) :
    ∃ u : Fin n → F, u ≠ 0 ∧ Amat.mulVec u = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective Amat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    exact h u hu0 hu
  -- Since `Amat.mulVecLin` is injective, `Amat.rank = n`, so `Amat` has a left inverse `N`.
  have hrank : Amat.rank = n := by
    have hdim := LinearMap.finrank_range_add_finrank_ker Amat.mulVecLin
    have hker : Module.finrank F (LinearMap.ker Amat.mulVecLin) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    rw [hker, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
    exact hdim
  -- By surjectivity of transpose or left inverse linear map, extend to `κ`.
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Amat.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  let N : Matrix (Fin n) (Fin m) F := LinearMap.toMatrix' L
  have hNM : N * Amat = 1 := by
    apply (Matrix.toLin' : Matrix (Fin n) (Fin n) F ≃ₗ[F] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' N = L from Matrix.toLin'_toMatrix' L]
    exact hL
  have hNMκ : (N.map (algebraMap F κ)) * (Amat.map (algebraMap F κ)) = 1 := by
    rw [← Matrix.map_mul, hNM]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin n) (Fin n) κ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((N.map (algebraMap F κ)) * (Amat.map (algebraMap F κ))).mulVec v := by rw [hNMκ]
      _ = (N.map (algebraMap F κ)).mulVec ((Amat.map (algebraMap F κ)).mulVec v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact hv hv0


/-- Elements fixed by `x ↦ x^Q` (`Q ≥ 2`) have norm at most `1`. -/
lemma mrz_norm_le_one_of_pow_eq {L : Type*} [NormedField L] {Q : ℕ} (hQ : 2 ≤ Q) {x : L}
    (hx : x ^ Q = x) : ‖x‖ ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hpow : ‖x‖ ^ (Q - 1) = 1 := by
      have h1 : ‖x‖ ^ Q = ‖x‖ := by rw [← norm_pow, hx]
      have h2 : ‖x‖ ^ Q = ‖x‖ ^ (Q - 1) * ‖x‖ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hxpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      exact mul_right_cancel₀ hxpos (by linarith)
    have h1 : ‖x‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ (norm_nonneg x) hlt (by omega : Q - 1 ≠ 0)
        linarith
      · have := one_lt_pow₀ hgt (by omega : Q - 1 ≠ 0)
        linarith
    linarith

/-- Generalisation of `isConstRat_of_mul_restricted` (D1a, `lem:rational`) from the constants of
`x ↦ x^q` to any subfield `F₀` of norm-bounded elements: if `λ` has coefficients in `F₀` and
`λ h ∈ L⟨t⟩` for some nonzero `h ∈ L⟨t⟩`, then `λ = P/R` with `P, R ∈ F₀[t]`. -/
theorem mrz_rat_of_mul_restricted {L : Type*} [NormedField L] [IsUltrametricDist L]
    (F₀ : Subfield L) (hF₀ : ∀ x ∈ F₀, ‖x‖ ≤ 1) (lam : LaurentSeries L)
    (hlam : ∀ n, lam.coeff n ∈ F₀) (h : PowerSeries L) (hh : h ≠ 0)
    (hhr : PowerSeries.IsRestricted 1 h)
    (hprod : ∃ g : PowerSeries L, PowerSeries.IsRestricted 1 g ∧
      lam * HahnSeries.ofPowerSeries ℤ L h = HahnSeries.ofPowerSeries ℤ L g) :
    ∃ P R : Polynomial L, R ≠ 0 ∧ (∀ n, P.coeff n ∈ F₀) ∧ (∀ n, R.coeff n ∈ F₀) ∧
      HahnSeries.ofPowerSeries ℤ L (R : PowerSeries L) * lam =
        HahnSeries.ofPowerSeries ℤ L (P : PowerSeries L) := by
  obtain ⟨g, hgr, hprod_eq⟩ := hprod
  -- Step 1: shift `lam` by `t^m` so `lam_shift = ofPowerSeries lam₀` with `lam₀ ∈ F₀⟦t⟧`.
  let m : ℕ := (-lam.order).toNat
  let lam_shift : LaurentSeries L := HahnSeries.single (m : ℤ) (1 : L) * lam
  let lam₀ : PowerSeries L := PowerSeries.mk fun n => lam_shift.coeff (n : ℤ)
  have hshift_eq : lam_shift = HahnSeries.ofPowerSeries ℤ L lam₀ := by
    ext k
    cases k with
    | ofNat n =>
      change lam_shift.coeff (n : ℤ) = (HahnSeries.ofPowerSeries ℤ L lam₀).coeff (n : ℤ)
      simp [lam₀, HahnSeries.ofPowerSeries_apply_coeff]
    | negSucc n =>
      have hnotin : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
        rintro ⟨j, hj⟩
        change (j : ℤ) = Int.negSucc n at hj
        omega
      have hR : (HahnSeries.ofPowerSeries ℤ L lam₀).coeff (Int.negSucc n) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply]
        exact HahnSeries.embDomain_of_notMem_range hnotin
      rw [hR]
      change (HahnSeries.single (m : ℤ) (1 : L) * lam).coeff (Int.negSucc n) = 0
      rw [HahnSeries.coeff_single_mul, one_mul]
      by_cases hlam0 : lam = 0
      · simp [hlam0]
      · refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        have : (Int.negSucc n - (m : ℤ) : ℤ) < lam.order := by omega
        exact this
  have hlam₀_const : ∀ n, PowerSeries.coeff n lam₀ ∈ F₀ := by
    intro n
    rw [show PowerSeries.coeff n lam₀ = lam_shift.coeff (n : ℤ) from PowerSeries.coeff_mk n _]
    change (HahnSeries.single (m : ℤ) (1 : L) * lam).coeff (n : ℤ) ∈ F₀
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact hlam _
  -- Step 2: `lam₀ * h = g_shift` where `g_shift = t^m * g ∈ L⟨t⟩`.
  let g_shift : PowerSeries L := PowerSeries.X ^ m * g
  have hsingle_eq_Xpow : (HahnSeries.ofPowerSeries ℤ L (PowerSeries.X ^ m : PowerSeries L)) =
      HahnSeries.single (m : ℤ) (1 : L) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hgs_eq : lam₀ * h = g_shift := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L)
    rw [map_mul, ← hshift_eq]
    calc lam_shift * HahnSeries.ofPowerSeries ℤ L h
        = HahnSeries.single (m : ℤ) (1 : L) * (lam * HahnSeries.ofPowerSeries ℤ L h) := mul_assoc _ _ _
      _ = HahnSeries.single (m : ℤ) (1 : L) * HahnSeries.ofPowerSeries ℤ L g := by rw [hprod_eq]
      _ = HahnSeries.ofPowerSeries ℤ L (PowerSeries.X ^ m * g) := by
          rw [map_mul, hsingle_eq_Xpow]
  have hgsr : PowerSeries.IsRestricted 1 g_shift :=
    ((PowerSeries.isRestricted_monomial 1 m (1 : L)).mul hgr) |> fun hm => by
      have hX : PowerSeries.monomial m (1 : L) = PowerSeries.X ^ m := by
        ext n; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow]
      rwa [hX] at hm
  -- Step 3: scale `h` so `‖h‖₁ = 1`.
  have hpos : ∃ i₀ : ℕ, ‖PowerSeries.coeff i₀ h‖ = discNorm 1 h ∧ 0 < discNorm 1 h := by
    have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 h :=
      ((PowerSeries.isRestricted_iff' 1 h).mp hhr).bddAbove_range
    have hdn_pos : 0 < discNorm 1 h := by
      have hnn := PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) 1 h (fun _ => norm_nonneg _)
      have hne : discNorm 1 h ≠ 0 := fun h0 =>
        hh ((PowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero (fun _ => norm_nonneg _)
          (fun _ => norm_eq_zero.mp) one_pos hbd).mp h0)
      exact lt_of_le_of_ne hnn hne.symm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((PowerSeries.isRestricted_iff' 1 h).mp hhr).eventually (gt_mem_nhds (half_pos hdn_pos)))
    have hNpos : 0 < N := by
      by_contra h0
      have : N = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      have hdn : discNorm 1 h = ⨆ i : ℕ, ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i :=
        PowerSeries.gaussNorm_eq _ _ _
      have hle : discNorm 1 h ≤ discNorm 1 h / 2 := by
        rw [hdn]
        exact Real.iSup_le (fun i => by rw [← hdn]; exact (hN i (by omega)).le)
          (by rw [← hdn]; exact (half_pos hdn_pos).le)
      linarith
    have hS : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨k, _, hmax⟩ := (Finset.range N).exists_mem_eq_sup' hS (fun i => ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i)
    refine ⟨k, ?_, hdn_pos⟩
    have hle : ‖PowerSeries.coeff k h‖ * (1 : ℝ) ^ k ≤ discNorm 1 h :=
      PowerSeries.le_gaussNorm _ _ _ hbd k
    have hge : discNorm 1 h ≤ ‖PowerSeries.coeff k h‖ * (1 : ℝ) ^ k := by
      rw [← hmax]
      have hdn : discNorm 1 h = ⨆ i : ℕ, ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i :=
        PowerSeries.gaussNorm_eq _ _ _
      rw [hdn]
      refine Real.iSup_le (fun i => ?_)
        (le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg zero_le_one 0))
          (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
            (Finset.mem_range.mpr hNpos)))
      by_cases hi : i < N
      · exact Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
          (Finset.mem_range.mpr hi)
      · have h1 := hN i (not_lt.mp hi)
        by_contra hgt
        push Not at hgt
        have hbad : discNorm 1 h ≤ discNorm 1 h / 2 := by
          rw [hdn]
          refine Real.iSup_le (fun j => ?_) (by rw [← hdn]; exact (half_pos hdn_pos).le)
          by_cases hj : j < N
          · exact (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
              (Finset.mem_range.mpr hj)).trans (hgt.le.trans (by rw [← hdn]; exact h1.le))
          · rw [← hdn]; exact (hN j (not_lt.mp hj)).le
        linarith
    simpa using le_antisymm hle hge
  obtain ⟨i₀, hi₀, hdn_pos⟩ := hpos
  let c₀ : L := (PowerSeries.coeff i₀ h)⁻¹
  have hc₀_ne : c₀ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (hi₀.symm ▸ hdn_pos))
  let h' : PowerSeries L := PowerSeries.C c₀ * h
  let g' : PowerSeries L := PowerSeries.C c₀ * g_shift
  have hmul' : lam₀ * h' = g' := by
    calc lam₀ * (PowerSeries.C c₀ * h) = PowerSeries.C c₀ * (lam₀ * h) := by ring
      _ = PowerSeries.C c₀ * g_shift := by rw [hgs_eq]
  have hh'_le : ∀ n, ‖PowerSeries.coeff n h'‖ ≤ 1 := by
    intro n
    have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 h :=
      ((PowerSeries.isRestricted_iff' 1 h).mp hhr).bddAbove_range
    have hn : ‖PowerSeries.coeff n h‖ ≤ discNorm 1 h := by
      simpa [discNorm] using PowerSeries.le_gaussNorm (fun x => ‖x‖) 1 h hbd n
    rw [PowerSeries.coeff_C_mul, norm_mul, norm_inv, hi₀]
    exact (inv_mul_le_iff₀ hdn_pos).mpr (by linarith)
  have hh'_i₀ : ‖PowerSeries.coeff i₀ h'‖ = 1 := by
    have hne : ‖PowerSeries.coeff i₀ h‖ ≠ 0 := norm_pos_iff.mp (hi₀.symm ▸ hdn_pos) |> norm_ne_zero_iff.mpr
    rw [PowerSeries.coeff_C_mul, norm_mul, norm_inv, inv_mul_cancel₀ hne]
  have hg'_le : ∀ n, ‖PowerSeries.coeff n g'‖ ≤ 1 := by
    intro n
    rw [← hmul', PowerSeries.coeff_mul]
    have hne : (Finset.HasAntidiagonal.antidiagonal n).Nonempty :=
      ⟨(n, 0), Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)⟩
    refine (hne.norm_sum_le_sup'_norm _).trans (Finset.sup'_le hne _ fun p _ => ?_)
    rw [norm_mul]
    calc ‖PowerSeries.coeff p.1 lam₀‖ * ‖PowerSeries.coeff p.2 h'‖
        ≤ 1 * 1 := mul_le_mul (hF₀ _ (hlam₀_const p.1)) (hh'_le p.2)
          (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  -- Step 4: choose cutoffs `d, d'` where coefficients of `h', g'` drop strictly below `1`.
  have hh'_tend : Filter.Tendsto (fun n => ‖PowerSeries.coeff n h'‖) Filter.atTop (nhds 0) := by
    have ht := (PowerSeries.isRestricted_iff' 1 ((PowerSeries.C c₀) * h)).mp
      ((PowerSeries.isRestricted_C 1 c₀).mul hhr)
    simpa [h', PowerSeries.coeff_C_mul, norm_mul] using ht
  have hg'_tend : Filter.Tendsto (fun n => ‖PowerSeries.coeff n g'‖) Filter.atTop (nhds 0) := by
    have ht := (PowerSeries.isRestricted_iff' 1 ((PowerSeries.C c₀) * g_shift)).mp
      ((PowerSeries.isRestricted_C 1 c₀).mul hgsr)
    simpa [g', PowerSeries.coeff_C_mul, norm_mul] using ht
  obtain ⟨d0, hd0⟩ := Filter.eventually_atTop.mp (hh'_tend.eventually (gt_mem_nhds one_pos))
  obtain ⟨d', hd'⟩ := Filter.eventually_atTop.mp (hg'_tend.eventually (gt_mem_nhds one_pos))
  let d : ℕ := max d0 i₀
  -- Step 5: reduce modulo the maximal ideal of the valuation subring `𝒪` of `L`.
  let 𝒪 : Subring L :=
    { carrier := {x : L | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        change ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg b) hb
      one_mem' := by change ‖(1 : L)‖ ≤ 1; simp
      add_mem' := fun {a b} ha hb => by
        change ‖a + b‖ ≤ 1; exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := by change ‖(0 : L)‖ ≤ 1; simp
      neg_mem' := fun {a} ha => by change ‖-a‖ ≤ 1; simpa using ha }
  let 𝔪 : Ideal 𝒪 :=
    { carrier := {x : 𝒪 | ‖x.1‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖a.1 + b.1‖ < 1
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a.1 b.1) (max_lt ha hb)
      zero_mem' := by change ‖(0 : L)‖ < 1; simp
      smul_mem' := fun r {x} hx => by
        change ‖r.1 * x.1‖ < 1
        have hx0 : 0 ≤ ‖x.1‖ := norm_nonneg _
        rw [norm_mul]
        calc ‖r.1‖ * ‖x.1‖ ≤ 1 * ‖x.1‖ := mul_le_mul_of_nonneg_right r.2 hx0
          _ = ‖x.1‖ := one_mul _
          _ < 1 := hx }
  haveI : 𝔪.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨by change ¬ ‖(1 : L)‖ < 1; simp, fun I x _ hx_not hxI => ?_⟩
    have hx_norm : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.mp hx_not)
    have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ one_pos)
    have hinv_mem : x.1⁻¹ ∈ 𝒪 := by
      change ‖x.1⁻¹‖ ≤ 1; rw [norm_inv, hx_norm, inv_one]
    have h1 : (⟨x.1⁻¹, hinv_mem⟩ : 𝒪) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
    rw [← h1]
    exact I.mul_mem_left _ hxI
  letI : Field (𝒪 ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let ιF : F₀ →+* (𝒪 ⧸ 𝔪) :=
    (Ideal.Quotient.mk 𝔪).comp
      { toFun := fun x => ⟨x.1, hF₀ _ x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  letI : Algebra F₀ (𝒪 ⧸ 𝔪) := ιF.toAlgebra
  -- Step 6: build the infinite `F₀`-linear system for `b` of degree `≤ d` with `deg (b * lam₀) ≤ d'`.
  let coeffF (k : ℕ) : F₀ := ⟨PowerSeries.coeff k lam₀, hlam₀_const k⟩
  let matR (R : ℕ) : Matrix (Fin R) (Fin (d + 1)) F₀ :=
    fun r j => if j.1 ≤ d' + 1 + r.1 then coeffF (d' + 1 + r.1 - j.1) else 0
  let vκ : Fin (d + 1) → (𝒪 ⧸ 𝔪) :=
    fun j => Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff j.1 h', hh'_le j.1⟩
  have hvκ_ne : vκ ≠ 0 := by
    intro h0
    have hi := congr_fun h0 ⟨i₀, Nat.lt_succ_of_le (le_max_right _ _)⟩
    rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at hi
    change ‖PowerSeries.coeff i₀ h'‖ < 1 at hi
    linarith
  have hmat_ker : ∀ R : ℕ, ((matR R).map (algebraMap F₀ (𝒪 ⧸ 𝔪))).mulVec vκ = 0 := by
    intro R
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    let n : ℕ := d' + 1 + r.1
    let elemSum : 𝒪 := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (⟨PowerSeries.coeff p.1 lam₀, hF₀ _ (hlam₀_const p.1)⟩ : 𝒪) *
        ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩
    have helem_val : elemSum.1 = PowerSeries.coeff n g' := by
      rw [show elemSum.1 = (𝒪.subtype) elemSum from rfl, map_sum 𝒪.subtype]
      change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 lam₀ * PowerSeries.coeff p.2 h' = PowerSeries.coeff n g'
      rw [← hmul', PowerSeries.coeff_mul]
    have hgn : Ideal.Quotient.mk 𝔪 elemSum = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖elemSum.1‖ < 1
      rw [helem_val]
      exact hd' n (by omega)
    rw [← hgn]
    have hRHS_sum :
        Ideal.Quotient.mk 𝔪 elemSum =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.1 lam₀, hF₀ _ (hlam₀_const p.1)⟩ *
            Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ := by
      dsimp only [elemSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => map_mul _ _ _
    have hterm_eq : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.1 lam₀, hF₀ _ (hlam₀_const p.1)⟩ *
          Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ =
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0 := by
      intro p hp
      have hsum_p : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      split_ifs with hp2
      · have hle : p.2 ≤ d' + 1 + r.1 := by omega
        have heq1 : p.1 = d' + 1 + r.1 - p.2 := by omega
        simp [matR, hle, heq1, coeffF, vκ, ιF, RingHom.algebraMap_toAlgebra]
      · have hlt : ‖PowerSeries.coeff p.2 h'‖ < 1 := hd0 p.2 (by omega)
        have hz : Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hlt
        rw [hz, mul_zero]
    rw [hRHS_sum, Finset.sum_congr rfl hterm_eq]
    symm
    have hflt : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.2 ≤ d),
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro p hp hnot
      have hnp : ¬ p.2 ≤ d := fun hle => hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      exact dite_eq_right hnp
    rw [hflt]
    refine Finset.sum_bij_ne_zero (fun p hp _ => ⟨p.2, Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      have h1 : p₁.1 + p₁.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
      have h2 : p₂.1 + p₂.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
      have hsnd : p₁.2 = p₂.2 := congr_arg Fin.val heq
      exact Prod.ext (by omega) hsnd
    · intro j _ hnz
      have hle : j.1 ≤ n := by
        by_contra hnot
        exact hnz (by simp [matR, show ¬ j.1 ≤ d' + 1 + r.1 by omega])
      have hjd : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      refine ⟨(n - j.1, j.1),
        Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), hjd⟩,
        ?_, ?_⟩
      · rwa [dite_eq_left hjd]
      · apply Fin.ext; rfl
    · intro p hp _
      exact dite_eq_left (Finset.mem_filter.mp hp).2
  -- Step 7: stabilize `ker (matR R)` over `F₀` to extract a nonzero solution `b ∈ F₀[t]`.
  let kerR (R : ℕ) : Submodule F₀ (Fin (d + 1) → F₀) := LinearMap.ker (matR R).mulVecLin
  have hanti : ∀ R₁ R₂ : ℕ, R₁ ≤ R₂ → kerR R₂ ≤ kerR R₁ := by
    intro R₁ R₂ hle u hu
    ext r
    have h0 : ((matR R₂).mulVecLin u) ⟨r.1, lt_of_lt_of_le r.2 hle⟩ = 0 :=
      congr_fun hu ⟨r.1, lt_of_lt_of_le r.2 hle⟩
    exact congr_arg Subtype.val h0
  have hne : Set.Nonempty (Set.range fun R => Module.finrank F₀ (kerR R)) :=
    ⟨Module.finrank F₀ (kerR 0), 0, rfl⟩
  obtain ⟨R₀, hR₀⟩ := Nat.sInf_mem hne
  dsimp at hR₀
  obtain ⟨u, hu_ne, hu_ker⟩ :=
    mrz_exists_ne_zero_mulVec_of_ext (matR R₀) vκ hvκ_ne (hmat_ker R₀)
  have hu_all : ∀ R : ℕ, u ∈ kerR R := by
    intro R
    rcases le_total R R₀ with hle | hge
    · exact hanti R R₀ hle hu_ker
    · have hle_sub : kerR R ≤ kerR R₀ := hanti R₀ R hge
      have hmin : Module.finrank F₀ (kerR R₀) ≤ Module.finrank F₀ (kerR R) := by
        rw [hR₀]; exact Nat.sInf_le ⟨R, rfl⟩
      rw [Submodule.eq_of_le_of_finrank_le hle_sub hmin]
      exact hu_ker
  -- Step 8: assemble the polynomials `R_poly, P_poly ∈ F₀[t]`.
  let b_poly : Polynomial L := ∑ j : Fin (d + 1), Polynomial.C (u j).1 * Polynomial.X ^ j.1
  have hb_ne : b_poly ≠ 0 := by
    intro hb0
    apply hu_ne
    funext j
    apply Subtype.ext
    have h := congr_arg (Polynomial.lcoeff L j.1) hb0
    simp only [b_poly, map_sum, map_zero, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hne; exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hb_const : ∀ n, b_poly.coeff n ∈ F₀ := by
    intro n
    have : b_poly.coeff n ∈ F₀ := by
      rw [show b_poly.coeff n = (Polynomial.lcoeff L n) b_poly from rfl]
      simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine sum_mem fun j _ => ?_
      split_ifs
      · exact (u j).2
      · exact F₀.zero_mem
    exact this
  let a_poly : Polynomial L :=
    ∑ n ∈ Finset.range (d' + 1),
      Polynomial.C (PowerSeries.coeff n ((b_poly : PowerSeries L) * lam₀)) * Polynomial.X ^ n
  have ha_const : ∀ n, a_poly.coeff n ∈ F₀ := by
    intro n
    have : a_poly.coeff n ∈ F₀ := by
      rw [show a_poly.coeff n = (Polynomial.lcoeff L n) a_poly from rfl]
      simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine sum_mem fun k _ => ?_
      split_ifs
      · rw [PowerSeries.coeff_mul]
        exact sum_mem fun p _ =>
          F₀.mul_mem (by rw [Polynomial.coeff_coe]; exact hb_const p.1) (hlam₀_const p.2)
      · exact F₀.zero_mem
    exact this
  have hba_eq : (b_poly : PowerSeries L) * lam₀ = (a_poly : PowerSeries L) := by
    ext n
    by_cases hn : n ≤ d'
    · rw [Polynomial.coeff_coe]
      have : a_poly.coeff n = PowerSeries.coeff n ((b_poly : PowerSeries L) * lam₀) := by
        rw [show a_poly.coeff n = (Polynomial.lcoeff L n) a_poly from rfl]
        simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hne; exact ite_eq_right (fun heq => hne heq.symm)
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hm
      exact this.symm
    · rw [Polynomial.coeff_coe]
      have hR_zero : a_poly.coeff n = 0 := by
        rw [show a_poly.coeff n = (Polynomial.lcoeff L n) a_poly from rfl]
        simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk
        exact ite_eq_right (by omega)
      rw [hR_zero]
      have hidx := congr_fun (hu_all (n - d')) ⟨n - (d' + 1), by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hidx
      have hidxK : ∑ j : Fin (d + 1), (matR (n - d') ⟨n - (d' + 1), by omega⟩ j).1 * (u j).1 = 0 := by
        have hcoe := map_sum F₀.subtype
          (fun j : Fin (d + 1) => matR (n - d') ⟨n - (d' + 1), by omega⟩ j * u j) Finset.univ
        calc ∑ j : Fin (d + 1), (matR (n - d') ⟨n - (d' + 1), by omega⟩ j).1 * (u j).1
            = F₀.subtype (∑ j : Fin (d + 1), matR (n - d') ⟨n - (d' + 1), by omega⟩ j * u j) :=
              hcoe.symm
          _ = F₀.subtype 0 := by rw [hidx]
          _ = 0 := map_zero _
      rw [PowerSeries.coeff_mul, ← hidxK]
      have hsum_b : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (b_poly : PowerSeries L) * PowerSeries.coeff p.2 lam₀ =
          if hp : p.1 ≤ d then
            (matR (n - d') ⟨n - (d' + 1), by omega⟩ ⟨p.1, Nat.lt_succ_of_le hp⟩).1 *
              (u ⟨p.1, Nat.lt_succ_of_le hp⟩).1
          else 0 := by
        intro p hp
        have hsum_p : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [Polynomial.coeff_coe]
        split_ifs with hp1
        · have hbc : b_poly.coeff p.1 = (u ⟨p.1, Nat.lt_succ_of_le hp1⟩).1 := by
            rw [show b_poly.coeff p.1 = (Polynomial.lcoeff L p.1) b_poly from rfl]
            simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single ⟨p.1, Nat.lt_succ_of_le hp1⟩]
            · simp
            · intro j' _ hne; exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hle : p.1 ≤ d' + 1 + (n - (d' + 1)) := by omega
          have heq1 : d' + 1 + (n - (d' + 1)) - p.1 = p.2 := by omega
          simp [matR, hle, heq1, coeffF, hbc, mul_comm]
        · have hbc : b_poly.coeff p.1 = 0 := by
            rw [show b_poly.coeff p.1 = (Polynomial.lcoeff L p.1) b_poly from rfl]
            simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            refine Finset.sum_eq_zero fun j' _ => ?_
            exact ite_eq_right (by omega)
          rw [hbc, zero_mul]
      rw [Finset.sum_congr rfl hsum_b]
      refine Finset.sum_bij_ne_zero (fun p hp hnz => ⟨p.1, by
        by_contra hnot; exact hnz (dif_neg (by omega))⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        have h1 : p₁.1 + p₁.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
        have h2 : p₂.1 + p₂.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
        have hfst : p₁.1 = p₂.1 := congr_arg Fin.val heq
        exact Prod.ext hfst (by omega)
      · intro j _ hnz
        have hle : j.1 ≤ n := by
          by_contra hnot
          exact hnz (by simp [matR, show ¬ j.1 ≤ d' + 1 + (n - (d' + 1)) by omega])
        refine ⟨(j.1, n - j.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, ?_⟩
        · rwa [dif_pos (Nat.lt_succ_iff.mp j.2)]
        · apply Fin.ext; rfl
      · intro p _ hnz
        have hp1 : p.1 ≤ d := by
          by_contra hnot; exact hnz (dif_neg hnot)
        rw [dif_pos hp1]
  -- Step 9: unshift by `t^m`.
  refine ⟨a_poly, Polynomial.X ^ m * b_poly,
    mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) hb_ne, ha_const, ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hb_const _
    · exact F₀.zero_mem
  · calc HahnSeries.ofPowerSeries ℤ L ((Polynomial.X ^ m * b_poly : Polynomial L) : PowerSeries L) * lam
        = HahnSeries.ofPowerSeries ℤ L (b_poly : PowerSeries L) * lam_shift := by
          rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, map_mul, hsingle_eq_Xpow]
          ring
      _ = HahnSeries.ofPowerSeries ℤ L ((b_poly : PowerSeries L) * lam₀) := by
          rw [hshift_eq, ← map_mul]
      _ = HahnSeries.ofPowerSeries ℤ L (a_poly : PowerSeries L) := by rw [hba_eq]


/-- `lem:fixed` (with `lem:rational`): a `σ_Q`-fixed element of `Frac M⟨t⟩` lies in `𝔽_Q(t)`,
i.e. is the image of a `σ_Q`-fixed element of `M(t)`. -/
theorem fixed_frac (s : ℕ) (hs : 0 < s) (x : LaurentSeries M) (hx : IsFracRestricted x)
    (hfix : sigL Fq M s x = x) :
    ∃ r : RatFunc M, sigB Fq M s r = r ∧ x = algebraMap (RatFunc M) (LaurentSeries M) r := by
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  let F₀ : Subfield M := (frobQ Fq M s).eqLocusField (RingHom.id M)
  have hQ : 2 ≤ Fintype.card Fq ^ s :=
    Nat.one_lt_pow hs.ne' Fintype.one_lt_card
  have hF₀ : ∀ y ∈ F₀, ‖y‖ ≤ 1 := fun y hy => mrz_norm_le_one_of_pow_eq hQ hy
  have hlam : ∀ n, x.coeff n ∈ F₀ := fun n => by
    have h := congr_arg (fun z : LaurentSeries M => z.coeff n) hfix
    simp only [sigL, D6a.frobRH_coeff] at h
    exact h
  obtain ⟨P, R, hR, hP, hRc, hPR⟩ := mrz_rat_of_mul_restricted F₀ hF₀ x hlam b hb0 hb ⟨a, ha, hab⟩
  have hmap : ∀ T : Polynomial M, (∀ n, T.coeff n ∈ F₀) → T.map (frobQ Fq M s) = T := by
    intro T hT
    ext n
    rw [Polynomial.coeff_map]
    exact hT n
  refine ⟨algebraMap (Polynomial M) (RatFunc M) P / algebraMap (Polynomial M) (RatFunc M) R,
    ?_, ?_⟩
  · rw [map_div₀, sigB_algebraMap_poly, sigB_algebraMap_poly, hmap P hP, hmap R hRc]
  · have hR0 : HahnSeries.ofPowerSeries ℤ M (R : PowerSeries M) ≠ 0 := by
      intro h0
      apply hR
      apply Polynomial.coe_injective
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := M)
      rw [h0, Polynomial.coe_zero, map_zero]
    rw [map_div₀, D6a.algebraMap_poly_laurent, D6a.algebraMap_poly_laurent, eq_div_iff hR0,
      mul_comm, hPR]

lemma mrz_poly_p_expansion (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (hroot : ∀ a : L, ∃ z : L, z ^ p = a) (P : Polynomial L) :
    ∃ Pl : Fin p → Polynomial L,
      P = ∑ l : Fin p, Polynomial.X ^ l.1 * (Pl l) ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let Pl : Fin p → Polynomial L := fun l =>
    ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (hroot (P.coeff (l.1 + p * j))).choose
  refine ⟨Pl, ?_⟩
  have hpow_sum : ∀ l : Fin p, (Pl l) ^ p =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial (p * j) (P.coeff (l.1 + p * j)) := fun l => by
    have h1 : (Pl l) ^ p = ∑ j ∈ Finset.range (P.natDegree + 1),
        (Polynomial.monomial j (hroot (P.coeff (l.1 + p * j))).choose) ^ p := by
      dsimp only [Pl]
      exact sum_pow_char p _ _
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.monomial_pow, (hroot _).choose_spec, mul_comm j p]
  ext m
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ l : Fin p, (Polynomial.X ^ l.1 * (Pl l) ^ p).coeff m =
      if m % p = l.1 then P.coeff m else 0 := fun l => by
    rw [hpow_sum l, Finset.mul_sum]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hmod : m % p = l.1
    · simp only [hmod, ↓reduceIte]
      have hlt : m / p < P.natDegree + 1 ∨ P.coeff m = 0 := by
        by_cases hm : m ≤ P.natDegree
        · left
          have : m / p ≤ m := Nat.div_le_self m p
          omega
        · right; exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hm)
      rcases hlt with hmem | h0
      · rw [Finset.sum_eq_single (m / p)]
        · rw [Polynomial.coeff_X_pow_mul']
          have hle : l.1 ≤ m := by rw [← hmod]; exact Nat.mod_le m p
          rw [if_pos hle, Polynomial.coeff_monomial, Finsupp.single_apply,
            show p * (m / p) = m - l.1 by
              have := Nat.div_add_mod m p; omega,
            if_pos rfl, show l.1 + (m - l.1) = m by omega]
        · intro j _ hj
          rw [Polynomial.coeff_X_pow_mul']
          have hle : l.1 ≤ m := by rw [← hmod]; exact Nat.mod_le m p
          rw [if_pos hle, Polynomial.coeff_monomial, Finsupp.single_apply]
          have hne : p * j ≠ m - l.1 := fun heq => hj (by
            have := Nat.div_add_mod m p
            have h2 : p * j = p * (m / p) := by omega
            exact Nat.eq_of_mul_eq_mul_left hp_pos h2)
          simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr hmem) hnm
      · rw [h0]
        refine Finset.sum_eq_zero (f := fun j => (Polynomial.X ^ l.1 *
            Polynomial.monomial (p * j) (P.coeff (l.1 + p * j))).coeff m) fun j _ => ?_
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with heq
          · rw [show l.1 + p * j = m by omega, h0]
          · rfl
        · rfl
    · simp only [hmod, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        have hne : p * j ≠ m - l.1 := fun heq => hmod (by
          have h1 : m = l.1 + p * j := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2])
        simp [hne]
      · rfl
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  have hl0 : (⟨m % p, Nat.mod_lt m hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨m % p, Nat.mod_lt m hp_pos⟩]
  · simp
  · intro l _ hl
    have : m % p ≠ l.1 := fun heq => hl (Fin.ext heq.symm)
    simp [this]
  · intro hnm; exact absurd hl0 hnm

lemma mrz_ratFunc_p_expansion (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (hroot : ∀ a : L, ∃ z : L, z ^ p = a) (x : RatFunc L) :
    ∃ xl : Fin p → RatFunc L,
      x = ∑ l : Fin p,
        algebraMap (Polynomial L) (RatFunc L) (Polynomial.X ^ l.1) * (xl l) ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial L) x
  have hden_rf : algebraMap (Polynomial L) (RatFunc L) den ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hden
      (IsFractionRing.injective (Polynomial L) (RatFunc L) (by rw [map_zero]; exact h0))
  obtain ⟨Pl, hPl⟩ := mrz_poly_p_expansion p hroot (num * den ^ (p - 1))
  refine ⟨fun l => algebraMap (Polynomial L) (RatFunc L) (Pl l) /
    algebraMap (Polynomial L) (RatFunc L) den, ?_⟩
  have hrew : algebraMap (Polynomial L) (RatFunc L) num / algebraMap (Polynomial L) (RatFunc L) den =
      algebraMap (Polynomial L) (RatFunc L) (num * den ^ (p - 1)) /
        (algebraMap (Polynomial L) (RatFunc L) den) ^ p := by
    rw [map_mul, map_pow]
    have hpow : (algebraMap (Polynomial L) (RatFunc L) den) ^ p =
        algebraMap (Polynomial L) (RatFunc L) den *
          (algebraMap (Polynomial L) (RatFunc L) den) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    rw [hpow]
    field_simp [hden_rf]
  rw [hrew, hPl, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_pow, div_pow, mul_div_assoc, map_pow]

lemma mrz_rf_p_expansion_unique {xl : Fin (ringChar Fq) → RatFunc M}
    (h : ∑ l : Fin (ringChar Fq),
      algebraMap (Polynomial M) (RatFunc M) (Polynomial.X ^ l.1) * (xl l) ^ ringChar Fq = 0) :
    ∀ l, xl l = 0 := by
  classical
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  let p := ringChar Fq
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hch : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP M p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) M) p).mp hch
  let num : Fin p → Polynomial M := fun l => (IsFractionRing.div_surjective (A := Polynomial M) (xl l)).choose
  let den : Fin p → Polynomial M := fun l =>
    (IsFractionRing.div_surjective (A := Polynomial M) (xl l)).choose_spec.choose
  have hden_ne : ∀ l, den l ≠ 0 := fun l =>
    nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A := Polynomial M) (xl l)).choose_spec.choose_spec.1
  have hxl_eq : ∀ l, xl l = algebraMap (Polynomial M) (RatFunc M) (num l) /
      algebraMap (Polynomial M) (RatFunc M) (den l) := fun l =>
    (IsFractionRing.div_surjective (A := Polynomial M) (xl l)).choose_spec.choose_spec.2.symm
  let D : Polynomial M := ∏ l : Fin p, den l
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hden_ne l
  let prod : Fin p → Polynomial M := fun l => ∏ j ∈ Finset.univ.erase l, den j
  have hprod_ne : ∀ l, prod l ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let Ql : Fin p → Polynomial M := fun l => num l * prod l
  have hden_rf : ∀ l, algebraMap (Polynomial M) (RatFunc M) (den l) ≠ 0 := fun l h0 =>
    hden_ne l (IsFractionRing.injective (Polynomial M) (RatFunc M) (by rw [map_zero]; exact h0))
  have hQD : ∀ l, algebraMap (Polynomial M) (RatFunc M) (Ql l) =
      xl l * algebraMap (Polynomial M) (RatFunc M) D := fun l => by
    have hD_split : D = den l * prod l :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ l)).symm
    rw [show Ql l = num l * prod l from rfl, map_mul, hxl_eq l, hD_split, map_mul]
    field_simp [hden_rf l]
  have hpoly0 : ∑ l : Fin p, Polynomial.X ^ l.1 * (Ql l) ^ p = 0 := by
    apply IsFractionRing.injective (Polynomial M) (RatFunc M)
    rw [map_zero, map_sum]
    have hmul := congr_arg (fun z : RatFunc M => z * (algebraMap (Polynomial M) (RatFunc M) D) ^ p) h
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow]
    rw [hQD l]
    simp only [mul_pow]
    ring
  have hQl0 : ∀ l, Ql l = 0 := fun l => by
    ext j
    have hcoeff := congr_arg (fun P : Polynomial M => P.coeff (l.1 + p * j)) hpoly0
    rw [Polynomial.coeff_zero] at hcoeff
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hcoeff
    have hsum_single : ∑ k : Fin p, (Polynomial.X ^ k.1 * (Ql k) ^ p).coeff (l.1 + p * j) =
        ((Ql l) ^ p).coeff (p * j) := by
      rw [Finset.sum_eq_single l]
      · rw [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · intro k _ hk
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · have hQpow : (Ql k) ^ p =
              ∑ r ∈ (Ql k).support, Polynomial.monomial (p * r) ((Ql k).coeff r ^ p) := by
            conv_lhs => rw [(Ql k).as_sum_support_C_mul_X_pow]
            rw [sum_pow_char p (Ql k).support]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm r p, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hQpow]
          simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          have hne : p * r ≠ l.1 + p * j - k.1 := fun heq => hk (Fin.ext (by
            have h1 : k.1 + p * r = l.1 + p * j := by omega
            have hmod := congr_arg (· % p) h1
            simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at hmod
            exact hmod))
          simp [hne]
        · rfl
      · intro hnm; exact absurd (Finset.mem_univ l) hnm
    rw [hsum_single] at hcoeff
    have hpow_coeff : ((Ql l) ^ p).coeff (p * j) = ((Ql l).coeff j) ^ p := by
      have hQpow : (Ql l) ^ p =
          ∑ r ∈ (Ql l).support, Polynomial.monomial (p * r) ((Ql l).coeff r ^ p) := by
        conv_lhs => rw [(Ql l).as_sum_support_C_mul_X_pow]
        rw [sum_pow_char p (Ql l).support]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm r p, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hQpow]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hj : j ∈ (Ql l).support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_pos rfl]
        · intro r _ hr
          rw [Polynomial.coeff_monomial, Finsupp.single_apply,
            if_neg (fun heq => hr (Nat.eq_of_mul_eq_mul_left hp_pos heq))]
        · intro hnm; exact absurd hj hnm
      · have h0 := Polynomial.notMem_support_iff.mp hj
        rw [h0, zero_pow hp_pos.ne']
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        exact if_neg (fun heq => by
          have hrj : r = j := Nat.eq_of_mul_eq_mul_left hp_pos heq
          exact hj (hrj ▸ hr))
    rw [hpow_coeff] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff
  intro l
  rw [hxl_eq l]
  have hnum0 : num l = 0 := (mul_eq_zero.mp (hQl0 l)).resolve_right (hprod_ne l)
  simp [hnum0]

/-- The `p`-basis `1, t, …, t^{p-1}` of `M(t)` over `M(t)^p` (`M` perfect): existence. -/
theorem ratFunc_p_exp (x : RatFunc M) :
    ∃ xl : Fin (ringChar Fq) → RatFunc M,
      x = ∑ l : Fin (ringChar Fq), RatFunc.X ^ (l : ℕ) * xl l ^ ringChar Fq := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI := charP_M (Fq := Fq) (M := M)
  have hroot : ∀ y : M, ∃ z : M, z ^ ringChar Fq = y := fun y => by
    haveI : IsAlgClosed M := CinfField.algClosed (Fq := Fq)
    have hdeg : (Polynomial.X ^ ringChar Fq - Polynomial.C y).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (Fact.out : Nat.Prime (ringChar Fq)).pos]
      exact_mod_cast (Fact.out : Nat.Prime (ringChar Fq)).ne_zero
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨z, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact hz
  obtain ⟨xl, hxl⟩ := mrz_ratFunc_p_expansion (ringChar Fq) hroot x
  refine ⟨xl, hxl.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [map_pow, RatFunc.algebraMap_X]

/-- The `p`-basis of `M(t)`: uniqueness. -/
theorem ratFunc_p_exp_unique (xl yl : Fin (ringChar Fq) → RatFunc M)
    (h : ∑ l : Fin (ringChar Fq), RatFunc.X ^ (l : ℕ) * xl l ^ ringChar Fq =
      ∑ l : Fin (ringChar Fq), RatFunc.X ^ (l : ℕ) * yl l ^ ringChar Fq) : xl = yl := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI := charP_M (Fq := Fq) (M := M)
  haveI : CharP (RatFunc M) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap M (RatFunc M)) (ringChar Fq)).mp inferInstance
  have h0 : ∑ l : Fin (ringChar Fq), algebraMap (Polynomial M) (RatFunc M) (Polynomial.X ^ l.1) *
      (xl l - yl l) ^ ringChar Fq = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, map_pow, RatFunc.algebraMap_X]
    rw [h, sub_self]
  funext l
  exact sub_eq_zero.mp (mrz_rf_p_expansion_unique (Fq := Fq) h0 l)

omit [CinfField Fq M] in
private lemma mrz_two_le_Q0 (r : ℕ) (hr : 0 < r) :
    2 ≤ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 := by
  change 2 ≤ Fintype.card Fq ^ r
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_left hq r

private lemma mrz_norm_theta_pow_Q0_sub {r : ℕ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    ‖theta Fq M ^ ((carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m) - theta Fq M‖ =
      (Fintype.card Fq : ℝ) ^ ((carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m) := by
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  set q : ℕ := Fintype.card Fq with hqdef
  set Q0 : ℕ := (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 with hQdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hQ2 : 2 ≤ Q0 := mrz_two_le_Q0 r hr
  have hQm2 : 2 ≤ Q0 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      _ ≤ Q0 ^ m := Nat.pow_le_pow_left hQ2 m
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpow_gt : (q : ℝ) < (q : ℝ) ^ (Q0 ^ m) := by
    simpa using pow_lt_pow_right₀ hqR (by omega : 1 < Q0 ^ m)
  have hna : ‖theta Fq M ^ (Q0 ^ m)‖ = (q : ℝ) ^ (Q0 ^ m) := by
    rw [norm_pow, CinfField.norm_theta]
  have hnb : ‖theta Fq M‖ = (q : ℝ) := CinfField.norm_theta
  have hne : ‖theta Fq M ^ (Q0 ^ m)‖ ≠ ‖-theta Fq M‖ := by
    rw [norm_neg, hna, hnb]
    exact ne_of_gt hpow_gt
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (x := theta Fq M ^ (Q0 ^ m)) (y := -theta Fq M) hne
  have hsub : theta Fq M ^ (Q0 ^ m) - theta Fq M =
      theta Fq M ^ (Q0 ^ m) + (-theta Fq M) := by ring
  rw [hsub, hmax, max_eq_left]
  · rw [hna]
  · rw [norm_neg, hna, hnb]
    exact le_of_lt hpow_gt

private lemma mrz_expCoeff_norm (r : ℕ) (hr : 0 < r) (m : ℕ) :
    ‖(carlitzRankData (Fq := Fq) (K := M) r hr).expCoeff m‖ =
      ((Fintype.card Fq : ℝ) ^ (m * (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m))⁻¹ := by
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  set φ := carlitzRankData (Fq := Fq) (K := M) r hr with hφ
  set q : ℕ := Fintype.card Fq with hqdef
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · simp [hφ, DrinfeldData.expCoeff]
    · have hrec : φ.expCoeff (k + 1) =
          (theta Fq M ^ (φ.Q0 ^ (k + 1)) - theta Fq M)⁻¹ * (φ.expCoeff k) ^ φ.Q0 := by
        simp [hφ, DrinfeldData.expCoeff, carlitzRankData]
      rw [hrec, norm_mul, norm_inv, norm_pow,
        mrz_norm_theta_pow_Q0_sub (Fq := Fq) (M := M) (r := r) hr (m := k + 1) (by omega),
        ih k (by omega)]
      have h1 : ((q : ℝ) ^ (k * φ.Q0 ^ k))⁻¹ ^ φ.Q0 =
          ((q : ℝ) ^ (k * φ.Q0 ^ k * φ.Q0))⁻¹ := by
        rw [inv_pow, ← pow_mul]
      rw [h1, ← mul_inv, ← pow_add]
      congr 1
      have hpow : φ.Q0 ^ (k + 1) = φ.Q0 ^ k * φ.Q0 := pow_succ _ _
      rw [hpow]
      ring

omit [Field Fq] [Fintype Fq] [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M] in
private lemma mrz_nat_le_pow {Q : ℕ} (hQ : 2 ≤ Q) : ∀ m : ℕ, m ≤ Q ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ Q ^ k := Nat.one_le_pow k Q (by omega)
    calc k + 1 ≤ Q ^ k + Q ^ k := by omega
      _ ≤ Q ^ k * Q := by nlinarith
      _ = Q ^ (k + 1) := (pow_succ _ _).symm

private lemma mrz_summable_norm_expCoeff (r : ℕ) (hr : 0 < r) (S : ℝ) (hS : 1 ≤ S) :
    Summable (fun m : ℕ => ‖(carlitzRankData (Fq := Fq) (K := M) r hr).expCoeff m‖ *
      S ^ ((carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m)) := by
  set q : ℕ := Fintype.card Fq with hqdef
  set Q0 : ℕ := (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 with hQdef
  have hQ2 : 2 ≤ Q0 := mrz_two_le_Q0 r hr
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hqR
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * S) hqR
  let N : ℕ := max n 1
  have htail : Summable (fun k : ℕ =>
      ‖(carlitzRankData (Fq := Fq) (K := M) r hr).expCoeff (k + N)‖ * S ^ (Q0 ^ (k + N))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) ?_
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
    · intro k
      have hm : n ≤ k + N := by omega
      have hqm_gt : 2 * S < (q : ℝ) ^ (k + N) :=
        lt_of_lt_of_le hn (pow_le_pow_right₀ hqR.le hm)
      have hqm_pos : (0 : ℝ) < (q : ℝ) ^ (k + N) := pow_pos hqpos _
      have hSnonneg : 0 ≤ S := by linarith
      have hratio_nonneg : 0 ≤ S / (q : ℝ) ^ (k + N) := div_nonneg hSnonneg hqm_pos.le
      have hratio : S / (q : ℝ) ^ (k + N) ≤ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hqm_pos]
        linarith
      have heq : ‖(carlitzRankData (Fq := Fq) (K := M) r hr).expCoeff (k + N)‖ *
          S ^ (Q0 ^ (k + N)) = (S / (q : ℝ) ^ (k + N)) ^ (Q0 ^ (k + N)) := by
        rw [mrz_expCoeff_norm, div_pow, ← pow_mul]
        rw [div_eq_mul_inv, mul_comm]
      rw [heq]
      calc (S / (q : ℝ) ^ (k + N)) ^ (Q0 ^ (k + N)) ≤ (1 / 2 : ℝ) ^ (Q0 ^ (k + N)) :=
            pow_le_pow_left₀ hratio_nonneg hratio _
        _ ≤ (1 / 2 : ℝ) ^ k := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          calc k ≤ Q0 ^ k := mrz_nat_le_pow hQ2 k
            _ ≤ Q0 ^ (k + N) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (summable_nat_add_iff N).mp htail

/-- `f_{r,u} ∈ M⟨t⟩` (restricted power series of radius one). -/
theorem fSeries_isRestricted (r : ℕ) (hr : 0 < r) (u : M) :
    PowerSeries.IsRestricted 1 ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) := by
  letI : KinfAlg Fq M := CinfField.toKinfAlg (Fq := Fq) (K := M)
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  set φ := carlitzRankData (Fq := Fq) (K := M) r hr with hφ
  rw [PowerSeries.isRestricted_iff']
  set q : ℕ := Fintype.card Fq with hqdef
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq1
  have hQ2 : 2 ≤ φ.Q0 := mrz_two_le_Q0 r hr
  set S : ℝ := max ‖u‖ 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  have hsumm_norm := mrz_summable_norm_expCoeff (Fq := Fq) (M := M) r hr S hS1
  set C : ℝ := ∑' m, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) with hCdef
  have hbound : ∀ b : ℕ, ‖PowerSeries.coeff b (φ.fSeries u)‖ ≤
      C * ((q : ℝ)⁻¹) ^ (b + 1) := by
    intro b
    have hcoeff : PowerSeries.coeff b (φ.fSeries u) = addConst φ.Q0 (φ.funCoeff b) u := by
      simp [DrinfeldData.fSeries, addConst]
    rw [hcoeff]
    unfold addConst
    have hqinv0 : 0 ≤ ((q : ℝ)⁻¹) := inv_nonneg.mpr hqpos.le
    have hqinv1 : ((q : ℝ)⁻¹) ≤ 1 := by
      rw [inv_le_one₀ hqpos]; linarith
    have hHas : HasSum (fun m : ℕ => (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) *
          ((q : ℝ)⁻¹) ^ (b + 1)) (C * ((q : ℝ)⁻¹) ^ (b + 1)) :=
      hsumm_norm.hasSum.mul_right _
    refine tsum_of_norm_bounded hHas fun m => ?_
    have hterm : φ.funCoeff b m * u ^ (φ.Q0 ^ m) =
        φ.expCoeff m * (theta Fq M)⁻¹ ^ ((b + 1) * φ.Q0 ^ m) * u ^ (φ.Q0 ^ m) := rfl
    rw [hterm, norm_mul, norm_mul, norm_pow, norm_inv, CinfField.norm_theta, norm_pow]
    have hfactor1 : (((q : ℝ)⁻¹) ^ ((b + 1) * φ.Q0 ^ m)) ≤ ((q : ℝ)⁻¹) ^ (b + 1) := by
      refine pow_le_pow_of_le_one hqinv0 hqinv1 ?_
      have : 1 ≤ φ.Q0 ^ m := Nat.one_le_pow m φ.Q0 (by omega)
      calc b + 1 = (b + 1) * 1 := (mul_one _).symm
        _ ≤ (b + 1) * φ.Q0 ^ m := Nat.mul_le_mul_left _ this
    have hu : ‖u‖ ^ (φ.Q0 ^ m) ≤ S ^ (φ.Q0 ^ m) :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    calc ‖φ.expCoeff m‖ * (((q : ℝ)⁻¹) ^ ((b + 1) * φ.Q0 ^ m)) * ‖u‖ ^ (φ.Q0 ^ m)
        ≤ ‖φ.expCoeff m‖ * (((q : ℝ)⁻¹) ^ (b + 1)) * S ^ (φ.Q0 ^ m) := by
          gcongr
      _ = (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * ((q : ℝ)⁻¹) ^ (b + 1) := by ring
  have htend : Filter.Tendsto (fun b : ℕ => C * ((q : ℝ)⁻¹) ^ (b + 1))
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun b : ℕ => ((q : ℝ)⁻¹) ^ b) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hqpos.le)
        (inv_lt_one_of_one_lt₀ hq1)
    have h0 : Filter.Tendsto (fun b : ℕ => ((q : ℝ)⁻¹) ^ (b + 1)) Filter.atTop (nhds 0) := by
      have := hb.mul_const ((q : ℝ)⁻¹)
      simpa [pow_succ] using this
    simpa using h0.const_mul C
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun b => by
      simpa using mul_nonneg (norm_nonneg (PowerSeries.coeff b (φ.fSeries u))) zero_le_one)
    (Filter.Eventually.of_forall fun b => by simpa using hbound b) htend

/-! #### Helpers for `no_fixed_relation` -/

private lemma mrz_theta_ne_zero : theta Fq M ≠ 0 := by
  intro h0
  have hnorm := CinfField.norm_theta (Fq := Fq) (K := M)
  rw [h0, norm_zero] at hnorm
  have hpos : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos (α := Fq)
  linarith

/-- `X f_v = f_{θ v} - e_r(v)`. -/
private lemma mrz_fSeries_X_mul (r : ℕ) (hr : 0 < r) (v : M) :
    PowerSeries.X * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v =
      (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (theta Fq M * v) -
        PowerSeries.C ((carlitzRankData (Fq := Fq) (K := M) r hr).expVal v) := by
  have hθ_ne : theta Fq M ≠ 0 := mrz_theta_ne_zero
  have h : PowerSeries.X * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v -
      (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (theta Fq M * v) =
      -PowerSeries.C ((carlitzRankData (Fq := Fq) (K := M) r hr).expVal v) := by
    ext b
    cases b with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_X_mul, map_neg, PowerSeries.coeff_zero_C,
        zero_sub, neg_inj, DrinfeldData.fSeries, PowerSeries.coeff_mk, DrinfeldData.expVal,
        addConst, DrinfeldData.funCoeff]
      congr 1; funext m
      rw [zero_add, one_mul, mul_pow, inv_pow]
      have hθp : theta Fq M ^ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m ≠ 0 :=
        pow_ne_zero _ hθ_ne
      field_simp [hθp]
    | succ b =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, neg_zero, sub_eq_zero,
        DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst, DrinfeldData.funCoeff]
      congr 1; funext m
      rw [mul_pow, show (b + 1 + 1) * (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m =
          (b + 1) * (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m +
            (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m by ring,
        pow_add]
      have hθp : theta Fq M ^ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m ≠ 0 :=
        pow_ne_zero _ hθ_ne
      field_simp [hθp]
      rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hθ_ne, one_pow, mul_one]
  linear_combination h

/-- `f_{r,·}` is additive. -/
private lemma mrz_fSeries_add (r : ℕ) (hr : 0 < r) (v₁ v₂ : M) :
    (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (v₁ + v₂) =
      (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v₁ +
        (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v₂ := by
  letI : KinfAlg Fq M := CinfField.toKinfAlg (Fq := Fq) (K := M)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  haveI := charP_M (Fq := Fq) (M := M)
  ext b
  simp only [map_add, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  obtain ⟨C, hC⟩ := (carlitzRankData (Fq := Fq) (K := M) r hr).exists_growth_funCoeff b
  have hQ2 : 2 ≤ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 := mrz_two_le_Q0 r hr
  have hs₁ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := M) hQ2
    (carlitzRankData (Fq := Fq) (K := M) r hr).r_pos hC v₁
  have hs₂ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := M) hQ2
    (carlitzRankData (Fq := Fq) (K := M) r hr).r_pos hC v₂
  rw [← hs₁.tsum_add hs₂]
  congr 1; funext m
  have hQ0 : (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 = ringChar Fq ^ ((k : ℕ) * r) := by
    change Fintype.card Fq ^ r = _
    rw [hk, pow_mul]
  rw [show (v₁ + v₂) ^ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m =
      v₁ ^ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m +
        v₂ ^ (carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m by
    rw [hQ0, ← pow_mul, add_pow_char_pow], mul_add]

private lemma mrz_fSeries_zero (r : ℕ) (hr : 0 < r) :
    (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries 0 = 0 := by
  have h := mrz_fSeries_add (Fq := Fq) (M := M) r hr 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private lemma mrz_fSeries_sum (r : ℕ) (hr : 0 < r) {ι : Type*} (S : Finset ι) (v : ι → M) :
    (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (∑ i ∈ S, v i) =
      ∑ i ∈ S, (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mrz_fSeries_zero (Fq := Fq) (M := M) r hr
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mrz_fSeries_add, ih]

/-- `f_{a v} = a f_v` for `a ∈ 𝔽_{q^r}`. -/
private lemma mrz_fSeries_mul_fixed (r : ℕ) (hr : 0 < r) (a v : M)
    (ha : a ^ (Fintype.card Fq ^ r) = a) :
    (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (a * v) =
      PowerSeries.C a * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v := by
  ext b
  simp only [PowerSeries.coeff_C_mul, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  rw [← tsum_mul_left]
  congr 1; funext m
  have hpow : a ^ ((carlitzRankData (Fq := Fq) (K := M) r hr).Q0 ^ m) = a := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih]
      exact ha
  rw [mul_pow, hpow]; ring

/-- `t^k f_w - f_{θ^k w}` is a polynomial. -/
private lemma mrz_fSeries_X_pow (r : ℕ) (hr : 0 < r) (k : ℕ) (w : M) :
    ∃ H : Polynomial M,
      (PowerSeries.X ^ k : PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries w =
        (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (theta Fq M ^ k * w) +
          (H : PowerSeries M) := by
  induction k generalizing w with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih (theta Fq M * w)
    refine ⟨H - Polynomial.X ^ k *
      Polynomial.C ((carlitzRankData (Fq := Fq) (K := M) r hr).expVal w), ?_⟩
    rw [pow_succ, mul_assoc, mrz_fSeries_X_mul, mul_sub, hH,
      show theta Fq M ^ (k + 1) * w = theta Fq M ^ k * (theta Fq M * w) by ring]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_C]
    ring

private lemma mrz_fSeries_sum_monomial (r : ℕ) (hr : 0 < r) (a : ℕ → M)
    (ha : ∀ k, a k ^ (Fintype.card Fq ^ r) = a k) (v : M) (N : ℕ) :
    ∃ H : Polynomial M,
      ((∑ k ∈ Finset.range N, Polynomial.C (a k) * Polynomial.X ^ k : Polynomial M) :
          PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v =
        (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries
            ((∑ k ∈ Finset.range N, a k * theta Fq M ^ k) * v) + (H : PowerSeries M) := by
  induction N with
  | zero => exact ⟨0, by simp [mrz_fSeries_zero]⟩
  | succ N ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H', hH'⟩ := mrz_fSeries_X_pow (Fq := Fq) (M := M) r hr N v
    refine ⟨H + Polynomial.C (a N) * H', ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coe_add, add_mul, hH,
      add_mul, mrz_fSeries_add, mul_assoc (a N), mrz_fSeries_mul_fixed r hr _ _ (ha N)]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_C]
    rw [mul_assoc, hH']
    ring

/-- For `P ∈ 𝔽_{q^r}[t]`: `P f_v - f_{P(θ) v}` is a polynomial. -/
private lemma mrz_fSeries_poly (r : ℕ) (hr : 0 < r) (P : Polynomial M)
    (hP : ∀ k, P.coeff k ^ (Fintype.card Fq ^ r) = P.coeff k) (v : M) :
    ∃ H : Polynomial M,
      (P : PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries v =
        (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (P.eval (theta Fq M) * v) +
          (H : PowerSeries M) := by
  obtain ⟨H, hH⟩ := mrz_fSeries_sum_monomial (Fq := Fq) (M := M) r hr P.coeff hP v
    (P.natDegree + 1)
  refine ⟨H, ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  exact hH

/-- A `σ_{q^r}`-fixed rational function has `σ_{q^r}`-fixed numerator and denominator. -/
private lemma mrz_fixed_num_denom (r : ℕ) (x : RatFunc M) (hx : sigB Fq M r x = x) :
    x.num.map (frobQ Fq M r) = x.num ∧ x.denom.map (frobQ Fq M r) = x.denom := by
  set f := frobQ Fq M r with hf
  set ι := algebraMap (Polynomial M) (RatFunc M) with hι
  have hσ : x = ι (x.num.map f) / ι (x.denom.map f) := by
    conv_lhs => rw [← hx, ← RatFunc.num_div_denom x]
    rw [map_div₀, sigB_algebraMap_poly, sigB_algebraMap_poly]
  have hden0 : x.denom.map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr (RatFunc.denom_ne_zero x)
  have hdvd : x.denom ∣ x.denom.map f := (RatFunc.denom_dvd hden0).mpr ⟨_, hσ⟩
  have hden : x.denom.map f = x.denom :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom x)
      ((RatFunc.monic_denom x).map f) hdvd
      (by rw [Polynomial.natDegree_map_eq_of_injective f.injective])
  refine ⟨?_, hden⟩
  rw [hden] at hσ
  have hd : ι x.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  apply IsFractionRing.injective (Polynomial M) (RatFunc M)
  have := (RatFunc.num_div_denom x).trans hσ
  exact ((div_left_inj₀ hd).mp this).symm

private lemma mrz_norm_sum_le {ι : Type*} [IsUltrametricDist M]
    (S : Finset ι) (f : ι → M) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑ i ∈ S, f i‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact max_le (h a (Finset.mem_insert_self a S))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A nonzero polynomial with coefficients in `𝔽_{q^r}` does not vanish at `θ`. -/
private lemma mrz_eval_theta_ne_zero (r : ℕ) (hr : 0 < r) (P : Polynomial M) (hP0 : P ≠ 0)
    (hP : ∀ k, P.coeff k ^ (Fintype.card Fq ^ r) = P.coeff k) :
    P.eval (theta Fq M) ≠ 0 := by
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  set q : ℕ := Fintype.card Fq with hqdef
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hQ2 : 2 ≤ q ^ r := mrz_two_le_Q0 (Fq := Fq) (M := M) r hr
  have hnorm1 : ∀ k, P.coeff k ≠ 0 → ‖P.coeff k‖ = 1 := by
    intro k hk
    have h1 : P.coeff k ^ (q ^ r - 1) = 1 := by
      have h := hP k
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ q ^ r), pow_succ] at h
      exact mul_right_cancel₀ hk (h.trans (one_mul _).symm)
    have h2 : ‖P.coeff k‖ ^ (q ^ r - 1) = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h2
  have hle1 : ∀ k, ‖P.coeff k‖ ≤ 1 := fun k => by
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · exact (hnorm1 k hk).le
  set d := P.natDegree with hd
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : ‖P.coeff d * theta Fq M ^ d‖ = (q : ℝ) ^ d := by
    rw [norm_mul, norm_pow, CinfField.norm_theta,
      hnorm1 d (Polynomial.leadingCoeff_ne_zero.mpr hP0), one_mul]
  have hrest : ‖∑ k ∈ Finset.range d, P.coeff k * theta Fq M ^ k‖ < (q : ℝ) ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0]; simp
    · refine lt_of_le_of_lt (mrz_norm_sum_le _ _ (B := (q : ℝ) ^ (d - 1))
        (pow_nonneg (by linarith) _) fun k hk => ?_) ?_
      · rw [norm_mul, norm_pow, CinfField.norm_theta]
        have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
        calc ‖P.coeff k‖ * (q : ℝ) ^ k ≤ 1 * (q : ℝ) ^ (d - 1) :=
              mul_le_mul (hle1 k) (pow_le_pow_right₀ hq1.le hk') (by positivity) zero_le_one
          _ = _ := one_mul _
      · exact pow_lt_pow_right₀ hq1 (by omega)
  have hne : ‖∑ k ∈ Finset.range d, P.coeff k * theta Fq M ^ k‖ ≠
      ‖P.coeff d * theta Fq M ^ d‖ := by rw [hlead]; exact ne_of_lt hrest
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  intro h0
  rw [h0, norm_zero, hlead] at hmax
  have : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (by linarith) _
  have := le_max_right ‖∑ k ∈ Finset.range d, P.coeff k * theta Fq M ^ k‖ ((q : ℝ) ^ d)
  linarith

omit [NormedField M] [CinfField Fq M] in
private lemma mrz_eval_mem_Kr {L : Type*} [Field L] [Algebra (RatFunc Fq) L] (r : ℕ)
    (P : Polynomial L) (hP : ∀ k, P.coeff k ^ (Fintype.card Fq ^ r) = P.coeff k) :
    P.eval (theta Fq L) ∈ carlitzKr Fq L r := by
  rw [Polynomial.eval_eq_sum_range]
  refine IntermediateField.sum_mem _ fun k _ => IntermediateField.mul_mem _ ?_
    (pow_mem ?_ _)
  · exact IntermediateField.subset_adjoin _ _ (hP k)
  · exact IntermediateField.algebraMap_mem _ _

/-- `lem:norat` in Laurent form. -/
private lemma mrz_eq_zero_of_laurent (r : ℕ) (hr : 0 < r) (u : M) (x : RatFunc M)
    (h : HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) =
      algebraMap (RatFunc M) (LaurentSeries M) x) : u = 0 := by
  refine eq_zero_of_fSeries_rat_rank (Fq := Fq) (K := M) r hr u x.num x.denom
    (RatFunc.denom_ne_zero x) ?_
  have hx : algebraMap (Polynomial M) (RatFunc M) x.num =
      algebraMap (Polynomial M) (RatFunc M) x.denom * x := by
    rw [mul_comm]
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))).mp
      (RatFunc.num_div_denom x)
  have key : HahnSeries.ofPowerSeries ℤ M ((x.denom : PowerSeries M) *
      (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) =
      HahnSeries.ofPowerSeries ℤ M (x.num : PowerSeries M) := by
    rw [map_mul, h, ← D6a.algebraMap_poly_laurent, ← D6a.algebraMap_poly_laurent, ← map_mul, hx]
  exact HahnSeries.ofPowerSeries_injective key

/-- Minimal-support step: a relation can be replaced by one with `σ_{q^r}`-fixed
coefficients. -/
private lemma mrz_exists_rfixed (r : ℕ) (hr : 0 < r) {n : ℕ} (w : Fin n → M)
    (c : Fin n → RatFunc M) (hc : ∃ i, c i ≠ 0) (g : RatFunc M)
    (hrel : ∑ i, algebraMap (RatFunc M) (LaurentSeries M) (c i) *
        HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (w i)) =
      algebraMap (RatFunc M) (LaurentSeries M) g) :
    ∃ (c' : Fin n → RatFunc M) (g' : RatFunc M), (∃ i, c' i ≠ 0) ∧
      (∀ i, sigB Fq M r (c' i) = c' i) ∧
      ∑ i, algebraMap (RatFunc M) (LaurentSeries M) (c' i) *
        HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (w i)) =
      algebraMap (RatFunc M) (LaurentSeries M) g' := by
  classical
  set ι := algebraMap (RatFunc M) (LaurentSeries M) with hι
  set F : M → LaurentSeries M := fun u =>
    HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) with hF
  let Rel : (Fin n → RatFunc M) → Prop := fun c =>
    (∃ i, c i ≠ 0) ∧ ∃ g, ∑ i, ι (c i) * F (w i) = ι g
  have hex : ∃ N, ∃ c, Rel c ∧ (Finset.univ.filter fun i => c i ≠ 0).card = N :=
    ⟨_, c, ⟨hc, g, hrel⟩, rfl⟩
  obtain ⟨c0, ⟨⟨i0, hi0⟩, g0, hrel0⟩, hN⟩ := Nat.find_spec hex
  have hmin : ∀ c', Rel c' → Nat.find hex ≤ (Finset.univ.filter fun i => c' i ≠ 0).card :=
    fun c' h => Nat.find_min' hex ⟨c', h, rfl⟩
  set c1 : Fin n → RatFunc M := fun i => c0 i / c0 i0 with hc1
  set g1 := g0 / c0 i0 with hg1
  have hι0 : ι (c0 i0) ≠ 0 := fun h0 => hi0 (ι.injective (by rw [h0, map_zero]))
  have hrel1 : ∑ i, ι (c1 i) * F (w i) = ι g1 := by
    have : ∀ i, ι (c1 i) * F (w i) = (ι (c0 i) * F (w i)) / ι (c0 i0) := fun i => by
      simp only [c1, map_div₀]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, hrel0, hg1, map_div₀]
  have hc1i0 : c1 i0 = 1 := div_self hi0
  set a := aRF Fq M r 1 with ha
  have ha0 : a ≠ 0 := by
    intro h0
    have : aPoly (Fq := Fq) (K := M) r 1 = 0 :=
      IsFractionRing.injective (Polynomial M) (RatFunc M) (by rw [map_zero]; exact h0)
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _) this
  have hfr : ∀ u, sigL Fq M r (F u) = ι a * F u + ι (bRF Fq r 1 hr u) := by
    intro u
    have h := frob_fSeries (Fq := Fq) (M := M) r 1 hr u
    rw [mul_one] at h
    exact h
  set c2 : Fin n → RatFunc M := fun i => a * (sigB Fq M r (c1 i) - c1 i) with hc2
  have hrel2 : ∑ i, ι (c2 i) * F (w i) =
      ι (sigB Fq M r g1 - ∑ i, sigB Fq M r (c1 i) * bRF Fq r 1 hr (w i) - a * g1) := by
    have hσι : ∀ y, sigL Fq M r (ι y) = ι (sigB Fq M r y) := fun y => sigL_algebraMap r y
    have hs := congrArg (sigL Fq M r) hrel1
    simp only [map_sum, map_mul, hσι, hfr] at hs
    rw [map_sub, map_sub, ← hs, map_mul, ← hrel1, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c2, map_mul, map_sub]
    ring
  have hc2zero : ∀ i, c2 i = 0 := by
    by_contra hne
    push Not at hne
    have hle := hmin c2 ⟨hne, _, hrel2⟩
    have hsub : (Finset.univ.filter fun i => c2 i ≠ 0) ⊂ (Finset.univ.filter fun i => c0 i ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i0, by simp [hi0], ?_⟩
        simp [c2, hc1i0]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h0
        apply hi
        simp [c2, c1, h0]
    have := Finset.card_lt_card hsub
    omega
  refine ⟨c1, g1, ⟨i0, by rw [hc1i0]; exact one_ne_zero⟩, fun i => ?_, hrel1⟩
  have h := hc2zero i
  simp only [c2, mul_eq_zero, ha0, false_or, sub_eq_zero] at h
  exact h

/-- End of the proof of `prop:zeroth`: minimal-support argument with `σ_{q_r}`, the polynomial
multiplication identity, and `lem:norat` (`eq_zero_of_fSeries_rat_rank`). No nonzero
`σ_Q`-fixed vector `c` gives `∑ c_i f_{r, w_i} ∈ M(t)` when `w = (π, u)` is linearly independent
over `k_r`. -/
theorem no_fixed_relation (r : ℕ) (hr : 0 < r) (s : ℕ) (hs : 0 < s) (hrs : r ∣ s) {n : ℕ}
    (w : Fin n → M) (hli : LinearIndependent (carlitzKr Fq M r) w)
    (c : Fin n → RatFunc M) (hfix : ∀ i, sigB Fq M s (c i) = c i) (hc : ∃ i, c i ≠ 0)
    (g : RatFunc M) :
    ∑ i, algebraMap (RatFunc M) (LaurentSeries M) (c i) *
        HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (w i)) ≠
      algebraMap (RatFunc M) (LaurentSeries M) g := by
  classical
  intro hrel
  obtain ⟨c1, g1, ⟨i1, hi1⟩, hfix1, hrel1⟩ :=
    mrz_exists_rfixed (Fq := Fq) (M := M) r hr w c hc g hrel
  set f := frobQ Fq M r with hf
  set ιP := algebraMap (Polynomial M) (RatFunc M) with hιP
  set ι := algebraMap (RatFunc M) (LaurentSeries M) with hι
  set φ := carlitzRankData (Fq := Fq) (K := M) r hr with hφ
  have hnd : ∀ i, (c1 i).num.map f = (c1 i).num ∧ (c1 i).denom.map f = (c1 i).denom :=
    fun i => mrz_fixed_num_denom r (c1 i) (hfix1 i)
  set R : Polynomial M := ∏ i, (c1 i).denom with hR
  set P : Fin n → Polynomial M := fun i => (c1 i).num * ∏ j ∈ Finset.univ.erase i, (c1 j).denom
    with hP
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  have hιR0 : ιP R ≠ 0 := RatFunc.algebraMap_ne_zero hR0
  have hnum : ∀ x : RatFunc M, ιP x.num = ιP x.denom * x := fun x => by
    rw [mul_comm]
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))).mp
      (RatFunc.num_div_denom x)
  have hPc : ∀ i, ιP (P i) = ιP R * c1 i := by
    intro i
    simp only [P, R, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ιP (c1 j).denom) (Finset.mem_univ i),
      hnum]
    ring
  have hPmap : ∀ i, (P i).map f = P i := by
    intro i
    simp only [P, Polynomial.map_mul, Polynomial.map_prod, (hnd _).1, (hnd _).2]
  have hPfix : ∀ i k, (P i).coeff k ^ (Fintype.card Fq ^ r) = (P i).coeff k := by
    intro i k
    have := congrArg (fun Q : Polynomial M => Q.coeff k) (hPmap i)
    simp only [Polynomial.coeff_map] at this
    exact this
  choose H hH using fun i => mrz_fSeries_poly (Fq := Fq) (M := M) r hr (P i) (hPfix i) (w i)
  set e : Fin n → M := fun i => (P i).eval (theta Fq M) with he
  set u : M := ∑ i, e i * w i with hu
  have hrelP : HahnSeries.ofPowerSeries ℤ M (φ.fSeries u) =
      ι (ιP R * g1 - ιP (∑ i, H i)) := by
    have h1 : ∑ i, ι (ιP (P i)) * HahnSeries.ofPowerSeries ℤ M (φ.fSeries (w i)) =
        ι (ιP R * g1) := by
      rw [map_mul, ← hrel1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPc, map_mul]; ring
    have h2 : ∀ i, ι (ιP (P i)) * HahnSeries.ofPowerSeries ℤ M (φ.fSeries (w i)) =
        HahnSeries.ofPowerSeries ℤ M (φ.fSeries (e i * w i)) + ι (ιP (H i)) := by
      intro i
      rw [D6a.algebraMap_poly_laurent, D6a.algebraMap_poly_laurent, ← map_mul, hH i, map_add]
    simp only [h2, Finset.sum_add_distrib] at h1
    rw [hu, mrz_fSeries_sum, map_sum, map_sub, ← h1, map_sum, map_sum]
    ring
  have hu0 : u = 0 := mrz_eq_zero_of_laurent (Fq := Fq) (M := M) r hr u _ hrelP
  have hmem : ∀ i, e i ∈ carlitzKr Fq M r := fun i =>
    mrz_eval_mem_Kr (Fq := Fq) r (P i) (hPfix i)
  have hcoef := Fintype.linearIndependent_iff.mp hli (fun i => ⟨e i, hmem i⟩) (by
    rw [← hu0, hu]
    rfl)
  have he1 : e i1 = 0 := by
    have := hcoef i1
    simpa using congrArg Subtype.val this
  have hP1 : P i1 = 0 := by
    by_contra hne
    exact mrz_eval_theta_ne_zero (Fq := Fq) (M := M) r hr (P i1) hne (hPfix i1) he1
  have := hPc i1
  rw [hP1, map_zero] at this
  exact hi1 ((mul_eq_zero.mp this.symm).resolve_left hιR0)

/-! #### Helpers for `logCoord_frob_multi` (opus-zg) -/

section LogDeriv
variable {L : Type*} [Field L]

private lemma zg_derivative_map (σ : L →+* L) (f : PowerSeries L) :
    PowerSeries.derivative (f.map σ) = (PowerSeries.derivative f).map σ := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_derivative, map_mul, map_add, map_one, map_natCast]

/-- Logarithmic derivative is compatible with a twisted multiplicative difference equation. -/
private lemma zg_logderiv_frob (σ : L →+* L) (Bs Ws Cs Vs : PowerSeries L)
    (hB : Bs ≠ 0) (hC : Cs ≠ 0)
    (hBW : Bs * Ws = PowerSeries.X * PowerSeries.derivative Bs)
    (hCV : Cs * Vs = PowerSeries.X * PowerSeries.derivative Cs)
    (hσ : Bs.map σ = Cs * Bs) : Ws.map σ = Vs + Ws := by
  have h := congrArg (PowerSeries.map σ) hBW
  rw [map_mul, map_mul, PowerSeries.map_X, ← zg_derivative_map, hσ] at h
  have hd : PowerSeries.derivative (Cs * Bs) =
      PowerSeries.derivative Cs * Bs + Cs * PowerSeries.derivative Bs := by
    rw [(PowerSeries.derivative).leibniz]; simp [smul_eq_mul]; ring
  rw [hd] at h
  have hCB : Cs * Bs ≠ 0 := mul_ne_zero hC hB
  apply mul_left_cancel₀ hCB
  linear_combination h - Bs * hCV - Cs * hBW

/-- The log-derivative series of `1 + c X`. -/
private noncomputable def zgV (c : L) : PowerSeries L :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1) ^ (n - 1) * c ^ n

private lemma zgV_spec (c : L) :
    (1 + PowerSeries.C c * PowerSeries.X) * zgV c =
      PowerSeries.X * PowerSeries.derivative (1 + PowerSeries.C c * PowerSeries.X) := by
  rw [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_C_mul_X]
  refine PowerSeries.ext fun n => ?_
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [zgV]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    rcases n with _ | n
    · simp [zgV]
    · simp only [zgV, PowerSeries.coeff_mk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_one_sub_one]
      rw [pow_succ (-1 : L) n, pow_succ c (n + 1)]
      ring

private lemma zg_prod_spec {ι : Type*} (s : Finset ι) (c : ι → L) :
    (∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) * (∑ j ∈ s, zgV (c j)) =
      PowerSeries.X * PowerSeries.derivative (∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (PowerSeries.derivative).leibniz]
    simp only [smul_eq_mul]
    linear_combination (∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) * zgV_spec (c a) +
      (1 + PowerSeries.C (c a) * PowerSeries.X) * ih

end LogDeriv

section HasseSeries
variable {K : Type*} [Field K]

/-- `f ↦ ∑_k 𝒟^{[k]} f · ε^k ∈ K((t))[[ε]]` (Taylor expansion `f(t + ε)`). -/
private noncomputable def zgHsFun (f : PowerSeries K) : PowerSeries (LaurentSeries K) :=
  PowerSeries.mk fun k => HahnSeries.ofPowerSeries ℤ K (hasseT k f)

private lemma zgHs_mul (f g : PowerSeries K) :
    zgHsFun (f * g) = zgHsFun f * zgHsFun g := by
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (zgHsFun f) * PowerSeries.coeff j (zgHsFun g))]
  simp only [zgHsFun, PowerSeries.coeff_mk, hasseT_mul, map_sum, map_mul]

private lemma zgHs_add (f g : PowerSeries K) :
    zgHsFun (f + g) = zgHsFun f + zgHsFun g := by
  refine PowerSeries.ext fun k => ?_
  have : hasseT k (f + g) = hasseT k f + hasseT k g := by ext b; simp [mul_add]
  simp [zgHsFun, this]

private lemma zgHs_one : zgHsFun (1 : PowerSeries K) = 1 := by
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | k
  · have : hasseT 0 (1 : PowerSeries K) = 1 := by ext b; simp
    simp [zgHsFun, this]
  · have : hasseT (k + 1) (1 : PowerSeries K) = 0 := by
      ext b; rw [coeff_hasseT, PowerSeries.coeff_one, if_neg (by omega), mul_zero, map_zero]
    simp [zgHsFun, this, PowerSeries.coeff_one]

private noncomputable def zgHs : PowerSeries K →+* PowerSeries (LaurentSeries K) where
  toFun := zgHsFun
  map_one' := zgHs_one
  map_mul' := zgHs_mul
  map_zero' := by
    refine PowerSeries.ext fun k => ?_
    have : hasseT k (0 : PowerSeries K) = 0 := by ext b; simp
    simp [zgHsFun, this]
  map_add' := zgHs_add

private lemma zgHs_coeff (k : ℕ) (f : PowerSeries K) :
    PowerSeries.coeff k (zgHs f) = HahnSeries.ofPowerSeries ℤ K (hasseT k f) := by
  simp [zgHs, zgHsFun]

private lemma zgHs_X_sub_C (θ : K) :
    zgHs (PowerSeries.X - PowerSeries.C θ : PowerSeries K) =
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C θ)) +
        PowerSeries.X := by
  refine PowerSeries.ext fun k => ?_
  rw [zgHs_coeff, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases k with _ | _ | k
  · have : hasseT 0 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) =
        PowerSeries.X - PowerSeries.C θ := by ext b; simp
    simp [this]
  · have : hasseT 1 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 1 := by
      ext b
      rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero b), sub_zero, PowerSeries.coeff_one]
      by_cases hb : b = 0
      · subst hb; simp
      · simp [hb]
    simp [this]
  · have : hasseT (k + 2) (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 0 := by
      ext b
      rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero, map_zero]
    simp [this]

end HasseSeries


private lemma zg_sigL_hasse (s k : ℕ) (f : PowerSeries M) :
    sigL Fq M s (HahnSeries.ofPowerSeries ℤ M (hasseT k f)) =
      HahnSeries.ofPowerSeries ℤ M (hasseT k (coeffPow (Fintype.card Fq ^ s) f)) := by
  rw [sigL_ofPowerSeries]
  congr 1
  ext b
  have hn : ((b + k).choose k : M) ^ (Fintype.card Fq ^ s) = ((b + k).choose k : M) := by
    rw [← frobQ_apply (Fq := Fq), map_natCast]
  simp [coeffPow, coeff_hasseT, mul_pow, hn]

private lemma zg_logCoord_rec0 (ω : PowerSeries M) (m : ℕ) (hm : 1 ≤ m) :
    logCoord ω m = ((m : M) • HahnSeries.ofPowerSeries ℤ M (hasseT m ω)) /
        HahnSeries.ofPowerSeries ℤ M ω -
        ∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            (HahnSeries.ofPowerSeries ℤ M (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ M ω) * logCoord ω (m - i.1) else 0 := by
  unfold logCoord
  rw [Nat.strongRecOn_eq]
  simp [show m ≠ 0 by omega]

private lemma zg_logCoord_rec (ω : PowerSeries M) (m : ℕ) (hm : 1 ≤ m) :
    logCoord ω m = ((m : M) • HahnSeries.ofPowerSeries ℤ M (hasseT m ω)) /
        HahnSeries.ofPowerSeries ℤ M ω -
        ∑ i ∈ Finset.Ico 1 m,
            (HahnSeries.ofPowerSeries ℤ M (hasseT i ω) /
                HahnSeries.ofPowerSeries ℤ M ω) * logCoord ω (m - i) := by
  rw [zg_logCoord_rec0 ω m hm]
  congr 1
  rw [Finset.sum_attach (Finset.range m)
    (fun i : ℕ => if hi : 0 < i then (HahnSeries.ofPowerSeries ℤ M (hasseT i ω) /
                HahnSeries.ofPowerSeries ℤ M ω) * logCoord ω (m - i) else 0)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [lt_irrefl, dite_false, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos (by simp at hi; omega)]

private lemma zg_logCoord_zero (ω : PowerSeries M) : logCoord ω 0 = 0 := by
  unfold logCoord
  rw [Nat.strongRecOn_eq]
  simp


/-- Eq. `ghost`: `σ_Q W_{r,m'} = W_{r,m'} + d_{r,m'}`, `Q = q^{r m}`, for a nonzero period. -/
theorem logCoord_frob_multi (r m : ℕ) (hr : 0 < r) (π : M) (hπ : π ≠ 0)
    (hper : (carlitzRankData (Fq := Fq) (K := M) r hr).expVal π = 0) (m' : ℕ) (hm' : 1 ≤ m') :
    sigL Fq M (r * m) (logCoord ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries π) m') =
      logCoord ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries π) m' +
        algebraMap (RatFunc M) (LaurentSeries M) (dRF Fq M r m m') := by
  classical
  set σ := sigL Fq M (r * m) with hσdef
  set ω := (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries π with hωdef
  let H : PowerSeries M →+* LaurentSeries M := HahnSeries.ofPowerSeries ℤ M
  let θj : ℕ → M := fun j => theta Fq M ^ ((Fintype.card Fq ^ r) ^ j)
  let aj : ℕ → LaurentSeries M := fun j => H (PowerSeries.X - PowerSeries.C (θj j))
  let c : ℕ → LaurentSeries M := fun j => (aj j)⁻¹
  have haj : ∀ j, aj j ≠ 0 := by
    intro j h0
    have hP : (PowerSeries.X - PowerSeries.C (θj j) : PowerSeries M) ≠ 0 := by
      intro h
      have := congrArg (fun f : PowerSeries M => PowerSeries.coeff 1 f) h
      simp at this
    exact hP (HahnSeries.ofPowerSeries_injective
      (h0.trans (map_zero (HahnSeries.ofPowerSeries ℤ M)).symm))
  -- the period difference equation
  have haPoly : ((aPoly (Fq := Fq) (K := M) r m : Polynomial M) : PowerSeries M) =
      ∏ j ∈ Finset.range m, (PowerSeries.X - PowerSeries.C (θj j)) := by
    rw [aPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C]
  have htel : coeffPow (Fintype.card Fq ^ (r * m)) ω =
      (∏ j ∈ Finset.range m, (PowerSeries.X - PowerSeries.C (θj j))) * ω := by
    rw [hωdef, fSeries_rank_frob, hper, ← haPoly]
    have : ∀ j : ℕ, (0 : M) ^ ((Fintype.card Fq ^ r) ^ j) = 0 := fun j =>
      zero_pow (pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero))
    simp [this]
  -- `ω ≠ 0`
  have hA0 : H ω ≠ 0 := by
    intro h0
    apply hπ
    refine eq_zero_of_fSeries_rat_rank (Fq := Fq) (K := M) r hr π 0 1 one_ne_zero ?_
    have h1 : ω = 0 := HahnSeries.ofPowerSeries_injective
      (h0.trans (map_zero (HahnSeries.ofPowerSeries ℤ M)).symm)
    rw [← hωdef, h1]; simp
  have hσA0 : σ (H ω) = (∏ j ∈ Finset.range m, aj j) * H ω := by
    rw [hσdef, sigL_ofPowerSeries, htel, map_mul, map_prod]
  -- Taylor series
  have hHsmap : (zgHs ω).map σ =
      (∏ j ∈ Finset.range m, (PowerSeries.C (aj j) + PowerSeries.X)) * zgHs ω := by
    have h1 : (zgHs ω).map σ = zgHs (coeffPow (Fintype.card Fq ^ (r * m)) ω) := by
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_map, zgHs_coeff, zgHs_coeff, hσdef, zg_sigL_hasse]
    rw [h1, htel, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zgHs_X_sub_C]
  let B : ℕ → LaurentSeries M := fun n => H (hasseT n ω) / H ω
  let Bs : PowerSeries (LaurentSeries M) := PowerSeries.mk B
  have hBcoeff (n : ℕ) : PowerSeries.coeff n Bs = B n := by simp [Bs]
  have hB0 : B 0 = 1 := by
    have : hasseT 0 ω = ω := by ext b; simp
    simp [B, this, hA0]
  have hBsHs : Bs = PowerSeries.C (H ω)⁻¹ * zgHs ω := by
    refine PowerSeries.ext fun n => ?_
    rw [hBcoeff, PowerSeries.coeff_C_mul, zgHs_coeff]
    simp only [B, div_eq_mul_inv, H]
    ring
  let Cs : PowerSeries (LaurentSeries M) :=
    ∏ j ∈ Finset.range m, (1 + PowerSeries.C (c j) * PowerSeries.X)
  have hCsprod : Cs = PowerSeries.C (∏ j ∈ Finset.range m, c j) *
      ∏ j ∈ Finset.range m, (PowerSeries.C (aj j) + PowerSeries.X) := by
    simp only [Cs, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_add, ← map_mul, show c j * aj j = 1 from inv_mul_cancel₀ (haj j), map_one]
  have hσBs : Bs.map σ = Cs * Bs := by
    rw [hBsHs, map_mul, hHsmap, PowerSeries.map_C, map_inv₀, hσA0, hCsprod, mul_inv,
      ← Finset.prod_inv_distrib]
    simp only [c, map_mul]
    ring
  let Ws : PowerSeries (LaurentSeries M) := PowerSeries.mk (fun n => logCoord ω n)
  have hWcoeff (n : ℕ) : PowerSeries.coeff n Ws = logCoord ω n := by simp [Ws]
  have hW0 : logCoord ω 0 = 0 := zg_logCoord_zero ω
  have hWrec (n : ℕ) (hn : 1 ≤ n) :
      logCoord ω n = (n : M) • B n - ∑ i ∈ Finset.Ico 1 n, B i * logCoord ω (n - i) := by
    rw [zg_logCoord_rec ω n hn]
    congr 1
    simp only [B, div_eq_mul_inv]
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
    ring
  have hBsW : Bs * Ws = PowerSeries.X * PowerSeries.derivative Bs := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i Bs * PowerSeries.coeff j Ws)]
    simp_rw [hBcoeff, hWcoeff]
    rcases n with _ | k
    · simp [hW0, PowerSeries.coeff_zero_X_mul]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hBcoeff]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, hW0, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [hB0, one_mul, Nat.sub_zero]
      have hIco : (∑ x ∈ Finset.range k, B (x + 1) * logCoord ω (k + 1 - (x + 1)))
          = ∑ i ∈ Finset.Ico 1 (k + 1), B i * logCoord ω (k + 1 - i) := by
        rw [Finset.sum_Ico_eq_sum_range
          (f := fun i => B i * logCoord ω (k + 1 - i)) 1 (k + 1)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show 1 + x = x + 1 by omega]
      rw [hIco, hWrec (k + 1) (by omega)]
      rw [← HahnSeries.C_mul_eq_smul, HahnSeries.C_eq_algebraMap, map_natCast]
      push_cast
      ring
  have hBs_ne : Bs ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    rw [hBcoeff, hB0, map_zero] at this
    exact one_ne_zero this
  have hCs_ne : Cs ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h => ?_
    have := congrArg (PowerSeries.coeff 0) h
    simp at this
  have hmain := zg_logderiv_frob σ Bs Ws Cs (∑ j ∈ Finset.range m, zgV (c j)) hBs_ne hCs_ne hBsW
    (zg_prod_spec _ c) hσBs
  have hcoef := congrArg (PowerSeries.coeff m') hmain
  rw [PowerSeries.coeff_map, hWcoeff, map_add, hWcoeff, map_sum] at hcoef
  rw [hcoef, add_comm]
  congr 1
  simp only [zgV, PowerSeries.coeff_mk, show m' ≠ 0 by omega, if_false]
  rw [dRF, map_mul, map_pow, map_neg, map_one, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, map_inv₀, D6a.algebraMap_poly_laurent, Polynomial.coe_sub, Polynomial.coe_X,
    Polynomial.coe_C]

/-! #### Helpers for `ghost_no_identity_multi` (opus-zg) -/

section ZGCore
variable {K : Type*} [NormedField K]
open D6a

/-- The residue-sum core of `lem:ghost`(a) with terms whose poles `β i` may lie off the orbit
of `θ` or at its base point only: no identity `∑ term = σ g - g` if a single term attains the
largest pole order at `θ`. -/
private theorem zg_core (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ) (hq : 2 ≤ q)
    (hφq : ∀ x, φ x = x ^ q) (θ : K) (hθ0 : θ ≠ 0) (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1)
    (p : ℕ) [CharP K p] [Fact p.Prime] {I : Type*} (S : Finset I) (β : I → K)
    (γ : I → RatFunc K) (mI vI : I → ℕ)
    (hγ : ∀ i, ∃ P R : Polynomial K, R ≠ 0 ∧ P.map φ = P ∧ R.map φ = R ∧
      γ i = algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) R)
    (hβ : ∀ i ∈ S, ∀ ℓ : ℤ, ℓ ≠ 0 → β i ≠ alphaOrb φ hbij θ ℓ)
    (i0 : I) (hi0S : i0 ∈ S) (hβ0 : β i0 = θ) (hγ0 : γ i0 ≠ 0) (hm0 : 1 ≤ mI i0)
    (hother : ∀ i ∈ S, i ≠ i0 → β i = θ → γ i = 0 ∨ mI i * p ^ vI i < mI i0 * p ^ vI i0)
    (g : RatFunc K) :
    ∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i) ≠ sigT φ hbij.1 g - g := by
  classical
  intro heq
  have hp1 : p.Prime := Fact.out
  set L : ℕ := mI i0 * p ^ vI i0 with hLdef
  have hLpos : 1 ≤ L := Nat.mul_pos hm0 (pow_pos hp1.pos _)
  have hγreg : ∀ i (ℓ : ℤ), ∃ P R : Polynomial K, R.eval (alphaOrb φ hbij θ ℓ) ≠ 0 ∧
      γ i = algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) R ∧
      (γ i ≠ 0 → P.eval (alphaOrb φ hbij θ ℓ) ≠ 0) := by
    intro i ℓ
    obtain ⟨P, R, hR0, hPc, hRc, hrep⟩ := hγ i
    refine ⟨P, R, const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ R hR0 hRc ℓ, hrep,
      fun hne => ?_⟩
    have hP0 : P ≠ 0 := by
      rintro rfl
      apply hne
      rw [hrep]
      simp
    exact const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ P hP0 hPc ℓ
  -- Step A
  have hzero_term : ∀ i ∈ S, i ≠ i0 → Lam φ hbij θ L 0 (term p (β i) (γ i) (mI i) (vI i)) = 0 := by
    intro i hiS hne'
    obtain ⟨P, R, hRθ, hrep, -⟩ := hγreg i 0
    rw [alphaOrb_zero] at hRθ
    by_cases hb : β i = θ
    · rcases hother i hiS hne' hb with hγz | hlt
      · simp [term, hγz, Lam]
      · obtain ⟨h, hh, -⟩ := psi_theta_term p θ P R hRθ (mI i) (vI i)
        unfold Lam
        rw [alphaOrb_zero, hb, hrep, hh, coeff_theta_term]
        rw [ofPS_coeff_neg _ _ (sub_neg.mpr (by exact_mod_cast hlt)), zero_mul]
    · unfold Lam
      rw [alphaOrb_zero, hrep]
      exact coeff_neg_of_mem (psi_term_mem p (β i) θ (Ne.symm hb) P R hRθ _ _) _ (by omega)
  have hone_term : Lam φ hbij θ L 0 (term p (β i0) (γ i0) (mI i0) (vI i0)) ≠ 0 := by
    obtain ⟨P, R, hRθ, hrep, hPθ⟩ := hγreg i0 0
    rw [alphaOrb_zero] at hRθ hPθ
    have hPθ := hPθ hγ0
    obtain ⟨h, hh, hc⟩ := psi_theta_term p θ P R hRθ (mI i0) (vI i0)
    unfold Lam
    rw [alphaOrb_zero, hβ0, hrep, hh, coeff_theta_term]
    have h0 : (((mI i0 * p ^ vI i0 : ℕ)) : ℤ) - (L : ℤ) = 0 := by
      rw [hLdef]; simp
    rw [h0, ofPS_coeff_zero_int, hc]
    exact mul_ne_zero (div_ne_zero hPθ hRθ) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Step B
  have hvanish : ∀ ℓ : ℤ, ℓ ≠ 0 →
      Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)) = 0 := by
    intro ℓ hℓ
    have hmem : psi (alphaOrb φ hbij θ ℓ)
        (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)) ∈ (HahnSeries.ofPowerSeries ℤ K).range := by
      rw [map_sum]
      refine Subring.sum_mem _ (fun i hiS => ?_)
      obtain ⟨P, R, hRα, hrep, -⟩ := hγreg i ℓ
      rw [hrep]
      exact psi_term_mem p (β i) _ (Ne.symm (hβ i hiS ℓ hℓ)) P R hRα _ _
    unfold Lam
    exact coeff_neg_of_mem hmem _ (by omega)
  have hA : Lam φ hbij θ L 0 (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)) =
      Lam φ hbij θ L 0 (term p (β i0) (γ i0) (mI i0) (vI i0)) := by
    rw [Lam_sum, Finset.sum_eq_single_of_mem i0 hi0S]
    intro i hiS hne'
    exact hzero_term i hiS hne'
  have hLamΦ : ∀ ℓ : ℤ, Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)) =
      Lam φ hbij θ L ℓ (sigT φ hbij.1 g) - Lam φ hbij θ L ℓ g := by
    intro ℓ
    unfold Lam
    rw [heq, map_sub, HahnSeries.coeff_sub]
  have hterm : ∀ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)))
      = wE φ hbij (ℓ - 1) (Lam φ hbij θ L (ℓ - 1) g) - wE φ hbij ℓ (Lam φ hbij θ L ℓ g) := by
    intro ℓ
    rw [hLamΦ, map_sub]
    have hs : Lam φ hbij θ L ℓ (sigT φ hbij.1 g) = φ (Lam φ hbij θ L (ℓ - 1) g) := by
      have := Lam_sigT φ hbij θ L (ℓ - 1) g
      rwa [show ℓ - 1 + 1 = ℓ by ring] at this
    rw [hs, wE_phi]
  set h' : ℤ → K := fun ℓ => wE φ hbij ℓ (Lam φ hbij θ L ℓ g) with hh'
  have hfin : (Function.support h').Finite := by
    apply (finite_support_Lam φ hbij θ q hq hφq hθ0 hθ L hLpos g).subset
    intro ℓ hℓ
    rw [Function.mem_support] at hℓ ⊢
    intro hL0
    apply hℓ
    show wE φ hbij ℓ (Lam φ hbij θ L ℓ g) = 0
    rw [hL0, map_zero]
  have hfin2 : (Function.support (fun ℓ : ℤ => h' (ℓ - 1))).Finite := by
    apply Set.Finite.subset (hfin.preimage (f := fun ℓ : ℤ => ℓ - 1)
      (fun a _ b _ hab => by simpa using hab))
    intro ℓ hℓ
    exact hℓ
  have hsum : ∑ᶠ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)))
      = 0 := by
    have hfun : (fun ℓ : ℤ => wE φ hbij ℓ
        (Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)))) =
        fun ℓ => h' (ℓ - 1) - h' ℓ := funext hterm
    rw [hfun, finsum_sub_distrib (f := fun ℓ : ℤ => h' (ℓ - 1)) (g := h') hfin2 hfin]
    have e1 : ∑ᶠ ℓ : ℤ, h' (ℓ - 1) = ∑ᶠ ℓ : ℤ, h' ℓ :=
      finsum_comp_equiv (Equiv.subRight (1 : ℤ))
    rw [e1, sub_self]
  have hval : ∑ᶠ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ L ℓ (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)))
      = Lam φ hbij θ L 0 (∑ i ∈ S, term p (β i) (γ i) (mI i) (vI i)) := by
    rw [finsum_eq_single _ 0 (fun ℓ hℓ => by rw [hvanish ℓ hℓ, map_zero])]
    exact wE_zero φ hbij _
  apply hone_term
  rw [← hA, ← hval, hsum]

end ZGCore


private lemma zg_sigB_eq_sigT (s : ℕ) (g : RatFunc M) :
    sigB Fq M s g = D6a.sigT (frobQ Fq M s) (frobQ Fq M s).injective g := rfl

private lemma zg_fixed_numden (s : ℕ) (x : RatFunc M) (hx : sigB Fq M s x = x) :
    x.num.map (frobQ Fq M s) = x.num ∧ x.denom.map (frobQ Fq M s) = x.denom := by
  set φ := frobQ Fq M s
  have hd0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hmon' : (x.denom.map φ).Monic := (RatFunc.monic_denom x).map φ
  have hd0' : x.denom.map φ ≠ 0 := hmon'.ne_zero
  have hσ : sigB Fq M s x = algebraMap (Polynomial M) (RatFunc M) (x.num.map φ) /
      algebraMap (Polynomial M) (RatFunc M) (x.denom.map φ) := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [zg_sigB_eq_sigT, D6a.sigT_div]
  have hinj := IsFractionRing.injective (Polynomial M) (RatFunc M)
  have hne : ∀ P : Polynomial M, P ≠ 0 → algebraMap (Polynomial M) (RatFunc M) P ≠ 0 :=
    fun P hP h => hP (hinj (by rw [h, map_zero]))
  have hrel : x.num.map φ * x.denom = x.num * x.denom.map φ := by
    apply hinj
    have h1 := hx
    rw [hσ] at h1
    conv_rhs at h1 => rw [← RatFunc.num_div_denom x]
    rw [div_eq_div_iff (hne _ hd0') (hne _ hd0)] at h1
    simpa only [map_mul] using h1
  have hdvd : x.denom ∣ x.denom.map φ := by
    have : x.denom ∣ x.num * x.denom.map φ := ⟨x.num.map φ, by rw [← hrel, mul_comm]⟩
    exact (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left this
  have hdeg : (x.denom.map φ).natDegree ≤ x.denom.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
  have hden : x.denom.map φ = x.denom :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom x) hmon' hdvd hdeg
  refine ⟨?_, hden⟩
  rw [hden] at hrel
  exact mul_right_cancel₀ hd0 hrel

private lemma zg_theta_pow_inj {a b : ℕ} (h : theta Fq M ^ a = theta Fq M ^ b) : a = b := by
  have hqR : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hN := congrArg norm h
  rw [norm_pow, norm_pow, CinfField.norm_theta] at hN
  exact pow_right_injective₀ (by linarith) hqR.ne' hN


/-- `lem:ghost`(a): no identity `∑ c_{k,m',v} d_{ρ k,m'}^{p^v} = σ g - g` with `σ`-fixed
coefficients, not all zero (`p ∤ m'`, distinct ranks dividing `s`). -/
theorem ghost_no_identity_multi {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (s : ℕ) (hs : 0 < s) (hdvd : ∀ k, ρ k ∣ s)
    {T : Type*} [Fintype T] (mm : T → ℕ) (hmminj : Function.Injective mm)
    (hmm : ∀ x, 1 ≤ mm x ∧ ¬ ringChar Fq ∣ mm x)
    (D : ℕ) (c : (Σ _ : κ, T) × ℕ → RatFunc M) (hfix : ∀ y, sigB Fq M s (c y) = c y)
    (hne : ∃ y ∈ (Finset.univ : Finset (Σ _ : κ, T)) ×ˢ Finset.range D, c y ≠ 0)
    (g : RatFunc M) :
    ∑ y ∈ (Finset.univ : Finset (Σ _ : κ, T)) ×ˢ Finset.range D,
        c y * dRF Fq M (ρ y.1.1) (s / ρ y.1.1) (mm y.1.2) ^ (ringChar Fq ^ y.2) ≠
      sigB Fq M s g - g := by
  classical
  intro heq
  set p := ringChar Fq with hp_def
  haveI hpF : Fact p.Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : CharP M p := charP_M (Fq := Fq) (M := M)
  haveI : CharP (RatFunc M) p :=
    (RingHom.charP_iff_charP (algebraMap M (RatFunc M)) p).mp inferInstance
  have hbij := frobQ_bijective (Fq := Fq) (M := M) s
  set q := Fintype.card Fq with hq_def
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq2 : 2 ≤ q ^ s := Nat.one_lt_pow hs.ne' hq1
  set θ := theta Fq M with hθ_def
  have hθ0 : θ ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [CinfField.norm_theta, norm_zero] at this
    have : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
    linarith
  have hqinj : ∀ a b : ℕ, θ ^ (q ^ a) = θ ^ (q ^ b) → a = b := fun a b h =>
    Nat.pow_right_injective hq1 (zg_theta_pow_inj (Fq := Fq) (M := M) h)
  set Y := (Finset.univ : Finset (Σ _ : κ, T)) ×ˢ Finset.range D with hY
  let val : (Σ _ : κ, T) × ℕ → ℕ := fun y => mm y.1.2 * p ^ y.2
  set Sy := Y.filter (fun y => c y ≠ 0) with hSy_def
  have hSy : Sy.Nonempty := by
    obtain ⟨y, hy, hc⟩ := hne
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hc⟩⟩
  obtain ⟨ym, hymS, hymax⟩ := Finset.exists_max_image Sy val hSy
  set Smax := Sy.filter (fun y => val y = val ym) with hSmax_def
  have hSmax : Smax.Nonempty := ⟨ym, Finset.mem_filter.mpr ⟨hymS, rfl⟩⟩
  obtain ⟨y0, hy0S, hy0min⟩ := Finset.exists_min_image Smax (fun y => ρ y.1.1) hSmax
  have hy0Sy : y0 ∈ Sy := (Finset.mem_filter.mp hy0S).1
  have hy0Y : y0 ∈ Y := (Finset.mem_filter.mp hy0Sy).1
  have hc0 : c y0 ≠ 0 := (Finset.mem_filter.mp hy0Sy).2
  have hval0 : val y0 = val ym := (Finset.mem_filter.mp hy0S).2
  have huniq : ∀ y ∈ Smax, y.1.2 = y0.1.2 ∧ y.2 = y0.2 := by
    intro y hy
    have h1 : val y = val y0 := (Finset.mem_filter.mp hy).2.trans hval0.symm
    obtain ⟨hm, hv⟩ := D6a.pow_unique_of_not_dvd p hpF.out _ _ _ _ (hmm _).2 (hmm _).2 h1
    exact ⟨hmminj hm, hv⟩
  set k0 := y0.1.1 with hk0
  set j : ℕ := if ρ k0 < s then ρ k0 else 0 with hj_def
  set l0 : ℕ := if ρ k0 < s then 1 else 0 with hl0_def
  have hjl : ρ k0 * l0 = j := by
    simp only [hj_def, hl0_def]; split_ifs <;> simp
  have hρs : ∀ k, ρ k ≤ s := fun k => Nat.le_of_dvd hs (hdvd k)
  have hl0 : l0 < s / ρ k0 := by
    by_cases h : ρ k0 < s
    · simp only [hl0_def, if_pos h]
      obtain ⟨t, ht⟩ := hdvd k0
      rw [ht, Nat.mul_div_cancel_left _ (hρ k0)]
      by_contra h2
      have : t ≤ 1 := by omega
      have : ρ k0 * t ≤ ρ k0 := by nlinarith
      omega
    · simp only [hl0_def, if_neg h]
      exact Nat.div_pos (hρs k0) (hρ k0)
  have hjs : j < s := by
    simp only [hj_def]; split_ifs with h
    · exact h
    · exact hs
  set θ' := θ ^ (q ^ j) with hθ'_def
  have hθ'0 : θ' ≠ 0 := pow_ne_zero _ hθ0
  have hθ'N : ∀ N : ℕ, 1 ≤ N → θ' ^ N ≠ 1 := by
    intro N hN h
    have h2 : θ ^ (q ^ j * N) = θ ^ 0 := by rw [pow_mul, h, pow_zero]
    have := zg_theta_pow_inj (Fq := Fq) (M := M) h2
    have : 0 < q ^ j * N := Nat.mul_pos (pow_pos (by omega) _) hN
    omega
  -- index set of the expanded sum
  let S : Finset (Σ _ : (Σ _ : κ, T) × ℕ, ℕ) := Y.sigma (fun y => Finset.range (s / ρ y.1.1))
  let β : (Σ _ : (Σ _ : κ, T) × ℕ, ℕ) → M := fun z => θ ^ ((q ^ ρ z.1.1.1) ^ z.2)
  have hβexp : ∀ z, β z = θ ^ (q ^ (ρ z.1.1.1 * z.2)) := fun z => by
    simp only [β, ← pow_mul]
  have hzlt : ∀ z ∈ S, ρ z.1.1.1 * z.2 < s := by
    intro z hz
    have hl := Finset.mem_range.mp (Finset.mem_sigma.mp hz).2
    calc ρ z.1.1.1 * z.2 < ρ z.1.1.1 * (s / ρ z.1.1.1) :=
          Nat.mul_lt_mul_of_pos_left hl (hρ _)
      _ = s := Nat.mul_div_cancel' (hdvd _)
  let i0 : (Σ _ : (Σ _ : κ, T) × ℕ, ℕ) := ⟨y0, l0⟩
  have hi0S : i0 ∈ S := Finset.mem_sigma.mpr ⟨hy0Y, Finset.mem_range.mpr hl0⟩
  have hβ0 : β i0 = θ' := by rw [hβexp]; exact congrArg (fun e => θ ^ (q ^ e)) hjl
  have hγ : ∀ z : (Σ _ : (Σ _ : κ, T) × ℕ, ℕ), ∃ P R : Polynomial M, R ≠ 0 ∧
      P.map (frobQ Fq M s) = P ∧ R.map (frobQ Fq M s) = R ∧
      c z.1 = algebraMap (Polynomial M) (RatFunc M) P /
        algebraMap (Polynomial M) (RatFunc M) R := by
    intro z
    obtain ⟨h1, h2⟩ := zg_fixed_numden (Fq := Fq) (M := M) s (c z.1) (hfix z.1)
    exact ⟨_, _, RatFunc.denom_ne_zero _, h1, h2, (RatFunc.num_div_denom _).symm⟩
  have hφq : ∀ x, frobQ Fq M s x = x ^ (q ^ s) := fun x => frobQ_apply s x
  have hβ : ∀ z ∈ S, ∀ ℓ : ℤ, ℓ ≠ 0 → β z ≠ D6a.alphaOrb (frobQ Fq M s) hbij θ' ℓ := by
    intro z hz ℓ hℓ h
    have he := hzlt z hz
    rcases lt_or_gt_of_ne hℓ with hneg | hpos
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, ℓ + n = 0 ∧ 1 ≤ n := ⟨(-ℓ).toNat, by omega, by omega⟩
      have h1 := D6a.alphaOrb_natAdd (frobQ Fq M s) hbij (q ^ s) hφq θ' ℓ n
      rw [hn.1, D6a.alphaOrb_zero, ← h, hβexp, hθ'_def, ← pow_mul, ← pow_mul, ← pow_add] at h1
      have := hqinj _ _ h1
      have : s ≤ s * n := Nat.le_mul_of_pos_right s hn.2
      omega
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, ℓ = 0 + n ∧ 1 ≤ n := ⟨ℓ.toNat, by omega, by omega⟩
      have h1 := D6a.alphaOrb_natAdd (frobQ Fq M s) hbij (q ^ s) hφq θ' 0 n
      rw [← hn.1, D6a.alphaOrb_zero, ← h, hβexp, hθ'_def, ← pow_mul, ← pow_mul, ← pow_add] at h1
      have := hqinj _ _ h1
      have : s ≤ s * n := Nat.le_mul_of_pos_right s hn.2
      omega
  have hother : ∀ z ∈ S, z ≠ i0 → β z = θ' →
      c z.1 = 0 ∨ mm z.1.1.2 * p ^ z.1.2 < mm i0.1.1.2 * p ^ i0.1.2 := by
    intro z hz hzne hb
    by_cases hc : c z.1 = 0
    · exact Or.inl hc
    right
    have hzY : z.1 ∈ Y := (Finset.mem_sigma.mp hz).1
    have hzSy : z.1 ∈ Sy := Finset.mem_filter.mpr ⟨hzY, hc⟩
    have hle : val z.1 ≤ val ym := hymax _ hzSy
    rcases lt_or_eq_of_le hle with hlt | heqL
    · change val z.1 < val y0
      rw [hval0]; exact hlt
    · exfalso
      have hzmax : z.1 ∈ Smax := Finset.mem_filter.mpr ⟨hzSy, heqL⟩
      obtain ⟨hx, hv⟩ := huniq _ hzmax
      have hmin : ρ k0 ≤ ρ z.1.1.1 := hy0min _ hzmax
      have hexp : ρ z.1.1.1 * z.2 = j := by
        rw [hβexp, hθ'_def] at hb
        exact hqinj _ _ hb
      have hk : z.1.1.1 = k0 ∧ z.2 = l0 := by
        have hpos0 := hρ k0
        have hposz := hρ z.1.1.1
        by_cases h : ρ k0 < s
        · rw [hj_def, if_pos h] at hexp
          have hl1 : z.2 = 1 := by
            rcases Nat.lt_or_ge z.2 2 with h2 | h2
            · interval_cases hz2 : z.2
              · simp at hexp; omega
              · rfl
            · nlinarith
          rw [hl1, mul_one] at hexp
          exact ⟨hinj hexp, by rw [hl1, hl0_def, if_pos h]⟩
        · rw [hj_def, if_neg h] at hexp
          have hl : z.2 = 0 := by
            rcases mul_eq_zero.mp hexp with h0 | h0
            · omega
            · exact h0
          have : ρ z.1.1.1 = ρ k0 := by have := hρs z.1.1.1; omega
          exact ⟨hinj this, by rw [hl, hl0_def, if_neg h]⟩
      apply hzne
      have h1 : z.1 = y0 := Prod.ext (Sigma.ext hk.1 (heq_of_eq hx)) hv
      exact Sigma.ext h1 (heq_of_eq hk.2)
  have hcore := zg_core (frobQ Fq M s) hbij (q ^ s) hq2 hφq θ' hθ'0 hθ'N p S β
    (fun z => c z.1) (fun z => mm z.1.1.2) (fun z => z.1.2) hγ hβ i0 hi0S hβ0 hc0
    (hmm _).1 hother g
  apply hcore
  rw [← zg_sigB_eq_sigT, ← heq, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [D6a.term, D6a.Dinv, dRF, β]
  rw [Finset.mul_sum, sum_pow_char_pow, Finset.mul_sum]

end Concrete

/-! ### Assembly of `prop:zeroth` (PB-F1) -/

section AssemblyF1

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

/-- `Frac M⟨t⟩` as a subfield of `M((t))`. -/
noncomputable def fracR [IsUltrametricDist M] : Subfield (LaurentSeries M) where
  carrier := {g | IsFracRestricted g}
  zero_mem' := ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
    one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, PowerSeries.isRestricted_one 1, PowerSeries.isRestricted_one 1,
    one_ne_zero, by simp⟩
  neg_mem' := fun {g} hg => by
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := hg
    exact ⟨-a, b, ha.neg, hb, hb0, by rw [neg_mul, hab, map_neg]⟩
  add_mem' := fun {g₁ g₂} hg₁ hg₂ => by
    obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ := hg₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ := hg₂
    exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, (ha₁.mul hb₂).add (ha₂.mul hb₁), hb₁.mul hb₂,
        mul_ne_zero hb₁0 hb₂0, by
          rw [map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
  mul_mem' := fun {g₁ g₂} hg₁ hg₂ => by
    obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ := hg₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ := hg₂
    exact ⟨a₁ * a₂, b₁ * b₂, ha₁.mul ha₂, hb₁.mul hb₂, mul_ne_zero hb₁0 hb₂0, by
        rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
  inv_mem' := fun {g} hg => by
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := hg
    by_cases hg : g = 0
    · subst hg
      exact ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
        one_ne_zero, by simp⟩
    · have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hab
        have hbo : HahnSeries.ofPowerSeries ℤ M b ≠ 0 :=
          fun h => hb0 (HahnSeries.ofPowerSeries_injective (by
            rw [h, (HahnSeries.ofPowerSeries ℤ M).map_zero]))
        exact (mul_eq_zero.mp hab).elim hg hbo
      refine ⟨b, a, hb, ha, ha0, ?_⟩
      rw [← hab, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

lemma isRestricted_poly (P : Polynomial M) : PowerSeries.IsRestricted 1 (P : PowerSeries M) := by
  rw [PowerSeries.isRestricted_iff']
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop P.natDegree] with m hm
  simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hm]

lemma rat_mem_fracR [IsUltrametricDist M] (r : RatFunc M) :
    algebraMap (RatFunc M) (LaurentSeries M) r ∈ fracR (M := M) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial M) r
  have hq_ne_poly : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqps : (q : PowerSeries M) ≠ 0 := by
    intro h0
    apply hq_ne_poly
    apply Polynomial.coe_injective
    simpa using h0
  refine ⟨(p : PowerSeries M), (q : PowerSeries M), isRestricted_poly p, isRestricted_poly q,
    hqps, ?_⟩
  have hp := D6a.algebraMap_poly_laurent (K := M) p
  have hq' := D6a.algebraMap_poly_laurent (K := M) q
  have hq_ne : algebraMap (Polynomial M) (RatFunc M) q ≠ 0 :=
    fun h0 => hq_ne_poly (IsFractionRing.injective (Polynomial M) (RatFunc M)
      (by rw [map_zero]; exact h0))
  rw [← hq', ← hp, ← map_mul, div_mul_cancel₀ _ hq_ne]

lemma fSeries_mem_fracR [IsUltrametricDist M] (r : ℕ) (hr : 0 < r) (u : M) :
    HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) ∈
      fracR (M := M) :=
  ⟨_, 1, fSeries_isRestricted (Fq := Fq) r hr u, PowerSeries.isRestricted_one 1, one_ne_zero,
    by simp⟩

lemma aRF_ne_zero (r m : ℕ) : aRF Fq M r m ≠ 0 := by
  intro h0
  have : aPoly (Fq := Fq) (K := M) r m = 0 :=
    IsFractionRing.injective (Polynomial M) (RatFunc M) (by rw [map_zero]; exact h0)
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _) this

lemma bRF_of_expVal_eq_zero (r m : ℕ) (hr : 0 < r) (u : M)
    (hu : (carlitzRankData (Fq := Fq) (K := M) r hr).expVal u = 0) : bRF Fq r m hr u = 0 := by
  unfold bRF
  rw [hu]
  have : ∀ j : ℕ, (0 : M) ^ ((Fintype.card Fq ^ r) ^ j) = 0 := fun j =>
    zero_pow (pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero))
  simp [this]

lemma fSeries_ofPS_ne_zero (r : ℕ) (hr : 0 < r) (u : M) (hu : u ≠ 0) :
    HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) ≠ 0 := by
  intro h0
  apply hu
  refine eq_zero_of_fSeries_rat_rank (Fq := Fq) (K := M) r hr u 0 1 one_ne_zero ?_
  have h1 : (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u = 0 :=
    HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  rw [h1]; simp

/-- The block equivalence `(Σ k, Fin (n k + 1)) ≃ κ ⊕ Σ k, Fin (n k)`. -/
def blockEquiv {κ : Type*} (n : κ → ℕ) : (Σ k, Fin (n k + 1)) ≃ κ ⊕ (Σ k, Fin (n k)) where
  toFun x := Fin.cases (Sum.inl x.1) (fun j => Sum.inr ⟨x.1, j⟩) x.2
  invFun y := Sum.elim (fun k => ⟨k, 0⟩) (fun x => ⟨x.1, x.2.succ⟩) y
  left_inv := by
    rintro ⟨k, i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  right_inv := by
    rintro (k | ⟨k, j⟩)
    · rfl
    · simp

/-- The normalisation step after `exists_relation_of_dependent` (proof of `prop:zeroth`):
by `lem:weights`, all nonzero coefficients sit in one block `k0` and one `p`-power `P = p^{e}`,
and after dividing by one of them the coefficients are `σ`-fixed. -/
theorem normalize_relation {κ : Type*} [Fintype κ] {T : κ → Type*} [∀ k, Fintype (T k)]
    (p : ℕ) [hp : Fact p.Prime] (σ : RatFunc M →+* RatFunc M) (A : κ → RatFunc M)
    (hA : ∀ k, A k ≠ 0)
    (hw : ∀ (γ δ : κ →₀ ℕ) (h : RatFunc M), h ≠ 0 →
      (γ.prod fun v k => A v ^ k) * σ h = (δ.prod fun v k => A v ^ k) * h → γ = δ)
    (β : (Σ k, T k) → RatFunc M) (D : ℕ) (e : (Σ k, T k) × ℕ → RatFunc M) (z g : RatFunc M)
    (hne : ∃ x ∈ (Finset.univ : Finset (Σ k, T k)) ×ˢ Finset.range D, e x ≠ 0)
    (heig : ∀ x, A x.1.1 ^ (p ^ x.2) * σ (e x) = z * e x)
    (hsum : ∑ x ∈ (Finset.univ : Finset (Σ k, T k)) ×ˢ Finset.range D,
        σ (e x) * β x.1 ^ (p ^ x.2) = σ g - z * g) :
    ∃ (k0 : κ) (v : ℕ) (c : T k0 → RatFunc M) (g' : RatFunc M), (∃ j, c j ≠ 0) ∧
      (∀ j, σ (c j) = c j) ∧
      ∑ j, c j * β ⟨k0, j⟩ ^ (p ^ v) = σ g' - A k0 ^ (p ^ v) * g' := by
  classical
  obtain ⟨x0, hx0S, hx0⟩ := hne
  obtain ⟨⟨k0, j0⟩, v0⟩ := x0
  have hσinj : Function.Injective σ := σ.injective
  have hσe0 : σ (e (⟨k0, j0⟩, v0)) ≠ 0 := fun h0 => hx0 (hσinj (by rw [h0, map_zero]))
  have hz : z ≠ 0 := by
    intro h0
    have := heig (⟨k0, j0⟩, v0)
    rw [h0, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero _ (hA k0)) hσe0 this
  set e0 := e (⟨k0, j0⟩, v0) with he0
  have hv0 : v0 < D := (Finset.mem_product.mp hx0S).2 |> Finset.mem_range.mp
  -- All nonzero coefficients sit in block `k0` at the `p`-power `p^{v0}`.
  have hloc : ∀ x, e x ≠ 0 → x.1.1 = k0 ∧ x.2 = v0 := by
    intro x hx
    have hh : e x / e0 ≠ 0 := div_ne_zero hx hx0
    have heq : (Finsupp.single x.1.1 (p ^ x.2)).prod (fun v k => A v ^ k) * σ (e x / e0) =
        (Finsupp.single k0 (p ^ v0)).prod (fun v k => A v ^ k) * (e x / e0) := by
      rw [Finsupp.prod_single_index (h := fun v k => A v ^ k) (pow_zero _),
        Finsupp.prod_single_index (h := fun v k => A v ^ k) (pow_zero _), map_div₀]
      field_simp
      have h1 := heig x
      have h2 := heig (⟨k0, j0⟩, v0)
      linear_combination e0 * h1 - e x * h2
    have := hw _ _ _ hh heq
    rw [Finsupp.single_eq_single_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, Nat.pow_right_injective hp.out.two_le h2⟩
    · exact absurd h1 (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨k0, v0, fun j => e (⟨k0, j⟩, v0) / e0, g / e0, ⟨j0, div_ne_zero hx0 hx0⟩,
    fun j => ?_, ?_⟩
  · rw [map_div₀]
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero (p ^ v0) (hA k0))
    have h1 := heig (⟨k0, j⟩, v0)
    have h2 := heig (⟨k0, j0⟩, v0)
    simp only at h1 h2
    linear_combination e0 * h1 - e (⟨k0, j⟩, v0) * h2
  · -- Reindex the sum to the block `k0` at level `v0`.
    let Fx : (Σ k, T k) × ℕ → RatFunc M := fun x => σ (e x) * β x.1 ^ (p ^ x.2)
    have hsub : (Finset.univ.image (fun j : T k0 => ((⟨k0, j⟩ : Σ k, T k), v0))) ⊆
        (Finset.univ : Finset (Σ k, T k)) ×ˢ Finset.range D := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hv0⟩
    have hsum' : ∑ j : T k0, σ (e (⟨k0, j⟩, v0)) * β ⟨k0, j⟩ ^ (p ^ v0) = σ g - z * g := by
      rw [← hsum]
      change ∑ j : T k0, Fx (⟨k0, j⟩, v0) = ∑ x ∈ _, Fx x
      rw [← Finset.sum_subset hsub, Finset.sum_image]
      · intro a _ b _ hab
        simpa using hab
      · intro x _ hx
        by_cases hex : e x = 0
        · simp [Fx, hex]
        · exfalso
          apply hx
          obtain ⟨h1, h2⟩ := hloc x hex
          obtain ⟨⟨k, j⟩, w⟩ := x
          simp only at h1 h2
          subst h1 h2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hrat : ∀ j : T k0, e (⟨k0, j⟩, v0) / e0 * σ e0 = σ (e (⟨k0, j⟩, v0)) := by
      intro j
      field_simp
      apply mul_left_cancel₀ (pow_ne_zero (p ^ v0) (hA k0))
      have h1 := heig (⟨k0, j⟩, v0)
      have h2 := heig (⟨k0, j0⟩, v0)
      simp only at h1 h2
      linear_combination e (⟨k0, j⟩, v0) * h2 - e0 * h1
    apply mul_right_cancel₀ hσe0
    rw [Finset.sum_mul]
    have : ∀ j : T k0, e (⟨k0, j⟩, v0) / e0 * β ⟨k0, j⟩ ^ (p ^ v0) * σ e0 =
        σ (e (⟨k0, j⟩, v0)) * β ⟨k0, j⟩ ^ (p ^ v0) := fun j => by
      rw [← hrat j]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, hsum', map_div₀]
    have h2 := heig (⟨k0, j0⟩, v0)
    simp only at h2
    field_simp
    linear_combination g * h2

set_option maxHeartbeats 1600000 in
/-- PB-F1 (`prop:zeroth`) for blocks of distinct ranks, from the abstract core and the leaves. -/
theorem zeroth_multiRank_core {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (n : κ → ℕ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (u : ∀ k, Fin (n k) → M)
    (hli : ∀ k, LinearIndependent (carlitzKr Fq M (ρ k)) (Fin.cons (π k) (u k) : Fin (n k + 1) → M)) :
    AlgebraicIndependent (RatFunc M) (fun x : (Σ k, Fin (n k + 1)) =>
      (HahnSeries.ofPowerSeries ℤ M
        ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries
          ((Fin.cons (π x.1) (u x.1) : Fin (n x.1 + 1) → M) x.2)) : LaurentSeries M)) := by
  classical
  -- Setup: `s = lcm ρ`, `p`, `σ = σ_Q`.
  set s : ℕ := Finset.univ.lcm ρ with hs_def
  have hdvd : ∀ k, ρ k ∣ s := fun k => Finset.dvd_lcm (Finset.mem_univ k)
  have hs : 0 < s := by
    rw [Nat.pos_iff_ne_zero, hs_def, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact (hρ k).ne' hk
  have hsk : ∀ k, ρ k * (s / ρ k) = s := fun k => Nat.mul_div_cancel' (hdvd k)
  set p := ringChar Fq with hp_def
  haveI hpF : Fact p.Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : CharP M p := charP_M (Fq := Fq) (M := M)
  haveI : CharP (RatFunc M) p :=
    (RingHom.charP_iff_charP (algebraMap M (RatFunc M)) p).mp inferInstance
  let σ := sigB Fq M s
  let σF := sigL Fq M s
  let ι := algebraMap (RatFunc M) (LaurentSeries M)
  let A : κ → RatFunc M := fun k => aRF Fq M (ρ k) (s / ρ k)
  let ω : κ → LaurentSeries M := fun k =>
    HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (π k))
  let y : (Σ k, Fin (n k)) → LaurentSeries M := fun x =>
    HahnSeries.ofPowerSeries ℤ M
      ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (u x.1 x.2))
  let β : (Σ k, Fin (n k)) → RatFunc M := fun x => bRF Fq (ρ x.1) (s / ρ x.1) (hρ x.1) (u x.1 x.2)
  have hfrob : ∀ k (w : M), σF (HahnSeries.ofPowerSeries ℤ M
      ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries w)) =
      ι (A k) * HahnSeries.ofPowerSeries ℤ M
        ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries w) +
      ι (bRF Fq (ρ k) (s / ρ k) (hρ k) w) := by
    intro k w
    have h := frob_fSeries (Fq := Fq) (M := M) (ρ k) (s / ρ k) (hρ k) w
    rw [hsk k] at h
    exact h
  have hω : ∀ k, σF (ω k) = ι (A k) * ω k := by
    intro k
    rw [hfrob k (π k), bRF_of_expVal_eq_zero _ _ _ _ (hπ k).2, map_zero, add_zero]
  have hy : ∀ x, σF (y x) = ι (A x.1) * y x + ι (β x) := fun x => hfrob x.1 (u x.1 x.2)
  have hω0 : ∀ k, ω k ≠ 0 := fun k => fSeries_ofPS_ne_zero _ _ _ (hπ k).1
  have hσF : ∀ b, σF (ι b) = ι (σ b) := fun b => sigL_algebraMap s b
  have hA : ∀ k, A k ≠ 0 := fun k => aRF_ne_zero _ _
  have hw : ∀ (γ δ : κ →₀ ℕ) (h : RatFunc M), h ≠ 0 →
      (γ.prod fun v k => A v ^ k) * σ h = (δ.prod fun v k => A v ^ k) * h → γ = δ :=
    fun γ δ h hh heq => weights_rf ρ hρ hinj s hs hdvd γ δ h hh heq
  -- Reduce to the `κ ⊕ Σ k, Fin (n k)` indexing.
  have hcomp : (Sum.elim ω y) ∘ (blockEquiv n) = (fun x : (Σ k, Fin (n k + 1)) =>
      (HahnSeries.ofPowerSeries ℤ M
        ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries
          ((Fin.cons (π x.1) (u x.1) : Fin (n x.1 + 1) → M) x.2)) : LaurentSeries M)) := by
    funext ⟨k, i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  rw [← hcomp, algebraicIndependent_equiv]
  by_contra hdep
  obtain ⟨D, e, z, g, hne, heig, hsum⟩ :=
    exists_relation_of_dependent (B := RatFunc M) (F := LaurentSeries M) (V0 := κ)
      (V1 := Σ k, Fin (n k)) p σ σF hσF A (fun x => A x.1) β hA (fun x => hA x.1) hw
      ω hω0 hω y hy hdep
  obtain ⟨k0, v, c, g', hc, hcfix, hrel⟩ :=
    normalize_relation (T := fun k => Fin (n k)) p σ A hA hw β D e z g hne heig hsum
  -- Peel the `p`-power.
  obtain ⟨c', hc', hc'fix, g'', hrel'⟩ :=
    peel_p_pow p σ RatFunc.X
      (by
        have := sigB_algebraMap_poly (Fq := Fq) (M := M) s Polynomial.X
        simpa [RatFunc.algebraMap_X] using this)
      (ratFunc_p_exp (Fq := Fq)) (ratFunc_p_exp_unique (Fq := Fq))
      (fun j => β ⟨k0, j⟩) (A k0) v c hc hcfix g' hrel
  -- `Ψ = ∑ c'_j f_j - g''` satisfies `σ Ψ = a Ψ`.
  let Ψ : LaurentSeries M := (∑ j, ι (c' j) * y ⟨k0, j⟩) - ι g''
  have hσΨ : σF Ψ = ι (A k0) * Ψ := by
    have h1 : σF (∑ j, ι (c' j) * y ⟨k0, j⟩) =
        ι (A k0) * (∑ j, ι (c' j) * y ⟨k0, j⟩) + ι (∑ j, c' j * β ⟨k0, j⟩) := by
      rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hσF, hc'fix, hy, map_mul]
      ring
    simp only [Ψ, map_sub, h1, hσF, hrel', map_sub, map_mul]
    ring
  have hιA : ι (A k0) ≠ 0 := fun h0 => hA k0 ((RingHom.injective ι) (by rw [map_zero]; exact h0))
  have hfixq : σF (Ψ / ω k0) = Ψ / ω k0 := by
    rw [map_div₀, hσΨ, hω, mul_div_mul_left _ _ hιA]
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  have hmem : IsFracRestricted (Ψ / ω k0) := by
    have hΨ : Ψ ∈ fracR (M := M) := by
      refine Subfield.sub_mem _ (Subfield.sum_mem _ fun j _ => ?_) (rat_mem_fracR g'')
      exact Subfield.mul_mem _ (rat_mem_fracR _) (fSeries_mem_fracR _ _ _)
    exact Subfield.div_mem _ hΨ (fSeries_mem_fracR _ _ _)
  obtain ⟨r, hrfix, hr⟩ := fixed_frac s hs _ hmem hfixq
  -- The vector `(-r, c')` contradicts `no_fixed_relation`.
  refine no_fixed_relation (Fq := Fq) (M := M) (ρ k0) (hρ k0) s hs (hdvd k0)
    (Fin.cons (π k0) (u k0)) (hli k0) (Fin.cons (-r) c') ?_ ?_ g'' ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [map_neg, hrfix]
    · simp only [Fin.cons_succ]; exact hc'fix j
  · obtain ⟨j, hj⟩ := hc'
    exact ⟨j.succ, by simpa using hj⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hΨeq : Ψ = ι r * ω k0 := by
      rw [← hr, div_mul_cancel₀ _ (hω0 k0)]
    have : (∑ j, ι (c' j) * y ⟨k0, j⟩) = ι r * ω k0 + ι g'' := by
      rw [← hΨeq]; simp [Ψ]
    change ι (-r) * ω k0 + ∑ j, ι (c' j) * y ⟨k0, j⟩ = ι g''
    rw [this, map_neg]
    ring

end AssemblyF1

/-! ### Assembly of `lem:ghost`(b) (PB-F2) -/

section AssemblyF2

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

/-- Normalisation for `lem:ghost`(b): with all multipliers `α = 1`, dividing by one nonzero
coefficient makes the coefficients `σ`-fixed and turns `σ g - z g` into `σ g' - g'`. -/
theorem normalize_ghost {V : Type*} [Fintype V] (p : ℕ) (σ : RatFunc M →+* RatFunc M)
    (β : V → RatFunc M) (D : ℕ) (e : V × ℕ → RatFunc M) (z g : RatFunc M)
    (hne : ∃ x ∈ (Finset.univ : Finset V) ×ˢ Finset.range D, e x ≠ 0)
    (heig : ∀ x, (fun _ => (1 : RatFunc M)) x.1 ^ (p ^ x.2) * σ (e x) = z * e x)
    (hsum : ∑ x ∈ (Finset.univ : Finset V) ×ˢ Finset.range D,
        σ (e x) * β x.1 ^ (p ^ x.2) = σ g - z * g) :
    ∃ (c : V × ℕ → RatFunc M) (g' : RatFunc M),
      (∃ x ∈ (Finset.univ : Finset V) ×ˢ Finset.range D, c x ≠ 0) ∧ (∀ x, σ (c x) = c x) ∧
      ∑ x ∈ (Finset.univ : Finset V) ×ˢ Finset.range D, c x * β x.1 ^ (p ^ x.2) =
        σ g' - g' := by
  obtain ⟨x0, hx0S, hx0⟩ := hne
  have hσe : ∀ x, σ (e x) = z * e x := fun x => by simpa using heig x
  have hσe0 : σ (e x0) ≠ 0 := fun h0 => hx0 (σ.injective (by rw [h0, map_zero]))
  have hz : z ≠ 0 := fun h0 => hσe0 (by rw [hσe, h0, zero_mul])
  have hratio : ∀ x, e x / e x0 = σ (e x) / σ (e x0) := fun x => by
    rw [hσe, hσe]; field_simp
  refine ⟨fun x => e x / e x0, g / e x0, ⟨x0, hx0S, div_ne_zero hx0 hx0⟩, fun x => ?_, ?_⟩
  · rw [map_div₀, ← hratio]
  · simp only [hratio, div_mul_eq_mul_div, ← Finset.sum_div, hsum, map_div₀]
    rw [hσe x0]
    field_simp

/-- The block equivalence `(Σ _ : κ, Option T) ≃ κ ⊕ Σ _ : κ, T`. -/
def optEquiv (κ T : Type*) : (Σ _ : κ, Option T) ≃ κ ⊕ (Σ _ : κ, T) where
  toFun x := Option.elim x.2 (Sum.inl x.1) (fun m => Sum.inr ⟨x.1, m⟩)
  invFun y := Sum.elim (fun k => ⟨k, none⟩) (fun x => ⟨x.1, some x.2⟩) y
  left_inv := by
    rintro ⟨k, (_ | m)⟩ <;> rfl
  right_inv := by
    rintro (k | ⟨k, m⟩) <;> rfl

set_option maxHeartbeats 1600000 in
/-- PB-F2 (`lem:ghost`(b), all ranks), from the abstract core and the leaves. -/
theorem ghost_multiRank_core {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (N : ℕ) :
    AlgebraicIndependent (RatFunc M)
      (fun x : (Σ _ : κ, Option {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1}) =>
        (Option.elim' (HahnSeries.ofPowerSeries ℤ M
          ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1)))
          (fun m : {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1} =>
            logCoord ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1))
              m.1.1) : Option {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1} →
                LaurentSeries M) x.2) := by
  classical
  set s : ℕ := Finset.univ.lcm ρ with hs_def
  have hdvd : ∀ k, ρ k ∣ s := fun k => Finset.dvd_lcm (Finset.mem_univ k)
  have hs : 0 < s := by
    rw [Nat.pos_iff_ne_zero, hs_def, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact (hρ k).ne' hk
  have hsk : ∀ k, ρ k * (s / ρ k) = s := fun k => Nat.mul_div_cancel' (hdvd k)
  set p := ringChar Fq with hp_def
  haveI hpF : Fact p.Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : CharP M p := charP_M (Fq := Fq) (M := M)
  haveI : CharP (RatFunc M) p :=
    (RingHom.charP_iff_charP (algebraMap M (RatFunc M)) p).mp inferInstance
  have hpM : ringChar M = p := ringChar.eq M p
  let T := {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1}
  let σ := sigB Fq M s
  let σF := sigL Fq M s
  let ι := algebraMap (RatFunc M) (LaurentSeries M)
  let A : κ → RatFunc M := fun k => aRF Fq M (ρ k) (s / ρ k)
  let ω : κ → LaurentSeries M := fun k =>
    HahnSeries.ofPowerSeries ℤ M ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (π k))
  let y : (Σ _ : κ, T) → LaurentSeries M := fun x =>
    logCoord ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1)) x.2.1.1
  let β : (Σ _ : κ, T) → RatFunc M := fun x => dRF Fq M (ρ x.1) (s / ρ x.1) x.2.1.1
  have hω : ∀ k, σF (ω k) = ι (A k) * ω k := by
    intro k
    have h := frob_fSeries (Fq := Fq) (M := M) (ρ k) (s / ρ k) (hρ k) (π k)
    rw [hsk k, bRF_of_expVal_eq_zero _ _ _ _ (hπ k).2, map_zero, add_zero] at h
    exact h
  have hy : ∀ x, σF (y x) = ι ((fun _ => (1 : RatFunc M)) x) * y x + ι (β x) := by
    intro x
    have h := logCoord_frob_multi (Fq := Fq) (M := M) (ρ x.1) (s / ρ x.1) (hρ x.1) (π x.1)
      (hπ x.1).1 (hπ x.1).2 x.2.1.1 x.2.2.1
    rw [hsk x.1] at h
    rw [map_one, one_mul]
    exact h
  have hω0 : ∀ k, ω k ≠ 0 := fun k => fSeries_ofPS_ne_zero _ _ _ (hπ k).1
  have hσF : ∀ b, σF (ι b) = ι (σ b) := fun b => sigL_algebraMap s b
  have hA : ∀ k, A k ≠ 0 := fun k => aRF_ne_zero _ _
  have hw : ∀ (γ δ : κ →₀ ℕ) (h : RatFunc M), h ≠ 0 →
      (γ.prod fun v k => A v ^ k) * σ h = (δ.prod fun v k => A v ^ k) * h → γ = δ :=
    fun γ δ h hh heq => weights_rf ρ hρ hinj s hs hdvd γ δ h hh heq
  have hcomp : (Sum.elim ω y) ∘ (optEquiv κ T) =
      (fun x : (Σ _ : κ, Option T) =>
        (Option.elim' (HahnSeries.ofPowerSeries ℤ M
          ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1)))
          (fun m : T =>
            logCoord ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1))
              m.1.1) : Option T → LaurentSeries M) x.2) := by
    funext ⟨k, m⟩
    cases m <;> rfl
  rw [← hcomp, algebraicIndependent_equiv]
  by_contra hdep
  obtain ⟨D, e, z, g, hne, heig, hsum⟩ :=
    exists_relation_of_dependent (B := RatFunc M) (F := LaurentSeries M) (V0 := κ)
      (V1 := Σ _ : κ, T) p σ σF hσF A (fun _ => 1) β hA (fun _ => one_ne_zero) hw
      ω hω0 hω y hy hdep
  obtain ⟨c, g', hc, hcfix, hrel⟩ := normalize_ghost p σ β D e z g hne heig hsum
  exact ghost_no_identity_multi (Fq := Fq) (M := M) ρ hρ hinj s hs hdvd (T := T)
    (fun m => m.1.1) (fun a b h => Subtype.ext (Fin.ext h))
    (fun m => ⟨m.2.1, by rw [← hp_def, ← hpM]; exact m.2.2⟩) D c hcfix hc g' hrel

end AssemblyF2

end MRZ

end DenisAxSchanuel
