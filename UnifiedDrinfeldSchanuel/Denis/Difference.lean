module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Difference-algebra lemmas of Kolchin–Ostrowski type (split of D6, `lem:ghost`(b))

Setting: a field `E` with an automorphism `σ`, a `σ`-stable subfield `B` (here `K(t)`), and a
subfield `Kc ⊆ B` containing every `σ`-fixed element of `E` (here `𝔽_q(t)`, by D1).
-/

namespace DenisAxSchanuel

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-- Leading term of a variable under translation by constants. -/
private lemma leadTerm_translate_var {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (i : ι) :
    m.leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) (MvPolynomial.X i)) =
      MvPolynomial.X i := by
  rw [MvPolynomial.aeval_X]
  change MvPolynomial.monomial (m.degree (MvPolynomial.X i + MvPolynomial.C (dB i)))
      (m.leadingCoeff (MvPolynomial.X i + MvPolynomial.C (dB i))) = MvPolynomial.X i
  rw [m.degree_X_add_C]
  have hlc : m.leadingCoeff (MvPolynomial.X i + MvPolynomial.C (dB i)) = 1 :=
    (m.monic_X_add_C i (dB i)).leadingCoeff_eq_one
  rw [hlc]
  rfl

/-- Leading term of a variable power under translation by constants. -/
private lemma leadTerm_translate_var_pow {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (i : ι) (e : ℕ) :
    m.leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) (MvPolynomial.X i ^ e)) =
      MvPolynomial.X i ^ e := by
  rw [map_pow]
  have h1 := leadTerm_translate_var (m := m) dB i
  rw [m.leadingTerm_pow (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      (MvPolynomial.X i)) e, h1]

/-- Leading term of a monomial under translation by constants. -/
private lemma leadTerm_translate_monomial {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (s : ι →₀ ℕ) (b : B) :
    m.leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) (MvPolynomial.monomial s b)) =
      MvPolynomial.monomial s b := by
  classical
  let τ : MvPolynomial ι B →ₐ[B] MvPolynomial ι B :=
    MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
  have hprod : (τ (Finsupp.prod s (fun n e => (MvPolynomial.X n ^ e : MvPolynomial ι B)))) =
      Finsupp.prod s (fun n e => ((MvPolynomial.X n + MvPolynomial.C (dB n)) ^ e : MvPolynomial ι B)) := by
    have hps : (Finsupp.prod s (fun n e => (MvPolynomial.X n ^ e : MvPolynomial ι B))) =
        ∏ n ∈ s.support, MvPolynomial.X n ^ s n := by simp [Finsupp.prod]
    have hps2 : (Finsupp.prod s (fun n e => ((MvPolynomial.X n + MvPolynomial.C (dB n)) ^ e : MvPolynomial ι B))) =
        ∏ n ∈ s.support, (MvPolynomial.X n + MvPolynomial.C (dB n)) ^ s n := by
      simp [Finsupp.prod]
    rw [hps, hps2, map_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [map_pow]
    congr 1
    simp [τ]
  have hprod_term : m.leadingTerm (Finsupp.prod s (fun n e => ((MvPolynomial.X n + MvPolynomial.C (dB n)) ^ e : MvPolynomial ι B))) =
      Finsupp.prod s (fun n e => (MvPolynomial.X n ^ e : MvPolynomial ι B)) := by
    have hterm : ∀ t : Finset ι,
        m.leadingTerm (∏ n ∈ t, (MvPolynomial.X n + MvPolynomial.C (dB n)) ^ s n) =
          ∏ n ∈ t, MvPolynomial.X n ^ s n := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [m.leadingTerm_one]
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, m.leadingTerm_mul, ih]
          rw [show m.leadingTerm ((MvPolynomial.X a + MvPolynomial.C (dB a)) ^ s a) =
              MvPolynomial.X a ^ s a by
            rw [m.leadingTerm_pow (MvPolynomial.X a + MvPolynomial.C (dB a)) (s a)]
            change (m.leadingTerm (MvPolynomial.X a + MvPolynomial.C (dB a))) ^ s a = _
            rw [show m.leadingTerm (MvPolynomial.X a + MvPolynomial.C (dB a)) = MvPolynomial.X a by
              have := leadTerm_translate_var (m := m) dB a
              simpa [τ] using this]]
    have hs : Finsupp.prod s (fun n e => ((MvPolynomial.X n + MvPolynomial.C (dB n)) ^ e : MvPolynomial ι B)) =
        ∏ n ∈ s.support, (MvPolynomial.X n + MvPolynomial.C (dB n)) ^ s n := by
      simp [Finsupp.prod]
    have hsX : Finsupp.prod s (fun n e => (MvPolynomial.X n ^ e : MvPolynomial ι B)) =
        ∏ n ∈ s.support, MvPolynomial.X n ^ s n := by
      simp [Finsupp.prod]
    rw [hs, hsX, hterm s.support]
  have hC : τ (MvPolynomial.C b) = MvPolynomial.C b := by simp [τ]
  have hτ : τ (MvPolynomial.monomial s b) = MvPolynomial.C b *
      Finsupp.prod s (fun n e => ((MvPolynomial.X n + MvPolynomial.C (dB n)) ^ e : MvPolynomial ι B)) := by
    rw [MvPolynomial.monomial_eq, map_mul, hC, hprod]
  change m.leadingTerm (τ (MvPolynomial.monomial s b)) = MvPolynomial.monomial s b
  rw [hτ, m.leadingTerm_mul, m.leadingTerm_C, hprod_term, MvPolynomial.monomial_eq]

/-- Translation by constants preserves the leading term. -/
private lemma leadingTerm_translate {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (p : MvPolynomial ι B) :
    m.leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p) = m.leadingTerm p := by
  classical
  let τ : MvPolynomial ι B →ₐ[B] MvPolynomial ι B :=
    MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
  change m.leadingTerm (τ p) = m.leadingTerm p
  refine MvPolynomial.monomial_add_induction_on
    (motive := fun p => m.leadingTerm (τ p) = m.leadingTerm p) p ?_ ?_
  · intro c
    change m.leadingTerm (τ (MvPolynomial.C c)) = m.leadingTerm (MvPolynomial.C c)
    rw [show τ (MvPolynomial.C c) = MvPolynomial.C c by simp [τ]]
  · intro a b f ha hb hf
    let M : MvPolynomial ι B := MvPolynomial.monomial a b
    have hτM : m.leadingTerm (τ M) = M :=
      leadTerm_translate_monomial (m := m) dB a b
    have hMlt : m.leadingTerm M = M := m.leadingTerm_monomial a b
    by_cases hf0 : f = 0
    · subst hf0
      change m.leadingTerm (τ (M + 0)) = m.leadingTerm (M + 0)
      rw [map_add, map_zero, add_zero, add_zero, hτM, hMlt]
    · -- compare degrees
      have hMdeg : m.degree M = a := by
        change m.degree (MvPolynomial.monomial a b) = a
        rw [m.degree_monomial, if_neg hb]
      have hMdegτ : m.degree (τ M) = a := by
        have h := m.degree_leadingTerm (τ M)
        rw [hτM, hMdeg] at h
        exact h.symm
      have hfdegτ : m.degree (τ f) = m.degree f := by
        calc m.degree (τ f) = m.degree (m.leadingTerm (τ f)) := (m.degree_leadingTerm (τ f)).symm
          _ = m.degree (m.leadingTerm f) := by rw [hf]
          _ = m.degree f := m.degree_leadingTerm f
      have hd_ne_a : m.degree f ≠ a := by
        intro hd
        apply ha
        have hcoeff : f.coeff a ≠ 0 := by
          rw [← hd]
          exact m.coeff_degree_ne_zero_iff.mpr hf0
        simpa using hcoeff
      have hcmp : m.degree f ≺[m] a ∨ a ≺[m] m.degree f := by
        have hne : m.toSyn (m.degree f) ≠ m.toSyn a := fun h => hd_ne_a (m.toSyn.injective h)
        exact lt_or_gt_of_ne hne
      change m.leadingTerm (τ (M + f)) = m.leadingTerm (M + f)
      rw [map_add]
      cases hcmp with
      | inl hlt =>
          have h1 : m.leadingTerm (M + f) = M := by
            have := m.leadingTerm_add_of_lt (f := M) (g := f) (by simpa [hMdeg] using hlt)
            simpa [hMlt] using this
          have h2 : m.leadingTerm (τ M + τ f) = M := by
            have hlt2 : m.degree (τ f) ≺[m] m.degree (τ M) := by
              simpa [hMdegτ, hfdegτ] using hlt
            have := m.leadingTerm_add_of_lt (f := τ M) (g := τ f) hlt2
            rw [this, hτM]
          rw [h1, h2]
      | inr hgt =>
          have h1 : m.leadingTerm (M + f) = m.leadingTerm f := by
            have hlt : m.degree M ≺[m] m.degree f := by simpa [hMdeg] using hgt
            rw [add_comm]
            exact m.leadingTerm_add_of_lt (f := f) (g := M) hlt
          have h2 : m.leadingTerm (τ M + τ f) = m.leadingTerm f := by
            have hlt2 : m.degree (τ M) ≺[m] m.degree (τ f) := by
              simpa [hMdegτ, hfdegτ] using hgt
            rw [add_comm, m.leadingTerm_add_of_lt (f := τ f) (g := τ M) hlt2, hf]
          rw [h1, h2]

/-- Translation by constants preserves the monomial degree. -/
private lemma degree_translate {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (p : MvPolynomial ι B) :
    m.degree ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p) = m.degree p := by
  calc m.degree ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
        : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p)
      = m.degree (m.leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
        : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p)) := (m.degree_leadingTerm _).symm
    _ = m.degree (m.leadingTerm p) := by rw [leadingTerm_translate]
    _ = m.degree p := m.degree_leadingTerm p

/-- Translation by constants preserves the leading coefficient. -/
private lemma leadingCoeff_translate {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (dB : ι → B) (p : MvPolynomial ι B) :
    m.leadingCoeff ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p) = m.leadingCoeff p := by
  rw [← m.leadingCoeff_leadingTerm ((MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))
      : MvPolynomial ι B →ₐ[B] MvPolynomial ι B) p), leadingTerm_translate, m.leadingCoeff_leadingTerm]

/-- An injective coefficient map preserves leading coefficients. -/
private lemma leadingCoeff_map_injective {ι B C : Type*} [Field B] [Field C]
    {m : MonomialOrder ι} (f : B →+* C) (hf : Function.Injective f)
    (p : MvPolynomial ι B) :
    m.leadingCoeff (MvPolynomial.map f p) = f (m.leadingCoeff p) := by
  have hsupp : (MvPolynomial.map f p).support = p.support :=
    MvPolynomial.support_map_of_injective p hf
  have hdeg : m.degree (MvPolynomial.map f p) = m.degree p := by
    simp only [MonomialOrder.degree, hsupp]
  change (MvPolynomial.map f p).coeff (m.degree (MvPolynomial.map f p)) = f (p.coeff (m.degree p))
  rw [hdeg]
  exact MvPolynomial.coeff_map (f := f) p (m.degree p)

private noncomputable def substVar {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i : ι)
    (P : MvPolynomial ι B) : Polynomial (MvPolynomial ι B) :=
  MvPolynomial.aeval (R := B) (fun k : ι =>
    if k = i then Polynomial.C (MvPolynomial.X k : MvPolynomial ι B) + Polynomial.X
    else Polynomial.C (MvPolynomial.X k)) P

private noncomputable def hasseVar {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (i : ι) (j : ℕ) (P : MvPolynomial ι B) : MvPolynomial ι B :=
  (substVar i P).coeff j

private lemma substVar_mul {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i : ι)
    (P Q : MvPolynomial ι B) :
    substVar i (P * Q) = substVar i P * substVar i Q := by
  simp [substVar, map_mul]

private lemma substVar_C {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i : ι) (b : B) :
    substVar (B := B) i (MvPolynomial.C b) = Polynomial.C (MvPolynomial.C b) := by
  simp [substVar]

private lemma substVar_X {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i k : ι) :
    substVar (B := B) i (MvPolynomial.X k) =
      if k = i then Polynomial.C (MvPolynomial.X k : MvPolynomial ι B) + Polynomial.X
      else Polynomial.C (MvPolynomial.X k) := by
  simp [substVar]

private lemma substVar_erase_monomial {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (i : ι) (α : ι →₀ ℕ) (c : B) :
    substVar (B := B) i (MvPolynomial.monomial (Finsupp.erase i α) c) =
      Polynomial.C (MvPolynomial.monomial (Finsupp.erase i α) c) := by
  rw [substVar, MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod]
  set s := (Finsupp.erase i α).support
  have hterm : ∀ k ∈ s, (if k = i then Polynomial.C (MvPolynomial.X k : MvPolynomial ι B) + Polynomial.X
      else Polynomial.C (MvPolynomial.X k)) ^ (Finsupp.erase i α) k =
      Polynomial.C ((MvPolynomial.X k : MvPolynomial ι B) ^ (Finsupp.erase i α) k) := by
    intro k hk
    have hki : k ≠ i := by
      intro h
      subst h
      simp [s] at hk
    simp [hki]
  rw [Finset.prod_congr rfl hterm]
  have halg : (algebraMap B (Polynomial (MvPolynomial ι B))) c = Polynomial.C (MvPolynomial.C c) := by simp
  rw [halg]
  have hprod : (∏ x ∈ s, Polynomial.C ((MvPolynomial.X x : MvPolynomial ι B) ^ (Finsupp.erase i α) x)) =
      Polynomial.C (∏ x ∈ s, (MvPolynomial.X x : MvPolynomial ι B) ^ (Finsupp.erase i α) x) := by
    rw [map_prod (Polynomial.C : MvPolynomial ι B →+* Polynomial (MvPolynomial ι B))
      (fun x => (MvPolynomial.X x : MvPolynomial ι B) ^ (Finsupp.erase i α) x) s]
  rw [hprod, ← map_mul]
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod]
  rfl

private lemma substVar_pow {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i : ι)
    (P : MvPolynomial ι B) (n : ℕ) :
    substVar i (P ^ n) = substVar i P ^ n := by
  simp [substVar, map_pow]

private lemma substVar_monomial {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (i : ι) (α : ι →₀ ℕ) (c : B) :
    substVar (B := B) i (MvPolynomial.monomial α c) =
      Polynomial.C (MvPolynomial.monomial (Finsupp.erase i α) c) *
        (Polynomial.C (MvPolynomial.X i : MvPolynomial ι B) + Polynomial.X) ^ (α i) := by
  have hα : MvPolynomial.monomial α c =
      (MvPolynomial.X i : MvPolynomial ι B) ^ (α i) *
        MvPolynomial.monomial (Finsupp.erase i α) c := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  rw [hα, substVar_mul, substVar_erase_monomial, substVar_pow, substVar_X]
  simp [mul_comm]

private lemma erase_add_single_sub {ι : Type*} (i : ι) (α : ι →₀ ℕ) {j : ℕ} (hj : j ≤ α i) :
    Finsupp.erase i α + Finsupp.single i (α i - j) = α - Finsupp.single i j := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [Finsupp.single_apply, hj]
  · simp [Finsupp.single_apply, Finsupp.erase_ne (Ne.symm hk), hk]

private lemma hasseVar_monomial {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (i : ι) (j : ℕ) (α : ι →₀ ℕ) (c : B) :
    hasseVar i j (MvPolynomial.monomial α c) =
      if j ≤ α i then
        MvPolynomial.monomial (α - Finsupp.single i j)
          (c * (Nat.choose (α i) j : B))
      else 0 := by
  rw [hasseVar, substVar_monomial, Polynomial.coeff_C_mul]
  have hshift : (Polynomial.C (MvPolynomial.X i : MvPolynomial ι B) + Polynomial.X : Polynomial (MvPolynomial ι B)) =
      Polynomial.X + Polynomial.C (MvPolynomial.X i : MvPolynomial ι B) := by rw [add_comm]
  rw [hshift, Polynomial.coeff_X_add_C_pow]
  by_cases hj : j ≤ α i
  · rw [if_pos hj]
    have hX : (MvPolynomial.X i : MvPolynomial ι B) ^ (α i - j) =
        MvPolynomial.monomial (Finsupp.single i (α i - j)) 1 :=
      MvPolynomial.X_pow_eq_monomial
    rw [← mul_assoc]
    rw [hX, MvPolynomial.monomial_mul_monomial, mul_one]
    have hC : (Nat.choose (α i) j : MvPolynomial ι B) =
        MvPolynomial.C (Nat.choose (α i) j : B) :=
      (MvPolynomial.C_eq_natCast (R := B) (σ := ι) (Nat.choose (α i) j)).symm
    rw [hC, mul_comm, MvPolynomial.C_mul_monomial]
    rw [erase_add_single_sub i α hj, mul_comm]
  · rw [if_neg hj]
    have hchoose : Nat.choose (α i) j = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
    simp [hchoose]

private lemma add_single_eq_iff {ι : Type*} [DecidableEq ι]
    (β : ι →₀ ℕ) (i : ι) (j : ℕ) (α : ι →₀ ℕ) :
    β + Finsupp.single i j = α ↔ j ≤ α i ∧ β = α - Finsupp.single i j := by
  constructor
  · intro h
    have hi : β i + j = α i := by
      have := congrArg (fun f : ι →₀ ℕ => f i) h
      simpa using this
    refine ⟨by omega, ?_⟩
    ext k
    by_cases hk : k = i
    · subst hk
      simp
      omega
    · have hk' : β k = α k := by
        have := congrArg (fun f : ι →₀ ℕ => f k) h
        simpa [Finsupp.single_apply, hk] using this
      simp [Finsupp.single_apply, hk, hk']
  · rintro ⟨hj, rfl⟩
    ext k
    by_cases hk : k = i
    · subst hk
      simp
      omega
    · simp [Finsupp.single_apply, hk]

private lemma hasseVar_coeff {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (i : ι) (j : ℕ) (P : MvPolynomial ι B) (β : ι →₀ ℕ) :
    (hasseVar i j P).coeff β =
      P.coeff (β + Finsupp.single i j) * (Nat.choose (β i + j) j : B) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
      rw [hasseVar_monomial]
      by_cases hj : j ≤ α i
      · rw [if_pos hj]
        by_cases hsub : α - Finsupp.single i j = β
        · have hβ : β = α - Finsupp.single i j := hsub.symm
          have hadd : β + Finsupp.single i j = α :=
            (add_single_eq_iff β i j α).mpr ⟨hj, hβ⟩
          have hbi : β i + j = α i := by
            have := congrArg (fun f : ι →₀ ℕ => f i) hadd
            simpa using this
          simp [hsub, hadd, hbi]
        · have hne : α ≠ β + Finsupp.single i j := by
            intro h
            exact hsub ((add_single_eq_iff β i j α).mp h.symm).2.symm
          simp [MvPolynomial.coeff_monomial, hne, hsub]
      · rw [if_neg hj]
        have hne : α ≠ β + Finsupp.single i j := by
          intro h
          have := (add_single_eq_iff β i j α).mp h.symm
          exact hj this.1
        simp [MvPolynomial.coeff_monomial, hne]
  | add P Q hP hQ =>
      have hsub : substVar i (P + Q) = substVar i P + substVar i Q := by
        simp [substVar, map_add]
      rw [hasseVar, hsub, Polynomial.coeff_add]
      change (hasseVar i j P).coeff β + (hasseVar i j Q).coeff β = _
      rw [hP, hQ]
      simp [MvPolynomial.coeff_add, add_mul]

private lemma substVar_add {ι B : Type*} [CommSemiring B] [DecidableEq ι] (i : ι)
    (P Q : MvPolynomial ι B) :
    substVar i (P + Q) = substVar i P + substVar i Q := by
  simp [substVar, map_add]

private noncomputable def translateMap {ι B : Type*} [CommSemiring B]
    (dB : ι → B) : MvPolynomial ι B →ₐ[B] MvPolynomial ι B :=
  MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (dB j))

private lemma substVar_translate_X {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (dB : ι → B) (i k : ι) :
    substVar i (translateMap dB (MvPolynomial.X k)) =
      Polynomial.map (translateMap dB).toRingHom (substVar i (MvPolynomial.X k)) := by
  by_cases hk : k = i
  · subst hk
    simp [translateMap, substVar_add, substVar_C, substVar_X, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X]
    ring
  · simp [hk, translateMap, substVar_add, substVar_C, substVar_X, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X]

private lemma substVar_translate {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (dB : ι → B) (i : ι) (P : MvPolynomial ι B) :
    substVar i (translateMap dB P) =
      Polynomial.map (translateMap dB).toRingHom (substVar i P) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
      simp [substVar_C, translateMap, MvPolynomial.aeval_C]
  | add P Q hP hQ =>
      rw [map_add, substVar_add, substVar_add, Polynomial.map_add, hP, hQ]
  | mul_X P n hP =>
      rw [map_mul, substVar_mul, substVar_mul, Polynomial.map_mul, hP,
        substVar_translate_X]

private lemma substVar_X_coeffMap {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (f : B →+* B) (i k : ι) :
    substVar i (MvPolynomial.X k) =
      Polynomial.map (MvPolynomial.map f) (substVar i (MvPolynomial.X k)) := by
  by_cases hk : k = i
  · subst hk
    simp [substVar_X, Polynomial.map_add, Polynomial.map_X]
  · simp [hk, substVar_X, Polynomial.map_add, Polynomial.map_X]

private lemma substVar_coeffMap {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (f : B →+* B) (i : ι) (P : MvPolynomial ι B) :
    substVar i ((MvPolynomial.map f) P) =
      Polynomial.map (MvPolynomial.map f) (substVar i P) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
      simp [substVar_C, MvPolynomial.map_C]
  | add P Q hP hQ =>
      rw [map_add, substVar_add, substVar_add, Polynomial.map_add, hP, hQ]
  | mul_X P n hP =>
      rw [map_mul, MvPolynomial.map_X, substVar_mul, substVar_mul, Polynomial.map_mul, hP]
      conv_lhs => rw [substVar_X_coeffMap (f := f)]

private lemma hasseVar_translate {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (dB : ι → B) (i : ι) (j : ℕ) (P : MvPolynomial ι B) :
    hasseVar i j (translateMap dB P) = translateMap dB (hasseVar i j P) := by
  rw [hasseVar, substVar_translate]
  change (Polynomial.map (translateMap dB).toRingHom (substVar i P)).coeff j = _
  rw [Polynomial.coeff_map]
  rfl

private lemma hasseVar_coeffMap {ι B : Type*} [CommSemiring B] [DecidableEq ι]
    (f : B →+* B) (i : ι) (j : ℕ) (P : MvPolynomial ι B) :
    hasseVar i j ((MvPolynomial.map f) P) =
      (MvPolynomial.map f) (hasseVar i j P) := by
  rw [hasseVar, substVar_coeffMap]
  change (Polynomial.map (MvPolynomial.map f) (substVar i P)).coeff j = _
  rw [Polynomial.coeff_map]
  rfl

private lemma hasseVar_degree_lt {ι B : Type*} [Field B] [DecidableEq ι]
    {m : MonomialOrder ι} (i : ι) {j : ℕ} (hj : 0 < j) (P : MvPolynomial ι B)
    (hm : m.degree P ≠ 0) :
    m.degree (hasseVar i j P) ≺[m] m.degree P := by
  have hd : (0 : ι →₀ ℕ) ≺[m] m.degree P := by
    show m.toSyn 0 < m.toSyn (m.degree P)
    rw [map_zero]
    rw [MonomialOrder.toSyn_lt_iff_ne_zero]
    intro h0
    apply hm
    apply m.toSyn.injective
    rw [map_zero]
    exact h0
  rw [m.degree_lt_iff hd]
  intro β hβ
  rw [MvPolynomial.mem_support_iff] at hβ
  have hcoeff := hasseVar_coeff i j P β
  have hαcoeff : P.coeff (β + Finsupp.single i j) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcoeff
    exact hβ hcoeff
  have hαmem : β + Finsupp.single i j ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hαcoeff
  have hαle : β + Finsupp.single i j ≼[m] m.degree P := m.le_degree hαmem
  have hβltα : β ≺[m] β + Finsupp.single i j := by
    show m.toSyn β < m.toSyn (β + Finsupp.single i j)
    rw [map_add]
    have hsingle_ne : Finsupp.single i j ≠ (0 : ι →₀ ℕ) :=
      Finsupp.single_ne_zero.mpr (by omega)
    have hsingle_pos : 0 < m.toSyn (Finsupp.single i j) := by
      rw [MonomialOrder.toSyn_lt_iff_ne_zero]
      intro h0
      apply hsingle_ne
      apply m.toSyn.injective
      rw [map_zero]
      exact h0
    exact lt_add_of_pos_right (m.toSyn β) hsingle_pos
  exact lt_of_lt_of_le hβltα hαle


/-- Multiplication by a nonzero constant preserves the leading coefficient. -/
private lemma leadingCoeff_C_mul {ι B : Type*} [Field B] {m : MonomialOrder ι}
    (c : B) (hc : c ≠ 0) (p : MvPolynomial ι B) :
    m.leadingCoeff (MvPolynomial.C c * p) = c * m.leadingCoeff p := by
  have hdeg : m.degree (MvPolynomial.C c * p) = m.degree p := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
  unfold MonomialOrder.leadingCoeff
  rw [hdeg]
  exact MvPolynomial.coeff_C_mul (m.degree p) c p

/-- An injective coefficient map preserves the monomial degree. -/
private lemma degree_map_injective {ι B C : Type*} [Field B] [Field C]
    {m : MonomialOrder ι} (f : B →+* C) (hf : Function.Injective f)
    (p : MvPolynomial ι B) :
    m.degree (MvPolynomial.map f p) = m.degree p := by
  have hsupp : (MvPolynomial.map f p).support = p.support :=
    MvPolynomial.support_map_of_injective p hf
  simp only [MonomialOrder.degree, hsupp]

/-- An injective coefficient map sends the leading term to the image leading term. -/
private lemma leadingTerm_map_injective {ι B C : Type*} [Field B] [Field C]
    {m : MonomialOrder ι} (f : B →+* C) (hf : Function.Injective f)
    (p : MvPolynomial ι B) :
    m.leadingTerm (MvPolynomial.map f p) =
      MvPolynomial.monomial (m.degree p) (f (m.leadingCoeff p)) := by
  unfold MonomialOrder.leadingTerm
  rw [leadingCoeff_map_injective f hf p, degree_map_injective f hf p]

set_option maxHeartbeats 800000 in
/-- DG1 (additive Kolchin–Ostrowski, char `p`). If `σ y_i = y_i + d_i` with `d_i ∈ B` and the `y_i` are
algebraically dependent over `B`, then some nontrivial `Kc`-combination `∑ c_{i,v} d_i^{p^v}`
(finitely many `v < V`) equals `σ g - g` for some `g ∈ B`. (Minimal `τ`-fixed polynomial, Hasse
derivatives, and Taylor's formula as in the proof of `lem:ghost`(b).) -/
theorem exists_additive_relation {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (σ : E ≃+* E) (B Kc : Subfield E) (hσB : ∀ x ∈ B, σ x ∈ B) (hKcB : Kc ≤ B)
    (hfix : ∀ x, σ x = x → x ∈ Kc) {ι : Type*} [Fintype ι] (y d : ι → E) (hd : ∀ i, d i ∈ B)
    (hy : ∀ i, σ (y i) = y i + d i) (hdep : ¬ AlgebraicIndependent B y) :
    ∃ (V : ℕ) (c : ι → Fin V → E) (g : E), g ∈ B ∧ (∀ i v, c i v ∈ Kc) ∧ (∃ i v, c i v ≠ 0) ∧
      ∑ i, ∑ v, c i v * d i ^ (p ^ (v : ℕ)) = σ g - g := by
  classical
  let eOrd : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : LinearOrder ι := LinearOrder.lift' eOrd eOrd.injective
  haveI : WellFoundedGT ι := inferInstance
  let ord : MonomialOrder ι := MonomialOrder.degLex
  let evY : MvPolynomial ι B →ₐ[B] E := MvPolynomial.aeval y
  have hker : ∃ P : MvPolynomial ι B, P ≠ 0 ∧ evY P = 0 := by
    by_contra h
    have hne : ∀ P : MvPolynomial ι B, P ≠ 0 → evY P ≠ 0 := by
      intro P hP h0
      exact h ⟨P, hP, h0⟩
    apply hdep
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    have hsub : evY (P - Q) = 0 := by
      rw [map_sub, hPQ, sub_self]
    have hzero : P - Q = 0 := by
      by_contra hPQ0
      exact hne (P - Q) hPQ0 hsub
    exact sub_eq_zero.mp hzero
  let σB : B →+* B :=
  { toFun := fun b => ⟨σ b.1, hσB b.1 b.2⟩
    map_one' := by ext; simp
    map_mul' := by intro a b; ext; simp
    map_zero' := by ext; simp
    map_add' := by intro a b; ext; simp }
  have hσB_inj : Function.Injective σB := by
    intro a b h
    apply Subtype.ext
    apply σ.injective
    exact congrArg Subtype.val h
  let dB : ι → B := fun i => ⟨d i, hd i⟩
  let σY : MvPolynomial ι B →+* MvPolynomial ι B :=
    (translateMap dB).toRingHom.comp (MvPolynomial.map σB)
  have hσY_val : ∀ P : MvPolynomial ι B,
      σY P = translateMap dB ((MvPolynomial.map σB) P) := fun P => rfl
  have hevY_σY : ∀ P : MvPolynomial ι B, evY (σY P) = σ (evY P) := by
    intro P
    let f : MvPolynomial ι B →+* E := evY.toRingHom.comp σY
    let g : MvPolynomial ι B →+* E := σ.toRingHom.comp evY.toRingHom
    change f P = g P
    have hfg : f = g := by
      apply MvPolynomial.ringHom_ext
      · intro b
        change evY (translateMap dB ((MvPolynomial.map σB) (MvPolynomial.C b))) =
          σ (evY (MvPolynomial.C b))
        rw [MvPolynomial.map_C]
        rw [show translateMap dB (MvPolynomial.C (σB b)) = MvPolynomial.C (σB b) by
          simp [translateMap]]
        simp only [evY, MvPolynomial.aeval_C]
        rfl
      · intro i
        change evY (translateMap dB ((MvPolynomial.map σB) (MvPolynomial.X i))) =
          σ (evY (MvPolynomial.X i))
        rw [MvPolynomial.map_X]
        rw [show translateMap dB (MvPolynomial.X i) =
            MvPolynomial.X i + MvPolynomial.C (dB i) by simp [translateMap]]
        simp only [map_add, evY, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        change y i + (dB i).val = σ (y i)
        rw [hy i]
    exact RingHom.congr_fun hfg P
  haveI : WellFoundedLT ord.syn := ord.wellFoundedLT_syn
  let Sdeg : Set ord.syn :=
    { a | ∃ Q : MvPolynomial ι B, Q ≠ 0 ∧ evY Q = 0 ∧ ord.toSyn (ord.degree Q) = a }
  have hSne : Sdeg.Nonempty := by
    obtain ⟨Q, hQ, h0⟩ := hker
    exact ⟨ord.toSyn (ord.degree Q), Q, hQ, h0, rfl⟩
  obtain ⟨aMin, haMin_mem, haMin_min⟩ := wellFounded_lt.has_min Sdeg hSne
  obtain ⟨P0, hP0ne, hP0ker, hP0deg⟩ := haMin_mem
  let lc : B := ord.leadingCoeff P0
  have hlc_ne : lc ≠ 0 := ord.leadingCoeff_ne_zero_iff.mpr hP0ne
  let P : MvPolynomial ι B := lc⁻¹ • P0
  have hPC : P = MvPolynomial.C lc⁻¹ * P0 := by
    dsimp [P]
    rw [MvPolynomial.smul_eq_C_mul]
  have hPmonic : ord.leadingCoeff P = 1 := by
    rw [hPC, leadingCoeff_C_mul lc⁻¹ (inv_ne_zero hlc_ne)]
    dsimp [lc]
    exact inv_mul_cancel₀ hlc_ne
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0] at hPmonic
    simp [MonomialOrder.leadingCoeff] at hPmonic
  have hPker : evY P = 0 := by
    rw [hPC, map_mul]
    have hC : evY (MvPolynomial.C lc⁻¹) = ((lc⁻¹ : B) : E) := by
      simp [evY]
      rfl
    rw [hC, hP0ker, mul_zero]
  have hPdeg_eq : ord.degree P = ord.degree P0 := by
    change ord.degree (lc⁻¹ • P0) = ord.degree P0
    exact ord.degree_smul_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hlc_ne))
  have hminimal : ∀ Q : MvPolynomial ι B, Q ≠ 0 → evY Q = 0 →
      ¬ (ord.toSyn (ord.degree Q) < ord.toSyn (ord.degree P)) := by
    intro Q hQ hQ0 hlt
    have hQmem : ord.toSyn (ord.degree Q) ∈ Sdeg := ⟨Q, hQ, hQ0, rfl⟩
    have hPeqMin : ord.toSyn (ord.degree P) = aMin := by
      rw [hPdeg_eq]
      exact hP0deg
    rw [hPeqMin] at hlt
    exact (haMin_min _ hQmem) hlt
  have hPdeg_ne : ord.degree P ≠ 0 := by
    intro h0
    have hPconst : P = MvPolynomial.C (ord.leadingCoeff P) :=
      (ord.degree_eq_zero_iff).mp h0
    have hPone : P = 1 := by rw [hPconst, hPmonic, map_one]
    have hker1 : evY (1 : MvPolynomial ι B) = 0 := by
      rw [← hPone]
      exact hPker
    have h10 : (1 : E) = 0 := by simpa [evY] using hker1
    exact one_ne_zero h10
  have hterm_P : ord.leadingTerm P = MvPolynomial.monomial (ord.degree P) 1 := by
    simp [MonomialOrder.leadingTerm, hPmonic]
  have hterm_map : ord.leadingTerm ((MvPolynomial.map σB) P) =
      MvPolynomial.monomial (ord.degree P) 1 := by
    rw [leadingTerm_map_injective σB hσB_inj P, hPmonic, map_one]
  have hterm_σY : ord.leadingTerm (σY P) = MvPolynomial.monomial (ord.degree P) 1 := by
    rw [hσY_val]
    have htrans : ord.leadingTerm (translateMap dB ((MvPolynomial.map σB) P)) =
        ord.leadingTerm ((MvPolynomial.map σB) P) := by
      simpa [translateMap] using leadingTerm_translate (m := ord) dB ((MvPolynomial.map σB) P)
    rw [htrans, hterm_map]
  have hσYker : evY (σY P) = 0 := by
    rw [hevY_σY P, hPker, map_zero]
  have hσYdeg_eq : ord.degree (σY P) = ord.degree P := by
    rw [hσY_val]
    have htr : ord.degree (translateMap dB ((MvPolynomial.map σB) P)) =
        ord.degree ((MvPolynomial.map σB) P) := by
      simpa [translateMap] using degree_translate (m := ord) dB ((MvPolynomial.map σB) P)
    rw [htr, degree_map_injective σB hσB_inj P]
  have hfixP : σY P = P := by
    by_contra hne
    have hRne : σY P - P ≠ 0 := sub_ne_zero.mpr hne
    have hRker : evY (σY P - P) = 0 := by
      rw [map_sub, hσYker, hPker, sub_self]
    let T : MvPolynomial ι B := MvPolynomial.monomial (ord.degree P) 1
    have hltP : ord.toSyn (ord.degree (P - T)) < ord.toSyn (ord.degree P) := by
      have h := ord.degree_sub_leadingTerm_lt_degree (f := P) hPdeg_ne
      simpa [T, hterm_P] using h
    have hltσ : ord.toSyn (ord.degree (σY P - T)) < ord.toSyn (ord.degree P) := by
      have hdegne : ord.degree (σY P) ≠ 0 := by rwa [hσYdeg_eq]
      have h := ord.degree_sub_leadingTerm_lt_degree (f := σY P) hdegne
      simpa [T, hterm_σY, hσYdeg_eq] using h
    have hRident : σY P - P = (σY P - T) - (P - T) := by abel
    have hRdeg : ord.toSyn (ord.degree (σY P - P)) < ord.toSyn (ord.degree P) := by
      rw [hRident]
      have hle := ord.degree_sub_le (f := σY P - T) (g := P - T)
      have hmax : max (ord.toSyn (ord.degree (σY P - T)))
          (ord.toSyn (ord.degree (P - T))) < ord.toSyn (ord.degree P) := max_lt hltσ hltP
      exact lt_of_le_of_lt hle hmax
    exact hminimal (σY P - P) hRne hRker hRdeg
  have hQfix : ∀ (i : ι) {j : ℕ}, 0 < j → σY (hasseVar i j P) = hasseVar i j P := by
    intro i j hj
    have h1 : hasseVar i j ((MvPolynomial.map σB) P) =
        (MvPolynomial.map σB) (hasseVar i j P) :=
      hasseVar_coeffMap σB i j P
    have h2 : hasseVar i j (translateMap dB ((MvPolynomial.map σB) P)) =
        translateMap dB (hasseVar i j ((MvPolynomial.map σB) P)) :=
      hasseVar_translate dB i j ((MvPolynomial.map σB) P)
    calc σY (hasseVar i j P)
        = translateMap dB ((MvPolynomial.map σB) (hasseVar i j P)) := rfl
      _ = translateMap dB (hasseVar i j ((MvPolynomial.map σB) P)) := by rw [h1]
      _ = hasseVar i j (translateMap dB ((MvPolynomial.map σB) P)) := h2.symm
      _ = hasseVar i j P := by
            change hasseVar i j (σY P) = hasseVar i j P
            rw [hfixP]
  have hQ_const : ∀ (i : ι) {j : ℕ}, 0 < j →
      ∃ c : B, c.val ∈ Kc ∧ hasseVar i j P = MvPolynomial.C c := by
    intro i j hj
    let Q : MvPolynomial ι B := hasseVar i j P
    have hQσ : σY Q = Q := hQfix i hj
    have hQeval_fix : σ (evY Q) = evY Q := by
      have h := hevY_σY Q
      rw [hQσ] at h
      exact h.symm
    have hcK : evY Q ∈ Kc := hfix (evY Q) hQeval_fix
    let c : B := ⟨evY Q, hKcB hcK⟩
    have hcK' : c.val ∈ Kc := hcK
    refine ⟨c, hcK', ?_⟩
    let R : MvPolynomial ι B := Q - MvPolynomial.C c
    have hRker : evY R = 0 := by
      change evY (Q - MvPolynomial.C c) = 0
      rw [map_sub]
      have hC : evY (MvPolynomial.C c) = c.val := by
        simp [evY]
        rfl
      have hCval : c.val = evY Q := rfl
      rw [hC, hCval, sub_self]
    have hRzero : R = 0 := by
      by_contra hRne
      have hltQ : ord.toSyn (ord.degree Q) < ord.toSyn (ord.degree P) := by
        simpa [Q] using hasseVar_degree_lt (m := ord) i hj P hPdeg_ne
      have hltC : ord.toSyn (ord.degree (MvPolynomial.C c)) < ord.toSyn (ord.degree P) := by
        have hdegC : ord.degree (MvPolynomial.C c) = 0 := ord.degree_C c
        rw [hdegC]
        show ord.toSyn 0 < ord.toSyn (ord.degree P)
        rw [map_zero]
        rw [MonomialOrder.toSyn_lt_iff_ne_zero]
        intro h0
        apply hPdeg_ne
        apply ord.toSyn.injective
        rw [map_zero]
        exact h0
      have hRlt : ord.toSyn (ord.degree R) < ord.toSyn (ord.degree P) := by
        have hle := ord.degree_sub_le (f := Q) (g := MvPolynomial.C c)
        have hmax := max_lt hltQ hltC
        exact lt_of_le_of_lt hle hmax
      exact hminimal R hRne hRker hRlt
    have hRQ : Q = MvPolynomial.C c := sub_eq_zero.mp hRzero
    exact hRQ
  have hcoeff_const_zero : ∀ (i : ι) {j : ℕ}, 0 < j → ∀ β : ι →₀ ℕ, β ≠ 0 →
      P.coeff (β + Finsupp.single i j) * (Nat.choose (β i + j) j : B) = 0 := by
    intro i j hj β hβ
    obtain ⟨c, hcK, hQc⟩ := hQ_const i hj
    have hcoeff := hasseVar_coeff i j P β
    rw [hQc] at hcoeff
    have hleft : (MvPolynomial.C c).coeff β = 0 := by
      rw [MvPolynomial.coeff_C]
      by_cases h : (0 : ι →₀ ℕ) = β
      · exact absurd h.symm hβ
      · simp [h]
    rw [← hcoeff]
    exact hleft
  have hsingle_of_pos : ∀ {α : ι →₀ ℕ}, P.coeff α ≠ 0 → ∀ i : ι, 0 < α i →
      α = Finsupp.single i (α i) := by
    intro α hα i hi
    by_cases hβ : Finsupp.erase i α = 0
    · rw [← Finsupp.erase_add_single i α, hβ, zero_add]
      simp
    · exfalso
      have hcoef := hcoeff_const_zero i hi (Finsupp.erase i α) hβ
      have hadd : Finsupp.erase i α + Finsupp.single i (α i) = α :=
        Finsupp.erase_add_single i α
      rw [hadd] at hcoef
      have hchoose : (Nat.choose ((Finsupp.erase i α) i + α i) (α i) : B) = 1 := by
        simp
      rw [hchoose, mul_one] at hcoef
      exact hα hcoef
  have hsupport_single_pow : ∀ {α : ι →₀ ℕ}, P.coeff α ≠ 0 →
      α = 0 ∨ ∃ (i : ι) (v : ℕ), α = Finsupp.single i (p ^ v) := by
    intro α hα
    by_cases hα0 : α = 0
    · exact Or.inl hα0
    · right
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (show α ≠ (0 : ι →₀ ℕ) from hα0)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hi_pos : 0 < α i := Nat.pos_of_ne_zero hi
      let n : ℕ := α i
      have hnpos : 0 < n := hi_pos
      have hαeq : α = Finsupp.single i n := hsingle_of_pos hα i hi_pos
      have hmod : ∀ j ∈ Finset.Icc 1 (n - 1), n.choose j ≡ 0 [MOD p] := by
        intro j hjmem
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hjmem
        have hjlt : j < n := by omega
        have hjpos : 0 < j := by omega
        let β : ι →₀ ℕ := Finsupp.single i (n - j)
        have hβne : β ≠ 0 := by
          change Finsupp.single i (n - j) ≠ (0 : ι →₀ ℕ)
          exact Finsupp.single_ne_zero.mpr (by omega)
        have hβadd : β + Finsupp.single i j = Finsupp.single i n := by
          change Finsupp.single i (n - j) + Finsupp.single i j = Finsupp.single i n
          rw [← Finsupp.single_add]
          congr 1
          omega
        have hcoef := hcoeff_const_zero i hjpos β hβne
        rw [hβadd, ← hαeq] at hcoef
        have hchoose_eq : (Nat.choose (β i + j) j : B) = (Nat.choose n j : B) := by
          have hβi : β i = n - j := Finsupp.single_eq_same
          rw [hβi, Nat.sub_add_cancel hjlt.le]
        rw [hchoose_eq] at hcoef
        have hcast0 : (Nat.choose n j : B) = 0 := (mul_eq_zero.mp hcoef).resolve_left hα
        have hcastE : (Nat.choose n j : E) = 0 := by
          have hv := congrArg Subtype.val hcast0
          simpa using hv
        exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff E p _).mp hcastE)
      have hnpow : n = p ^ multiplicity p n :=
        Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hnpos hmod
      refine ⟨i, multiplicity p n, ?_⟩
      rw [hαeq]
      exact congrArg (Finsupp.single i) hnpow
  have hcoeff_single_mem : ∀ (i : ι) {j : ℕ}, 0 < j →
      ((P.coeff (Finsupp.single i j) : B) : E) ∈ Kc := by
    intro i j hj
    obtain ⟨c, hcK, hQc⟩ := hQ_const i hj
    have hcoeff := hasseVar_coeff i j P (0 : ι →₀ ℕ)
    rw [hQc] at hcoeff
    have hleft : (MvPolynomial.C c).coeff (0 : ι →₀ ℕ) = c := by simp
    rw [hleft] at hcoeff
    have hPc : P.coeff (Finsupp.single i j) = c := by
      simpa using hcoeff.symm
    rw [hPc]
    exact hcK
  have hcoeff_single_fixed : ∀ (i : ι) {j : ℕ}, 0 < j →
      σ ((P.coeff (Finsupp.single i j) : B) : E) =
        ((P.coeff (Finsupp.single i j) : B) : E) := by
    intro i j hj
    obtain ⟨c, hcK, hQc⟩ := hQ_const i hj
    have hcoeff := hasseVar_coeff i j P (0 : ι →₀ ℕ)
    rw [hQc] at hcoeff
    have hleft : (MvPolynomial.C c).coeff (0 : ι →₀ ℕ) = c := by simp
    rw [hleft] at hcoeff
    have hPc : P.coeff (Finsupp.single i j) = c := by
      simpa using hcoeff.symm
    rw [hPc]
    have hQσ : σY (hasseVar i j P) = hasseVar i j P := hQfix i hj
    have heval := hevY_σY (hasseVar i j P)
    rw [hQσ] at heval
    have hval : evY (hasseVar i j P) = c.val := by
      rw [hQc]
      simp [evY]
      rfl
    rw [hval] at heval
    exact heval.symm
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_ne : p ≠ 0 := hp_pos.ne'
  let V : ℕ := P.totalDegree + 1
  have hsupport_fin : ∀ {α : ι →₀ ℕ}, P.coeff α ≠ 0 →
      α = 0 ∨ ∃ (i : ι) (v : Fin V), α = Finsupp.single i (p ^ (v : ℕ)) := by
    intro α hα
    rcases hsupport_single_pow hα with h0 | ⟨i, w, hαw⟩
    · exact Or.inl h0
    · right
      have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hα
      have hsum_le : (α.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hmem
      have hαsum : (α.sum fun _ e => e) = p ^ w := by
        rw [hαw]
        exact Finsupp.sum_single_index (by simp)
      have hpw_le : p ^ w ≤ P.totalDegree := by
        simpa [hαsum] using hsum_le
      have hwle : w ≤ p ^ w := by
        calc w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ p ^ w := Nat.pow_le_pow_left hp2 w
      have hwlt : w < V := by
        dsimp [V]
        omega
      exact ⟨i, ⟨w, hwlt⟩, hαw⟩
  let cB : ι → Fin V → B := fun i v => P.coeff (Finsupp.single i (p ^ (v : ℕ)))
  let cE : ι → Fin V → E := fun i v => (cB i v : E)
  let constB : B := P.coeff (0 : ι →₀ ℕ)
  let gB : B := -constB
  let g : E := (gB : E)
  have hsingle_inj : ∀ (i i' : ι) (v v' : Fin V),
      Finsupp.single i (p ^ (v : ℕ)) = Finsupp.single i' (p ^ (v' : ℕ)) →
      i = i' ∧ v = v' := by
    intro i i' v v' h
    have hii : i = i' := by
      by_contra hne
      have hval := congrArg (fun f : ι →₀ ℕ => f i) h
      simp [Finsupp.single_apply, hne] at hval
      exact hp_ne hval.1
    subst hii
    have hpow : p ^ (v : ℕ) = p ^ (v' : ℕ) := by
      have hval := congrArg (fun f : ι →₀ ℕ => f i) h
      simpa using hval
    have hv : v = v' := Fin.ext (Nat.pow_right_injective hp2 hpow)
    exact ⟨rfl, hv⟩
  have hPdecomp : P = MvPolynomial.C constB +
      ∑ i : ι, ∑ v : Fin V,
        MvPolynomial.monomial (Finsupp.single i (p ^ (v : ℕ))) (cB i v) := by
    apply MvPolynomial.ext
    intro α
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial]
    by_cases hα0 : α = 0
    · subst hα0
      simp [Finsupp.single_eq_zero, hp_ne]
      rfl
    · have hite0 : (if (0 : ι →₀ ℕ) = α then constB else 0) = 0 := by
        rw [if_neg (Ne.symm hα0)]
      by_cases hαcoeff : P.coeff α = 0
      · have hsumzero : (∑ i : ι, ∑ v : Fin V,
            (if Finsupp.single i (p ^ (v : ℕ)) = α then cB i v else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          apply Finset.sum_eq_zero
          intro v hv
          by_cases he : Finsupp.single i (p ^ (v : ℕ)) = α
          · rw [if_pos he]
            have hc0 : cB i v = 0 := by
              change P.coeff (Finsupp.single i (p ^ (v : ℕ))) = 0
              rw [he]
              exact hαcoeff
            rw [hc0]
          · rw [if_neg he]
        rw [hite0, hsumzero, zero_add]
        exact hαcoeff
      · obtain ⟨i0, v0, hαiv⟩ := (hsupport_fin hαcoeff).resolve_left hα0
        have hsum_eq : (∑ i : ι, ∑ v : Fin V,
            (if Finsupp.single i (p ^ (v : ℕ)) = α then cB i v else 0)) = P.coeff α := by
          rw [Finset.sum_eq_single i0]
          · rw [Finset.sum_eq_single v0]
            · have hcond : Finsupp.single i0 (p ^ (v0 : ℕ)) = α := hαiv.symm
              rw [if_pos hcond]
              change P.coeff (Finsupp.single i0 (p ^ (v0 : ℕ))) = P.coeff α
              rw [hcond]
            · intro v hv hvne
              have hnot : Finsupp.single i0 (p ^ (v : ℕ)) ≠ α := by
                intro h
                have hiv : Finsupp.single i0 (p ^ (v : ℕ)) =
                    Finsupp.single i0 (p ^ (v0 : ℕ)) := by
                  rw [h, hαiv]
                exact hvne (hsingle_inj i0 i0 v v0 hiv).2
              rw [if_neg hnot]
            · intro hvnot
              exact absurd (Finset.mem_univ v0) hvnot
          · intro i hi hine
            apply Finset.sum_eq_zero
            intro v hv
            have hnot : Finsupp.single i (p ^ (v : ℕ)) ≠ α := by
              intro h
              have hiv : Finsupp.single i (p ^ (v : ℕ)) =
                  Finsupp.single i0 (p ^ (v0 : ℕ)) := by
                rw [h, hαiv]
              exact hine (hsingle_inj i i0 v v0 hiv).1
            rw [if_neg hnot]
          · intro hinot
            exact absurd (Finset.mem_univ i0) hinot
        rw [hite0, zero_add, hsum_eq]
  have hcK : ∀ i v, cE i v ∈ Kc := by
    intro i v
    exact hcoeff_single_mem i (pow_pos hp_pos (v : ℕ))
  have hex : ∃ i v, cE i v ≠ 0 := by
    by_contra h
    have hall : ∀ i v, cE i v = 0 := by
      intro i v
      by_contra hne
      exact h ⟨i, v, hne⟩
    have hPconst : P = MvPolynomial.C constB := by
      rw [hPdecomp]
      have hsumzero : (∑ i : ι, ∑ v : Fin V,
          MvPolynomial.monomial (Finsupp.single i (p ^ (v : ℕ))) (cB i v)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro v hv
        have hc0 : cB i v = 0 := by
          apply Subtype.ext
          exact hall i v
        rw [hc0, map_zero]
      rw [hsumzero, add_zero]
    have hdeg0 : ord.degree P = 0 := by
      rw [hPconst]
      exact ord.degree_C constB
    exact hPdeg_ne hdeg0
  let Sy : E := ∑ i : ι, ∑ v : Fin V, cE i v * y i ^ (p ^ (v : ℕ))
  let Sd : E := ∑ i : ι, ∑ v : Fin V, cE i v * d i ^ (p ^ (v : ℕ))
  have hmono_eval : ∀ (i : ι) (v : Fin V),
      evY (MvPolynomial.monomial (Finsupp.single i (p ^ (v : ℕ))) (cB i v)) =
        cE i v * y i ^ (p ^ (v : ℕ)) := by
    intro i v
    change (MvPolynomial.aeval y)
      (MvPolynomial.monomial (Finsupp.single i (p ^ (v : ℕ))) (cB i v)) = _
    rw [MvPolynomial.aeval_monomial]
    have hprod : (Finsupp.single i (p ^ (v : ℕ))).prod (fun k e => y k ^ e) =
        y i ^ (p ^ (v : ℕ)) := by
      rw [Finsupp.prod_single_index]
      simp
    rw [hprod]
    rfl
  have hP_eval_eq : evY P = (constB : E) + Sy := by
    rw [hPdecomp]
    change evY (MvPolynomial.C constB +
      ∑ i : ι, ∑ v : Fin V,
        MvPolynomial.monomial (Finsupp.single i (p ^ (v : ℕ))) (cB i v)) = _
    rw [map_add]
    congr 1
    · change evY (MvPolynomial.C constB) = _
      simp [evY]
      rfl
    · dsimp [Sy, cE]
      simp only [map_sum, hmono_eval]
      rfl
  have hP_eq0 : (constB : E) + Sy = 0 := by
    rw [← hP_eval_eq]
    exact hPker
  have hSy_neg : Sy = -(constB : E) := by
    calc Sy = (constB : E) + Sy - (constB : E) := by ring
      _ = -(constB : E) := by rw [hP_eq0]; ring
  have hcomp_term : ∀ (i : ι) (v : Fin V),
      σ (cE i v * y i ^ (p ^ (v : ℕ))) =
        cE i v * y i ^ (p ^ (v : ℕ)) + cE i v * d i ^ (p ^ (v : ℕ)) := by
    intro i v
    rw [map_mul, map_pow, hy i, hcoeff_single_fixed i (pow_pos hp_pos (v : ℕ))]
    have hfrob : (y i + d i) ^ (p ^ (v : ℕ)) =
        y i ^ (p ^ (v : ℕ)) + d i ^ (p ^ (v : ℕ)) :=
      add_pow_char_pow (y i) (d i) p (v : ℕ)
    rw [hfrob]
    ring
  have hσSy : σ Sy = Sy + Sd := by
    dsimp [Sy, Sd]
    have hmap1 : σ (∑ i : ι, ∑ v : Fin V, cE i v * y i ^ (p ^ (v : ℕ))) =
        ∑ i : ι, ∑ v : Fin V, σ (cE i v * y i ^ (p ^ (v : ℕ))) := by
      change σ.toRingHom (∑ i : ι, ∑ v : Fin V,
        cE i v * y i ^ (p ^ (v : ℕ))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change σ.toRingHom (∑ v : Fin V, cE i v * y i ^ (p ^ (v : ℕ))) = _
      rw [map_sum]
      rfl
    rw [hmap1]
    simp_rw [hcomp_term, Finset.sum_add_distrib]
  have hSd_eq : Sd = constB.val - σ constB.val := by
    have h1 : -σ (constB : E) = Sy + Sd := by
      rw [← hσSy, hSy_neg]
      simp
    rw [hSy_neg] at h1
    have h2 : (-σ (constB : E)) + (constB : E) = Sd := by
      rw [h1]
      ring
    calc Sd = (-σ (constB : E)) + (constB : E) := h2.symm
      _ = constB.val - σ constB.val := by ring
  refine ⟨V, cE, g, ?_, ?_, ?_, ?_⟩
  · exact gB.2
  · exact hcK
  · exact hex
  · change Sd = σ g - g
    rw [hSd_eq]
    dsimp [g, gB]
    rw [map_neg]
    ring

set_option maxHeartbeats 800000 in
/-- DG2 (adjoining a multiplicative solution). Let the `y_i` be algebraically independent over
`B`, with `σ y_i = y_i + d_i`, `d_i ∈ B`, and let `ω ≠ 0` satisfy `σ ω = a ω` with `a ∈ B`. If no
nonzero `c ∈ B` and nonzero integer `k` satisfy `σ c = a^k c`, then `ω` and the `y_i` are
algebraically independent over `B` (leading coefficients in the `y`-variables, as in the last
paragraph of the proof of `lem:ghost`(b)). -/
theorem algebraicIndependent_option_of_mul {E : Type*} [Field E] (σ : E ≃+* E) (B : Subfield E)
    (hσB : ∀ x ∈ B, σ x ∈ B) {ι : Type*} [Fintype ι] (y d : ι → E) (hd : ∀ i, d i ∈ B)
    (hy : ∀ i, σ (y i) = y i + d i) (hind : AlgebraicIndependent B y)
    (ω a : E) (hω : ω ≠ 0) (ha : a ∈ B) (hσω : σ ω = a * ω)
    (hno : ∀ (c : E) (k : ℤ), c ∈ B → c ≠ 0 → k ≠ 0 → σ c ≠ a ^ k * c) :
    AlgebraicIndependent B (Option.elim' ω y : Option ι → E) := by
  classical
  let eOrd : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : LinearOrder ι := LinearOrder.lift' eOrd eOrd.injective
  haveI : WellFoundedGT ι := inferInstance
  let ord : MonomialOrder ι := MonomialOrder.degLex
  let evY : (MvPolynomial ι B) →ₐ[B] E := MvPolynomial.aeval y
  have hevY_inj : Function.Injective evY :=
    algebraicIndependent_iff_injective_aeval.mp hind
  let dB : ι → B := fun i => ⟨d i, hd i⟩
  let aB : B := ⟨a, ha⟩
  let σB : B →+* B :=
    { toFun := fun x => ⟨σ x.1, hσB x.1 x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x z => Subtype.ext (by simp [map_mul])
      map_add' := fun x z => Subtype.ext (by simp [map_add])
      map_zero' := Subtype.ext (by simp) }
  have hσB_inj : Function.Injective σB := by
    intro x z h
    apply Subtype.ext
    apply σ.injective
    exact congrArg Subtype.val h
  let τ : (MvPolynomial ι B) →ₐ[B] (MvPolynomial ι B) := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (dB i))
  let σY : (MvPolynomial ι B) →+* (MvPolynomial ι B) := τ.toRingHom.comp (MvPolynomial.map (σ := ι) (R := B) σB)
  have hσY_C : ∀ b : B, σY (MvPolynomial.C b) = MvPolynomial.C (σB b) := by
    intro b
    have hmap : MvPolynomial.map (σ := ι) (R := B) σB (MvPolynomial.C b) = MvPolynomial.C (σB b) := by simp
    rw [show σY (MvPolynomial.C b) =
      τ (MvPolynomial.map (σ := ι) (R := B) σB (MvPolynomial.C b)) from rfl, hmap]
    exact τ.commutes (σB b)
  have hσY_X : ∀ i : ι, σY (MvPolynomial.X i) =
      MvPolynomial.X i + MvPolynomial.C (dB i) := by
    intro i
    have hmap : MvPolynomial.map (σ := ι) (R := B) σB (MvPolynomial.X i) = MvPolynomial.X i := by simp
    rw [show σY (MvPolynomial.X i) =
      τ (MvPolynomial.map (σ := ι) (R := B) σB (MvPolynomial.X i)) from rfl, hmap]
    exact MvPolynomial.aeval_X _ i
  have hτ_inj : Function.Injective τ := by
    let τinv : (MvPolynomial ι B) →ₐ[B] (MvPolynomial ι B) := MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (dB i))
    have hcomp : τinv.comp τ = AlgHom.id B (MvPolynomial ι B) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [τinv, τ, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
        map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      abel
    intro p q h
    have hp := DFunLike.congr_fun hcomp p
    have hq := DFunLike.congr_fun hcomp q
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq
    rw [← hp, ← hq, h]
  have hσY_inj : Function.Injective σY := by
    intro p q h
    apply MvPolynomial.map_injective (σ := ι) (R := B) σB hσB_inj
    apply hτ_inj
    simpa [σY] using h
  have hσY_lc : ∀ p : (MvPolynomial ι B), ord.leadingCoeff (σY p) = σB (ord.leadingCoeff p) := by
    intro p
    change ord.leadingCoeff (τ (MvPolynomial.map (σ := ι) (R := B) σB p)) = _
    have h1 : ord.leadingCoeff (τ (MvPolynomial.map (σ := ι) (R := B) σB p)) =
        ord.leadingCoeff (MvPolynomial.map (σ := ι) (R := B) σB p) :=
      leadingCoeff_translate (m := ord) dB (MvPolynomial.map (σ := ι) (R := B) σB p)
    rw [h1]
    exact leadingCoeff_map_injective (m := ord) σB hσB_inj p
  have hevY_σY : ∀ p : (MvPolynomial ι B), evY (σY p) = σ (evY p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C b =>
        rw [hσY_C b]
        simp only [evY, MvPolynomial.aeval_C]
        rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
        have hX : evY (σY (MvPolynomial.X i)) = σ (y i) := by
          rw [hσY_X i]
          simp only [evY, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          exact (hy i).symm
        calc evY (σY (p * MvPolynomial.X i))
            = evY (σY p * σY (MvPolynomial.X i)) := by rw [map_mul]
          _ = evY (σY p) * evY (σY (MvPolynomial.X i)) := by rw [map_mul]
          _ = σ (evY p) * σ (y i) := by rw [hp, hX]
          _ = σ (evY p * y i) := by rw [map_mul]
          _ = σ (evY (p * MvPolynomial.X i)) := by
              rw [show evY (p * MvPolynomial.X i) = evY p * y i by
                rw [map_mul, MvPolynomial.aeval_X]]
  have hσeval : ∀ R : Polynomial (MvPolynomial ι B),
      Polynomial.eval₂ evY (a * ω) (R.map σY) = σ (Polynomial.eval₂ evY ω R) := by
    intro R
    induction R using Polynomial.induction_on' with
    | monomial n c =>
        rw [Polynomial.map_monomial]
        simp only [Polynomial.eval₂_monomial]
        rw [map_mul, map_pow, hσω]
        congr 1
        simpa using hevY_σY c
    | add R1 R2 h1 h2 =>
        simp only [Polynomial.map_add, Polynomial.eval₂_add, map_add, h1, h2]
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hω
    apply σ.injective
    rw [hσω, ha0, zero_mul, map_zero]
  have haB_ne : aB ≠ 0 := fun h0 => ha_ne (congrArg Subtype.val h0)
  let z : MvPolynomial ι B := MvPolynomial.C aB
  have hz_ne : z ≠ 0 := by
    intro h0
    apply haB_ne
    apply (MvPolynomial.C_eq_zero (σ := ι) (R := B)).mp
    simpa [z] using h0
  have hevY_z : evY z = a := by
    change (MvPolynomial.aeval y) (MvPolynomial.C aB) = a
    rw [MvPolynomial.aeval_C]
    rfl
  have hQ_eval : ∀ P : Polynomial (MvPolynomial ι B),
      Polynomial.eval₂ evY ω P = 0 →
      Polynomial.eval₂ evY ω ((P.map σY).comp (Polynomial.C z * Polynomial.X)) = 0 := by
    intro P hP
    rw [Polynomial.eval₂_comp]
    have hq : Polynomial.eval₂ evY ω (Polynomial.C z * Polynomial.X) = a * ω := by
      simp [Polynomial.eval₂_C, Polynomial.eval₂_X, hevY_z]
    rw [hq, hσeval P, hP, map_zero]
  have hzero : ∀ P : Polynomial (MvPolynomial ι B),
      Polynomial.eval₂ evY ω P = 0 → P = 0 := by
    suffices H : ∀ n, ∀ P : Polynomial (MvPolynomial ι B),
        P.natDegree = n → Polynomial.eval₂ evY ω P = 0 → P = 0 from
      fun P => H P.natDegree P rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hdeg heval
      by_contra hPne
      cases n with
      | zero =>
          have hP0 : P = Polynomial.C (P.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hdeg
          rw [hP0] at heval
          simp only [Polynomial.eval₂_C] at heval
          have hc0 : P.coeff 0 = 0 := hevY_inj (by simpa using heval)
          apply hPne
          rw [hP0, hc0, map_zero]
      | succ m =>
          let pm : MvPolynomial ι B := P.coeff (m + 1)
          have hpm_ne : pm ≠ 0 := by
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hPne
            change P.coeff P.natDegree ≠ 0 at hlc
            rw [hdeg] at hlc
            exact hlc
          let Q : Polynomial (MvPolynomial ι B) :=
            (P.map σY).comp (Polynomial.C z * Polynomial.X)
          have hQ_eval0 : Polynomial.eval₂ evY ω Q = 0 := hQ_eval P heval
          have hQcoeff (j : ℕ) : Q.coeff j = σY (P.coeff j) * z ^ j := by
            change ((P.map σY).comp (Polynomial.C z * Polynomial.X)).coeff j = _
            rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]
          have hQ_le : Q.natDegree ≤ m + 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            rw [hQcoeff]
            have hPN : P.coeff N = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
            rw [hPN, map_zero, zero_mul]
          have hQ_coeff_ne : Q.coeff (m + 1) ≠ 0 := by
            rw [hQcoeff]
            refine mul_ne_zero ?_ (pow_ne_zero _ hz_ne)
            intro h0
            apply hpm_ne
            apply hσY_inj
            simpa using h0
          have hQ_deg : Q.natDegree = m + 1 :=
            Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hQ_le hQ_coeff_ne
          have hlcP : Polynomial.leadingCoeff P = pm := by
            change P.coeff P.natDegree = _
            rw [hdeg]
          have hlcQ : Polynomial.leadingCoeff Q = σY pm * z ^ (m + 1) := by
            change Q.coeff Q.natDegree = _
            rw [hQ_deg]
            rw [hQcoeff]
          let R : Polynomial (MvPolynomial ι B) :=
            Polynomial.C (Polynomial.leadingCoeff P) * Q -
              Polynomial.C (Polynomial.leadingCoeff Q) * P
          have hR_eval : Polynomial.eval₂ evY ω R = 0 := by
            simp [R, Polynomial.eval₂_sub, Polynomial.eval₂_mul, heval, hQ_eval0]
          have hRcoeff (N : ℕ) : R.coeff N =
              Polynomial.leadingCoeff P * Q.coeff N -
                Polynomial.leadingCoeff Q * P.coeff N := by
            simp [R, Polynomial.coeff_C_mul]
          have hR_le : R.natDegree ≤ m := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            rw [hRcoeff]
            by_cases hNm : N = m + 1
            · subst hNm
              have hQc : Q.coeff (m + 1) = Polynomial.leadingCoeff Q := by
                change Q.coeff (m + 1) = Q.coeff Q.natDegree
                rw [hQ_deg]
              have hPc : P.coeff (m + 1) = Polynomial.leadingCoeff P := by
                change P.coeff (m + 1) = P.coeff P.natDegree
                rw [hdeg]
              rw [hQc, hPc]
              ring
            · have hNgt : m + 1 < N := by omega
              have hPzero : P.coeff N = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hQzero : Q.coeff N = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hPzero, hQzero]
              ring
          have hRlt : R.natDegree < m + 1 :=
            lt_of_le_of_lt hR_le (Nat.lt_succ_self m)
          have hRzero : R = 0 := ih R.natDegree hRlt R rfl hR_eval
          have hPQ : Polynomial.C (Polynomial.leadingCoeff P) * Q =
              Polynomial.C (Polynomial.leadingCoeff Q) * P := by
            have h := sub_eq_zero.mp hRzero
            simpa [R] using h
          have hex : ∃ j, j < m + 1 ∧ P.coeff j ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            have hPeq : P = Polynomial.C (P.coeff (m + 1)) * Polynomial.X ^ (m + 1) := by
              conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
              rw [Finset.sum_eq_single (m + 1)]
              · intro j hj hjne
                rw [Finset.mem_range] at hj
                have hjm : j < m + 1 := by omega
                rw [hcon j hjm]
                simp
              · intro hm
                exfalso
                exact hm (by rw [Finset.mem_range, hdeg]; omega)
            have heval_pm := heval
            rw [hPeq] at heval_pm
            have hprod : evY pm * ω ^ (m + 1) = 0 := by
              simpa [Polynomial.eval₂_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_pow, Polynomial.eval₂_X] using heval_pm
            rcases mul_eq_zero.mp hprod with h1 | h2
            · exact hpm_ne (hevY_inj (by simpa using h1))
            · exact pow_ne_zero _ hω h2
          obtain ⟨j0, hj0_lt, hpj_ne⟩ := hex
          have hcoeff_eq := congrArg
            (fun T : Polynomial (MvPolynomial ι B) => T.coeff j0) hPQ
          have heq1 : Polynomial.leadingCoeff P * Q.coeff j0 =
              Polynomial.leadingCoeff Q * P.coeff j0 := by
            simpa [Polynomial.coeff_C_mul] using hcoeff_eq
          rw [hlcP, hlcQ, hQcoeff j0] at heq1
          let cm : MvPolynomial ι B := pm
          let cj : MvPolynomial ι B := P.coeff j0
          have hcm_ne : cm ≠ 0 := hpm_ne
          have hcj_ne : cj ≠ 0 := hpj_ne
          have heq_poly : cm * (σY cj * z ^ j0) =
              (σY cm * z ^ (m + 1)) * cj := by
            simpa [cm, cj] using heq1
          have hcl_ne : ord.leadingCoeff cj ≠ 0 := by
            intro h0
            exact hcj_ne ((ord.leadingCoeff_eq_zero_iff).mp h0)
          have hcml_ne : ord.leadingCoeff cm ≠ 0 := by
            intro h0
            exact hcm_ne ((ord.leadingCoeff_eq_zero_iff).mp h0)
          have hlc_eq := congrArg (fun s : MvPolynomial ι B => ord.leadingCoeff s) heq_poly
          let cl : B := ord.leadingCoeff cj
          let cml : B := ord.leadingCoeff cm
          have hB_eq : cml * (σB cl * aB ^ j0) =
              (σB cml * aB ^ (m + 1)) * cl := by
            simpa [cl, cml, cm, cj, z, pm, map_mul, ord.leadingCoeff_mul,
              hσY_lc, ord.leadingCoeff_pow, ord.leadingCoeff_C] using hlc_eq
          have hB1 : cml * σB cl = σB cml * aB ^ (m + 1 - j0) * cl := by
            have hpow : aB ^ (m + 1) = aB ^ j0 * aB ^ (m + 1 - j0) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hpow] at hB_eq
            have h' : aB ^ j0 * (cml * σB cl) =
                aB ^ j0 * (σB cml * aB ^ (m + 1 - j0) * cl) := by
              linear_combination hB_eq
            exact mul_left_cancel₀ (pow_ne_zero _ haB_ne) h'
          have hclB_ne : cl ≠ 0 := by simpa [cl] using hcl_ne
          have hcmlB_ne : cml ≠ 0 := by simpa [cml] using hcml_ne
          let cB : B := cl * cml⁻¹
          have hcB_ne : cB ≠ 0 := mul_ne_zero hclB_ne (inv_ne_zero hcmlB_ne)
          have hσcml_ne : σB cml ≠ 0 := by
            intro h0
            exact hcmlB_ne (hσB_inj (by simpa using h0))
          have hσcB : σB cB = aB ^ (m + 1 - j0) * cB := by
            dsimp [cB]
            rw [map_mul, map_inv₀]
            field_simp [hcmlB_ne, hσcml_ne]
            linear_combination hB1
          have hcE_ne : cB.1 ≠ 0 := by
            intro h0
            apply hcB_ne
            apply Subtype.ext
            simpa using h0
          have hc_eq : σ cB.1 = a ^ (((m + 1 - j0 : ℕ) : ℤ)) * cB.1 := by
            have hv := congrArg Subtype.val hσcB
            rw [zpow_natCast]
            simpa [aB, cB, σB] using hv
          exact hno cB.1 ((m + 1 - j0 : ℕ) : ℤ) cB.2 hcE_ne (by omega) hc_eq
  have hbridge : ∀ P0 : MvPolynomial (Option ι) B,
      MvPolynomial.aeval (Option.elim' ω y) P0 =
        Polynomial.eval₂ evY ω (MvPolynomial.optionEquivLeft B ι P0) := by
    intro P0
    induction P0 using MvPolynomial.induction_on with
    | C b =>
        simp [evY, MvPolynomial.aeval_C, MvPolynomial.optionEquivLeft_C]
    | add P1 P2 h1 h2 =>
        simp [map_add, h1, h2]
    | mul_X P1 i h1 =>
        cases i with
        | none =>
            simp [map_mul, h1, MvPolynomial.optionEquivLeft_X_none, evY]
        | some j =>
            simp [map_mul, h1, MvPolynomial.optionEquivLeft_X_some, evY]
  rw [algebraicIndependent_iff_injective_aeval]
  intro P0 Q0 hPQ
  apply (MvPolynomial.optionEquivLeft B ι).injective
  have hzero_eval : Polynomial.eval₂ evY ω
      ((MvPolynomial.optionEquivLeft B ι) (P0 - Q0)) = 0 := by
    have hsub : MvPolynomial.aeval (Option.elim' ω y) (P0 - Q0) = 0 := by
      simp [map_sub, hPQ]
    rw [← hbridge (P0 - Q0)]
    exact hsub
  have hsubzero := hzero _ hzero_eval
  have hsubzero' : P0 - Q0 = 0 :=
    (MvPolynomial.optionEquivLeft B ι).injective (by simpa using hsubzero)
  simpa using (sub_eq_zero.mp hsubzero')

end DenisAxSchanuel
