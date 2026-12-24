module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import UnifiedDrinfeldSchanuel.Carlitz.Polynomial.MinimalPeriodDegree

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Multivariate minimality (Note 18, §3)

A relation `P(x, H) = 0` with `P ∈ K[X₁, …, X_t][Y]` is chosen with least total
degree `D` in the `X`-variables, then least degree `B` in `Y`.

* Lemma 1: the monomials `x^a` with `|a| < D` are linearly independent over `K[H]`
  (no relation `∑ c_a(H) x^a = 0` with nonzero polynomials `c_a`).
* Lemma 2: the terms `P_b(x) H^b`, `b > 0`, `P_b ≠ 0`, are linearly independent
  over `K`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {t : ℕ}

/-- `X`-degree of a relation: the largest total degree of its `Y`-coefficients. -/
def xDegree (P : Polynomial (MvPolynomial (Fin t) K)) : ℕ :=
  P.support.sup fun b => (P.coeff b).totalDegree

/-- Evaluation at `X = x`, `Y = H`. -/
def evalRel (x : Fin t → E) (H : E) (P : Polynomial (MvPolynomial (Fin t) K)) : E :=
  aevalTower (MvPolynomial.aeval x) H P

/-- A nonzero relation between `x` and `H`. -/
def IsRel (x : Fin t → E) (H : E) (P : Polynomial (MvPolynomial (Fin t) K)) : Prop :=
  P ≠ 0 ∧ evalRel x H P = 0

/-- Minimal in the lexicographic order: `X`-degree first, then `Y`-degree. -/
def IsMinRel (x : Fin t → E) (H : E) (P : Polynomial (MvPolynomial (Fin t) K)) : Prop :=
  IsRel x H P ∧ ∀ Q : Polynomial (MvPolynomial (Fin t) K), IsRel x H Q →
    xDegree P < xDegree Q ∨ (xDegree P = xDegree Q ∧ P.natDegree ≤ Q.natDegree)

theorem exists_minRel (x : Fin t → E) (H : E)
    (h : ∃ P : Polynomial (MvPolynomial (Fin t) K), IsRel x H P) :
    ∃ P : Polynomial (MvPolynomial (Fin t) K), IsMinRel x H P := by
  classical
  have h1 : ∃ D, ∃ P : Polynomial (MvPolynomial (Fin t) K), IsRel x H P ∧ xDegree P = D := by
    obtain ⟨P, hP⟩ := h
    exact ⟨_, P, hP, rfl⟩
  let D := Nat.find h1
  have h2 : ∃ B, ∃ P : Polynomial (MvPolynomial (Fin t) K),
      IsRel x H P ∧ xDegree P = D ∧ P.natDegree = B := by
    obtain ⟨P, hP, hD⟩ := Nat.find_spec h1
    exact ⟨_, P, hP, hD, rfl⟩
  obtain ⟨P, hP, hD, hB⟩ := Nat.find_spec h2
  refine ⟨P, hP, fun Q hQ => ?_⟩
  have hDQ : D ≤ xDegree Q := Nat.find_min' h1 ⟨Q, hQ, rfl⟩
  rcases hDQ.lt_or_eq with hlt | heq
  · exact Or.inl (hD ▸ hlt)
  · refine Or.inr ⟨hD.trans heq, ?_⟩
    have := Nat.find_min' h2 ⟨Q, hQ, heq.symm, rfl⟩
    omega

theorem totalDegree_coeff_le_xDegree (P : Polynomial (MvPolynomial (Fin t) K)) (b : ℕ) :
    (P.coeff b).totalDegree ≤ xDegree P := by
  by_cases hb : b ∈ P.support
  · exact Finset.le_sup (f := fun b => (P.coeff b).totalDegree) hb
  · rw [notMem_support_iff.mp hb, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

theorem xDegree_le {P : Polynomial (MvPolynomial (Fin t) K)} {D : ℕ}
    (h : ∀ b, (P.coeff b).totalDegree ≤ D) : xDegree P ≤ D :=
  Finset.sup_le fun b _ => h b

/-- **Lemma 1 (Note 18).** Under a minimal relation, the monomials of total degree
below `D` are linearly independent over `K[H]`. -/
theorem eq_zero_of_low_relation {x : Fin t → E} {H : E}
    {P : Polynomial (MvPolynomial (Fin t) K)} (hP : IsMinRel x H P)
    (S : Finset (Fin t →₀ ℕ)) (hS : ∀ a ∈ S, (a.sum fun _ ↦ id) < xDegree P)
    (c : (Fin t →₀ ℕ) → Polynomial K)
    (h : ∑ a ∈ S, aeval H (c a) * MvPolynomial.aeval x (MvPolynomial.monomial a 1) = 0) :
    ∀ a ∈ S, c a = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨a0, ha0, hc0⟩ := hne
  let Q : Polynomial (MvPolynomial (Fin t) K) :=
    ∑ a ∈ S, (c a).sum fun b κ => Polynomial.monomial b (MvPolynomial.monomial a κ)
  have hQcoeff (b : ℕ) : Q.coeff b = ∑ a ∈ S, MvPolynomial.monomial a ((c a).coeff b) := by
    simp only [Q, finsetSum_coeff, Polynomial.sum_def, coeff_monomial]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro hb; simp [notMem_support_iff.mp hb]
  have hdeg : xDegree Q < xDegree P := by
    have hD : 0 < xDegree P := lt_of_le_of_lt (Nat.zero_le _) (hS a0 ha0)
    obtain ⟨D', hD'⟩ : ∃ D', D' + 1 = xDegree P := ⟨xDegree P - 1, by omega⟩
    have : xDegree Q ≤ D' := by
      apply xDegree_le
      intro b
      rw [hQcoeff]
      apply (MvPolynomial.totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro a ha
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      have := hS a ha
      omega
    omega
  have hQ0 : Q ≠ 0 := by
    obtain ⟨b, hb⟩ : ∃ b, (c a0).coeff b ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hc0 (by ext n; simpa using h' n)
    intro hQ
    apply hb
    have h1 := congrArg (fun Q : Polynomial (MvPolynomial (Fin t) K) =>
      (Q.coeff b).coeff a0) hQ
    simp only [hQcoeff, coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single a0 (fun a _ ha => by simp [ha]) (fun h => absurd ha0 h)] at h1
    simpa using h1
  have hQev : evalRel x H Q = 0 := by
    rw [← h]
    simp only [evalRel, Q, map_sum, Polynomial.sum_def, ← C_mul_X_pow_eq_monomial, map_mul,
      map_pow, aevalTower_C, aevalTower_X]
    apply Finset.sum_congr rfl
    intro a _
    conv_rhs => rw [(c a).as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
    ring
  rcases hP.2 Q ⟨hQ0, hQev⟩ with hlt | ⟨heq, _⟩
  · omega
  · omega

/-- **Lemma 2 (Note 18).** Under a minimal relation, the positive period-degree terms
`P_b(x) H^b` are linearly independent over `K`. -/
theorem linearIndependent_posTerms {x : Fin t → E} {H : E} (hH : H ≠ 0)
    {P : Polynomial (MvPolynomial (Fin t) K)} (hP : IsMinRel x H P) :
    LinearIndependent K (fun b : {b : ℕ // b ∈ P.support ∧ 0 < b} =>
      MvPolynomial.aeval x (P.coeff b.val) * H ^ b.val) := by
  classical
  let I := {b : ℕ // b ∈ P.support ∧ 0 < b}
  apply linearIndependent_of_minRel hH (fun b : I => MvPolynomial.aeval x (P.coeff b.val))
    (fun b => b.val) (fun b => b.property.2)
  intro l hl hzero
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hl
  have hexp : Function.Injective (fun b : I => b.val - 1) := by
    intro a b hab
    apply Subtype.ext
    change a.val - 1 = b.val - 1 at hab
    have ha := a.property.2
    have hb := b.property.2
    omega
  let Q : Polynomial (MvPolynomial (Fin t) K) :=
    ∑ b ∈ l.support, monomial (b.val - 1) (MvPolynomial.C (l b) * P.coeff b.val)
  have hc (b : I) (hb : b ∈ l.support) :
      Q.coeff (b.val - 1) = MvPolynomial.C (l b) * P.coeff b.val := by
    dsimp only [Q]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b hb]
    · simp
    · intro a _ ha
      rw [coeff_monomial, Finsupp.single_eq_of_ne]
      exact fun he => ha (hexp he.symm)
  have hQ : Q ≠ 0 := by
    intro h
    have hp : P.coeff i.val ≠ 0 := mem_support_iff.mp i.property.1
    have hlc : MvPolynomial.C (l i) ≠ (0 : MvPolynomial (Fin t) K) := fun hC =>
      (Finsupp.mem_support_iff.mp hi) (MvPolynomial.C_eq_zero.mp hC)
    exact mul_ne_zero hlc hp (by simpa only [h, coeff_zero] using (hc i hi).symm)
  have hEval : evalRel x H Q = 0 := by
    have hmono (b : I) :
        aevalTower (MvPolynomial.aeval x) H
            (monomial (b.val - 1) (MvPolynomial.C (l b) * P.coeff b.val)) =
          l b • MvPolynomial.aeval x (P.coeff b.val) * H ^ (b.val - 1) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalTower_X, aevalTower_C,
        map_mul, MvPolynomial.aeval_C, Algebra.smul_def]
    simpa only [evalRel, Q, map_sum, hmono] using hzero
  have hxdeg : xDegree Q ≤ xDegree P := by
    apply xDegree_le
    intro b
    simp only [Q, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact totalDegree_coeff_le_xDegree P _
    · simp
  have hdeg : Q.natDegree ≤ P.natDegree - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro b _
    exact (natDegree_monomial_le _).trans (Nat.sub_le_sub_right
      (le_natDegree_of_mem_supp _ b.property.1) 1)
  have hiDeg := le_natDegree_of_mem_supp i.val i.property.1
  have hiPos := i.property.2
  rcases hP.2 Q ⟨hQ, hEval⟩ with hlt | ⟨_, hle⟩
  · omega
  · omega

end

end Carlitz
