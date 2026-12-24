module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Minimal period-degree lemma

Note 15, §3 (Lemma 1).  Suppose `H ≠ 0` in a commutative `k`-algebra `A`
without zero divisors, and a nonzero affine `q`-linearized relation
`P = ∑_b S_b X^b`, `P(e,H)=0`, has least `H`-degree `B`.  For `u_b = S_b(e)·H^b`,
the positive-degree terms `{u_b : b ∈ I₊}` are `k`-linearly independent: a
vanishing combination `∑ a_b u_b = 0`, `a ≠ 0`, divided by `H`, gives a nonzero
relation `∑ a_b S_b(e) H^{b-1} = 0` of `H`-degree `B-1 < B`, contradicting
minimality.

The least-degree relation is encoded by a polynomial in `H` over the
polynomial ring in the exponential variable. The division step constructs
a new relation in that same class.
-/

namespace Carlitz

open Finset BigOperators

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- `H^n = H^{n-1} * H` for `1 ≤ n`. -/
theorem H_pow_succ {H : A} {n : ℕ} (hn : 1 ≤ n) : H ^ n = H ^ (n - 1) * H := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]

/-- Division step: `(∑_j w_j H^{j+1}) = 0 → ∑_j w_j H^j = 0`
(`H ≠ 0`, `A` without zero divisors). -/
theorem divH_lower [NoZeroDivisors A] {H : A} (hH : H ≠ 0) {s : Finset ℕ} (w : ℕ → A)
    (h : ∑ j ∈ s, w j * H ^ (j + 1) = 0) : ∑ j ∈ s, w j * H ^ j = 0 := by
  have hfactor : (∑ j ∈ s, w j * H ^ j) * H = 0 := by
    rw [Finset.sum_mul]
    have : ∀ j ∈ s, w j * H ^ j * H = w j * H ^ (j + 1) := fun j _ => by rw [pow_succ]; ring
    rw [Finset.sum_congr rfl this, h]
  rcases mul_eq_zero.mp hfactor with hz | hz
  · exact hz
  · exact absurd hz hH

/-- **Minimal period-degree lemma.**  `{v_i * H^{b_i}}` is `k`-linearly independent. -/
theorem linearIndependent_of_minRel [NoZeroDivisors A] {H : A} (hH : H ≠ 0) {ι : Type*}
    (v : ι → A) (bi : ι → ℕ) (hI : ∀ i, 1 ≤ bi i)
    (hmin : ∀ l : ι →₀ k, l ≠ 0 →
      (∑ i ∈ l.support, l i • v i * H ^ (bi i - 1)) ≠ 0) :
    LinearIndependent k (fun i => v i * H ^ bi i) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hlne
  apply hmin l hlne
  -- `∑ l_i v_i H^{b_i} = 0` from `hl`
  have hzero : ∑ i ∈ l.support, (l i • v i * H ^ (bi i - 1)) * H = 0 := by
    have hconv : ∀ i ∈ l.support, (l i • v i * H ^ (bi i - 1)) * H = l i • (v i * H ^ bi i) :=
      fun i hi => by
        calc (l i • v i * H ^ (bi i - 1)) * H
            = l i • v i * (H ^ (bi i - 1) * H) := mul_assoc _ _ _
          _ = l i • v i * H ^ bi i := by rw [← pow_succ, Nat.sub_add_cancel (hI i)]
          _ = l i • (v i * H ^ bi i) := smul_mul_assoc _ _ _
    rw [Finset.sum_congr rfl hconv]
    exact hl
  -- `(∑ X_i) * H = 0 → ∑ X_i = 0`
  have hfactor : (∑ i ∈ l.support, l i • v i * H ^ (bi i - 1)) * H = 0 := by
    rw [Finset.sum_mul]; exact hzero
  rcases mul_eq_zero.mp hfactor with hz | hz
  · exact hz
  · exact absurd hz hH

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Every exponential exponent in a period relation lies in the prescribed set.
For affine Frobenius relations take `allowed j := j = 0 ∨ ∃ i, j = q ^ i`. -/
def PeriodRelation (allowed : ℕ → Prop) (e H : E)
    (P : Polynomial (Polynomial K)) : Prop :=
  P ≠ 0 ∧ aevalTower (aeval e) H P = 0 ∧
    ∀ b j, ((P.coeff b).coeff j) ≠ 0 → allowed j

/-- A nonzero relation of least period degree has linearly independent
positive-degree terms, indexed by its support. -/
theorem linearIndependent_of_leastPeriodRelation {allowed : ℕ → Prop} {e H : E}
    (hH : H ≠ 0) {P : Polynomial (Polynomial K)} (hP : PeriodRelation allowed e H P)
    (hmin : ∀ Q : Polynomial (Polynomial K), PeriodRelation allowed e H Q →
      P.natDegree ≤ Q.natDegree) :
    LinearIndependent K (fun b : {b : ℕ // b ∈ P.support ∧ 0 < b} =>
      aeval e (P.coeff b.val) * H ^ b.val) := by
  classical
  let I := {b : ℕ // b ∈ P.support ∧ 0 < b}
  apply linearIndependent_of_minRel hH (fun b : I => aeval e (P.coeff b.val))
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
  let Q : Polynomial (Polynomial K) :=
    ∑ b ∈ l.support, monomial (b.val - 1) (C (l b) * P.coeff b.val)
  have hc (b : I) (hb : b ∈ l.support) :
      Q.coeff (b.val - 1) = C (l b) * P.coeff b.val := by
    dsimp only [Q]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b hb]
    · simp
    · intro a _ ha
      rw [coeff_monomial, Finsupp.single_eq_of_ne]
      exact fun he => ha (hexp he.symm)
  have hQ : Q ≠ 0 := by
    intro h
    have hp : P.coeff i.val ≠ 0 := mem_support_iff.mp i.property.1
    have hlc : C (l i) ≠ 0 := fun hC => (Finsupp.mem_support_iff.mp hi) (C_eq_zero.mp hC)
    exact mul_ne_zero hlc hp (by simpa only [h, coeff_zero] using (hc i hi).symm)
  have hEval : aevalTower (aeval e) H Q = 0 := by
    have hmono (b : I) :
        aevalTower (aeval e) H (monomial (b.val - 1) (C (l b) * P.coeff b.val)) =
          l b • aeval e (P.coeff b.val) * H ^ (b.val - 1) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalTower_X, aevalTower_C,
        map_mul, aeval_C, Algebra.smul_def]
    simpa only [Q, map_sum, hmono] using hzero
  have hAllowed (b j : ℕ) (hj : (Q.coeff b).coeff j ≠ 0) : allowed j := by
    by_cases h : ∃ a ∈ l.support, a.val - 1 = b
    · obtain ⟨a, ha, rfl⟩ := h
      rw [hc a ha, coeff_C_mul] at hj
      exact hP.2.2 a.val j (right_ne_zero_of_mul hj)
    · exfalso
      apply hj
      have hQb : Q.coeff b = 0 := by
        dsimp only [Q]
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro a ha
        rw [coeff_monomial, Finsupp.single_eq_of_ne]
        exact fun he => h ⟨a, ha, he.symm⟩
      rw [hQb, coeff_zero]
  have hdeg : Q.natDegree ≤ P.natDegree - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro b _
    exact (natDegree_monomial_le _).trans (Nat.sub_le_sub_right
      (le_natDegree_of_mem_supp _ b.property.1) 1)
  have hiDeg := le_natDegree_of_mem_supp i.val i.property.1
  have hiPos := i.property.2
  have hle := hmin Q ⟨hQ, hEval, hAllowed⟩
  omega

end

end Carlitz
