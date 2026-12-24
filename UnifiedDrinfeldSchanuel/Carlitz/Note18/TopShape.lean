module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11
public import UnifiedDrinfeldSchanuel.Carlitz.Polynomial.AdditivePowers

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The top translation coefficient has pure `p`-power monomials (R4c, R5d)

Let `G = F_{f*}` be the top translation coefficient; it is additive in every commutative
`A`-algebra (R4b, `aeval_transCoeff_add`). Then (`topShape_holds`):

* `G(y) = ∑_i G(y_i e_i)` (`aeval_eq_sum_single`), so with `f_i = G(0, …, Y, …, 0) ∈ A[Y]`,
  `G = ∑_i f_i(X_i)` and every monomial of `G` is a pure power `Y_i^n`;
* each `f_i` is a formally additive polynomial, so its exponents are powers of the
  characteristic (`IsAdditivePolynomial.support_powers`, C10).
-/

namespace Carlitz

open Polynomial

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F)

/-- The `i`-th univariate restriction `G(0, …, Y, …, 0)`. -/
def restr (G : MvPolynomial (Fin R.t) (A F)) (i : Fin R.t) : Polynomial (A F) :=
  MvPolynomial.aeval (fun j => if j = i then (X : Polynomial (A F)) else 0) G

/-- Evaluating at `q e_i` is evaluating the restriction at `q`. -/
theorem aeval_ite_eq_restr {S : Type*} [CommSemiring S] [Algebra (A F) S]
    (G : MvPolynomial (Fin R.t) (A F)) (i : Fin R.t) (q : S) :
    MvPolynomial.aeval (fun j => if j = i then q else 0) G = Polynomial.aeval q (R.restr G i) := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun j => if j = i then (X : Polynomial (A F)) else 0) (Polynomial.aeval (R := A F) q))
  simp only [AlgHom.comp_apply] at h
  rw [restr, h]
  congr 2
  funext j
  split_ifs <;> simp

/-- Coefficients of `p(X_i)` in several variables. -/
theorem coeff_aeval_X (i : Fin R.t) (p : Polynomial (A F)) (m : Fin R.t →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin R.t) (A F)) p).coeff m =
      if m = Finsupp.single i (m i) then p.coeff (m i) else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, coeff_monomial_apply]
    by_cases h : Finsupp.single i n = m
    · subst h
      simp
    · have h1 : ¬ (m = Finsupp.single i (m i) ∧ n = m i) := by
        rintro ⟨h2, h3⟩
        exact h (by rw [h3]; exact h2.symm)
      split_ifs with h2 h3 <;> first | rfl | (exfalso; exact h (by rw [h3]; exact h2.symm))

end KernelRel

/-- **R4c + R5d.** -/
theorem topShape_holds : TopShape F := by
  intro R p _ _ P₀ fs hne hmax
  set G := R.transCoeff P₀ fs
  have hadd : ∀ {S : Type u} [CommRing S] [Algebra (A F) S] (w v : Fin R.t → S),
      MvPolynomial.aeval (w + v) G = MvPolynomial.aeval w G + MvPolynomial.aeval v G :=
    fun w v => R.aeval_transCoeff_add P₀ fs hne hmax w v
  have hzero : ∀ {S : Type u} [CommRing S] [Algebra (A F) S],
      MvPolynomial.aeval (0 : Fin R.t → S) G = 0 := by
    intro S _ _
    have h := hadd (0 : Fin R.t → S) 0
    rw [add_zero] at h
    linear_combination -h
  -- `G = ∑_i f_i(X_i)`
  have hdecomp : G = ∑ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin R.t) (A F))
      (R.restr G i) := by
    have hsum : ∀ s : Finset (Fin R.t), MvPolynomial.aeval
        (∑ i ∈ s, Pi.single i (MvPolynomial.X i : MvPolynomial (Fin R.t) (A F))) G =
        ∑ i ∈ s, MvPolynomial.aeval (Pi.single i (MvPolynomial.X i)) G := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hzero
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have hX : (MvPolynomial.X : Fin R.t → MvPolynomial (Fin R.t) (A F)) =
        ∑ i, Pi.single i (MvPolynomial.X i) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← MvPolynomial.aeval_X_left_apply G, hX]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (Pi.single i (MvPolynomial.X i : MvPolynomial (Fin R.t) (A F))) =
        fun j => if j = i then MvPolynomial.X i else 0 := by
      funext j; simp [Pi.single_apply]
    rw [hs, R.aeval_ite_eq_restr G i]
  -- `f_i` is formally additive
  have hfadd : ∀ i, IsAdditivePolynomial (R.restr G i) := by
    intro i
    have h := hadd (S := Polynomial (Polynomial (A F)))
      (fun j => if j = i then X else 0) (fun j => if j = i then C X else 0)
    have hwv : ((fun j => if j = i then (X : Polynomial (Polynomial (A F))) else 0) +
        fun j => if j = i then C X else 0) = fun j => if j = i then X + C X else 0 := by
      funext j; by_cases hj : j = i <;> simp [hj]
    rw [hwv] at h
    have key : Polynomial.aeval (X + C X : Polynomial (Polynomial (A F))) (R.restr G i) =
        Polynomial.aeval (X : Polynomial (Polynomial (A F))) (R.restr G i) +
          Polynomial.aeval (C X : Polynomial (Polynomial (A F))) (R.restr G i) := by
      have h1 := R.aeval_ite_eq_restr G i (X + C X : Polynomial (Polynomial (A F)))
      have h2 := R.aeval_ite_eq_restr G i (X : Polynomial (Polynomial (A F)))
      have h3 := R.aeval_ite_eq_restr G i (C X : Polynomial (Polynomial (A F)))
      exact h1.symm.trans (h.trans (congrArg₂ (· + ·) h2 h3))
    unfold IsAdditivePolynomial
    have e1 : ∀ f : Polynomial (A F), Polynomial.aeval (X : Polynomial (Polynomial (A F))) f =
        f.map C := by
      intro f
      rw [Polynomial.aeval_def, ← eval₂_C_X (p := f.map C), eval₂_map]
      rfl
    have e2 : ∀ f : Polynomial (A F), Polynomial.aeval (C X : Polynomial (Polynomial (A F))) f =
        C f := by
      intro f
      rw [Polynomial.aeval_def]
      conv_rhs => rw [← eval₂_C_X (p := f)]
      rw [hom_eval₂]
      rfl
    have e3 : ∀ f : Polynomial (A F), taylor (X : Polynomial (A F)) (f.map C) =
        Polynomial.aeval (X + C X : Polynomial (Polynomial (A F))) f := by
      intro f
      rw [taylor_apply, comp, eval₂_map, Polynomial.aeval_def]
      rfl
    rw [e3, key, e1, e2]
  -- conclusion
  intro m hm
  have hcoeff : G.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [hdecomp, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [R.coeff_aeval_X] at hi
  split_ifs at hi with hmi
  · obtain ⟨k, hk⟩ := (hfadd i).support_powers (mem_support_iff.mpr hi)
    exact ⟨i, k, by rw [hmi, hk]⟩
  · exact absurd rfl hi

end

end Carlitz
