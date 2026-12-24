module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodRel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Explicit translation coefficients

For `p = ∑_m c_m X^m` and an exponent vector `f`,
`F_f(Y) = ∑_{m ≥ f, m ≠ f} binom(m, f) c_m Y^{m - f}` with `binom(m, f) = ∏_i C(m_i, f_i)`.
Then `p(y + δ) - p(y) = ∑_f y^f F_f(δ)` (`evalTw_add_sub_trans`), each `F_f` has no constant
term, and only `f` with `|f| < deg p` occur. This is the decomposition of [P, (5.19)] in a
form whose degree bookkeeping is immediate.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F)

/-- The finitely many exponent vectors `f ≤ m` for `m` in the support of `p`. -/
def transIdx (p : MvPolynomial (Fin R.t) (A F)) : Finset (Fin R.t → ℕ) :=
  p.support.biUnion fun m => Fintype.piFinset fun i => Finset.range (m i + 1)

/-- The monomials of `p` lying strictly above `f`. -/
def above (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ) : Finset (Fin R.t →₀ ℕ) :=
  p.support.filter fun m => (∀ i, f i ≤ m i) ∧ (⇑m ≠ f)

/-- The translation coefficient `F_f(Y)`. -/
def transCoeff (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ) :
    MvPolynomial (Fin R.t) (A F) :=
  ∑ m ∈ R.above p f, MvPolynomial.monomial (m - Finsupp.equivFunOnFinite.symm f)
    ((∏ i, ((m i).choose (f i) : A F)) * p.coeff m)

/-- `y^m` as a product over all variables. -/
theorem prod_pow_eq (y : Fin R.t → KInf F) (m : Fin R.t →₀ ℕ) :
    (m.prod fun i e => y i ^ e) = ∏ i, y i ^ m i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

/-- The binomial expansion of one monomial, without its top term. -/
theorem prod_add_pow_sub (y δ : Fin R.t → KInf F) (m : Fin R.t → ℕ) :
    ∏ i, (y i + δ i) ^ m i - ∏ i, y i ^ m i =
      ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase m,
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : KInf F)) := by
  have hexp : ∏ i, (y i + δ i) ^ m i = ∑ f ∈ Fintype.piFinset fun i => Finset.range (m i + 1),
      ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : KInf F)) := by
    simp_rw [add_pow]
    exact Finset.prod_univ_sum _ _
  have hm : m ∈ Fintype.piFinset fun i => Finset.range (m i + 1) := by
    simp [Fintype.mem_piFinset]
  rw [hexp, ← Finset.add_sum_erase _ _ hm]
  simp

/-- **Translation identity.** `p^{(r)}(y + δ) - p^{(r)}(y) = ∑_f y^f F_f^{(r)}(δ)`. -/
theorem evalTw_add_sub_trans (r : ℕ) (y δ : Fin R.t → KInf F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p =
      ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * R.evalTw r δ (R.transCoeff p f) := by
  classical
  -- left side, monomial by monomial
  have hL : R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p =
      ∑ m ∈ p.support, ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase ⇑m,
        twHom r (p.coeff m) *
          ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : KInf F)) := by
    rw [evalTw, evalTw, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub, prod_add_pow_sub, Finset.mul_sum]
  -- right side, after expanding `F_f(δ)`
  have hterm (f : Fin R.t → ℕ) (m : Fin R.t →₀ ℕ) (hfm : ∀ i, f i ≤ m i) :
      (∏ i, y i ^ f i) * (twHom r ((∏ i, ((m i).choose (f i) : A F)) * p.coeff m) *
        ∏ i, δ i ^ ((m - Finsupp.equivFunOnFinite.symm f) i)) =
      twHom r (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : KInf F)) := by
    rw [map_mul, map_prod]
    simp only [map_natCast, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_mul_distrib]
    ring
  have hR : ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * R.evalTw r δ (R.transCoeff p f) =
      ∑ f ∈ R.transIdx p, ∑ m ∈ R.above p f, twHom r (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : KInf F)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [transCoeff, evalTw, MvPolynomial.eval₂_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hfm := (Finset.mem_filter.mp hm).2.1
    rw [MvPolynomial.eval₂_monomial, prod_pow_eq, hterm f m hfm]
  rw [hL, hR]
  refine (Finset.sum_comm' ?_).symm
  intro f m
  simp only [transIdx, above, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
    Fintype.mem_piFinset, Finset.mem_range, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨-, hm, hle, hne⟩
    exact ⟨⟨Ne.symm hne, fun i => Nat.lt_succ_of_le (hle i)⟩, hm⟩
  · rintro ⟨⟨hne, hlt⟩, hm⟩
    exact ⟨⟨m, hm, hlt⟩, hm, fun i => Nat.le_of_lt_succ (hlt i), Ne.symm hne⟩

/-- `F_f` has no constant term. -/
theorem constantCoeff_transCoeff (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ) :
    MvPolynomial.constantCoeff (R.transCoeff p f) = 0 := by
  classical
  rw [transCoeff, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨-, hle, hne⟩ := Finset.mem_filter.mp hm
  rw [MvPolynomial.constantCoeff_monomial]
  split_ifs with h
  · exfalso
    apply hne
    funext i
    have := DFunLike.congr_fun h i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.coe_zero, Pi.zero_apply] at this
    have := hle i
    omega
  · rfl

/-- `deg F_f ≤ deg p`. -/
theorem totalDegree_transCoeff_le (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ) :
    (R.transCoeff p f).totalDegree ≤ p.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hmem : m ∈ p.support := (Finset.mem_filter.mp hm).1
  refine le_trans ?_ (MvPolynomial.le_totalDegree hmem)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    exact Nat.sub_le _ _

/-- Only `f` of total degree below `deg p` carry a nonzero `F_f`. -/
theorem sum_lt_of_transCoeff_ne_zero (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ)
    (hf : R.transCoeff p f ≠ 0) : ∑ i, f i < p.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : (R.above p f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hf (by rw [transCoeff, h, Finset.sum_empty])
  obtain ⟨hmem, hle, hne⟩ := Finset.mem_filter.mp hm
  refine lt_of_lt_of_le ?_ (MvPolynomial.le_totalDegree hmem)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ m j := by
    by_contra h
    push Not at h
    exact hne (funext fun i => (h i).symm)
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hj⟩

end KernelRel

end

end Carlitz
