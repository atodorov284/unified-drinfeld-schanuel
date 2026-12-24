module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Translate

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The top translation coefficient is additive (R4b, [P, Lemma 4.1])

For `p ∈ A[X₁, …, X_t]` and `F_f` its translation coefficients (`KernelRel.transCoeff`), if
`|f*|` is maximal among the `f` with `F_f ≠ 0`, then `F_{f*}(w + v) = F_{f*}(w) + F_{f*}(v)` in
every commutative `A`-algebra (`aeval_transCoeff_add`).

The proof works in `S[X]`: `F_{f*}(w)` is the `X^{f*}`-coefficient of `p(X + w) - p(X)`, and the
cocycle `p(X + w + v) - p(X) = (p((X + w) + v) - p(X + w)) + (p(X + w) - p(X))` gives additivity,
because the `X^{f*}`-coefficient of `(X + w)^f` is `1` for `f = f*` and `0` for the other `f`
that can occur.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The `X^e`-coefficient of `∏_i (X_i + w_i)^{f_i}`. -/
theorem coeff_prod_X_add_C {t : ℕ} {S : Type*} [CommRing S] (w : Fin t → S) (f : Fin t → ℕ)
    (e : Fin t → ℕ) :
    (∏ i, (MvPolynomial.X i + MvPolynomial.C (w i) : MvPolynomial (Fin t) S) ^ f i).coeff
        (Finsupp.equivFunOnFinite.symm e) =
      if e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)) then
        ∏ i, (w i ^ (f i - e i) * ((f i).choose (e i) : S)) else 0 := by
  classical
  have hexp : ∏ i, (MvPolynomial.X i + MvPolynomial.C (w i) : MvPolynomial (Fin t) S) ^ f i =
      ∑ g ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g)
          (∏ i, (w i ^ (f i - g i) * ((f i).choose (g i) : S))) := by
    simp_rw [add_pow]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp only [Finsupp.coe_equivFunOnFinite_symm, map_mul, map_pow, map_natCast,
      Finset.prod_mul_distrib]
    ring
  rw [hexp, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hcond (g : Fin t → ℕ) :
      (Finsupp.equivFunOnFinite.symm g = Finsupp.equivFunOnFinite.symm e) ↔ (e = g) := by
    rw [Equiv.apply_eq_iff_eq]; exact eq_comm
  simp only [hcond]
  rw [Finset.sum_ite_eq]

namespace KernelRel

variable (R : KernelRel F)

/-- The translation identity in any commutative `A`-algebra. -/
theorem aeval_add_sub_trans {S : Type*} [CommRing S] [Algebra (A F) S] (y δ : Fin R.t → S)
    (p : MvPolynomial (Fin R.t) (A F)) :
    MvPolynomial.aeval (fun i => y i + δ i) p - MvPolynomial.aeval y p =
      ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * MvPolynomial.aeval δ (R.transCoeff p f) := by
  classical
  have hexp (m : Fin R.t → ℕ) : ∏ i, (y i + δ i) ^ m i - ∏ i, y i ^ m i =
      ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase m,
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    have h1 : ∏ i, (y i + δ i) ^ m i = ∑ f ∈ Fintype.piFinset fun i => Finset.range (m i + 1),
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
      simp_rw [add_pow]
      exact Finset.prod_univ_sum _ _
    have hm : m ∈ Fintype.piFinset fun i => Finset.range (m i + 1) := by
      simp [Fintype.mem_piFinset]
    rw [h1, ← Finset.add_sum_erase _ _ hm]
    simp
  have hprod (z : Fin R.t → S) (m : Fin R.t →₀ ℕ) : (m.prod fun i e => z i ^ e) = ∏ i, z i ^ m i :=
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  have hL : MvPolynomial.aeval (fun i => y i + δ i) p - MvPolynomial.aeval y p =
      ∑ m ∈ p.support, ∑ f ∈ (Fintype.piFinset fun i => Finset.range (m i + 1)).erase ⇑m,
        algebraMap (A F) S (p.coeff m) *
          ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub, hexp, Finset.mul_sum]
  have hterm (f : Fin R.t → ℕ) (m : Fin R.t →₀ ℕ) :
      (∏ i, y i ^ f i) * (algebraMap (A F) S ((∏ i, ((m i).choose (f i) : A F)) * p.coeff m) *
        ∏ i, δ i ^ ((m - Finsupp.equivFunOnFinite.symm f) i)) =
      algebraMap (A F) S (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    rw [map_mul, map_prod]
    simp only [map_natCast, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_mul_distrib]
    ring
  have hR : ∑ f ∈ R.transIdx p, (∏ i, y i ^ f i) * MvPolynomial.aeval δ (R.transCoeff p f) =
      ∑ f ∈ R.transIdx p, ∑ m ∈ R.above p f, algebraMap (A F) S (p.coeff m) *
        ∏ i, (y i ^ f i * δ i ^ (m i - f i) * ((m i).choose (f i) : S)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [transCoeff, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.aeval_monomial, hprod, hterm f m]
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

/-- A top index of a nonzero translation coefficient lies in `transIdx`. -/
theorem mem_transIdx_of_ne_zero {p : MvPolynomial (Fin R.t) (A F)} {f : Fin R.t → ℕ}
    (hf : R.transCoeff p f ≠ 0) : f ∈ R.transIdx p := by
  classical
  obtain ⟨m, hm⟩ : (R.above p f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hf (by rw [transCoeff, h, Finset.sum_empty])
  obtain ⟨hms, hle, -⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_biUnion.mpr ⟨m, hms, Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))⟩

/-- Evaluating at constants commutes with `C`. -/
theorem aeval_C_comp {S : Type*} [CommRing S] [Algebra (A F) S] (z : Fin R.t → S)
    (q : MvPolynomial (Fin R.t) (A F)) :
    MvPolynomial.aeval (fun i => (MvPolynomial.C (z i) : MvPolynomial (Fin R.t) S)) q =
      MvPolynomial.C (MvPolynomial.aeval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

/-- Reading off the `X^{f*}`-coefficient of a translation expansion, `|f*|` maximal. -/
theorem coeff_transSum {S : Type*} [CommRing S] [Algebra (A F) S]
    (p : MvPolynomial (Fin R.t) (A F)) (fs : Fin R.t → ℕ) (hne : R.transCoeff p fs ≠ 0)
    (hmax : ∀ f, R.transCoeff p f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) (w' z : Fin R.t → S) :
    (∑ f ∈ R.transIdx p, (∏ i, (MvPolynomial.X i + MvPolynomial.C (w' i) :
        MvPolynomial (Fin R.t) S) ^ f i) *
        MvPolynomial.aeval (fun i => MvPolynomial.C (z i)) (R.transCoeff p f)).coeff
      (Finsupp.equivFunOnFinite.symm fs) = MvPolynomial.aeval z (R.transCoeff p fs) := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [R.aeval_C_comp, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
    coeff_prod_X_add_C]
  rw [Finset.sum_eq_single fs]
  · simp [Fintype.mem_piFinset]
  · intro f _ hf
    by_cases hz : R.transCoeff p f = 0
    · rw [hz, map_zero, zero_mul]
    · split_ifs with hbox
      swap
      · rw [mul_zero]
      exfalso
      have hle : ∀ i, fs i ≤ f i := fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hbox i))
      have hlt : ∑ i, fs i < ∑ i, f i := by
        obtain ⟨j, hj⟩ : ∃ j, fs j ≠ f j := Function.ne_iff.mp (Ne.symm hf)
        exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hj⟩
      exact (not_le.mpr hlt) (hmax f hz)
  · intro h; exact absurd (R.mem_transIdx_of_ne_zero hne) h

/-- **[P, Lemma 4.1], additivity**: the translation coefficient of maximal weight is additive. -/
theorem aeval_transCoeff_add {S : Type*} [CommRing S] [Algebra (A F) S]
    (p : MvPolynomial (Fin R.t) (A F)) (fs : Fin R.t → ℕ) (hne : R.transCoeff p fs ≠ 0)
    (hmax : ∀ f, R.transCoeff p f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) (w v : Fin R.t → S) :
    MvPolynomial.aeval (fun i => w i + v i) (R.transCoeff p fs) =
      MvPolynomial.aeval w (R.transCoeff p fs) + MvPolynomial.aeval v (R.transCoeff p fs) := by
  classical
  set e := Finsupp.equivFunOnFinite.symm fs
  let X : Fin R.t → MvPolynomial (Fin R.t) S := fun i => MvPolynomial.X i
  have h1 := R.aeval_add_sub_trans (fun i => X i + MvPolynomial.C 0)
    (fun i => MvPolynomial.C (w i + v i)) p
  have h2 := R.aeval_add_sub_trans (fun i => X i + MvPolynomial.C (w i))
    (fun i => MvPolynomial.C (v i)) p
  have h3 := R.aeval_add_sub_trans (fun i => X i + MvPolynomial.C 0)
    (fun i => MvPolynomial.C (w i)) p
  have c1 := congrArg (fun q : MvPolynomial (Fin R.t) S => q.coeff e) h1
  have c2 := congrArg (fun q : MvPolynomial (Fin R.t) S => q.coeff e) h2
  have c3 := congrArg (fun q : MvPolynomial (Fin R.t) S => q.coeff e) h3
  beta_reduce at c1 c2 c3
  rw [R.coeff_transSum p fs hne hmax] at c1 c2 c3
  have e1 : (fun i => X i + MvPolynomial.C 0 + MvPolynomial.C (w i + v i)) =
      fun i => X i + MvPolynomial.C (w i) + MvPolynomial.C (v i) := by
    funext i; rw [map_add, map_zero]; ring
  have e2 : (fun i => X i + MvPolynomial.C 0 + MvPolynomial.C (w i)) =
      fun i => X i + MvPolynomial.C (w i) := by
    funext i; rw [map_zero, add_zero]
  rw [e1, MvPolynomial.coeff_sub] at c1
  rw [e2, MvPolynomial.coeff_sub] at c3
  rw [MvPolynomial.coeff_sub] at c2
  linear_combination -c1 + c2 + c3

end KernelRel

end

end Carlitz
