module

public import UnifiedDrinfeldSchanuel.Denis.Assembly

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Corollaries of Denis's conjecture: Pellarin's Conjectures 2.1 and 2.2

Specializations of `denis_schanuel_proof` (Assembly, D10-4) to transcendence degrees over the
field `k = RatFunc Fq`. Pellarin (2017), Conjectures 2.1 and 2.2 are stated for
`u_1, …, u_n ∈ C_∞` linearly independent over `k`, with `e_C` the Carlitz exponential. The
statements below use `carlitzHyperExp a` for the `a`-th hyperderivative of `e_C`; `carlitzHyperExp 0`
is `e_C`. The hyperderivatives `carlitzHyperExp a` differ from the ordinary `d/dθ`-derivatives of
`e_C` by the factorials `a!`, which are invertible in `k` for `a < p = ringChar Fq`, so the fields
generated over `k` by the values agree in that range.

No new definitions are introduced here.
-/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

omit [Fintype Fq] in
/-- Helper: if `x : s → K` is algebraically independent over `k = RatFunc Fq` and all its values
lie in the intermediate field `k(T)`, then `#s ≤ trdeg_k k(T)`. -/
private lemma card_le_trdeg_adjoin {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    {ι : Type} (s : Finset ι) (x : s → K) (T : Set K)
    (hind : AlgebraicIndependent (RatFunc Fq) x)
    (hT : ∀ j, x j ∈ IntermediateField.adjoin (RatFunc Fq) T) :
    (s.card : Cardinal) ≤ Algebra.trdeg (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) T) := by
  let A := IntermediateField.adjoin (RatFunc Fq) T
  let y : s → A := fun j => ⟨x j, hT j⟩
  have hy : AlgebraicIndependent (RatFunc Fq) y :=
    AlgebraicIndependent.of_comp A.val hind
  have h := hy.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_coe_finset, Cardinal.lift_natCast] at h
  simpa using h

/-- **Pellarin's Conjecture 2.1** (Denis's conjecture, `l_i = 1`). If `u_1, …, u_n ∈ K` are
linearly independent over `k = RatFunc Fq`, then
`n ≤ trdeg_k k(u_1, …, u_n, e_C(u_1), …, e_C(u_n))`, where `e_C = carlitzHyperExp 0`. This is
the specialization of `denis_schanuel` to `l_i = 1`. -/
theorem denis_schanuel_conjecture {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    (n : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ Set.range (fun i => carlitzHyperExp (Fq := Fq) 0 (u i)))) := by
  obtain ⟨s, hcard, hind⟩ :=
    denis_schanuel_proof (Fq := Fq) (K := K) n u hu (fun _ => 1)
  have hcard' : s.card = n := by
    rw [hcard]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have key := card_le_trdeg_adjoin s _
    (Set.range u ∪ Set.range (fun i => carlitzHyperExp (Fq := Fq) 0 (u i))) hind (by
    rintro ⟨j, -⟩
    rcases j with i | ⟨i, a⟩
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨i, rfl⟩)
    · have ha : (a : ℕ) = 0 := Nat.lt_one_iff.mp a.2
      refine IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ ⟨i, ?_⟩)
      simp only [ha])
  rw [hcard'] at key
  exact key

/-- **Pellarin's Conjecture 2.2** (Denis's conjecture with derivatives, `l_i = p`, where
`p = ringChar Fq`). If `u_1, …, u_n ∈ K` are linearly independent over `k = RatFunc Fq`, then
`p * n ≤ trdeg_k k(u_i, e_C^{[a]}(u_i) : 1 ≤ i ≤ n, 0 ≤ a < p)`, where `e_C^{[a]}` denotes the
`a`-th hyperderivative `carlitzHyperExp a` of `e_C` (not the ordinary `d/dθ`-derivative, which
differs from it by the invertible factor `a!` for `a < p`, so the generated fields coincide). -/
theorem denis_schanuel_derivatives {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    ((ringChar Fq * n : ℕ) : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ {x | ∃ i, ∃ a < ringChar Fq, x = carlitzHyperExp (Fq := Fq) a (u i)})) := by
  obtain ⟨s, hcard, hind⟩ :=
    denis_schanuel_proof (Fq := Fq) (K := K) n u hu (fun _ => ringChar Fq)
  have hcard' : s.card = ringChar Fq * n := by
    rw [hcard]
    simp [mul_comm]
  have key := card_le_trdeg_adjoin s _
    (Set.range u ∪ {x | ∃ i, ∃ a < ringChar Fq, x = carlitzHyperExp (Fq := Fq) a (u i)}) hind (by
    rintro ⟨j, -⟩
    rcases j with i | ⟨i, a⟩
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _
        (Set.mem_union_right _ ⟨i, a.1, a.2, rfl⟩))
  rw [hcard'] at key
  exact key

end DenisAxSchanuel
