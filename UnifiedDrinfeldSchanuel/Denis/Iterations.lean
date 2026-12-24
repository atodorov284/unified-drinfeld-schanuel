module

public import UnifiedDrinfeldSchanuel.Denis.Assembly

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Iterated exponentials (preprint Corollary `cor:iterations`)

Proof of `cor:iterations` from `denis_schanuel_proof` (Corollary `cor:denis`) with all
lengths `l_i = 1`, by induction on `n` (preprint §`sec:consequences`, "Iterated exponentials").
-/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- If `z_1,…,z_n` are algebraically independent over `k`, then `1, z_1, …, z_n` are linearly
independent over `k` (a linear relation is an algebraic relation among the `z_i`). -/
theorem linearIndependent_one_cons_of_algebraicIndependent {K : Type*} [Field K]
    [Algebra (RatFunc Fq) K] (n : ℕ) (z : Fin n → K)
    (hz : AlgebraicIndependent (RatFunc Fq) z) :
    LinearIndependent (RatFunc Fq) (Fin.cons (1 : K) z : Fin (n + 1) → K) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- the polynomial `c 0 + ∑ c (i+1) X i`
  set P : MvPolynomial (Fin n) (RatFunc Fq) :=
    MvPolynomial.C (c 0) + ∑ i : Fin n, MvPolynomial.C (c i.succ) * MvPolynomial.X i with hP
  have hev : MvPolynomial.aeval z P = 0 := by
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul] at hc
    simp only [hP, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one]
    rw [← hc]
    simp [Algebra.smul_def]
  have hP0 : P = 0 := by
    have hinj := (algebraicIndependent_iff_injective_aeval.mp hz)
    exact hinj (by rw [hev, map_zero])
  have hc0 : c 0 = 0 := by
    have := congrArg (fun p : MvPolynomial (Fin n) (RatFunc Fq) => p.coeff 0) hP0
    simpa [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C] using this
  intro i
  refine Fin.cases hc0 (fun j => ?_) i
  have := congrArg (fun p : MvPolynomial (Fin n) (RatFunc Fq) => p.coeff (Finsupp.single j 1)) hP0
  simp [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C, Finsupp.single_eq_single_iff, eq_comm] at this
  exact this

/-- **Iterated exponentials** (preprint Corollary `cor:iterations`), core step: given
`z_0 = 1`, `z_{i+1} = e_C(z_i)`, the elements `z_1,…,z_n` are algebraically independent over `k`.
`e_C` is `carlitzHyperExp 0`. -/
theorem iterated_exponentials_proof {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (z : ℕ → K) (hz0 : z 0 = 1)
    (hz : ∀ i, z (i + 1) = carlitzHyperExp (Fq := Fq) 0 (z i)) (n : ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun i : Fin n => z (i + 1)) := by
  classical
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ n ih =>
    -- inputs `u_i = z_i`, `0 ≤ i ≤ n`
    let u : Fin (n + 1) → K := fun i => z i
    have hu : LinearIndependent (RatFunc Fq) u := by
      have h := linearIndependent_one_cons_of_algebraicIndependent n _ ih
      convert h using 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [u, hz0]
      · simp [u]
    obtain ⟨s, hs, hind⟩ := denis_schanuel_proof (Fq := Fq) (n + 1) u hu (fun _ => 1)
    simp only [Finset.univ_eq_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hs
    -- index map into `Fin (n + 2)`
    let idx : (Fin (n + 1) ⊕ (Σ i : Fin (n + 1), Fin 1)) → Fin (n + 2)
      | Sum.inl i => i.castSucc
      | Sum.inr ⟨i, _⟩ => i.succ
    let w : Fin (n + 2) → K := fun j => z j
    have hind : AlgebraicIndependent (RatFunc Fq) (fun j : s => w (idx j.1)) := by
      convert hind using 2 with j
      rcases j with ⟨j, hj⟩
      rcases j with i | ⟨i, a⟩
      · simp [idx, w, u]
      · have ha : a.1 = 0 := by omega
        simp only [idx, w, u, ha]
        rw [← hz]
        simp
    -- the index map is injective on `s`
    have hinj : Function.Injective (fun j : s => idx j.1) := fun a b hab =>
      hind.injective (by simp only [] at hab ⊢; rw [hab])
    set T : Finset (Fin (n + 2)) := s.attach.image (fun j => idx j.1) with hT
    have hTcard : T.card = n + 1 := by
      rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_attach, hs]
    -- `0 ∉ T` since `w 0 = 1` is algebraic over `k`
    have h0 : (0 : Fin (n + 2)) ∉ T := by
      intro h0
      rw [hT, Finset.mem_image] at h0
      obtain ⟨j, -, hj⟩ := h0
      have htr : Transcendental (RatFunc Fq) (w (idx j.1)) := hind.transcendental j
      rw [hj] at htr
      have : w 0 = 1 := hz0
      rw [this] at htr
      exact htr isAlgebraic_one
    have hTeq : T = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        rintro rfl
        exact h0 hx
      · simp [hTcard]
    -- every `succ i` lies in `T`
    have hmem : ∀ i : Fin (n + 1), ∃ j : s, idx j.1 = i.succ := by
      intro i
      have : i.succ ∈ T := by
        rw [hTeq]; simp [Fin.succ_ne_zero]
      rw [hT, Finset.mem_image] at this
      obtain ⟨j, -, hj⟩ := this
      exact ⟨j, hj⟩
    choose g hg using hmem
    have hginj : Function.Injective g := by
      intro a b hab
      have := congrArg (fun j : s => idx j.1) hab
      simp only [hg] at this
      exact Fin.succ_injective _ this
    have := hind.comp g hginj
    convert this using 1
    funext i
    simp only [Function.comp, w]
    rw [hg i]
    rfl

end DenisAxSchanuel
