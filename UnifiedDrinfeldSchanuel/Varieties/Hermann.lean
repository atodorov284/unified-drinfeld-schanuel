module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Hermann's degree bounds and the effective Nullstellensatz (split of V6)

Sources: G. Hermann, *Die Frage der endlich vielen Schritte in der Theorie der Polynomideale*,
Math. Ann. 95 (1926); A. Seidenberg, *Constructions in algebra*, Trans. AMS 197 (1974), §§4–5;
M. Aschenbrenner, *Ideal membership in polynomial rings over the integers*, JAMS 17 (2004), §3
(clean modern proof of Hermann's bound by induction on the number of variables).

Route (all bounds polynomial in `(r+1)(d+1)` for a fixed number `n` of variables):
* V6-3a `exists_monic_linear_change`: over an infinite field, a linear change
  `x_i ↦ x_i + λ_i x_n` makes a nonzero polynomial monic in `x_n` up to a scalar.
* V6-3b `exists_solution_degreeOf_le`: for a solvable linear system over `F[x_0..x_n]`
  (`F` infinite) there is, after such a change, a solution of bounded `x_n`-degree
  (Cramer kernel vectors and division by a monic maximal minor).
* V6-3c `hermann_linear`: induction on `n` (expand in powers of `x_n`).
* V6-2 `descent`: solvability with a degree bound is a linear condition over `F`, unchanged by
  field extension; this removes "infinite".
* V6-1 `rabinowitsch`: from `1 ∈ (f, 1 - Y g)` with degree bounds to `g^e = ∑ h_i f_i`.
* V6-4 assembly of `Var.effective_nullstellensatz` (in `Varieties/Basic.lean`).
-/

namespace DenisAxSchanuel.Var

open MvPolynomial Matrix

/-- A ring homomorphism substituting each variable by a homogeneous linear form does not
increase total degree. -/
lemma totalDegree_aeval_le_of_homogeneous {F : Type*} [CommSemiring F] {σ τ : Type*}
    (g : σ → MvPolynomial τ F) (hg : ∀ i, (g i).IsHomogeneous 1) (p : MvPolynomial σ F) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  have hp : p = ∑ k ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent k p := (MvPolynomial.sum_homogeneousComponent p).symm
  conv_lhs => rw [hp]
  rw [map_sum (MvPolynomial.aeval g)]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro k hk
  have hk_le : k ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hhom : (MvPolynomial.homogeneousComponent k p).IsHomogeneous k :=
    MvPolynomial.homogeneousComponent_isHomogeneous k p
  have haeh : (MvPolynomial.aeval g (MvPolynomial.homogeneousComponent k p)).IsHomogeneous k := by
    have h := MvPolynomial.IsHomogeneous.aeval (R := F) (S := F) (n := 1) hhom g hg
    simpa using h
  exact haeh.totalDegree_le.trans hk_le

/-- For a homogeneous polynomial of degree `δ`, the coefficient of `X_last^δ` is its evaluation
at the point with all variables `0` except the last one, which is `1`. -/
lemma eval_lastPoint_homogeneous_eq_coeff {F : Type*} [Field F] {n δ : ℕ}
    (H : MvPolynomial (Fin (n + 1)) F) (hH : H.IsHomogeneous δ) :
    MvPolynomial.eval (Fin.lastCases (1 : F) (fun _ : Fin n => (0 : F))) H =
      H.coeff (Finsupp.single (Fin.last n) δ) := by
  classical
  let x0 : Fin (n + 1) → F := Fin.lastCases (1 : F) (fun _ : Fin n => (0 : F))
  change ∑ d ∈ H.support, H.coeff d * ∏ i ∈ d.support, x0 i ^ d i =
    H.coeff (Finsupp.single (Fin.last n) δ)
  rw [Finset.sum_eq_single (Finsupp.single (Fin.last n) δ)]
  · have hprod : (∏ i ∈ (Finsupp.single (Fin.last n) δ).support,
        x0 i ^ (Finsupp.single (Fin.last n) δ) i) = 1 := by
      by_cases hδ : δ = 0
      · subst hδ
        simp
      · have hsupp : (Finsupp.single (Fin.last n) δ).support = {Fin.last n} := by
          ext i
          simp [Finsupp.single_apply, hδ]
        rw [hsupp, Finset.prod_singleton]
        simp [x0]
    rw [hprod, mul_one]
  · intro d hd hne
    have hsub : ∃ i ∈ d.support, i ≠ Fin.last n := by
      by_contra h
      push Not at h
      apply hne
      have hsingle : d = Finsupp.single (Fin.last n) (d (Fin.last n)) := by
        ext i
        by_cases hi : i = Fin.last n
        · subst hi; simp
        · have hdi : d i = 0 := by
            by_contra hdi
            exact hi (h i (Finsupp.mem_support_iff.mpr hdi))
          simp [hi, hdi]
      have hdeg : d (Fin.last n) = δ := by
        have hds := hH.degree_eq_sum_deg_support hd
        rw [hsingle] at hds
        by_cases h0 : d (Fin.last n) = 0
        · rw [h0] at hds ⊢
          simpa using hds.symm
        · have hsupp : (Finsupp.single (Fin.last n) (d (Fin.last n))).support = {Fin.last n} := by
            ext i
            simp [Finsupp.single_apply, h0]
          rw [hsupp, Finset.sum_singleton] at hds
          simpa using hds.symm
      rw [hsingle, hdeg]
    obtain ⟨i, hi, hine⟩ := hsub
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hine
    have hxi : x0 i = 0 := by
      rw [← hj]
      simp [x0]
    have hpow : x0 i ^ d i = 0 := by
      rw [hxi]
      exact zero_pow (Finsupp.mem_support_iff.mp hi)
    rw [Finset.prod_eq_zero hi hpow, mul_zero]
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- Composition of evaluation with `aeval`. -/
lemma eval_aeval_eq {F : Type*} [CommSemiring F] {σ τ : Type*}
    (x : τ → F) (g : σ → MvPolynomial τ F) (p : MvPolynomial σ F) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.eval_assoc g x p).symm

/-- A nonzero homogeneous polynomial over an infinite field is nonzero after restricting the
last variable to `1`. -/
lemma exists_eval_lastCases_ne_zero {F : Type*} [Field F] [Infinite F] {n δ : ℕ}
    (H : MvPolynomial (Fin (n + 1)) F) (hH : H.IsHomogeneous δ) (hH0 : H ≠ 0) :
    ∃ lam : Fin n → F,
      MvPolynomial.eval (Fin.lastCases (1 : F) lam) H ≠ 0 := by
  by_contra h
  push Not at h
  apply hH0
  apply MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero hH
  intro r
  let rfirst : Fin n → F := fun i => r i.castSucc
  let gpoly : Fin (n + 1) → Polynomial F :=
    Fin.lastCases Polynomial.X (fun i => Polynomial.C (rfirst i))
  let Q : Polynomial F := MvPolynomial.eval₂ Polynomial.C gpoly H
  have hQeval : ∀ t : F, Polynomial.eval t Q =
      MvPolynomial.eval (Fin.lastCases t rfirst) H := by
    intro t
    have hc := MvPolynomial.eval₂_comp_left (k := Polynomial.evalRingHom t)
      (f := Polynomial.C) (g := gpoly) (p := H)
    have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
      ext a
      simp
    have h2 : (Polynomial.evalRingHom t) ∘ gpoly = Fin.lastCases t rfirst := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp [gpoly]
    change (Polynomial.evalRingHom t) Q =
      MvPolynomial.eval (Fin.lastCases t rfirst) H
    rw [hc]
    change MvPolynomial.eval₂ ((Polynomial.evalRingHom t).comp Polynomial.C)
      ((Polynomial.evalRingHom t) ∘ gpoly) H = _
    rw [h1, h2]
    rfl
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F))).mono ?_
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at ht
    have htne : t ≠ 0 := ht
    change Polynomial.eval t Q = 0
    rw [hQeval t]
    let lam : Fin n → F := fun i => rfirst i / t
    have hpt : Fin.lastCases t rfirst =
        t • (Fin.lastCases (1 : F) lam : Fin (n + 1) → F) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Pi.smul_apply, smul_eq_mul]
      · intro j
        simp [Fin.lastCases, lam, Pi.smul_apply, smul_eq_mul,
          mul_div_cancel₀ _ htne]
    rw [hpt, hH.eval_smul, h lam]
    simp
  have hreveq : r = Fin.lastCases (r (Fin.last n)) rfirst := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [rfirst]
  rw [hreveq, ← hQeval (r (Fin.last n)), hQ0, Polynomial.eval_zero]

/-- The top homogeneous component of a nonzero polynomial is nonzero. -/
lemma homogeneousComponent_totalDegree_ne_zero {F : Type*} [CommSemiring F] {σ : Type*}
    (P : MvPolynomial σ F) (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  intro hzero
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨d, hdmem, hdsup⟩ := Finset.exists_mem_eq_sup P.support hsupp
    (fun s : σ →₀ ℕ => s.sum fun _ e => e)
  have hdeg : d.degree = P.totalDegree := by
    rw [Finsupp.degree_apply, MvPolynomial.totalDegree, hdsup]
    rfl
  have := congrArg (fun p => p.coeff d) hzero
  rw [MvPolynomial.coeff_homogeneousComponent] at this
  rw [if_pos hdeg] at this
  exact (Finsupp.mem_support_iff.mp hdmem) this

/-- Coefficient of `X_last^δ` after the triangular change `x_i ↦ x_i + λ_i x_last` equals the
evaluation of the top homogeneous component at `(λ, 1)`. -/
lemma coeff_last_aeval_eq_eval_top {F : Type*} [Field F] {n : ℕ}
    (lam : Fin n → F) (P : MvPolynomial (Fin (n + 1)) F) :
    (MvPolynomial.aeval (Fin.lastCases (MvPolynomial.X (Fin.last n))
      (fun i : Fin n => MvPolynomial.X i.castSucc + MvPolynomial.C (lam i) *
        MvPolynomial.X (Fin.last n))) P).coeff
        (Finsupp.single (Fin.last n) P.totalDegree) =
      MvPolynomial.eval (Fin.lastCases (1 : F) lam)
        (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  classical
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (MvPolynomial.X (Fin.last n))
      (fun i : Fin n => MvPolynomial.X i.castSucc + MvPolynomial.C (lam i) *
        MvPolynomial.X (Fin.last n))
  let φ : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F :=
    MvPolynomial.aeval g
  let δ := P.totalDegree
  let target : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) δ
  have hgen : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [g] using (MvPolynomial.isHomogeneous_X (R := F) (i := Fin.last n))
    · intro j
      have h1 : (MvPolynomial.X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (R := F) (i := Fin.castSucc j)
      have h2 : (MvPolynomial.C (lam j) *
          MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X (lam j) (Fin.last n)
      simpa [g] using h1.add h2
  have hsumP : P = ∑ k ∈ Finset.range (δ + 1),
      MvPolynomial.homogeneousComponent k P := (MvPolynomial.sum_homogeneousComponent P).symm
  have hphiP : φ P = ∑ k ∈ Finset.range (δ + 1),
      φ (MvPolynomial.homogeneousComponent k P) := by
    conv_lhs => rw [hsumP]
    rw [map_sum]
  rw [hphiP, MvPolynomial.coeff_sum, Finset.sum_range_succ]
  have hlower : ∀ k ∈ Finset.range δ,
      (φ (MvPolynomial.homogeneousComponent k P)).coeff target = 0 := by
    intro k hk
    have hk_lt : k < δ := Finset.mem_range.mp hk
    have hhom : (MvPolynomial.homogeneousComponent k P).IsHomogeneous k :=
      MvPolynomial.homogeneousComponent_isHomogeneous k P
    have hphihom : (φ (MvPolynomial.homogeneousComponent k P)).IsHomogeneous k := by
      have h := MvPolynomial.IsHomogeneous.aeval (R := F) (S := F) (n := 1) hhom g hgen
      simpa [φ] using h
    apply hphihom.coeff_eq_zero
    intro hdeg
    have htargetdeg : target.degree = δ := by
      simpa [target] using Finsupp.degree_single (Fin.last n) δ
    omega
  rw [Finset.sum_eq_zero hlower, zero_add]
  have hHδhom : (MvPolynomial.homogeneousComponent δ P).IsHomogeneous δ :=
    MvPolynomial.homogeneousComponent_isHomogeneous δ P
  have hphihom : (φ (MvPolynomial.homogeneousComponent δ P)).IsHomogeneous δ := by
    have h := MvPolynomial.IsHomogeneous.aeval (R := F) (S := F) (n := 1) hHδhom g hgen
    simpa [φ] using h
  rw [← eval_lastPoint_homogeneous_eq_coeff (φ (MvPolynomial.homogeneousComponent δ P)) hphihom]
  rw [eval_aeval_eq (Fin.lastCases (1 : F) (fun _ : Fin n => (0 : F))) g
    (MvPolynomial.homogeneousComponent δ P)]
  have hfun : (fun i => MvPolynomial.eval
      (Fin.lastCases (1 : F) (fun _ : Fin n => (0 : F))) (g i)) =
      Fin.lastCases (1 : F) lam := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [g]
  rw [hfun]

/-- V6-3a. Over an infinite field, for nonzero `P ∈ F[x_0..x_n]` of total degree `δ` there are
`λ_0..λ_{n-1}` such that after `x_i ↦ x_i + λ_i x_n` (`i < n`) the coefficient of `x_n^δ` is a
nonzero constant. -/
theorem exists_monic_linear_change {F : Type*} [Field F] [Infinite F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P ≠ 0) :
    ∃ lam : Fin n → F, ∃ c : F, c ≠ 0 ∧
      let φ : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F :=
        aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (lam i) * X (Fin.last n))
      (φ P).degreeOf (Fin.last n) = P.totalDegree ∧
      (φ P).totalDegree = P.totalDegree ∧
      ∀ μ ∈ (φ P).support, μ (Fin.last n) = P.totalDegree → μ = Finsupp.single (Fin.last n) P.totalDegree ∧
        (φ P).coeff μ = c := by
  classical
  let δ := P.totalDegree
  let Hδ := MvPolynomial.homogeneousComponent δ P
  have hHδhom : Hδ.IsHomogeneous δ := MvPolynomial.homogeneousComponent_isHomogeneous δ P
  have hHδne : Hδ ≠ 0 := homogeneousComponent_totalDegree_ne_zero P hP
  obtain ⟨lam, hlam⟩ := exists_eval_lastCases_ne_zero Hδ hHδhom hHδne
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (MvPolynomial.X (Fin.last n))
      (fun i : Fin n => MvPolynomial.X i.castSucc + MvPolynomial.C (lam i) *
        MvPolynomial.X (Fin.last n))
  let ginv : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (MvPolynomial.X (Fin.last n))
      (fun i : Fin n => MvPolynomial.X i.castSucc + MvPolynomial.C (-lam i) *
        MvPolynomial.X (Fin.last n))
  let φ : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F := MvPolynomial.aeval g
  let ψ : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F := MvPolynomial.aeval ginv
  let c : F := MvPolynomial.eval (Fin.lastCases (1 : F) lam) Hδ
  have hc : c ≠ 0 := hlam
  refine ⟨lam, c, hc, ?_⟩
  have hgen : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [g] using (MvPolynomial.isHomogeneous_X (R := F) (i := Fin.last n))
    · intro j
      have h1 : (MvPolynomial.X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (R := F) (i := Fin.castSucc j)
      have h2 : (MvPolynomial.C (lam j) *
          MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X (lam j) (Fin.last n)
      simpa [g] using h1.add h2
  have hgeninv : ∀ i, (ginv i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [ginv] using (MvPolynomial.isHomogeneous_X (R := F) (i := Fin.last n))
    · intro j
      have h1 : (MvPolynomial.X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (R := F) (i := Fin.castSucc j)
      have h2 : (MvPolynomial.C (-lam j) *
          MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X (-lam j) (Fin.last n)
      simpa [ginv] using h1.add h2
  have hψφX : ∀ i, ψ (φ (MvPolynomial.X i)) = MvPolynomial.X i := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [φ, ψ, g, ginv]
    · intro j
      simp [φ, ψ, g, ginv, map_add, map_mul, MvPolynomial.C_neg]
  have hψφ : ∀ p, ψ (φ p) = p := by
    have hcomp : ψ.comp φ = AlgHom.id F (MvPolynomial (Fin (n + 1)) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hψφX i
    intro p
    simpa using congr($hcomp p)
  have htot_le : (φ P).totalDegree ≤ P.totalDegree :=
    totalDegree_aeval_le_of_homogeneous g hgen P
  have htot_ge : P.totalDegree ≤ (φ P).totalDegree := by
    have h := totalDegree_aeval_le_of_homogeneous ginv hgeninv (φ P)
    rw [hψφ P] at h
    exact h
  have htot : (φ P).totalDegree = P.totalDegree := le_antisymm htot_le htot_ge
  have hcoeff : (φ P).coeff (Finsupp.single (Fin.last n) P.totalDegree) = c := by
    have h := coeff_last_aeval_eq_eval_top lam P
    simpa [φ, g, c, Hδ, δ] using h
  have hmem : Finsupp.single (Fin.last n) P.totalDegree ∈ (φ P).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hc
  have hdegOf_ge : P.totalDegree ≤ (φ P).degreeOf (Fin.last n) := by
    have h := MvPolynomial.le_degreeOf_of_mem_support (Fin.last n) hmem
    simpa using h
  have hdegOf_le : (φ P).degreeOf (Fin.last n) ≤ P.totalDegree := by
    have h := MvPolynomial.degreeOf_le_totalDegree (φ P) (Fin.last n)
    simpa [htot] using h
  refine ⟨le_antisymm hdegOf_le hdegOf_ge, htot, ?_⟩
  intro μ hμ hμlast
  have hμ_eq : μ = Finsupp.single (Fin.last n) P.totalDegree := by
    ext i
    by_cases hi : i = Fin.last n
    · subst hi
      simp [hμlast]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have hsum_le : μ.sum (fun _ e => e) ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hμ
        change μ.sum (fun _ e => e) ≤ (φ P).totalDegree at h
        rwa [htot] at h
      have hsum_fin : μ.sum (fun _ e => e) =
          (∑ l : Fin n, μ l.castSucc) + μ (Fin.last n) := by
        rw [Finsupp.sum_fintype (f := μ) (fun _ e => e) (by simp), Fin.sum_univ_castSucc]
      have hsum_ineq : (∑ l : Fin n, μ l.castSucc) + P.totalDegree ≤ P.totalDegree := by
        calc (∑ l : Fin n, μ l.castSucc) + P.totalDegree
            = (∑ l : Fin n, μ l.castSucc) + μ (Fin.last n) := by rw [hμlast]
          _ = μ.sum (fun _ e => e) := hsum_fin.symm
          _ ≤ P.totalDegree := hsum_le
      have hlej : μ j.castSucc ≤ ∑ l : Fin n, μ l.castSucc :=
        Finset.single_le_sum (f := fun l : Fin n => μ l.castSucc) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have hzero : μ j.castSucc = 0 := by omega
      simpa using hzero
  refine ⟨hμ_eq, ?_⟩
  rw [hμ_eq]
  exact hcoeff

/-- V6-3b-1 (maximal minors). Over a field, a matrix of rank `ρ` has a nonzero `ρ × ρ` minor whose
rows span the row space. -/
theorem exists_nonzero_maximal_minor {K : Type*} [Field K] {r c : ℕ} (A : Matrix (Fin r) (Fin c) K) :
    ∃ (R0 : Fin A.rank ↪ Fin r) (C0 : Fin A.rank ↪ Fin c), (A.submatrix R0 C0).det ≠ 0 ∧
      ∀ i, A i ∈ Submodule.span K (Set.range fun k => A (R0 k)) := by
  classical
  let v : Fin r → (Fin c → K) := fun i => A i
  obtain ⟨κ, a, hinj, hspan, hli⟩ := exists_linearIndependent' K v
  letI : Fintype κ := Fintype.ofInjective a hinj
  let ρ : ℕ := A.rank
  have hrowrank : Module.finrank K (Submodule.span K (Set.range v)) = ρ := by
    dsimp [ρ]
    rw [Matrix.rank_eq_finrank_span_row A]
    congr 1
  have hcard : Fintype.card κ = ρ := by
    have h := finrank_span_eq_card hli
    rw [hspan] at h
    have h' : Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card κ := h
    omega
  let e : κ ≃ Fin ρ := Fintype.equivFinOfCardEq hcard
  let R0 : Fin ρ ↪ Fin r :=
    ⟨fun k => a (e.symm k), fun x y hxy => by
      have h1 : e.symm x = e.symm y := hinj hxy
      exact e.symm.injective h1⟩
  have hspan_R0 : Submodule.span K (Set.range fun k : Fin ρ => A (R0 k)) =
      Submodule.span K (Set.range v) := by
    have hrange : Set.range (fun k : Fin ρ => v (R0 k)) = Set.range (v ∘ a) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨e.symm k, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨e j, ?_⟩
        change v (a (e.symm (e j))) = v (a j)
        rw [e.symm_apply_apply]
    rw [show (fun k : Fin ρ => A (R0 k)) = fun k : Fin ρ => v (R0 k) from rfl, hrange, hspan]
  have hliR : LinearIndependent K (fun k : Fin ρ => v (R0 k)) := by
    have h := hli.comp e.symm e.symm.injective
    change LinearIndependent K (fun k : Fin ρ => v (a (e.symm k)))
    exact h
  let B : Matrix (Fin ρ) (Fin c) K := A.submatrix R0 id
  have hBrow_li : LinearIndependent K (fun k : Fin ρ => B.row k) := by
    have hfun : (fun k : Fin ρ => B.row k) = (fun k : Fin ρ => v (R0 k)) := by
      funext k
      rfl
    rw [hfun]
    exact hliR
  have hBrank : B.rank = ρ := by
    rw [Matrix.rank_eq_finrank_span_row B]
    have h := finrank_span_eq_card hBrow_li
    simpa using h
  let colB : Fin c → (Fin ρ → K) := fun j => B.col j
  obtain ⟨κ2, a2, hinj2, hspan2, hli2⟩ := exists_linearIndependent' K colB
  letI : Fintype κ2 := Fintype.ofInjective a2 hinj2
  have hcolrank : Module.finrank K (Submodule.span K (Set.range colB)) = ρ := by
    have h := (Matrix.rank_eq_finrank_span_cols B).symm
    rw [hBrank] at h
    simpa [colB] using h
  have hcard2 : Fintype.card κ2 = ρ := by
    have h := finrank_span_eq_card hli2
    rw [hspan2] at h
    have h' : Module.finrank K (Submodule.span K (Set.range colB)) = Fintype.card κ2 := h
    omega
  let e2 : κ2 ≃ Fin ρ := Fintype.equivFinOfCardEq hcard2
  let C0 : Fin ρ ↪ Fin c :=
    ⟨fun k => a2 (e2.symm k), fun x y hxy => by
      have h1 : e2.symm x = e2.symm y := hinj2 hxy
      exact e2.symm.injective h1⟩
  let D : Matrix (Fin ρ) (Fin ρ) K := A.submatrix R0 C0
  have hDcol : LinearIndependent K D.col := by
    have h := hli2.comp e2.symm e2.symm.injective
    have hfun : (colB ∘ a2) ∘ e2.symm = D.col := by
      funext k i
      rfl
    rw [← hfun]
    exact h
  have hDdet : D.det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_col hDcol
  refine ⟨R0, C0, ?_, ?_⟩
  · exact hDdet
  · intro i
    have hmem : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    rw [← hspan_R0] at hmem
    simpa [v] using hmem

/-- Helper for V6-3b-2: total degree of a finite sum. -/
private lemma totalDegree_sum_le_of_forall_le' {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) {M : ℕ}
    (hM : ∀ i ∈ s, (f i).totalDegree ≤ M) :
    (∑ i ∈ s, f i).totalDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      exact max_le (hM a (Finset.mem_insert_self a s))
        (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

/-- Helper for V6-3b-2: total degree of a finite product. -/
private lemma totalDegree_prod_le' {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

/-- Helper for V6-3b-2: total degree of a determinant with entries of degree `≤ d`. -/
private lemma totalDegree_det_le' {n k d : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F))
    (hd : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ k * d := by
  classical
  rw [Matrix.det_apply']
  refine totalDegree_sum_le_of_forall_le' Finset.univ _ ?_
  intro σ _
  have hterm : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F) =
      MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : F) := by simp
  rw [hterm]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc : (MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : F)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hc, zero_add]
  refine (totalDegree_prod_le' Finset.univ (fun i => M (σ i) i)).trans ?_
  calc (∑ i : Fin k, (M (σ i) i).totalDegree)
      ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hd (σ i) i
    _ = k * d := by simp

/-- The univariate degree of a determinant is bounded by the matrix size times
the uniform degree bound on its entries. -/
private lemma natDegree_det_le' {R : Type*} [CommRing R] {k d : ℕ}
    (M : Matrix (Fin k) (Fin k) (Polynomial R))
    (hd : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ k * d := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hsign : (Equiv.Perm.sign σ : ℤ) =
      (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) : Polynomial R) := by simp
  rw [hsign]
  calc
    (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : Fin k, M (σ i) i).natDegree
        ≤ (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R)).natDegree +
          (∏ i : Fin k, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin k, (M (σ i) i).natDegree := by
      apply Nat.add_le_add
      · simp
      · exact Polynomial.natDegree_prod_le Finset.univ (fun i : Fin k => M (σ i) i)
    _ ≤ k * d := by
      simp only [zero_add]
      calc
        ∑ i : Fin k, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, d :=
          Finset.sum_le_sum fun i _ => hd (σ i) i
        _ = k * d := by simp

/-- A columnwise degree bound for determinants over a univariate polynomial ring. -/
private lemma natDegree_det_le_cols {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (Polynomial R)) (b : Fin k → ℕ)
    (hb : ∀ i j, (M i j).natDegree ≤ b j) : M.det.natDegree ≤ ∑ j : Fin k, b j := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hsign : (Equiv.Perm.sign σ : ℤ) =
      (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) : Polynomial R) := by simp
  rw [hsign]
  calc
    (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : Fin k, M (σ i) i).natDegree
        ≤ (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R)).natDegree +
          (∏ i : Fin k, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin k, b i := by
      apply Nat.add_le_add
      · simp
      · exact (Polynomial.natDegree_prod_le Finset.univ (fun i : Fin k => M (σ i) i)).trans
          (Finset.sum_le_sum fun i _ => hb (σ i) i)
    _ = ∑ i : Fin k, b i := by simp

/-- V6-3b-2 (Cramer kernel vectors). Let `A` be a matrix over `F[x]` with entries of degree `≤ d`,
`Δ = det A[R0, C0] ≠ 0` a `ρ × ρ` minor and all `(ρ+1) × (ρ+1)` minors zero. For each column
`j ∉ C0` there is `v` with `A v = 0`, `v_j = Δ`, `v_k = 0` for the other `k ∉ C0`, and entries of
degree `≤ ρ d` (signed cofactors). -/
theorem exists_cramer_kernel {F : Type*} [Field F] {n r c ρ d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c) (hΔ : (A.submatrix R0 C0).det ≠ 0)
    (hrank : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c), (A.submatrix R1 C1).det = 0)
    (j : Fin c) (hj : j ∉ Set.range C0) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ v j = (A.submatrix R0 C0).det ∧
      (∀ k, k ∉ Set.range C0 → k ≠ j → v k = 0) ∧ ∀ k, (v k).totalDegree ≤ ρ * d := by
  classical
  let R := MvPolynomial (Fin n) F
  let B : Matrix (Fin ρ) (Fin ρ) R := A.submatrix R0 C0
  let Δ : R := B.det
  let colVec : Fin ρ → R := fun p => A (R0 p) j
  let w : Fin ρ → R := fun q => - (B.adjugate *ᵥ colVec) q
  let v : Fin c → R := fun k =>
    if h : ∃ q, C0 q = k then w (Classical.choose h)
    else if k = j then Δ else 0
  have hBdet : B.det = Δ := rfl
  have hBdeg : ∀ i l, (B i l).totalDegree ≤ d := by
    intro i l
    exact hd (R0 i) (C0 l)
  have hcoldeg : ∀ p, (colVec p).totalDegree ≤ d := by
    intro p
    exact hd (R0 p) j
  have hvj : v j = Δ := by
    have hjnot : ¬ ∃ q, C0 q = j := by
      rintro ⟨q, hq⟩
      exact hj ⟨q, hq⟩
    dsimp [v]
    rw [dif_neg hjnot]
    simp
  have hv_out : ∀ k, k ∉ Set.range C0 → k ≠ j → v k = 0 := by
    intro k hk hkj
    have hnot : ¬ ∃ q, C0 q = k := fun h => hk h
    dsimp [v]
    rw [dif_neg hnot]
    simp [hkj]
  have hv_sel : ∀ q, v (C0 q) = w q := by
    intro q
    have h : ∃ q', C0 q' = C0 q := ⟨q, rfl⟩
    dsimp [v]
    rw [dif_pos h]
    have hch : Classical.choose h = q := C0.injective (Classical.choose_spec h)
    rw [hch]
  have hsum (f : Fin c → R) :
      (∑ k : Fin c, f k * v k) =
        (∑ q : Fin ρ, f (C0 q) * w q) + f j * Δ := by
    let S : Finset (Fin c) := Finset.univ.image C0 ∪ {j}
    have hzero : ∀ k, k ∈ Finset.univ → k ∉ S → f k * v k = 0 := by
      intro k _ hk
      have hk1 : k ∉ Set.range C0 := by
        intro h
        have hmem : k ∈ (Finset.univ : Finset (Fin ρ)).image C0 := by
          rw [Finset.mem_image]
          exact ⟨Classical.choose h, Finset.mem_univ _, Classical.choose_spec h⟩
        exact hk (Finset.mem_union_left _ hmem)
      have hk2 : k ≠ j := by
        intro h
        exact hk (Finset.mem_union_right _ (by simp [h]))
      rw [hv_out k hk1 hk2, mul_zero]
    have hSsub : S ⊆ Finset.univ := Finset.subset_univ _
    have hsumS : (∑ k : Fin c, f k * v k) = ∑ k ∈ S, f k * v k :=
      (Finset.sum_subset hSsub hzero).symm
    have hdisj : Disjoint ((Finset.univ : Finset (Fin ρ)).image C0) {j} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨q, _, hq⟩ := hmem
      exact hj ⟨q, hq⟩
    have hsum_img :
        (∑ k ∈ Finset.univ.image C0, f k * v k) =
          ∑ q : Fin ρ, f (C0 q) * w q := by
      rw [Finset.sum_image (fun x _ y _ hxy => C0.injective hxy)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hv_sel q]
    calc
      (∑ k : Fin c, f k * v k) = ∑ k ∈ S, f k * v k := hsumS
      _ = (∑ k ∈ Finset.univ.image C0, f k * v k) + f j * v j := by
            dsimp [S]
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ = (∑ q : Fin ρ, f (C0 q) * w q) + f j * Δ := by
            rw [hsum_img, hvj]
  have hBw : B *ᵥ w = - (Δ • colVec) := by
    change B *ᵥ (-(B.adjugate *ᵥ colVec)) = -(Δ • colVec)
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv_det : ∀ k, (v k).totalDegree ≤ ρ * d := by
    intro k
    have hwdeg : ∀ q, (w q).totalDegree ≤ ρ * d := by
      intro q
      have hwq : w q = - (B.updateCol q colVec).det := by
        dsimp [w]
        congr 1
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
      rw [hwq, MvPolynomial.totalDegree_neg]
      have hMdeg : ∀ i l, ((B.updateCol q colVec) i l).totalDegree ≤ d := by
        intro i l
        by_cases hl : l = q
        · subst hl
          simp only [Matrix.updateCol_self]
          exact hcoldeg i
        · rw [Matrix.updateCol_ne hl]
          exact hBdeg i l
      exact totalDegree_det_le' (B.updateCol q colVec) hMdeg
    by_cases hk : ∃ q, C0 q = k
    · dsimp [v]
      rw [dif_pos hk]
      exact hwdeg _
    · dsimp [v]
      rw [dif_neg hk]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl]
        dsimp [Δ]
        exact totalDegree_det_le' B hBdeg
      · rw [if_neg hkj]
        simp
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφinj : Function.Injective φ := IsFractionRing.injective R K
  let BK : Matrix (Fin ρ) (Fin ρ) K := B.map φ
  have hBKdet_eq : BK.det = φ Δ := by
    dsimp [BK, Δ]
    exact (RingHom.map_det φ B).symm
  have hBKdet : BK.det ≠ 0 := by
    intro h0
    apply hΔ
    apply hφinj
    rw [map_zero, ← hBKdet_eq, h0]
  let rowK : Fin r → (Fin c → K) := fun i l => φ (A i l)
  have hBns : BK.Nonsingular := (Matrix.nonsingular_iff_det_ne_zero).mpr hBKdet
  have hBrow_li : LinearIndependent K BK.row := hBns.linearIndependent_row
  have hli_sel : LinearIndependent K (fun p : Fin ρ => rowK (R0 p)) := by
    rw [Fintype.linearIndependent_iff] at hBrow_li ⊢
    intro g hg p
    apply hBrow_li g
    funext q
    have h := congrFun hg (C0 q)
    simpa [Matrix.row, BK, B, Matrix.map_apply, Matrix.submatrix_apply, rowK,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using h
  have hrow_of_span (i : Fin r)
      (hspan_i : rowK i ∈ Submodule.span K (Set.range fun p : Fin ρ => rowK (R0 p))) :
      (A *ᵥ v) i = 0 := by
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan_i
    let rPoly : Fin ρ → R := fun q => A i (C0 q)
    let aPoly : R := A i j
    let rK : Fin ρ → K := fun q => φ (rPoly q)
    let cK : Fin ρ → K := fun p => φ (colVec p)
    let aK : K := φ aPoly
    let ΔK : K := φ Δ
    have hr_eq : rK = α ᵥ* BK := by
      funext q
      have h := congrFun hα (C0 q)
      have hsum_eq : (∑ p : Fin ρ, α p • rowK (R0 p)) (C0 q) = rK q := h
      rw [← hsum_eq]
      simp [Matrix.vecMul, dotProduct, BK, B, Matrix.map_apply, Matrix.submatrix_apply,
        rowK, rK, rPoly, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have ha_eq : aK = α ⬝ᵥ cK := by
      have h := congrFun hα j
      have hsum_eq : (∑ p : Fin ρ, α p • rowK (R0 p)) j = aK := h
      rw [← hsum_eq]
      simp [dotProduct, rowK, cK, colVec, aK, aPoly, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply]
    have hK : rK ⬝ᵥ (BK.adjugate *ᵥ cK) = aK * ΔK := by
      calc
        rK ⬝ᵥ (BK.adjugate *ᵥ cK)
            = (α ᵥ* BK) ⬝ᵥ (BK.adjugate *ᵥ cK) := by rw [hr_eq]
        _ = α ⬝ᵥ (BK *ᵥ (BK.adjugate *ᵥ cK)) :=
              (Matrix.dotProduct_mulVec α BK (BK.adjugate *ᵥ cK)).symm
        _ = α ⬝ᵥ ((BK * BK.adjugate) *ᵥ cK) := by rw [← Matrix.mulVec_mulVec]
        _ = α ⬝ᵥ ((BK.det • (1 : Matrix (Fin ρ) (Fin ρ) K)) *ᵥ cK) := by
              rw [Matrix.mul_adjugate]
        _ = α ⬝ᵥ (BK.det • cK) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = BK.det * (α ⬝ᵥ cK) := by
              simpa [smul_eq_mul] using dotProduct_smul BK.det α cK
        _ = aK * ΔK := by rw [ha_eq, hBKdet_eq]; ring
    have hw_map : ∀ q, φ (w q) = - (BK.adjugate *ᵥ cK) q := by
      intro q
      have hmapv := RingHom.map_mulVec φ B.adjugate colVec q
      have hadj : B.adjugate.map φ = BK.adjugate := by
        simpa [BK] using (RingHom.map_adjugate φ B)
      dsimp [w]
      rw [map_neg, hmapv, hadj]
      rfl
    have hφlhs : φ ((∑ q : Fin ρ, rPoly q * w q) + aPoly * Δ) = 0 := by
      simp only [map_add, map_sum, map_mul, hw_map]
      have hsum_neg : (∑ q : Fin ρ, φ (rPoly q) * (-(BK.adjugate *ᵥ cK) q))
          = - (rK ⬝ᵥ (BK.adjugate *ᵥ cK)) := by
        dsimp [dotProduct]
        simp_rw [mul_neg]
        rw [Finset.sum_neg_distrib]
      rw [hsum_neg]
      change -(rK ⬝ᵥ (BK.adjugate *ᵥ cK)) + aK * ΔK = 0
      rw [hK]
      ring
    have hpoly : (∑ q : Fin ρ, rPoly q * w q) + aPoly * Δ = 0 := by
      apply hφinj
      rw [map_zero]
      exact hφlhs
    have hs := hsum (fun l => A i l)
    have hvi : (A *ᵥ v) i = (∑ q : Fin ρ, rPoly q * w q) + aPoly * Δ := by
      simpa [Matrix.mulVec, dotProduct, rPoly, aPoly] using hs
    rw [hvi, hpoly]
  have hspan_of_row (i : Fin r) :
      rowK i ∈ Submodule.span K (Set.range fun p : Fin ρ => rowK (R0 p)) := by
    by_cases hi : i ∈ Set.range R0
    · obtain ⟨p, rfl⟩ := hi
      exact Submodule.subset_span ⟨p, rfl⟩
    · by_contra hnot
      let fam : Fin (ρ + 1) → (Fin c → K) :=
        fun k => Fin.lastCases (rowK i) (fun p => rowK (R0 p)) k
      have hfam_li : LinearIndependent K fam := by
        rw [Fintype.linearIndependent_iff] at hli_sel ⊢
        intro g hg
        have hg' : (∑ p : Fin ρ, g p.castSucc • rowK (R0 p)) + g (Fin.last ρ) • rowK i = 0 := by
          have hsplit := hg
          rw [Fin.sum_univ_castSucc] at hsplit
          simpa [fam] using hsplit
        by_cases hgl : g (Fin.last ρ) = 0
        · have hsum0 : ∑ p : Fin ρ, g p.castSucc • rowK (R0 p) = 0 := by
            rw [hgl, zero_smul, add_zero] at hg'
            exact hg'
          have hsel := hli_sel (fun p => g p.castSucc) hsum0
          intro k
          refine Fin.lastCases ?_ ?_ k
          · exact hgl
          · intro p
            exact hsel p
        · exfalso
          apply hnot
          have hneg : g (Fin.last ρ) • rowK i =
              - ∑ p : Fin ρ, g p.castSucc • rowK (R0 p) :=
            eq_neg_of_add_eq_zero_left (by
              rw [add_comm]
              exact hg')
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun p => -(g (Fin.last ρ))⁻¹ * g p.castSucc, ?_⟩
          calc
            (∑ p : Fin ρ, (-(g (Fin.last ρ))⁻¹ * g p.castSucc) • rowK (R0 p))
                = -((g (Fin.last ρ))⁻¹ • ∑ p : Fin ρ, g p.castSucc • rowK (R0 p)) := by
                    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [smul_smul, neg_mul, neg_smul]
            _ = -((g (Fin.last ρ))⁻¹ • -(g (Fin.last ρ) • rowK i)) := by
                    rw [hneg, neg_neg]
            _ = rowK i := by
                    rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hgl, one_smul]
      let Mrows : Matrix (Fin (ρ + 1)) (Fin c) K := fun k l => fam k l
      have hMrows_li : LinearIndependent K Mrows.row := by
        simpa [Mrows, Matrix.row] using hfam_li
      have hMrows_rank : Mrows.rank = ρ + 1 := by
        rw [Matrix.rank_eq_finrank_span_row Mrows]
        have h := finrank_span_eq_card hMrows_li
        simpa using h
      obtain ⟨R1, C1, hdet1, -⟩ := exists_nonzero_maximal_minor Mrows
      let eRank : Fin Mrows.rank ≃ Fin (ρ + 1) := finCongr hMrows_rank
      let R1' : Fin (ρ + 1) ↪ Fin (ρ + 1) :=
        ⟨fun k => R1 (eRank.symm k), fun x y h => eRank.symm.injective (R1.injective h)⟩
      let C1' : Fin (ρ + 1) ↪ Fin c :=
        ⟨fun k => C1 (eRank.symm k), fun x y h => eRank.symm.injective (C1.injective h)⟩
      have hdet1' : (Mrows.submatrix R1' C1').det ≠ 0 := by
        have heq : Mrows.submatrix R1' C1' =
            (Mrows.submatrix R1 C1).submatrix eRank.symm eRank.symm := by
          ext x y
          rfl
        rw [heq, Matrix.det_submatrix_equiv_self eRank.symm]
        exact hdet1
      have hemb_inj : Function.Injective
          (fun k : Fin (ρ + 1) => (Fin.lastCases i (fun p => R0 p) k : Fin r)) := by
        intro x y hxy
        rcases Fin.eq_castSucc_or_eq_last x with ⟨p, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last y with ⟨q, rfl⟩ | rfl
          · congr 1
            apply R0.injective
            simpa using hxy
          · exfalso
            apply hi
            refine ⟨p, ?_⟩
            simpa using hxy
        · rcases Fin.eq_castSucc_or_eq_last y with ⟨q, rfl⟩ | rfl
          · exfalso
            apply hi
            refine ⟨q, ?_⟩
            simpa using hxy.symm
          · rfl
      let embRows : Fin (ρ + 1) ↪ Fin r :=
        ⟨fun k => (Fin.lastCases i (fun p => R0 p) k : Fin r), hemb_inj⟩
      let R2 : Fin (ρ + 1) ↪ Fin r :=
        ⟨fun k => embRows (R1' k), fun x y h => R1'.injective (embRows.injective h)⟩
      have hzero : (A.submatrix R2 C1').det = 0 := hrank R2 C1'
      have hdet_zero : (Mrows.submatrix R1' C1').det = 0 := by
        have hfam_emb : ∀ k, fam k = rowK (embRows k) := by
          intro k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨p, rfl⟩ | rfl
          · simp [fam, embRows]
          · simp [fam, embRows]
        have heq : Mrows.submatrix R1' C1' = (A.submatrix R2 C1').map φ := by
          ext x y
          change fam (R1' x) (C1' y) = φ (A (embRows (R1' x)) (C1' y))
          rw [hfam_emb (R1' x)]
        have hdetmap : ((A.submatrix R2 C1').map φ).det = φ ((A.submatrix R2 C1').det) := by
          simpa using (RingHom.map_det φ (A.submatrix R2 C1')).symm
        rw [heq, hdetmap, hzero, map_zero]
      exact hdet1' hdet_zero
  have hAv : A *ᵥ v = 0 := by
    funext i
    have hspan_i : rowK i ∈ Submodule.span K (Set.range fun p : Fin ρ => rowK (R0 p)) :=
      hspan_of_row i
    have h := hrow_of_span i hspan_i
    simpa using h
  exact ⟨v, hAv, hvj, fun k hk hkj => hv_out k hk hkj, hv_det⟩

/-- V6-3b-3 (reduction). In the setting of V6-3b-2, suppose moreover that `Δ` is monic in `x_n`
of `x_n`-degree `δ` up to a nonzero constant. Then every solution of `A x = b` (`deg b_i ≤ d`) can be
replaced by a solution `x'` with `deg_{x_n} x'_k < δ` for `k ∉ C0` and
`deg_{x_n} x'_k ≤ δ + (ρ + 1) (d + 1)` for all `k`. -/
noncomputable def lastEquiv (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin n) F) :=
  (renameEquiv F (finSuccEquiv' (Fin.last n))).trans (optionEquivLeft F (Fin n))

/-- The degree in the last multivariate variable is the univariate degree after `lastEquiv`. -/
private lemma degreeOf_lastEquiv {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) :
    (lastEquiv F n p).natDegree = p.degreeOf (Fin.last n) := by
  change (optionEquivLeft F (Fin n)
      (MvPolynomial.rename (finSuccEquiv' (Fin.last n)) p)).natDegree = _
  rw [MvPolynomial.natDegree_optionEquivLeft]
  simpa using (MvPolynomial.degreeOf_rename_of_injective
    (finSuccEquiv' (Fin.last n)).injective (Fin.last n) (p := p))

/-- Remainder modulo a monic polynomial has smaller last-variable degree; this also handles
constant divisors, whose remainder is zero. -/
private lemma degreeOf_last_modByMonic_lt {F : Type*} [Field F] {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) F)
    (hq : (lastEquiv F n q).Monic) (hq1 : lastEquiv F n q ≠ 1) :
    ((lastEquiv F n).symm ((lastEquiv F n p) %ₘ (lastEquiv F n q))).degreeOf
      (Fin.last n) < q.degreeOf (Fin.last n) := by
  have hleft := degreeOf_lastEquiv
    ((lastEquiv F n).symm ((lastEquiv F n p) %ₘ (lastEquiv F n q)))
  have hright := degreeOf_lastEquiv q
  rw [← hleft, ← hright]
  simpa using (Polynomial.natDegree_modByMonic_lt (lastEquiv F n p) hq hq1)

/-- Coefficients of `lastEquiv` correspond to coefficients with the indicated last-variable
exponent in the original multivariate polynomial. -/
private lemma coeff_lastEquiv {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) (k : ℕ) (μ : Fin n →₀ ℕ) :
    ((lastEquiv F n p).coeff k).coeff μ =
      p.coeff ((Finsupp.optionElim k μ).mapDomain (finSuccEquiv' (Fin.last n)).symm) := by
  classical
  let e := finSuccEquiv' (Fin.last n)
  let d := Finsupp.optionElim k μ
  let d₀ := d.mapDomain e.symm
  have hd : d₀.mapDomain e = Finsupp.optionElim k μ := by
    ext z
    simp [d₀, d, e, Finsupp.mapDomain_comp]
  rw [lastEquiv, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_coeff_coeff]
  conv_lhs => rw [← hd]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective p d₀

/-- Support concentrated in the top last-variable degree makes the leading coefficient of
`lastEquiv` a nonzero constant. -/
private lemma leadingCoeff_lastEquiv_of_topSupport {F : Type*} [Field F] {n δ : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) (hp : p ≠ 0) (u : F) (hu : u ≠ 0)
    (hdeg : p.degreeOf (Fin.last n) = δ)
    (hsupp : ∀ μ ∈ p.support, μ (Fin.last n) = δ →
      μ = Finsupp.single (Fin.last n) δ ∧ p.coeff μ = u) :
    (lastEquiv F n p).leadingCoeff = MvPolynomial.C u := by
  have hnat : (lastEquiv F n p).natDegree = δ := by
    rw [degreeOf_lastEquiv, hdeg]
  have htop : Finsupp.single (Fin.last n) δ ∈ p.support := by
    obtain ⟨μ, hμ, hμmax⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp) (fun μ => μ (Fin.last n))
    have hμlast : μ (Fin.last n) = δ := by
      rw [← hdeg, MvPolynomial.degreeOf_eq_sup, hμmax]
    exact (hsupp μ hμ hμlast).1 ▸ hμ
  rw [Polynomial.leadingCoeff, hnat]
  apply MvPolynomial.ext
  intro μ
  rw [coeff_lastEquiv]
  by_cases hμ : μ = 0
  · subst μ
    have hcoeff := hsupp _ htop (by simp)
    simp [Finsupp.optionElim, finSuccEquiv', hcoeff.2]
  · have hcoeff : p.coeff
        ((Finsupp.optionElim δ μ).mapDomain (finSuccEquiv' (Fin.last n)).symm) = 0 := by
      by_contra hne
      have hmem : (Finsupp.optionElim δ μ).mapDomain
          (finSuccEquiv' (Fin.last n)).symm ∈ p.support :=
        Finsupp.mem_support_iff.mpr hne
      have hlast : ((Finsupp.optionElim δ μ).mapDomain
          (finSuccEquiv' (Fin.last n)).symm) (Fin.last n) = δ := by
        simpa [Finsupp.optionElim_apply_none, finSuccEquiv'_at] using
          Finsupp.mapDomain_apply_of_injective
            (finSuccEquiv' (Fin.last n)).symm.injective (Finsupp.optionElim δ μ) none
      have heq := (hsupp _ hmem hlast).1
      obtain ⟨j, hjmem⟩ := Finsupp.support_nonempty_iff.mpr hμ
      have hj : μ j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
      have hj' := congrArg (fun ν : Fin (n + 1) →₀ ℕ => ν (Fin.castSucc j)) heq
      have he : (finSuccEquiv' (Fin.last n)).symm (some j) = Fin.castSucc j := by
        simp [finSuccEquiv', Fin.succAbove_last_apply]
      have hjval : ((Finsupp.optionElim δ μ).mapDomain
          (finSuccEquiv' (Fin.last n)).symm) (Fin.castSucc j) = μ j := by
        rw [← he]
        simpa [Finsupp.optionElim_apply_some] using
          Finsupp.mapDomain_apply_of_injective
            (finSuccEquiv' (Fin.last n)).symm.injective (Finsupp.optionElim δ μ) (some j)
      rw [hjval] at hj'
      have hzero : (Finsupp.single (Fin.last n) δ) (Fin.castSucc j) = 0 := by simp
      rw [hzero] at hj'
      exact hj hj'
    rw [hcoeff]
    change 0 = (MvPolynomial.C u).coeff μ
    by_cases hzero : μ = 0
    · exact (hμ hzero).elim
    · exact (MvPolynomial.coeff_C_of_ne_zero hμ u).symm

lemma lastEquiv_C {F : Type*} [CommSemiring F] {n : ℕ} (r : F) :
    lastEquiv F n (C r) = Polynomial.C (C r) := by
  simp [lastEquiv, optionEquivLeft_C]

lemma lastEquiv_X_last {F : Type*} [CommSemiring F] {n : ℕ} :
    lastEquiv F n (X (Fin.last n)) = Polynomial.X := by
  simp [lastEquiv, optionEquivLeft_X_none]

lemma lastEquiv_X_castSucc {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin n) :
    lastEquiv F n (X (Fin.castSucc j)) = Polynomial.C (X j) := by
  simp [lastEquiv, optionEquivLeft_X_some, rename_X, finSuccEquiv', Fin.succAbove_last_apply]

lemma lastEquiv_rename_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) :
    lastEquiv F n (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  let hm : MvPolynomial (Fin n) F →+* Polynomial (MvPolynomial (Fin n) F) :=
    (lastEquiv F n).toRingHom.comp (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
  have h : hm = Polynomial.C := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      change lastEquiv F n (MvPolynomial.rename Fin.castSucc (MvPolynomial.C r)) =
        Polynomial.C (MvPolynomial.C r)
      rw [MvPolynomial.rename_C]
      exact lastEquiv_C r
    · intro j
      change lastEquiv F n (MvPolynomial.rename Fin.castSucc (MvPolynomial.X j)) =
        Polynomial.C (MvPolynomial.X j)
      rw [MvPolynomial.rename_X]
      exact lastEquiv_X_castSucc j
  exact congr($h p)

lemma natDegree_lastEquiv_le {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) :
    (lastEquiv F n p).natDegree ≤ p.totalDegree := by
  unfold lastEquiv
  rw [AlgEquiv.trans_apply, natDegree_optionEquivLeft]
  have hdeg : (renameEquiv F (finSuccEquiv' (Fin.last n)) p).degreeOf none =
      p.degreeOf (Fin.last n) := by
    rw [renameEquiv_apply]
    rw [← finSuccEquiv'_at (Fin.last n)]
    exact degreeOf_rename_of_injective (finSuccEquiv' (Fin.last n)).injective (Fin.last n)
  rw [hdeg]
  exact degreeOf_le_totalDegree p _

lemma totalDegree_coeff_lastEquiv_le {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) (k : ℕ) :
    ((lastEquiv F n p).coeff k).totalDegree ≤ p.totalDegree := by
  unfold lastEquiv
  rw [AlgEquiv.trans_apply]
  exact (totalDegree_coeff_optionEquivLeft_le
    (R := F) (S₁ := Fin n) (renameEquiv F (finSuccEquiv' (Fin.last n)) p) k).trans
    (by rw [totalDegree_renameEquiv])

lemma coeff_mul_one_sub_X_C {R : Type*} [CommRing R] (A : Polynomial R) (g : R) (m : ℕ) :
    (A * (1 - Polynomial.X * Polynomial.C g)).coeff m =
      A.coeff m - (if m = 0 then 0 else A.coeff (m - 1) * g) := by
  have hpoly : A * (1 - Polynomial.X * Polynomial.C g) =
      A - (A * Polynomial.X) * Polynomial.C g := by ring
  rw [hpoly, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
  congr 1
  cases m with
  | zero =>
    simp only [if_true]
    rw [Polynomial.coeff_mul_X_zero, zero_mul]
  | succ m =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    rw [Polynomial.coeff_mul_X]

theorem exists_reduced_solution {F : Type*} [Field F] {n r c ρ d δ : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin (n + 1)) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (b : Fin r → MvPolynomial (Fin (n + 1)) F) (hb : ∀ i, (b i).totalDegree ≤ d)
    (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c) (hΔ : (A.submatrix R0 C0).det ≠ 0)
    (hrank : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c), (A.submatrix R1 C1).det = 0)
    (hmonic : (A.submatrix R0 C0).det.degreeOf (Fin.last n) = δ ∧
      ∃ u : F, u ≠ 0 ∧ ∀ μ ∈ (A.submatrix R0 C0).det.support, μ (Fin.last n) = δ →
        μ = Finsupp.single (Fin.last n) δ ∧ (A.submatrix R0 C0).det.coeff μ = u)
    (x : Fin c → MvPolynomial (Fin (n + 1)) F) (hx : A *ᵥ x = b) :
    ∃ x' : Fin c → MvPolynomial (Fin (n + 1)) F, A *ᵥ x' = b ∧
      (∀ k, k ∉ Set.range C0 → x' k = 0 ∨ (x' k).degreeOf (Fin.last n) < δ) ∧
      ∀ k, (x' k).degreeOf (Fin.last n) ≤ δ + (ρ + 1) * (d + 1) := by
  classical
  let E := lastEquiv F n
  let Ap : Matrix (Fin r) (Fin c) (Polynomial (MvPolynomial (Fin n) F)) := A.map E
  let bp : Fin r → Polynomial (MvPolynomial (Fin n) F) := fun i => E (b i)
  let xp : Fin c → Polynomial (MvPolynomial (Fin n) F) := fun j => E (x j)
  have hsys : Ap *ᵥ xp = bp := by
    funext i
    have hi := congrArg (fun y : Fin r → MvPolynomial (Fin (n + 1)) F => y i) hx
    have h := congrArg E hi
    simpa [Ap, bp, xp, Matrix.mulVec, dotProduct, map_sum, map_mul] using h
  have hApdeg : ∀ i j, (Ap i j).natDegree ≤ d := by
    intro i j
    exact (natDegree_lastEquiv_le (A i j)).trans (hd i j)
  have hbpdeg : ∀ i, (bp i).natDegree ≤ d := by
    intro i
    exact (natDegree_lastEquiv_le (b i)).trans (hb i)
  obtain ⟨u, hu, hsupp⟩ := hmonic.2
  let D : Polynomial (MvPolynomial (Fin n) F) := Polynomial.C (MvPolynomial.C (u⁻¹)) *
      E ((A.submatrix R0 C0).det)
  have hD_monic : D.Monic := by
    -- The leading coefficient of the selected minor is the nonzero scalar in `hmonic`.
    have htop : (A.submatrix R0 C0).det ≠ 0 := hΔ
    have hlc := leadingCoeff_lastEquiv_of_topSupport
      (A.submatrix R0 C0).det htop u hu hmonic.1 hsupp
    change (Polynomial.C (MvPolynomial.C (u⁻¹)) * E ((A.submatrix R0 C0).det)).Monic
    change (Polynomial.C (MvPolynomial.C (u⁻¹)) * E ((A.submatrix R0 C0).det)).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, hlc]
    simp only [Polynomial.leadingCoeff_C]
    rw [← MvPolynomial.C_mul (a := u⁻¹) (a' := u)]
    simp [hu]
  have hDdeg : D.natDegree = δ := by
    dsimp [D]
    rw [Polynomial.natDegree_mul]
    · rw [Polynomial.natDegree_C, degreeOf_lastEquiv, hmonic.1]
      simp [hu]
    · have hcoeff : Polynomial.C (MvPolynomial.C (σ := Fin n) (u⁻¹)) ≠ 0 := by simp [hu]
      exact hcoeff
    · have hdet : E ((A.submatrix R0 C0).det) ≠ 0 := by
        intro hz
        exact hΔ (E.injective hz)
      exact hdet
  let Q : MvPolynomial (Fin (n + 1)) F :=
    MvPolynomial.C (u⁻¹) * (A.submatrix R0 C0).det
  have hEQ : E Q = D := by
    simp [Q, D, E, map_mul, lastEquiv_C]
  have hQ_one : δ ≠ 0 → Q ≠ 1 := by
    intro hδ0 hQ
    have hD1 : D = 1 := by simpa [hEQ] using congrArg E hQ
    have hdeg1 := congrArg Polynomial.natDegree hD1
    rw [hDdeg, Polynomial.natDegree_one] at hdeg1
    exact hδ0 hdeg1
  have hQdeg : Q.degreeOf (Fin.last n) = δ := by
    rw [← degreeOf_lastEquiv, hEQ, hDdeg]
  have hEQ_monic : (E Q).Monic := by rw [hEQ]; exact hD_monic
  let xbase : Fin c → MvPolynomial (Fin (n + 1)) F := fun k =>
    if hk : k ∈ Set.range C0 then x k
    else if hδ0 : δ = 0 then 0
    else E.symm ((xp k) %ₘ D)
  have hxbase_free : ∀ k, k ∉ Set.range C0 →
      xbase k = 0 ∨ (xbase k).degreeOf (Fin.last n) < δ := by
    intro k hk
    simp only [xbase, dif_neg hk]
    by_cases hδ0 : δ = 0
    · simp [hδ0]
    · right
      have hEQone : E Q ≠ 1 := by
        intro heq
        exact hQ_one hδ0 (E.injective (by simpa using heq))
      have hrem := degreeOf_last_modByMonic_lt (x k) Q hEQ_monic hEQone
      rw [hQdeg] at hrem
      simpa [xp, E, hEQ, hδ0] using hrem
  have hδ_le : δ ≤ ρ * d := by
    rw [← hmonic.1]
    exact (degreeOf_le_totalDegree _ _).trans
      (totalDegree_det_le' (A.submatrix R0 C0) (fun i j => hd (R0 i) (C0 j)))
  let v : Fin c → (Fin c → MvPolynomial (Fin (n + 1)) F) := fun k =>
    if hk : k ∉ Set.range C0 then
      Classical.choose (exists_cramer_kernel A hd R0 C0 hΔ hrank k hk)
    else 0
  have hvker : ∀ k, A *ᵥ v k = 0 := by
    intro k
    by_cases hk : k ∉ Set.range C0
    · have hk' : ∀ q, C0 q ≠ k := fun q hq => hk ⟨q, hq⟩
      change A *ᵥ (if h : k ∉ Set.range C0 then
        Classical.choose (exists_cramer_kernel A hd R0 C0 hΔ hrank k h) else 0) = 0
      rw [dif_pos hk]
      exact (Classical.choose_spec (exists_cramer_kernel A hd R0 C0 hΔ hrank k hk)).1
    · change A *ᵥ (if h : k ∉ Set.range C0 then
        Classical.choose (exists_cramer_kernel A hd R0 C0 hΔ hrank k h) else 0) = 0
      rw [dif_neg hk]
      simp
  have hvdiag : ∀ k, k ∉ Set.range C0 → v k k = (A.submatrix R0 C0).det := by
    intro k hk
    change (if h : k ∉ Set.range C0 then
      Classical.choose (exists_cramer_kernel A hd R0 C0 hΔ hrank k h) else 0) k = _
    rw [dif_pos hk]
    exact (Classical.choose_spec (exists_cramer_kernel A hd R0 C0 hΔ hrank k hk)).2.1
  have hvfree : ∀ k j, k ∉ Set.range C0 → j ∉ Set.range C0 → j ≠ k → v k j = 0 := by
    intro k j hk hj hjk
    change (if h : k ∉ Set.range C0 then
      Classical.choose (exists_cramer_kernel A hd R0 C0 hΔ hrank k h) else 0) j = _
    rw [dif_pos hk]
    exact (Classical.choose_spec (exists_cramer_kernel A hd R0 C0 hΔ hrank k hk)).2.2.1 j hj hjk
  let q : Fin c → Polynomial (MvPolynomial (Fin n) F) := fun k =>
    if hk : k ∉ Set.range C0 then
      ((xp k) /ₘ D) * Polynomial.C (MvPolynomial.C (u⁻¹))
    else 0
  let yp : Fin c → Polynomial (MvPolynomial (Fin n) F) := fun j =>
    xp j - ∑ k : Fin c, q k * E (v k j)
  have hysys : Ap *ᵥ yp = bp := by
    funext i
    change (∑ j : Fin c, Ap i j * yp j) = bp i
    simp_rw [yp, mul_sub]
    rw [Finset.sum_sub_distrib]
    have hmain := congrFun hsys i
    change (∑ j : Fin c, Ap i j * xp j) = bp i at hmain
    have hcor : ∑ j : Fin c, Ap i j * (∑ k : Fin c, q k * E (v k j)) = 0 := by
      calc
        (∑ j : Fin c, Ap i j * (∑ k : Fin c, q k * E (v k j))) =
            ∑ k : Fin c, ∑ j : Fin c, Ap i j * (q k * E (v k j)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = ∑ k : Fin c, q k * ∑ j : Fin c, Ap i j * E (v k j) := by
          apply Finset.sum_congr rfl
          intro k _
          calc
            (∑ j : Fin c, Ap i j * (q k * E (v k j))) =
                ∑ j : Fin c, q k * (Ap i j * E (v k j)) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = q k * ∑ j : Fin c, Ap i j * E (v k j) := by rw [Finset.mul_sum]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k ∉ Set.range C0
          · have hv := congrArg E (congrFun (hvker k) i)
            have hv' : ∑ j : Fin c, Ap i j * E (v k j) = 0 := by
              simpa [Ap, Matrix.mulVec, dotProduct, map_sum, map_mul] using hv
            simp [hv']
          · have hnot : ¬ k ∉ Set.range C0 := hk
            obtain ⟨q₀, hq₀⟩ := Classical.not_not.mp hk
            have hnot' : ¬ ∀ q, C0 q ≠ k := fun h => h q₀ hq₀
            change q k * (∑ j : Fin c, Ap i j * E (v k j)) = 0
            simp [q, hnot, hnot', hu]
    rw [hcor, sub_zero, hmain]
  have hfree_sum : ∀ k, k ∉ Set.range C0 →
      (∑ j : Fin c, q j * E (v j k)) = q k * E ((A.submatrix R0 C0).det) := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · rw [hvdiag k hk]
    · intro j hj hne
      by_cases hj' : j ∉ Set.range C0
      · rw [hvfree j k hj' hk hne.symm]
        simp
      · have hqzero : q j = 0 := by
          obtain ⟨q₀, hq₀⟩ := Classical.not_not.mp hj'
          have hnot : ¬ ∀ q, C0 q ≠ j := fun h => h q₀ hq₀
          simp [q, hnot]
        simp [hqzero]
    · intro hknot
      exact (hknot (Finset.mem_univ k)).elim
  have hxbase_eq : ∀ k, k ∉ Set.range C0 → yp k = E (xbase k) := by
    intro k hk
    have hsum := hfree_sum k hk
    have hqk : q k = (xp k /ₘ D) * Polynomial.C (MvPolynomial.C (u⁻¹)) := by
      have hk' : ∀ q, C0 q ≠ k := fun q hq => hk ⟨q, hq⟩
      simp [q, hk']
    have hrem : yp k = (xp k) %ₘ D := by
      dsimp [yp]
      rw [hsum, hqk]
      calc
        xp k - (xp k /ₘ D) * Polynomial.C (MvPolynomial.C (u⁻¹)) *
            E ((A.submatrix R0 C0).det) = xp k - (xp k /ₘ D) * D := by
              dsimp [D]
              ring
        _ = xp k %ₘ D := by
          have hdiv : xp k %ₘ D + D * (xp k /ₘ D) = xp k :=
            Polynomial.modByMonic_add_div (xp k) D
          calc
            xp k - (xp k /ₘ D) * D =
                (xp k %ₘ D + D * (xp k /ₘ D)) - (xp k /ₘ D) * D := by rw [hdiv]
            _ = xp k %ₘ D := by ring
    by_cases hδ0 : δ = 0
    · have hD1 : D = 1 := by
        have hnat : D.natDegree = 0 := by rw [hDdeg, hδ0]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hnat]
        have hcoeff : D.coeff 0 = 1 := by
          change D.leadingCoeff = 1 at hD_monic
          rw [Polynomial.leadingCoeff, hnat] at hD_monic
          exact hD_monic
        rw [hcoeff]
        simp
      have hrem0 : (xp k) %ₘ D = 0 := by rw [hD1]; simp
      have hknot : ¬ ∃ q, C0 q = k := by rintro ⟨q, hq⟩; exact hk ⟨q, hq⟩
      simp [xbase, hknot, hδ0, hrem, hrem0]
    · have hknot : ¬ ∃ q, C0 q = k := by rintro ⟨q, hq⟩; exact hk ⟨q, hq⟩
      simp [xbase, hknot, hδ0, hrem]
  let xnew : Fin c → MvPolynomial (Fin (n + 1)) F := fun j => E.symm (yp j)
  have hxnew : A *ᵥ xnew = b := by
    funext i
    apply E.injective
    have hi := congrFun hysys i
    simpa [xnew, Ap, bp, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
  have hxnew_free : ∀ k, k ∉ Set.range C0 →
      xnew k = 0 ∨ (xnew k).degreeOf (Fin.last n) < δ := by
    intro k hk
    have heq : xnew k = xbase k := by
      apply E.injective
      simp [xnew, hxbase_eq k hk]
    rw [heq]
    exact hxbase_free k hk
  let B : Matrix (Fin ρ) (Fin ρ) (Polynomial (MvPolynomial (Fin n) F)) := Ap.submatrix R0 C0
  let z : Fin ρ → Polynomial (MvPolynomial (Fin n) F) := fun q => yp (C0 q)
  let f : Fin ρ → Polynomial (MvPolynomial (Fin n) F) := fun i =>
    bp (R0 i) - ∑ k ∈ (Finset.univ.filter fun k : Fin c => k ∉ Set.range C0),
      Ap (R0 i) k * yp k
  have hBz : B *ᵥ z = f := by
    funext i
    have hi := congrFun hysys (R0 i)
    change (∑ j : Fin c, Ap (R0 i) j * yp j) = bp (R0 i) at hi
    let im : Finset (Fin c) := Finset.univ.image C0
    let free : Finset (Fin c) := Finset.univ.filter fun k => k ∉ Set.range C0
    have him_free : Disjoint im free := by
      rw [Finset.disjoint_left]
      intro k hkim hkfree
      rw [Finset.mem_image] at hkim
      obtain ⟨q, _, hq⟩ := hkim
      exact (Finset.mem_filter.mp hkfree).2 (Set.mem_range.mpr ⟨q, hq⟩)
    have hunion : im ∪ free = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro k
      by_cases hk : k ∈ Set.range C0
      · rw [Finset.mem_union, Finset.mem_image]
        left
        exact ⟨Classical.choose hk, Finset.mem_univ _, Classical.choose_spec hk⟩
      · rw [Finset.mem_union, Finset.mem_filter]
        right
        exact ⟨Finset.mem_univ _, hk⟩
    have hsplit : (∑ j : Fin c, Ap (R0 i) j * yp j) =
        (∑ q : Fin ρ, Ap (R0 i) (C0 q) * yp (C0 q)) +
          ∑ k ∈ free, Ap (R0 i) k * yp k := by
      rw [← hunion, Finset.sum_union him_free]
      rw [Finset.sum_image (fun _ _ _ _ h => C0.injective h)]
    simp only [B, z, Matrix.mulVec, dotProduct, submatrix_apply]
    change (∑ q : Fin ρ, Ap (R0 i) (C0 q) * yp (C0 q)) =
      bp (R0 i) - ∑ k ∈ free, Ap (R0 i) k * yp k
    rw [hsplit] at hi
    linear_combination hi
  have hfree_deg : ∀ k, k ∉ Set.range C0 → (yp k).natDegree ≤ δ := by
    intro k hk
    have hdeg : (yp k).natDegree = (xnew k).degreeOf (Fin.last n) := by
      calc
        (yp k).natDegree = (E (xnew k)).natDegree := by simp [xnew]
        _ = (xnew k).degreeOf (Fin.last n) := degreeOf_lastEquiv (xnew k)
    rw [hdeg]
    rcases hxnew_free k hk with hzero | hlt
    · simp [hzero]
    · exact le_of_lt hlt
  have hfdeg : ∀ i, (f i).natDegree ≤ d + δ := by
    intro i
    dsimp [f]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    apply max_le
    · exact (hbpdeg (R0 i)).trans (Nat.le_add_right d δ)
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      have hprod : (Ap (R0 i) k * yp k).natDegree ≤ d + δ := by
        exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hApdeg _ _) (hfree_deg k (Finset.mem_filter.mp hk).2))
      exact hprod
  have hBdet : B.det.natDegree = δ := by
    have hmap : B.det = E ((A.submatrix R0 C0).det) := by
      have hmat : B = (A.submatrix R0 C0).map E := by
        ext i j
        rfl
      rw [hmat]
      simpa using (RingHom.map_det E.toRingHom (A.submatrix R0 C0)).symm
    rw [hmap]
    have hcoeff : Polynomial.C (MvPolynomial.C (σ := Fin n) (u⁻¹)) ≠ 0 := by simp [hu]
    have hminor : E ((A.submatrix R0 C0).det) ≠ 0 := by
      intro hz
      exact hΔ (E.injective hz)
    have hdegmul := Polynomial.natDegree_mul hcoeff hminor
    simpa [D, Polynomial.natDegree_C, hdegmul] using hDdeg
  have hBdet_ne : B.det ≠ 0 := by
    intro hz
    have hmap : B.det = E ((A.submatrix R0 C0).det) := by
      have hmat : B = (A.submatrix R0 C0).map E := by
        ext i j
        rfl
      rw [hmat]
      simpa using (RingHom.map_det E.toRingHom (A.submatrix R0 C0)).symm
    have hzero : E ((A.submatrix R0 C0).det) = 0 := by rw [← hmap, hz]
    exact hΔ (E.injective hzero)
  have hCramer_deg : ∀ q : Fin ρ, (B.updateCol q f).det.natDegree ≤ ρ * d + δ := by
    intro q
    let M := B.updateCol q f
    let bd : Fin ρ → ℕ := fun j => d + if j = q then δ else 0
    have hentries : ∀ i j, (M i j).natDegree ≤ bd j := by
      intro i j
      by_cases hj : j = q
      · subst j
        simp [M, bd, hfdeg]
      · simp [M, bd, Matrix.updateCol_ne, hj, hApdeg]
        exact hApdeg (R0 i) (C0 j)
    calc
      (B.updateCol q f).det.natDegree ≤ ∑ j : Fin ρ, bd j :=
        natDegree_det_le_cols M bd hentries
      _ = ρ * d + δ := by
        dsimp [bd]
        rw [Finset.sum_add_distrib]
        simp
  have hCramer_eq : ∀ q : Fin ρ, B.det * z q = (B.updateCol q f).det := by
    intro q
    have hvec : Matrix.cramer B f = B.det • z := by
      calc
        Matrix.cramer B f = B.adjugate *ᵥ f := Matrix.cramer_eq_adjugate_mulVec B f
        _ = B.adjugate *ᵥ (B *ᵥ z) := by rw [hBz]
        _ = (B.adjugate * B) *ᵥ z := by rw [Matrix.mulVec_mulVec]
        _ = (B.det • (1 : Matrix (Fin ρ) (Fin ρ) (Polynomial (MvPolynomial (Fin n) F)))) *ᵥ z := by
          rw [Matrix.adjugate_mul]
        _ = B.det • z := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hq := congrFun hvec q
    rw [Matrix.cramer_apply] at hq
    simpa [smul_eq_mul] using hq.symm
  have hxnew_degree : ∀ j, (xnew j).degreeOf (Fin.last n) ≤ δ + (ρ + 1) * (d + 1) := by
    intro j
    by_cases hj : j ∉ Set.range C0
    · rcases hxnew_free j hj with hzero | hlt
      · simp [hzero]
      · exact le_trans (le_of_lt hlt) (by omega)
    · obtain ⟨q, hq⟩ := Classical.not_not.mp hj
      subst j
      have hdegree : (z q).natDegree = (xnew (C0 q)).degreeOf (Fin.last n) := by
        calc
          (z q).natDegree = (E (xnew (C0 q))).natDegree := by simp [z, xnew]
          _ = (xnew (C0 q)).degreeOf (Fin.last n) := degreeOf_lastEquiv _
      rw [← hdegree]
      by_cases hz : z q = 0
      · simp [hz]
      · have hnatmul := congrArg Polynomial.natDegree (hCramer_eq q)
        rw [Polynomial.natDegree_mul hBdet_ne hz, hBdet] at hnatmul
        have hineq : δ + (z q).natDegree ≤ δ + ρ * d := by
          calc
            δ + (z q).natDegree = (B.updateCol q f).det.natDegree := hnatmul
            _ ≤ ρ * d + δ := hCramer_deg q
            _ = δ + ρ * d := Nat.add_comm _ _
        have hcancel : (z q).natDegree ≤ ρ * d := by omega
        have hlarge : ρ * d ≤ (ρ + 1) * (d + 1) := by
          calc
            ρ * d ≤ ρ * (d + 1) := Nat.mul_le_mul_left ρ (Nat.le_succ d)
            _ ≤ (ρ + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) (Nat.le_succ ρ)
        exact hcancel.trans (hlarge.trans (Nat.le_add_left ((ρ + 1) * (d + 1)) δ))
  exact ⟨xnew, hxnew, hxnew_free, hxnew_degree⟩

/-- The linear substitution `x_i ↦ x_i + λ_i x_n` is an algebra automorphism, with inverse
`x_i ↦ x_i - λ_i x_n`. -/
private noncomputable def lastLinearChangeEquiv {F : Type*} [Field F] {n : ℕ}
    (lam : Fin n → F) : MvPolynomial (Fin (n + 1)) F ≃ₐ[F] MvPolynomial (Fin (n + 1)) F := by
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (lam i) * X (Fin.last n)
  let ginv : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (-lam i) * X (Fin.last n)
  let f : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F := aeval g
  let inv : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F := aeval ginv
  have hfi : f.comp inv = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ ?_ i <;> simp [f, inv, g, ginv, map_add, map_mul, MvPolynomial.C_neg]
  have hif : inv.comp f = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ ?_ i <;> simp [f, inv, g, ginv, map_add, map_mul, MvPolynomial.C_neg]
  exact AlgEquiv.ofAlgHom f inv hfi hif

/-- The linear automorphism above preserves total degree. -/
private theorem lastLinearChangeEquiv_totalDegree {F : Type*} [Field F] {n : ℕ}
    (lam : Fin n → F) (p : MvPolynomial (Fin (n + 1)) F) :
    (lastLinearChangeEquiv lam p).totalDegree = p.totalDegree := by
  classical
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (lam i) * X (Fin.last n)
  let ginv : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (-lam i) * X (Fin.last n)
  have hg : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [g] using (MvPolynomial.isHomogeneous_X (R := F) (i := Fin.last n))
    · intro j
      have h1 : (X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (R := F) (i := Fin.castSucc j)
      have h2 : (C (lam j) * X (Fin.last n) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X (lam j) (Fin.last n)
      simpa [g] using h1.add h2
  have hginv : ∀ i, (ginv i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [ginv] using (MvPolynomial.isHomogeneous_X (R := F) (i := Fin.last n))
    · intro j
      have h1 : (X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (R := F) (i := Fin.castSucc j)
      have h2 : (C (-lam j) * X (Fin.last n) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X (-lam j) (Fin.last n)
      simpa [ginv] using h1.add h2
  have hle : (lastLinearChangeEquiv lam p).totalDegree ≤ p.totalDegree := by
    change (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree
    exact totalDegree_aeval_le_of_homogeneous g hg p
  have hge : p.totalDegree ≤ (lastLinearChangeEquiv lam p).totalDegree := by
    have h := totalDegree_aeval_le_of_homogeneous ginv hginv (lastLinearChangeEquiv lam p)
    have hinv : MvPolynomial.aeval ginv (lastLinearChangeEquiv lam p) = p := by
      change (lastLinearChangeEquiv lam).symm (lastLinearChangeEquiv lam p) = p
      exact (lastLinearChangeEquiv lam).left_inv p
    rw [hinv] at h
    exact h
  exact le_antisymm hle hge

/-- V6-3b. `x_n`-degree reduction. For each `n` there is `C` such that: over an infinite field,
if `A x = b` (`A ∈ Mat_{r×c}(F[x_0..x_n])`, entries and `b` of degree `≤ d`) is solvable, then
there are a linear change `φ` as in V6-3a (an automorphism) and a solution `x` of
`φ(A) x = φ(b)` with `deg_{x_n} x_j ≤ ((r+1)(d+1))^C`. -/
theorem exists_solution_degreeOf_le.{u} (n : ℕ) :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] [Infinite F] (r c d : ℕ)
      (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin (n + 1)) F)) (b : Fin r → MvPolynomial (Fin (n + 1)) F),
      (∀ i j, (A i j).totalDegree ≤ d) → (∀ i, (b i).totalDegree ≤ d) → (∃ x, A *ᵥ x = b) →
      ∃ φ : MvPolynomial (Fin (n + 1)) F ≃ₐ[F] MvPolynomial (Fin (n + 1)) F,
        (∀ P, (φ P).totalDegree = P.totalDegree) ∧
        ∃ x, (A.map φ) *ᵥ x = (fun i => φ (b i)) ∧
          ∀ j, (x j).degreeOf (Fin.last n) ≤ ((r + 1) * (d + 1)) ^ C := by
  classical
  refine ⟨2, ?_⟩
  intro F instField instInfinite r c d A b hA hb hsol
  let R := MvPolynomial (Fin (n + 1)) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let AK : Matrix (Fin r) (Fin c) K := A.map ι
  obtain ⟨R0, C0, hminorK, hrows⟩ := exists_nonzero_maximal_minor AK
  let ρ : ℕ := AK.rank
  have hrankK : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c),
      (AK.submatrix R1 C1).det = 0 := by
    intro R1 C1
    by_contra hdet
    have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hminorRank : (AK.submatrix R1 C1).rank = ρ + 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      simpa using finrank_span_eq_card hli
    have hle := Matrix.rank_submatrix_le AK R1 C1
    dsimp [ρ] at hminorRank hle
    omega
  have hιinj : Function.Injective ι := IsFractionRing.injective R K
  have hΔ : (A.submatrix R0 C0).det ≠ 0 := by
    intro hzero
    have hmat : AK.submatrix R0 C0 = (A.submatrix R0 C0).map ι := by
      ext i j
      rfl
    have hmap : (AK.submatrix R0 C0).det = ι ((A.submatrix R0 C0).det) := by
      rw [hmat]
      simpa using (RingHom.map_det ι (A.submatrix R0 C0)).symm
    rw [hzero] at hmap
    exact hminorK (by simpa [ρ] using hmap)
  have hrank : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c),
      (A.submatrix R1 C1).det = 0 := by
    intro R1 C1
    have hzeroK := hrankK R1 C1
    have hmat : AK.submatrix R1 C1 = (A.submatrix R1 C1).map ι := by
      ext i j
      rfl
    have hmap : (AK.submatrix R1 C1).det = ι ((A.submatrix R1 C1).det) := by
      rw [hmat]
      simpa using (RingHom.map_det ι (A.submatrix R1 C1)).symm
    rw [hmap] at hzeroK
    exact hιinj (by simpa using hzeroK)
  obtain ⟨x, hx⟩ := hsol
  let Δ := (A.submatrix R0 C0).det
  obtain ⟨lam, u, hu, hdeg, htotal, hsupp⟩ := exists_monic_linear_change Δ hΔ
  let φ := lastLinearChangeEquiv lam
  let Aφ : Matrix (Fin r) (Fin c) (MvPolynomial (Fin (n + 1)) F) := A.map φ
  let bφ : Fin r → MvPolynomial (Fin (n + 1)) F := fun i => φ (b i)
  let xφ : Fin c → MvPolynomial (Fin (n + 1)) F := fun j => φ (x j)
  have hφtotal : ∀ P, (φ P).totalDegree = P.totalDegree := by
    intro P
    exact lastLinearChangeEquiv_totalDegree lam P
  have hAφ : ∀ i j, (Aφ i j).totalDegree ≤ d := by
    intro i j
    change (φ (A i j)).totalDegree ≤ d
    rw [hφtotal]
    exact hA i j
  have hbφ : ∀ i, (bφ i).totalDegree ≤ d := by
    intro i
    rw [hφtotal]
    exact hb i
  have hxφ : Aφ *ᵥ xφ = bφ := by
    funext i
    have hi := congrArg φ (congrFun hx i)
    simpa [Aφ, bφ, xφ, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
  have hΔφ : (Aφ.submatrix R0 C0).det ≠ 0 := by
    have hmap : (Aφ.submatrix R0 C0).det = φ Δ := by
      have hmat : Aφ.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
        ext i j
        rfl
      rw [hmat]
      simpa [Δ] using (RingHom.map_det φ.toRingHom (A.submatrix R0 C0)).symm
    intro hz
    apply hΔ
    apply φ.injective
    rw [← hmap, hz]
    exact (map_zero φ).symm
  have hrankφ : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c),
      (Aφ.submatrix R1 C1).det = 0 := by
    intro R1 C1
    have hmap : (Aφ.submatrix R1 C1).det = φ ((A.submatrix R1 C1).det) := by
      have hmat : Aφ.submatrix R1 C1 = (A.submatrix R1 C1).map φ := by
        ext i j
        rfl
      rw [hmat]
      simpa using (RingHom.map_det φ.toRingHom (A.submatrix R1 C1)).symm
    rw [hmap, hrank R1 C1]
    exact (map_zero φ).symm
  have hmonicφ : (Aφ.submatrix R0 C0).det.degreeOf (Fin.last n) = Δ.totalDegree ∧
      ∃ c0 : F, c0 ≠ 0 ∧ ∀ μ ∈ (Aφ.submatrix R0 C0).det.support,
        μ (Fin.last n) = Δ.totalDegree →
          μ = Finsupp.single (Fin.last n) Δ.totalDegree ∧ (Aφ.submatrix R0 C0).det.coeff μ = c0 := by
    have hmap : (Aφ.submatrix R0 C0).det = φ Δ := by
      have hmat : Aφ.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
        ext i j
        rfl
      rw [hmat]
      simpa [Δ] using (RingHom.map_det φ.toRingHom (A.submatrix R0 C0)).symm
    have hφΔ : φ Δ =
        (aeval (Fin.lastCases (X (Fin.last n))
          (fun i => X i.castSucc + C (lam i) * X (Fin.last n))) Δ) := by
      rfl
    rw [hmap, hφΔ]
    exact ⟨hdeg, ⟨u, hu, hsupp⟩⟩
  let δ : ℕ := Δ.totalDegree
  have hδ : δ ≤ ρ * d := by
    dsimp [δ, Δ]
    exact totalDegree_det_le' (A.submatrix R0 C0) (fun i j => hA (R0 i) (C0 j))
  have hρ : ρ ≤ r := by
    dsimp [ρ]
    simpa using Matrix.rank_le_card_height AK
  obtain ⟨x', hx', hfree', hdeg'⟩ :=
    exists_reduced_solution Aφ hAφ bφ hbφ R0 C0 hΔφ hrankφ hmonicφ xφ hxφ
  have hbound : δ + (ρ + 1) * (d + 1) ≤ ((r + 1) * (d + 1)) ^ 2 := by
    have hρd : ρ * d ≤ r * d := Nat.mul_le_mul_right d hρ
    have hρp : (ρ + 1) * (d + 1) ≤ (r + 1) * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) (Nat.add_le_add_right hρ 1)
    have hsmall : r * d + (r + 1) * (d + 1) ≤ ((r + 1) * (d + 1)) ^ 2 := by
      nlinarith [Nat.zero_le r, Nat.zero_le d]
    calc
      δ + (ρ + 1) * (d + 1) ≤ ρ * d + (r + 1) * (d + 1) := Nat.add_le_add hδ hρp
      _ ≤ r * d + (r + 1) * (d + 1) := Nat.add_le_add_right hρd _
      _ ≤ _ := hsmall
  refine ⟨φ, hφtotal, x', hx', ?_⟩
  intro j
  exact (hdeg' j).trans hbound

/-- Coefficients of a product, indexed by the coefficient of the second factor. -/
private lemma polynomial_coeff_mul_range {R : Type*} [CommSemiring R] (p q : Polynomial R)
    (m : ℕ) :
    (p * q).coeff m = ∑ k ∈ Finset.range (m + 1), p.coeff k * q.coeff (m - k) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The same coefficient convolution, indexed by the coefficient of the right factor. -/
private lemma polynomial_coeff_mul_range_right {R : Type*} [CommSemiring R]
    (p q : Polynomial R) (m : ℕ) :
    (p * q).coeff m = ∑ k ∈ Finset.range (m + 1), p.coeff (m - k) * q.coeff k := by
  rw [mul_comm p q, polynomial_coeff_mul_range]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm]

/-- Coefficient convolution truncated to the first `N + 1` coefficients of the right factor. -/
private lemma polynomial_coeff_block {R : Type*} [CommSemiring R] {N : ℕ}
    (p q : Polynomial R) (hq : q.natDegree ≤ N) (m : ℕ) :
    (∑ k : Fin (N + 1),
      (if k.val ≤ m then p.coeff (m - k.val) else 0) * q.coeff k.val) =
      (p * q).coeff m := by
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if k ≤ m then p.coeff (m - k) else 0) * q.coeff k) (N + 1)]
  rw [polynomial_coeff_mul_range_right]
  have hcond :
      (∑ k ∈ Finset.range (m + 1), p.coeff (m - k) * q.coeff k) =
        ∑ k ∈ Finset.range (m + 1),
          (if k ≤ m then p.coeff (m - k) else 0) * q.coeff k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hkm]
  rw [hcond]
  by_cases hm : m ≤ N
  · apply (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hm)) ?_).symm
    intro k hk hkN
    have hmk : m < k := by
      have hkn : ¬ k < m + 1 := by simpa using hkN
      omega
    simp [Nat.not_le_of_gt hmk]
  · apply Finset.sum_subset
      (Finset.range_subset_range.mpr
        (Nat.succ_le_succ (Nat.le_of_lt (Nat.lt_of_not_ge hm))))
    intro k hk hkN
    have hkN' : N < k := by
      have hkn : ¬ k < N + 1 := by simpa using hkN
      omega
    have hqzero : q.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hkN')
    simp [hqzero]

/-- Coefficient convolution with the truncation condition outside the product. -/
private lemma polynomial_coeff_block_if {R : Type*} [CommSemiring R] {N : ℕ}
    (p q : Polynomial R) (hq : q.natDegree ≤ N) (m : ℕ) :
    (∑ k : Fin (N + 1),
      if k.val ≤ m then p.coeff (m - k.val) * q.coeff k.val else 0) = (p * q).coeff m := by
  rw [← polynomial_coeff_block p q hq m]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k.val ≤ m <;> simp [h]

/-- A polynomial in no variables has total degree zero. -/
private lemma totalDegree_fin_zero {F : Type*} [CommSemiring F]
    (p : MvPolynomial (Fin 0) F) : p.totalDegree = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty p]
  simp

/-- Applying a coefficient homomorphism cannot increase total degree. -/
private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

/-- `lastEquiv` translates a finite expansion in the last variable to the corresponding
univariate polynomial over the preceding variables. -/
private lemma lastEquiv_expand {F : Type*} [Field F] {n N : ℕ}
    (u : Fin (N + 1) → MvPolynomial (Fin n) F) :
    lastEquiv F n
        (∑ k : Fin (N + 1),
          MvPolynomial.rename Fin.castSucc (u k) * X (Fin.last n) ^ k.val) =
      ∑ k : Fin (N + 1), Polynomial.C (u k) * Polynomial.X ^ k.val := by
  simp only [map_sum, map_mul, lastEquiv_rename_castSucc, lastEquiv_X_last, map_pow]

/-- Total degree of a reconstruction from bounded-degree coefficients is at most the coefficient
bound plus the truncation degree. -/
private lemma totalDegree_expand_le {F : Type*} [Field F] {n N L : ℕ}
    (u : Fin (N + 1) → MvPolynomial (Fin n) F)
    (hu : ∀ k, (u k).totalDegree ≤ L) :
    (∑ k : Fin (N + 1),
      MvPolynomial.rename Fin.castSucc (u k) * X (Fin.last n) ^ k.val).totalDegree ≤ L + N := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  calc
    (MvPolynomial.rename Fin.castSucc (u k) * X (Fin.last n) ^ k.val).totalDegree
        ≤ (MvPolynomial.rename Fin.castSucc (u k)).totalDegree +
          (X (Fin.last n) ^ k.val : MvPolynomial (Fin (n + 1)) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ L + k.val := Nat.add_le_add (by
          exact (MvPolynomial.totalDegree_rename_le _ _).trans (hu k)) (by simp)
    _ ≤ L + N := Nat.add_le_add_left (Nat.le_of_lt_succ k.is_lt) _

/-- Bound the coefficient-system induction estimate by a power of the original input size. -/
private lemma hermann_induction_bound {r d C K : ℕ} (hB0 : 2 ≤ (r + 1) * (d + 1))
    (hC : 1 ≤ C) :
    (((r * (((r + 1) * (d + 1)) ^ K + d + 1) + 1) * (d + 1)) ^ C) +
        ((r + 1) * (d + 1)) ^ K ≤ ((r + 1) * (d + 1)) ^ ((K + 5) * C + 1) := by
  let B : ℕ := (r + 1) * (d + 1)
  have hr1 : 1 ≤ r + 1 := by omega
  have hd1 : 1 ≤ d + 1 := by omega
  have hB : 2 ≤ B := by simpa [B] using hB0
  have hrB : r ≤ B := by
    calc
      r ≤ r + 1 := Nat.le_succ r
      _ = (r + 1) * 1 := by simp
      _ ≤ (r + 1) * (d + 1) := Nat.mul_le_mul_left _ hd1
  have hdB : d + 1 ≤ B := by
    calc
      d + 1 = 1 * (d + 1) := by simp
      _ ≤ (r + 1) * (d + 1) := Nat.mul_le_mul_right _ hr1
  have hBsq : B + 1 ≤ B ^ 2 := by nlinarith [hB]
  have hBpow : B ≤ B ^ (K + 1) :=
    (by simpa using pow_le_pow_right' (a := B) (by omega : 1 ≤ B) (by omega : 1 ≤ K + 1))
  have hBsq' : 1 + B ≤ B ^ 2 := by simpa [Nat.add_comm] using hBsq
  have hq : B ^ K + (d + 1) ≤ B ^ (K + 2) := by
    calc
      B ^ K + (d + 1) ≤ B ^ K + B := Nat.add_le_add_left hdB _
      _ ≤ B ^ K + B ^ (K + 1) := Nat.add_le_add_left hBpow _
      _ = B ^ K * (1 + B) := by rw [pow_succ]; ring
      _ ≤ B ^ K * B ^ 2 := Nat.mul_le_mul_left _ hBsq'
      _ = B ^ (K + 2) := by rw [pow_add]
  have hR : r * (B ^ K + d + 1) ≤ B ^ (K + 3) := by
    have hq' : B ^ K + d + 1 ≤ B ^ (K + 2) := by simpa [Nat.add_assoc] using hq
    calc
      r * (B ^ K + d + 1) ≤ B * B ^ (K + 2) := Nat.mul_le_mul hrB hq'
      _ = B ^ (K + 3) := by rw [pow_succ]; ring
  have hR1 : r * (B ^ K + d + 1) + 1 ≤ B ^ (K + 4) := by
    calc
      r * (B ^ K + d + 1) + 1 ≤ B ^ (K + 3) + 1 := Nat.add_le_add_right hR _
      _ ≤ B ^ (K + 3) + B ^ (K + 3) := by
        exact Nat.add_le_add_left (Nat.one_le_pow _ B (by omega)) _
      _ = B ^ (K + 3) * 2 := by omega
      _ ≤ B ^ (K + 3) * B := Nat.mul_le_mul_left _ hB
      _ = B ^ (K + 4) := by rw [pow_succ]; ring
  have hsystem : (r * (B ^ K + d + 1) + 1) * (d + 1) ≤ B ^ (K + 5) := by
    calc
      (r * (B ^ K + d + 1) + 1) * (d + 1) ≤ B ^ (K + 4) * B := Nat.mul_le_mul hR1 hdB
      _ = B ^ (K + 5) := by rw [pow_succ]; ring
  have hpow :
      ((r * (B ^ K + d + 1) + 1) * (d + 1)) ^ C ≤ B ^ ((K + 5) * C) := by
    calc
      _ ≤ (B ^ (K + 5)) ^ C := Nat.pow_le_pow_left hsystem _
      _ = B ^ ((K + 5) * C) := by rw [← Nat.pow_mul]
  have hKC : K ≤ (K + 5) * C := by
    calc
      K ≤ K + 5 := by omega
      _ = 1 * (K + 5) := by omega
      _ ≤ C * (K + 5) := Nat.mul_le_mul_right _ hC
      _ = (K + 5) * C := Nat.mul_comm _ _
  have hN : B ^ K ≤ B ^ ((K + 5) * C) :=
    pow_le_pow_right' (a := B) (by omega : 1 ≤ B) hKC
  have hfinal : B ^ ((K + 5) * C) + B ^ ((K + 5) * C) ≤
      B ^ ((K + 5) * C) * B := by
    calc
      B ^ ((K + 5) * C) + B ^ ((K + 5) * C) = B ^ ((K + 5) * C) * 2 := by omega
      _ ≤ B ^ ((K + 5) * C) * B := Nat.mul_le_mul_left _ hB
  calc
    _ ≤ B ^ ((K + 5) * C) + B ^ ((K + 5) * C) := Nat.add_le_add hpow hN
    _ ≤ B ^ ((K + 5) * C) * B := hfinal
    _ = B ^ ((K + 5) * C + 1) := by rw [pow_succ]

/-- Matrix recording the coefficients of `A*x` up to the product bound `N + d`. -/
private noncomputable def coefficientBlockMatrix {F : Type*} [Field F] {n r c N d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin (n + 1)) F)) :
    Matrix (Fin r × Fin (N + d + 1)) (Fin c × Fin (N + 1))
      (MvPolynomial (Fin n) F) := fun ⟨i, m⟩ ⟨j, k⟩ =>
  if k.val ≤ m.val then (lastEquiv F n (A i j)).coeff (m.val - k.val) else 0

/-- Coefficients of the right-hand side in the block system. -/
private noncomputable def coefficientBlockRhs {F : Type*} [Field F] {n r N d : ℕ}
    (b : Fin r → MvPolynomial (Fin (n + 1)) F) :
    Fin r × Fin (N + d + 1) → MvPolynomial (Fin n) F :=
  fun ⟨i, m⟩ => (lastEquiv F n (b i)).coeff m.val

/-- Coefficient vector of a solution whose last-variable degree is at most `N`. -/
private noncomputable def coefficientBlockVector {F : Type*} [Field F] {n c N : ℕ}
    (x : Fin c → MvPolynomial (Fin (n + 1)) F) :
    Fin c × Fin (N + 1) → MvPolynomial (Fin n) F :=
  fun ⟨j, k⟩ => (lastEquiv F n (x j)).coeff k.val

/-- Reconstruct multivariate polynomials from the finitely many last-variable coefficients. -/
private noncomputable def reconstructCoefficientVector {F : Type*} [Field F] {n c N : ℕ}
    (y : Fin c × Fin (N + 1) → MvPolynomial (Fin n) F) : Fin c → MvPolynomial (Fin (n + 1)) F :=
  fun j => ∑ k : Fin (N + 1),
    MvPolynomial.rename Fin.castSucc (y (j, k)) * X (Fin.last n) ^ k.val

/-- Coefficientwise application of an `F`-linear functional `λ : E →ₗ[F] F` to a multivariate
polynomial over `E`. -/
noncomputable def coeffMap {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}
    (lam : E →ₗ[F] F) : MvPolynomial σ E →ₗ[F] MvPolynomial σ F where
  toFun p := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (lam : E → F) (map_zero lam) p.coeff)
  map_add' p q := by
    ext m
    simp [Finsupp.mapRange_apply, map_add]
  map_smul' c p := by
    ext m
    simp [Finsupp.mapRange_apply, map_smul]

lemma coeffMap_coeff {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}
    (lam : E →ₗ[F] F) (p : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (coeffMap lam p).coeff m = lam (p.coeff m) := by
  simp [coeffMap, Finsupp.mapRange_apply]

lemma coeffMap_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (lam : E →ₗ[F] F) (h1 : lam 1 = 1) (c : F) :
    lam (algebraMap F E c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
  simp

lemma coeffMap_map_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}
    (lam : E →ₗ[F] F) (h1 : lam 1 = 1) (p : MvPolynomial σ F) :
    coeffMap lam (MvPolynomial.map (algebraMap F E) p) = p := by
  ext m
  rw [coeffMap_coeff]
  change lam ((MvPolynomial.map (algebraMap F E) p).coeff m) = p.coeff m
  rw [MvPolynomial.coeff_map (f := (algebraMap F E : F →+* E)) p m]
  exact coeffMap_algebraMap lam h1 (p.coeff m)

lemma coeffMap_C_algebraMap_mul {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}
    (lam : E →ₗ[F] F) (h1 : lam 1 = 1) (c : F) (x : MvPolynomial σ E) :
    coeffMap lam (MvPolynomial.C (algebraMap F E c) * x) =
      MvPolynomial.C c * coeffMap lam x := by
  ext m
  rw [coeffMap_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeffMap_coeff]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma coeffMap_X_mul {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*} [DecidableEq σ]
    (lam : E →ₗ[F] F) (i : σ) (x : MvPolynomial σ E) :
    coeffMap lam (MvPolynomial.X i * x) = MvPolynomial.X i * coeffMap lam x := by
  ext m
  rw [coeffMap_coeff, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
  by_cases h : i ∈ m.support
  · simp only [h, ite_true, coeffMap_coeff]
  · simp only [h, ite_false, map_zero]

lemma coeffMap_mul_map {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*} [DecidableEq σ]
    (lam : E →ₗ[F] F) (h1 : lam 1 = 1) (a : MvPolynomial σ F) (x : MvPolynomial σ E) :
    coeffMap lam (MvPolynomial.map (algebraMap F E) a * x) = a * coeffMap lam x := by
  have key : ∀ a : MvPolynomial σ F, ∀ x : MvPolynomial σ E,
      coeffMap lam (MvPolynomial.map (algebraMap F E) a * x) = a * coeffMap lam x := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
        intro x
        rw [MvPolynomial.map_C, coeffMap_C_algebraMap_mul lam h1 c x]
    | add p q hp hq =>
        intro x
        rw [(MvPolynomial.map (algebraMap F E)).map_add p q, add_mul]
        rw [LinearMap.map_add]
        rw [hp x, hq x, add_mul]
    | mul_X p i hp =>
        intro x
        rw [(MvPolynomial.map (algebraMap F E)).map_mul p (MvPolynomial.X i), MvPolynomial.map_X,
          mul_assoc, hp (MvPolynomial.X i * x), coeffMap_X_mul lam i x, mul_assoc]
  exact key a x

lemma coeffMap_totalDegree_le {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}
    (lam : E →ₗ[F] F) (p : MvPolynomial σ E) :
    (coeffMap lam p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hpm : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [coeffMap_coeff, h0, map_zero]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hpm

/-- V6-2. Descent: if `A x = b` has a solution of degree `≤ N` over an extension `E ⊇ F`
(with `A, b` over `F`), it has one over `F` (linear algebra; `rank` over a field does not change
under extension). -/
theorem descent {F E : Type*} [Field F] [Field E] [Algebra F E] {n r c N : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (b : Fin r → MvPolynomial (Fin n) F)
    (h : ∃ x : Fin c → MvPolynomial (Fin n) E,
      (A.map (MvPolynomial.map (algebraMap F E))) *ᵥ x = (fun i => MvPolynomial.map (algebraMap F E) (b i)) ∧
        ∀ j, (x j).totalDegree ≤ N) :
    ∃ x : Fin c → MvPolynomial (Fin n) F, A *ᵥ x = b ∧ ∀ j, (x j).totalDegree ≤ N := by
  classical
  obtain ⟨x, hx, hdegx⟩ := h
  obtain ⟨lam, hlam1⟩ := Module.Projective.exists_dual_eq_one (K := F) (V := E)
    (x := (1 : E)) one_ne_zero
  let y : Fin c → MvPolynomial (Fin n) F := fun j => coeffMap lam (x j)
  refine ⟨y, ?_, ?_⟩
  · funext i
    have hrow := congrFun hx i
    have hrow' : ∑ j, MvPolynomial.map (algebraMap F E) (A i j) * x j =
        MvPolynomial.map (algebraMap F E) (b i) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hrow
    have happly := congrArg (coeffMap lam) hrow'
    rw [map_sum (coeffMap lam)] at happly
    simp_rw [coeffMap_mul_map lam hlam1 (A i _) (x _)] at happly
    rw [coeffMap_map_algebraMap lam hlam1] at happly
    simpa [Matrix.mulVec, dotProduct, y] using happly
  · intro j
    exact (coeffMap_totalDegree_le lam (x j)).trans (hdegx j)


/-- Hermann's linear-system bound with arbitrary finite row and column types. The arbitrary finite
types let the induction package coefficient equations without flattening product indices. -/
private theorem hermann_linear_finite (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type*) [Field F] (ι κ : Type) [Fintype ι] [Fintype κ] (d : ℕ)
      (A : Matrix ι κ (MvPolynomial (Fin n) F)) (b : ι → MvPolynomial (Fin n) F),
      (∀ i j, (A i j).totalDegree ≤ d) → (∀ i, (b i).totalDegree ≤ d) →
      (∃ x, A *ᵥ x = b) →
      ∃ x, A *ᵥ x = b ∧ ∀ j, (x j).totalDegree ≤ ((Fintype.card ι + 1) * (d + 1)) ^ C := by
  induction n with
  | zero =>
      refine ⟨1, by omega, ?_⟩
      intro F hF ι κ hι hκ d A b hA hb hsol
      obtain ⟨x, hx⟩ := hsol
      refine ⟨x, hx, ?_⟩
      intro j
      rw [totalDegree_fin_zero (F := F) (x j)]
      exact Nat.zero_le _
  | succ n ih =>
      obtain ⟨C, hCpos, hC⟩ := ih
      obtain ⟨K, hV6⟩ := exists_solution_degreeOf_le n
      refine ⟨(K + 5) * C + 1, by omega, ?_⟩
      intro F hF ι κ hι hκ d A b hA hb hsol
      by_cases hcard : Fintype.card ι = 0
      · letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
        refine ⟨0, ?_, ?_⟩
        · funext i
          exact isEmptyElim i
        · intro j
          simp
      · have hrpos : 1 ≤ Fintype.card ι := Nat.pos_of_ne_zero hcard
        have hB : 2 ≤ (Fintype.card ι + 1) * (d + 1) := by
          calc
            2 = 2 * 1 := by omega
            _ ≤ (Fintype.card ι + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
        obtain ⟨x₀, hx₀⟩ := hsol
        let E := FractionRing (Polynomial F)
        letI : Field E := inferInstance
        have hιinj : Function.Injective (algebraMap (Polynomial F) E) :=
          IsFractionRing.injective (Polynomial F) E
        letI : Infinite E := Infinite.of_injective (algebraMap (Polynomial F) E) hιinj
        let Aext : Matrix ι κ (MvPolynomial (Fin (n + 1)) E) :=
          A.map (fun p => MvPolynomial.map (algebraMap F E) p)
        let bext : ι → MvPolynomial (Fin (n + 1)) E :=
          fun i => MvPolynomial.map (algebraMap F E) (b i)
        let xext : κ → MvPolynomial (Fin (n + 1)) E :=
          fun j => MvPolynomial.map (algebraMap F E) (x₀ j)
        have hAext : ∀ i j, (Aext i j).totalDegree ≤ d := by
          intro i j
          exact (totalDegree_map_le (algebraMap F E) (A i j)).trans (hA i j)
        have hbext : ∀ i, (bext i).totalDegree ≤ d := by
          intro i
          exact (totalDegree_map_le (algebraMap F E) (b i)).trans (hb i)
        have hxext : Aext *ᵥ xext = bext := by
          funext i
          have hi := congrArg (MvPolynomial.map (algebraMap F E)) (congrFun hx₀ i)
          simpa [Aext, bext, xext, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
        let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
        let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
        let AFin := Matrix.reindex eι eκ Aext
        let bFin : Fin (Fintype.card ι) → MvPolynomial (Fin (n + 1)) E :=
          fun i => bext (eι.symm i)
        let xFin : Fin (Fintype.card κ) → MvPolynomial (Fin (n + 1)) E :=
          fun j => xext (eκ.symm j)
        have hAFin : ∀ i j, (AFin i j).totalDegree ≤ d := by
          intro i j
          simpa [AFin, Matrix.reindex_apply] using hAext (eι.symm i) (eκ.symm j)
        have hbFin : ∀ i, (bFin i).totalDegree ≤ d := fun i => hbext (eι.symm i)
        have hxFin : AFin *ᵥ xFin = bFin := by
          funext i
          change ∑ j, Aext (eι.symm i) (eκ.symm j) * xext (eκ.symm j) = bext (eι.symm i)
          rw [Fintype.sum_equiv eκ.symm
            (fun j : Fin (Fintype.card κ) => Aext (eι.symm i) (eκ.symm j) * xext (eκ.symm j))
            (fun j : κ => Aext (eι.symm i) j * xext j) (by intro j; rfl)]
          exact congrFun hxext (eι.symm i)
        obtain ⟨φ, hφtotal, xred, hxred, hdeg⟩ :=
          hV6 E (Fintype.card ι) (Fintype.card κ) d AFin bFin hAFin hbFin ⟨xFin, hxFin⟩
        let N : ℕ := ((Fintype.card ι + 1) * (d + 1)) ^ K
        have hdegN : ∀ j, (xred j).degreeOf (Fin.last n) ≤ N := by
          intro j
          simpa [N] using hdeg j
        let Aφ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ))
            (MvPolynomial (Fin (n + 1)) E) := AFin.map φ
        let bφ : Fin (Fintype.card ι) → MvPolynomial (Fin (n + 1)) E := fun i => φ (bFin i)
        have hAφ : ∀ i j, (Aφ i j).totalDegree ≤ d := by
          intro i j
          change (φ (AFin i j)).totalDegree ≤ d
          rw [hφtotal]
          exact hAFin i j
        have hbφ : ∀ i, (bφ i).totalDegree ≤ d := by
          intro i
          rw [hφtotal]
          exact hbFin i
        let B := coefficientBlockMatrix (N := N) (d := d) Aφ
        let rhs := coefficientBlockRhs (N := N) (d := d) bφ
        let y := coefficientBlockVector (N := N) xred
        have hBdeg : ∀ i j, (B i j).totalDegree ≤ d := by
          intro i j
          by_cases h : j.2.val ≤ i.2.val
          · simp [B, coefficientBlockMatrix, h]
            exact (totalDegree_coeff_lastEquiv_le (Aφ i.1 j.1) (i.2.val - j.2.val)).trans
              (hAφ i.1 j.1)
          · simp [B, coefficientBlockMatrix, h]
        have hrhsdeg : ∀ i, (rhs i).totalDegree ≤ d := by
          intro i
          exact (totalDegree_coeff_lastEquiv_le (bφ i.1) i.2.val).trans (hbφ i.1)
        have hxdegPoly : ∀ j, (lastEquiv E n (xred j)).natDegree ≤ N := by
          intro j
          rw [degreeOf_lastEquiv]
          exact hdegN j
        have hBsol : B *ᵥ y = rhs := by
          funext ⟨i, m⟩
          have hpoly :
              (∑ j, lastEquiv E n (Aφ i j) * lastEquiv E n (xred j)) =
                lastEquiv E n (bφ i) := by
            simpa [Aφ, bφ, Matrix.mulVec, dotProduct, map_sum, map_mul] using
              congrArg (lastEquiv E n) (congrFun hxred i)
          have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin n) E) => p.coeff m.val) hpoly
          rw [Polynomial.finsetSum_coeff] at hc
          simp_rw [← polynomial_coeff_block _ _ (hxdegPoly _) m.val] at hc
          simpa [B, rhs, y, coefficientBlockMatrix, coefficientBlockRhs, coefficientBlockVector,
            Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using hc
        let Row := Fin (Fintype.card ι) × Fin (N + d + 1)
        let Col := Fin (Fintype.card κ) × Fin (N + 1)
        obtain ⟨y', hy', hydeg⟩ :=
          hC (F := E) (ι := Row) (κ := Col) d B rhs hBdeg hrhsdeg ⟨y, hBsol⟩
        let xnew : Fin (Fintype.card κ) → MvPolynomial (Fin (n + 1)) E :=
          reconstructCoefficientVector y'
        have hnatnew : ∀ j, (lastEquiv E n (xnew j)).natDegree ≤ N := by
          intro j
          change (lastEquiv E n
            (∑ k : Fin (N + 1), MvPolynomial.rename Fin.castSucc (y' (j, k)) *
              X (Fin.last n) ^ k.val)).natDegree ≤ N
          rw [lastEquiv_expand (fun k : Fin (N + 1) => y' (j, k))]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro k hk
          calc
            (Polynomial.C (y' (j, k)) * Polynomial.X ^ k.val).natDegree
                ≤ (Polynomial.C (y' (j, k))).natDegree + (Polynomial.X ^ k.val).natDegree :=
                  Polynomial.natDegree_mul_le
            _ ≤ k.val := by simp
            _ ≤ N := Nat.le_of_lt_succ k.is_lt
        have hcoeffnew : ∀ j (k : Fin (N + 1)),
            (lastEquiv E n (xnew j)).coeff k.val = y' (j, k) := by
          intro j k
          change (lastEquiv E n
            (∑ l : Fin (N + 1), MvPolynomial.rename Fin.castSucc (y' (j, l)) *
              X (Fin.last n) ^ l.val)).coeff k.val = _
          rw [lastEquiv_expand (fun l : Fin (N + 1) => y' (j, l))]
          rw [Polynomial.finsetSum_coeff]
          simp [Polynomial.coeff_C_mul_X_pow]
          change (∑ l : Fin (N + 1), if k.val = l.val then y' (j, l) else 0) = y' (j, k)
          calc
            (∑ l : Fin (N + 1), if k.val = l.val then y' (j, l) else 0) =
                ∑ l : Fin (N + 1), if k = l then y' (j, l) else 0 := by
              apply Finset.sum_congr rfl
              intro l hl
              by_cases h : k = l
              · subst l
                simp
              · have hval : k.val ≠ l.val := by
                  intro heq
                  exact h (Fin.ext heq)
                simp [h, hval]
            _ = y' (j, k) := by simp
        have hxnew : Aφ *ᵥ xnew = bφ := by
          funext i
          apply (lastEquiv E n).injective
          have hmap : lastEquiv E n ((Aφ *ᵥ xnew) i) =
              ∑ j, lastEquiv E n (Aφ i j) * lastEquiv E n (xnew j) := by
            simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
          rw [hmap]
          apply Polynomial.ext
          intro m
          by_cases hm : m < N + d + 1
          · let mf : Fin (N + d + 1) := ⟨m, hm⟩
            have hrow := congrFun hy' (i, mf)
            simp only [Matrix.mulVec, dotProduct, coefficientBlockRhs] at hrow
            rw [Fintype.sum_prod_type] at hrow
            simp_rw [B, coefficientBlockMatrix] at hrow
            simp_rw [← hcoeffnew] at hrow
            simp [mf] at hrow
            simp_rw [polynomial_coeff_block_if
              (lastEquiv E n (Aφ i _)) (lastEquiv E n (xnew _)) (hnatnew _) m] at hrow
            rw [← Polynomial.finsetSum_coeff] at hrow
            simpa [rhs, coefficientBlockRhs] using hrow
          · have hm' : N + d < m := by omega
            have hsumdeg :
                (∑ j, lastEquiv E n (Aφ i j) * lastEquiv E n (xnew j)).natDegree ≤ d + N := by
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro j hj
              calc
                (lastEquiv E n (Aφ i j) * lastEquiv E n (xnew j)).natDegree ≤
                    (lastEquiv E n (Aφ i j)).natDegree +
                      (lastEquiv E n (xnew j)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ d + N := Nat.add_le_add
                  ((natDegree_lastEquiv_le (Aφ i j)).trans (hAφ i j)) (hnatnew j)
            have hbdegPoly : (lastEquiv E n (bφ i)).natDegree ≤ d :=
              (natDegree_lastEquiv_le (bφ i)).trans (hbφ i)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hsumdeg (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hbdegPoly (by omega))]
        let L : ℕ :=
          ((Fintype.card ι * (N + d + 1) + 1) * (d + 1)) ^ C
        have hydeg' : ∀ j k, (y' (j, k)).totalDegree ≤ L := by
          intro j k
          simpa [L, Row, Fintype.card_prod] using hydeg (j, k)
        have hdegnew : ∀ j, (xnew j).totalDegree ≤ L + N := by
          intro j
          change (∑ k : Fin (N + 1),
            MvPolynomial.rename Fin.castSucc (y' (j, k)) * X (Fin.last n) ^ k.val).totalDegree ≤ _
          exact totalDegree_expand_le (fun k : Fin (N + 1) => y' (j, k)) (hydeg' j)
        have hbound : L + N ≤
            ((Fintype.card ι + 1) * (d + 1)) ^ ((K + 5) * C + 1) := by
          simpa [L, N] using
            (hermann_induction_bound (r := Fintype.card ι) (d := d) (C := C) (K := K) hB hCpos)
        have hφsymtotal : ∀ P, (φ.symm P).totalDegree = P.totalDegree := by
          intro P
          have h := hφtotal (φ.symm P)
          simpa using h.symm
        let xorigE : Fin (Fintype.card κ) → MvPolynomial (Fin (n + 1)) E :=
          fun j => φ.symm (xnew j)
        have hxorigE : AFin *ᵥ xorigE = bFin := by
          funext i
          have hi := congrArg φ.symm (congrFun hxnew i)
          simpa [AFin, Aφ, bφ, xorigE, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
        have hdegorigE : ∀ j, (xorigE j).totalDegree ≤
            ((Fintype.card ι + 1) * (d + 1)) ^ ((K + 5) * C + 1) := by
          intro j
          rw [hφsymtotal]
          exact (hdegnew j).trans hbound
        let AFinF : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ))
            (MvPolynomial (Fin (n + 1)) F) := Matrix.reindex eι eκ A
        let bFinF : Fin (Fintype.card ι) → MvPolynomial (Fin (n + 1)) F :=
          fun i => b (eι.symm i)
        have hmat : AFinF.map (fun p => MvPolynomial.map (algebraMap F E) p) = AFin := by
          ext i j
          rfl
        have hbmat : (fun i => MvPolynomial.map (algebraMap F E) (bFinF i)) = bFin := by
          funext i
          rfl
        have hdescSol :
            (AFinF.map (fun p => MvPolynomial.map (algebraMap F E) p)) *ᵥ xorigE =
              (fun i => MvPolynomial.map (algebraMap F E) (bFinF i)) := by
          rw [hmat, hbmat]
          exact hxorigE
        obtain ⟨xF, hxF, hdegF⟩ :=
          descent AFinF bFinF ⟨xorigE, hdescSol, hdegorigE⟩
        let xfinal : κ → MvPolynomial (Fin (n + 1)) F := fun j => xF (eκ j)
        have hxfinal : A *ᵥ xfinal = b := by
          funext i
          change ∑ j : κ, A i j * xF (eκ j) = b i
          calc
            (∑ j : κ, A i j * xF (eκ j)) =
                ∑ j : Fin (Fintype.card κ), A i (eκ.symm j) * xF j := by
              apply Fintype.sum_equiv eκ
              intro j
              simp [Equiv.symm_apply_apply]
            _ = b i := by
              simpa [AFinF, bFinF, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
                Equiv.symm_apply_apply] using congrFun hxF (eι i)
        refine ⟨xfinal, hxfinal, ?_⟩
        intro j
        simpa [xfinal] using hdegF (eκ j)

/-- V6-3c. Hermann's bound for linear systems: for each `n` there is `C` such that every
solvable system `A x = b` over `F[x_1..x_n]` with entries of degree `≤ d` has a solution of
degree `≤ ((r+1)(d+1))^C` (`r` = number of equations), over any field `F`. -/
theorem hermann_linear.{u} (n : ℕ) :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (r c d : ℕ)
      (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (b : Fin r → MvPolynomial (Fin n) F),
      (∀ i j, (A i j).totalDegree ≤ d) → (∀ i, (b i).totalDegree ≤ d) → (∃ x, A *ᵥ x = b) →
      ∃ x, A *ᵥ x = b ∧ ∀ j, (x j).totalDegree ≤ ((r + 1) * (d + 1)) ^ C := by
  obtain ⟨C, hCpos, hC⟩ := hermann_linear_finite n
  refine ⟨C, ?_⟩
  intro F hF r c d A b hA hb hsol
  simpa using hC F (Fin r) (Fin c) d A b hA hb hsol

/-- V6-1. Rabinowitsch: if `1 = ∑ a_i f_i + a (1 - Y g)` in `F[x, Y]` with `deg a_i, deg a ≤ B`,
then `g^e = ∑ h_i f_i` in `F[x]` with `e ≤ B` (`e ≥ 1`) and `deg h_i ≤ B (1 + deg g)`. -/
theorem rabinowitsch {F : Type*} [Field F] {n s B : ℕ} (f : Fin s → MvPolynomial (Fin n) F)
    (g : MvPolynomial (Fin n) F) (a : Fin s → MvPolynomial (Fin (n + 1)) F)
    (a₀ : MvPolynomial (Fin (n + 1)) F) (ha : ∀ i, (a i).totalDegree ≤ B) (ha₀ : a₀.totalDegree ≤ B)
    (hcert : (1 : MvPolynomial (Fin (n + 1)) F) =
      ∑ i, a i * rename Fin.castSucc (f i) + a₀ * (1 - X (Fin.last n) * rename Fin.castSucc g)) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ B + 1 ∧ ∃ h : Fin s → MvPolynomial (Fin n) F,
      (∀ i, (h i).totalDegree ≤ (B + 1) * (1 + g.totalDegree)) ∧ g ^ e = ∑ i, h i * f i := by
  let A : Fin s → Polynomial (MvPolynomial (Fin n) F) := fun i => lastEquiv F n (a i)
  let A₀ : Polynomial (MvPolynomial (Fin n) F) := lastEquiv F n a₀
  have hcert' : (1 : Polynomial (MvPolynomial (Fin n) F)) =
      ∑ i, A i * Polynomial.C (f i) +
        A₀ * (1 - Polynomial.X * Polynomial.C g) := by
    have h := congrArg (lastEquiv F n) hcert
    simpa [A, A₀, map_sum, map_add, map_mul, map_sub, map_one,
      lastEquiv_rename_castSucc, lastEquiv_X_last] using h
  have hdegAi : ∀ i, (A i).natDegree ≤ B := fun i =>
    (natDegree_lastEquiv_le (a i)).trans (ha i)
  have hdegA0 : A₀.natDegree ≤ B :=
    (natDegree_lastEquiv_le a₀).trans ha₀
  have hcoeffDeg : ∀ i k, ((A i).coeff k).totalDegree ≤ B := fun i k =>
    (totalDegree_coeff_lastEquiv_le (a i) k).trans (ha i)
  have hcoeffZero : ∀ i {m : ℕ}, B < m → (A i).coeff m = 0 := by
    intro i m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegAi i) hm)
  have hA0zero : ∀ {m : ℕ}, B < m → A₀.coeff m = 0 := by
    intro m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegA0 hm)
  let inner : ℕ → MvPolynomial (Fin n) F := fun m => ∑ i, (A i).coeff m * f i
  have hcoeff : ∀ m : ℕ, inner m + A₀.coeff m =
      (if m = 0 then (1 : MvPolynomial (Fin n) F) else g * A₀.coeff (m - 1)) := by
    intro m
    have hcm := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) => p.coeff m) hcert'
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
      coeff_mul_one_sub_X_C] at hcm
    simp_rw [Polynomial.coeff_mul_C] at hcm
    change (if m = 0 then (1 : MvPolynomial (Fin n) F) else 0) =
      inner m + (A₀.coeff m - (if m = 0 then 0 else A₀.coeff (m - 1) * g)) at hcm
    cases m with
    | zero =>
      simp only [if_true, Nat.sub_zero] at hcm ⊢
      rw [sub_zero] at hcm
      exact hcm.symm
    | succ m =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] at hcm ⊢
      have h' : inner (m + 1) + A₀.coeff (m + 1) = A₀.coeff m * g := by
        rw [← sub_eq_zero]
        rw [show inner (m + 1) + A₀.coeff (m + 1) - A₀.coeff m * g =
          inner (m + 1) + (A₀.coeff (m + 1) - A₀.coeff m * g) by ring]
        exact hcm.symm
      rw [h']
      ring
  have hweight : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), g ^ (N - k) * inner k) = g ^ N - A₀.coeff N := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        pow_zero, one_mul]
      have h0 := hcoeff 0
      simp only [if_true, Nat.sub_zero] at h0
      exact eq_sub_of_add_eq h0
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hsum : (∑ k ∈ Finset.range (N + 1), g ^ (N + 1 - k) * inner k) =
          g * ∑ k ∈ Finset.range (N + 1), g ^ (N - k) * inner k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show N + 1 - k = (N - k) + 1 by omega, pow_succ']
        ring
      rw [hsum, ih]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hstep := hcoeff (N + 1)
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] at hstep
      have hinner : inner (N + 1) = g * A₀.coeff N - A₀.coeff (N + 1) :=
        eq_sub_of_add_eq hstep
      rw [hinner]
      ring
  let H : Fin s → MvPolynomial (Fin n) F := fun i =>
    ∑ k ∈ Finset.range (B + 1), (A i).coeff k * g ^ (B + 1 - k)
  refine ⟨B + 1, by omega, le_rfl, H, ?_, ?_⟩
  · intro i
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro k hk
    have hpow : (g ^ (B + 1 - k)).totalDegree ≤ (B + 1 - k) * g.totalDegree :=
      MvPolynomial.totalDegree_pow g _
    have hmul := MvPolynomial.totalDegree_mul ((A i).coeff k) (g ^ (B + 1 - k))
    have hle : (B + 1 - k) * g.totalDegree ≤ (B + 1) * g.totalDegree :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    calc ((A i).coeff k * g ^ (B + 1 - k)).totalDegree
        ≤ ((A i).coeff k).totalDegree + (g ^ (B + 1 - k)).totalDegree := hmul
      _ ≤ B + (B + 1) * g.totalDegree := Nat.add_le_add (hcoeffDeg i k) (hpow.trans hle)
      _ ≤ (B + 1) + (B + 1) * g.totalDegree :=
          Nat.add_le_add_right (Nat.le_succ B) _
      _ = (B + 1) * (1 + g.totalDegree) := by ring
  · have hw := hweight (B + 1)
    have hlast : inner (B + 1) = 0 := by
      simp only [inner]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hcoeffZero i (by omega), zero_mul]
    rw [Finset.sum_range_succ, hlast, mul_zero, add_zero, hA0zero (by omega), sub_zero] at hw
    rw [← hw]
    calc ∑ k ∈ Finset.range (B + 1), g ^ (B + 1 - k) * inner k
        = ∑ k ∈ Finset.range (B + 1),
            ∑ i, ((A i).coeff k * g ^ (B + 1 - k)) * f i := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [inner]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = ∑ i, ∑ k ∈ Finset.range (B + 1),
            ((A i).coeff k * g ^ (B + 1 - k)) * f i := Finset.sum_comm
      _ = ∑ i, (∑ k ∈ Finset.range (B + 1), (A i).coeff k * g ^ (B + 1 - k)) * f i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
      _ = ∑ i, H i * f i := rfl

end DenisAxSchanuel.Var
