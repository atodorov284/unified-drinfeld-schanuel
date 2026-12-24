module

public import UnifiedDrinfeldSchanuel.Consequences.Counting
public import UnifiedDrinfeldSchanuel.Denis.Assembly
public import UnifiedDrinfeldSchanuel.Consequences.HyperDerivExistence

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase E: Carlitz periods (`cor:periods`), from `denis_schanuel_proof`

Preprint §`sec:consequences`, "Carlitz periods". Parent: `denis_schanuel_proof`
(`Denis/Assembly.lean`, the proof of the frozen `denis_schanuel`). Hypothesis-free apart from the
hyperderivative extension `D` (StatementE, item 1).

Split (exact statements below):
* PE-P1 (S) `carlitz_period_transcendental_assembly` (proved here from `denis_schanuel_proof`).
* PE-P2 (S) `carlitz_period_ec_one_assembly` (proved here, from PE-P1 and PE-C1).
* PE-P3 (S) `linearIndependent_cons_period`: `ϖ, α_1, …, α_n` linearly independent.
* PE-P4 (M) `hyperDeriv_period_hasSum`: termwise application of `D` to `e_C(ϖ) = 0`.
* PE-P5 (M) `hyperExp_period_mem`: `e_C^{[a]}(ϖ) + ϖ^{(a)} ∈ k[ϖ^{(1)}, …, ϖ^{(a-1)}]`.
* PE-P6 (M) `carlitz_periods_pos`: the case `l_0 ≥ 1`, from PE-P3, PE-P5, PE-C1 (algIndep card form).
* `carlitz_periods_assembly`, `carlitz_period_hyperderivs_assembly`: assemblies.
* PE-P7 (L, optional, non-vacuity) `exists_hyperDeriv_kinfLambda` (StatementE) via PE-P7a/b/c.
-/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- **PE-P1.** A nonzero period is transcendental (from `denis_schanuel_proof`, `n = 1`, `l = 1`:
the independent element is not `e_C(ϖ) = 0`, so it is `ϖ`). -/
theorem carlitz_period_transcendental_assembly (ϖ : K) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) : Transcendental (RatFunc Fq) ϖ := by
  classical
  have hu : LinearIndependent (RatFunc Fq) (fun _ : Fin 1 => ϖ) :=
    linearIndependent_unique_iff.2 hϖ0
  obtain ⟨s, hs, hind⟩ := denis_schanuel_proof (Fq := Fq) 1 (fun _ => ϖ) hu (fun _ => 1)
  have hs1 : s.card = 1 := by simpa using hs
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs1
  have ht := hind.transcendental ⟨j, Finset.mem_singleton_self j⟩
  rcases j with i | ⟨i, a⟩
  · exact ht
  · have ha : a.1 = 0 := by have := a.2; omega
    simp only [ha, hper] at ht
    exact absurd (isAlgebraic_zero) ht

/-- **PE-P3 (S).** If `ϖ` is transcendental and `α_1, …, α_n` are algebraic and linearly
independent over `k`, then `ϖ, α_1, …, α_n` are linearly independent over `k`. Route:
`linearIndependent_fin_cons`; a relation `ϖ = ∑ c_i α_i` would make `ϖ` algebraic. -/
theorem linearIndependent_cons_period (ϖ : K) (hϖ : Transcendental (RatFunc Fq) ϖ) {n : ℕ}
    (α : Fin n → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (RatFunc Fq) α) :
    LinearIndependent (RatFunc Fq) (Fin.cons ϖ α : Fin (n + 1) → K) := by
  rw [linearIndependent_finCons]
  refine ⟨hα, fun hmem => hϖ ?_⟩
  have hle : Submodule.span (RatFunc Fq) (Set.range α) ≤
      Subalgebra.toSubmodule (integralClosure (RatFunc Fq) K) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hα_alg i).isIntegral
  exact (hle hmem : IsIntegral (RatFunc Fq) ϖ).isAlgebraic

/-- **PE-P2.** `ϖ` and `e_C(1)` are algebraically independent (`denis_schanuel_proof` with
`u = (ϖ, 1)`, `l = (1, 1)`, and PE-C1). -/
theorem carlitz_period_ec_one_assembly (ϖ : K) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    AlgebraicIndependent (RatFunc Fq) ![ϖ, carlitzHyperExp (Fq := Fq) 0 1] := by
  classical
  have htr := carlitz_period_transcendental_assembly (Fq := Fq) ϖ hϖ0 hper
  have hu : LinearIndependent (RatFunc Fq) ![ϖ, (1 : K)] := by
    have h1 : LinearIndependent (RatFunc Fq) ![(1 : K)] :=
      linearIndependent_unique_iff.2 (by simp)
    have := linearIndependent_cons_period (Fq := Fq) ϖ htr ![(1 : K)]
      (fun _ => by simpa using (isAlgebraic_one : IsAlgebraic (RatFunc Fq) (1 : K))) h1
    convert this using 1
    funext i; fin_cases i <;> rfl
  obtain ⟨s, hs, hind⟩ := denis_schanuel_proof (Fq := Fq) 2 ![ϖ, 1] hu (fun _ => 1)
  let y : Fin 2 ⊕ (Σ i : Fin 2, Fin ((fun _ : Fin 2 => 1) i)) → K := fun j => match j with
    | Sum.inl i => ![ϖ, 1] i
    | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (![ϖ, 1] i)
  have hind' : AlgebraicIndependent (RatFunc Fq) (fun j : s => y j.1) := by
    convert hind using 2 with j
    rcases j with ⟨i | ⟨i, a⟩, _⟩ <;> rfl
  refine algIndep_of_isAlgebraic_card (ι := Fin 2) y s hind'
    ![ϖ, carlitzHyperExp (Fq := Fq) 0 1] (by rw [hs]; simp) ?_
  intro j _
  set E := IntermediateField.adjoin (RatFunc Fq) (Set.range ![ϖ, carlitzHyperExp (Fq := Fq) 0 1])
  have halg : ∀ y : K, y ∈ E → IsAlgebraic E y := fun y hy => isAlgebraic_algebraMap (⟨y, hy⟩ : E)
  have h0 : ϖ ∈ E := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have h1 : carlitzHyperExp (Fq := Fq) 0 1 ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  apply halg
  rcases j with i | ⟨i, a⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · exact h0
    · have : i' = 0 := Subsingleton.elim _ _
      subst this
      exact E.one_mem
  · have ha : a.1 = 0 := by have := a.2; simp only at this; omega
    show carlitzHyperExp (Fq := Fq) a.1 (![ϖ, 1] i) ∈ E
    rw [ha]
    refine Fin.cases ?_ (fun i' => ?_) i
    · show carlitzHyperExp (Fq := Fq) 0 ϖ ∈ E
      rw [hper]; exact E.zero_mem
    · have : i' = 0 := Subsingleton.elim _ _
      subst this
      exact h1

omit [Fintype Fq] [CinfField Fq K] in
/-- Helper for PE-P4: a bounded additive map `A → K` carries a family of elements of `A` that
sums to `0` in `K` to a family summing to `0`. -/
theorem periods_hasSum_of_bounded {A : Subalgebra (RatFunc Fq) K} (L : A →+ K) (M : ℝ)
    (hL : ∀ f : A, ‖L f‖ ≤ M * ‖(f : K)‖) (t : ℕ → A) (ht : HasSum (fun m => (t m : K)) 0) :
    HasSum (fun m => L (t m)) 0 := by
  unfold HasSum at *
  have h2 : Filter.Tendsto (fun s : Finset ℕ => M * ‖∑ m ∈ s, (t m : K)‖) Filter.atTop
      (nhds 0) := by
    simpa using (ht.norm).const_mul M
  refine squeeze_zero_norm (fun s => ?_) h2
  rw [← map_sum]
  have hc : ((∑ m ∈ s, t m : A) : K) = ∑ m ∈ s, (t m : K) := map_sum A.val _ _
  have := hL (∑ m ∈ s, t m)
  rwa [hc] at this

/-- Helper for PE-P4/PE-P5: the series of `carlitzHyperExp a u` is summable (same proof as
`carlitzHyperExp_summable` in `Denis/Supporting.lean`, which is not imported here). -/
theorem periods_summable (a : ℕ) (u : K) :
    Summable (fun m => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 a m) * u ^ m) := by
  classical
  have hq : 2 ≤ Fintype.card Fq ^ 1 := by
    rw [pow_one]; exact Fintype.one_lt_card
  have hinj : Function.Injective (fun M : ℕ => (Fintype.card Fq ^ 1) ^ M) :=
    fun x y h => Nat.pow_right_injective hq h
  refine (hinj.summable_iff ?_).mp
    (d9e_summable_expRank_powers (Fq := Fq) (K := K) 1 Nat.one_pos a u)
  intro m hm
  have hnot : ¬ ∃ M : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ M := by
    rintro ⟨M, rfl⟩
    exact hm ⟨M, rfl⟩
  rw [CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 a m hnot, map_zero, zero_mul]

/-- **PE-P4 (M).** Applying the coefficient `a` of a bounded hyperderivative extension termwise
to `e_C(ϖ) = ∑_m (1/D)_m ϖ^m = 0` (`(1/D)_m = expRankCoeff 1 0 m`): the coefficients of `w^a` of
`D((1/D)_m ϖ^m)` sum to `0`. Route: the partial sums lie in `A` and tend to `e_C(ϖ) = 0` in `K`
(summability of `carlitzHyperExp`, e.g. `Denis/Basic`), and `f ↦ (D f)_a` is additive and
bounded on `A` (`hD a`), hence continuous for the subspace norm. -/
theorem hyperDeriv_period_hasSum {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) (a : ℕ) :
    HasSum (fun m : ℕ => PowerSeries.coeff a (D.toHom
      ⟨algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * ϖ ^ m,
        A.mul_mem (A.algebraMap_mem _) (A.pow_mem hϖA m)⟩)) 0 := by
  obtain ⟨M, hM⟩ := hD a
  have ht := (periods_summable (Fq := Fq) (K := K) 0 ϖ).hasSum
  rw [show (∑' m, algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * ϖ ^ m) = 0 from hper] at ht
  exact periods_hasSum_of_bounded
    ((PowerSeries.coeff a).toAddMonoidHom.comp D.toHom.toAddMonoidHom) M hM _ ht

omit [CinfField Fq K] in
/-- Helper for PE-P5: `(x + y)^{q^j} = x^{q^j} + y^{q^j}` in `K⟦w⟧` (characteristic `p`). -/
theorem periods_add_pow_qRank_pow (x y : PowerSeries K) (j : ℕ) :
    (x + y) ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) =
      x ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) +
        y ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' Fq
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective ((PowerSeries.C (R := K)).comp
      ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) :=
    PowerSeries.C_injective.comp
      ((algebraMap (RatFunc Fq) K).injective.comp (algebraMap Fq (RatFunc Fq)).injective)
  have : CharP (PowerSeries K) p := charP_of_injective_ringHom hinj p
  have hq : CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j = p ^ ((n : ℕ) * j) := by
    rw [CarlitzAxSchanuelB.qRank, pow_one, hcard, ← pow_mul]
  rw [hq]
  exact add_pow_char_pow x y p _

omit [Fintype Fq] [CinfField Fq K] in
/-- Helper for PE-P5: coefficients up to `N` in a subalgebra are stable under products. -/
theorem periods_coeff_mul_mem {S : Subalgebra (RatFunc Fq) K} (N : ℕ) {f g : PowerSeries K}
    (hf : ∀ n ≤ N, PowerSeries.coeff n f ∈ S) (hg : ∀ n ≤ N, PowerSeries.coeff n g ∈ S) :
    ∀ n ≤ N, PowerSeries.coeff n (f * g) ∈ S := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine S.sum_mem (fun x hx => S.mul_mem (hf _ ?_) (hg _ ?_))
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega

omit [Fintype Fq] [CinfField Fq K] in
/-- Helper for PE-P5: coefficients up to `N` in a subalgebra are stable under powers. -/
theorem periods_coeff_pow_mem {S : Subalgebra (RatFunc Fq) K} (N : ℕ) {f : PowerSeries K}
    (hf : ∀ n ≤ N, PowerSeries.coeff n f ∈ S) (k : ℕ) :
    ∀ n ≤ N, PowerSeries.coeff n (f ^ k) ∈ S := by
  induction k with
  | zero =>
    intro n _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact periods_coeff_mul_mem N ih hf

/-- **PE-P5 (M).** For `a ≥ 1`, `e_C^{[a]}(ϖ) + ϖ^{(a)}` is a polynomial over `k` in
`ϖ^{(1)}, …, ϖ^{(a-1)}` (preprint: "the coefficient of `w^a` equals `ϖ^{(a)}` plus a polynomial over
`k` in `ϖ^{(1)},…,ϖ^{(a-1)}` ... Hence `e_C^{[a]}(ϖ) = -ϖ^{(a)}` plus such a polynomial").
Route: PE-P4; `D(c ϖ^{q^j}) = D(c) · D(ϖ)^{q^j}` with `D(ϖ) = ϖ + Z_+`, `Z_+ ∈ w K⟦w⟧`
(`constantCoeff_toHom`) and `(ϖ + Z_+)^{q^j} = ϖ^{q^j} + Z_+^{q^j}` (char `p`); the coefficients of
`D(c)` are `∂^{[b]}c` (`coeff_algebraMap`), so the `ϖ^{q^j}`-terms sum to `e_C^{[a]}(ϖ)`
(`expRankCoeff 1 a`, summable); `Z_+^{q^j}` has `w`-adic order `≥ q^j`, so only `q^j ≤ a`
contribute, `j = 0` gives `ϖ^{(a)}` and `j ≥ 1` gives products of `ϖ^{(b)}`, `1 ≤ b ≤ a/q^j < a`. -/
theorem hyperExp_period_mem {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0)
    (a : ℕ) (ha : 1 ≤ a) :
    carlitzHyperExp (Fq := Fq) a ϖ + PowerSeries.coeff a (D.toHom ⟨ϖ, hϖA⟩) ∈
      Algebra.adjoin (RatFunc Fq)
        {y | ∃ b, 1 ≤ b ∧ b < a ∧ y = PowerSeries.coeff b (D.toHom ⟨ϖ, hϖA⟩)} := by
  classical
  set d := D.toHom ⟨ϖ, hϖA⟩ with hd
  set S := Algebra.adjoin (RatFunc Fq)
    {y | ∃ b, 1 ≤ b ∧ b < a ∧ y = PowerSeries.coeff b d} with hS
  have hZ0 : PowerSeries.constantCoeff (d - PowerSeries.C ϖ) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, hd, D.constantCoeff_toHom]; exact sub_self _
  obtain ⟨Z', hZ'⟩ := PowerSeries.X_dvd_iff.2 hZ0
  have hdZ : d = PowerSeries.C ϖ + PowerSeries.X * Z' := by rw [← hZ']; ring
  have hZ'coeff : ∀ n, PowerSeries.coeff n Z' = PowerSeries.coeff (n + 1) d := by
    intro n
    rw [hdZ, map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul]
  let t : ℕ → A := fun m =>
    ⟨algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * ϖ ^ m,
      A.mul_mem (A.algebraMap_mem _) (A.pow_mem hϖA m)⟩
  let g : ℕ → K := fun m => PowerSeries.coeff a (D.toHom (t m))
  let e : ℕ → K := fun m =>
    algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 a m) * ϖ ^ m
  -- the key computation at `m = q^j`
  have hkey : ∀ j : ℕ, g (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) -
      e (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) =
      PowerSeries.coeff a (D.toHom (algebraMap (RatFunc Fq) A
        (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 j)⁻¹) *
        (PowerSeries.X * Z') ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j)) := by
    intro j
    set m := CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j
    have h0 : CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m =
        (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 j)⁻¹ := by
      rw [CarlitzAxSchanuelB.expRankCoeff_eq_of_pow 1 Nat.one_pos,
        CarlitzAxSchanuelB.hasseDerivRat_zero]
    have hta : t m = algebraMap (RatFunc Fq) A (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 j)⁻¹ *
        (⟨ϖ, hϖA⟩ : A) ^ m := by
      apply Subtype.ext
      simp [t, h0]
    show PowerSeries.coeff a (D.toHom (t m)) - e m = _
    rw [hta, map_mul, map_pow, ← hd, hdZ, periods_add_pow_qRank_pow, mul_add, map_add,
      ← map_pow, PowerSeries.coeff_mul_C, D.coeff_algebraMap]
    simp only [e, m, CarlitzAxSchanuelB.expRankCoeff_eq_of_pow 1 Nat.one_pos]
    ring
  have hq2 : 2 ≤ CarlitzAxSchanuelB.qRank (Fq := Fq) 1 := by
    rw [CarlitzAxSchanuelB.qRank, pow_one]; exact Fintype.one_lt_card
  let r : ℕ → K := fun m => g m - e m - (if m = 1 then PowerSeries.coeff a d else 0)
  have hnp : ∀ m, (¬ ∃ j, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) → r m = 0 := by
    intro m hm
    have h1 : m ≠ 1 := by rintro rfl; exact hm ⟨0, by simp⟩
    have ht0 : t m = 0 := by
      apply Subtype.ext
      simp [t, CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 0 m hm]
    simp only [r, g, e, ht0, map_zero, if_neg h1,
      CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 a m hm, zero_mul, sub_zero]
  have hcoeffX : ∀ j : ℕ, g (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) -
      e (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) =
      if CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j ≤ a then
        PowerSeries.coeff (a - CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j)
          (D.toHom (algebraMap (RatFunc Fq) A (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 j)⁻¹) *
            Z' ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j)) else 0 := by
    intro j
    rw [hkey, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul']
  have hr_zero : ∀ m, a < m → r m = 0 := by
    intro m hm
    by_cases hp : ∃ j, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j
    · obtain ⟨j, rfl⟩ := hp
      have h1 : CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j ≠ 1 := by omega
      simp only [r, if_neg h1]
      rw [hcoeffX, if_neg (by omega), sub_zero]
    · exact hnp m hp
  have hr_mem : ∀ m, r m ∈ S := by
    intro m
    by_cases hp : ∃ j, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j
    · obtain ⟨j, rfl⟩ := hp
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        have hD0 : CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 0 = 1 := by
          simp [CarlitzAxSchanuelB.DrankRat, CarlitzAxSchanuelB.Drank]
        have h := hkey 0
        simp only [pow_zero, pow_one, hD0, inv_one, map_one, one_mul] at h
        have hX : PowerSeries.coeff a (PowerSeries.X * Z') = PowerSeries.coeff a d := by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          rw [PowerSeries.coeff_succ_X_mul, hZ'coeff]
        have : r 1 = 0 := by
          simp only [r, if_pos rfl]
          rw [h, hX]; simp
        simp only [pow_zero]
        rw [this]; exact S.zero_mem
      · have hm2 : 2 ≤ CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j :=
          le_trans hq2 (Nat.le_self_pow (by omega) _)
        have h1 : CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j ≠ 1 := by omega
        simp only [r, if_neg h1, sub_zero]
        rw [hcoeffX]
        split_ifs with hle
        · refine periods_coeff_mul_mem (a - CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ j) ?_ ?_ _
            le_rfl
          · intro n _
            rw [D.coeff_algebraMap]
            exact S.algebraMap_mem _
          · refine periods_coeff_pow_mem _ ?_ _
            intro n hn
            rw [hZ'coeff]
            exact Algebra.subset_adjoin ⟨n + 1, by omega, by omega, rfl⟩
        · exact S.zero_mem
    · rw [hnp m hp]; exact S.zero_mem
  have hg : HasSum g 0 := hyperDeriv_period_hasSum D hD ϖ hϖA hper a
  have he : HasSum e (carlitzHyperExp (Fq := Fq) a ϖ) := (periods_summable a ϖ).hasSum
  have hi : HasSum (fun m : ℕ => if m = 1 then PowerSeries.coeff a d else 0)
      (PowerSeries.coeff a d) := hasSum_ite_eq 1 _
  have hr : HasSum r (0 - carlitzHyperExp (Fq := Fq) a ϖ - PowerSeries.coeff a d) :=
    (hg.sub he).sub hi
  have hr' : HasSum r (∑ m ∈ Finset.range (a + 1), r m) :=
    hasSum_sum_of_ne_finset_zero (fun m hm => hr_zero m (by simp at hm; omega))
  have hu := hr.unique hr'
  have : carlitzHyperExp (Fq := Fq) a ϖ + PowerSeries.coeff a d =
      -∑ m ∈ Finset.range (a + 1), r m := by
    rw [← hu]; ring
  rw [this]
  exact S.neg_mem (S.sum_mem fun m _ => hr_mem m)

/-- **PE-P6 (M).** `cor:periods` for `l_0 ≥ 1`. Route: `denis_schanuel_proof` with
`u = Fin.cons ϖ α` (PE-P3, PE-P1) and `l' = Fin.cons l_0 l`, then
`algIndep_of_isAlgebraic_card` (card `l_0 + ∑ l_i`, `Fintype.card_sum`, `Fintype.card_sigma`,
`Fin.sum_univ_succ`). Algebraicity of the Denis family over `k(target)`: `u_0 = ϖ = ϖ^{(0)}`
(`constantCoeff_toHom`), `u_{i+1} = α_i` algebraic, `e_C^{[0]}(ϖ) = 0`, `e_C^{[a]}(ϖ)` for
`1 ≤ a < l_0` by PE-P5, `e_C^{[a]}(α_i)` is a target element. -/
theorem carlitz_periods_pos {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0)
    (n : ℕ) (α : Fin n → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (RatFunc Fq) α) (l0 : ℕ) (hl0 : 1 ≤ l0) (l : Fin n → ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun j : Fin l0 ⊕ (Σ i : Fin n, Fin (l i)) => match j with
      | Sum.inl a => PowerSeries.coeff a.1 (D.toHom ⟨ϖ, hϖA⟩)
      | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (α i)) := by
  classical
  have htr := carlitz_period_transcendental_assembly (Fq := Fq) ϖ hϖ0 hper
  let u : Fin (n + 1) → K := Fin.cons ϖ α
  let l' : Fin (n + 1) → ℕ := Fin.cons l0 l
  have hu : LinearIndependent (RatFunc Fq) u :=
    linearIndependent_cons_period (Fq := Fq) ϖ htr α hα_alg hα
  obtain ⟨s, hs, hind⟩ := denis_schanuel_proof (Fq := Fq) (n + 1) u hu l'
  let y : Fin (n + 1) ⊕ (Σ i : Fin (n + 1), Fin (l' i)) → K := fun j => match j with
    | Sum.inl i => u i
    | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)
  have hind' : AlgebraicIndependent (RatFunc Fq) (fun j : s => y j.1) := by
    convert hind using 2 with j
    rcases j with ⟨i | ⟨i, a⟩, _⟩ <;> rfl
  have hscard : s.card = l0 + ∑ i, l i := by
    rw [hs, Fin.sum_univ_succ]
    rfl
  refine algIndep_of_isAlgebraic_card y s hind' _ ?_ ?_
  · rw [hscard]; simp [Fintype.card_sum, Fintype.card_sigma]
  intro j _
  set d := D.toHom ⟨ϖ, hϖA⟩ with hd
  set E := IntermediateField.adjoin (RatFunc Fq) (Set.range
    (fun j : Fin l0 ⊕ (Σ i : Fin n, Fin (l i)) => match j with
      | Sum.inl a => PowerSeries.coeff a.1 d
      | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (α i))) with hE
  have halg : ∀ z : K, z ∈ E → IsAlgebraic E z :=
    fun z hz => isAlgebraic_algebraMap (⟨z, hz⟩ : E)
  have hcoeff : ∀ b, b < l0 → PowerSeries.coeff b d ∈ E :=
    fun b hb => IntermediateField.subset_adjoin _ _ ⟨Sum.inl ⟨b, hb⟩, rfl⟩
  have hexp : ∀ (i : Fin n) (a : Fin (l i)), carlitzHyperExp (Fq := Fq) a.1 (α i) ∈ E :=
    fun i a => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, a⟩, rfl⟩
  rcases j with i | ⟨i, a⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · apply halg
      show ϖ ∈ E
      have h0 := hcoeff 0 hl0
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hd, D.constantCoeff_toHom] at h0
    · exact (hα_alg i').tower_top E
  · apply halg
    revert a
    refine Fin.cases ?_ (fun i' => ?_) i <;> intro a _
    · have ha : a.1 < l0 := a.2
      show carlitzHyperExp (Fq := Fq) a.1 ϖ ∈ E
      rcases Nat.eq_zero_or_pos a.1 with ha0 | ha0
      · rw [ha0, hper]; exact E.zero_mem
      · have hmem := hyperExp_period_mem D hD ϖ hϖA hper a.1 ha0
        have hle : Algebra.adjoin (RatFunc Fq)
            {y | ∃ b, 1 ≤ b ∧ b < a.1 ∧ y = PowerSeries.coeff b (D.toHom ⟨ϖ, hϖA⟩)} ≤
            E.toSubalgebra := by
          rw [Algebra.adjoin_le_iff]
          rintro z ⟨b, _, hb, rfl⟩
          exact hcoeff b (by omega)
        have h1 : carlitzHyperExp (Fq := Fq) a.1 ϖ + PowerSeries.coeff a.1 d ∈ E := hle hmem
        have h2 := E.sub_mem h1 (hcoeff a.1 ha)
        simpa using h2
    · show carlitzHyperExp (Fq := Fq) a.1 (α i') ∈ E
      exact hexp i' ⟨a.1, a.2⟩

/-- Assembly of `carlitz_periods`: the case `l_0 + 1` (PE-P6) restricted along
`Fin l_0 ↪ Fin (l_0 + 1)`. -/
theorem carlitz_periods_assembly {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0)
    (n : ℕ) (α : Fin n → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (RatFunc Fq) α) (l0 : ℕ) (l : Fin n → ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun j : Fin l0 ⊕ (Σ i : Fin n, Fin (l i)) => match j with
      | Sum.inl a => PowerSeries.coeff a.1 (D.toHom ⟨ϖ, hϖA⟩)
      | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (α i)) := by
  have h := carlitz_periods_pos D hD ϖ hϖA hϖ0 hper n α hα_alg hα (l0 + 1) (by omega) l
  have hinj : Function.Injective
      (Sum.map (Fin.castSucc : Fin l0 → Fin (l0 + 1)) (id : (Σ i : Fin n, Fin (l i)) → _)) :=
    Sum.map_injective.2 ⟨Fin.castSucc_injective _, Function.injective_id⟩
  convert h.comp _ hinj using 1
  funext j
  rcases j with a | ⟨i, a⟩ <;> rfl

/-- Assembly of `carlitz_period_hyperderivs`: every finite subfamily sits inside a
`carlitz_periods` family with `n = 0`. -/
theorem carlitz_period_hyperderivs_assembly {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    AlgebraicIndependent (RatFunc Fq) (fun a : ℕ => PowerSeries.coeff a (D.toHom ⟨ϖ, hϖA⟩)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨N, hN⟩ := ht.bddAbove
  have h := carlitz_periods_assembly D hD ϖ hϖA hϖ0 hper 0 Fin.elim0 (fun i => i.elim0)
    linearIndependent_empty_type (N + 1) Fin.elim0
  let f : t → Fin (N + 1) ⊕ (Σ i : Fin 0, Fin (Fin.elim0 i)) :=
    fun a => Sum.inl ⟨a.1, Nat.lt_succ_of_le (hN a.2)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, Sum.inl.injEq, Fin.mk.injEq] at hab
    exact Subtype.ext hab
  convert h.comp f hinj using 1
  funext a
  rfl

/-- **PE-P7a (L, optional).** Hyperderivatives on the closure `k_∞` of `k` in `K`:
`∑ c_n θ^{-n} ↦ ∑ c_n (θ + w)^{-n}` (preprint §`sec:consequences`, first paragraph of "Carlitz
periods"); bounded with `M_j = 1`. PE-P7b (L): extension to `k_∞(λ)` by
`Λ = λ (1 + w/θ)^{1/(q-1)}` (`(q-1)^{-1} ∈ ℤ_p`), using that `1, λ, …, λ^{q-2}` have norms in
distinct cosets of `q^ℤ`. PE-P7c (L): every period of `e_C` lies in `k_∞(λ)`
(`π̃ = λ θ ∏_{i≥1} (1 - θ^{1-q^i})^{-1}`, Goss Thm 3.2.8, and `ker e_C = 𝔽_q[θ] π̃`).
This assembly of `exists_hyperDeriv_kinfLambda` is left as one sorry pending the split. -/
theorem exists_hyperDeriv_kinfLambda_assembly (lam : K)
    (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    ∃ D : HyperDeriv Fq (kinfLambda Fq K lam), D.Bounded ∧
      ∀ ϖ : K, carlitzHyperExp (Fq := Fq) 0 ϖ = 0 → ϖ ∈ kinfLambda Fq K lam :=
  exists_hyperDeriv_kinfLambda_proof lam hlam

end DenisAxSchanuel
