module

public import UnifiedDrinfeldSchanuel.Lifting.VerticalL6

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Vertical relations, part 4: L7 (contraction and control)

Final part of the vertical-relations development (preprint `body.tex`, §`sec:lifting`, Lemma
`lem:control`). Earlier parts: `Lifting/VerticalL5a.lean` (definitions, L5-a),
`Lifting/VerticalL5b.lean` (L5-b) and `Lifting/VerticalL6.lean` (L6).
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-- L7 helper (algebra). Evaluating `powY J P` at a point is evaluating `P` at the point with
its `Y`-block raised to the power `J`. -/
theorem l7_powY_point (S : FrobSystem 𝔽) (J : ℕ) (P : MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.m → M) (δ : Fin (S.h + 1) → M) (Y : Fin S.D → M) :
    aeval (Fin.append (Fin.append x δ) Y) (S.powY J P) =
      aeval (Fin.append (Fin.append x δ) (fun k => Y k ^ J)) P := by
  classical
  unfold FrobSystem.powY
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun k => ?_) i'
    · have hi : ((Fin.castAdd S.D (Fin.castAdd (S.h + 1) i'') : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
        simp only [Fin.coe_castAdd]
        exact Nat.lt_of_lt_of_le i''.isLt (Nat.le_add_right _ _)
      rw [if_pos hi]
      simp [Fin.append_left]
    · have hi : ((Fin.castAdd S.D (Fin.natAdd S.m k) : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
        simp only [Fin.coe_castAdd, Fin.coe_natAdd]
        omega
      rw [if_pos hi]
      simp [Fin.append_left, Fin.append_right]
  · have hi : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [Fin.coe_natAdd]
      omega
    rw [if_neg hi]
    simp [Fin.append_right]

/-- L7 helper (algebra). Over a finite field the structure map has norm at most `1`. -/
theorem l7_norm_algebraMap_le (c : 𝔽) : ‖algebraMap 𝔽 M c‖ ≤ 1 := by
  have hpow : ‖algebraMap 𝔽 M c‖ ^ Fintype.card 𝔽 = ‖algebraMap 𝔽 M c‖ := by
    rw [← norm_pow, ← map_pow, FiniteField.pow_card]
  have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  by_contra hcon
  push_neg at hcon
  have h1 : ‖algebraMap 𝔽 M c‖ ^ 2 ≤ ‖algebraMap 𝔽 M c‖ ^ Fintype.card 𝔽 :=
    pow_le_pow_right₀ hcon.le hq
  rw [hpow] at h1
  nlinarith

/-- L7 helper (Taylor bookkeeping). `P` at `(a, e)`: the value, the partial derivatives at `a`
are bounded by `B`, and the second-order remainder is bounded by `B * ε ^ 2`. -/
def l7Bd {n : ℕ} (a e : Fin n → M) (P : MvPolynomial (Fin n) 𝔽) (B ε : ℝ) : Prop :=
  ‖aeval a P‖ ≤ B ∧ (∀ i, ‖aeval a (pderiv i P)‖ ≤ B) ∧
    ‖aeval (fun i => a i + e i) P - aeval a P - ∑ i, aeval a (pderiv i P) * e i‖ ≤ B * ε ^ 2

theorem l7_add_le {x y : M} {K : ℝ} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) : ‖x + y‖ ≤ K :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem l7_mul_le {x y : M} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hX : 0 ≤ X) :
    ‖x * y‖ ≤ X * Y := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) hX

theorem l7_mono {n : ℕ} {a e : Fin n → M} {P : MvPolynomial (Fin n) 𝔽} {B B' ε : ℝ}
    (h : l7Bd a e P B ε) (hBB : B ≤ B') : l7Bd a e P B' ε :=
  ⟨h.1.trans hBB, fun i => (h.2.1 i).trans hBB,
    h.2.2.trans (mul_le_mul_of_nonneg_right hBB (sq_nonneg ε))⟩

theorem l7_add_bd {n : ℕ} {a e : Fin n → M} {P Q : MvPolynomial (Fin n) 𝔽} {B ε : ℝ}
    (hP : l7Bd a e P B ε) (hQ : l7Bd a e Q B ε) : l7Bd a e (P + Q) B ε := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [map_add]
    exact l7_add_le hP.1 hQ.1
  · rw [map_add, map_add]
    exact l7_add_le (hP.2.1 i) (hQ.2.1 i)
  · have key : aeval (fun i => a i + e i) (P + Q) - aeval a (P + Q) -
        ∑ i, aeval a (pderiv i (P + Q)) * e i =
        (aeval (fun i => a i + e i) P - aeval a P - ∑ i, aeval a (pderiv i P) * e i) +
        (aeval (fun i => a i + e i) Q - aeval a Q - ∑ i, aeval a (pderiv i Q) * e i) := by
      simp only [map_add, Derivation.map_add, Finset.sum_add_distrib, add_mul]
      ring
    rw [key]
    exact l7_add_le hP.2.2 hQ.2.2

theorem l7_mul_bd {n : ℕ} (a e : Fin n → M) {ε B B' : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (he : ∀ i, ‖e i‖ ≤ ε) (hB : 0 ≤ B) (hB' : 0 ≤ B') {p q : MvPolynomial (Fin n) 𝔽}
    (hp : l7Bd a e p B ε) (hq : l7Bd a e q B' ε) : l7Bd a e (p * q) (B * B') ε := by
  obtain ⟨hpA, hpD, hpT⟩ := hp
  obtain ⟨hqA, hqD, hqT⟩ := hq
  have hdec : ∀ i, aeval a (pderiv i (p * q)) =
      aeval a (pderiv i p) * aeval a q + aeval a p * aeval a (pderiv i q) := by
    intro i
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    ring
  have hterm : ∀ i, aeval a (pderiv i (p * q)) * e i =
      (aeval a (pderiv i p) * e i) * aeval a q + aeval a p * (aeval a (pderiv i q) * e i) := by
    intro i
    rw [hdec i]
    ring
  have hsum : ∑ i, aeval a (pderiv i (p * q)) * e i =
      (∑ i, aeval a (pderiv i p) * e i) * aeval a q +
        aeval a p * (∑ i, aeval a (pderiv i q) * e i) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
  have hE : aeval (fun i => a i + e i) (p * q) =
      aeval (fun i => a i + e i) p * aeval (fun i => a i + e i) q := map_mul _ _ _
  have hA : aeval a (p * q) = aeval a p * aeval a q := map_mul _ _ _
  have hLp : ‖∑ i, aeval a (pderiv i p) * e i‖ ≤ B * ε := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB hε0) ?_
    intro i _
    exact l7_mul_le (hpD i) (he i) hB
  have hLq : ‖∑ i, aeval a (pderiv i q) * e i‖ ≤ B' * ε := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB' hε0) ?_
    intro i _
    exact l7_mul_le (hqD i) (he i) hB'
  have hBε : 0 ≤ B * ε := mul_nonneg hB hε0
  have hB'ε : 0 ≤ B' * ε := mul_nonneg hB' hε0
  have hBε2 : 0 ≤ B * ε ^ 2 := mul_nonneg hB (sq_nonneg ε)
  have hB'ε2 : 0 ≤ B' * ε ^ 2 := mul_nonneg hB' (sq_nonneg ε)
  have hK : 0 ≤ B * B' * ε ^ 2 := mul_nonneg (mul_nonneg hB hB') (sq_nonneg ε)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
  have t1 : ‖(∑ i, aeval a (pderiv i p) * e i) * (∑ i, aeval a (pderiv i q) * e i)‖ ≤
      B * B' * ε ^ 2 :=
    (l7_mul_le hLp hLq hBε).trans (le_of_eq (by ring))
  have t2 : ‖aeval a p * (aeval (fun i => a i + e i) q - aeval a q -
      ∑ i, aeval a (pderiv i q) * e i)‖ ≤ B * B' * ε ^ 2 :=
    (l7_mul_le hpA hqT hB).trans (le_of_eq (by ring))
  have t3 : ‖(aeval (fun i => a i + e i) p - aeval a p - ∑ i, aeval a (pderiv i p) * e i) *
      aeval a q‖ ≤ B * B' * ε ^ 2 :=
    (l7_mul_le hpT hqA hBε2).trans (le_of_eq (by ring))
  have t4 : ‖(∑ i, aeval a (pderiv i p) * e i) *
      (aeval (fun i => a i + e i) q - aeval a q - ∑ i, aeval a (pderiv i q) * e i)‖ ≤
      B * B' * ε ^ 2 :=
    (l7_mul_le hLp hqT hBε).trans
      (by
        rw [show B * ε * (B' * ε ^ 2) = B * B' * ε ^ 2 * ε by ring]
        exact mul_le_of_le_one_right hK hε1)
  have t5 : ‖(aeval (fun i => a i + e i) p - aeval a p - ∑ i, aeval a (pderiv i p) * e i) *
      (∑ i, aeval a (pderiv i q) * e i)‖ ≤ B * B' * ε ^ 2 :=
    (l7_mul_le hpT hLq hBε2).trans
      (by
        rw [show B * ε ^ 2 * (B' * ε) = B * B' * ε ^ 2 * ε by ring]
        exact mul_le_of_le_one_right hK hε1)
  have t6 : ‖(aeval (fun i => a i + e i) p - aeval a p - ∑ i, aeval a (pderiv i p) * e i) *
      (aeval (fun i => a i + e i) q - aeval a q - ∑ i, aeval a (pderiv i q) * e i)‖ ≤
      B * B' * ε ^ 2 :=
    (l7_mul_le hpT hqT hBε2).trans
      (by
        rw [show B * ε ^ 2 * (B' * ε ^ 2) = B * B' * ε ^ 2 * ε ^ 2 by ring]
        exact mul_le_of_le_one_right hK hε2)
  have key : ∀ Ep Eq Ap Aq Lp Lq : M, Ep * Eq - Ap * Aq - (Lp * Aq + Ap * Lq) =
      Lp * Lq + Ap * (Eq - Aq - Lq) + (Ep - Ap - Lp) * Aq + Lp * (Eq - Aq - Lq) +
        (Ep - Ap - Lp) * Lq + (Ep - Ap - Lp) * (Eq - Aq - Lq) := by
    intros
    ring
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hA]
    exact l7_mul_le hpA hqA hB
  · rw [hdec i]
    exact l7_add_le (l7_mul_le (hpD i) hqA hB) (l7_mul_le hpA (hqD i) hB)
  · rw [hE, hA, hsum, key]
    exact l7_add_le (l7_add_le (l7_add_le (l7_add_le (l7_add_le t1 t2) t3) t4) t5) t6

theorem l7_base_C {n : ℕ} (a e : Fin n → M) (ε : ℝ) (c : 𝔽) : l7Bd a e (C c) 1 ε := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [aeval_C]
    exact l7_norm_algebraMap_le c
  · rw [pderiv_C, map_zero, norm_zero]
    exact zero_le_one
  · have hz : aeval (fun i => a i + e i) (C c : MvPolynomial (Fin n) 𝔽) -
        aeval a (C c) - ∑ i, aeval a (pderiv i (C c)) * e i = 0 := by
      simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, sub_zero, sub_self]
    rw [hz, norm_zero]
    positivity

theorem l7_one_bd {n : ℕ} (a e : Fin n → M) (ε : ℝ) :
    l7Bd a e (1 : MvPolynomial (Fin n) 𝔽) 1 ε := by
  have h := l7_base_C a e ε (1 : 𝔽)
  rwa [map_one] at h

theorem l7_base_X {n : ℕ} {a e : Fin n → M} {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 ≤ ε)
    (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) (j : Fin n) :
    l7Bd a e (X j : MvPolynomial (Fin n) 𝔽) R ε := by
  have hD : ∀ i, aeval a (pderiv i (X j : MvPolynomial (Fin n) 𝔽)) =
      if j = i then 1 else 0 := by
    intro i
    rw [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [aeval_X]
    exact ha j
  · rw [hD i]
    split_ifs
    · simp only [norm_one]
      exact hR
    · simp only [norm_zero]
      linarith
  · have hz : aeval (fun i => a i + e i) (X j : MvPolynomial (Fin n) 𝔽) -
        aeval a (X j : MvPolynomial (Fin n) 𝔽) -
        ∑ i, aeval a (pderiv i (X j : MvPolynomial (Fin n) 𝔽)) * e i = 0 := by
      simp only [aeval_X, hD, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      ring
    rw [hz, norm_zero]
    exact mul_nonneg (by linarith) (sq_nonneg ε)

theorem l7_pow_bd {n : ℕ} {a e : Fin n → M} {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) (j : Fin n) (k : ℕ) :
    l7Bd a e ((X j : MvPolynomial (Fin n) 𝔽) ^ k) (R ^ k) ε := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact l7_one_bd a e ε
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact l7_mul_bd a e hε0 hε1 he (pow_nonneg (by linarith) k) (by linarith) ih
      (l7_base_X hR hε0 ha he j)

theorem l7_prod_bd {n : ℕ} {a e : Fin n → M} {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) (μ : Fin n →₀ ℕ)
    (F : Finset (Fin n)) :
    l7Bd a e (∏ i ∈ F, (X i : MvPolynomial (Fin n) 𝔽) ^ μ i) (R ^ (∑ i ∈ F, μ i)) ε := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact l7_one_bd a e ε
  | insert j F hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    exact l7_mul_bd a e hε0 hε1 he (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      (l7_pow_bd hR hε0 hε1 ha he j (μ j)) ih

theorem l7_monomial_bd {n : ℕ} {a e : Fin n → M} {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) (μ : Fin n →₀ ℕ) (c : 𝔽) :
    l7Bd a e (monomial μ c) (R ^ (∑ i ∈ μ.support, μ i)) ε := by
  rw [monomial_eq, Finsupp.prod]
  have h := l7_mul_bd a e hε0 hε1 he zero_le_one (pow_nonneg (by linarith) _)
    (l7_base_C a e ε c) (l7_prod_bd hR hε0 hε1 ha he μ μ.support)
  rwa [one_mul] at h

theorem l7_sum_bd {n : ℕ} {a e : Fin n → M} {B ε : ℝ} (hB : 0 ≤ B) {ι : Type*}
    (F : Finset ι) (f : ι → MvPolynomial (Fin n) 𝔽) (h : ∀ i ∈ F, l7Bd a e (f i) B ε) :
    l7Bd a e (∑ i ∈ F, f i) B ε := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun i => ?_, ?_⟩
    · simpa using hB
    · simpa using hB
    · simpa using mul_nonneg hB (sq_nonneg ε)
  | insert j F hj ih =>
    rw [Finset.sum_insert hj]
    exact l7_add_bd (h j (Finset.mem_insert_self j F))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem l7_bd_total {n : ℕ} {a e : Fin n → M} {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) (P : MvPolynomial (Fin n) 𝔽) :
    l7Bd a e P (R ^ P.totalDegree) ε := by
  have h := l7_sum_bd (a := a) (e := e) (B := R ^ P.totalDegree)
    (pow_nonneg (by linarith) _) P.support (fun μ => monomial μ (P.coeff μ))
    (fun μ hμ => l7_mono (l7_monomial_bd hR hε0 hε1 ha he μ (P.coeff μ))
      (pow_le_pow_right₀ hR (le_totalDegree hμ)))
  rw [← as_sum P] at h
  exact h

/-- L7 helper (derivative bound). The partial derivatives of `P` at `a` of norm `≤ R` are
bounded by `R ^ P.totalDegree`: the coefficient bound and the monomial bounds. -/
theorem l7_pderiv_bound {n : ℕ} {a : Fin n → M} {R : ℝ} (hR : 1 ≤ R)
    (ha : ∀ i, ‖a i‖ ≤ R) (P : MvPolynomial (Fin n) 𝔽) (i : Fin n) :
    ‖aeval a (pderiv i P)‖ ≤ R ^ P.totalDegree :=
  (l7_bd_total (e := 0) hR le_rfl zero_le_one ha (fun j => by simp) P).2.1 i

/-- L7 helper (analysis, Taylor). Ultrametric second-order Taylor bound for a polynomial over `𝔽`
at a point `a` of norm `≤ R` with increment `e` of norm `≤ ε ≤ 1`: the remainder after the
linear term is `≤ R ^ deg P * ε ^ 2`. Coefficients lie in `𝔽`, so have norm `≤ 1`. -/
theorem l7_taylor {n : ℕ} (P : MvPolynomial (Fin n) 𝔽) (a e : Fin n → M) {R ε : ℝ}
    (hR : 1 ≤ R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ R) (he : ∀ i, ‖e i‖ ≤ ε) :
    ‖aeval (fun i => a i + e i) P - aeval a P - ∑ i, aeval a (pderiv i P) * e i‖ ≤
      R ^ P.totalDegree * ε ^ 2 :=
  (l7_bd_total hR hε0 hε1 ha he P).2.2

/-- L7 helper (linear algebra). If `Δ` is invertible with entries of `Δ⁻¹` bounded by `K` and
`Δ u = w` with `‖w a‖ ≤ ρ`, then `‖u a‖ ≤ K ρ`. -/
theorem l7_solve {c : ℕ} (Δ : Matrix (Fin c) (Fin c) M) (K ρ : ℝ) (hK0 : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hdet : Δ.det ≠ 0) (hK : ∀ a b, ‖Δ⁻¹ a b‖ ≤ K) (u w : Fin c → M)
    (hu : Δ.mulVec u = w) (hw : ∀ a, ‖w a‖ ≤ ρ) : ∀ a, ‖u a‖ ≤ K * ρ := by
  have hunit : IsUnit Δ.det := isUnit_iff_ne_zero.mpr hdet
  have hu' : u = Δ⁻¹.mulVec w := by
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  intro a
  rw [hu', Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro b _
  rw [norm_mul]
  exact mul_le_mul (hK a b) (hw b) (norm_nonneg _) hK0

/-- L7 helper (vanishing at the algebraic section, the `S(𝒱) ⊆ 𝒲` step of `lem:near` as used in
`lem:control`). For `x ∈ V ℓ` with the marking, the point `(x, δ, y(x))` lies on `W ℓ`, so the
vertical relations vanish there. -/
theorem l7_vanish_y (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ, (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      ∀ j : Fin (n ℓ), aeval (Fin.append (Fin.append x (fun k => amb.ι (Gf.marking k)))
          (fun k => aeval x (S.y k))) (S.powY (J ℓ) (P ℓ j)) = 0 := by
  filter_upwards [dimension_b H', hvert] with ℓ hb hvℓ
  intro x hx hmk j
  have hS : S.Sect x ∈ W ℓ := hb.2 x hx
  have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp (hvℓ.vanish j) (S.Sect x) hS
  have hpt : S.Sect x = Fin.append (Fin.append x (fun k => amb.ι (Gf.marking k)))
      (fun k => aeval x (S.y k)) := by
    funext i
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun i'' => ?_) (fun k => ?_) i'
      · simp [FrobSystem.Sect, FrobSystem.SectPoly]
      · simp [FrobSystem.Sect, FrobSystem.SectPoly, hmk k]
    · simp [FrobSystem.Sect, FrobSystem.SectPoly]
  rw [hpt] at h0
  exact h0

private lemma l7_psEval_sub {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M} (hf : IsDisc ρ f)
    (hg : IsDisc ρ g) {τ : M} (hτ : ‖τ‖ ≤ ρ) :
    psEval (f - g) τ = psEval f τ - psEval g τ := by
  have hsf := (summable_eval_of_isDisc hρ hf hτ).1
  have hsg := (summable_eval_of_isDisc hρ hg hτ).1
  unfold psEval
  rw [← hsf.tsum_sub hsg]
  apply tsum_congr
  intro i
  simp [sub_mul]

private lemma l7_discNorm_nonneg (ρ : ℝ) (f : PowerSeries M) : 0 ≤ discNorm ρ f := by
  unfold discNorm
  exact PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) ρ f (fun _ => norm_nonneg _)

private theorem l7_E_lip_aux (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W)
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i)) :
    ∃ (Λ R : ℝ) (C : ℕ), 1 ≤ R ∧ 0 ≤ Λ ∧ ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈
      S.fibreBall Gf amb η (‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))),
        (∀ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ ≤
          Λ * ⨆ j, ‖x j - amb.ι (η j)‖) ∧
        (∀ j, ‖x j‖ ≤ R) ∧ (∀ i, ‖psEval (Gx x i) (amb.ι Gf.θ)‖ ≤ R) := by
  classical
  let b : ℝ := ‖Gf.θ‖
  have hb : 1 < b := Gf.one_lt_norm_theta
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  let ηM : Fin S.m → M := fun j => amb.ι (η j)
  let θM : M := amb.ι Gf.θ
  have hθnorm : ‖θM‖ = b := amb.isometry Gf.θ
  have hτle : ‖θM‖ ≤ b := le_of_eq hθnorm
  have hη_ball : ηM ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · dsimp [ηM]
      rw [H'.pt.marking i]
    · dsimp [ηM]
      rw [sub_self, norm_zero]
      exact hρ₀.le
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1 : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1, amb.isometry, Gf.norm_const c hc]
  let Rη : ℝ := ∑ j : Fin S.m, ‖ηM j‖
  have hRη_ge : ∀ j, ‖ηM j‖ ≤ Rη := fun j =>
    Finset.single_le_sum (f := fun j : Fin S.m => ‖ηM j‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  let Dg : ℝ := ∑ i : Fin S.D, discNorm b (G i)
  have hDg_ge : ∀ i, discNorm b (G i) ≤ Dg := fun i =>
    Finset.single_le_sum (f := fun i : Fin S.D => discNorm b (G i))
      (fun i _ => l7_discNorm_nonneg b (G i)) (Finset.mem_univ i)
  let Rb : ℝ := max 1 (Rη + 1)
  have hRb1 : 1 ≤ Rb := le_max_left _ _
  let d : ℕ := Finset.univ.sup fun i : Fin S.D => (S.y i).totalDegree
  have hdeg_le : ∀ i : Fin S.D, (S.y i).totalDegree ≤ d := fun i =>
    Finset.le_sup (f := fun i : Fin S.D => (S.y i).totalDegree) (Finset.mem_univ i)
  let Λ : ℝ := max (Rb ^ d) (max C₀ 0)
  have hΛ0 : 0 ≤ Λ := le_trans (le_max_right C₀ 0) (le_max_right _ _)
  have hRbpow_le : Rb ^ d ≤ Λ := le_max_left _ _
  let Dmax : ℝ := max Dg (max 0 C₀)
  have hDg_le_Dmax : Dg ≤ Dmax := le_max_left _ _
  have hC0_le_Dmax : C₀ ≤ Dmax :=
    (le_max_right 0 C₀).trans (le_max_right Dg (max 0 C₀))
  let R : ℝ := max 1 (max Rη Dmax + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hM_le_R : max Rη Dmax ≤ R := by
    have h : max Rη Dmax ≤ max Rη Dmax + 1 := by linarith
    exact h.trans (le_max_right _ _)
  have hRη_le_R : Rη ≤ R := (le_max_left _ _).trans hM_le_R
  have hDg_le_R : Dg ≤ R := hDg_le_Dmax.trans ((le_max_right _ _).trans hM_le_R)
  have hC0_le_R : C₀ ≤ R := hC0_le_Dmax.trans ((le_max_right _ _).trans hM_le_R)
  have hC0max_le_R : max C₀ 0 ≤ R := max_le hC0_le_R (le_trans zero_le_one hR1)
  have hRb_le_R : Rb ≤ R := by
    dsimp [Rb, R]
    refine max_le (le_max_left _ _) ?_
    have h1 : Rη + 1 ≤ max Rη Dmax + 1 := by
      have := le_max_left Rη Dmax
      linarith
    exact h1.trans (le_max_right _ _)
  have hr_eq : ∀ ℓ : ℕ, b ^ (-((ℓ : ℝ) ^ 1)) = (b⁻¹) ^ ℓ := by
    intro ℓ
    rw [pow_one, Real.rpow_neg hb0.le, Real.rpow_natCast, inv_pow]
  have hnorm_inv : ‖b⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
    exact inv_lt_one_of_one_lt₀ hb
  have hpow_tend : Filter.Tendsto (fun ℓ : ℕ => (b⁻¹) ^ ℓ) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_inv
  have hr_tend : Filter.Tendsto (fun ℓ : ℕ => b ^ (-((ℓ : ℝ) ^ 1))) Filter.atTop (nhds 0) :=
    hpow_tend.congr' (Filter.Eventually.of_forall fun ℓ => (hr_eq ℓ).symm)
  have hminpos : 0 < min ρ₀ 1 := lt_min hρ₀ zero_lt_one
  have hr_ev : ∀ᶠ ℓ : ℕ in Filter.atTop, b ^ (-((ℓ : ℝ) ^ 1)) ≤ min ρ₀ 1 :=
    (hr_tend.eventually (Iio_mem_nhds hminpos)).mono fun ℓ hℓ => le_of_lt hℓ
  have hcof : ∀ᶠ ℓ : ℕ in cofinite, b ^ (-((ℓ : ℝ) ^ 1)) ≤ min ρ₀ 1 := by
    rwa [Nat.cofinite_eq_atTop]
  have hUev : ∀ᶠ ℓ : ℕ in (𝒰 : Filter ℕ), b ^ (-((ℓ : ℝ) ^ 1)) ≤ min ρ₀ 1 := H'.free hcof
  refine ⟨Λ, R, 1, hR1, hΛ0, ?_⟩
  filter_upwards [hUev] with ℓ hℓ
  intro x hx
  have hρℓ : b ^ (-((ℓ : ℝ) ^ 1)) ≤ ρ₀ := le_trans hℓ (min_le_left _ _)
  have h1ℓ : b ^ (-((ℓ : ℝ) ^ 1)) ≤ 1 := le_trans hℓ (min_le_right _ _)
  have hx_ball : x ∈ S.fibreBall Gf amb η ρ₀ :=
    ⟨hx.1, fun j => (hx.2 j).trans hρℓ⟩
  have hbdd : BddAbove (Set.range fun j : Fin S.m => ‖x j - ηM j‖) :=
    ⟨b ^ (-((ℓ : ℝ) ^ 1)), by rintro _ ⟨j, rfl⟩; exact hx.2 j⟩
  have hmpos : 0 < S.m := by have := S.hm; omega
  haveI : Nonempty (Fin S.m) := ⟨⟨0, hmpos⟩⟩
  let δ : ℝ := ⨆ j : Fin S.m, ‖x j - ηM j‖
  have hδ_le_r : δ ≤ b ^ (-((ℓ : ℝ) ^ 1)) := ciSup_le fun j => hx.2 j
  have hδ_le_one : δ ≤ 1 := hδ_le_r.trans h1ℓ
  let j0 : Fin S.m := ⟨0, hmpos⟩
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg (x j0 - ηM j0)).trans (le_ciSup hbdd j0)
  have hδ_ge : ∀ j : Fin S.m, ‖x j - ηM j‖ ≤ δ := fun j => le_ciSup hbdd j
  have hx_norm : ∀ j, ‖x j‖ ≤ Rb := by
    intro j
    have hsplit : x j = (x j - ηM j) + ηM j := by ring
    calc ‖x j‖ = ‖(x j - ηM j) + ηM j‖ := congrArg norm hsplit
      _ ≤ ‖x j - ηM j‖ + ‖ηM j‖ := norm_add_le _ _
      _ ≤ b ^ (-((ℓ : ℝ) ^ 1)) + Rη := add_le_add (hx.2 j) (hRη_ge j)
      _ ≤ 1 + Rη := by linarith [h1ℓ]
      _ = Rη + 1 := add_comm _ _
      _ ≤ Rb := le_max_right _ _
  have hη_norm : ∀ j, ‖ηM j‖ ≤ Rb := fun j => by
    have h1 : Rη ≤ Rη + 1 := by linarith
    exact (hRη_ge j).trans (h1.trans (le_max_right _ _))
  have hGdisc : ∀ i, IsDisc b (G i) := fun i => by simpa [b] using H'.pt.disc i
  have hdiff_bound : ∀ i, discNorm b (Gx x i - G i) ≤ C₀ * δ := by
    intro i
    have hGxη : Gx ηM = G := by simpa [ηM] using hGη
    have h := hLip x hx_ball ηM hη_ball i
    rw [hGxη] at h
    simpa [b, δ] using h
  have hη_y : ∀ i, MvPolynomial.aeval (R := 𝔽) ηM (S.y i) = psEval (G i) θM := by
    intro i
    have hmap : MvPolynomial.aeval (R := 𝔽) ηM (S.y i) =
        amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.y i)) := by
      have hcomp : (MvPolynomial.aeval (R := 𝔽) ηM).toRingHom =
          amb.ι.toRingHom.comp (MvPolynomial.aeval (R := 𝔽) η).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [ηM, amb.ι.commutes]
        · intro j
          simp [ηM]
      exact congrArg (fun φ => φ (S.y i)) hcomp
    rw [hmap, ← H'.pt.init i]
  have hE : ∀ i : Fin S.D, ‖aeval x (S.y i) - psEval (Gx x i) θM‖ ≤ Λ * δ := by
    intro i
    have hpoly := norm_aeval_sub_aeval_le hF_M (S.y i) x ηM hRb1 hδ_nonneg
      hx_norm hη_norm hδ_ge (hdeg_le i)
    have hdiscGx : IsDisc b (Gx x i) := by
      simpa [b] using hdisc x hx_ball i
    have hGdisc_i : IsDisc b (G i) := hGdisc i
    have hdiffdisc : IsDisc b (Gx x i - G i) := hdiscGx.sub hGdisc_i
    have hps_sub : psEval (Gx x i) θM - psEval (G i) θM =
        psEval (Gx x i - G i) θM := by
      rw [← l7_psEval_sub hb0 hdiscGx hGdisc_i hτle]
    have hps_bound : ‖psEval (Gx x i) θM - psEval (G i) θM‖ ≤
        discNorm b (Gx x i - G i) := by
      rw [hps_sub]
      exact (summable_eval_of_isDisc hb0 hdiffdisc hτle).2
    have hrew : aeval x (S.y i) - psEval (Gx x i) θM =
        (aeval x (S.y i) - aeval ηM (S.y i)) -
          (psEval (Gx x i) θM - psEval (G i) θM) := by
      rw [hη_y i]
      ring
    calc ‖aeval x (S.y i) - psEval (Gx x i) θM‖
        = ‖(aeval x (S.y i) - aeval ηM (S.y i)) -
            (psEval (Gx x i) θM - psEval (G i) θM)‖ := by rw [hrew]
      _ ≤ max ‖aeval x (S.y i) - aeval ηM (S.y i)‖
            ‖psEval (Gx x i) θM - psEval (G i) θM‖ :=
          IsUltrametricDist.norm_sub_le_max _ _
      _ ≤ Λ * δ := by
        refine max_le ?_ ?_
        · exact hpoly.trans (mul_le_mul_of_nonneg_right hRbpow_le hδ_nonneg)
        · calc ‖psEval (Gx x i) θM - psEval (G i) θM‖
              ≤ discNorm b (Gx x i - G i) := hps_bound
            _ ≤ C₀ * δ := hdiff_bound i
            _ ≤ (max C₀ 0) * δ :=
                mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hδ_nonneg
            _ ≤ Λ * δ :=
                mul_le_mul_of_nonneg_right (le_max_right (Rb ^ d) (max C₀ 0)) hδ_nonneg
  have hps_bound_R : ∀ i, ‖psEval (Gx x i) θM‖ ≤ R := by
    intro i
    have hdiscGx : IsDisc b (Gx x i) := by
      simpa [b] using hdisc x hx_ball i
    have hGdisc_i : IsDisc b (G i) := hGdisc i
    have hdiffdisc : IsDisc b (Gx x i - G i) := hdiscGx.sub hGdisc_i
    have hpsnorm := (summable_eval_of_isDisc hb0 hdiscGx hτle).2
    have hdecomp_disc : discNorm b (Gx x i) ≤
        max (discNorm b (G i)) (discNorm b (Gx x i - G i)) := by
      have h := discNorm_add_le hb0 hGdisc_i hdiffdisc (f := G i)
        (g := Gx x i - G i)
      have hsum : G i + (Gx x i - G i) = Gx x i := by abel
      rwa [hsum] at h
    have hG_le_R : discNorm b (G i) ≤ R := (hDg_ge i).trans hDg_le_R
    have hdiff_le_R : discNorm b (Gx x i - G i) ≤ R := by
      have hmaxδ : (max C₀ 0) * δ ≤ max C₀ 0 := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left hδ_le_one (le_max_right C₀ 0)
      exact (hdiff_bound i).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hδ_nonneg).trans
          (hmaxδ.trans hC0max_le_R))
    have hdisc_le_R : discNorm b (Gx x i) ≤ R :=
      hdecomp_disc.trans (max_le hG_le_R hdiff_le_R)
    exact hpsnorm.trans hdisc_le_R
  refine ⟨fun i => hE i, fun j => (hx_norm j).trans hRb_le_R,
    fun i => hps_bound_R i⟩

/-- L7 helper (Lipschitz, the `E(η) = 0` and Lipschitz part of `lem:control`). Near `η` the error
`E_i(x) = y_i(x) - G_{x,i}(θ)` is bounded by a constant times `‖x - η‖`, and the coordinates
and the values `G_{x,i}(θ)` are bounded by a constant `R ≥ 1`. -/
theorem l7_E_lip (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W)
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖) :
    ∃ (Λ R : ℝ) (C : ℕ), 1 ≤ R ∧ 0 ≤ Λ ∧ ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈
      S.fibreBall Gf amb η (‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))),
        (∀ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ ≤
          Λ * ⨆ j, ‖x j - amb.ι (η j)‖) ∧
        (∀ j, ‖x j‖ ≤ R) ∧ (∀ i, ‖psEval (Gx x i) (amb.ι Gf.θ)‖ ≤ R) := by
  exact l7_E_lip_aux H' Gx hGη ρ₀ C₀ hρ₀ hLip hdisc

/-- The point `(x, δ, G_x(θ)^{[J]})` at which the Jacobian of the vertical relations is taken. -/
noncomputable def l7_pt (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (J : ℕ) (x : Fin S.m → M) : Fin S.NN → M :=
  Fin.append (Fin.append x (fun k => amb.ι (Gf.marking k)))
    (fun k => (psEval (Gx x k) (amb.ι Gf.θ)) ^ J)

/-- The `c × c` Jacobian minor of the relations `P (rows a)` along the columns `cols b`, at `pt`. -/
noncomputable def l7_jac (S : FrobSystem 𝔽) {n c : ℕ} (pt : Fin S.NN → M)
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) (rows : Fin c → Fin n) (cols : Fin c → Fin S.D) :
    Matrix (Fin c) (Fin c) M :=
  Matrix.of fun a b => aeval pt (pderiv (S.iY (cols b)) (P (rows a)))

/-- L7-e helper (adjugate bound, pure linear algebra). If the entries of `Δ` have norm `≤ R`
(`1 ≤ R`) and `δ₀ ≤ ‖det Δ‖` with `δ₀ > 0`, then every entry of `Δ⁻¹` has norm `≤ c! R^c / δ₀`. -/
theorem l7e_inv_norm {c : ℕ} (Δ : Matrix (Fin c) (Fin c) M) {R δ₀ : ℝ} (hR : 1 ≤ R)
    (hΔ : ∀ a b, ‖Δ a b‖ ≤ R) (hδ : 0 < δ₀) (hdet : δ₀ ≤ ‖Δ.det‖) :
    ∀ a b, ‖Δ⁻¹ a b‖ ≤ (c.factorial : ℝ) * R ^ c / δ₀ := by
  intro a b
  have hdet0 : Δ.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    linarith
  have hadj : ‖Δ.adjugate a b‖ ≤ (c.factorial : ℝ) * R ^ c := by
    rw [Matrix.adjugate_apply]
    have hbd : ∀ i j, (NormedField.toAbsoluteValue M) (Δ.updateRow b (Pi.single a 1) i j) ≤ R := by
      intro i j
      show ‖Δ.updateRow b (Pi.single a 1) i j‖ ≤ R
      by_cases hi : i = b
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp [hR] <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact hΔ i j
    have h := Matrix.det_le (abv := NormedField.toAbsoluteValue M) hbd
    change ‖_‖ ≤ _ at h
    rw [nsmul_eq_mul, Fintype.card_fin] at h
    exact h
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv]
  have hinv : ‖Δ.det‖⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ hdet
  calc ‖Δ.det‖⁻¹ * ‖Δ.adjugate a b‖ ≤ δ₀⁻¹ * ((c.factorial : ℝ) * R ^ c) :=
        mul_le_mul hinv hadj (norm_nonneg _) (by positivity)
    _ = (c.factorial : ℝ) * R ^ c / δ₀ := by ring

/-- L7-e helper (polynomial evaluation bound, ultrametric). If every coordinate of `a` has
norm `≤ B` (`1 ≤ B`), then `‖aeval a f‖ ≤ B ^ deg f`: the coefficients of `f` lie in `𝔽`, which
have norm `≤ 1` in `M`, and the norm is ultrametric. -/
theorem l7e_aeval_norm {n : ℕ} (f : MvPolynomial (Fin n) 𝔽) (a : Fin n → M) {B : ℝ}
    (hB : 1 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) :
    ‖aeval a f‖ ≤ B ^ f.totalDegree := by
  have hB0 : 0 ≤ B := by linarith
  have hcoef : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    set x := ‖algebraMap 𝔽 M c‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hxq : x ^ Fintype.card 𝔽 = x := by
      rw [hx, ← norm_pow, ← map_pow, FiniteField.pow_card]
    by_contra hlt
    push_neg at hlt
    have h2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card (α := 𝔽)
    have h3 : x ^ 2 ≤ x ^ Fintype.card 𝔽 := pow_le_pow_right₀ hlt.le h2
    nlinarith [mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x - 1)]
  rw [aeval_def, eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro d hd
  rw [norm_mul]
  have h1 : ‖algebraMap 𝔽 M (f.coeff d)‖ ≤ 1 := hcoef _
  have h2 : ‖∏ i ∈ d.support, a i ^ d i‖ ≤ B ^ (d.sum fun _ e => e) := by
    calc ‖∏ i ∈ d.support, a i ^ d i‖ = ∏ i ∈ d.support, ‖a i‖ ^ d i := by
          simp [norm_prod, norm_pow]
      _ ≤ ∏ i ∈ d.support, B ^ d i := by
          gcongr with i hi
          exact ha i
      _ = B ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = B ^ (d.sum fun _ e => e) := rfl
  calc ‖algebraMap 𝔽 M (f.coeff d)‖ * ‖∏ i ∈ d.support, a i ^ d i‖
      ≤ 1 * B ^ (d.sum fun _ e => e) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = B ^ (d.sum fun _ e => e) := one_mul _
    _ ≤ B ^ f.totalDegree := pow_le_pow_right₀ hB (le_totalDegree hd)

/-- L7-e helper (degree of a partial derivative). -/
theorem l7e_pderiv_deg {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) 𝔽) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun v hv => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hv)
  have hle : v - Finsupp.single i 1 ≤ v := by
    intro j
    simp [Finsupp.tsub_apply]
  exact Finsupp.degree_mono hle

/-- L7-e helper (arithmetic, free ultrafilter version of `l7e_poly_mul`). The freeness
hypothesis is needed: for the principal ultrafilter at `1`, the constant `1` is polynomially
bounded but `(1 + 1) * 1 = 2` is not. -/
theorem l7e_poly_mul_of_free (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (f g : ℕ → ℕ)
    (hf : PolyBounded 𝒰 f) (hg : PolyBounded 𝒰 g) :
    PolyBounded 𝒰 (fun ℓ => (f ℓ + 1) * g ℓ) := by
  have h1 : PolyBounded 𝒰 (fun _ => 1) := ⟨0, Filter.Eventually.of_forall fun ℓ => by simp⟩
  exact PolyBounded.mul (PolyBounded.add h𝒰 hf h1) hg


/-- L7-e helper (arithmetic, free ultrafilter version of `l7e_moderate`). The freeness
hypothesis is needed: for the principal ultrafilter at `1`, with `e = 1`, `K = 2`, `c = 1`,
`C₃ = 0`, the quantity is `2 ‖θ‖`, which is not `≤ ‖θ‖`. -/
theorem l7e_moderate_of_free (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (K : ℝ) (hK : 1 ≤ K) (c : ℕ)
    (e : ℕ → ℕ) (he : PolyBounded 𝒰 e) (C₃ : ℕ) :
    Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => (c.factorial : ℝ) * (K ^ e ℓ) ^ c / ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃))) := by
  set b : ℝ := ‖Gf.θ‖ with hbdef
  have hb : 1 < b := Gf.one_lt_norm_theta
  have hb0 : 0 < b := by linarith
  have hf1 : (1 : ℝ) ≤ (c.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero c)
  set A : ℝ := (c.factorial : ℝ) * K ^ c with hAdef
  have hK' : 1 ≤ K ^ c := one_le_pow₀ hK
  have hA1 : 1 ≤ A := by
    rw [hAdef]
    exact one_le_mul_of_one_le_of_one_le hf1 hK'
  set α : ℝ := Real.logb b A with hαdef
  have hα0 : 0 ≤ α := Real.logb_nonneg hb hA1
  have hAα : b ^ α = A := Real.rpow_logb hb0 hb.ne' (by linarith)
  obtain ⟨Ce, hCe⟩ := he
  set m : ℕ := max Ce C₃ with hm
  obtain ⟨N, hN⟩ := exists_nat_ge α
  refine ⟨m + 1, ?_⟩
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 2 * N + 2 ≤ ℓ :=
    h𝒰 (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop _)
  filter_upwards [hCe, hge] with ℓ hℓe hℓN
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
    have : 1 ≤ ℓ := by omega
    exact_mod_cast this
  have hℓN' : (2 * N + 2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓN
  set P : ℝ := (ℓ : ℝ) ^ m with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hℓ1
  have he' : (e ℓ : ℝ) ≤ P := by
    have h1 : (e ℓ : ℝ) ≤ (ℓ : ℝ) ^ Ce := by exact_mod_cast hℓe
    exact h1.trans (pow_le_pow_right₀ hℓ1 (le_max_left _ _))
  have hC3 : (ℓ : ℝ) ^ C₃ ≤ P := pow_le_pow_right₀ hℓ1 (le_max_right _ _)
  have hA_bd : (c.factorial : ℝ) * (K ^ e ℓ) ^ c ≤ A ^ (e ℓ + 1) := by
    have h1 : (K ^ e ℓ) ^ c = (K ^ c) ^ e ℓ := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (K ^ c) ^ e ℓ ≤ A ^ e ℓ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hAdef]
      exact le_mul_of_one_le_left (by positivity) hf1
    have h3 : (c.factorial : ℝ) ≤ A := by
      rw [hAdef]
      exact le_mul_of_one_le_right (by positivity) hK'
    calc (c.factorial : ℝ) * (K ^ e ℓ) ^ c = (c.factorial : ℝ) * (K ^ c) ^ e ℓ := by rw [h1]
      _ ≤ A * A ^ e ℓ := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = A ^ (e ℓ + 1) := by ring
  have hq : (c.factorial : ℝ) * (K ^ e ℓ) ^ c / b ^ (-((ℓ : ℝ) ^ C₃)) =
      (c.factorial : ℝ) * (K ^ e ℓ) ^ c * b ^ ((ℓ : ℝ) ^ C₃) := by
    rw [Real.rpow_neg hb0.le, div_inv_eq_mul]
  have hpow : b ^ (α * ((e ℓ : ℝ) + 1)) = A ^ (e ℓ + 1) := by
    rw [Real.rpow_mul hb0.le, hAα]
    rw [show ((e ℓ : ℝ) + 1) = ((e ℓ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hbound : (c.factorial : ℝ) * (K ^ e ℓ) ^ c * b ^ ((ℓ : ℝ) ^ C₃) ≤
      b ^ (α * ((e ℓ : ℝ) + 1) + (ℓ : ℝ) ^ C₃) := by
    rw [Real.rpow_add hb0, hpow]
    exact mul_le_mul_of_nonneg_right hA_bd (Real.rpow_nonneg hb0.le _)
  have hpow_succ : (ℓ : ℝ) ^ (m + 1) = (ℓ : ℝ) * P := by
    rw [hP, pow_succ, mul_comm]
  have hexp : α * ((e ℓ : ℝ) + 1) + (ℓ : ℝ) ^ C₃ ≤ (ℓ : ℝ) ^ (m + 1) := by
    have h1 : α * ((e ℓ : ℝ) + 1) ≤ (N : ℝ) * (2 * P) := by
      have h2 : (e ℓ : ℝ) + 1 ≤ 2 * P := by linarith
      calc α * ((e ℓ : ℝ) + 1) ≤ (N : ℝ) * ((e ℓ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ ≤ (N : ℝ) * (2 * P) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : (2 * N + 1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    have h4 : (2 * N + 1 : ℝ) * P ≤ (ℓ : ℝ) * P :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    rw [hpow_succ]
    nlinarith
  show (c.factorial : ℝ) * (K ^ e ℓ) ^ c / b ^ (-((ℓ : ℝ) ^ C₃)) ≤ b ^ ((ℓ : ℝ) ^ (m + 1))
  rw [hq]
  exact hbound.trans (Real.rpow_le_rpow_of_exponent_le hb.le hexp)


/-- L7-e2 helper (degree of a substitution `aeval g P`, copy of the private `Chain` lemma). -/
private lemma l7e2_totalDegree_aeval {σ τ : Type*} [Fintype σ]
    (g : σ → MvPolynomial τ 𝔽) (B : ℕ)
    (P : MvPolynomial σ 𝔽) (hg : ∀ i, (g i).totalDegree ≤ B) :
    (aeval g P).totalDegree ≤ B * P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc0 : (algebraMap 𝔽 (MvPolynomial τ 𝔽) (P.coeff d)).totalDegree = 0 := by
    change (MvPolynomial.C _).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hc0, zero_add]
  have hprod_eq : (∏ i : σ, g i ^ d i) = ∏ i ∈ d.support, g i ^ d i :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  rw [hprod_eq]
  have hprod : (∏ i ∈ d.support, g i ^ d i).totalDegree ≤ B * ∑ i ∈ d.support, d i := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * B :=
          Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
      _ = B * ∑ i ∈ d.support, d i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum : ∑ i ∈ d.support, d i ≤ P.totalDegree := by
    have h1 : ∑ i ∈ d.support, d i = d.sum fun _ e => e := rfl
    rw [h1]
    exact MvPolynomial.le_totalDegree hd
  exact hprod.trans (Nat.mul_le_mul_left _ hsum)

/-- L7-e2 helper (`totalDegree (powY J f) ≤ (J+1) * deg f`). -/
private lemma l7e2_powY_totalDegree (S : FrobSystem 𝔽) (J : ℕ) (f : MvPolynomial (Fin S.NN) 𝔽) :
    (S.powY J f).totalDegree ≤ (J + 1) * f.totalDegree := by
  unfold FrobSystem.powY
  refine (l7e2_totalDegree_aeval _ (J + 1) f fun i => ?_)
  split_ifs
  · rw [MvPolynomial.totalDegree_X]; omega
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]; omega

/-- L7-e2 helper (degree of a determinant with entries of degree `≤ d`). -/
lemma l7e2_det_totalDegree {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}
    (A : Matrix ι ι (MvPolynomial σ 𝔽)) (d : ℕ) (h : ∀ a b, (A a b).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun σp _ => ?_
  have hterm : (Equiv.Perm.sign σp • ∏ i, A (σp i) i).totalDegree ≤ Fintype.card ι * d := by
    refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ Finset.univ, (A (σp i) i).totalDegree ≤ ∑ _i : ι, d :=
          Finset.sum_le_sum fun i _ => h _ _
      _ = Fintype.card ι * d := by simp [mul_comm]
  exact hterm

/-- L7-e helper (Gauss-point non-negligibility, the `𝔞`-step of `lem:control`). Some fixed
embedding `cols` of the `D - μ` columns, and some `C₁`, such that for `𝒰`-most `ℓ` some row choice
has the minor of `powY J P` at the Gauss point `𝔞 = frobPointK` of norm `> ‖θ‖^{-ℓ^{C₁}}`.
Proof sketch: `IsVerticalData.minor` gives `powY J det ∉ I(W ℓ)`; by pigeonhole over the finitely
many `cols`, one choice works for `𝒰`-most `ℓ`; if the norm at `𝔞` were `≤ ‖θ‖^{-ℓ^{C}}` for all
large `C`, then `IsApproxLoci.uniform_mem` (degree `≤ ℓ^C`, using `hJ`, `hn`, `hP`) would put
the polynomial in `I(W ℓ)`, a contradiction. -/
theorem l7e_gauss (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ}
    (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∃ (cols : Fin (S.D - μ) ↪ Fin S.D) (C₁ : ℕ), ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∃ rows : Fin (S.D - μ) → Fin (n ℓ),
        ‖aeval (frobPointK S amb η Gk)
          (S.powY (J ℓ) (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a)))))‖ >
          ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₁)) := by
  classical
  -- pigeonhole over the finitely many column embeddings
  have hcolEx : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ cols : Fin (S.D - μ) ↪ Fin S.D,
      ∃ rows : Fin (S.D - μ) → Fin (n ℓ),
      S.powY (J ℓ) (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a))))
        ∉ vanishingIdeal 𝔽 (W ℓ) := by
    filter_upwards [hvert] with ℓ hℓ
    obtain ⟨rows, cols, hmin⟩ := hℓ.minor
    exact ⟨cols, fun a => rows a, hmin⟩
  obtain ⟨cols, hcols⟩ := Ultrafilter.eventually_exists_iff.mp hcolEx
  obtain ⟨cJ, hJdeg⟩ := hJ
  obtain ⟨cP, hPdeg⟩ := hP
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  obtain ⟨C', hlarge⟩ := H'.W_loci.large (cJ + cP + 2)
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), max 2 (S.D - μ) ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  refine ⟨cols, C' + 1, ?_⟩
  filter_upwards [hcols, hJdeg, hPdeg, hlarge, hge] with ℓ hℓrows hJℓ hPℓ hlℓ hℓge
  obtain ⟨rows, hrows⟩ := hℓrows
  refine ⟨rows, ?_⟩
  have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left _ _) hℓge
  have hℓc : S.D - μ ≤ ℓ := le_trans (le_max_right _ _) hℓge
  -- degree bound for the minor
  set s : ℕ := Finset.univ.sup fun j => (P ℓ j).totalDegree with hs
  have hentry : ∀ a b, (pderiv (S.iY (cols b)) (P ℓ (rows a))).totalDegree ≤ s := by
    intro a b
    refine (l7e_pderiv_deg _ _).trans ?_
    exact Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ _)
  have hdet : (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a)))).totalDegree
      ≤ (S.D - μ) * s := by
    have := l7e2_det_totalDegree (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a))) s hentry
    simpa using this
  have hdeg : (S.powY (J ℓ) (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a))))).totalDegree
      ≤ ℓ ^ (cJ + cP + 2) := by
    refine (l7e2_powY_totalDegree S (J ℓ) _).trans ?_
    refine (Nat.mul_le_mul_left _ hdet).trans ?_
    have h1 : 1 ≤ ℓ ^ cJ := Nat.one_le_pow _ _ (by omega)
    have hJ1 : J ℓ + 1 ≤ ℓ ^ (cJ + 1) := by
      have h2 : J ℓ ≤ ℓ ^ cJ := hJℓ
      calc J ℓ + 1 ≤ ℓ ^ cJ + ℓ ^ cJ := by omega
        _ = 2 * ℓ ^ cJ := by ring
        _ ≤ ℓ * ℓ ^ cJ := Nat.mul_le_mul_right _ hℓ2
        _ = ℓ ^ (cJ + 1) := by ring
    have hs0 : s ≤ ℓ ^ cP := hPℓ
    have hd' : (S.D - μ) * s ≤ ℓ ^ (cP + 1) := by
      calc (S.D - μ) * s ≤ ℓ * ℓ ^ cP := Nat.mul_le_mul hℓc hs0
        _ = ℓ ^ (cP + 1) := by ring
    calc (J ℓ + 1) * ((S.D - μ) * s) ≤ ℓ ^ (cJ + 1) * ℓ ^ (cP + 1) := Nat.mul_le_mul hJ1 hd'
      _ = ℓ ^ (cJ + cP + 2) := by ring
  have hlow := hlℓ _ hdeg hrows
  have hℓR : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlt : -((ℓ : ℝ) ^ (C' + 1)) < -((ℓ : ℝ) ^ C') := by
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ C' := pow_pos (by linarith) _
    rw [pow_succ]
    nlinarith
  have hstrict : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 1))) < ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) :=
    Real.rpow_lt_rpow_of_exponent_lt hb hlt
  linarith

/-- L7-e2 helper (Frobenius orbit identity for `𝔽`-polynomials, copy of the private `Chain`
lemma `aeval_pow_char_mv`). If the `𝔽`-constants are fixed by the `p^k`-th power, then
`aeval (x^{p^k}) P = (aeval x P)^{p^k}`. -/
private lemma l7e2_aeval_pow_char {p k : ℕ} [CharP M p] [Fact p.Prime] {m : ℕ}
    (P : MvPolynomial (Fin m) 𝔽) (x : Fin m → M)
    (hfix : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ k) = algebraMap 𝔽 M c) :
    (MvPolynomial.aeval x P) ^ (p ^ k) =
      MvPolynomial.aeval (fun i => (x i) ^ (p ^ k)) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hfix a
  | add P Q ihP ihQ =>
      rw [map_add, map_add, add_pow_char_pow, ihP, ihQ]
  | mul_X P i ih =>
      rw [map_mul, map_mul, mul_pow, ih]
      simp only [MvPolynomial.aeval_X]

/-- L7-e2 helper (orbit identity, norm form, step (ii) of `l7e_slice`). For a `𝔽`-polynomial `P`
in the `NN` coordinates and `B = p^k` with `𝔽`-constants fixed by the `B`-th power, the norm of
`P` at the Frobenius-orbit point `x^B` is the `B`-th power of its norm at `x`. This is the only
part of the orbit relation proved so far: the comparison of the orbit point with the marked fibre
point is NOT an identity (see the `l7e_slice` docstring and the L7-e2 report). -/
lemma l7e2_orbit_norm {p k : ℕ} [CharP M p] [Fact p.Prime] {m : ℕ}
    (P : MvPolynomial (Fin m) 𝔽) (x : Fin m → M)
    (hfix : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ k) = algebraMap 𝔽 M c) :
    ‖MvPolynomial.aeval (fun i => (x i) ^ (p ^ k)) P‖ =
      ‖MvPolynomial.aeval x P‖ ^ (p ^ k) := by
  rw [← l7e2_aeval_pow_char P x hfix, norm_pow]

/-- L7-e2 helper (interpolation `lem:interpolation`, step (i) of `l7e_slice`). The Gauss-norm
interpolation of `GaussField.interpolation`, for an arbitrary ultrametric target `M` with
isometric `ι : L →+* M`: the Gauss norm of an `L`-polynomial in `(t, z)` of bounded degrees is
bounded by its value at the `B`-th roots `δB` of the marking, for `B` a large power of `p`. -/
theorem l7e2_interp (Gf : GaussField 𝔽 L S.h) (p : ℕ) [Fact p.Prime] [CharP L p] :
    ∃ eL lL : ℕ, 1 ≤ eL ∧ (∃ k, lL = p ^ k) ∧
      ∀ (M' : Type*) [NormedField M'] [IsUltrametricDist M'] (ι : L →+* M')
        (_ : ∀ x, ‖ι x‖ = ‖x‖)
        (Q : MvPolynomial (Fin (S.h + 1)) L) (D E B : ℕ),
        (∀ μ ∈ Q.support, μ 0 ≤ D ∧ ∀ j : Fin S.h, μ j.succ ≤ E) →
        (∃ k, B = p ^ k) → eL * D < B → lL * (E + 1) ≤ B →
        ∀ δB : Fin (S.h + 1) → M', (∀ i, δB i ^ B = ι (Gf.marking i)) →
          gaussNormMv Q ≤ ‖eval₂ ι δB Q‖ ∧
            ‖eval₂ ι δB Q‖ ≤ ‖Gf.θ‖ ^ ((D : ℝ) / B) * gaussNormMv Q := by
  obtain ⟨eL, lL, h1, h2, h3⟩ := Gf.interpolation p
  exact ⟨eL, lL, h1, h2, fun M' _ _ ι hι Q D E B hQ hB hd hsep δB hδ =>
    h3 M' ι hι Q D E B hQ hB hd hsep δB hδ⟩

/-- L7 (level-`N` algebraic point of `lem:control`): the coordinates of `Φ^N(S(x))` as
polynomials in `x`, with the `Y`-block raised to the power `J` (the point at which the paper
evaluates `∂P_j/∂Y` with `Y` replaced by `Y^{[J]}`). -/
noncomputable def l7_algPt (S : FrobSystem 𝔽) (N J : ℕ) : Fin S.NN → MvPolynomial (Fin S.m) 𝔽 :=
  fun i => if (i : ℕ) < S.m + (S.h + 1) then S.orbitPoly N i else S.orbitPoly N i ^ J

/-- L7 (Jacobian of the level-`N` relations `Q_j(x, Z) = P_j(x^{[B]}, δ(x), A_N^{[J]} Z + b_N^{[J]})`
of `lem:control` in the error variables, by the chain rule):
`Dm_{j k} = ∑_i (∂P_j/∂Y_i)(Φ^N S(x), Y^{[J]}) · A_N(x, x₀)_{i k}^J`, a matrix of polynomials in
`x` (`x₀ = x_{mark 0}`, which is `θ` on the marked fibre). -/
noncomputable def l7_DmPoly (S : FrobSystem 𝔽) (N J : ℕ) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) :
    Matrix (Fin n) (Fin S.D) (MvPolynomial (Fin S.m) 𝔽) :=
  fun j k => ∑ i, aeval (l7_algPt S N J) (pderiv (S.iY i) (P j)) *
    (((S.AN (Fintype.card 𝔽) N) i k).eval (MvPolynomial.X (S.mark 0))) ^ J

/-- L7-m1 helper (i): the level-`N` orbit substitution of `powY J g` is the level-`N` algebraic
point `l7_algPt`: `(Φ^N S)^{[J]}` on the `Y`-block. -/
private lemma l7m1_aeval_algPt (S : FrobSystem 𝔽) (N J : ℕ) (g : MvPolynomial (Fin S.NN) 𝔽) :
    aeval (S.orbitPoly N) (S.powY J g) = aeval (l7_algPt S N J) g := by
  classical
  have hfun : (fun i : Fin S.NN => aeval (S.orbitPoly N)
      (if (i : ℕ) < S.m + (S.h + 1) then (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽)
        else (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) ^ J)) =
      l7_algPt S N J := by
    funext i
    unfold l7_algPt
    split_ifs <;> simp
  unfold FrobSystem.powY
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hfun]

/-- L7-m1 helper (ii): the orbit image of the `powY J` of a minor of the vertical relations is the
corresponding minor of the level-`N` algebraic point (`AlgHom.map_det`). -/
private lemma l7m1_minor_orbit (S : FrobSystem 𝔽) (N J : ℕ) {n c : ℕ}
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) (rows : Fin c → Fin n) (cols : Fin c → Fin S.D) :
    aeval (S.orbitPoly N) (S.powY J (Matrix.det (Matrix.of fun a b => pderiv (S.iY (cols b)) (P (rows a))))) =
      (Matrix.of fun a b => aeval (l7_algPt S N J) (pderiv (S.iY (cols b)) (P (rows a)))).det := by
  rw [l7m1_aeval_algPt, AlgHom.map_det]
  rfl

/-- L7-m1 helper (iii): the second factor `(A_N(x, x₀)_{ik})^{[J]}` has determinant
`(det A_N)(x, x₀)^J` when `J` is a power of `ringChar 𝔽` (Frobenius is a ring map). -/
private lemma l7m1_detB (S : FrobSystem 𝔽) (q N J : ℕ) (hJ : ∃ k, J = ringChar 𝔽 ^ k) :
    (Matrix.of fun i k : Fin S.D => ((S.AN q N) i k).eval (MvPolynomial.X (S.mark 0)) ^ J).det =
      (S.detANx0 q N) ^ J := by
  classical
  obtain ⟨k, rfl⟩ := hJ
  haveI : Fact (ringChar 𝔽).Prime := ⟨CharP.char_is_prime 𝔽 (ringChar 𝔽)⟩
  let f : MvPolynomial (Fin S.m) 𝔽 →+* MvPolynomial (Fin S.m) 𝔽 :=
    iterateFrobenius (MvPolynomial (Fin S.m) 𝔽) (ringChar 𝔽) k
  let ev : Polynomial (MvPolynomial (Fin S.m) 𝔽) →+* MvPolynomial (Fin S.m) 𝔽 :=
    Polynomial.evalRingHom (MvPolynomial.X (S.mark 0))
  have h1 : (Matrix.of fun i j : Fin S.D => ((S.AN q N) i j).eval (MvPolynomial.X (S.mark 0)) ^
      (ringChar 𝔽 ^ k)) = f.mapMatrix ((S.AN q N).map ev) := by
    ext i j
    simp [f, ev, iterateFrobenius_def]
  have h3 : ((S.AN q N).map ev).det = S.detANx0 q N := (RingHom.map_det ev _).symm
  rw [h1, ← RingHom.map_det, h3, iterateFrobenius_def]

/-- L7-m1 helper (iv): `detANx0` is not in the vanishing ideal of an irreducible, mark-dominant
`V ⊆ X` (by (L1) for `N ≥ 1`; for `N = 0` the determinant is `1` and `V` is nonempty). -/
private lemma l7m1_detANx0_notMem (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (N : ℕ)
    (Vℓ : Set (Fin S.m → M)) (hsub : Vℓ ⊆ S.X amb η) (hirr : Var.IsIrredOver 𝔽 M Vℓ)
    (hdom : S.MarkDominant Vℓ) :
    S.detANx0 (Fintype.card 𝔽) N ∉ vanishingIdeal 𝔽 Vℓ := by
  intro hmem
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ Vℓ, aeval x (S.detANx0 (Fintype.card 𝔽) N) ≠ 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain ⟨x, hx⟩ := hirr.2.1
      refine ⟨x, hx, ?_⟩
      simp [FrobSystem.detANx0, FrobSystem.AN]
    · exact H'.adm.L1 N hN Vℓ hsub hirr hdom
  exact hne (mem_vanishingIdeal_iff.mp hmem x hx)

/-- Over a field, a `c × D` matrix of rank `c` has `c` columns forming an invertible
submatrix (injective column index). -/
private lemma l7m1_cols_det_ne_zero {K : Type*} [Field K] {c D : ℕ} (N : Matrix (Fin c) (Fin D) K)
    (hN : N.rank = c) :
    ∃ cols : Fin c → Fin D, Function.Injective cols ∧ (N.submatrix id cols).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent K (Set.range N.col)
  have htop : Submodule.span K b = ⊤ := by
    rw [hspan]
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hN, Module.finrank_fin_fun]
  have hfin : b.Finite := (Set.finite_range N.col).subset hbt
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = c := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    rw [Set.finrank, Subtype.range_coe, htop, finrank_top, Module.finrank_fin_fun] at h
    exact h
  let e : Fin c ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using fun k : Fin c => hbt (e k).2
  have hinj : Function.Injective f := by
    intro k k' h
    have h1 : ((e k : b) : Fin c → K) = ((e k' : b) : Fin c → K) := by
      rw [← hf k, ← hf k', h]
    exact e.injective (Subtype.ext h1)
  refine ⟨f, hinj, ?_⟩
  have hcol : ∀ k, (N.submatrix id f).col k = ((e k : b) : Fin c → K) := fun k => by
    rw [← hf k]
    rfl
  have hli' : LinearIndependent K (fun k => (N.submatrix id f).col k) := by
    simp_rw [hcol]
    exact hli.comp _ e.injective
  have hU : IsUnit (N.submatrix id f) := Matrix.linearIndependent_col_iff_isUnit.mp hli'
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)

/-- Over a field, right multiplication by an invertible `B` keeps the rank of `M1`, which is `c`
when some `c × c` minor of `M1` is nonzero. -/
private lemma l7m1_rank_mul {K : Type*} [Field K] {c D : ℕ} (M1 : Matrix (Fin c) (Fin D) K)
    (B : Matrix (Fin D) (Fin D) K) (cols₀ : Fin c → Fin D) (hB : B.det ≠ 0)
    (hM : (M1.submatrix id cols₀).det ≠ 0) : (M1 * B).rank = c := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [Matrix.rank_mul_eq_left_of_isUnit_det B M1 hBu]
  have h1 : (M1.submatrix id cols₀).rank = c := by
    have hu : IsUnit (M1.submatrix id cols₀) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  have h2 := Matrix.rank_submatrix_le M1 id cols₀
  have h3 : M1.rank ≤ c := (Matrix.rank_le_card_height M1).trans (by simp)
  omega

/-- L7-m1 helper (v), linear algebra over the prime `I` (sorried; the rank argument). Over the
fraction field of `R ⧸ I`, `rank (M1 * B) = rank M1 ≥ c` since `B` is invertible and some `c × c`
minor of `M1` at `cols₀` is nonzero; a rank-`c` matrix has `c` linearly independent columns, which
give an injective `cols` with nonzero `c × c` minor of `M1 * B`. -/
private lemma l7m1_linalg {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] {c D : ℕ}
    (M1 : Matrix (Fin c) (Fin D) R) (B : Matrix (Fin D) (Fin D) R) (cols₀ : Fin c → Fin D)
    (hB : B.det ∉ I) (hM : (M1.submatrix id cols₀).det ∉ I) :
    ∃ cols : Fin c → Fin D, Function.Injective cols ∧ ((M1 * B).submatrix id cols).det ∉ I := by
  classical
  let φ : R →+* FractionRing (R ⧸ I) :=
    (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)
  have hφ : ∀ r : R, φ r = 0 ↔ r ∈ I := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ I) (FractionRing (R ⧸ I)))
  have hdet : ∀ {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n R),
      φ X.det = (X.map φ).det := fun X => RingHom.map_det φ X
  have hdetB : (B.map φ).det ≠ 0 := by
    rw [← hdet]
    exact fun h => hB ((hφ _).mp h)
  have hMsub : ((M1.map φ).submatrix id cols₀).det ≠ 0 := by
    have e1 : (M1.map φ).submatrix id cols₀ = (M1.submatrix id cols₀).map φ := by
      ext i j
      rfl
    rw [e1, ← hdet]
    exact fun h => hM ((hφ _).mp h)
  have hrank := l7m1_rank_mul (M1.map φ) (B.map φ) cols₀ hdetB hMsub
  obtain ⟨cols, hinj, hdet'⟩ := l7m1_cols_det_ne_zero _ hrank
  refine ⟨cols, hinj, fun h => hdet' ?_⟩
  have hmap : ((M1 * B).submatrix id cols).map φ = (M1.map φ * B.map φ).submatrix id cols := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  have h2 : φ ((M1 * B).submatrix id cols).det = 0 := (hφ _).mpr h
  rw [hdet, hmap] at h2
  exact h2

/-- L7-m1 helper (vi): the degree of `powY J` of a minor of the vertical relations is
polynomially bounded (same computation as `l7e_gauss`, with `a := cJ + cP + 2`). -/
private lemma l7m1_minor_deg (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ}
    (J n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree))) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ (rows : Fin (S.D - μ) → Fin (n ℓ))
      (cols : Fin (S.D - μ) → Fin S.D),
      (S.powY (J ℓ) (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a))))).totalDegree
        ≤ ℓ ^ a := by
  classical
  obtain ⟨cJ, hJdeg⟩ := hJ
  obtain ⟨cP, hPdeg⟩ := hP
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), max 2 (S.D - μ) ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  refine ⟨cJ + cP + 2, by omega, ?_⟩
  filter_upwards [hJdeg, hPdeg, hge] with ℓ hJℓ hPℓ hℓge
  intro rows cols
  have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left _ _) hℓge
  have hℓc : S.D - μ ≤ ℓ := le_trans (le_max_right _ _) hℓge
  set s : ℕ := Finset.univ.sup fun j => (P ℓ j).totalDegree with hs
  have hentry : ∀ a b, (pderiv (S.iY (cols b)) (P ℓ (rows a))).totalDegree ≤ s := by
    intro a b
    refine (l7e_pderiv_deg _ _).trans ?_
    exact Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ _)
  have hdet : (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a)))).totalDegree
      ≤ (S.D - μ) * s := by
    have := l7e2_det_totalDegree (fun a b => pderiv (S.iY (cols b)) (P ℓ (rows a))) s hentry
    simpa using this
  refine (l7e2_powY_totalDegree S (J ℓ) _).trans ?_
  refine (Nat.mul_le_mul_left _ hdet).trans ?_
  have hJ1 : J ℓ + 1 ≤ ℓ ^ (cJ + 1) := by
    have h1 : 1 ≤ ℓ ^ cJ := Nat.one_le_pow _ _ (by omega)
    have h2 : J ℓ ≤ ℓ ^ cJ := hJℓ
    calc J ℓ + 1 ≤ ℓ ^ cJ + ℓ ^ cJ := by omega
      _ = 2 * ℓ ^ cJ := by ring
      _ ≤ ℓ * ℓ ^ cJ := Nat.mul_le_mul_right _ hℓ2
      _ = ℓ ^ (cJ + 1) := by ring
  have hd' : (S.D - μ) * s ≤ ℓ ^ (cP + 1) := by
    calc (S.D - μ) * s ≤ ℓ * ℓ ^ cP := Nat.mul_le_mul hℓc hPℓ
      _ = ℓ ^ (cP + 1) := by ring
  calc (J ℓ + 1) * ((S.D - μ) * s) ≤ ℓ ^ (cJ + 1) * ℓ ^ (cP + 1) := Nat.mul_le_mul hJ1 hd'
    _ = ℓ ^ (cJ + cP + 2) := by ring

/-- L7-m helper (a), the algebraic step of `lem:control`: for the `N` of `dimension_c`, some
`c × c` minor of the level-`N` Jacobian `l7_DmPoly` does not vanish on `V ℓ` (`c = D - μ`).
Route (paper): the minor `Δ` of `IsVerticalData.minor` is not in `I(W ℓ)`, so by `dimension_c`
`Δ ∘ Φ^N ∘ S ∉ I(V ℓ)`; this is the `(rows, cols₀)` minor of the first factor
`(∂P_j/∂Y_i)(l7_algPt)`. The second factor `A_N(x, x₀)^{(J)}` has determinant `(det A_N)^J`
(`J` a power of `p`, `IsVerticalData.powJ`) not in `I(V ℓ)` by (L1) (`V ℓ` is `𝔽`-irreducible, `⊆ X`, mark-dominant).
Over the domain `𝔽[x]/I(V ℓ)` the `rows`-submatrix of the product has rank `c`, so some
`(rows, cols)` minor is nonzero. -/
theorem l7m_notMem (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (hμ : μ ≤ S.D)
    (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∃ N : ℕ → ℕ, PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ (rows : Fin (S.D - μ) → Fin (n ℓ))
        (cols : Fin (S.D - μ) ↪ Fin S.D),
        (Matrix.of fun a b => l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b)).det ∉
          vanishingIdeal 𝔽 (V ℓ) := by
  classical
  obtain ⟨a, ha1, hdeg⟩ := l7m1_minor_deg H' (μ := μ) J n P hJ hP
  obtain ⟨N, -, hqN, hN⟩ := dimension_c H' a ha1
  refine ⟨N, hqN, ?_⟩
  filter_upwards [hN, hdeg, hvert, H'.V_loci.sub, H'.V_loci.irred, dimension_a H'] with
    ℓ hNℓ hdegℓ hvℓ hsub hirr hdim
  have hI : (vanishingIdeal 𝔽 (V ℓ)).IsPrime := hirr.2.2
  obtain ⟨rows₀, cols₀, hmin⟩ := hvℓ.minor
  let M1 : Matrix (Fin (S.D - μ)) (Fin S.D) (MvPolynomial (Fin S.m) 𝔽) :=
    Matrix.of fun a i => aeval (l7_algPt S (N ℓ) (J ℓ)) (pderiv (S.iY i) (P ℓ (rows₀ a)))
  let B : Matrix (Fin S.D) (Fin S.D) (MvPolynomial (Fin S.m) 𝔽) :=
    Matrix.of fun i k => ((S.AN (Fintype.card 𝔽) (N ℓ)) i k).eval (MvPolynomial.X (S.mark 0)) ^ J ℓ
  -- the first factor: the minor of the vertical relations, pushed to level `N`
  have hV : aeval (S.orbitPoly (N ℓ))
      (S.powY (J ℓ) (Matrix.det (Matrix.of fun a b => pderiv (S.iY (cols₀ b)) (P ℓ (rows₀ a))))) ∉
        vanishingIdeal 𝔽 (V ℓ) :=
    fun h => hmin (hNℓ _ (hdegℓ _ _) h)
  rw [l7m1_minor_orbit] at hV
  have hM : (M1.submatrix id cols₀).det ∉ vanishingIdeal 𝔽 (V ℓ) := hV
  -- the second factor: `det B = (det A_N)^J ∉ I(V ℓ)`
  have hdetB : B.det ∉ vanishingIdeal 𝔽 (V ℓ) := by
    intro h
    rw [show B.det = (S.detANx0 (Fintype.card 𝔽) (N ℓ)) ^ J ℓ from
      l7m1_detB S (Fintype.card 𝔽) (N ℓ) (J ℓ) hvℓ.powJ] at h
    exact l7m1_detANx0_notMem H' (N ℓ) (V ℓ) hsub hirr hdim.2.2
      (hI.mem_of_pow_mem _ h)
  obtain ⟨cols, hinj, hcols⟩ := l7m1_linalg (vanishingIdeal 𝔽 (V ℓ)) M1 B cols₀ hdetB hM
  refine ⟨⇑rows₀, ⟨cols, hinj⟩, ?_⟩
  have hmat : (Matrix.of fun a b => l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows₀ a) ((⟨cols, hinj⟩ : Fin (S.D - μ) ↪ Fin S.D) b)) =
      (M1 * B).submatrix id cols := by
    ext a b
    simp [l7_DmPoly, M1, B, Matrix.mul_apply]
  rw [hmat]
  exact hcols

private lemma l7m2_aeval_deg {σ τ : Type*} [Fintype σ]
    (g : σ → MvPolynomial τ 𝔽) (B : ℕ)
    (P : MvPolynomial σ 𝔽) (hg : ∀ i, (g i).totalDegree ≤ B) :
    (aeval g P).totalDegree ≤ B * P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc0 : (algebraMap 𝔽 (MvPolynomial τ 𝔽) (P.coeff d)).totalDegree = 0 := by
    change (MvPolynomial.C _).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hc0, zero_add]
  have hprod_eq : (∏ i : σ, g i ^ d i) = ∏ i ∈ d.support, g i ^ d i :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  rw [hprod_eq]
  have hprod : (∏ i ∈ d.support, g i ^ d i).totalDegree ≤ B * ∑ i ∈ d.support, d i := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * B :=
          Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
      _ = B * ∑ i ∈ d.support, d i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum : ∑ i ∈ d.support, d i ≤ P.totalDegree := by
    have h1 : ∑ i ∈ d.support, d i = d.sum fun _ e => e := rfl
    rw [h1]
    exact MvPolynomial.le_totalDegree hd
  exact hprod.trans (Nat.mul_le_mul_left _ hsum)

/-- degree drop under `pderiv`: `deg(∂_i f) ≤ deg f - 1`. -/
private lemma l7m2_pderiv_deg {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) 𝔽) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv => ?_)
  rw [pderiv_monomial]
  by_cases hvi : v i = 0
  · simp [hvi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ v := (Finsupp.single_le_iff).mpr (by omega)
    have hcancel : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
    have hdeg : (v - Finsupp.single i 1).sum (fun _ e => e) + 1 = v.sum (fun _ e => e) := by
      calc (v - Finsupp.single i 1).sum (fun _ e => e) + 1
          = (v - Finsupp.single i 1).sum (fun _ e => e) +
              (Finsupp.single i 1).sum (fun _ e => e) := by
            rw [Finsupp.sum_single_index rfl]
        _ = ((v - Finsupp.single i 1) + Finsupp.single i 1).sum (fun _ e => e) :=
            (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
        _ = v.sum (fun _ e => e) := by rw [hcancel]
    have hv' : v.sum (fun _ e => e) ≤ f.totalDegree := le_totalDegree hv
    have hgoal : (v - Finsupp.single i 1).sum (fun x => id) = (v - Finsupp.single i 1).sum (fun _ e => e) := rfl
    rw [hgoal]
    omega

/-- weighted degree of a polynomial in `t` with coefficients in `𝔽[x]`. -/
noncomputable def l7m2_wd {m : ℕ} (p : Polynomial (MvPolynomial (Fin m) 𝔽)) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup fun d => (p.coeff d).totalDegree + d

private lemma l7m2_eval_map_deg {m : ℕ} (φ : MvPolynomial (Fin m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽)
    (B : ℕ) (hB : 1 ≤ B)
    (hφ : ∀ c, (φ c).totalDegree ≤ B * c.totalDegree) (x0 : Fin m)
    (p : Polynomial (MvPolynomial (Fin m) 𝔽)) :
    ((p.map φ.toRingHom).eval (MvPolynomial.X x0)).totalDegree ≤ B * l7m2_wd p := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.X x0 ^ d : MvPolynomial (Fin m) 𝔽).totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]; omega
  have h2 : (p.coeff d).totalDegree + d ≤ l7m2_wd p :=
    Finset.le_sup (f := fun d => (p.coeff d).totalDegree + d) hd
  have h3 : d ≤ B * d := Nat.le_mul_of_pos_left d (by omega)
  calc (φ.toRingHom (p.coeff d)).totalDegree + (MvPolynomial.X x0 ^ d).totalDegree
      ≤ B * (p.coeff d).totalDegree + d := Nat.add_le_add (hφ _) h1
    _ ≤ B * ((p.coeff d).totalDegree + d) := by rw [Nat.mul_add]; omega
    _ ≤ B * l7m2_wd p := Nat.mul_le_mul_left _ h2

set_option maxHeartbeats 1000000 in
/-- the coefficient degrees of `A_N` evaluated at `t = x_0` grow at most like `q^N`. -/
lemma l7m2_AN_deg (S : FrobSystem 𝔽) :
    ∃ K : ℕ, ∀ N i k,
      ((S.AN (Fintype.card 𝔽) N i k).eval (MvPolynomial.X (S.mark 0))).totalDegree + K ≤
        K * Fintype.card 𝔽 ^ N := by
  classical
  have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  obtain ⟨K, hA⟩ : ∃ K : ℕ, ∀ i k, l7m2_wd (S.A i k) ≤ K :=
    ⟨Finset.univ.sup fun ik : Fin S.D × Fin S.D => l7m2_wd (S.A ik.1 ik.2), fun i k =>
      Finset.le_sup (f := fun ik : Fin S.D × Fin S.D => l7m2_wd (S.A ik.1 ik.2))
        (Finset.mem_univ (i, k))⟩
  refine ⟨K, fun N => ?_⟩
  induction N with
  | zero =>
    intro i k
    by_cases hik : i = k
    · subst hik; simp [FrobSystem.AN]
    · simp [FrobSystem.AN, Matrix.one_apply, hik]
  | succ N ih =>
    intro i k
    have hpow : 2 * Fintype.card 𝔽 ^ N ≤ Fintype.card 𝔽 ^ (N + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hq
    have hsum : (∑ l, (Polynomial.map (S.powSubst (Fintype.card 𝔽 ^ N)).toRingHom (S.A i l)).eval
        (MvPolynomial.X (S.mark 0)) * (S.AN (Fintype.card 𝔽) N l k).eval
          (MvPolynomial.X (S.mark 0))).totalDegree ≤ K * Fintype.card 𝔽 ^ (N + 1) - K := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := l7m2_eval_map_deg (S.powSubst (Fintype.card 𝔽 ^ N)) (Fintype.card 𝔽 ^ N)
        (Nat.one_le_pow _ _ (by omega))
        (fun c => by
          change (MvPolynomial.aeval (fun i => MvPolynomial.X i ^ (Fintype.card 𝔽 ^ N)) c).totalDegree ≤ _
          refine l7m2_aeval_deg _ _ _ (fun i => ?_)
          calc (MvPolynomial.X i ^ (Fintype.card 𝔽 ^ N) : MvPolynomial (Fin S.m) 𝔽).totalDegree
              ≤ Fintype.card 𝔽 ^ N * (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ = Fintype.card 𝔽 ^ N := by rw [MvPolynomial.totalDegree_X, mul_one]) (S.mark 0) (S.A i l)
      have h2 := ih l k
      have h1' : ((Polynomial.map (S.powSubst (Fintype.card 𝔽 ^ N)).toRingHom (S.A i l)).eval
          (MvPolynomial.X (S.mark 0))).totalDegree ≤ Fintype.card 𝔽 ^ N * K :=
        h1.trans (Nat.mul_le_mul_left _ (hA i l))
      have hK2 : K * (2 * Fintype.card 𝔽 ^ N) ≤ K * Fintype.card 𝔽 ^ (N + 1) :=
        Nat.mul_le_mul_left K hpow
      apply Nat.le_sub_of_add_le
      linarith
    have hent : ((S.AN (Fintype.card 𝔽) (N + 1) i k).eval (MvPolynomial.X (S.mark 0))).totalDegree
        = (∑ l, (Polynomial.map (S.powSubst (Fintype.card 𝔽 ^ N)).toRingHom (S.A i l)).eval
          (MvPolynomial.X (S.mark 0)) * (S.AN (Fintype.card 𝔽) N l k).eval
            (MvPolynomial.X (S.mark 0))).totalDegree := by
      congr 1
      simp only [FrobSystem.AN, Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul]
    rw [hent]
    have hK1 : K ≤ K * Fintype.card 𝔽 ^ (N + 1) := Nat.le_mul_of_pos_right K (by positivity)
    generalize hX : K * Fintype.card 𝔽 ^ (N + 1) = X at hsum hK1 ⊢
    omega

lemma l7m2_entry_deg (S : FrobSystem 𝔽) (cc : ℕ) (hcc : 1 ≤ cc)
    (hA : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc)
    (hb : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) (hy : ∀ i, (S.y i).totalDegree ≤ cc)
    (K : ℕ) (hK : ∀ N i k,
      ((S.AN (Fintype.card 𝔽) N i k).eval (MvPolynomial.X (S.mark 0))).totalDegree + K ≤
        K * Fintype.card 𝔽 ^ N)
    (N J s : ℕ) {n : ℕ} (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (hP : ∀ j, (P j).totalDegree ≤ s) (j : Fin n) (k : Fin S.D) :
    (l7_DmPoly S N J P j k).totalDegree ≤
      (J + 1) * (4 * cc ^ 2 * Fintype.card 𝔽 ^ N) * (s - 1) +
        J * (K * Fintype.card 𝔽 ^ N - K) := by
  have hO : ∀ i, (S.orbitPoly N i).totalDegree ≤ 4 * cc ^ 2 * Fintype.card 𝔽 ^ N := by
    intro i
    have := S.totalDegree_aeval_orbitPoly_le cc hcc hA hb hy N (MvPolynomial.X i)
    simpa [MvPolynomial.aeval_X, MvPolynomial.totalDegree_X] using this
  have halg : ∀ i : Fin S.NN, (l7_algPt S N J i).totalDegree ≤
      (J + 1) * (4 * cc ^ 2 * Fintype.card 𝔽 ^ N) := by
    intro i
    unfold l7_algPt
    split_ifs
    · exact (hO i).trans (Nat.le_mul_of_pos_left _ (by omega))
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact (Nat.mul_le_mul_left _ (hO i)).trans (Nat.mul_le_mul_right _ (Nat.le_succ J))
  have hterm : ∀ i : Fin S.D,
      (aeval (l7_algPt S N J) (pderiv (S.iY i) (P j)) *
        ((S.AN (Fintype.card 𝔽) N i k).eval (MvPolynomial.X (S.mark 0))) ^ J).totalDegree ≤
      (J + 1) * (4 * cc ^ 2 * Fintype.card 𝔽 ^ N) * (s - 1) +
        J * (K * Fintype.card 𝔽 ^ N - K) := by
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (l7m2_aeval_deg _ _ _ halg).trans
        (Nat.mul_le_mul_left _ ((l7m2_pderiv_deg _ _).trans (Nat.sub_le_sub_right (hP j) 1)))
    · refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
      exact Nat.le_sub_of_add_le (hK N i k)
  unfold l7_DmPoly
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hterm i)

private lemma l7m2_det_deg (S : FrobSystem 𝔽) (cc : ℕ) (hcc : 1 ≤ cc)
    (hA : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc)
    (hb : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) (hy : ∀ i, (S.y i).totalDegree ≤ cc)
    (K : ℕ) (hK : ∀ N i k,
      ((S.AN (Fintype.card 𝔽) N i k).eval (MvPolynomial.X (S.mark 0))).totalDegree + K ≤
        K * Fintype.card 𝔽 ^ N)
    (N J s : ℕ) {n r : ℕ} (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (hP : ∀ j, (P j).totalDegree ≤ s) (rows : Fin r → Fin n) (cols : Fin r → Fin S.D) :
    (Matrix.of fun a b => l7_DmPoly S N J P (rows a) (cols b)).det.totalDegree ≤
      r * ((J + 1) * (4 * cc ^ 2 * Fintype.card 𝔽 ^ N) * (s - 1) +
        J * (K * Fintype.card 𝔽 ^ N - K)) := by
  have := l7e2_det_totalDegree (Matrix.of fun a b => l7_DmPoly S N J P (rows a) (cols b)) _
    (fun a b => l7m2_entry_deg S cc hcc hA hb hy K hK N J s P hP (rows a) (cols b))
  simpa using this


/-- L7-m helper (b): the minors of `l7_DmPoly` have polynomially bounded degree when `q^N`,
`J`, `n` and `deg P` are polynomially bounded (degrees of `orbitPoly N` grow like `q^N`). -/
theorem l7m_deg {μ : ℕ} (N J n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hN : PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ))
    (hJ : PolyBounded 𝒰 J) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree))) :
    ∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ (rows : Fin (S.D - μ) → Fin (n ℓ))
      (cols : Fin (S.D - μ) → Fin S.D),
      (Matrix.of fun a b => l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b)).det.totalDegree ≤
        ℓ ^ C := by
  obtain ⟨sA, hsA⟩ : ∃ s : ℕ, ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun ik : Fin S.D × Fin S.D =>
      (S.liftXT (S.A ik.1 ik.2)).totalDegree).bddAbove
    exact ⟨s, fun i k => hs ⟨(i, k), rfl⟩⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ℕ, ∀ i, (S.liftXT (S.b i)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨sY, hsY⟩ : ∃ s : ℕ, ∀ i, (S.y i).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.y i).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨cc, hcc, hA, hb, hy⟩ : ∃ cc : ℕ, 1 ≤ cc ∧ (∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc) ∧
      (∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) ∧ (∀ i, (S.y i).totalDegree ≤ cc) :=
    ⟨1 + sA + sB + sY, by omega, fun i k => (hsA i k).trans (by omega),
      fun i => (hsB i).trans (by omega), fun i => (hsY i).trans (by omega)⟩
  obtain ⟨K, hK⟩ := l7m2_AN_deg S
  obtain ⟨CN, hCN⟩ := hN
  obtain ⟨CJ, hCJ⟩ := hJ
  obtain ⟨CP, hCP⟩ := hP
  refine ⟨S.D + (CJ + 1) + (4 * cc ^ 2 + K) + (CP + 1) + CN, ?_⟩
  filter_upwards [hCN, hCJ, hCP] with ℓ h1 h2 h3
  intro rows cols
  have hdet := l7m2_det_deg S cc hcc hA hb hy K hK (N ℓ) (J ℓ)
    (Finset.univ.sup fun j => (P ℓ j).totalDegree) (P ℓ)
    (fun j => Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ j)) rows cols
  have hXpos : 1 ≤ Fintype.card 𝔽 ^ N ℓ := Nat.one_le_pow _ _ Fintype.card_pos
  generalize hX : Fintype.card 𝔽 ^ N ℓ = X at hdet h1 hXpos
  generalize hJl : J ℓ = Jv at hdet h2
  generalize hsl : (Finset.univ.sup fun j => (P ℓ j).totalDegree) = s at hdet h3
  have hr : S.D - μ ≤ S.D := Nat.sub_le _ _
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · -- `ℓ ∈ {0, 1}`: the bounds force `X = 1` and `s ≤ 1`, so every entry has degree `0`
    have hX1 : X ≤ 1 := h1.trans (pow_le_one₀ (Nat.zero_le ℓ) (by omega))
    have hXeq : X = 1 := by omega
    have hs1 : s ≤ 1 := h3.trans (pow_le_one₀ (Nat.zero_le ℓ) (by omega))
    have hs0 : s - 1 = 0 := by omega
    subst hXeq
    have h0 : (S.D - μ) * ((Jv + 1) * (4 * cc ^ 2 * 1) * (s - 1) + Jv * (K * 1 - K)) = 0 := by
      rw [hs0]; simp
    exact (hdet.trans h0.le).trans (Nat.zero_le _)
  · have hpow_ge : ∀ a : ℕ, a ≤ ℓ ^ a := fun a => (Nat.lt_pow_self (by omega : 1 < ℓ)).le
    have hJ1 : Jv + 1 ≤ ℓ ^ (CJ + 1) := by
      have : 1 ≤ ℓ ^ CJ := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; nlinarith
    have hs1 : s + 1 ≤ ℓ ^ (CP + 1) := by
      have : 1 ≤ ℓ ^ CP := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; nlinarith
    have hMle : 4 * cc ^ 2 + K ≤ ℓ ^ (4 * cc ^ 2 + K) := hpow_ge _
    have hSle : S.D ≤ ℓ ^ S.D := hpow_ge _
    have hX' : X ≤ ℓ ^ CN := h1
    have inner : (Jv + 1) * (4 * cc ^ 2 * X) * (s - 1) + Jv * (K * X - K) ≤
        (Jv + 1) * (4 * cc ^ 2 + K) * (s + 1) * X := by
      have a1 : (Jv + 1) * (4 * cc ^ 2 * X) * (s - 1) ≤ (Jv + 1) * (4 * cc ^ 2 * X) * (s + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have a2 : Jv * (K * X - K) ≤ Jv * (K * X) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have a3 : Jv * (K * X) ≤ (Jv + 1) * (s + 1) * (K * X) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have a4 : (Jv + 1) * (4 * cc ^ 2 * X) * (s + 1) + (Jv + 1) * (s + 1) * (K * X) =
          (Jv + 1) * (4 * cc ^ 2 + K) * (s + 1) * X := by ring
      linarith
    refine le_trans hdet ?_
    calc (S.D - μ) * ((Jv + 1) * (4 * cc ^ 2 * X) * (s - 1) + Jv * (K * X - K))
        ≤ S.D * ((Jv + 1) * (4 * cc ^ 2 + K) * (s + 1) * X) :=
          Nat.mul_le_mul hr inner
      _ ≤ ℓ ^ S.D * (ℓ ^ (CJ + 1) * ℓ ^ (4 * cc ^ 2 + K) * ℓ ^ (CP + 1) * ℓ ^ CN) := by
          gcongr
      _ = ℓ ^ (S.D + (CJ + 1) + (4 * cc ^ 2 + K) + (CP + 1) + CN) := by ring

private lemma l7m_coeff_norm_le (c : 𝔽) : ‖algebraMap 𝔽 M c‖ ≤ 1 := by
  set x := ‖algebraMap 𝔽 M c‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hxq : x ^ Fintype.card 𝔽 = x := by
    rw [hx, ← norm_pow, ← map_pow, FiniteField.pow_card]
  by_contra hlt
  push_neg at hlt
  have h2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card (α := 𝔽)
  have h3 : x ^ 2 ≤ x ^ Fintype.card 𝔽 := pow_le_pow_right₀ hlt.le h2
  nlinarith [mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x - 1)]

private lemma l7m_pow_diff {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D) {a b : M}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hab : ‖a - b‖ ≤ D) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ R ^ k * D := by
  induction k with
  | zero => simp [hD]
  | succ k ih =>
    have hbk : ‖b ^ k‖ ≤ R ^ k := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb k
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ k - b ^ k‖ ≤ R * (R ^ k * D) :=
            mul_le_mul ha ih (norm_nonneg _) (by linarith)
        _ = R ^ (k + 1) * D := by ring
    · rw [norm_mul]
      calc ‖a - b‖ * ‖b ^ k‖ ≤ D * R ^ k := mul_le_mul hab hbk (norm_nonneg _) hD
        _ ≤ D * R ^ (k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ k)) hD
        _ = R ^ (k + 1) * D := by ring

private lemma l7m_prod_diff {ι : Type*} [DecidableEq ι] {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    {x y : ι → M} (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hxy : ∀ i, ‖x i - y i‖ ≤ D)
    (g : ι → ℕ) (s : Finset ι) :
    ‖(∏ i ∈ s, x i ^ g i) - ∏ i ∈ s, y i ^ g i‖ ≤ R ^ (∑ i ∈ s, g i) * D := by
  have hR0 : 0 ≤ R := by linarith
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa : ‖x a ^ g a‖ ≤ R ^ g a := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx a) _
    have hyP : ‖∏ i ∈ s, y i ^ g i‖ ≤ R ^ (∑ i ∈ s, g i) := by
      rw [norm_prod]
      simp only [norm_pow]
      calc ∏ i ∈ s, ‖y i‖ ^ g i ≤ ∏ i ∈ s, R ^ g i := by
            gcongr with i hi
            exact hy i
        _ = R ^ (∑ i ∈ s, g i) := Finset.prod_pow_eq_pow_sum _ _ _
    have hpd : ‖x a ^ g a - y a ^ g a‖ ≤ R ^ g a * D :=
      l7m_pow_diff hR hD (hx a) (hy a) (hxy a) (g a)
    have hsplit : x a ^ g a * ∏ i ∈ s, x i ^ g i - y a ^ g a * ∏ i ∈ s, y i ^ g i =
        x a ^ g a * ((∏ i ∈ s, x i ^ g i) - ∏ i ∈ s, y i ^ g i) +
          (x a ^ g a - y a ^ g a) * ∏ i ∈ s, y i ^ g i := by ring
    rw [hsplit, pow_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x a ^ g a‖ * ‖(∏ i ∈ s, x i ^ g i) - ∏ i ∈ s, y i ^ g i‖
          ≤ R ^ g a * (R ^ (∑ i ∈ s, g i) * D) :=
            mul_le_mul hxa ih (norm_nonneg _) (pow_nonneg hR0 _)
        _ = R ^ g a * R ^ (∑ i ∈ s, g i) * D := by ring
    · rw [norm_mul]
      calc ‖x a ^ g a - y a ^ g a‖ * ‖∏ i ∈ s, y i ^ g i‖
          ≤ (R ^ g a * D) * R ^ (∑ i ∈ s, g i) :=
            mul_le_mul hpd hyP (norm_nonneg _) (mul_nonneg (pow_nonneg hR0 _) hD)
        _ = R ^ g a * R ^ (∑ i ∈ s, g i) * D := by ring

/-- L7-m helper (c), polynomial Lipschitz bound: for `f` over `𝔽` of total degree `≤ d` and
points `x, y` with coordinates of norm `≤ R` (`1 ≤ R`), `‖f(x) - f(y)‖ ≤ R^d · max_i ‖x_i - y_i‖`.
(Ultrametric; coefficients in `𝔽` have norm `≤ 1`; telescoping over coordinates.) -/
theorem l7m_lip {m : ℕ} (f : MvPolynomial (Fin m) 𝔽) (x y : Fin m → M) {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) :
    ‖aeval x f - aeval y f‖ ≤ R ^ f.totalDegree * ⨆ i, ‖x i - y i‖ := by
  classical
  have hD : 0 ≤ ⨆ i, ‖x i - y i‖ := Real.iSup_nonneg fun i => norm_nonneg _
  have hxy : ∀ i, ‖x i - y i‖ ≤ ⨆ i, ‖x i - y i‖ := fun i =>
    le_ciSup (f := fun i => ‖x i - y i‖) (Finite.bddAbove_range _) i
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (by linarith) _) hD) ?_
  intro d hd
  rw [← mul_sub, norm_mul]
  have h1 : ‖algebraMap 𝔽 M (f.coeff d)‖ ≤ 1 := l7m_coeff_norm_le _
  have h2 := l7m_prod_diff hR hD hx hy hxy (fun i => d i) d.support
  have hsum : ∑ i ∈ d.support, d i ≤ f.totalDegree := by
    have h1 : ∑ i ∈ d.support, d i = d.sum fun _ e => e := rfl
    rw [h1]
    exact le_totalDegree hd
  calc ‖algebraMap 𝔽 M (f.coeff d)‖ * ‖(∏ i ∈ d.support, x i ^ d i) - ∏ i ∈ d.support, y i ^ d i‖
      ≤ 1 * (R ^ (∑ i ∈ d.support, d i) * ⨆ i, ‖x i - y i‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = R ^ (∑ i ∈ d.support, d i) * ⨆ i, ‖x i - y i‖ := one_mul _
    _ ≤ R ^ f.totalDegree * ⨆ i, ‖x i - y i‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hsum) hD

/-- L7-m helper (entry degree, polynomial form of `l7m2_entry_deg`): for `2 ≤ ℓ` with `q^N ≤ ℓ^CN`,
`J ≤ ℓ^CJ`, `s ≤ ℓ^CP`, every entry of `l7_DmPoly` has degree `≤ ℓ^(CJ+CP+CN+2+4cc²+K)`. -/
private lemma l7e_entry_numeric (S : FrobSystem 𝔽) (cc : ℕ) (hcc : 1 ≤ cc)
    (hA : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc)
    (hb : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) (hy : ∀ i, (S.y i).totalDegree ≤ cc)
    (K : ℕ) (hK : ∀ N i k,
      ((S.AN (Fintype.card 𝔽) N i k).eval (MvPolynomial.X (S.mark 0))).totalDegree + K ≤
        K * Fintype.card 𝔽 ^ N)
    (ℓ CJ CP CN N J s : ℕ) {n : ℕ} (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (hP : ∀ j, (P j).totalDegree ≤ s) (hℓ : 2 ≤ ℓ)
    (hX : Fintype.card 𝔽 ^ N ≤ ℓ ^ CN) (hJ : J ≤ ℓ ^ CJ) (hs : s ≤ ℓ ^ CP) (j : Fin n)
    (k : Fin S.D) :
    (l7_DmPoly S N J P j k).totalDegree ≤ ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K) := by
  have h := l7m2_entry_deg S cc hcc hA hb hy K hK N J s P hP j k
  generalize hXg : Fintype.card 𝔽 ^ N = X at h hX
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓR : (1 : ℕ) < ℓ := by omega
  have hpow_ge : ∀ a : ℕ, a ≤ ℓ ^ a := fun a => (Nat.lt_pow_self hℓR).le
  have hJ1 : J + 1 ≤ ℓ ^ (CJ + 1) := by
    have : 1 ≤ ℓ ^ CJ := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have hs1 : s + 1 ≤ ℓ ^ (CP + 1) := by
    have : 1 ≤ ℓ ^ CP := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have hMle : 4 * cc ^ 2 + K ≤ ℓ ^ (4 * cc ^ 2 + K) := hpow_ge _
  have inner : (J + 1) * (4 * cc ^ 2 * X) * (s - 1) + J * (K * X - K) ≤
      (J + 1) * (4 * cc ^ 2 + K) * (s + 1) * X := by
    have a1 : (J + 1) * (4 * cc ^ 2 * X) * (s - 1) ≤ (J + 1) * (4 * cc ^ 2 * X) * (s + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have a2 : J * (K * X - K) ≤ J * (K * X) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have a3 : J * (K * X) ≤ (J + 1) * (s + 1) * (K * X) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have a4 : (J + 1) * (4 * cc ^ 2 * X) * (s + 1) + (J + 1) * (s + 1) * (K * X) =
        (J + 1) * (4 * cc ^ 2 + K) * (s + 1) * X := by ring
    linarith
  refine h.trans (inner.trans ?_)
  calc (J + 1) * (4 * cc ^ 2 + K) * (s + 1) * X
      ≤ ℓ ^ (CJ + 1) * ℓ ^ (4 * cc ^ 2 + K) * ℓ ^ (CP + 1) * ℓ ^ CN := by gcongr
    _ = ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K) := by ring

/-- L7 helper (minor, the `approx(c)` step of `lem:control`, level `N` as in the paper).
There are `N` with `q^N` polynomially bounded and a fixed set `I` of `μ` error coordinates,
complementary to the columns of a minor of the level-`N` Jacobian `l7_DmPoly` which, on the ball
of radius `q^{-ℓ^C}` around `η` in the marked fibre, is invertible with moderate inverse.
Route: `l7m_notMem` + pigeonhole on `cols` (finitely many, ultrafilter) + `V_loci.large` at `η`
(degree bound `l7m_deg`) + `l7m_lip` on the ball + adjugate bound `l7e_inv_norm`.
(Restated 2026-12-23: the level-0 version at `l7_pt` was not justified; the paper notes the
Jacobian at the original section may drop rank.) -/
theorem l7_minor_eta (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (hμ : μ ≤ S.D)
    (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∃ (N : ℕ → ℕ) (I : Finset (Fin S.D)) (cols : Fin (S.D - μ) → Fin S.D) (C : ℕ) (Λ : ℕ → ℝ),
      PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) ∧
      I.card = μ ∧ Function.Injective cols ∧ (∀ b, cols b ∉ I) ∧ Moderate 𝒰 ‖Gf.θ‖ Λ ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ rows : Fin (S.D - μ) → Fin (n ℓ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))) →
        (Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b))).det ≠ 0 ∧
        ∀ a b, ‖(Matrix.of fun a b =>
          aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b)))⁻¹ a b‖ ≤ Λ ℓ := by
  classical
  obtain ⟨N, hqN, hfor⟩ := l7m_notMem H' hμ J Hd n P hJ hn hP hvert
  have hcolEx : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ cols : Fin (S.D - μ) ↪ Fin S.D,
      ∃ rows : Fin (S.D - μ) → Fin (n ℓ),
      (Matrix.of fun a b => l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b)).det ∉
        vanishingIdeal 𝔽 (V ℓ) := by
    filter_upwards [hfor] with ℓ hℓ
    obtain ⟨rows, cols, h⟩ := hℓ
    exact ⟨cols, rows, h⟩
  obtain ⟨colsE, hcolsE⟩ := Ultrafilter.eventually_exists_iff.mp hcolEx
  obtain ⟨Cd, hdeg⟩ := l7m_deg (μ := μ) N J n P hqN hJ hn hP
  obtain ⟨sA, hsA⟩ : ∃ s : ℕ, ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun ik : Fin S.D × Fin S.D =>
      (S.liftXT (S.A ik.1 ik.2)).totalDegree).bddAbove
    exact ⟨s, fun i k => hs ⟨(i, k), rfl⟩⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ℕ, ∀ i, (S.liftXT (S.b i)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨sY, hsY⟩ : ∃ s : ℕ, ∀ i, (S.y i).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.y i).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨cc, hcc, hA, hb, hy⟩ : ∃ cc : ℕ, 1 ≤ cc ∧ (∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc) ∧
      (∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) ∧ (∀ i, (S.y i).totalDegree ≤ cc) :=
    ⟨1 + sA + sB + sY, by omega, fun i k => (hsA i k).trans (by omega),
      fun i => (hsB i).trans (by omega), fun i => (hsY i).trans (by omega)⟩
  obtain ⟨K, hK⟩ := l7m2_AN_deg S
  obtain ⟨CN, hCN⟩ := id hqN
  obtain ⟨CJ, hCJ⟩ := id hJ
  obtain ⟨CP, hCP⟩ := id hP
  have hθ1 : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hθ0 : 0 < ‖Gf.θ‖ := by linarith
  obtain ⟨C', hlarge⟩ := H'.V_loci.large Cd
  obtain ⟨B, hB1, hBι⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, ‖amb.ι (η j)‖ + 1 ≤ B := by
    refine ⟨2 + ∑ j, ‖amb.ι (η j)‖, ?_, fun j => ?_⟩
    · have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (amb.ι (η j)))
      linarith
    · have : ‖amb.ι (η j)‖ ≤ ∑ i, ‖amb.ι (η i)‖ :=
        Finset.single_le_sum (fun i _ => norm_nonneg (amb.ι (η i))) (Finset.mem_univ j)
      linarith
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt B hθ1
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), K0 + 2 ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  have hmod : Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => ((S.D - μ).factorial : ℝ) *
      (B ^ (ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K))) ^ (S.D - μ) / ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C'))) :=
    l7e_moderate_of_free H'.free B hB1 (S.D - μ)
    (fun ℓ => ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K))
    ⟨CJ + CP + CN + 2 + 4 * cc ^ 2 + K, Filter.Eventually.of_forall fun ℓ => le_rfl⟩ C'
  refine ⟨N, (Finset.univ.image ⇑colsE)ᶜ, ⇑colsE, max Cd C' + 1,
    fun ℓ => ((S.D - μ).factorial : ℝ) * (B ^ (ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K))) ^ (S.D - μ) /
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')), hqN, ?_, colsE.injective, ?_, hmod, ?_⟩
  · simp only [Finset.card_compl, Finset.card_image_of_injective _ colsE.injective,
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro b
    simp only [Finset.mem_compl, not_not]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  filter_upwards [hcolsE, hdeg, hlarge, hge, hCN, hCJ, hCP] with ℓ hrowsℓ hdegℓ hlℓ hgeℓ hXℓ hJℓ hsℓ
  obtain ⟨rows, hrows⟩ := hrowsℓ
  refine ⟨rows, ?_⟩
  intro x _hx _hmark hball
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hent : ∀ a b, (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b)).totalDegree ≤
      ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K) := fun a b =>
    l7e_entry_numeric S cc hcc hA hb hy K hK ℓ CJ CP CN (N ℓ) (J ℓ)
      (Finset.univ.sup fun j => (P ℓ j).totalDegree) (P ℓ)
      (fun j => Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ j))
      hℓ2 hXℓ hJℓ hsℓ (rows a) (colsE b)
  set f : MvPolynomial (Fin S.m) 𝔽 :=
    (Matrix.of fun a b => l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b)).det with hf
  have hfdeg : f.totalDegree ≤ ℓ ^ Cd := hdegℓ rows (⇑colsE)
  have hlow := hlℓ f hfdeg hrows
  have hkey : B ^ f.totalDegree * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max Cd C' + 1))) <
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) := by
    have hX1 : (ℓ : ℝ) ^ Cd ≤ (ℓ : ℝ) ^ (max Cd C') := pow_le_pow_right₀ hℓR (le_max_left _ _)
    have hX2 : (ℓ : ℝ) ^ C' ≤ (ℓ : ℝ) ^ (max Cd C') := pow_le_pow_right₀ hℓR (le_max_right _ _)
    have hℓK : (K0 : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast hgeℓ
    have hXpos : (0 : ℝ) < (ℓ : ℝ) ^ (max Cd C') := pow_pos (by linarith) _
    have hpowC : (ℓ : ℝ) ^ (max Cd C' + 1) = (ℓ : ℝ) ^ (max Cd C') * (ℓ : ℝ) := pow_succ _ _
    have hsum : (K0 : ℝ) * (ℓ : ℝ) ^ Cd + (ℓ : ℝ) ^ C' < (ℓ : ℝ) ^ (max Cd C' + 1) := by
      rw [hpowC]
      have h1' : (K0 : ℝ) * (ℓ : ℝ) ^ Cd ≤ (K0 : ℝ) * (ℓ : ℝ) ^ (max Cd C') :=
        mul_le_mul_of_nonneg_left hX1 (Nat.cast_nonneg _)
      have h2' : ((K0 : ℝ) + 1) * (ℓ : ℝ) ^ (max Cd C') < (ℓ : ℝ) * (ℓ : ℝ) ^ (max Cd C') :=
        mul_lt_mul_of_pos_right (by linarith) hXpos
      nlinarith
    have hm : B ^ f.totalDegree ≤ B ^ (ℓ ^ Cd) := pow_le_pow_right₀ hB1 hfdeg
    have h2 : B ^ (ℓ ^ Cd) ≤ (‖Gf.θ‖ ^ K0) ^ (ℓ ^ Cd) := pow_le_pow_left₀ (by linarith) hK0.le _
    have h3 : (‖Gf.θ‖ ^ K0) ^ (ℓ ^ Cd) = ‖Gf.θ‖ ^ (((K0 * ℓ ^ Cd : ℕ)) : ℝ) := by
      rw [← pow_mul, Real.rpow_natCast]
    have h4 : B ^ f.totalDegree * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max Cd C' + 1))) ≤
        ‖Gf.θ‖ ^ (((K0 * ℓ ^ Cd : ℕ)) : ℝ) * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max Cd C' + 1))) :=
      mul_le_mul_of_nonneg_right (hm.trans (h2.trans h3.le)) (Real.rpow_nonneg hθ0.le _)
    refine lt_of_le_of_lt h4 ?_
    rw [← Real.rpow_add hθ0]
    apply Real.rpow_lt_rpow_of_exponent_lt hθ1
    push_cast
    linarith
  have hcoord : ∀ i, ‖x i‖ ≤ B := by
    intro i
    have hr : ‖x i - amb.ι (η i)‖ ≤ 1 :=
      (hball i).trans (Real.rpow_le_one_of_one_le_of_nonpos hθ1.le
        (neg_nonpos.mpr (by positivity)))
    calc ‖x i‖ = ‖amb.ι (η i) + (x i - amb.ι (η i))‖ := by
          rw [show amb.ι (η i) + (x i - amb.ι (η i)) = x i by ring]
      _ ≤ ‖amb.ι (η i)‖ + ‖x i - amb.ι (η i)‖ := norm_add_le _ _
      _ ≤ B := by linarith [hBι i]
  have hycoord : ∀ i, ‖amb.ι (η i)‖ ≤ B := fun i => by linarith [hBι i, norm_nonneg (amb.ι (η i))]
  have hlip := l7m_lip f x (fun j => amb.ι (η j)) hB1 hcoord hycoord
  have hsup : (⨆ i, ‖x i - amb.ι (η i)‖) ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max Cd C' + 1))) :=
    Real.iSup_le (fun i => hball i) (Real.rpow_nonneg hθ0.le _)
  have hdiff : ‖aeval x f - aeval (fun j => amb.ι (η j)) f‖ < ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) :=
    lt_of_le_of_lt (hlip.trans (mul_le_mul_of_nonneg_left hsup (pow_nonneg (by linarith) _))) hkey
  have hdiff' : ‖aeval (fun j => amb.ι (η j)) f - aeval x f‖ < ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) := by
    rw [norm_sub_rev]; exact hdiff
  have hu : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) ≤ ‖aeval x f‖ := by
    have htri := IsUltrametricDist.norm_add_le_max (aeval x f)
      (aeval (fun j => amb.ι (η j)) f - aeval x f)
    rw [show aeval x f + (aeval (fun j => amb.ι (η j)) f - aeval x f) =
      aeval (fun j => amb.ι (η j)) f by ring] at htri
    rcases le_max_iff.mp htri with h | h
    · exact le_trans hlow h
    · linarith
  have hdetEq : (Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b))).det
      = aeval x f := by
    rw [hf, AlgHom.map_det]; rfl
  have hdet_ne : (Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b))).det
      ≠ 0 := by
    rw [hdetEq]
    exact norm_pos_iff.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hθ0 _) hu)
  have hdet_ge : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) ≤
      ‖(Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b))).det‖ := by
    rw [hdetEq]; exact hu
  have hΔ : ∀ a b, ‖(Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a)
      (colsE b))) a b‖ ≤ B ^ (ℓ ^ (CJ + CP + CN + 2 + 4 * cc ^ 2 + K)) := fun a b =>
    (l7e_aeval_norm (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (colsE b)) x hB1 hcoord).trans
      (pow_le_pow_right₀ hB1 (hent a b))
  have hinv := l7e_inv_norm (Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a)
      (colsE b))) (one_le_pow₀ hB1) hΔ (Real.rpow_pos_of_pos hθ0 _) hdet_ge
  exact ⟨hdet_ne, fun a b => hinv a b⟩

/-- L7-n helper (vanishing at the level-`N` algebraic point): `Φ^N(S(V ℓ)) ⊆ W ℓ`
(`dimension_b`: `S(V) ⊆ W`, `Φ(W) ⊆ W`) and `P_j(·, Y^{[J]})` vanishes on `W ℓ`
(`IsVerticalData.vanish`). -/
theorem l7n_vanish_alg (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ (N : ℕ), ∀ x ∈ V ℓ, ∀ j : Fin (n ℓ),
      aeval (fun i => aeval x (l7_algPt S N (J ℓ) i)) (P ℓ j) = 0 := by
  filter_upwards [dimension_b H', hvert] with ℓ hb hvℓ
  -- orbit points lie in W ℓ
  have horb : ∀ N : ℕ, ∀ x ∈ V ℓ, (fun i => aeval x (S.orbitPoly N i)) ∈ W ℓ := by
    intro N
    induction N with
    | zero => intro x hx; exact hb.2 x hx
    | succ N ih =>
      intro x hx
      have hmem := hb.1 _ (ih x hx)
      convert hmem using 1
      funext i
      change aeval x (aeval (S.orbitPoly N) (S.PhiPoly i)) = aeval (fun k => aeval x (S.orbitPoly N k)) (S.PhiPoly i)
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  intro N x hx j
  have hvan := MvPolynomial.mem_vanishingIdeal_iff.mp (hvℓ.vanish j) _ (horb N x hx)
  have key : ∀ f : MvPolynomial (Fin S.NN) 𝔽,
      aeval (fun i => aeval x (S.orbitPoly N i)) (S.powY (J ℓ) f) =
        aeval (fun i => aeval x (l7_algPt S N (J ℓ) i)) f := by
    intro f
    have hp : S.powY (J ℓ) f = aeval (fun i : Fin S.NN => if (i : ℕ) < S.m + (S.h + 1) then (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) else MvPolynomial.X i ^ (J ℓ)) f := rfl
    rw [hp, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g f) ?_
    funext i
    unfold l7_algPt
    split_ifs <;> simp
  rw [key] at hvan
  exact hvan

/-- L7-n2 helper: the `N`-th orbit polynomial on the `x`-block (`Φ^N` sends `x_i ↦ x_i^{q^N}`). -/
private lemma l7n2_orbitPoly_ix (S : FrobSystem 𝔽) (N : ℕ) (i : Fin S.m) :
    S.orbitPoly N (S.ix i) = MvPolynomial.X i ^ (Fintype.card 𝔽 ^ N) := by
  induction N with
  | zero =>
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.ix]
  | succ N ih =>
      change MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.ix i)) = _
      have hphi : S.PhiPoly (S.ix i) = MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽 := by
        simp [FrobSystem.PhiPoly, FrobSystem.ix]
      rw [hphi, map_pow, MvPolynomial.aeval_X, ih, ← pow_mul, pow_succ]

/-- L7-n2 helper: the `tz`-block `t` of the orbit polynomial is the marking variable `x_0`. -/
private lemma l7n2_orbitPoly_itz (S : FrobSystem 𝔽) (N : ℕ) (j : Fin (S.h + 1)) :
    S.orbitPoly N (S.itz j) = MvPolynomial.X (S.mark j) := by
  induction N with
  | zero =>
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.itz]
  | succ N ih =>
      change MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.itz j)) = _
      have hphi : S.PhiPoly (S.itz j) = MvPolynomial.X (S.itz j) := by
        simp [FrobSystem.PhiPoly, FrobSystem.itz]
      rw [hphi, MvPolynomial.aeval_X, ih]

/-- L7-n2 helper (Frobenius substitution at the marking point): for `P ∈ 𝔽[x][t]`,
`P(x^{[B]}, x_0)` evaluated at `x` is `P^{[B]}(x,t)` at `t = x_0`. -/
private lemma l7n2_aeval_eval_map_powSubst (S : FrobSystem 𝔽) (B : ℕ) (x : Fin S.m → M)
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    MvPolynomial.aeval x ((P.map (S.powSubst B).toRingHom).eval (MvPolynomial.X (S.mark 0))) =
      Polynomial.eval (x (S.mark 0)) (S.atPt (fun i => x i ^ B) P) := by
  classical
  rw [Polynomial.eval_map, FrobSystem.atPt, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  have hcomp : (MvPolynomial.aeval x).toRingHom.comp (S.powSubst B).toRingHom =
      (MvPolynomial.aeval (fun i => x i ^ B)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [FrobSystem.powSubst]
    · intro i
      simp [FrobSystem.powSubst]
  have h1 := Polynomial.hom_eval₂ P (S.powSubst B).toRingHom (MvPolynomial.aeval x).toRingHom
    (MvPolynomial.X (S.mark 0))
  rw [hcomp] at h1
  simpa using h1

/-- L7-n2 helper: evaluating `liftXT` through the `N`-th orbit at `x`. -/
private lemma l7n2_aeval_orbit_liftXT (S : FrobSystem 𝔽) (N : ℕ) (x : Fin S.m → M)
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    MvPolynomial.aeval x (MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P)) =
      Polynomial.eval (x (S.mark 0)) (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) P) := by
  classical
  have h1 : MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P) =
      Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
          (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^ (Fintype.card 𝔽 ^ N))).toRingHom
        (MvPolynomial.X (S.mark 0)) P := by
    have hhom := Polynomial.hom_eval₂ (p := P)
      (f := (MvPolynomial.rename S.ix).toRingHom)
      (x := (MvPolynomial.X (S.itz 0) : MvPolynomial (Fin S.NN) 𝔽))
      (g := (MvPolynomial.aeval (S.orbitPoly N)).toRingHom)
    have hlift : S.liftXT P = Polynomial.eval₂ (MvPolynomial.rename S.ix).toRingHom
        (MvPolynomial.X (S.itz 0)) P := rfl
    change (MvPolynomial.aeval (S.orbitPoly N)).toRingHom (S.liftXT P) = _
    rw [hlift, hhom]
    refine Polynomial.eval₂_congr ?_ ?_ rfl
    · apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro j
        change MvPolynomial.aeval (S.orbitPoly N) (MvPolynomial.rename S.ix (MvPolynomial.X j)) =
          MvPolynomial.aeval (fun i : Fin S.m =>
            (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^ (Fintype.card 𝔽 ^ N))
            (MvPolynomial.X j)
        rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact l7n2_orbitPoly_ix S N j
    · change MvPolynomial.aeval (S.orbitPoly N) (MvPolynomial.X (S.itz 0)) =
        MvPolynomial.X (S.mark 0)
      rw [MvPolynomial.aeval_X]
      exact l7n2_orbitPoly_itz S N 0
  rw [h1, ← Polynomial.eval_map]
  exact l7n2_aeval_eval_map_powSubst S (Fintype.card 𝔽 ^ N) x P

/-- L7-n2 helper: coefficient Frobenius composes. -/
private lemma l7n2_coeffPow_comp (Q N : ℕ) (f : PowerSeries M) :
    coeffPow Q (coeffPow (Q ^ N) f) = coeffPow (Q ^ (N + 1)) f := by
  ext b
  simp only [coeffPow, PowerSeries.coeff_mk]
  rw [← pow_mul, pow_succ]

/-- L7-n2 helper: the coefficient Frobenius `coeffPow 1` is the identity. -/
private lemma l7n2_coeffPow_one (f : PowerSeries M) : coeffPow 1 f = f := by
  ext b
  simp [coeffPow]

/-- L7-n2 helper: coefficient Frobenius commutes with `atPt` at a point `x` (`𝔽`-constants fixed). -/
private lemma l7n2_coeffPow_atPt {p k B : ℕ} [CharP M p] [Fact p.Prime] (hk : B = p ^ k)
    (hfix : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ B = algebraMap 𝔽 M c) (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    coeffPow B (((S.atPt x P : Polynomial M) : PowerSeries M)) =
      (((S.atPt (fun i => (x i) ^ B) P : Polynomial M) : PowerSeries M)) := by
  classical
  have hpow : coeffPow B (((S.atPt x P : Polynomial M) : PowerSeries M)) =
      (((S.atPt x P).map (iterateFrobenius M p k) : Polynomial M) : PowerSeries M) := by
    rw [l6_coeffPow_eq_coeffFrob (M := M) hk]
    simp only [coeffFrob]
    rw [← Polynomial.polynomial_map_coe]
  rw [hpow]
  ext n
  simp only [Polynomial.coeff_coe, Polynomial.coeff_map, FrobSystem.atPt,
    Polynomial.coe_mapRingHom, iterateFrobenius_def]
  have hfix' : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ k) = algebraMap 𝔽 M c := by
    simpa [hk] using hfix
  rw [hk]
  exact l7e2_aeval_pow_char (P.coeff n) x hfix'

/-- L7-n2 helper: finite sums of discs are discs. -/
private lemma l7n2_isDisc_sum {ι : Type*} {ρ : ℝ} (s : Finset ι) (f : ι → PowerSeries M)
    (hf : ∀ i ∈ s, IsDisc ρ (f i)) : IsDisc ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [IsDisc, PowerSeries.isRestricted_iff']
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- L7-n2 helper: evaluation of a finite sum of disc power series. -/
private lemma l7n2_psEval_sum {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ) (s : Finset ι)
    (f : ι → PowerSeries M) {τ : M} (hf : ∀ i ∈ s, IsDisc ρ (f i)) (hτ : ‖τ‖ ≤ ρ) :
    psEval (∑ i ∈ s, f i) τ = ∑ i ∈ s, psEval (f i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psEval]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [l6_psEval_add hρ (hf a (Finset.mem_insert_self a s))
        (l7n2_isDisc_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hτ]
      rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- L7-n2 helper: evaluation of `P * f` for a polynomial `P` (coerced) is `P(τ) · f(τ)`. -/
private lemma l7n2_psEval_mul_poly (P : Polynomial M) (f : PowerSeries M) (τ : M) {ρ : ℝ}
    (hρ : 0 < ρ) (hf : IsDisc ρ f) (hτ : ‖τ‖ ≤ ρ) :
    psEval ((P : PowerSeries M) * f) τ = P.eval τ * psEval f τ := by
  classical
  induction P using Polynomial.induction_on' with
  | add R T hR hT =>
      rw [Polynomial.coe_add, add_mul,
        l6_psEval_add hρ ((l6_isDisc_poly R hρ).mul hf) ((l6_isDisc_poly T hρ).mul hf) hτ,
        hR, hT, Polynomial.eval_add, add_mul]
  | monomial n a =>
      have hmon : ((Polynomial.monomial n a : Polynomial M) : PowerSeries M) =
          PowerSeries.C a * PowerSeries.X ^ n := by
        rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
      rw [hmon, mul_assoc,
        l6_psEval_mul hρ (l6_isDisc_C a hρ) ((l6_isDisc_pow hρ (l6_isDisc_X hρ) n).mul hf) hτ,
        l6_psEval_C,
        l6_psEval_mul hρ (l6_isDisc_pow hρ (l6_isDisc_X hρ) n) hf hτ,
        l6_psEval_pow hρ (l6_isDisc_X hρ) hτ n, l6_psEval_X, Polynomial.eval_monomial]
      ring

/-- L7-n2 helper: evaluation of a polynomial coerced to a power series. -/
private lemma l7n2_psEval_poly (P : Polynomial M) (τ : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hτ : ‖τ‖ ≤ ρ) : psEval (P : PowerSeries M) τ = P.eval τ := by
  have h1 := l7n2_psEval_mul_poly P 1 τ hρ (by simpa using l6_isDisc_C (1 : M) hρ) hτ
  have hone : psEval (1 : PowerSeries M) τ = 1 := by simpa using l6_psEval_C (1 : M) τ
  rw [mul_one] at h1
  rw [h1, hone, mul_one]

/-- L7-n helper (the level-`N` analytic point versus the algebraic point): on the marked fibre
ball, `G_x(θ_N)^{q^N} = A_N(x, θ) G_x(θ) + b_N(x, θ)` (iterate the difference equation `hDiff`
under the coefficient Frobenius, and `psEval f τ ^ q = psEval (coeffPow q f) (τ ^ q)`), while the
`Y`-block of `Φ^N(S(x))` is `A_N(x, θ) y(x) + b_N(x, θ)`. Hence their difference is
`A_N(x, θ) (G_x(θ) - y(x))`. -/
theorem l7n_diff (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ρ₀ : ℝ)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (x : Fin S.m → M) (hxB : x ∈ S.fibreBall Gf amb η ρ₀) (hxX : x ∈ S.X amb η)
    (hmk : ∀ i, x (S.mark i) = amb.ι (Gf.marking i))
    (N : ℕ) (θN : M) (hθN : θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ) (k : Fin S.D) :
    psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N) - aeval x (S.orbitPoly N (S.iY k)) =
      ∑ l, aeval x (((S.AN (Fintype.card 𝔽) N) k l).eval (MvPolynomial.X (S.mark 0))) *
        (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) := by
  classical
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  have : Fact p.Prime := ⟨hp⟩
  have hqcard' : Fintype.card 𝔽 = p ^ npos := by simpa using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  have hfixQ : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ Fintype.card 𝔽 = algebraMap 𝔽 M c := by
    intro c
    rw [← map_pow]
    exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card c)
  have hQpow_eq : ∀ N : ℕ, Fintype.card 𝔽 ^ N = p ^ (npos * N) := by
    intro N
    rw [hqcard', ← pow_mul]
  have hC : ∀ f : PowerSeries M, coeffPow (Fintype.card 𝔽) f = coeffFrob p npos f :=
    fun f => l6_coeffPow_eq_coeffFrob (M := M) hqcard' f
  have hCadd : ∀ f g : PowerSeries M, coeffPow (Fintype.card 𝔽) (f + g) =
      coeffPow (Fintype.card 𝔽) f + coeffPow (Fintype.card 𝔽) g := by
    intro f g
    rw [hC, hC, hC, map_add]
  have hCmul : ∀ f g : PowerSeries M, coeffPow (Fintype.card 𝔽) (f * g) =
      coeffPow (Fintype.card 𝔽) f * coeffPow (Fintype.card 𝔽) g := by
    intro f g
    rw [hC, hC, hC, map_mul]
  have hCsum : ∀ (s : Finset (Fin S.D)) (f : Fin S.D → PowerSeries M),
      coeffPow (Fintype.card 𝔽) (∑ l ∈ s, f l) = ∑ l ∈ s, coeffPow (Fintype.card 𝔽) (f l) := by
    intro s f
    rw [hC, map_sum]
    exact Finset.sum_congr rfl fun l _ => (hC _).symm
  have hmark0 : x (S.mark 0) = amb.ι Gf.θ := by
    rw [hmk 0]
    simp [GaussField.marking]
  have hρ : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one Gf.one_lt_norm_theta
  have hρ1 : 1 ≤ ‖Gf.θ‖ := le_of_lt Gf.one_lt_norm_theta
  have hτ0 : ‖amb.ι Gf.θ‖ ≤ ‖Gf.θ‖ := le_of_eq (amb.isometry Gf.θ)
  have hdiscX : ∀ k, IsDisc ‖Gf.θ‖ (Gx x k) := fun k => hdisc x hxB k
  have hθN_le : ‖θN‖ ≤ ‖Gf.θ‖ := by
    have hQpos : 0 < Fintype.card 𝔽 := Fintype.card_pos
    have hB1 : 1 ≤ Fintype.card 𝔽 ^ N := Nat.one_le_pow N _ hQpos
    have hnorm : ‖θN‖ ^ (Fintype.card 𝔽 ^ N) = ‖Gf.θ‖ := by
      rw [← norm_pow, hθN]
      exact amb.isometry Gf.θ
    by_cases h1 : ‖θN‖ ≤ 1
    · exact h1.trans hρ1
    · push_neg at h1
      have hlepow : ‖θN‖ ≤ ‖θN‖ ^ (Fintype.card 𝔽 ^ N) := by
        calc ‖θN‖ = ‖θN‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖θN‖ ^ (Fintype.card 𝔽 ^ N) := pow_le_pow_right₀ (le_of_lt h1) hB1
      rw [hnorm] at hlepow
      exact hlepow
  -- the iterated coefficient Frobenius of the family `Gx x`
  let GN : ℕ → Fin S.D → PowerSeries M := fun N k => coeffPow (Fintype.card 𝔽 ^ N) (Gx x k)
  have hGN_disc : ∀ N k, IsDisc ‖Gf.θ‖ (GN N k) := by
    intro N k
    show IsDisc _ (coeffPow _ _)
    rw [l6_coeffPow_eq_coeffFrob (M := M) (hQpow_eq N)]
    exact isDisc_coeffFrob p (npos * N) hρ1 (hdiscX k)
  have hGN_zero : ∀ k, GN 0 k = Gx x k := by
    intro k
    show coeffPow (Fintype.card 𝔽 ^ 0) (Gx x k) = _
    rw [pow_zero, l7n2_coeffPow_one]
  have hGN_succ : ∀ N k, GN (N + 1) k = coeffPow (Fintype.card 𝔽) (GN N k) := by
    intro N k
    exact (l7n2_coeffPow_comp (Fintype.card 𝔽) N (Gx x k)).symm
  -- the power-series recursion `G_{N+1} = A(x^{q^N}, t) G_N + b(x^{q^N}, t)`
  have hrec : ∀ N k, GN (N + 1) k =
      ∑ l, ((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l) : Polynomial M) :
        PowerSeries M) * GN N l +
        ((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.b k) : Polynomial M) : PowerSeries M) := by
    intro N
    induction N with
    | zero =>
      intro k
      rw [hGN_succ, hGN_zero, hDiff x hxB hxX k]
      simp only [pow_zero, pow_one, hGN_zero]
    | succ N ih =>
      intro k
      have hfun : (fun i => (x i ^ (Fintype.card 𝔽 ^ N)) ^ Fintype.card 𝔽) =
          fun i => x i ^ (Fintype.card 𝔽 ^ (N + 1)) := by
        funext i
        rw [← pow_mul, pow_succ]
      have hterm : ∀ l, coeffPow (Fintype.card 𝔽)
          (((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l) : Polynomial M) :
            PowerSeries M) * GN N l) =
          ((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ (N + 1))) (S.A k l) : Polynomial M) :
            PowerSeries M) * GN (N + 1) l := by
        intro l
        rw [hCmul, l7n2_coeffPow_atPt hqcard' hfixQ S, hfun, hGN_succ]
      rw [hGN_succ, ih k, hCadd, hCsum]
      rw [Finset.sum_congr rfl fun l _ => hterm l]
      rw [l7n2_coeffPow_atPt hqcard' hfixQ S, hfun]
  -- evaluation at the marked point
  have hS1 : ∀ N k, psEval (GN (N + 1) k) (amb.ι Gf.θ) =
      ∑ l, Polynomial.eval (amb.ι Gf.θ)
          (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l)) * psEval (GN N l) (amb.ι Gf.θ) +
        Polynomial.eval (amb.ι Gf.θ) (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.b k)) := by
    intro N k
    rw [hrec N k]
    rw [l6_psEval_add hρ
      (l7n2_isDisc_sum (ι := Fin S.D) _
        (fun l => ((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l) : Polynomial M) :
          PowerSeries M) * GN N l)
        (fun l _ => (l6_isDisc_poly _ hρ).mul (hGN_disc N l)))
      (l6_isDisc_poly _ hρ) hτ0]
    rw [l7n2_psEval_sum hρ Finset.univ
      (fun l => ((S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l) : Polynomial M) :
          PowerSeries M) * GN N l)
      (fun l _ => (l6_isDisc_poly _ hρ).mul (hGN_disc N l)) hτ0]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      exact l7n2_psEval_mul_poly _ _ _ hρ (hGN_disc N l) hτ0
    · exact l7n2_psEval_poly _ _ hρ hτ0
  -- evaluation of the orbit recursion
  have hS2 : ∀ N k, MvPolynomial.aeval x (S.orbitPoly (N + 1) (S.iY k)) =
      ∑ l, Polynomial.eval (amb.ι Gf.θ)
          (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l)) *
        MvPolynomial.aeval x (S.orbitPoly N (S.iY l)) +
        Polynomial.eval (amb.ι Gf.θ) (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.b k)) := by
    intro N k
    have hPhiY : S.PhiPoly (S.iY k) =
        ∑ l, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l) + S.liftXT (S.b k) := by
      simp [FrobSystem.PhiPoly, FrobSystem.iY]
    change MvPolynomial.aeval x (MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.iY k))) = _
    rw [hPhiY]
    simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X, l7n2_aeval_orbit_liftXT, hmark0]
  -- the matrix identity `A_{N+1} = A^{[q^N]} A_N` at the marked point
  have hMat : ∀ N k j,
      ∑ l, Polynomial.eval (amb.ι Gf.θ)
          (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l)) *
        MvPolynomial.aeval x ((S.AN (Fintype.card 𝔽) N l j).eval (MvPolynomial.X (S.mark 0))) =
      MvPolynomial.aeval x ((S.AN (Fintype.card 𝔽) (N + 1) k j).eval
        (MvPolynomial.X (S.mark 0))) := by
    intro N k j
    simp only [FrobSystem.AN, Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, map_sum, map_mul, l7n2_aeval_eval_map_powSubst, hmark0]
  -- the main induction: `E_N(k) = ∑_l A_N(x, x_0)_{kl} E_0(l)`
  have hmain : ∀ N k, psEval (GN N k) (amb.ι Gf.θ) -
      MvPolynomial.aeval x (S.orbitPoly N (S.iY k)) =
      ∑ l, MvPolynomial.aeval x (((S.AN (Fintype.card 𝔽) N) k l).eval
          (MvPolynomial.X (S.mark 0))) *
        (psEval (Gx x l) (amb.ι Gf.θ) - MvPolynomial.aeval x (S.y l)) := by
    intro N
    induction N with
    | zero =>
      intro k
      have hY0 : MvPolynomial.aeval x (S.orbitPoly 0 (S.iY k)) = MvPolynomial.aeval x (S.y k) := by
        simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.iY]
      rw [hY0, hGN_zero]
      have hsum : ∀ l, MvPolynomial.aeval x (((S.AN (Fintype.card 𝔽) 0) k l).eval
          (MvPolynomial.X (S.mark 0))) * (psEval (Gx x l) (amb.ι Gf.θ) - MvPolynomial.aeval x (S.y l)) =
          if k = l then psEval (Gx x l) (amb.ι Gf.θ) - MvPolynomial.aeval x (S.y l) else 0 := by
        intro l
        by_cases hkl : k = l
        · subst hkl
          simp [FrobSystem.AN]
        · simp [FrobSystem.AN, Matrix.one_apply, hkl]
      rw [Finset.sum_congr rfl fun l _ => hsum l, Finset.sum_ite_eq]
      simp
    | succ N ih =>
      intro k
      have hE : psEval (GN (N + 1) k) (amb.ι Gf.θ) -
          MvPolynomial.aeval x (S.orbitPoly (N + 1) (S.iY k)) =
          ∑ l, Polynomial.eval (amb.ι Gf.θ)
            (S.atPt (fun i => x i ^ (Fintype.card 𝔽 ^ N)) (S.A k l)) *
            (psEval (GN N l) (amb.ι Gf.θ) - MvPolynomial.aeval x (S.orbitPoly N (S.iY l))) := by
        rw [hS1 N k, hS2 N k]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hE]
      simp only [ih]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hMat N k j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  have hroot : psEval (GN N k) (amb.ι Gf.θ) = psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N) :=
    l6_psEval_coeffPow_root (p := p) (k := npos * N) (B := Fintype.card 𝔽 ^ N) (hQpow_eq N)
      hρ hρ1 (hdiscX k) (amb.isometry Gf.θ) hθN_le hθN
  rw [← hroot]
  exact hmain N k

/-- L7 helper (pure linear algebra, the solving step of `lem:control`). Let `u` be a vector
indexed by the `D` error coordinates, with `I` a set of `μ` coordinates complementary to the
columns `cols` of an invertible minor `Δ` of the Jacobian `Dm` (rows `rows`). If the full linear
combinations `∑_k Dm_{j k} u_k` have norm `≤ T ε²`, and the `I`-part is bounded by `Θ sI`, then
every `‖u_k‖` is bounded by `max sI (Λ max(T ε², Θ sI))`, where `Λ` bounds `Δ⁻¹`. -/
theorem l7_core {D n c : ℕ} (I : Finset (Fin D)) (cols : Fin c → Fin D) (rows : Fin c → Fin n)
    (hinj : Function.Injective cols) (hout : ∀ b, cols b ∉ I) (hcard : c + I.card = D)
    (Dm : Fin n → Fin D → M) (u : Fin D → M) {Θ T ε sI Λ : ℝ}
    (hΘ : 0 ≤ Θ) (hT : 0 ≤ T) (hε : 0 ≤ ε) (hsI : 0 ≤ sI) (hΛ : 0 ≤ Λ)
    (hDΘ : ∀ j k, ‖Dm j k‖ ≤ Θ) (hsI_bd : ∀ k ∈ I, ‖u k‖ ≤ sI)
    (hlin : ∀ j, ‖∑ k, Dm j k * u k‖ ≤ T * ε ^ 2)
    (Δ : Matrix (Fin c) (Fin c) M) (hΔ : ∀ a b, Δ a b = Dm (rows a) (cols b))
    (hdet : Δ.det ≠ 0) (hinv : ∀ a b, ‖Δ⁻¹ a b‖ ≤ Λ) :
    ∀ k, ‖u k‖ ≤ max sI (Λ * max (T * ε ^ 2) (Θ * sI)) := by
  have himage : Finset.univ.image cols = Iᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_compl.mpr (hout b)
    · rw [Finset.card_image_of_injective _ hinj]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_compl]
      omega
  set ρ : ℝ := max (T * ε ^ 2) (Θ * sI) with hρdef
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) (le_max_left _ _)
  -- the `I`-part of each linear combination
  have hI_bd : ∀ j, ‖∑ k ∈ I, Dm j k * u k‖ ≤ Θ * sI := by
    intro j
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hΘ hsI) ?_
    intro k hk
    rw [norm_mul]
    exact mul_le_mul (hDΘ j k) (hsI_bd k hk) (norm_nonneg _) hΘ
  -- the complementary part, as the sum over the image of `cols`
  have hcomp : ∀ j, ∑ b, Dm j (cols b) * u (cols b) = ∑ k ∈ Iᶜ, Dm j k * u k := by
    intro j
    rw [← himage, Finset.sum_image (fun a _ b _ h => hinj h)]
  set v : Fin c → M := fun b => u (cols b) with hvdef
  set w : Fin c → M := fun a => ∑ k ∈ Iᶜ, Dm (rows a) k * u k with hwdef
  have hmv : Δ.mulVec v = w := by
    funext a
    simp only [Matrix.mulVec, dotProduct, hΔ, hvdef, hwdef]
    exact hcomp (rows a)
  have hw : ∀ a, ‖w a‖ ≤ ρ := by
    intro a
    have hsplit : w a = (∑ k, Dm (rows a) k * u k) - ∑ k ∈ I, Dm (rows a) k * u k := by
      simp only [hwdef]
      rw [← Finset.sum_compl_add_sum I, add_sub_cancel_right]
    rw [hsplit]
    refine le_trans (IsUltrametricDist.norm_sub_le_max _ _) (max_le ?_ ?_)
    · exact le_trans (hlin (rows a)) (le_max_left _ _)
    · exact le_trans (hI_bd (rows a)) (le_max_right _ _)
  have hsolve := l7_solve Δ Λ ρ hΛ hρ0 hdet hinv v w hmv hw
  intro k
  by_cases hk : k ∈ I
  · exact le_trans (hsI_bd k hk) (le_max_left _ _)
  · have hkimg : k ∈ Finset.univ.image cols := by
      rw [himage]; exact Finset.mem_compl.mpr hk
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hkimg
    exact le_trans (hsolve b) (le_max_right _ _)

/-! ### L7-c helpers for `control` (statement-first; proofs pending) -/

/-- L7-c (Frobenius): for `J = p^k` the `J`-th power is additive on `M`. -/
private lemma l7c_pow_add (J : ℕ) (hJ : ∃ k, J = ringChar 𝔽 ^ k) (a b : M) :
    (a + b) ^ J = a ^ J + b ^ J := by
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  have hpr : ringChar 𝔽 = p := ringChar.eq 𝔽 p
  haveI : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  obtain ⟨k, hk⟩ := hJ
  rw [hpr] at hk
  rw [hk]
  exact add_pow_char_pow a b p k

/-- L7-c (Frobenius, finite sums). -/
private lemma l7c_pow_sum {ι : Type*} (J : ℕ) (hJ : ∃ k, J = ringChar 𝔽 ^ k) (s : Finset ι)
    (f : ι → M) : (∑ l ∈ s, f l) ^ J = ∑ l ∈ s, f l ^ J := by
  classical
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  have hpr : ringChar 𝔽 = p := ringChar.eq 𝔽 p
  haveI : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  obtain ⟨k, hk⟩ := hJ
  rw [hpr] at hk
  rw [hk]
  refine Finset.induction_on s ?_ ?_
  · simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- L7-c: an exponent `J = p^k` is at least `1`. -/
private lemma l7c_J_pos (J : ℕ) (hJ : ∃ k, J = ringChar 𝔽 ^ k) : 1 ≤ J := by
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  have hpr : ringChar 𝔽 = p := ringChar.eq 𝔽 p
  obtain ⟨k, hk⟩ := hJ
  rw [hpr] at hk
  rw [hk]
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)

/-- L7-c (point matching, algebraic side). At a marked point `x`, the level-`N` algebraic point
`l7_algPt` of `lem:control` is `(x^{[q^N]}, δ(x), Y_alg^{[J]})` with `Y_alg = Φ^N S(x)`. -/
private lemma l7c_alg_pt (N J : ℕ) (x : Fin S.m → M)
    (hmk : ∀ i, x (S.mark i) = amb.ι (Gf.marking i)) :
    (fun i => aeval x (l7_algPt S N J i)) =
      Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N))
        (fun k => amb.ι (Gf.marking k))) (fun k => aeval x (S.orbitPoly N (S.iY k)) ^ J) := by
  have hphi : ∀ i : Fin S.m, S.PhiPoly (S.ix i) = MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽 := by
    intro i
    simp only [FrobSystem.PhiPoly, FrobSystem.ix, Fin.append_left]
  have hphi2 : ∀ j : Fin (S.h + 1), S.PhiPoly (S.itz j) = MvPolynomial.X (S.itz j) := by
    intro j
    simp only [FrobSystem.PhiPoly, FrobSystem.itz, Fin.append_left, Fin.append_right]
  have hx : ∀ N' : ℕ, ∀ i : Fin S.m,
      aeval x (S.orbitPoly N' (S.ix i)) = x i ^ (Fintype.card 𝔽 ^ N') := by
    intro N'
    induction N' with
    | zero =>
      intro i
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.ix]
    | succ N' ih =>
      intro i
      rw [show S.orbitPoly (N' + 1) (S.ix i) = aeval (S.orbitPoly N') (S.PhiPoly (S.ix i)) from rfl,
        hphi i]
      simp only [map_pow, MvPolynomial.aeval_X]
      rw [ih i, ← pow_mul, ← pow_succ]
  have hz : ∀ N' : ℕ, ∀ j : Fin (S.h + 1), aeval x (S.orbitPoly N' (S.itz j)) = x (S.mark j) := by
    intro N'
    induction N' with
    | zero =>
      intro j
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.itz]
    | succ N' ih =>
      intro j
      rw [show S.orbitPoly (N' + 1) (S.itz j) = aeval (S.orbitPoly N') (S.PhiPoly (S.itz j)) from rfl,
        hphi2 j, MvPolynomial.aeval_X]
      exact ih j
  funext i
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun j => ?_) i'
    · have hlt : ((Fin.castAdd S.D (Fin.castAdd (S.h + 1) i'') : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
        simp only [Fin.coe_castAdd]
        exact Nat.lt_of_lt_of_le i''.isLt (Nat.le_add_right _ _)
      simp only [l7_algPt, if_pos hlt, Fin.append_left]
      exact hx N i''
    · have hj := j.isLt
      have hlt : ((Fin.castAdd S.D (Fin.natAdd S.m j) : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
        simp only [Fin.coe_castAdd, Fin.coe_natAdd]
        omega
      simp only [l7_algPt, if_pos hlt, Fin.append_left, Fin.append_right]
      exact (hz N j).trans (hmk j)
  · have hn : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [Fin.coe_natAdd]
      omega
    simp only [l7_algPt, if_neg hn, Fin.append_right, map_pow, FrobSystem.iY]

/-- L7-c (norm of the algebraic point). Coordinates of `l7_algPt` are bounded by `Θ`, given the
bounds on `x^{[q^N]}`, on the `Y`-block powers and on the marking coordinates. -/
private lemma l7c_alg_norm (N J : ℕ) (x : Fin S.m → M)
    (hmk : ∀ i, x (S.mark i) = amb.ι (Gf.marking i)) {Θ R : ℝ} (hR : ∀ j, ‖x j‖ ≤ R)
    (hRΘ : R ≤ Θ) (hX : ∀ i, ‖x i ^ (Fintype.card 𝔽 ^ N)‖ ≤ Θ)
    (hY : ∀ k, ‖aeval x (S.orbitPoly N (S.iY k)) ^ J‖ ≤ Θ) (i : Fin S.NN) :
    ‖aeval x (l7_algPt S N J i)‖ ≤ Θ := by
  have key := congrFun (l7c_alg_pt (S := S) N J x hmk) i
  rw [key]
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun j => ?_) i'
    · simp only [Fin.append_left]
      exact hX i''
    · simp only [Fin.append_left, Fin.append_right]
      rw [← hmk j]
      exact (hR _).trans hRΘ
  · simp only [Fin.append_right]
    exact hY k

/-- L7-c (increment identity, from `l7n_diff`). The `J`-th powers of the level-`N` analytic and
algebraic `Y`-coordinates differ by `∑_l A_{kl}^J (G_l(θ) - y_l)^J`. -/
private lemma l7c_increment (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ρ₀ : ℝ)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (x : Fin S.m → M) (hxB : x ∈ S.fibreBall Gf amb η ρ₀) (hxX : x ∈ S.X amb η)
    (hmk : ∀ i, x (S.mark i) = amb.ι (Gf.marking i))
    (N : ℕ) (θN : M) (hθN : θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ) (J : ℕ)
    (hJ : ∃ k, J = ringChar 𝔽 ^ k) (k : Fin S.D) :
    (psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N)) ^ J =
      aeval x (S.orbitPoly N (S.iY k)) ^ J +
        ∑ l, aeval x ((S.AN (Fintype.card 𝔽) N k l).eval (MvPolynomial.X (S.mark 0))) ^ J *
          (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J := by
  classical
  have h := l7n_diff (S := S) Gx ρ₀ hdisc hDiff x hxB hxX hmk N θN hθN k
  have e1 : psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N) =
      aeval x (S.orbitPoly N (S.iY k)) + ∑ l, aeval x ((S.AN (Fintype.card 𝔽) N k l).eval
        (MvPolynomial.X (S.mark 0))) * (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) := by
    linear_combination h
  rw [e1, l7c_pow_add J hJ, l7c_pow_sum J hJ]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_pow]

/-- L7-c (point matching, vector form). The point `b` of `lem:control` (the `hcontr` point with
`Y^{[J]}`) equals the algebraic point `a = l7_algPt` plus the increment `e` in the `Y`-block. -/
private lemma l7c_point_sum (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ρ₀ : ℝ)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (x : Fin S.m → M) (hxB : x ∈ S.fibreBall Gf amb η ρ₀) (hxX : x ∈ S.X amb η)
    (hmk : ∀ i, x (S.mark i) = amb.ι (Gf.marking i))
    (N : ℕ) (θN : M) (hθN : θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ) (J : ℕ)
    (hJ : ∃ k, J = ringChar 𝔽 ^ k) :
    Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N))
        (fun k => amb.ι (Gf.marking k))) (fun k => (psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N)) ^ J) =
      (fun i => aeval x (l7_algPt S N J i)) +
        Fin.append (Fin.append (fun _ : Fin S.m => (0 : M)) (fun _ : Fin (S.h + 1) => (0 : M)))
          (fun k : Fin S.D => ∑ l, aeval x ((S.AN (Fintype.card 𝔽) N k l).eval
            (MvPolynomial.X (S.mark 0))) ^ J *
              (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J) := by
  rw [l7c_alg_pt (S := S) N J x hmk]
  funext i
  simp only [Pi.add_apply]
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun j => ?_) i'
    · simp only [Fin.append_left, add_zero]
    · simp only [Fin.append_left, Fin.append_right, add_zero]
  · simp only [Fin.append_right]
    exact l7c_increment (S := S) Gx ρ₀ hdisc hDiff x hxB hxX hmk N θN hθN J hJ k

/-- L7-c (linear term). The first-order Taylor term of `P_j` at the algebraic point, along the
`Y`-increment `∑_l A_{kl}^J u_l`, is the Jacobian `Dm_{jl}(x) = aeval x (l7_DmPoly)` applied to `u`. -/
private lemma l7c_lin {n : ℕ} (N J : ℕ) (Q : Fin n → MvPolynomial (Fin S.NN) 𝔽) (j : Fin n)
    (x : Fin S.m → M) (u : Fin S.D → M) :
    ∑ i : Fin S.NN, aeval (fun i => aeval x (l7_algPt S N J i)) (pderiv i (Q j)) *
      (Fin.append (Fin.append (fun _ : Fin S.m => (0 : M)) (fun _ : Fin (S.h + 1) => (0 : M)))
        (fun k : Fin S.D => ∑ l, aeval x ((S.AN (Fintype.card 𝔽) N k l).eval
          (MvPolynomial.X (S.mark 0))) ^ J * u l) : Fin S.NN → M) i =
    ∑ l, aeval x (l7_DmPoly S N J Q j l) * u l := by
  classical
  have hcomp : ∀ g : MvPolynomial (Fin S.NN) 𝔽,
      aeval x (aeval (l7_algPt S N J) g) = aeval (fun i => aeval x (l7_algPt S N J i)) g := by
    intro g
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hD : ∀ l, aeval x (l7_DmPoly S N J Q j l) = ∑ k, aeval (fun i => aeval x (l7_algPt S N J i))
      (pderiv (Fin.natAdd (S.m + (S.h + 1)) k) (Q j)) *
        aeval x ((S.AN (Fintype.card 𝔽) N k l).eval (MvPolynomial.X (S.mark 0))) ^ J := by
    intro l
    unfold l7_DmPoly
    simp only [map_sum, map_mul, map_pow, FrobSystem.iY]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomp]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero,
    zero_add]
  simp only [hD, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- L7-c (norm of the `Y`-increment). If the coefficients have norm `≤ Θ` and `u` has norm `≤ U`,
the increment vector has norm `≤ Θ U` in every coordinate. -/
private lemma l7c_eVec_norm {Θ U : ℝ} (hΘ0 : 0 ≤ Θ) (hU0 : 0 ≤ U) (A : Fin S.D → Fin S.D → M)
    (u : Fin S.D → M) (hA : ∀ k l, ‖A k l‖ ≤ Θ) (hu : ∀ l, ‖u l‖ ≤ U) (i : Fin S.NN) :
    ‖(Fin.append (Fin.append (fun _ : Fin S.m => (0 : M)) (fun _ : Fin (S.h + 1) => (0 : M)))
        (fun k : Fin S.D => ∑ l, A k l * u l) : Fin S.NN → M) i‖ ≤ Θ * U := by
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun j => ?_) i'
    · simp only [Fin.append_left, Fin.append_right]
      rw [norm_zero]
      exact mul_nonneg hΘ0 hU0
    · simp only [Fin.append_left, Fin.append_right]
      rw [norm_zero]
      exact mul_nonneg hΘ0 hU0
  · simp only [Fin.append_right]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hΘ0 hU0) fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hA k l) (hu l) (norm_nonneg _) hΘ0

/-- L7-c (moderate maximum with `0`). -/
private lemma l7c_moderate_max0 (hb : 1 < ‖Gf.θ‖) {c : ℕ → ℝ} (hc : Moderate 𝒰 ‖Gf.θ‖ c) :
    Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => max (c ℓ) 0) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ℓ hℓ
  exact max_le hℓ (Real.rpow_nonneg (by linarith) _)

/-- L7-c (moderate powers). A moderate `Θ ≥ 1` raised to a polynomially bounded exponent. -/
private lemma l7c_moderate_pow (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < ‖Gf.θ‖)
    {Θ : ℕ → ℝ} (hΘ : Moderate 𝒰 ‖Gf.θ‖ Θ) (hΘ1 : ∀ ℓ, 1 ≤ Θ ℓ) {e : ℕ → ℕ}
    (he : PolyBounded 𝒰 e) : Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => Θ ℓ ^ e ℓ) := by
  obtain ⟨CΘ, hCΘ⟩ := hΘ
  obtain ⟨Ce, hCe⟩ := he
  refine ⟨CΘ + Ce, ?_⟩
  filter_upwards [hCΘ, hCe] with ℓ h1 h2
  have hΘ0 : 0 ≤ Θ ℓ := le_trans zero_le_one (hΘ1 ℓ)
  have hb0 : 0 ≤ ‖Gf.θ‖ := by linarith
  calc Θ ℓ ^ e ℓ ≤ (‖Gf.θ‖ ^ ((ℓ : ℝ) ^ CΘ)) ^ e ℓ := pow_le_pow_left₀ hΘ0 h1 _
    _ = ‖Gf.θ‖ ^ (((ℓ : ℝ) ^ CΘ) * (e ℓ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]
    _ ≤ ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CΘ + Ce)) := by
        apply Real.rpow_le_rpow_of_exponent_le hb.le
        rw [pow_add]
        have h3 : (e ℓ : ℝ) ≤ (ℓ : ℝ) ^ Ce := by exact_mod_cast h2
        exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- L7-c (radius monotonicity). Shrinking exponents enlarge the radius. -/
private lemma l7c_radius_mono (hb : 1 < ‖Gf.θ‖) {C C' : ℕ} (hCC : C ≤ C') {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) := by
  have h1 : (ℓ : ℝ) ^ C ≤ (ℓ : ℝ) ^ C' := pow_le_pow_right₀ (by exact_mod_cast hℓ) hCC
  exact Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)

/-- L7-c (the radius eventually drops below any fixed `ρ > 0`). -/
private lemma l7c_radius_small (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < ‖Gf.θ‖) (C : ℕ)
    (hC : 1 ≤ C) (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤ ρ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 ((-Real.log ρ) / Real.log ‖Gf.θ‖))
  have hge : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), K ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop K
  filter_upwards [hge] with ℓ hℓ
  have hlog : 0 < Real.log ‖Gf.θ‖ := Real.log_pos hb
  have hb0 : 0 < ‖Gf.θ‖ := by linarith
  have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  have hℓK : (K : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hKl : (-Real.log ρ) / Real.log ‖Gf.θ‖ < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hℓ1 : 1 ≤ ℓ := by omega
  have hpow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ C := le_self_pow₀ (by exact_mod_cast hℓ1) (by omega)
  have h1 : -Real.log ρ < Real.log ‖Gf.θ‖ * (ℓ : ℝ) := by
    have h0 := (div_lt_iff₀ hlog).mp hKl
    have h00 := mul_le_mul_of_nonneg_right hℓK hlog.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hpow hlog.le
  rw [Real.rpow_def_of_pos hb0]
  calc Real.exp (Real.log ‖Gf.θ‖ * (-((ℓ : ℝ) ^ C))) ≤ Real.exp (Real.log ρ) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ρ := Real.exp_log hρ

/-- L7-c (degree and size bounds). On a ball of radius `R`, the Jacobian entries, the `J`-th powers
of the `A_N` entries, the `J`-th powers of the level-`N` `Y`-coordinates and the powers `x^{[q^N]}`
are bounded by a moderate `Θ ≥ max 1 R` (the degrees are `≤ K q^N` by `l7m2_AN_deg`). -/
private lemma l7c_theta (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < ‖Gf.θ‖)
    (N J n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hN : PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ)) (hJ : PolyBounded 𝒰 J)
    (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ Θ : ℕ → ℝ, Moderate 𝒰 ‖Gf.θ‖ Θ ∧ (∀ ℓ, 1 ≤ Θ ℓ ∧ R ≤ Θ ℓ) ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x : Fin S.m → M, (∀ j, ‖x j‖ ≤ R) →
        (∀ j k, ‖aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) j k)‖ ≤ Θ ℓ) ∧
        (∀ k l, ‖aeval x ((S.AN (Fintype.card 𝔽) (N ℓ) k l).eval
          (MvPolynomial.X (S.mark 0))) ^ J ℓ‖ ≤ Θ ℓ) ∧
        (∀ k, ‖aeval x (S.orbitPoly (N ℓ) (S.iY k)) ^ J ℓ‖ ≤ Θ ℓ) ∧
        (∀ i, ‖x i ^ (Fintype.card 𝔽 ^ N ℓ)‖ ≤ Θ ℓ) := by
  classical
  set b : ℝ := ‖Gf.θ‖ with hbdef
  have hR0 : (0 : ℝ) ≤ R := by linarith
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt R hb
  have hK0' : R ≤ b ^ K0 := hK0.le
  obtain ⟨sA, hsA⟩ : ∃ s : ℕ, ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun ik : Fin S.D × Fin S.D =>
      (S.liftXT (S.A ik.1 ik.2)).totalDegree).bddAbove
    exact ⟨s, fun i k => hs ⟨(i, k), rfl⟩⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ℕ, ∀ i, (S.liftXT (S.b i)).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨sY, hsY⟩ : ∃ s : ℕ, ∀ i, (S.y i).totalDegree ≤ s := by
    obtain ⟨s, hs⟩ := (Set.finite_range fun i : Fin S.D => (S.y i).totalDegree).bddAbove
    exact ⟨s, fun i => hs ⟨i, rfl⟩⟩
  obtain ⟨cc, hcc, hAc, hbc, hyc⟩ : ∃ cc : ℕ, 1 ≤ cc ∧
      (∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cc) ∧
      (∀ i, (S.liftXT (S.b i)).totalDegree ≤ cc) ∧ (∀ i, (S.y i).totalDegree ≤ cc) :=
    ⟨1 + sA + sB + sY, by omega, fun i k => (hsA i k).trans (by omega),
      fun i => (hsB i).trans (by omega), fun i => (hsY i).trans (by omega)⟩
  obtain ⟨K, hK⟩ := l7m2_AN_deg S
  obtain ⟨CN, hCN⟩ := hN
  obtain ⟨CJ, hCJ⟩ := hJ
  obtain ⟨CP, hCP⟩ := hP
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℕ, C0 = K0 + (CJ + CP + CN + 2 + 4 * cc ^ 2 + K) := ⟨_, rfl⟩
  have hge : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  have hpow_ge : ∀ (ℓ a : ℕ), 2 ≤ ℓ → a ≤ ℓ ^ a := fun ℓ a hℓ =>
    (Nat.lt_pow_self (by omega : 1 < ℓ)).le
  have hmulpow : ∀ (ℓ a p u q : ℕ), a ≤ ℓ ^ p → u ≤ ℓ ^ q → a * u ≤ ℓ ^ (p + q) :=
    fun ℓ a p u q ha hu => by rw [pow_add]; exact Nat.mul_le_mul ha hu
  have hcast : ∀ (C ℓ : ℕ), b ^ ((ℓ : ℝ) ^ C) = b ^ (ℓ ^ C) := fun C ℓ => by
    rw [← Nat.cast_pow, Real.rpow_natCast]
  have hRle : ∀ ℓ : ℕ, 2 ≤ ℓ → R ≤ b ^ (ℓ ^ C0) := fun ℓ hℓ =>
    hK0'.trans (pow_le_pow_right₀ hb.le
      ((hpow_ge ℓ K0 hℓ).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have hpc : ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (p a : ℕ), p ≤ C0 → a ≤ ℓ ^ p →
      b ^ a ≤ max R (b ^ (ℓ ^ C0)) := by
    intro ℓ hℓ p a hp ha
    refine le_trans ?_ (le_max_right _ _)
    exact pow_le_pow_right₀ hb.le (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨fun ℓ => max R (b ^ (ℓ ^ C0)), ?_, fun ℓ => ⟨hR.trans (le_max_left _ _),
    le_max_left _ _⟩, ?_⟩
  · refine ⟨C0, ?_⟩
    filter_upwards [hge] with ℓ hℓ
    show max R (b ^ (ℓ ^ C0)) ≤ b ^ ((ℓ : ℝ) ^ C0)
    rw [hcast C0 ℓ]
    exact max_le (hRle ℓ hℓ) le_rfl
  · filter_upwards [hge, hCN, hCJ, hCP] with ℓ hℓ hXℓ hJℓ hsℓ
    intro x hx
    have hX : Fintype.card 𝔽 ^ N ℓ ≤ ℓ ^ CN := hXℓ
    have hJ' : J ℓ ≤ ℓ ^ CJ := hJℓ
    have hs : (Finset.univ.sup fun j => (P ℓ j).totalDegree) ≤ ℓ ^ CP := hsℓ
    have hPs : ∀ j, (P ℓ j).totalDegree ≤ (Finset.univ.sup fun j => (P ℓ j).totalDegree) :=
      fun j => Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ j)
    have hnorm : ∀ f : MvPolynomial (Fin S.m) 𝔽, ‖aeval x f‖ ≤ b ^ (K0 * f.totalDegree) := by
      intro f
      calc ‖aeval x f‖ ≤ R ^ f.totalDegree := l7e_aeval_norm f x hR hx
        _ ≤ (b ^ K0) ^ f.totalDegree := pow_le_pow_left₀ hR0 hK0' _
        _ = b ^ (K0 * f.totalDegree) := by rw [← pow_mul]
    have hpowJ : ∀ (a : M) (T J' : ℕ), ‖a‖ ≤ b ^ T → ‖a ^ J'‖ ≤ b ^ (T * J') := by
      intro a T J' ha
      rw [norm_pow]
      calc ‖a‖ ^ J' ≤ (b ^ T) ^ J' := pow_le_pow_left₀ (norm_nonneg _) ha _
        _ = b ^ (T * J') := by rw [← pow_mul]
    have hent : ∀ j k, ‖aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) j k)‖ ≤
        max R (b ^ (ℓ ^ C0)) := by
      intro j k
      have hd := l7e_entry_numeric S cc hcc hAc hbc hyc K hK ℓ CJ CP CN (N ℓ) (J ℓ)
        (Finset.univ.sup fun j => (P ℓ j).totalDegree) (P ℓ) hPs hℓ hX hJ' hs j k
      exact (hnorm _).trans (hpc ℓ hℓ _ _ (by omega)
        (hmulpow ℓ K0 K0 _ _ (hpow_ge ℓ K0 hℓ) hd))
    have hAN : ∀ k l, ‖aeval x ((S.AN (Fintype.card 𝔽) (N ℓ) k l).eval
        (MvPolynomial.X (S.mark 0))) ^ J ℓ‖ ≤ max R (b ^ (ℓ ^ C0)) := by
      intro k l
      have hdeg : ((S.AN (Fintype.card 𝔽) (N ℓ) k l).eval
          (MvPolynomial.X (S.mark 0))).totalDegree ≤ K * Fintype.card 𝔽 ^ N ℓ :=
        (Nat.le_add_right _ K).trans (hK (N ℓ) k l)
      have hdeg2 := hdeg.trans (hmulpow ℓ K K _ _ (hpow_ge ℓ K hℓ) hX)
      have h1 := hmulpow ℓ K0 K0 _ _ (hpow_ge ℓ K0 hℓ) hdeg2
      have h2 := hmulpow ℓ _ _ _ _ h1 hJ'
      exact (hpowJ _ _ _ (hnorm _)).trans (hpc ℓ hℓ _ _ (by omega) h2)
    have hY : ∀ k, ‖aeval x (S.orbitPoly (N ℓ) (S.iY k)) ^ J ℓ‖ ≤ max R (b ^ (ℓ ^ C0)) := by
      intro k
      have hO : (S.orbitPoly (N ℓ) (S.iY k)).totalDegree ≤
          4 * cc ^ 2 * Fintype.card 𝔽 ^ N ℓ := by
        have := S.totalDegree_aeval_orbitPoly_le cc hcc hAc hbc hyc (N ℓ)
          (MvPolynomial.X (S.iY k))
        simpa [MvPolynomial.aeval_X, MvPolynomial.totalDegree_X] using this
      have h0 := hO.trans (hmulpow ℓ (4 * cc ^ 2) (4 * cc ^ 2) _ CN
        (hpow_ge ℓ (4 * cc ^ 2) hℓ) hX)
      have h1 := hmulpow ℓ K0 K0 _ _ (hpow_ge ℓ K0 hℓ) h0
      have h2 := hmulpow ℓ _ _ _ _ h1 hJ'
      exact (hpowJ _ _ _ (hnorm _)).trans (hpc ℓ hℓ _ _ (by omega) h2)
    have hXp : ∀ i, ‖x i ^ (Fintype.card 𝔽 ^ N ℓ)‖ ≤ max R (b ^ (ℓ ^ C0)) := by
      intro i
      have h1 := hmulpow ℓ K0 K0 _ CN (hpow_ge ℓ K0 hℓ) hX
      exact (hpowJ _ _ _ ((hx i).trans hK0')).trans (hpc ℓ hℓ _ _ (by omega) h1)
    exact ⟨fun j k => hent j k, fun k l => hAN k l, fun k => hY k, fun i => hXp i⟩

/-- L7-c (absorption). For a moderate `K` and fixed `Λ ≥ 0`, the radius `‖θ‖^{-ℓ^{C₃}}` can be
taken so small (with `C₃ ≥ C₀`) that `K_ℓ (Λ r)^{J_ℓ} < 1` eventually. -/
private lemma l7c_absorb (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < ‖Gf.θ‖) (K : ℕ → ℝ)
    (hK : Moderate 𝒰 ‖Gf.θ‖ K) (Λ : ℝ) (hΛ : 0 ≤ Λ) (J : ℕ → ℕ) (hJ : PolyBounded 𝒰 J)
    (hJ1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ J ℓ) (C₀ : ℕ) :
    ∃ C₃ : ℕ, C₀ ≤ C₃ ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      K ℓ * (Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃))) ^ J ℓ < 1 := by
  obtain ⟨c, hc⟩ := hK
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt Λ hb
  have hK0' : Λ < ‖Gf.θ‖ ^ (K0 : ℝ) := by rw [Real.rpow_natCast]; exact hK0
  refine ⟨max C₀ (c + 1), le_max_left _ _, ?_⟩
  have hge : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), K0 + 2 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  filter_upwards [hc, hge, hJ1] with ℓ hKℓ hℓK hJℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
    have : 1 ≤ ℓ := by omega
    exact_mod_cast this
  have hA1 : 1 ≤ (ℓ : ℝ) ^ c := one_le_pow₀ hℓ1
  have hℓK' : (K0 : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast hℓK
  have hBge : (ℓ : ℝ) ^ c * (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (max C₀ (c + 1)) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hℓ1 (le_max_right _ _)
  have hK0nn : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hℓK' (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) ^ c)
  have h2 := mul_nonneg (sub_nonneg.mpr hA1) hK0nn
  have hEneg : (K0 : ℝ) - (ℓ : ℝ) ^ (max C₀ (c + 1)) + (ℓ : ℝ) ^ c < 0 := by
    nlinarith
  have hy : Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max C₀ (c + 1)))) ≤
      ‖Gf.θ‖ ^ ((K0 : ℝ) - (ℓ : ℝ) ^ (max C₀ (c + 1))) := by
    rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
    exact mul_le_mul_of_nonneg_right hK0'.le (Real.rpow_nonneg (by linarith) _)
  have hy1 : Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max C₀ (c + 1)))) ≤ 1 :=
    hy.trans (Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith))
  have hnn : 0 ≤ Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max C₀ (c + 1)))) :=
    mul_nonneg hΛ (Real.rpow_nonneg (by linarith) _)
  have hJne : J ℓ ≠ 0 := by omega
  have hpowJ : (Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max C₀ (c + 1))))) ^ J ℓ ≤
      ‖Gf.θ‖ ^ ((K0 : ℝ) - (ℓ : ℝ) ^ (max C₀ (c + 1))) :=
    (pow_le_of_le_one hnn hy1 hJne).trans hy
  calc K ℓ * (Λ * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (max C₀ (c + 1))))) ^ J ℓ
      ≤ ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ c) * ‖Gf.θ‖ ^ ((K0 : ℝ) - (ℓ : ℝ) ^ (max C₀ (c + 1))) :=
        mul_le_mul hKℓ hpowJ (pow_nonneg hnn _) (Real.rpow_nonneg (by linarith) _)
    _ = ‖Gf.θ‖ ^ (((ℓ : ℝ) ^ c) + ((K0 : ℝ) - (ℓ : ℝ) ^ (max C₀ (c + 1)))) :=
        (Real.rpow_add (by linarith) _ _).symm
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)

/-- L7 (`lem:control`). There are `I ⊆ {1..D}` with `|I| = μ`, `C₃` and a moderate `K_ℓ ≥ 1`
such that eventually `‖E(x)‖ ≤ K_ℓ ‖E_I(x)‖` for `x ∈ V ℓ` with `δ(x) = δ₀`,
`‖x - η‖ ≤ q^{-ℓ^{C₃}}`, where `E(x) = y(x) - G_x(θ)` for the (L2) family `Gx`. Hypothesis:
the conclusion of `contract` for `Gx` and vertical data with `μ` = eventual `w - v - d`. -/
theorem control (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (hμ : μ ≤ S.D)
    (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (C₂ : ℕ) (hcontr : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₂))) →
      ∀ (N : ℕ) (j : Fin (n ℓ)) (θN : M), θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ →
        aeval (Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N))
            (fun k => amb.ι (Gf.marking k)))
          (fun k => psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N))) (S.powY (J ℓ) (P ℓ j)) = 0) :
    ∃ (I : Finset (Fin S.D)) (C₃ : ℕ) (Kℓ : ℕ → ℝ), I.card = μ ∧ Moderate 𝒰 ‖Gf.θ‖ Kℓ ∧
      (∀ ℓ, 1 ≤ Kℓ ℓ) ∧ ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃))) →
        (⨆ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖) ≤
          Kℓ ℓ * ⨆ i : I, ‖aeval x (S.y i.1) - psEval (Gx x i.1) (amb.ι Gf.θ)‖ := by
  classical
  have h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite := H'.free
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := by linarith
  obtain ⟨Λ_E, R, C_E, hR1, hΛE, hEl⟩ := l7_E_lip H' Gx hGη ρ₀ C₀ hρ₀ hdisc hLip
  obtain ⟨N, I, cols, C_m, Λ, hNb, hIc, hinj, hout, hΛb, hmin⟩ :=
    l7_minor_eta H' hμ J Hd n P hJ hn hP hvert
  obtain ⟨Θ, hΘb, hΘ1, hΘ⟩ := l7c_theta (S := S) (M := M) h𝒰 hb N J n P hNb hJ hn hP R hR1
  have hΘ0 : ∀ ℓ, 0 ≤ Θ ℓ := fun ℓ => by linarith [(hΘ1 ℓ).1]
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℕ → ℝ, ∀ ℓ, Λ' ℓ = max (Λ ℓ) 0 := ⟨_, fun _ => rfl⟩
  have hΛ'0 : ∀ ℓ, 0 ≤ Λ' ℓ := fun ℓ => by rw [hΛ']; exact le_max_right _ _
  have hΛ'mod : Moderate 𝒰 ‖Gf.θ‖ Λ' := by
    have : Λ' = fun ℓ => max (Λ ℓ) 0 := funext hΛ'
    rw [this]
    exact l7c_moderate_max0 hb hΛb
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ ℓ, T ℓ =
      Θ ℓ ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) * (Θ ℓ * Θ ℓ) := ⟨_, fun _ => rfl⟩
  have hT0 : ∀ ℓ, 0 ≤ T ℓ := fun ℓ => by
    rw [hT]; exact mul_nonneg (pow_nonneg (hΘ0 ℓ) _) (mul_nonneg (hΘ0 ℓ) (hΘ0 ℓ))
  have hTmod : Moderate 𝒰 ‖Gf.θ‖ T := by
    have : T = fun ℓ => Θ ℓ ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) * (Θ ℓ * Θ ℓ) :=
      funext hT
    rw [this]
    exact Moderate.mul h𝒰 hb (l7c_moderate_pow h𝒰 hb hΘb (fun ℓ => (hΘ1 ℓ).1) hP)
      (Moderate.mul h𝒰 hb hΘb hΘb (fun ℓ => hΘ0 ℓ) (fun ℓ => hΘ0 ℓ))
      (fun ℓ => pow_nonneg (hΘ0 ℓ) _) (fun ℓ => mul_nonneg (hΘ0 ℓ) (hΘ0 ℓ))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, ∀ ℓ, K ℓ = 1 + Λ' ℓ * T ℓ + Λ' ℓ * Θ ℓ + Θ ℓ :=
    ⟨_, fun _ => rfl⟩
  have hKT : ∀ ℓ, 0 ≤ Λ' ℓ * T ℓ := fun ℓ => mul_nonneg (hΛ'0 ℓ) (hT0 ℓ)
  have hKΘ' : ∀ ℓ, 0 ≤ Λ' ℓ * Θ ℓ := fun ℓ => mul_nonneg (hΛ'0 ℓ) (hΘ0 ℓ)
  have hK1 : ∀ ℓ, 1 ≤ K ℓ := fun ℓ => by rw [hK]; linarith [hKT ℓ, hKΘ' ℓ, hΘ0 ℓ]
  have hΘK : ∀ ℓ, Θ ℓ ≤ K ℓ := fun ℓ => by rw [hK]; linarith [hKT ℓ, hKΘ' ℓ]
  have hΛTK : ∀ ℓ, Λ' ℓ * T ℓ ≤ K ℓ := fun ℓ => by rw [hK]; linarith [hKΘ' ℓ, hΘ0 ℓ]
  have hΛΘK : ∀ ℓ, Λ' ℓ * Θ ℓ ≤ K ℓ := fun ℓ => by rw [hK]; linarith [hKT ℓ, hΘ0 ℓ]
  have hK0 : ∀ ℓ, 0 ≤ K ℓ := fun ℓ => by linarith [hK1 ℓ]
  have hKmod : Moderate 𝒰 ‖Gf.θ‖ K := by
    have : K = fun ℓ => 1 + Λ' ℓ * T ℓ + Λ' ℓ * Θ ℓ + Θ ℓ := funext hK
    rw [this]
    have h1 : Moderate 𝒰 ‖Gf.θ‖ (fun _ : ℕ => (1 : ℝ)) := moderate_const h𝒰 hb 1
    have h2 := Moderate.mul h𝒰 hb hΛ'mod hTmod hΛ'0 hT0
    have h3 := Moderate.mul h𝒰 hb hΛ'mod hΘb hΛ'0 hΘ0
    have h12 := Moderate.add h𝒰 hb h1 h2 (fun _ => zero_le_one) (fun ℓ => hKT ℓ)
    have h123 := Moderate.add h𝒰 hb h12 h3
      (fun ℓ => by show 0 ≤ 1 + Λ' ℓ * T ℓ; linarith [hKT ℓ]) (fun ℓ => hKΘ' ℓ)
    exact Moderate.add h𝒰 hb h123 hΘb
      (fun ℓ => by show 0 ≤ 1 + Λ' ℓ * T ℓ + Λ' ℓ * Θ ℓ; linarith [hKT ℓ, hKΘ' ℓ])
      (fun ℓ => hΘ0 ℓ)
  have hJ1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ J ℓ := by
    filter_upwards [hvert] with ℓ hv
    exact l7c_J_pos (J ℓ) hv.powJ
  obtain ⟨C₃, hC₃, habs⟩ := l7c_absorb h𝒰 hb K hKmod Λ_E hΛE J hJ hJ1
    (max (max (max C_m C_E) C₂) 1)
  have hCm : C_m ≤ C₃ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hC₃))
  have hCE : C_E ≤ C₃ :=
    (le_max_right C_m C_E).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hC₃))
  have hC2 : C₂ ≤ C₃ := (le_max_right _ _).trans ((le_max_left _ _).trans hC₃)
  have hC₁ : 1 ≤ C₃ := (le_max_right _ _).trans hC₃
  have hrad : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃)) ≤ ρ₀ :=
    l7c_radius_small h𝒰 hb C₃ hC₁ ρ₀ hρ₀
  have hge1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 1
  have hvan := l7n_vanish_alg H' J Hd n P hvert
  refine ⟨I, C₃, K, hIc, hKmod, hK1, ?_⟩
  filter_upwards [H'.V_loci.sub, hrad, hge1, hEl, hmin, hΘ, hvan, hcontr, habs, hvert]
    with ℓ hXℓ hradℓ hge1ℓ hElℓ hminℓ hΘℓ hvanℓ hconℓ habsℓ hvℓ
  intro x hxV hmk hball
  have hr0 : 0 ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃)) := Real.rpow_nonneg hb0.le _
  have hxB : x ∈ S.fibreBall Gf amb η ρ₀ := ⟨hmk, fun j => (hball j).trans hradℓ⟩
  have hxX : x ∈ S.X amb η := hXℓ hxV
  have hball_E : x ∈ S.fibreBall Gf amb η (‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C_E))) :=
    ⟨hmk, fun j => (hball j).trans (l7c_radius_mono hb hCE hge1ℓ)⟩
  have hball_m : ∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C_m)) :=
    fun j => (hball j).trans (l7c_radius_mono hb hCm hge1ℓ)
  have hball_2 : ∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₂)) :=
    fun j => (hball j).trans (l7c_radius_mono hb hC2 hge1ℓ)
  obtain ⟨hEi, hRx, -⟩ := hElℓ x hball_E
  have hsup : (⨆ j, ‖x j - amb.ι (η j)‖) ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃)) :=
    Real.iSup_le hball hr0
  have hEr : ∀ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ ≤
      Λ_E * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃)) :=
    fun i => (hEi i).trans (mul_le_mul_of_nonneg_left hsup hΛE)
  set r := ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₃)) with hr
  set Eall := ⨆ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ with hEall
  set Esub := ⨆ i : I, ‖aeval x (S.y i.1) - psEval (Gx x i.1) (amb.ι Gf.θ)‖ with hEsub
  have hEall0 : 0 ≤ Eall := Real.iSup_nonneg fun i => norm_nonneg _
  have hEsub0 : 0 ≤ Esub := Real.iSup_nonneg fun i => norm_nonneg _
  have hEall_le : Eall ≤ Λ_E * r := Real.iSup_le hEr (mul_nonneg hΛE hr0)
  have hEi_le : ∀ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ ≤ Eall :=
    fun i => le_ciSup (f := fun i : Fin S.D => ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖)
      (Set.finite_range _).bddAbove i
  have hEsub_le : ∀ i : I, ‖aeval x (S.y i.1) - psEval (Gx x i.1) (amb.ι Gf.θ)‖ ≤ Esub :=
    fun i => le_ciSup (f := fun i : I => ‖aeval x (S.y i.1) - psEval (Gx x i.1) (amb.ι Gf.θ)‖)
      (Set.finite_range _).bddAbove i
  have hJ1ℓ : 1 ≤ J ℓ := l7c_J_pos (J ℓ) hvℓ.powJ
  have hJ0 : J ℓ ≠ 0 := by omega
  -- level-`N` analytic point `b` (the `hcontr` point with `Y^{[J]}`)
  obtain ⟨θN, hθN⟩ := IsAlgClosed.exists_pow_nat_eq (amb.ι Gf.θ)
    (pow_pos (Fintype.card_pos (α := 𝔽)) (N ℓ))
  have hbP : ∀ j, aeval (Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N ℓ))
      (fun k => amb.ι (Gf.marking k)))
      (fun k => (psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N ℓ)) ^ J ℓ)) (P ℓ j) = 0 := by
    intro j
    have h := hconℓ x hxV hmk hball_2 (N ℓ) j θN hθN
    rw [l7_powY_point (S := S)] at h
    exact h
  have hpt := l7c_point_sum (S := S) Gx ρ₀ hdisc hDiff x hxB hxX hmk (N ℓ) θN hθN (J ℓ)
    hvℓ.powJ
  obtain ⟨eV, heV⟩ : ∃ eV : Fin S.NN → M, eV = Fin.append (Fin.append
      (fun _ : Fin S.m => (0 : M)) (fun _ : Fin (S.h + 1) => (0 : M)))
      (fun k : Fin S.D => ∑ l, aeval x ((S.AN (Fintype.card 𝔽) (N ℓ) k l).eval
        (MvPolynomial.X (S.mark 0))) ^ J ℓ *
          (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ) := ⟨_, rfl⟩
  have hpt2 : Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N ℓ))
      (fun k => amb.ι (Gf.marking k)))
      (fun k => (psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N ℓ)) ^ J ℓ) =
        fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i) + eV i := by
    rw [heV]; exact hpt
  have hbP' : ∀ j, aeval (fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i) + eV i) (P ℓ j) = 0 := by
    intro j; rw [← hpt2]; exact hbP j
  obtain ⟨hDΘ, hAΘ, hYΘ, hXΘ⟩ := hΘℓ x hRx
  have hU0 : 0 ≤ Eall ^ J ℓ := pow_nonneg hEall0 _
  have hUr : Eall ^ J ℓ ≤ (Λ_E * r) ^ J ℓ := pow_le_pow_left₀ hEall0 hEall_le _
  have hsmall : K ℓ * Eall ^ J ℓ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hUr (hK0 ℓ)) habsℓ
  have hΘU : Θ ℓ * Eall ^ J ℓ ≤ 1 :=
    le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hΘK ℓ) hU0) hsmall)
  -- bounds on the increment `u_l = (G_l(θ) - y_l)^J`
  have hu : ∀ l, ‖(psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ‖ ≤ Eall ^ J ℓ :=
    fun l => by
      rw [norm_pow, norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) (hEi_le l) _
  have hsI : ∀ k : I, ‖(psEval (Gx x k.1) (amb.ι Gf.θ) - aeval x (S.y k.1)) ^ J ℓ‖ ≤
      Esub ^ J ℓ := fun k => by
    rw [norm_pow, norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (hEsub_le k) _
  have he : ∀ i, ‖eV i‖ ≤ Θ ℓ * Eall ^ J ℓ := by
    intro i; rw [heV]
    exact l7c_eVec_norm (S := S) (hΘ0 ℓ) hU0 (fun k l => aeval x
      ((S.AN (Fintype.card 𝔽) (N ℓ) k l).eval (MvPolynomial.X (S.mark 0))) ^ J ℓ)
      (fun l => (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ) hAΘ hu i
  -- Taylor expansion of `P_j` at the algebraic point, then the linear system
  have hlin : ∀ j, ‖∑ l, aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) j l) *
      (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ‖ ≤
        T ℓ * (Eall ^ J ℓ) ^ 2 := by
    intro j
    have hsum : ∑ i : Fin S.NN, aeval (fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i))
        (pderiv i (P ℓ j)) * eV i =
        ∑ l, aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) j l) *
          (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ := by
      rw [heV]
      exact l7c_lin (S := S) (N ℓ) (J ℓ) (P ℓ) j x
        (fun l => (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ)
    have htay : ‖aeval (fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i) + eV i) (P ℓ j) -
        aeval (fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i)) (P ℓ j) -
        ∑ i : Fin S.NN, aeval (fun i => aeval x (l7_algPt S (N ℓ) (J ℓ) i))
          (pderiv i (P ℓ j)) * eV i‖ ≤
        Θ ℓ ^ (P ℓ j).totalDegree * (Θ ℓ * Eall ^ J ℓ) ^ 2 :=
      l7_taylor (P ℓ j) _ _ (hΘ1 ℓ).1 (mul_nonneg (hΘ0 ℓ) hU0) hΘU
        (fun i => l7c_alg_norm (S := S) (N ℓ) (J ℓ) x hmk hRx (hΘ1 ℓ).2 hXΘ hYΘ i)
        he
    rw [hbP' j, hvanℓ (N ℓ) x hxV j, hsum] at htay
    simp only [sub_zero, zero_sub, norm_neg] at htay
    refine le_trans htay ?_
    have hpow : Θ ℓ ^ (P ℓ j).totalDegree ≤ Θ ℓ ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) :=
      pow_le_pow_right₀ (hΘ1 ℓ).1
        (Finset.le_sup (f := fun j => (P ℓ j).totalDegree) (Finset.mem_univ j))
    calc Θ ℓ ^ (P ℓ j).totalDegree * (Θ ℓ * Eall ^ J ℓ) ^ 2
        ≤ Θ ℓ ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) * (Θ ℓ * Eall ^ J ℓ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = T ℓ * (Eall ^ J ℓ) ^ 2 := by rw [hT]; ring
  -- solve the linear system with the minor of `l7_minor_eta`
  obtain ⟨rows, hrows⟩ := hminℓ
  obtain ⟨hdet, hinvb⟩ := hrows x hxV hmk hball_m
  have hcard : (S.D - μ) + I.card = S.D := by rw [hIc]; omega
  have hcore : ∀ k, ‖(psEval (Gx x k) (amb.ι Gf.θ) - aeval x (S.y k)) ^ J ℓ‖ ≤
      max (Esub ^ J ℓ) (Λ' ℓ * max (T ℓ * (Eall ^ J ℓ) ^ 2) (Θ ℓ * Esub ^ J ℓ)) :=
    l7_core I cols rows hinj hout hcard
      (fun j k => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) j k))
      (fun l => (psEval (Gx x l) (amb.ι Gf.θ) - aeval x (S.y l)) ^ J ℓ)
      (hΘ0 ℓ) (hT0 ℓ) hU0 (pow_nonneg hEsub0 _) (hΛ'0 ℓ)
      (fun j k => hDΘ j k) (fun k hk => hsI ⟨k, hk⟩) hlin
      (Matrix.of fun a b => aeval x (l7_DmPoly S (N ℓ) (J ℓ) (P ℓ) (rows a) (cols b)))
      (fun a b => rfl) hdet (fun a b => by rw [hΛ']; exact le_trans (hinvb a b) (le_max_left _ _))
  -- absorption: `Eall^J ≤ K Esub^J`, then take `J`-th roots
  have hkey : Eall ^ J ℓ ≤ K ℓ * Esub ^ J ℓ := by
    rcases isEmpty_or_nonempty (Fin S.D) with hE | hE
    · have hE0 : Eall = 0 := by rw [hEall]; exact Real.iSup_of_isEmpty _
      rw [hE0, zero_pow hJ0]
      exact mul_nonneg (hK0 ℓ) (pow_nonneg hEsub0 _)
    · obtain ⟨k0, hk0⟩ := exists_eq_ciSup_of_finite
        (f := fun i => ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖)
      have hk0' : ‖aeval x (S.y k0) - psEval (Gx x k0) (amb.ι Gf.θ)‖ = Eall := hk0
      have hnorm : ‖(psEval (Gx x k0) (amb.ι Gf.θ) - aeval x (S.y k0)) ^ J ℓ‖ = Eall ^ J ℓ := by
        rw [norm_pow, norm_sub_rev, hk0']
      have h0 := hcore k0
      rw [hnorm] at h0
      rcases le_max_iff.mp h0 with h1 | h2
      · exact h1.trans (le_mul_of_one_le_left (pow_nonneg hEsub0 _) (hK1 ℓ))
      · rw [mul_max_of_nonneg _ _ (hΛ'0 ℓ)] at h2
        rcases le_max_iff.mp h2 with h3 | h4
        · have h5 : Λ' ℓ * (T ℓ * (Eall ^ J ℓ) ^ 2) ≤ K ℓ * (Eall ^ J ℓ) ^ 2 := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hΛTK ℓ) (sq_nonneg _)
          have hU_zero : Eall ^ J ℓ = 0 := by
            by_contra hne
            have hpos : 0 < Eall ^ J ℓ := lt_of_le_of_ne hU0 (Ne.symm hne)
            nlinarith [mul_lt_mul_of_pos_right hsmall hpos]
          rw [hU_zero]
          exact mul_nonneg (hK0 ℓ) (pow_nonneg hEsub0 _)
        · have h6 : Λ' ℓ * (Θ ℓ * Esub ^ J ℓ) ≤ K ℓ * Esub ^ J ℓ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hΛΘK ℓ) (pow_nonneg hEsub0 _)
          exact h4.trans h6
  have hEsubJ : K ℓ * Esub ^ J ℓ ≤ (K ℓ * Esub) ^ J ℓ := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (hK1 ℓ) hJ0) (pow_nonneg hEsub0 _)
  exact (pow_le_pow_iff_left₀ hEall0 (mul_nonneg (hK0 ℓ) hEsub0) hJ0).mp (hkey.trans hEsubJ)

end DenisAxSchanuel
