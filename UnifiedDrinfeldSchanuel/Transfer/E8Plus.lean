module

public import UnifiedDrinfeldSchanuel.Exponential.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# E8 with an explicit unit-type denominator (for X6a)

`exists_approximants_good` is `exists_approximants` with the conclusion
`‖β(τ)‖ = 1` on the closed disc replaced by the stronger, field-independent condition
`GoodPoly q β`: `β(0) = 1` and `‖β_k‖ q^k < 1` for `k ≥ 1`. It implies `‖β(τ)‖ = 1` for every
`τ` of norm `≤ q` in every ultrametric extension, and `sup_k ‖β_k‖ = 1`. The proof is a copy of
`truncation_rational` and `exists_approximants` with the extra invariant carried along.
-/

namespace DenisAxSchanuel

open PowerSeries

/-- `β(0) = 1` and `‖β_k‖ q^k < 1` for `k ≥ 1`. -/
def GoodPoly {K : Type*} [NormedField K] (q : ℝ) (f : Polynomial K) : Prop :=
  f.coeff 0 = 1 ∧ ∀ k, 1 ≤ k → ‖f.coeff k‖ * q ^ k < 1

namespace GoodPoly

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {q : ℝ} {f g : Polynomial K}

theorem le_one (hq : 1 ≤ q) (h : GoodPoly q f) (k : ℕ) : ‖f.coeff k‖ * q ^ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h.1]
  · exact (h.2 k hk).le

theorem one : GoodPoly q (1 : Polynomial K) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [Polynomial.coeff_one]
  simp [Nat.pos_iff_ne_zero.mp hk]

theorem mul (hq : 1 ≤ q) (h1 : GoodPoly q f) (h2 : GoodPoly q g) : GoodPoly q (f * g) := by
  refine ⟨by rw [Polynomial.mul_coeff_zero, h1.1, h2.1, one_mul], fun k hk => ?_⟩
  rw [Polynomial.coeff_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal k).Nonempty := ⟨(0, k), by simp⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun x : ℕ × ℕ => f.coeff x.1 * g.coeff x.2)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hA := h1.le_one hq x.1
  have hB := h2.le_one hq x.2
  have hA0 : 0 ≤ ‖f.coeff x.1‖ * q ^ x.1 := by positivity
  have hB0 : 0 ≤ ‖g.coeff x.2‖ * q ^ x.2 := by positivity
  have hprod : ‖f.coeff x.1 * g.coeff x.2‖ * q ^ k =
      (‖f.coeff x.1‖ * q ^ x.1) * (‖g.coeff x.2‖ * q ^ x.2) := by
    rw [norm_mul, ← hx, pow_add]; ring
  calc ‖∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, f.coeff y.1 * g.coeff y.2‖ * q ^ k
      ≤ ‖f.coeff x.1 * g.coeff x.2‖ * q ^ k :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := hprod
    _ < 1 := by
        by_cases h0 : x.1 = 0
        · have hx2 : 1 ≤ x.2 := by omega
          have := h2.2 x.2 hx2
          calc _ ≤ 1 * (‖g.coeff x.2‖ * q ^ x.2) := mul_le_mul_of_nonneg_right hA hB0
            _ < 1 := by linarith
        · have hx1 : 1 ≤ x.1 := by omega
          have := h1.2 x.1 hx1
          calc _ ≤ (‖f.coeff x.1‖ * q ^ x.1) * 1 := mul_le_mul_of_nonneg_left hB hA0
            _ < 1 := by linarith

theorem pow (h : GoodPoly q f) (hq : 1 ≤ q) (n : ℕ) : GoodPoly q (f ^ n) := by
  induction n with
  | zero => simpa using (one : GoodPoly q (1 : Polynomial K))
  | succ n ih => rw [pow_succ]; exact ih.mul hq h

theorem prod (hq : 1 ≤ q) {ι : Type*} {s : Finset ι} {F : ι → Polynomial K}
    (h : ∀ i ∈ s, GoodPoly q (F i)) : GoodPoly q (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one : GoodPoly q (1 : Polynomial K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hq
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Evaluation in any ultrametric extension on the closed disc of radius `q`. -/
theorem norm_eval {E : Type*} [NormedField E] [IsUltrametricDist E] (hq : 1 ≤ q)
    (h : GoodPoly q f) (ι : K →+* E) (hι : ∀ x, ‖ι x‖ = ‖x‖) (τ : E) (hτ : ‖τ‖ ≤ q) :
    ‖(f.map ι).eval τ‖ = 1 := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hterm : ∀ k ∈ Finset.range (f.natDegree + 1), 1 ≤ k →
      ‖ι (f.coeff k) * τ ^ k‖ < 1 := by
    intro k _ hk
    rw [norm_mul, hι, norm_pow]
    calc ‖f.coeff k‖ * ‖τ‖ ^ k ≤ ‖f.coeff k‖ * q ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hτ k) (norm_nonneg _)
      _ < 1 := h.2 k hk
  rw [Finset.sum_range_succ']
  simp only [h.1, map_one, pow_zero, mul_one]
  have hrest : ‖∑ k ∈ Finset.range f.natDegree, ι (f.coeff (k + 1)) * τ ^ (k + 1)‖ < 1 := by
    by_cases hz : Finset.range f.natDegree = ∅
    · rw [hz]; simp
    · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (Finset.nonempty_iff_ne_empty.mpr hz)
        (fun k => ι (f.coeff (k + 1)) * τ ^ (k + 1))
      refine lt_of_le_of_lt hle (hterm (x + 1) ?_ (by omega))
      rw [Finset.mem_range] at hx ⊢; omega
  have : ‖(1 : E) + ∑ k ∈ Finset.range f.natDegree, ι (f.coeff (k + 1)) * τ ^ (k + 1)‖ = 1 := by
    rw [add_comm]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]; exact max_eq_right hrest.le
    · rw [norm_one]; exact ne_of_lt hrest
  rw [add_comm]
  exact this

end GoodPoly

namespace DrinfeldData

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
variable (φ : DrinfeldData Fq K) [KinfAlg Fq K]

private lemma two_le_Q0' : 2 ≤ φ.Q0 := by
  unfold DrinfeldData.Q0
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ φ.s := Nat.pow_le_pow_right (by norm_num) φ.s_pos
    _ ≤ Fintype.card Fq ^ φ.s := Nat.pow_le_pow_left hq φ.s

/-- E8-2 with `GoodPoly`. -/
theorem truncation_rational_good (u : K) (a : ℕ) (j : Fin φ.r) (N : ℕ) :
    ∃ (A β : Polynomial K) (γ : PowerSeries K),
      (A.natDegree ≤ (a + 1) * N) ∧ (β.natDegree ≤ (a + 1) * N) ∧
      GoodPoly (Fintype.card Fq : ℝ) β ∧ (β : PowerSeries K) * γ = 1 ∧
      ∑ n ∈ Finset.range N, φ.pfTerm u a j n = (A : PowerSeries K) * γ := by
  classical
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  let c : ℕ → K := fun n => (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))
  let fac : ℕ → Polynomial K := fun n => 1 - Polynomial.C (c n) * Polynomial.X
  let α : ℕ → K := fun n =>
    φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1))
  let F : ℕ → PowerSeries K := fun n =>
    (1 - PowerSeries.C (c n) * PowerSeries.X) ^ (a + 1)
  let β : Polynomial K := ∏ n ∈ Finset.range N, (fac n) ^ (a + 1)
  let An : ℕ → Polynomial K := fun n => Polynomial.C (α n * c n ^ (a + 1)) *
      ∏ m ∈ (Finset.range N).erase n, (fac m) ^ (a + 1)
  let A : Polynomial K := ∑ n ∈ Finset.range N, An n
  let term : ℕ → PowerSeries K := fun n => PowerSeries.C (α n * c n ^ (a + 1)) *
      PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val
  have hpf_eq : ∀ n, φ.pfTerm u a j n = term n := by
    intro n
    ext b
    dsimp [term, α, c]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    rw [show (PowerSeries.invOneSubPow K (a + 1)).val =
        PowerSeries.mk (fun m => (Nat.choose (a + m) a : K)) from
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := K) (d := a)]
    rw [PowerSeries.coeff_mk]
    dsimp [DrinfeldData.pfTerm]
    rw [PowerSeries.coeff_mk]
    have hexp : (a + 1) + b = b + a + 1 := by omega
    calc
      φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
          ((b + a).choose a : K) *
          (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1))
          = φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
              ((b + a).choose a : K) *
              ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (b + a + 1) := by
                rw [← pow_mul]
      _ = (φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
              ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (a + 1)) *
            (((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ b *
              (Nat.choose (a + b) a : K)) := by
            have hc0 : ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (b + a + 1) =
                ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (a + 1) *
                  ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ b := by
              rw [← pow_add]
              congr 1
              omega
            have hch : (Nat.choose (b + a) a : K) = (Nat.choose (a + b) a : K) := by
              rw [Nat.add_comm b a]
            rw [hc0, hch]
            ring
  have hfac_deg : ∀ n, (fac n).natDegree ≤ 1 := by
    intro n
    dsimp [fac]
    have h1 : (Polynomial.C (c n) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hC : (Polynomial.C (c n)).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X]
      exact (add_le_add hC hX).trans (by norm_num)
    have hone : (1 : Polynomial K).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_one]
      exact zero_le_one
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hone h1)
  have hprod_deg : ∀ s : Finset ℕ,
      ((∏ m ∈ s, (fac m) ^ (a + 1)).natDegree) ≤ (a + 1) * s.card := by
    intro s
    calc
      ((∏ m ∈ s, (fac m) ^ (a + 1)).natDegree)
          ≤ ∑ m ∈ s, ((fac m) ^ (a + 1)).natDegree :=
            Polynomial.natDegree_prod_le (s := s) (f := fun m => (fac m) ^ (a + 1))
      _ ≤ ∑ _m ∈ s, (a + 1) := by
            refine Finset.sum_le_sum ?_
            intro m hm
            have hle := Nat.mul_le_mul_left (a + 1) (hfac_deg m)
            simpa using (Polynomial.natDegree_pow_le (p := fac m) (n := a + 1)).trans hle
      _ = (a + 1) * s.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfac_coe : ∀ n, ((fac n : Polynomial K) : PowerSeries K) =
      1 - PowerSeries.C (c n) * PowerSeries.X := by
    intro n
    dsimp [fac]
    simp
  have hprod_coe : ∀ s : Finset ℕ,
      ((∏ m ∈ s, (fac m) ^ (a + 1) : Polynomial K) : PowerSeries K) =
        ∏ m ∈ s, F m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [F]
    | insert m s hm ih =>
        rw [Finset.prod_insert hm, Finset.prod_insert hm]
        rw [Polynomial.coe_mul]
        rw [Polynomial.coe_pow]
        have hfac_pow : ((fac m : Polynomial K) : PowerSeries K) ^ (a + 1) = F m := by
          rw [hfac_coe m]
        rw [hfac_pow, ih]
  have hβ_coe_F : (β : PowerSeries K) = ∏ n ∈ Finset.range N, F n := by
    dsimp [β]
    exact hprod_coe (Finset.range N)
  have hAn_coe : ∀ n, (An n : PowerSeries K) =
      PowerSeries.C (α n * c n ^ (a + 1)) *
        ∏ m ∈ (Finset.range N).erase n, F m := by
    intro n
    dsimp [An]
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    rw [hprod_coe ((Finset.range N).erase n)]
  have hinv_pow : ∀ d : ℕ,
      (PowerSeries.invOneSubPow K d).val * (1 - PowerSeries.X) ^ d = 1 := by
    intro d
    cases d with
    | zero => simp [PowerSeries.invOneSubPow_zero]
    | succ d => exact (PowerSeries.invOneSubPow K (d + 1)).val_inv
  have hfac_inv : ∀ n,
      PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val * F n = 1 := by
    intro n
    have h := congrArg (PowerSeries.rescale (c n)) (hinv_pow (a + 1))
    dsimp [F]
    simpa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] using h
  have hβ_term : ∀ n ∈ Finset.range N,
      (β : PowerSeries K) * φ.pfTerm u a j n = (An n : PowerSeries K) := by
    intro n hn
    rw [hpf_eq n, hAn_coe n, hβ_coe_F]
    dsimp [term]
    rw [← Finset.mul_prod_erase (Finset.range N) (fun m => F m) hn]
    calc
      (F n * ∏ m ∈ (Finset.range N).erase n, F m) *
          (PowerSeries.C (α n * c n ^ (a + 1)) *
            PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val)
          = (F n * PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val) *
              (PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m) := by
                ring
      _ = 1 * (PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m) := by
                have hv : F n *
                    PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val = 1 :=
                  (mul_comm _ _).trans (hfac_inv n)
                rw [hv]
      _ = PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m := one_mul _
  have hsum_coe (s : Finset ℕ) : ((∑ n ∈ s, An n : Polynomial K) : PowerSeries K) =
      ∑ n ∈ s, (An n : PowerSeries K) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm, Polynomial.coe_add, ih]
  have hbetaS : (β : PowerSeries K) * (∑ n ∈ Finset.range N, φ.pfTerm u a j n) =
      (A : PowerSeries K) := by
    rw [Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range N, (β : PowerSeries K) * φ.pfTerm u a j n) =
        ∑ n ∈ Finset.range N, (An n : PowerSeries K) :=
      Finset.sum_congr rfl (fun n hn => hβ_term n hn)
    rw [hsum]
    dsimp [A]
    exact (hsum_coe (Finset.range N)).symm
  have hq_gt_one : 1 < (Fintype.card Fq : ℝ) := by
    have := Fintype.one_lt_card (α := Fq)
    exact_mod_cast this
  have hq_pos : 0 < (Fintype.card Fq : ℝ) := by linarith
  have hq_ne : (Fintype.card Fq : ℝ) ≠ 0 := by linarith
  have htheta_norm : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) :=
    ‹KinfAlg Fq K›.norm_theta
  have hc_lt : ∀ (n : ℕ) (τ : K), ‖τ‖ ≤ Fintype.card Fq → ‖c n * τ‖ < 1 := by
    intro n τ hτ
    have hM2 : 2 ≤ φ.Q0 ^ (n + j.1 + 1) := by
      have hbase : 2 ≤ φ.Q0 := two_le_Q0' (φ := φ)
      calc
        2 ≤ φ.Q0 := hbase
        _ = φ.Q0 ^ 1 := (pow_one _).symm
        _ ≤ φ.Q0 ^ (n + j.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqinv0 : 0 ≤ (Fintype.card Fq : ℝ)⁻¹ := inv_nonneg.mpr hq_pos.le
    have hqinv1 : (Fintype.card Fq : ℝ)⁻¹ ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have hmul : (Fintype.card Fq : ℝ) * 1 <
          (Fintype.card Fq : ℝ) * (Fintype.card Fq : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_left hgt hq_pos
      rw [mul_inv_cancel₀ hq_ne, mul_one] at hmul
      linarith
    have hpowle : ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) ≤
        ((Fintype.card Fq : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one hqinv0 hqinv1 hM2
    calc
      ‖c n * τ‖ = ‖c n‖ * ‖τ‖ := norm_mul _ _
      _ = ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) * ‖τ‖ := by
            dsimp [c]
            rw [norm_pow, norm_inv, htheta_norm]
      _ ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) *
            (Fintype.card Fq : ℝ) :=
            mul_le_mul_of_nonneg_left hτ (pow_nonneg hqinv0 _)
      _ ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ 2 * (Fintype.card Fq : ℝ) :=
            mul_le_mul_of_nonneg_right hpowle (by linarith)
      _ = (Fintype.card Fq : ℝ)⁻¹ := by
            rw [sq]
            field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hq_gt_one
  have hfac_eval_norm : ∀ (n : ℕ) (τ : K), ‖τ‖ ≤ Fintype.card Fq →
      ‖(fac n).eval τ‖ = 1 := by
    intro n τ hτ
    have hx := hc_lt n τ hτ
    dsimp [fac]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hle : ‖(1 : K) - c n * τ‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max 1 (-(c n * τ))).trans ?_
      rw [norm_neg]
      exact max_le (by norm_num) hx.le
    have hge : 1 ≤ ‖(1 : K) - c n * τ‖ := by
      by_contra hlt
      push_neg at hlt
      have hadd := IsUltrametricDist.norm_add_le_max ((1 : K) - c n * τ) (c n * τ)
      have hnorm : ‖((1 : K) - c n * τ) + c n * τ‖ = 1 := by
        have h1 : ((1 : K) - c n * τ) + c n * τ = 1 := by ring
        rw [h1, norm_one]
      rw [hnorm] at hadd
      have hmax_lt : max ‖(1 : K) - c n * τ‖ ‖c n * τ‖ < 1 := max_lt hlt hx
      linarith
    exact le_antisymm hle hge
  have hβ_eval_norm : ∀ τ : K, ‖τ‖ ≤ Fintype.card Fq → ‖β.eval τ‖ = 1 := by
    intro τ hτ
    have hprod : (∏ n ∈ Finset.range N, ‖(fac n ^ (a + 1)).eval τ‖) = 1 := by
      rw [Finset.prod_eq_one]
      intro n hn
      rw [Polynomial.eval_pow, norm_pow, hfac_eval_norm n τ hτ, one_pow]
    dsimp [β]
    rw [Polynomial.eval_prod]
    calc
      ‖∏ n ∈ Finset.range N, (fac n ^ (a + 1)).eval τ‖
          = ∏ n ∈ Finset.range N, ‖(fac n ^ (a + 1)).eval τ‖ := norm_prod _ _
      _ = 1 := hprod
  have hconstβ : PowerSeries.constantCoeff (β : PowerSeries K) = 1 := by
    rw [hβ_coe_F]
    dsimp [F]
    simp
  have hβγ : (β : PowerSeries K) * (β : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hconstβ]; exact one_ne_zero)
  have hGoodfac : ∀ n, GoodPoly (Fintype.card Fq : ℝ) (fac n) := by
    intro n
    have h1 : ‖c n‖ * (Fintype.card Fq : ℝ) < 1 := by
      have := hc_lt n (theta Fq K) (le_of_eq htheta_norm)
      rwa [norm_mul, htheta_norm] at this
    refine ⟨by simp [fac], fun k hk => ?_⟩
    dsimp only [fac]
    by_cases hk1 : k = 1
    · subst hk1
      simpa [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X] using h1
    · have : (1 - Polynomial.C (c n) * Polynomial.X : Polynomial K).coeff k = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
        intro h; exact absurd h.symm hk1
      rw [this]
      simp
  have hGoodβ : GoodPoly (Fintype.card Fq : ℝ) β := by
    dsimp only [β]
    exact GoodPoly.prod hq_gt_one.le (fun n _ => (hGoodfac n).pow hq_gt_one.le (a + 1))
  refine ⟨A, β, (β : PowerSeries K)⁻¹, ?_, ?_, hGoodβ, hβγ, ?_⟩
  · dsimp [A]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.range N) An ?_
    intro n hn
    dsimp [An]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (hprod_deg ((Finset.range N).erase n)).trans ?_
    have hcard : ((Finset.range N).erase n).card ≤ N := by
      simpa using (Finset.card_erase_le (s := Finset.range N) (a := n))
    exact Nat.mul_le_mul_left (a + 1) hcard
  · dsimp [β]
    simpa using hprod_deg (Finset.range N)
  · calc
      (∑ n ∈ Finset.range N, φ.pfTerm u a j n)
          = 1 * (∑ n ∈ Finset.range N, φ.pfTerm u a j n) := (one_mul _).symm
      _ = ((β : PowerSeries K)⁻¹ * (β : PowerSeries K)) *
            (∑ n ∈ Finset.range N, φ.pfTerm u a j n) := by
            rw [PowerSeries.inv_mul_cancel _ (by rw [hconstβ]; exact one_ne_zero)]
      _ = (β : PowerSeries K)⁻¹ *
            ((β : PowerSeries K) * (∑ n ∈ Finset.range N, φ.pfTerm u a j n)) := by
            rw [mul_assoc]
      _ = (β : PowerSeries K)⁻¹ * (A : PowerSeries K) := by rw [hbetaS]
      _ = (A : PowerSeries K) * (β : PowerSeries K)⁻¹ := mul_comm _ _


/-- E8 with `GoodPoly` (copy of `exists_approximants`). -/
theorem exists_approximants_good (u : K) (a : ℕ) (j : Fin φ.r) :
    ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ s : ℕ,
      ∃ (A β : Polynomial K) (γ : PowerSeries K),
        (A.natDegree : ℝ) ≤ cA * (s + 1) ∧ (β.natDegree : ℝ) ≤ cA * (s + 1) ∧
        GoodPoly (Fintype.card Fq : ℝ) β ∧
        (β : PowerSeries K) * γ = 1 ∧
        discNorm (Fintype.card Fq) (hasseT a (φ.Gcol u j) - (A : PowerSeries K) * γ) ≤
          (Fintype.card Fq : ℝ) ^ (-(lam ^ s)) := by
  classical
  obtain ⟨s0, hs0⟩ := exists_tail_bound (φ := φ) u a j
  let lam : ℝ := (Fintype.card Fq : ℝ)
  let cA : ℝ := ((a + 1 : ℕ) : ℝ) * ((s0 : ℝ) + 1)
  have hlam1 : 1 < lam := by
    dsimp [lam]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hcA1 : 1 ≤ cA := by
    dsimp [cA]
    have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℕ) ≤ a + 1)
    have h2 : (1 : ℝ) ≤ (s0 : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((a + 1 : ℕ) : ℝ) * ((s0 : ℝ) + 1) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  refine ⟨lam, cA, hlam1, hcA1, fun s => ?_⟩
  obtain ⟨A, β, γ, hAdeg, hβdeg, hβgood, hβγ, hsum⟩ :=
    truncation_rational_good (φ := φ) u a j (s + s0)
  have hcast_le : (((a + 1) * (s + s0) : ℕ) : ℝ) ≤ cA * (s + 1) := by
    have h1 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by positivity
    have h2 : (s : ℝ) + (s0 : ℝ) ≤ ((s0 : ℝ) + 1) * ((s : ℝ) + 1) := by
      have hs0' : (0 : ℝ) ≤ (s : ℝ) := by positivity
      have hs00 : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 h1
    calc (((a + 1) * (s + s0) : ℕ) : ℝ)
        = ((a + 1 : ℕ) : ℝ) * ((s : ℝ) + (s0 : ℝ)) := by
          push_cast
          ring
      _ ≤ ((a + 1 : ℕ) : ℝ) * (((s0 : ℝ) + 1) * ((s : ℝ) + 1)) := h3
      _ = cA * (s + 1) := by
          dsimp [cA]
          ring
  refine ⟨A, β, γ, ?_, ?_, hβgood, hβγ, ?_⟩
  · have hAn : (A.natDegree : ℝ) ≤ (((a + 1) * (s + s0) : ℕ) : ℝ) := by
      exact_mod_cast hAdeg
    exact hAn.trans hcast_le
  · have hβn : (β.natDegree : ℝ) ≤ (((a + 1) * (s + s0) : ℕ) : ℝ) := by
      exact_mod_cast hβdeg
    exact hβn.trans hcast_le
  · have htail := hs0 s
    rw [hsum] at htail
    exact htail


end DrinfeldData

end DenisAxSchanuel
