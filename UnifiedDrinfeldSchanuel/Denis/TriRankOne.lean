module

public import UnifiedDrinfeldSchanuel.Denis.MultiRank

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Rank-one D9 triangular expansion (moved from `Denis/Basic.lean`)

The rank-one shifted column and Lemma `tri` (`d9_shift_exists`, `tri_carlitz_core`,
`tri_carlitz`) are collected after `Denis.MultiRank`, so that the rank-one evaluation
identity `d9t1_eval` follows from the general rank-`r` identity `d9_eval_general` at `r = 1`.
-/

namespace DenisAxSchanuel

open PowerSeries
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
variable [CinfField Fq K]

/-- Local copy of the `q`-power Frobenius automorphism of `K`. -/
private noncomputable def qPowRingHom (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : K →+* K where
  toFun x := x ^ Fintype.card Fq
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' a b := by
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    rw [hk, add_pow_char_pow]

/-- Local copy of the polynomial-to-`RatFunc` algebra map lemma. -/
private lemma rf_alg_eq_mk {L : Type*} [Field L] (P : Polynomial L) :
    algebraMap (Polynomial L) (RatFunc L) P =
      RatFunc.ofFractionRing (Localization.mk P (1 : nonZeroDivisors (Polynomial L))) := by
  simp

/-- Local copy: `coeffPow q` equals `PowerSeries.map` of the `q`-power Frobenius. -/
private lemma coeffPow_eq_map (f : PowerSeries K) :
    coeffPow (Fintype.card Fq) f = PowerSeries.map (qPowRingHom Fq K) f := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rfl

/-- D9-core, generic step: an element of the `RatFunc Fq`-algebra of functions `K → K` generated
by a family `x` is one polynomial in the family, uniformly in the point. -/
private lemma d9_adjoin_pointwise {ι : Type*} (x : ι → (K → K)) {f : K → K}
    (hf : f ∈ Algebra.adjoin (RatFunc Fq) (Set.range x)) :
    ∃ P : MvPolynomial ι (RatFunc Fq), ∀ u : K, f u = MvPolynomial.aeval (fun i => x i u) P := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  refine ⟨P, fun u => ?_⟩
  have h := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (f := x) (Pi.evalAlgHom (RatFunc Fq) (fun _ : K => K) u)) P
  simpa using h

/-- D9-core helper T4 (from E4d): the value at `θ` of the Hasse derivatives of the
order-zero shifted column is `γ_a(u)`. -/
private lemma d9_hasse_H0 (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (u : K) (a : ℕ) :
    ∑' b, PowerSeries.coeff b (hasseT a (H u 0)) * theta Fq K ^ b =
      addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u := by
  let _ : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  rw [hH0]
  have hQ : (carlitzData (Fq := Fq) (K := K)).Q0 = Fintype.card Fq := by
    simp [DrinfeldData.Q0, carlitzData]
  have h := DrinfeldData.eval_hasseT_Gcol (φ := carlitzData (Fq := Fq) (K := K)) u a
    ⟨0, Nat.one_pos⟩
  rw [hQ] at h
  exact h

private lemma carlitzAxSchanuel_expCoeff_pow_card {Fq : Type*} [Field Fq] [Fintype Fq] (a : ℕ) :
    CarlitzAxSchanuel.expCoeff Fq (Fintype.card Fq ^ a) =
      (CarlitzAxSchanuel.Dk Fq a)⁻¹ := by
  unfold CarlitzAxSchanuel.expCoeff
  have hex : ∃ k : ℕ, Fintype.card Fq ^ a = Fintype.card Fq ^ k := ⟨a, rfl⟩
  rw [dif_pos hex]
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hfind : Nat.find hex = a := by
    apply Nat.pow_right_injective hq2
    exact (Nat.find_spec hex).symm
  rw [hfind]

private lemma carlitzData_expCoeff_eq {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] (m : ℕ) :
    (carlitzData (Fq := Fq) (K := K)).expCoeff m =
      algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq m)⁻¹ := by
  induction m with
  | zero =>
      simp [DrinfeldData.expCoeff, CarlitzAxSchanuel.Dk, Carlitz.D_zero]
  | succ m ih =>
      rw [show (carlitzData (Fq := Fq) (K := K)).expCoeff (m + 1) =
          (theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K)⁻¹ *
            (carlitzData (Fq := Fq) (K := K)).expCoeff m ^ Fintype.card Fq by
        simp [DrinfeldData.expCoeff, carlitzData, DrinfeldData.Q0]]
      rw [ih]
      have hDk_succ := Carlitz.D_succ (Fq := Fq) m
      have hDk_inv : (CarlitzAxSchanuel.Dk Fq (m + 1))⁻¹ =
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket Fq (m + 1)))⁻¹ *
            (CarlitzAxSchanuel.Dk Fq m)⁻¹ ^ Fintype.card Fq := by
        unfold CarlitzAxSchanuel.Dk
        rw [hDk_succ, map_mul, map_pow]
        simp only [Carlitz.q]
        rw [mul_inv, inv_pow, mul_comm]
      rw [hDk_inv, map_mul, map_pow]
      simp only [map_inv₀, map_pow]
      have hbr : algebraMap (RatFunc Fq) K
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket Fq (m + 1))) =
            theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K := by
        simp [Carlitz.bracket, theta, map_sub, map_pow, RatFunc.algebraMap_X, Carlitz.q]
      rw [hbr]

private lemma carlitzHyperExp_zero_eq_expVal {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] (u : K) :
    carlitzHyperExp (Fq := Fq) 0 u =
      (carlitzData (Fq := Fq) (K := K)).expVal u := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  let f : ℕ → K := fun m => algebraMap (RatFunc Fq) K
    (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * u ^ m
  have hsupp : Function.support f ⊆ Set.range (fun a : ℕ => Fintype.card Fq ^ a) := by
    intro m hm
    by_contra hnot
    have hzero : CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m = 0 := by
      apply CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 0 m
      rintro ⟨a, ha⟩
      apply hnot
      refine ⟨a, ?_⟩
      simpa [CarlitzAxSchanuelB.qRank] using ha.symm
    exact hm (by simp [f, hzero])
  change (∑' m, f m) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  rw [tsum_range f (fun a b h => Nat.pow_right_injective hq2 h)]
  unfold DrinfeldData.expVal addConst
  apply tsum_congr
  intro a
  dsimp [f]
  rw [CarlitzAxSchanuelB.expRankCoeff_one_zero_eq_expCoeff]
  rw [carlitzAxSchanuel_expCoeff_pow_card]
  rw [carlitzData_expCoeff_eq (K := K) a]
  congr 1
  simp [carlitzData, DrinfeldData.Q0]

private lemma d9t1_L_const_ne_zero :
    PowerSeries.constantCoeff (PowerSeries.X -
      PowerSeries.C (theta Fq K ^ Fintype.card Fq) : PowerSeries K) ≠ 0 := by
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : 0 < Fintype.card Fq := Fintype.card_pos
    have hqreal : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast hqpos
    linarith
  simp [PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, pow_ne_zero _ hθne]

private noncomputable def d9t1_H (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (u : K) : ℕ → PowerSeries K :=
  WellFounded.fix (wellFounded_lt (α := ℕ)) (C := fun _ => PowerSeries K)
    (fun n g =>
      if hn : n = 0 then
        (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩
      else
        (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq) : PowerSeries K)⁻¹ *
          ((if Fintype.card Fq ≤ n then
              g (n - Fintype.card Fq) (by
                have hqpos : 0 < Fintype.card Fq := Fintype.card_pos
                omega) else 0) +
            (if hp : Fintype.card Fq ∣ n then
              coeffPow (Fintype.card Fq)
                  (g (n / Fintype.card Fq) (by
                    have hq2 : 2 ≤ Fintype.card Fq := by
                      have := Fintype.one_lt_card (α := Fq)
                      omega
                    exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)))
                - PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^
                    Fintype.card Fq)
             else 0)))

private lemma d9t1_H_zero (u : K) :
    d9t1_H Fq K u 0 =
      (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ := by
  rw [d9t1_H, WellFounded.fix_eq]
  simp

private lemma d9t1_H_nonzero (u : K) (n : ℕ) (hn : n ≠ 0) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq) : PowerSeries K) *
        d9t1_H Fq K u n =
      (if Fintype.card Fq ≤ n then d9t1_H Fq K u (n - Fintype.card Fq) else 0) +
        (if Fintype.card Fq ∣ n then
          coeffPow (Fintype.card Fq) (d9t1_H Fq K u (n / Fintype.card Fq)) -
            PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^
              Fintype.card Fq)
         else 0) := by
  rw [d9t1_H, WellFounded.fix_eq]
  simp only [dif_neg hn, dite_eq_ite]
  rw [← mul_assoc, PowerSeries.mul_inv_cancel _
    (d9t1_L_const_ne_zero (Fq := Fq) (K := K)), one_mul]

private lemma d9t1_hrec_zero (u : K) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) *
        (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ =
      coeffPow (Fintype.card Fq)
          ((carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩) -
        PowerSeries.C (carlitzHyperExp (Fq := Fq) 0 u ^ Fintype.card Fq) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  let φ := carlitzData (Fq := Fq) (K := K)
  have hQ : φ.Q0 = Fintype.card Fq := by
    simp [φ, carlitzData, DrinfeldData.Q0]
  have h := DrinfeldData.comp_series (φ := φ) u ⟨0, Nat.one_pos⟩
  rw [hQ] at h
  have hr1 : φ.r = 1 := rfl
  have hA : φ.Amat ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ =
      Polynomial.X - Polynomial.C (theta Fq K ^ Fintype.card Fq) := by
    unfold DrinfeldData.Amat
    simp [φ, carlitzData, DrinfeldData.Q0]
  have hsum : ∑ k : Fin φ.r, (φ.Amat ⟨0, Nat.one_pos⟩ k : PowerSeries K) * φ.Gcol u k =
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) *
        φ.Gcol u ⟨0, Nat.one_pos⟩ := by
    rw [Finset.sum_eq_single ⟨0, Nat.one_pos⟩]
    · simp [hA]
    · intro k _ hk
      have hk0 : k.1 = 0 := by
        have := k.2; have := hr1; omega
      exact absurd (Fin.ext hk0) hk
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hb : φ.bvec (φ.expVal u) ⟨0, Nat.one_pos⟩ =
      (carlitzData (Fq := Fq) (K := K)).expVal u ^ Fintype.card Fq := by
    unfold DrinfeldData.bvec
    simp [φ, carlitzData, DrinfeldData.Q0]
  rw [hsum, hb] at h
  rw [carlitzHyperExp_zero_eq_expVal (Fq := Fq) (K := K) u]
  linear_combination -h

/-- D9-T1 helper (evaluation identity, SORRIED). For any sequence `H` satisfying the
shifted-column recursion `(comp)` (a) and initial value (b), the `t`-Hasse derivatives of its
coefficients at `θ` sum to `e^{[a]}(u) - [a=0]·u`. This is the `(tel)`/`θ ↦ θ + w` content
split out of `d9_shift_exists`. -/
lemma d9t1_eval (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 =
      (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^
                Fintype.card Fq)
           else 0))
    (u : K) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1),
        ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
      carlitzHyperExp (Fq := Fq) a u - if a = 0 then u else 0 := by
  have hH0' : ∀ u : K, H u 0 =
      (carlitzRankData (Fq := Fq) (K := K) 1 (by omega)).Gcol u ⟨0, Nat.one_pos⟩ := by
    intro u
    have h := hH0 u
    simpa [carlitzRankData, carlitzData] using h
  have hrec' : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ 1)) * H u n =
          (if Fintype.card Fq ^ 1 ≤ n then H u (n - Fintype.card Fq ^ 1) else 0) +
          (if Fintype.card Fq ^ 1 ∣ n then
            coeffPow (Fintype.card Fq ^ 1) (H u (n / Fintype.card Fq ^ 1)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) 1 (n / Fintype.card Fq ^ 1) u ^
                Fintype.card Fq ^ 1)
           else 0) := by
    intro u n
    have h := hrec u n
    simpa [carlitzRankData, carlitzData, carlitzRankHyperExp, carlitzHyperExp] using h
  have h := d9_eval_general (Fq := Fq) (K := K) 1 (by omega) H hH0' hrec' u a
  simpa [carlitzRankHyperExp, carlitzHyperExp] using h

/-- D9-core helper T1 (shifted column, existence). For each `u` there is a sequence
`H u n = [w^n] G(w,t)` of power series in `t` (the `θ ↦ θ + w` shift of the column `G_u`) with
(a) `H u 0 = G_u`; (b) the shifted (comp) relation `σG(w^q,t) = (t - (θ+w)^q) G(w,t) + v(w)^q`
read coefficientwise in `w`, where `σ` is `coeffPow q` and `v(w) = ∑_a e^{[a]}(u) w^a`;
(c) the shifted (tel) identity `G(w,θ+w) = v(w) - u`, read coefficientwise in `w`. -/
lemma d9_shift_exists :
    ∃ H : K → ℕ → PowerSeries K, ∀ u : K,
      H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ ∧
      (∀ n : ℕ, (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0)) ∧
      (∀ a : ℕ, ∑ i ∈ Finset.range (a + 1),
          ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
        carlitzHyperExp (Fq := Fq) a u - if a = 0 then u else 0) := by
  let H : K → ℕ → PowerSeries K := fun u => d9t1_H Fq K u
  have hH0 : ∀ u : K, H u 0 =
      (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ :=
    fun u => d9t1_H_zero u
  have hrecH : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^
                Fintype.card Fq)
           else 0) := by
    intro u n
    by_cases hn : n = 0
    · subst n
      have hqle : ¬ Fintype.card Fq ≤ 0 := by
        have := Fintype.card_pos (α := Fq)
        omega
      have h0 : H u 0 =
          (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ := hH0 u
      simp only [hqle, if_false, if_true, dvd_zero, Nat.zero_div, zero_add]
      rw [h0]
      exact d9t1_hrec_zero u
    · simpa [H] using d9t1_H_nonzero (Fq := Fq) (K := K) u n hn
  refine ⟨H, fun u => ⟨hH0 u, fun n => hrecH u n, fun a => ?_⟩⟩
  exact d9t1_eval H hH0 hrecH u a

/-- D9-T2 helper: the generating set `{γ_j : j ≤ k} ∪ {e^{[b]} : b < i}` of `d9_hasse_affine`. -/
private def d9t2_gen (i k : ℕ) : Set (K → K) :=
  {f | ∃ j ≤ k, f = fun u : K =>
      addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
    {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}

private lemma d9t2_gen_mono (i : ℕ) {m k : ℕ} (hmk : m ≤ k) :
    d9t2_gen (Fq := Fq) (K := K) i m ⊆ d9t2_gen (Fq := Fq) (K := K) i k := by
  rintro f (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact Or.inl ⟨j, le_trans hj hmk, rfl⟩
  · exact Or.inr ⟨b, hb, rfl⟩

/-- D9-T2 helper: evaluate a polynomial whose coefficients are polynomials over `k` in the
`e^{[b]}(u)`, `b < i`, at the point `u` (the coefficients `P_u` of the structure relation). -/
noncomputable def d9t2_evalPoly (i : ℕ) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))) : Polynomial K :=
  Pm.map (MvPolynomial.aeval (R := RatFunc Fq)
    (fun b : Fin i => carlitzHyperExp (Fq := Fq) b.1 u)).toRingHom

private noncomputable def qFrobR (Fq : Type*) [Field Fq] [Fintype Fq] :
    RatFunc Fq →+* RatFunc Fq :=
  let q := Fintype.card Fq
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Fintype.card_pos (α := Fq))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  RatFunc.mapRingHom φ hφ

private lemma qFrobR_poly (P : Polynomial Fq) :
    qFrobR Fq (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.expand Fq (Fintype.card Fq) P) := by
  let q := Fintype.card Fq
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Fintype.card_pos (α := Fq))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  change RatFunc.map φ hφ (algebraMap (Polynomial Fq) (RatFunc Fq) P) = _
  rw [rf_alg_eq_mk, RatFunc.map_apply_ofFractionRing_mk]
  have h1 : (⟨φ (1 : Polynomial Fq), hφ (x := (1 : Polynomial Fq)) (by simp)⟩ :
      nonZeroDivisors (Polynomial Fq)) = 1 := by
    apply Subtype.ext
    simp [φ]
  have hr := (congr_arg (fun d => RatFunc.ofFractionRing (Localization.mk (φ P) d)) h1).trans
    (rf_alg_eq_mk (φ P)).symm
  exact hr

private lemma qFrobR_X : qFrobR Fq (RatFunc.X : RatFunc Fq) =
    (RatFunc.X : RatFunc Fq) ^ Fintype.card Fq := by
  change qFrobR Fq (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) =
    (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) ^ Fintype.card Fq
  rw [qFrobR_poly, Polynomial.expand_X]
  simp

private lemma qFrobR_injective : Function.Injective (qFrobR Fq) := by
  let q := Fintype.card Fq
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Fintype.card_pos (α := Fq))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  exact RatFunc.map_injective φ hφ hinj

private lemma qPowRingHom_emb_expand (P : Polynomial Fq) :
    qPowRingHom Fq K ((algebraMap (RatFunc Fq) K) (algebraMap (Polynomial Fq) (RatFunc Fq) P)) =
      (algebraMap (RatFunc Fq) K) (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.expand Fq (Fintype.card Fq) P)) := by
  let q := Fintype.card Fq
  let emb : Polynomial Fq →+* K :=
    (algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
  let embFq : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  have hC : ∀ (c : Fq), (emb (Polynomial.C c)) ^ Fintype.card Fq = emb (Polynomial.C c) := by
    intro c
    have hc : emb (Polynomial.C c) = embFq c := by simp [emb, embFq]
    rw [hc, ← map_pow, FiniteField.pow_card]
  change qPowRingHom Fq K (emb P) = emb (Polynomial.expand Fq q P)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add, map_add, map_add, hP, hQ]
      exact (map_add emb _ _).symm
  | monomial n c =>
      rw [Polynomial.expand_monomial]
      rw [show Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n from
        (Polynomial.C_mul_X_pow_eq_monomial).symm]
      rw [show Polynomial.monomial (n * q) c = Polynomial.C c * Polynomial.X ^ (n * q) from
        (Polynomial.C_mul_X_pow_eq_monomial).symm]
      change (emb (Polynomial.C c * Polynomial.X ^ n) : K) ^ q =
        emb (Polynomial.C c * Polynomial.X ^ (n * q))
      rw [map_mul, map_mul, map_pow, map_pow]
      rw [mul_pow]
      rw [hC c]
      congr 1
      ring

private lemma qFrobR_alg (r : RatFunc Fq) :
    algebraMap (RatFunc Fq) K (qFrobR Fq r) =
      (algebraMap (RatFunc Fq) K r) ^ Fintype.card Fq := by
  let f : RatFunc Fq →+* K := (algebraMap (RatFunc Fq) K).comp (qFrobR Fq)
  let g : RatFunc Fq →+* K := (qPowRingHom Fq K).comp (algebraMap (RatFunc Fq) K)
  have hfg : f = g := by
    apply IsFractionRing.ringHom_ext (A := Polynomial Fq)
    intro P
    change algebraMap (RatFunc Fq) K (qFrobR Fq
      (algebraMap (Polynomial Fq) (RatFunc Fq) P)) =
      qPowRingHom Fq K (algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) P))
    rw [qFrobR_poly, qPowRingHom_emb_expand]
  have h := DFunLike.congr_fun hfg r
  simpa [f, g, qPowRingHom] using h

private noncomputable def d9t2_twistMV {m i : ℕ} (h : m ≤ i) :
    MvPolynomial (Fin m) (RatFunc Fq) →+* MvPolynomial (Fin i) (RatFunc Fq) :=
  (MvPolynomial.rename (Fin.castLE h)).toRingHom.comp
    ((MvPolynomial.expand (Fintype.card Fq) (σ := Fin m) (R := RatFunc Fq)).toRingHom.comp
      (MvPolynomial.map (qFrobR Fq)))

private noncomputable def d9t2_twistPM {m i : ℕ} (h : m ≤ i)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Pm.map (d9t2_twistMV h)

private noncomputable def d9t2_liftPM {m i : ℕ} (h : m ≤ i)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Pm.map (MvPolynomial.rename (Fin.castLE h)).toRingHom

private noncomputable def d9t2_coeffPM (i : ℕ)
    (D : Polynomial (RatFunc Fq)) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  D.map (MvPolynomial.C (σ := Fin i) (R := RatFunc Fq))

private noncomputable def d9t2_constVarPow (i : ℕ) (b : Fin i) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Polynomial.C (MvPolynomial.X b ^ Fintype.card Fq)

private lemma aeval_map_qFrobR {m : ℕ} (E : Fin m → K)
    (P : MvPolynomial (Fin m) (RatFunc Fq)) :
    MvPolynomial.aeval (R := RatFunc Fq) (fun b => E b ^ Fintype.card Fq)
        (MvPolynomial.map (qFrobR Fq) P) =
      (MvPolynomial.aeval (R := RatFunc Fq) E P) ^ Fintype.card Fq := by
  let f : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b => E b ^ Fintype.card Fq)).toRingHom.comp
      (MvPolynomial.map (qFrobR Fq))
  let g : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (qPowRingHom Fq K).comp (MvPolynomial.aeval (R := RatFunc Fq) E).toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, MvPolynomial.aeval_C]
      simpa [qPowRingHom] using qFrobR_alg (Fq := Fq) (K := K) r
    · intro b
      simp [f, g, qPowRingHom]
  have h := DFunLike.congr_fun hfg P
  simpa [f, g, qPowRingHom] using h

private lemma aeval_qFrobMV {m i : ℕ} (h : m ≤ i) (u : K)
    (P : MvPolynomial (Fin m) (RatFunc Fq)) :
    MvPolynomial.aeval (R := RatFunc Fq)
        (fun b : Fin i => carlitzHyperExp (Fq := Fq) b.1 u)
        (d9t2_twistMV (Fq := Fq) h P) =
      (MvPolynomial.aeval (R := RatFunc Fq)
        (fun b : Fin m => carlitzHyperExp (Fq := Fq) b.1 u) P) ^
        Fintype.card Fq := by
  dsimp [d9t2_twistMV]
  rw [MvPolynomial.aeval_rename]
  rw [MvPolynomial.aeval_expand]
  have hcomp : ((fun b : Fin i => carlitzHyperExp (Fq := Fq) b.1 u) ∘
      (Fin.castLE h : Fin m → Fin i)) ^ Fintype.card Fq =
      (fun b : Fin m => carlitzHyperExp (Fq := Fq) b.1 u ^ Fintype.card Fq) := by
    funext b
    rfl
  rw [hcomp]
  exact aeval_map_qFrobR (Fq := Fq) (K := K)
    (fun b : Fin m => carlitzHyperExp (Fq := Fq) b.1 u) P

private lemma d9t2_evalPoly_lift {m i : ℕ} (h : m ≤ i) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_liftPM (Fq := Fq) h Pm) =
      d9t2_evalPoly (Fq := Fq) (K := K) m u Pm := by
  let f : MvPolynomial (Fin i) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin i => carlitzHyperExp (Fq := Fq) b.1 u)).toRingHom
  let g : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin m => carlitzHyperExp (Fq := Fq) b.1 u)).toRingHom
  have hfg : f.comp (MvPolynomial.rename (Fin.castLE h)).toRingHom = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, g]
    · intro b
      simp [f, g]
  unfold d9t2_evalPoly d9t2_liftPM
  rw [Polynomial.map_map]
  exact congrArg (fun hh : MvPolynomial (Fin m) (RatFunc Fq) →+* K =>
    Pm.map hh) hfg

private lemma d9t2_evalPoly_twist {m i : ℕ} (h : m ≤ i) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM (Fq := Fq) h Pm) =
      (d9t2_evalPoly (Fq := Fq) (K := K) m u Pm).map (qPowRingHom Fq K) := by
  unfold d9t2_evalPoly d9t2_twistPM
  ext n
  simp only [Polynomial.coeff_map]
  change MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin i => carlitzHyperExp (Fq := Fq) b.1 u)
      (d9t2_twistMV (Fq := Fq) h (Pm.coeff n)) =
    qPowRingHom Fq K (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin m => carlitzHyperExp (Fq := Fq) b.1 u) (Pm.coeff n))
  rw [aeval_qFrobMV]
  rfl

private lemma d9t2_evalPoly_coeffPM (i : ℕ) (u : K) (D : Polynomial (RatFunc Fq)) :
    d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_coeffPM (Fq := Fq) i D) =
      D.map (algebraMap (RatFunc Fq) K) := by
  unfold d9t2_evalPoly d9t2_coeffPM
  rw [Polynomial.map_map]
  congr 1
  ext r
  simp

private lemma d9t2_evalPoly_constVarPow (i : ℕ) (u : K) (b : Fin i) :
    d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_constVarPow (Fq := Fq) i b) =
      Polynomial.C (carlitzHyperExp (Fq := Fq) b.1 u ^ Fintype.card Fq) := by
  simp [d9t2_evalPoly, d9t2_constVarPow]

private lemma d9t2_map_alg_twist (D : Polynomial (RatFunc Fq)) :
    PowerSeries.map (qPowRingHom Fq K)
        (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) =
      ((((D.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
        PowerSeries K)) := by
  ext n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]
  exact (qFrobR_alg (D.coeff n)).symm

private noncomputable def d9t2_factor (j : ℕ) : Polynomial (RatFunc Fq) :=
  Polynomial.X - Polynomial.C (RatFunc.X ^ (Fintype.card Fq ^ j))

private lemma d9t2_factor_map_coe (j : ℕ) :
    (((d9t2_factor (Fq := Fq) j).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
        PowerSeries K) =
      PowerSeries.X - PowerSeries.C
        (theta Fq K ^ (Fintype.card Fq ^ j)) := by
  simp [d9t2_factor, theta, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]

private lemma d9t2_factor_eval_ne_zero (j : ℕ) (hj : 1 ≤ j) :
    Polynomial.aeval (theta Fq K) (d9t2_factor (Fq := Fq) j) ≠ 0 := by
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hpow2 : 2 ≤ Fintype.card Fq ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (Fintype.card Fq) ^ j := Nat.pow_le_pow_left hq2 j
  have hne1 : Fintype.card Fq ^ j ≠ 1 := by omega
  have hXne : (RatFunc.X : RatFunc Fq) ≠
      (RatFunc.X : RatFunc Fq) ^ (Fintype.card Fq ^ j) := by
    intro h
    change algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X =
      (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) ^
        (Fintype.card Fq ^ j) at h
    rw [← map_pow] at h
    have hp := IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h
    have hc := congrArg (fun P : Polynomial Fq => P.coeff 1) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
    exact hne1 hc.symm
  have haev : Polynomial.aeval (theta Fq K) (d9t2_factor (Fq := Fq) j) =
      theta Fq K - theta Fq K ^ (Fintype.card Fq ^ j) := by
    simp [d9t2_factor, theta, map_pow]
  intro h0
  rw [haev] at h0
  have hθeq : theta Fq K = theta Fq K ^ (Fintype.card Fq ^ j) := sub_eq_zero.mp h0
  have hrat : (RatFunc.X : RatFunc Fq) =
      (RatFunc.X : RatFunc Fq) ^ (Fintype.card Fq ^ j) := by
    apply (algebraMap (RatFunc Fq) K).injective
    simpa [theta, map_pow] using hθeq
  exact hXne hrat

private def d9t2_DGood (D : Polynomial (RatFunc Fq)) : Prop :=
  ∃ (c : RatFunc Fq) (l : List ℕ), c ≠ 0 ∧ (∀ j ∈ l, 1 ≤ j) ∧
    D = Polynomial.C c * (l.map (fun j => d9t2_factor (Fq := Fq) j)).prod

private lemma d9t2_DGood_one : d9t2_DGood (Fq := Fq) (1 : Polynomial (RatFunc Fq)) := by
  refine ⟨1, [], one_ne_zero, by simp, ?_⟩
  simp

private lemma d9t2_DGood_factor_one :
    d9t2_DGood (Fq := Fq) (d9t2_factor (Fq := Fq) 1) := by
  refine ⟨1, [1], one_ne_zero, by simp, ?_⟩
  simp [d9t2_factor]

private lemma d9t2_DGood_mul {D1 D2 : Polynomial (RatFunc Fq)}
    (h1 : d9t2_DGood (Fq := Fq) D1) (h2 : d9t2_DGood (Fq := Fq) D2) :
    d9t2_DGood (Fq := Fq) (D1 * D2) := by
  rcases h1 with ⟨c1, l1, hc1, hl1, rfl⟩
  rcases h2 with ⟨c2, l2, hc2, hl2, rfl⟩
  refine ⟨c1 * c2, l1 ++ l2, mul_ne_zero hc1 hc2, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hl1 j h
    · exact hl2 j h
  · simp [List.map_append, List.prod_append, Polynomial.C_mul]
    ring

private lemma d9t2_factor_map_qFrobR (j : ℕ) :
    (d9t2_factor (Fq := Fq) j).map (qFrobR Fq) =
      d9t2_factor (Fq := Fq) (j + 1) := by
  unfold d9t2_factor
  have hp : qFrobR Fq ((RatFunc.X : RatFunc Fq) ^ (Fintype.card Fq ^ j)) =
      (RatFunc.X : RatFunc Fq) ^ (Fintype.card Fq ^ (j + 1)) := by
    rw [map_pow, qFrobR_X, ← pow_mul]
    congr 1
    rw [pow_succ']
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hp]

private lemma d9t2_DGood_twist {D : Polynomial (RatFunc Fq)}
    (hD : d9t2_DGood (Fq := Fq) D) :
    d9t2_DGood (Fq := Fq) (D.map (qFrobR Fq)) := by
  rcases hD with ⟨c, l, hc, hl, rfl⟩
  refine ⟨qFrobR Fq c, l.map (· + 1), ?_, ?_, ?_⟩
  · intro h0
    apply hc
    apply qFrobR_injective
    simpa using h0
  · intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have := hl j hj
    omega
  · have hprod : ∀ (l : List ℕ),
        (Polynomial.map (qFrobR Fq) (l.map (fun j => d9t2_factor (Fq := Fq) j)).prod) =
          (l.map (fun j => d9t2_factor (Fq := Fq) (j + 1))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons j t ih =>
          simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, ih,
            d9t2_factor_map_qFrobR]
    rw [Polynomial.map_mul, Polynomial.map_C, hprod, List.map_map]
    rfl

private lemma d9t2_DGood_eval_ne_zero
    (D : Polynomial (RatFunc Fq)) (hD : d9t2_DGood (Fq := Fq) D) :
    Polynomial.aeval (theta Fq K) D ≠ 0 := by
  rcases hD with ⟨c, l, hc, hl, rfl⟩
  have hcK : algebraMap (RatFunc Fq) K c ≠ 0 := by
    intro h0
    exact hc ((algebraMap (RatFunc Fq) K).injective (by simpa using h0))
  have hprod : ∀ (l : List ℕ), (∀ j ∈ l, 1 ≤ j) →
      Polynomial.aeval (theta Fq K)
        (l.map (fun j => d9t2_factor (Fq := Fq) j)).prod ≠ 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons j t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_ne_zero (d9t2_factor_eval_ne_zero j (hl j (by simp)))
          (ih fun k hk => hl k (by simp [hk]))
  rw [map_mul]
  have hC : Polynomial.aeval (theta Fq K) (Polynomial.C c) =
      algebraMap (RatFunc Fq) K c := by
    simp
  rw [hC]
  exact mul_ne_zero hcK (hprod l hl)

private lemma poly_map_qPowRingHom_coe (P : Polynomial K) :
    (((P.map (qPowRingHom Fq K) : Polynomial K) : PowerSeries K)) =
      PowerSeries.map (qPowRingHom Fq K) (P : PowerSeries K) := by
  ext n
  simp [PowerSeries.coeff_map, Polynomial.coeff_coe]

private lemma d9t2_structure_core (H : K → ℕ → PowerSeries K)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0))
    (i : ℕ) :
    ∃ (D : Polynomial (RatFunc Fq)) (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      Polynomial.aeval (theta Fq K) D ≠ 0 ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K) := by
  let q := Fintype.card Fq
  have hqpos : 0 < q := Fintype.card_pos
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqreal : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast hqpos
    linarith
  have hmain : ∀ i : ℕ, ∃ (D : Polynomial (RatFunc Fq))
      (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      d9t2_DGood (Fq := Fq) D ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((d9t2_evalPoly (Fq := Fq) (K := K) i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((d9t2_evalPoly (Fq := Fq) (K := K) i u Qm : Polynomial K) : PowerSeries K) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi0 : i = 0
      · subst i
        refine ⟨1, 1, 0, d9t2_DGood_one, ?_⟩
        intro u
        simp [d9t2_evalPoly]
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        by_cases hiq : i < q
        · have hqle : ¬ q ≤ i := by omega
          have hndvd : ¬ q ∣ i := by
            intro hd
            have := Nat.le_of_dvd hi_pos hd
            omega
          have hLne : (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) ≠ 0 := by
            intro h0
            have hc := congrArg PowerSeries.constantCoeff h0
            simp [PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C] at hc
            exact pow_ne_zero q hθne (by simpa using hc)
          have hHiu : ∀ u : K, H u i = 0 := by
            intro u
            have hLu := hrec u i
            change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
              (if q ≤ i then H u (i - q) else 0) +
              (if q ∣ i then coeffPow q (H u (i / q)) -
                PowerSeries.C (carlitzHyperExp (Fq := Fq) (i / q) u ^ q) else 0) at hLu
            simp only [if_neg hqle, if_neg hndvd, add_zero] at hLu
            rcases mul_eq_zero.mp hLu with h | h
            · exact absurd h hLne
            · exact h
          refine ⟨1, 0, 0, d9t2_DGood_one, ?_⟩
          intro u
          rw [hHiu u]
          simp [d9t2_evalPoly]
        · have hiq_le : q ≤ i := by omega
          by_cases hdvd : q ∣ i
          · -- divisible case
            let m := i / q
            have hqm : q * m = i := by
              simpa [m] using Nat.mul_div_cancel' hdvd
            have hm_pos : 0 < m := by
              have : 0 < i / q := Nat.div_pos hiq_le hqpos
              simpa [m] using this
            have hm_lt : m < i := by
              have hlt : m < q * m := by
                calc m = 1 * m := (one_mul m).symm
                  _ < q * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
              omega
            have hsub_lt : i - q < i := by omega
            have hle : i - q ≤ i := Nat.sub_le i q
            have hm_le_i : m ≤ i := by
              simpa [m] using Nat.div_le_self i q
            obtain ⟨D2, P2, Q2, hg2, hid2⟩ := ih m hm_lt
            obtain ⟨D1, P1, Q1, hg1, hid1⟩ := ih (i - q) hsub_lt
            -- algebra abbreviations
            let TP2 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_twistPM hm_le_i P2
            let TQ2 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_twistPM hm_le_i Q2
            let LP1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_liftPM hle P1
            let LQ1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_liftPM hle Q1
            let CD1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_coeffPM (Fq := Fq) i D1
            let CTD : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              d9t2_coeffPM (Fq := Fq) i (D2.map (qFrobR Fq))
            let CL : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              d9t2_coeffPM (Fq := Fq) i (d9t2_factor (Fq := Fq) 1)
            let Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              CD1 * TP2 * CL + LP1 * CTD
            let Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              CD1 * TP2 * d9t2_constVarPow (Fq := Fq) i ⟨0, hi_pos⟩ +
              CD1 * TQ2 + LQ1 * CTD -
              CD1 * CTD * d9t2_constVarPow (Fq := Fq) i ⟨m, hm_lt⟩
            let D : Polynomial (RatFunc Fq) := D1 * (D2.map (qFrobR Fq)) * d9t2_factor (Fq := Fq) 1
            have hgD : d9t2_DGood (Fq := Fq) D :=
              d9t2_DGood_mul (d9t2_DGood_mul hg1 (d9t2_DGood_twist hg2))
                d9t2_DGood_factor_one
            refine ⟨D, Pm, Qm, hgD, ?_⟩
            intro u
            -- abbreviations for power series polynomials
            have hP1i : (((d9t2_evalPoly (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) (i - q) u P1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LP1, d9t2_evalPoly_lift]
            have hQ1i : (((d9t2_evalPoly (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) (i - q) u Q1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LQ1, d9t2_evalPoly_lift]
            have hD1e : (((d9t2_evalPoly (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                PowerSeries K)) =
                (((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) := by
              simp [CD1, d9t2_evalPoly_coeffPM]
            have hTDe : (((d9t2_evalPoly (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                PowerSeries K)) =
                ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) := by
              simp [CTD, d9t2_evalPoly_coeffPM]
            have hLe : (((d9t2_evalPoly (Fq := Fq) (K := K) i u CL : Polynomial K) :
                PowerSeries K)) =
                ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) := by
              simp [CL, d9t2_evalPoly_coeffPM]
            have hLfac : ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                Polynomial K) : PowerSeries K)) =
                PowerSeries.X - PowerSeries.C (theta Fq K ^ q) := by
              simpa using d9t2_factor_map_coe (Fq := Fq) (K := K) 1
            have hPe : (((d9t2_evalPoly (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) : Polynomial K) :
                  PowerSeries K)) := rfl
            have hQe : (((d9t2_evalPoly (Fq := Fq) (K := K) i u TQ2 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i Q2) : Polynomial K) :
                  PowerSeries K)) := rfl
            -- hrec at 0 and i
            have hq0 : ¬ q ≤ 0 := by omega
            have hsig0 : PowerSeries.map (qPowRingHom Fq K) (H u 0) =
                (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 +
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) 0 u ^ q) := by
              have h0 := hrec u 0
              change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 =
                (if q ≤ 0 then H u (0 - q) else 0) +
                (if q ∣ 0 then coeffPow q (H u (0 / q)) -
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) (0 / q) u ^ q) else 0) at h0
              simp only [if_neg hq0, if_pos (dvd_zero q), Nat.zero_div, zero_add] at h0
              rw [eq_sub_iff_add_eq] at h0
              rw [← coeffPow_eq_map]
              exact h0.symm
            have hrecu := hrec u i
            have hsig_m : PowerSeries.map (qPowRingHom Fq K) (H u m) =
                (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i -
                  H u (i - q) + PowerSeries.C (carlitzHyperExp (Fq := Fq) m u ^ q) := by
              have hqle' : q ≤ i := hiq_le
              have hdvd' : q ∣ i := hdvd
              change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
                (if q ≤ i then H u (i - q) else 0) +
                (if q ∣ i then coeffPow q (H u (i / q)) -
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) (i / q) u ^ q) else 0) at hrecu
              have hdiv_eq : i / q = m := rfl
              simp only [if_pos hqle', if_pos hdvd', hdiv_eq] at hrecu
              rw [coeffPow_eq_map] at hrecu
              linear_combination -hrecu
            -- apply Frobenius to IH2
            have hσ2 := congrArg (PowerSeries.map (qPowRingHom Fq K)) (hid2 u)
            simp only [map_mul, map_add] at hσ2
            have hm_twP : PowerSeries.map (qPowRingHom Fq K)
                (((d9t2_evalPoly (Fq := Fq) (K := K) m u P2 : Polynomial K) :
                  PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) :
                  Polynomial K) : PowerSeries K)) := by
              rw [← poly_map_qPowRingHom_coe]
              rw [show (((d9t2_evalPoly (Fq := Fq) (K := K) m u P2).map (qPowRingHom Fq K) :
                    Polynomial K)) =
                  d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) from
                (d9t2_evalPoly_twist (Fq := Fq) (K := K) hm_le_i u P2).symm]
            have hm_twQ : PowerSeries.map (qPowRingHom Fq K)
                (((d9t2_evalPoly (Fq := Fq) (K := K) m u Q2 : Polynomial K) :
                  PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i Q2) :
                  Polynomial K) : PowerSeries K)) := by
              rw [← poly_map_qPowRingHom_coe]
              rw [show (((d9t2_evalPoly (Fq := Fq) (K := K) m u Q2).map (qPowRingHom Fq K) :
                    Polynomial K)) =
                  d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i Q2) from
                (d9t2_evalPoly_twist (Fq := Fq) (K := K) hm_le_i u Q2).symm]
            rw [d9t2_map_alg_twist (D := D2), hm_twP, hm_twQ] at hσ2
            rw [hsig0, hsig_m] at hσ2
            -- hσ2 is the Frobenius relation; isolate H_i
            have hkey :
                ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 +
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) 0 u ^ q) +
                (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i Q2) :
                    Polynomial K) : PowerSeries K)) +
                ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) * H u (i - q) -
                ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) m u ^ q) := by
              linear_combination hσ2
            -- multiply by D1 and use IH1
            have h1iu := hid1 u
            rw [← hP1i, ← hQ1i] at h1iu
            have hsubst := congrArg (fun x : PowerSeries K =>
              ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) * x) h1iu
            simp only [mul_add] at hsubst
            have hkey2 :
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q))) * H u i =
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0) +
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) 0 u ^ q)) +
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u (d9t2_twistPM hm_le_i Q2) :
                    Polynomial K) : PowerSeries K))) +
                ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  ((((d9t2_evalPoly (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                    PowerSeries K)) * H u 0 +
                   (((d9t2_evalPoly (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                    PowerSeries K))) -
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  PowerSeries.C (carlitzHyperExp (Fq := Fq) m u ^ q)) := by
              have hmul := congrArg (fun x : PowerSeries K =>
                (((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) * x) hkey
              simp only [mul_add, mul_sub] at hmul
              -- commutations for the Hsub term
              linear_combination hmul + hsubst
            -- final equality
            have hfinal :
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K))) * H u i =
                ((((d9t2_evalPoly (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CL : Polynomial K) :
                    PowerSeries K)) +
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K))) * H u 0 +
                ((((d9t2_evalPoly (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u
                    (d9t2_constVarPow (Fq := Fq) i ⟨0, hi_pos⟩) : Polynomial K) :
                    PowerSeries K)) +
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u TQ2 : Polynomial K) :
                    PowerSeries K)) +
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K)) -
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K)) *
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u
                    (d9t2_constVarPow (Fq := Fq) i ⟨m, hm_lt⟩) : Polynomial K) :
                    PowerSeries K))) := by
              rw [hD1e, hTDe, hLe, hLfac, hPe, hQe]
              rw [d9t2_evalPoly_constVarPow, d9t2_evalPoly_constVarPow]
              simp only [Polynomial.coe_C]
              linear_combination hkey2
            -- close final goal
            calc
              ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i
                = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                    ((((D2.map (qFrobR Fq)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                      PowerSeries K)) *
                    ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                      Polynomial K) : PowerSeries K))) * H u i := by
                      simp [D, Polynomial.map_mul, Polynomial.coe_mul, mul_assoc]
              _ = _ := hfinal
              _ = (((d9t2_evalPoly (Fq := Fq) (K := K) i u Pm : Polynomial K) :
                    PowerSeries K)) * H u 0 +
                  (((d9t2_evalPoly (Fq := Fq) (K := K) i u Qm : Polynomial K) :
                    PowerSeries K)) := by
                      simp [Pm, Qm, d9t2_evalPoly, Polynomial.map_add, Polynomial.map_mul,
                        Polynomial.map_sub, Polynomial.coe_add, Polynomial.coe_mul,
                        Polynomial.coe_sub]
          · -- not divisible case
            have hqle : q ≤ i := hiq_le
            have hsub_lt : i - q < i := by omega
            have hle : i - q ≤ i := Nat.sub_le i q
            obtain ⟨D1, P1, Q1, hg1, hid1⟩ := ih (i - q) hsub_lt
            let LP1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_liftPM hle P1
            let LQ1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := d9t2_liftPM hle Q1
            refine ⟨D1 * d9t2_factor (Fq := Fq) 1, LP1, LQ1,
              d9t2_DGood_mul hg1 d9t2_DGood_factor_one, ?_⟩
            intro u
            have hP1i : (((d9t2_evalPoly (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) (i - q) u P1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LP1, d9t2_evalPoly_lift]
            have hQ1i : (((d9t2_evalPoly (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                PowerSeries K)) =
                (((d9t2_evalPoly (Fq := Fq) (K := K) (i - q) u Q1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LQ1, d9t2_evalPoly_lift]
            have hrecu := hrec u i
            change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
              (if q ≤ i then H u (i - q) else 0) +
              (if q ∣ i then coeffPow q (H u (i / q)) -
                PowerSeries.C (carlitzHyperExp (Fq := Fq) (i / q) u ^ q) else 0) at hrecu
            simp only [if_pos hqle, if_neg hdvd, add_zero] at hrecu
            have hL' : ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                Polynomial K) : PowerSeries K)) =
                PowerSeries.X - PowerSeries.C (theta Fq K ^ q) := by
              simpa using d9t2_factor_map_coe (Fq := Fq) (K := K) 1
            have hIH := hid1 u
            rw [← hP1i, ← hQ1i] at hIH
            calc
              (((D1 * d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                  Polynomial K) : PowerSeries K) * H u i
                = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                    ((((d9t2_factor (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                      Polynomial K) : PowerSeries K))) * H u i := by
                      simp [Polynomial.map_mul, Polynomial.coe_mul]
              _ = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K))) *
                    H u (i - q) := by
                      rw [mul_assoc, hL', hrecu]
              _ = _ := hIH
  obtain ⟨D, Pm, Qm, hg, hid⟩ := hmain i
  exact ⟨D, Pm, Qm, d9t2_DGood_eval_ne_zero D hg, hid⟩


/-- D9-T2 sub-helper S1 (structure, algebraic). For each `i` there are `D` over `k`
(a nonzero constant times a product of factors `X - θ^{q^j}`, `j ≥ 1`, so `D(θ) ≠ 0`) and
polynomials `P, Q` over `k` in the `e^{[b]}(u)`, `b < i`, with
`D · H_i = P · H_0 + Q` for every `u`. Proof by strong induction on `i` from `hrec`: for
`q ∣ n`, multiply `(X - θ^q) H_n = H_{n-q} + σH_{n/q} - E^q` through by `σ(D_{n/q})`, and use
`σH_0 = (X - θ^q) H_0 + E_0^q` (from `hrec` at `n = 0`) and `σ(D P H_0 + …)` for the twist. -/
private lemma d9t2_structure (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0))
    (i : ℕ) :
    ∃ (D : Polynomial (RatFunc Fq)) (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      Polynomial.aeval (theta Fq K) D ≠ 0 ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K) := by
  exact d9t2_structure_core (Fq := Fq) (K := K) H hrec i

/-- D9-T2 helper (S2): `n ^ q = n` in `K` for the natural number `n` and `q = #𝔽_q`. -/
private lemma d9t2_natCast_pow_card (n : ℕ) :
    (n : K) ^ Fintype.card Fq = (n : K) := by
  let f : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  have hf : (n : K) = f (n : Fq) := by simp [f]
  rw [hf, ← map_pow, FiniteField.pow_card, ← hf]

/-- D9-T2 helper (S2): the Hasse coefficients of the coefficient-Frobenius `coeffPow q F` are the
`q`-th powers of those of `F` (the binomial coefficients lie in the prime field). -/
private lemma d9t2_coeff_hasse_frob (F : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (coeffPow (Fintype.card Fq) F)) =
      (PowerSeries.coeff m (hasseT k F)) ^ Fintype.card Fq := by
  simp only [coeff_hasseT, coeffPow, PowerSeries.coeff_mk, mul_pow, d9t2_natCast_pow_card]

/-- D9-T2 helper (S2): additivity of the coefficients of Hasse derivatives. -/
private lemma d9t2_coeff_hasse_add (A B : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (A + B)) =
      PowerSeries.coeff m (hasseT k A) + PowerSeries.coeff m (hasseT k B) := by
  simp only [coeff_hasseT, map_add, mul_add]

/-- D9-T2 helper (S2): subtractivity of the coefficients of Hasse derivatives. -/
private lemma d9t2_coeff_hasse_sub (A B : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (A - B)) =
      PowerSeries.coeff m (hasseT k A) - PowerSeries.coeff m (hasseT k B) := by
  simp only [coeff_hasseT, map_sub, mul_sub]

/-- D9-T2 helper (S2): a constant series has vanishing Hasse coefficients beyond degree `0`. -/
private lemma d9t2_coeff_hasse_C_pos (e : K) (k m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (hasseT k (PowerSeries.C e)) = 0 := by
  rw [coeff_hasseT, PowerSeries.coeff_C, if_neg (by omega), mul_zero]

/-- D9-T2 helper (S2): Hasse recursion at order `0` for `(X - c) F`. -/
private lemma d9t2_hasse_rel_zero (F : PowerSeries K) (c : K) (m : ℕ) :
    PowerSeries.coeff (m + 1) (hasseT 0 ((PowerSeries.X - PowerSeries.C c) * F)) =
      PowerSeries.coeff m (hasseT 0 F) - c * PowerSeries.coeff (m + 1) (hasseT 0 F) := by
  simp only [coeff_hasseT, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- D9-T2 helper (S2): Leibniz/Pascal identity for the Hasse derivatives of `(X - c) F` at order
`k + 1` (`𝒟^{[k+1]}(X F) = X 𝒟^{[k+1]} F + 𝒟^{[k]} F`). -/
private lemma d9t2_hasse_rel_succ (F : PowerSeries K) (c : K) (k m : ℕ) :
    PowerSeries.coeff (m + 1) (hasseT (k + 1) ((PowerSeries.X - PowerSeries.C c) * F)) =
      PowerSeries.coeff m (hasseT (k + 1) F) + PowerSeries.coeff (m + 1) (hasseT k F) -
        c * PowerSeries.coeff (m + 1) (hasseT (k + 1) F) := by
  have e1 : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
  have e2 : m + (k + 1) = m + k + 1 := by omega
  have e3 : m + 1 + k = m + k + 1 := by omega
  have pas : ((m + k + 1 + 1).choose (k + 1) : K) =
      ((m + k + 1).choose k : K) + ((m + k + 1).choose (k + 1) : K) := by
    rw [← Nat.cast_add, Nat.choose_succ_succ]
  simp only [coeff_hasseT, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, e1, e2, e3]
  rw [pas]
  ring

/-- D9-T2 helper (S2): a real contraction. If `m (b+1) ≤ max (ρ m b) (E (b+1))` with `0 ≤ ρ < 1`
and `E → 0`, then `m → 0` (ultrametric bookkeeping, no summability input). -/
private lemma d9t2_contract_real (m E : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm0 : ∀ b, 0 ≤ m b) (hE : Filter.Tendsto E Filter.atTop (nhds 0))
    (h : ∀ b, m (b + 1) ≤ max (ρ * m b) (E (b + 1))) :
    Filter.Tendsto m Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hE (ε / 2) (by linarith)
  have hEsmall : ∀ b, N1 ≤ b → E b ≤ ε / 2 := fun b hb => by
    have := hN1 b hb
    rw [Real.dist_eq, sub_zero] at this
    exact le_trans (le_abs_self _) this.le
  have hpos : (0 : ℝ) < ε / (2 * (m N1 + 1)) := by
    have := hm0 N1
    positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hρ1
  have hind : ∀ d : ℕ, m (N1 + d) ≤ max (ρ ^ d * m N1) (ε / 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : ρ * m (N1 + d) ≤ max (ρ ^ (d + 1) * m N1) (ε / 2) := by
        calc ρ * m (N1 + d) ≤ ρ * max (ρ ^ d * m N1) (ε / 2) :=
              mul_le_mul_of_nonneg_left ih hρ0
          _ = max (ρ * (ρ ^ d * m N1)) (ρ * (ε / 2)) := mul_max_of_nonneg _ _ hρ0
          _ ≤ max (ρ ^ (d + 1) * m N1) (ε / 2) := by
              apply max_le_max
              · exact le_of_eq (by ring)
              · exact mul_le_of_le_one_left (by linarith) hρ1.le
      have h2 : E (N1 + d + 1) ≤ ε / 2 := hEsmall _ (by omega)
      have e : N1 + (d + 1) = N1 + d + 1 := by ring
      rw [e]
      exact (h (N1 + d)).trans (max_le h1 (h2.trans (le_max_right _ _)))
  refine ⟨N1 + j, fun b hb => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = N1 + d := ⟨b - N1, by omega⟩
  have hdj : j ≤ d := by omega
  have hρd : ρ ^ d ≤ ρ ^ j := pow_le_pow_of_le_one hρ0 hρ1.le hdj
  have hA : ρ ^ j * (m N1 + 1) < ε / 2 := by
    rw [lt_div_iff₀ (by linarith [hm0 N1])] at hj
    linarith
  have hB : ρ ^ j * m N1 ≤ ρ ^ j * (m N1 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [hm0 N1]) (pow_nonneg hρ0 j)
  have hC : ρ ^ d * m N1 ≤ ρ ^ j * m N1 := mul_le_mul_of_nonneg_right hρd (hm0 N1)
  have hmb : m (N1 + d) ≤ ε / 2 := (hind d).trans (max_le (by linarith) (le_refl _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm0 _)]
  linarith

/-- D9-T2 helper (S2): the `θ`-scaled contraction in `K`. If `c = t^q`, `‖t‖ = q` and
`c s_{b+1} = t s_b + e_{b+1}` with `e → 0`, then `‖s_b‖ → 0`. -/
private lemma d9t2_contract_K (t c : K) (s e : ℕ → K) (hc : c = t ^ Fintype.card Fq)
    (ht : ‖t‖ = (Fintype.card Fq : ℝ))
    (hrel : ∀ b : ℕ, c * s (b + 1) = t * s b + e (b + 1))
    (he : Filter.Tendsto (fun b => ‖e b‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun b => ‖s b‖) Filter.atTop (nhds 0) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set Q : ℝ := (Fintype.card Fq : ℝ) with hQ
  have hQ1 : 1 < Q := by rw [hQ]; exact_mod_cast Fintype.one_lt_card
  have hN2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hCnorm : ‖c‖ = Q ^ Fintype.card Fq := by rw [hc, norm_pow, ht]
  have hCpos : 0 < Q ^ Fintype.card Fq := pow_pos (by linarith) _
  have hρ1 : Q / Q ^ Fintype.card Fq < 1 := by
    rw [div_lt_one hCpos]
    have : Q ^ 2 ≤ Q ^ Fintype.card Fq := pow_le_pow_right₀ hQ1.le hN2
    nlinarith
  have hm : ∀ b, ‖s (b + 1)‖ * Q ^ Fintype.card Fq ≤ max (Q * ‖s b‖) (‖e (b + 1)‖) := by
    intro b
    have h1 : ‖c * s (b + 1)‖ ≤ max (‖t * s b‖) (‖e (b + 1)‖) := by
      rw [hrel b]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_mul, norm_mul, hCnorm, ht] at h1
    linarith [h1, mul_comm (‖s (b + 1)‖) (Q ^ Fintype.card Fq)]
  have hm' : ∀ b, ‖s (b + 1)‖ ≤ max (Q / Q ^ Fintype.card Fq * ‖s b‖)
      (‖e (b + 1)‖ / Q ^ Fintype.card Fq) := by
    intro b
    calc ‖s (b + 1)‖ = (‖s (b + 1)‖ * Q ^ Fintype.card Fq) / Q ^ Fintype.card Fq := by
          field_simp
      _ ≤ max (Q * ‖s b‖) (‖e (b + 1)‖) / Q ^ Fintype.card Fq :=
          div_le_div_of_nonneg_right (hm b) hCpos.le
      _ = max (Q * ‖s b‖ / Q ^ Fintype.card Fq) (‖e (b + 1)‖ / Q ^ Fintype.card Fq) :=
          (max_div_div_right hCpos.le _ _).symm
      _ = max (Q / Q ^ Fintype.card Fq * ‖s b‖) (‖e (b + 1)‖ / Q ^ Fintype.card Fq) := by
          congr 1
          ring
  have hE : Filter.Tendsto (fun b => ‖e b‖ / Q ^ Fintype.card Fq) Filter.atTop (nhds 0) := by
    have := he.div_const (Q ^ Fintype.card Fq)
    rwa [zero_div] at this
  exact d9t2_contract_real (fun b => ‖s b‖) (fun b => ‖e b‖ / Q ^ Fintype.card Fq)
    (Q / Q ^ Fintype.card Fq) (by positivity) hρ1 (fun b => norm_nonneg _) hE hm'

/-- D9-T2 helper (S2): the level induction. If `R = (X - c) F`, `c = t^q`, `‖t‖ = q`, and the
scaled Hasse evaluations of `R` tend to `0` at every order, then so do those of `F`. -/
private lemma d9t2_level (F R : PowerSeries K) (c t : K) (hc : c = t ^ Fintype.card Fq)
    (ht : ‖t‖ = (Fintype.card Fq : ℝ))
    (hRF : R = (PowerSeries.X - PowerSeries.C c) * F)
    (hR : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k R) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖) Filter.atTop (nhds 0) := by
  induction k with
  | zero =>
    refine d9t2_contract_K t c (fun b => PowerSeries.coeff b (hasseT 0 F) * t ^ b)
      (fun b => -(PowerSeries.coeff b (hasseT 0 R) * t ^ b)) hc ht (fun b => ?_) ?_
    · show c * (PowerSeries.coeff (b + 1) (hasseT 0 F) * t ^ (b + 1)) =
        t * (PowerSeries.coeff b (hasseT 0 F) * t ^ b) +
          -(PowerSeries.coeff (b + 1) (hasseT 0 R) * t ^ (b + 1))
      rw [hRF, d9t2_hasse_rel_zero]
      ring
    · have hfun : (fun b => ‖-(PowerSeries.coeff b (hasseT 0 R) * t ^ b)‖) =
          fun b => ‖PowerSeries.coeff b (hasseT 0 R) * t ^ b‖ :=
        funext fun b => norm_neg _
      rw [hfun]
      exact hR 0
  | succ k ih =>
    refine d9t2_contract_K t c (fun b => PowerSeries.coeff b (hasseT (k + 1) F) * t ^ b)
      (fun b => PowerSeries.coeff b (hasseT k F) * t ^ b -
        PowerSeries.coeff b (hasseT (k + 1) R) * t ^ b) hc ht (fun b => ?_) ?_
    · show c * (PowerSeries.coeff (b + 1) (hasseT (k + 1) F) * t ^ (b + 1)) =
        t * (PowerSeries.coeff b (hasseT (k + 1) F) * t ^ b) +
          (PowerSeries.coeff (b + 1) (hasseT k F) * t ^ (b + 1) -
            PowerSeries.coeff (b + 1) (hasseT (k + 1) R) * t ^ (b + 1))
      rw [hRF, d9t2_hasse_rel_succ]
      ring
    · have h0 := ih.add (hR (k + 1))
      rw [add_zero] at h0
      refine squeeze_zero (fun b => norm_nonneg _) (fun b => ?_) h0
      exact norm_sub_le _ _

/-- D9-T2 helper (S2): the coefficient-Frobenius twist keeps the decay of the scaled Hasse
evaluations (`‖c‖^q ‖t‖^m ≤ (‖c‖ ‖t‖^m)^q` since `‖t‖ ≥ 1`). -/
private lemma d9t2_frob_tendsto (F : PowerSeries K) (k : ℕ) (t : K) (ht1 : 1 ≤ ‖t‖)
    (h : Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (coeffPow (Fintype.card Fq) F)) *
      t ^ m‖) Filter.atTop (nhds 0) := by
  have hN0 : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
  have key : ∀ m, ‖PowerSeries.coeff m (hasseT k (coeffPow (Fintype.card Fq) F)) * t ^ m‖ ≤
      ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖ ^ Fintype.card Fq := by
    intro m
    rw [d9t2_coeff_hasse_frob]
    simp only [norm_mul, norm_pow]
    have hle : ‖t‖ ^ m ≤ (‖t‖ ^ m) ^ Fintype.card Fq :=
      le_self_pow₀ (one_le_pow₀ ht1) hN0
    calc ‖PowerSeries.coeff m (hasseT k F)‖ ^ Fintype.card Fq * ‖t‖ ^ m
        ≤ ‖PowerSeries.coeff m (hasseT k F)‖ ^ Fintype.card Fq * (‖t‖ ^ m) ^ Fintype.card Fq :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)
      _ = (‖PowerSeries.coeff m (hasseT k F)‖ * ‖t‖ ^ m) ^ Fintype.card Fq := by rw [mul_pow]
  have hpow := h.pow (Fintype.card Fq)
  rw [zero_pow hN0] at hpow
  exact squeeze_zero (fun m => norm_nonneg _) key hpow

/-- D9-T2 helper (S2): the scaled Hasse evaluations of a constant series vanish eventually. -/
private lemma d9t2_C_tendsto (e : K) (k : ℕ) (t : K) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (PowerSeries.C e)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [d9t2_coeff_hasse_C_pos e k m hm, zero_mul, norm_zero]

/-- D9-T2 helper (S2): sums and differences preserve the decay of the scaled Hasse evaluations. -/
private lemma d9t2_add_tail (A B : PowerSeries K) (t : K)
    (hA : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k A) * t ^ m‖)
      Filter.atTop (nhds 0))
    (hB : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k B) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (A + B)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  have h := (hA k).add (hB k)
  rw [add_zero] at h
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h
  rw [d9t2_coeff_hasse_add, add_mul]
  exact norm_add_le _ _

/-- D9-T2 helper (S2): differences of two series with decaying scaled Hasse evaluations. -/
private lemma d9t2_sub_tail (A B : PowerSeries K) (t : K)
    (hA : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k A) * t ^ m‖)
      Filter.atTop (nhds 0))
    (hB : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k B) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (A - B)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  have h := (hA k).add (hB k)
  rw [add_zero] at h
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h
  rw [d9t2_coeff_hasse_sub, sub_mul]
  exact norm_sub_le _ _

/-- D9-T2 helper (S2, base case): the Hasse evaluations of the column `G_u` (the `n = 0` term)
decay, by the coefficient bound `E4b` (`isDisc_Gcol`) and `‖binom‖ ≤ 1`. -/
private lemma d9t2_base (u : K) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m
      (hasseT k ((carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)) * theta Fq K ^ m‖)
      Filter.atTop (nhds 0) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let _ : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hd : PowerSeries.IsRestricted ((Fintype.card Fq : ℕ) : ℝ)
      ((carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩) :=
    DrinfeldData.isDisc_Gcol (φ := carlitzData (Fq := Fq) (K := K)) u ⟨0, Nat.one_pos⟩
  rw [PowerSeries.isRestricted_iff'] at hd
  have hT := (Filter.tendsto_add_atTop_iff_nat k).2 hd
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hQ1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hT
  rw [coeff_hasseT, norm_mul, norm_mul, norm_pow, hθ]
  have hb : ‖(((m + k).choose k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  have hQm : (Fintype.card Fq : ℝ) ^ m ≤ (Fintype.card Fq : ℝ) ^ (m + k) :=
    pow_le_pow_right₀ hQ1 (by omega)
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hQm
    (by positivity) (by positivity)) (by simp)

/-- D9-T2 helper (S2): decay of the scaled Hasse evaluations of every `H_n`, by strong induction
on `n` (the recursion `hrec` expresses `(X - θ^q) H_n` through `H_{n-q}`, `σH_{n/q}` and a constant,
all of smaller index). -/
private lemma d9t2_pdef (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0)) :
    ∀ n : ℕ, ∀ (u : K) (k : ℕ), Filter.Tendsto (fun b => ‖PowerSeries.coeff b
      (hasseT k (H u n)) * theta Fq K ^ b‖) Filter.atTop (nhds 0) := by
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hθ1 : 1 ≤ ‖theta Fq K‖ := by
    rw [hθ]
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hH0 u]
      exact d9t2_base u k
    · have hN2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
      have hR : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k
          ((if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^
                Fintype.card Fq)
           else 0))) * theta Fq K ^ m‖) Filter.atTop (nhds 0) := by
        intro k
        refine d9t2_add_tail _ _ (theta Fq K) (fun k => ?_) (fun k => ?_) k
        · by_cases h1 : Fintype.card Fq ≤ n
          · simp only [if_pos h1]
            exact ih (n - Fintype.card Fq) (by omega) u k
          · simp only [if_neg h1]
            exact (tendsto_const_nhds (x := (0 : ℝ))).congr
              (fun m => by simp [coeff_hasseT])
        · by_cases h2 : Fintype.card Fq ∣ n
          · simp only [if_pos h2]
            refine d9t2_sub_tail _ _ (theta Fq K) (fun k => ?_) (fun k => ?_) k
            · exact d9t2_frob_tendsto (H u (n / Fintype.card Fq)) k (theta Fq K) hθ1
                (ih (n / Fintype.card Fq) (Nat.div_lt_self hn (by omega)) u k)
            · exact d9t2_C_tendsto _ k (theta Fq K)
          · simp only [if_neg h2]
            exact (tendsto_const_nhds (x := (0 : ℝ))).congr
              (fun m => by simp [coeff_hasseT])
      have hRF := (hrec u n).symm
      exact d9t2_level (H u n) _ (theta Fq K ^ Fintype.card Fq) (theta Fq K) rfl hθ hRF hR k

/-- D9-T2 sub-helper S2 (summability of the Hasse evaluations). The Hasse derivatives of `H_i` are summable
at `θ`; this is the convergence input for all evaluations below (for `i = 0` it is the
summability inside `DrinfeldData.eval_hasseT_Gcol`). -/
private lemma d9t2_summable (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0))
    (i k : ℕ) (u : K) :
    Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (d9t2_pdef (Fq := Fq) (K := K) H hH0 hrec i u k)

/-- D9-T2 helper: Cauchy product of two `θ`-evaluations in the ultrametric field `K`. The
nonarchimedean Cauchy product (`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`) needs only
summability of the two families and of the product family, which holds since `K` is
nonarchimedean (`NonarchimedeanRing` instance built from `IsUltrametricDist`). -/
private lemma d9t2_cauchy (F G : PowerSeries K)
    (hF : Summable (fun b : ℕ => PowerSeries.coeff b F * theta Fq K ^ b))
    (hG : Summable (fun b : ℕ => PowerSeries.coeff b G * theta Fq K ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b (F * G) * theta Fq K ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (F * G) * theta Fq K ^ b =
      (∑' b : ℕ, PowerSeries.coeff b F * theta Fq K ^ b) *
        (∑' b : ℕ, PowerSeries.coeff b G * theta Fq K ^ b) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  letI : NonarchimedeanRing K :=
    { toIsTopologicalRing := inferInstance
      is_nonarchimedean := (IsUltrametricDist.nonarchimedeanAddGroup (M := K)).is_nonarchimedean }
  have hprod := hF.mul_of_nonarchimedean hG
  have hkey : ∀ n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 F * theta Fq K ^ kl.1) *
        (PowerSeries.coeff kl.2 G * theta Fq K ^ kl.2) =
      PowerSeries.coeff n (F * G) * theta Fq K ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [← h, pow_add]
    ring
  have hsum : Summable (fun n : ℕ => PowerSeries.coeff n (F * G) * theta Fq K ^ n) := by
    have h := summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun b : ℕ => PowerSeries.coeff b F * theta Fq K ^ b)
      (g := fun b : ℕ => PowerSeries.coeff b G * theta Fq K ^ b) hprod
    exact (summable_congr hkey).mp h
  refine ⟨hsum, ?_⟩
  have h := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hF hG hprod
  rw [h]
  exact tsum_congr fun n => (hkey n).symm

/-- D9-T2 sub-helper S3 (Cauchy product for Hasse evaluations). If the Hasse
evaluations of `f` and `g` at `θ` are summable, so are those of `f * g`, and the evaluation of
`𝒟^{[k]}(f g)` is the finite Cauchy sum `∑_j (𝒟^{[j]} f)(θ) (𝒟^{[k-j]} g)(θ)`
(Leibniz `hasseT_mul` plus the non-archimedean Cauchy product of convergent series). -/
private lemma d9t2_ev_mul (f g : PowerSeries K)
    (hf : ∀ k : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b))
    (hg : ∀ k : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b))
    (k : ℕ) :
    Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b =
      ∑ j ∈ Finset.range (k + 1), (∑' b : ℕ, PowerSeries.coeff b (hasseT j f) * theta Fq K ^ b) *
        (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - j) g) * theta Fq K ^ b) := by
  have hLeib : ∀ b : ℕ, PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff b (hasseT i f * hasseT (k - i) g) * theta Fq K ^ b := by
    intro b
    rw [hasseT_mul, map_sum, Finset.sum_mul]
  have hcs := fun i : ℕ => d9t2_cauchy (Fq := Fq) (K := K) (hasseT i f) (hasseT (k - i) g)
    (hf i) (hg (k - i))
  have hfun : (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) =
      fun b : ℕ => ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff b (hasseT i f * hasseT (k - i) g) * theta Fq K ^ b :=
    funext hLeib
  have hsumm : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) := by
    rw [hfun]
    exact summable_sum fun i _ => (hcs i).1
  refine ⟨hsumm, ?_⟩
  rw [tsum_congr hLeib, Summable.tsum_finsetSum fun i _ => (hcs i).1]
  exact Finset.sum_congr rfl fun i _ => (hcs i).2

/-- D9-T2 helper: the `θ`-evaluation of the Hasse derivatives of a polynomial `Q` over `K` is the
finite sum `(𝒟^{[j]} Q)(θ)`, so it has `HasSum` (the terms vanish beyond `deg Q`). -/
private lemma d9t2_hasse_polyK (Q : Polynomial K) (j : ℕ) :
    HasSum (fun b : ℕ => PowerSeries.coeff b (hasseT j ((Q : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b)
      ((Polynomial.hasseDeriv j Q).eval (theta Fq K)) := by
  have hterm : ∀ b : ℕ, PowerSeries.coeff b (hasseT j ((Q : Polynomial K) : PowerSeries K)) *
      theta Fq K ^ b = (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b := by
    intro b
    rw [coeff_hasseT, Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff]
  have hdeg : (Polynomial.hasseDeriv j Q).natDegree < Q.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le Q j) (by omega)
  simp_rw [hterm]
  have hzero : ∀ b ∉ Finset.range (Q.natDegree + 1),
      (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b = 0 := by
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hb)]
    simp
  have hfin : HasSum (fun b : ℕ => (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b)
      (∑ b ∈ Finset.range (Q.natDegree + 1), (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b) :=
    hasSum_sum_of_ne_finset_zero hzero
  rw [Polynomial.eval_eq_sum_range' hdeg]
  exact hfin

/-- D9-T2 sub-helper S4 (polynomial coefficients). For a polynomial `P` over `k` in the
`e^{[b]}`, `b < i`, the Hasse evaluations of `P_u` at `θ` are summable and, as functions of `u`,
lie in the algebra generated over `k` by the `e^{[b]}`, `b < i`. -/
private lemma d9t2_poly_mem (i : ℕ) (Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))) :
    (∀ (u : K) (j : ℕ), Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b)) ∧
    ∀ j : ℕ, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
        (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u} := by
  refine ⟨fun u j => (d9t2_hasse_polyK (Fq := Fq) (K := K) _ j).summable, fun j => ?_⟩
  have hG : ∀ b : Fin i, (fun u : K => carlitzHyperExp (Fq := Fq) (b : ℕ) u) ∈
      Algebra.adjoin (RatFunc Fq) {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u} :=
    fun b => Algebra.subset_adjoin ⟨b.1, b.2, rfl⟩
  have hAeval : ∀ c : MvPolynomial (Fin i) (RatFunc Fq),
      MvPolynomial.aeval (R := RatFunc Fq) (fun b : Fin i => fun u : K => carlitzHyperExp (Fq := Fq) (b : ℕ) u) c ∈
        Algebra.adjoin (RatFunc Fq)
          {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u} := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p b hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ hp (hG b)
  have hev : ∀ (c : MvPolynomial (Fin i) (RatFunc Fq)) (u : K),
      MvPolynomial.aeval (R := RatFunc Fq)
          (fun b : Fin i => fun u : K => carlitzHyperExp (Fq := Fq) (b : ℕ) u) c u =
        MvPolynomial.aeval (R := RatFunc Fq) (fun b : Fin i => carlitzHyperExp (Fq := Fq) (b : ℕ) u) c :=
    fun c u => MvPolynomial.comp_aeval_apply
      (fun b : Fin i => fun u : K => carlitzHyperExp (Fq := Fq) (b : ℕ) u)
      (Pi.evalAlgHom (RatFunc Fq) (fun _ : K => K) u) c
  have hfun : (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
        (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) =
      ∑ n ∈ Finset.range ((Polynomial.hasseDeriv j Pm).natDegree + 1),
        algebraMap (RatFunc Fq) (K → K) (RatFunc.X ^ n) *
          MvPolynomial.aeval (R := RatFunc Fq)
            (fun b : Fin i => fun u : K => carlitzHyperExp (Fq := Fq) (b : ℕ) u)
            ((Polynomial.hasseDeriv j Pm).coeff n) := by
    funext u
    rw [(d9t2_hasse_polyK (Fq := Fq) (K := K) _ j).tsum_eq, d9t2_evalPoly,
      Polynomial.hasseDeriv_map, Finset.sum_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.mul_apply,
      Pi.algebraMap_apply, Pi.pow_apply, hev, theta, map_pow]
    ring
  rw [hfun]
  exact Subalgebra.sum_mem _ fun n _ =>
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hAeval _)

/-- D9-T2 sub-helper S5 (polynomial Hasse derivatives at `θ`). For `D` over `k`, the
`θ`-evaluation of `𝒟^{[j]} D` is `(hasseDeriv j D)(θ)`; it is a finite sum, so `HasSum`. -/
private lemma d9t2_hasse_ratpoly (D : Polynomial (RatFunc Fq)) (j : ℕ) :
    HasSum (fun b : ℕ => PowerSeries.coeff b
        (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b)
      (Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D)) := by
  have hterm : ∀ b : ℕ, PowerSeries.coeff b
        (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b =
        algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b := by
    intro b
    rw [coeff_hasseT, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.hasseDeriv_coeff,
      map_mul, map_natCast]
  have hdeg : (Polynomial.hasseDeriv j D).natDegree < D.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le D j) (by omega)
  simp_rw [hterm]
  have hzero : ∀ b ∉ Finset.range (D.natDegree + 1),
      algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b = 0 := by
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hb)]
    simp
  have hfin : HasSum (fun b : ℕ => algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) *
      theta Fq K ^ b) (∑ b ∈ Finset.range (D.natDegree + 1),
        algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b) :=
    hasSum_sum_of_ne_finset_zero hzero
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  simp only [Algebra.smul_def]
  exact hfin

/-- D9-core helper T2 (affine structure, Leibniz). The `θ`-evaluated Hasse derivative
`𝒟_t^{[k]} H_i (θ)` lies in the `RatFunc Fq`-algebra generated by the `γ_j` with `j ≤ k` and the
`e^{[b]}` with `b < i`. Proof: the structure S1 gives `D H_i = P H_0 + Q`; taking `𝒟^{[k]}` at
`θ` (S3, S5) gives the triangular relation
`D(θ) V_k = ∑_j (P-part) γ_{k-j} + Q-part - ∑_{j≥1} D^{[j]}(θ) V_{k-j}`, and strong induction
on `k` (with `D(θ) ∈ RatFunc Fq` nonzero) finishes. -/
lemma d9_hasse_affine (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq)) * H u n =
          (if Fintype.card Fq ≤ n then H u (n - Fintype.card Fq) else 0) +
          (if Fintype.card Fq ∣ n then
            coeffPow (Fintype.card Fq) (H u (n / Fintype.card Fq)) -
              PowerSeries.C (carlitzHyperExp (Fq := Fq) (n / Fintype.card Fq) u ^ Fintype.card Fq)
           else 0))
    (i k : ℕ) :
    (fun u : K => ∑' b, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) := by
  classical
  obtain ⟨D, Pm, Qm, hD, hid⟩ := d9t2_structure (Fq := Fq) (K := K) H hH0 hrec i
  obtain ⟨hPsum, hPmem⟩ := d9t2_poly_mem (Fq := Fq) (K := K) i Pm
  obtain ⟨hQsum, hQmem⟩ := d9t2_poly_mem (Fq := Fq) (K := K) i Qm
  have hDsum : ∀ j : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b) :=
    fun j => (d9t2_hasse_ratpoly (Fq := Fq) (K := K) D j).summable
  have hDval : ∀ j : ℕ, ∑' b : ℕ, PowerSeries.coeff b
      (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b = Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D) :=
    fun j => (d9t2_hasse_ratpoly (Fq := Fq) (K := K) D j).tsum_eq
  have hcrat : ∀ j : ℕ, ∃ r : RatFunc Fq,
      Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D) =
        algebraMap (RatFunc Fq) K r := by
    intro j
    refine ⟨Polynomial.aeval (RatFunc.X : RatFunc Fq) (Polynomial.hasseDeriv j D), ?_⟩
    exact Polynomial.aeval_algebraMap_apply (R := RatFunc Fq) (A := RatFunc Fq) (B := K) _ _
  choose r hr using hcrat
  have hD0 : Polynomial.aeval (theta Fq K) D ≠ 0 := hD
  have hr0 : r 0 ≠ 0 := by
    intro h
    apply hD0
    have h0 := hr 0
    rw [Polynomial.hasseDeriv_zero'] at h0
    rw [h0, h, map_zero]
  have hne : algebraMap (RatFunc Fq) K (r 0) ≠ 0 := (map_ne_zero _).mpr hr0
  have hadd : ∀ (k : ℕ) (f g : PowerSeries K), hasseT k (f + g) = hasseT k f + hasseT k g := by
    intro k f g
    ext b
    simp [coeff_hasseT, mul_add]
  -- pointwise triangular identity: `𝒟^{[k]}` at `θ` of `D H_i = P H_0 + Q`
  have hEq : ∀ (u : K) (k : ℕ),
      algebraMap (RatFunc Fq) K (r 0) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) +
        ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) K (r (j + 1)) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b) =
      ∑ j ∈ Finset.range (k + 1),
          (∑' b : ℕ, PowerSeries.coeff b
            (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) *
            addConst (Fintype.card Fq)
              ((carlitzData (Fq := Fq) (K := K)).colCoeff (k - j) 0) u +
        ∑' b : ℕ, PowerSeries.coeff b
          (hasseT k ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b := by
    intro u k
    have hL := d9t2_ev_mul ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)
      (H u i) (fun j => hDsum j) (fun j => d9t2_summable H hH0 hrec i j u) k
    have hR := d9t2_ev_mul ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) (H u 0)
      (fun j => hPsum u j) (fun j => d9t2_summable H hH0 hrec 0 j u) k
    have hLHS : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i)) *
            theta Fq K ^ b =
        algebraMap (RatFunc Fq) K (r 0) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) +
        ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) K (r (j + 1)) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b) := by
      rw [hL.2]
      simp only [hDval, hr]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      ring
    have hsplit : ∀ b : ℕ, PowerSeries.coeff b (hasseT k
          (((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b =
        PowerSeries.coeff b (hasseT k (((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) *
          H u 0)) * theta Fq K ^ b +
        PowerSeries.coeff b (hasseT k ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b := by
      intro b
      rw [hadd, map_add, add_mul]
    have hRHS : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b =
        ∑ j ∈ Finset.range (k + 1),
          (∑' b : ℕ, PowerSeries.coeff b
            (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) *
            addConst (Fintype.card Fq)
              ((carlitzData (Fq := Fq) (K := K)).colCoeff (k - j) 0) u +
        ∑' b : ℕ, PowerSeries.coeff b
          (hasseT k ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b := by
      simp only [hsplit]
      rw [Summable.tsum_add hR.1 (hQsum u k), hR.2]
      simp only [d9_hasse_H0 H hH0 u]
    have hE : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i)) *
            theta Fq K ^ b =
        ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b := by
      rw [hid u]
    exact hLHS.symm.trans (hE.trans hRHS)
  have hsubE : ∀ k : ℕ, {f : K → K | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u} ⊆
      ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) :=
    fun k f hf => Or.inr hf
  have hmain : ∀ k : ℕ, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) *
      theta Fq K ^ b) ∈ Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hlift : ∀ m, m ≤ k → ∀ x : K → K,
          x ∈ Algebra.adjoin (RatFunc Fq) (
            {f | ∃ j ≤ m, f = fun u : K =>
              addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) →
          x ∈ Algebra.adjoin (RatFunc Fq) (
            {f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) := by
        intro m hm x hx
        refine Algebra.adjoin_mono ?_ hx
        rintro f (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨j, le_trans hj hm, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      have hgam : ∀ j, j ≤ k → (fun u : K =>
          addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) :=
        fun j hj => Algebra.subset_adjoin (Or.inl ⟨j, hj, rfl⟩)
      have hPm : ∀ j, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
          (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) :=
        fun j => Algebra.adjoin_mono (hsubE k) (hPmem j)
      have hQm : ∀ j, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
          (hasseT j ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) :=
        fun j => Algebra.adjoin_mono (hsubE k) (hQmem j)
      have hfun : (fun u : K => ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) *
          theta Fq K ^ b) =
          algebraMap (RatFunc Fq) (K → K) (r 0)⁻¹ *
            ((∑ j ∈ Finset.range (k + 1), (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                (hasseT j ((d9t2_evalPoly i u Pm : Polynomial K) : PowerSeries K)) *
                  theta Fq K ^ b) * (fun u : K =>
                addConst (Fintype.card Fq)
                  ((carlitzData (Fq := Fq) (K := K)).colCoeff (k - j) 0) u)) +
              (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                (hasseT k ((d9t2_evalPoly i u Qm : Polynomial K) : PowerSeries K)) *
                  theta Fq K ^ b) -
              ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) (K → K) (r (j + 1)) *
                (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                  (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b)) := by
        funext u
        simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
          Pi.algebraMap_apply, map_inv₀]
        rw [eq_inv_mul_iff_mul_eq₀ hne]
        linear_combination hEq u k
      rw [hfun]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
      refine sub_mem (add_mem (sum_mem (fun j hj => mul_mem (hPm j)
        (hgam (k - j) (Nat.sub_le k j)))) (hQm k)) (sum_mem (fun j hj => ?_))
      have hjk : j < k := Finset.mem_range.mp hj
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (hlift (k - (j + 1)) (Nat.sub_le _ _) _ (ih (k - (j + 1)) (by omega)))
  exact hmain k

/-- D9-core helper T3 (assembly, pure algebra). For `a ≥ 1`, `e^{[a]} - γ_a` is a sum of the
functions `D_{i,a-i} = 𝒟^{[a-i]} H_i(θ)` with `1 ≤ i ≤ a`, each in the algebra generated by the
family `(γ_c)_{c<a}, (e^{[b]})_{b<a}, u, e`. -/
private lemma d9_tri_mem (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩)
    (hc : ∀ (u : K) (a : ℕ), ∑ i ∈ Finset.range (a + 1),
        ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
          carlitzHyperExp (Fq := Fq) a u - if a = 0 then u else 0)
    (hT2 : ∀ i k : ℕ, (fun u : K => ∑' b, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}))
    (a : ℕ) (ha : 1 ≤ a) :
    (fun u : K => carlitzHyperExp (Fq := Fq) a u -
        addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u) ∈
      Algebra.adjoin (RatFunc Fq) (Set.range (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzHyperExp (Fq := Fq) b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzData (Fq := Fq) (K := K)).expVal u)))) := by
  have hpt : (fun u : K => carlitzHyperExp (Fq := Fq) a u -
        addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u) =
      ∑ i ∈ Finset.range a, (fun u : K =>
        ∑' b, PowerSeries.coeff b (hasseT (a - (i + 1)) (H u (i + 1))) * theta Fq K ^ b) := by
    funext u
    have h := hc u a
    rw [Finset.sum_range_succ'] at h
    have h0 := d9_hasse_H0 H hH0 u a
    simp only [Nat.sub_zero] at h
    rw [h0, if_neg (by omega)] at h
    rw [Finset.sum_apply]
    linear_combination -h
  rw [hpt]
  refine Subalgebra.sum_mem _ (fun i hi => ?_)
  have hia : i < a := Finset.mem_range.mp hi
  have hsub : ({f | ∃ j ≤ a - (i + 1), f = fun u : K =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff j 0) u} ∪
         {f | ∃ b < i + 1, f = fun u : K => carlitzHyperExp (Fq := Fq) b u}) ⊆
      Set.range (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzHyperExp (Fq := Fq) b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzData (Fq := Fq) (K := K)).expVal u))) := by
    rintro f (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Sum.inl ⟨j, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨b, by omega⟩), rfl⟩
  exact Algebra.adjoin_mono hsub (hT2 (i + 1) (a - (i + 1)))

/-- D9-core (triangular expansion, proof of Lemma `tri` in rank one). For each `a ≥ 1` there is a
polynomial `P_a` over `k`, independent of `u`, in the variables `γ_c(u)` (`c < a`),
`e^{[b]}(u)` (`b < a`), `u` and `e(u)`, with
`e_C^{[a]}(u) = γ_a(u) + P_a(…)` for every `u`, where `γ_c(u) = addConst q (colCoeff c 0) u`.
Route: the `θ`-shifted column `G(w,t)` and its difference equation (steps T1-T4 of the owner's
message 1408): `H_a` is affine in `G_u` with coefficients polynomial in lower coefficients of
`v(w) = ∑ e^{[a]}(u) w^a`, and `G(w, θ+w) = v(w) - u`. -/
theorem tri_carlitz_core (a : ℕ) (ha : 1 ≤ a) :
    ∃ P : MvPolynomial (Fin a ⊕ Fin a ⊕ Fin 2) (RatFunc Fq), ∀ u : K,
      carlitzHyperExp (Fq := Fq) a u =
        addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u +
          MvPolynomial.aeval (Sum.elim
            (fun c : Fin a => addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff c 0) u)
            (Sum.elim (fun b : Fin a => carlitzHyperExp (Fq := Fq) b u)
              (fun i : Fin 2 => if i.1 = 0 then u else (carlitzData (Fq := Fq) (K := K)).expVal u))) P := by
  obtain ⟨H, hH⟩ := d9_shift_exists (Fq := Fq) (K := K)
  have hH0 : ∀ u : K, H u 0 = (carlitzData (Fq := Fq) (K := K)).Gcol u ⟨0, Nat.one_pos⟩ :=
    fun u => (hH u).1
  have hmem := d9_tri_mem H hH0 (fun u a => (hH u).2.2 a)
    (d9_hasse_affine H hH0 (fun u n => (hH u).2.1 n)) a ha
  obtain ⟨P, hP⟩ := d9_adjoin_pointwise _ hmem
  refine ⟨P, fun u => ?_⟩
  have h := hP u
  have hfun : (fun i => (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzHyperExp (Fq := Fq) b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzData (Fq := Fq) (K := K)).expVal u)) i) u) =
      Sum.elim
        (fun c : Fin a => addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff c 0) u)
        (Sum.elim (fun b : Fin a => carlitzHyperExp (Fq := Fq) b u)
          (fun i : Fin 2 => if i.1 = 0 then u else (carlitzData (Fq := Fq) (K := K)).expVal u)) := by
    funext i
    rcases i with c | c | c <;> rfl
  rw [hfun] at h
  linear_combination h

private lemma carlitz_colCoeff_zero_zero_addConst {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] (u : K) :
    addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff 0 0) u =
      (carlitzData (Fq := Fq) (K := K)).expVal u - u := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  let φ := carlitzData (Fq := Fq) (K := K)
  have hQeq : φ.Q0 = Fintype.card Fq := by
    dsimp [φ, carlitzData, DrinfeldData.Q0]
    simp
  have hQ2 : 2 ≤ φ.Q0 := by
    rw [hQeq]
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hsumExp : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)) := by
    obtain ⟨C, hC⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
    exact DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC u
  let g : ℕ → K := fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)
  let f : ℕ → K := fun m => φ.colCoeff 0 0 m * u ^ (Fintype.card Fq ^ m)
  have hf_succ : ∀ m : ℕ, f (m + 1) = g (m + 1) := by
    intro m
    dsimp [f, g, φ]
    have hcol : (carlitzData (Fq := Fq) (K := K)).colCoeff 0 0 (m + 1) =
        (carlitzData (Fq := Fq) (K := K)).expCoeff (m + 1) := by
      rw [show (carlitzData (Fq := Fq) (K := K)).colCoeff 0 0 (m + 1) =
          (carlitzData (Fq := Fq) (K := K)).expCoeff m ^ Fintype.card Fq /
            (theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K) by
        simp [DrinfeldData.colCoeff, carlitzData, DrinfeldData.Q0]]
      rw [show (carlitzData (Fq := Fq) (K := K)).expCoeff (m + 1) =
          (theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K)⁻¹ *
            (carlitzData (Fq := Fq) (K := K)).expCoeff m ^ Fintype.card Fq by
        simp [DrinfeldData.expCoeff, carlitzData, DrinfeldData.Q0]]
      ring
    rw [hcol, hQeq]
  have hf_zero : f 0 = 0 := by
    simp [f, DrinfeldData.colCoeff, φ, carlitzData]
  have hshift : Summable (fun m => g (m + 1)) := (summable_nat_add_iff 1).mpr hsumExp
  have hf_sum : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa [hf_succ] using hshift
  have hf_tsum : ∑' m, f m = ∑' m, g (m + 1) := by
    rw [hf_sum.tsum_eq_zero_add]
    simp [hf_zero, hf_succ]
  have hexp_tsum : (carlitzData (Fq := Fq) (K := K)).expVal u = u + ∑' m, g (m + 1) := by
    unfold DrinfeldData.expVal addConst
    change (∑' m, g m) = _
    rw [hsumExp.tsum_eq_zero_add]
    have hcoeff0 : φ.expCoeff 0 = 1 := by simp [φ, carlitzData, DrinfeldData.expCoeff]
    simp only [hcoeff0, pow_zero, one_mul, pow_one]
    congr 1
  have hLHS : addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff 0 0) u =
      ∑' m, f m := by
    rfl
  rw [hLHS, hf_tsum, hexp_tsum]
  ring

private lemma isAlgebraic_aeval_of_forall {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (A : Subalgebra (RatFunc Fq) K)
    {σ : Type*} (P : MvPolynomial σ (RatFunc Fq)) (y : σ → K)
    (hy : ∀ i, IsAlgebraic A (y i)) :
    IsAlgebraic A (MvPolynomial.aeval (R := RatFunc Fq) y P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hmem : algebraMap (RatFunc Fq) K c ∈ A := A.algebraMap_mem c
      have h := isAlgebraic_algebraMap (R := A) (A := K)
        (⟨algebraMap (RatFunc Fq) K c, hmem⟩ : A)
      simpa using h
  | add P Q hP hQ =>
      have h := IsAlgebraic.add hP hQ
      simpa [map_add] using h
  | mul_X P i hP =>
      have h := IsAlgebraic.mul hP (hy i)
      simpa [map_mul] using h

/-- D9 (Lemma `tri`, rank one, constants). Over `k`, up to algebraic extension, the observation
`(u, e(u), 𝒟^{[a]}G_u(θ) : a < l)` and `(u, e_C^{[a]}(u) : a < l)` generate the same field:
each element of one list is algebraic over the `k`-algebra generated by the other. -/
theorem tri_carlitz (u : K) (l : ℕ) (hl : 0 < l) :
    (∀ a < l, IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (Set.range fun b : Fin l => carlitzHyperExp (Fq := Fq) b.1 u)))
      (addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u)) ∧
    IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (Set.range fun b : Fin l => carlitzHyperExp (Fq := Fq) b.1 u)))
      ((carlitzData (Fq := Fq) (K := K)).expVal u) ∧
    (∀ a < l, IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (insert ((carlitzData (Fq := Fq) (K := K)).expVal u)
          (Set.range fun b : Fin l =>
            addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff b.1 0) u))))
      (carlitzHyperExp (Fq := Fq) a u)) := by
  classical
  let A0 : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq)
    (insert u (Set.range fun b : Fin l => carlitzHyperExp (Fq := Fq) b.1 u))
  let A1 : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq)
    (insert u (insert ((carlitzData (Fq := Fq) (K := K)).expVal u)
      (Set.range fun b : Fin l =>
        addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff b.1 0) u)))
  have isAlg_mem : ∀ (A : Subalgebra (RatFunc Fq) K) {x : K}, x ∈ A → IsAlgebraic A x := by
    intro A x hx
    have h := isAlgebraic_algebraMap (R := A) (A := K) (⟨x, hx⟩ : A)
    simpa using h
  have hu_mem_A0 : u ∈ A0 := Algebra.subset_adjoin (Set.mem_insert u _)
  have hA0_hyper_mem : ∀ b : Fin l, carlitzHyperExp (Fq := Fq) b.1 u ∈ A0 := by
    intro b
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨b, rfl⟩)
  have hgamma0 : ∀ a < l, IsAlgebraic A0
      (addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      by_cases ha0 : a = 0
      · subst a
        rw [carlitz_colCoeff_zero_zero_addConst (Fq := Fq) (K := K) u]
        rw [← carlitzHyperExp_zero_eq_expVal (Fq := Fq) (K := K) u]
        exact (isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)).sub (isAlg_mem A0 hu_mem_A0)
      · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        obtain ⟨P, hP⟩ := tri_carlitz_core (Fq := Fq) (K := K) a ha1
        let y : Fin a ⊕ Fin a ⊕ Fin 2 → K := Sum.elim
          (fun c : Fin a => addConst (Fintype.card Fq)
            ((carlitzData (Fq := Fq) (K := K)).colCoeff c.1 0) u)
          (Sum.elim (fun b : Fin a => carlitzHyperExp (Fq := Fq) b.1 u)
            (fun i : Fin 2 => if i.1 = 0 then u else
              (carlitzData (Fq := Fq) (K := K)).expVal u))
        have hy_alg : ∀ i, IsAlgebraic A0 (y i) := by
          intro i
          rcases i with c | b | i
          · exact ih c.1 c.isLt (lt_trans c.isLt ha)
          · exact isAlg_mem A0 (hA0_hyper_mem ⟨b.1, lt_trans b.isLt ha⟩)
          · fin_cases i
            · simp [y, hu_mem_A0, isAlg_mem, hu_mem_A0]
            · simp only [y, Sum.elim_inr, Fin.val_one, one_ne_zero, if_false]
              rw [← carlitzHyperExp_zero_eq_expVal (Fq := Fq) (K := K) u]
              exact isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)
        have hpoly : IsAlgebraic A0
            (MvPolynomial.aeval (R := RatFunc Fq) y P) :=
          isAlgebraic_aeval_of_forall (Fq := Fq) (K := K) A0 P y hy_alg
        have hγeq : addConst (Fintype.card Fq)
            ((carlitzData (Fq := Fq) (K := K)).colCoeff a 0) u =
            carlitzHyperExp (Fq := Fq) a u -
              MvPolynomial.aeval (R := RatFunc Fq) y P := by
          rw [hP u]
          ring
        rw [hγeq]
        exact (isAlg_mem A0 (hA0_hyper_mem ⟨a, ha⟩)).sub hpoly
  have hpart2 : IsAlgebraic A0 ((carlitzData (Fq := Fq) (K := K)).expVal u) := by
    rw [← carlitzHyperExp_zero_eq_expVal (Fq := Fq) (K := K) u]
    exact isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)
  have hA1_gamma_mem : ∀ b : Fin l,
      addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff b.1 0) u ∈ A1 := by
    intro b
    apply Algebra.subset_adjoin
    exact Set.mem_insert_of_mem u (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have hu_mem_A1 : u ∈ A1 := Algebra.subset_adjoin (Set.mem_insert u _)
  have hexp_mem_A1 : ((carlitzData (Fq := Fq) (K := K)).expVal u) ∈ A1 := by
    apply Algebra.subset_adjoin
    exact Set.mem_insert_of_mem u (Set.mem_insert _ _)
  have hhyper1 : ∀ a < l, IsAlgebraic A1 (carlitzHyperExp (Fq := Fq) a u) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      by_cases ha0 : a = 0
      · subst a
        rw [carlitzHyperExp_zero_eq_expVal (Fq := Fq) (K := K) u]
        exact isAlg_mem A1 hexp_mem_A1
      · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        obtain ⟨P, hP⟩ := tri_carlitz_core (Fq := Fq) (K := K) a ha1
        let y : Fin a ⊕ Fin a ⊕ Fin 2 → K := Sum.elim
          (fun c : Fin a => addConst (Fintype.card Fq)
            ((carlitzData (Fq := Fq) (K := K)).colCoeff c.1 0) u)
          (Sum.elim (fun b : Fin a => carlitzHyperExp (Fq := Fq) b.1 u)
            (fun i : Fin 2 => if i.1 = 0 then u else
              (carlitzData (Fq := Fq) (K := K)).expVal u))
        have hy_alg : ∀ i, IsAlgebraic A1 (y i) := by
          intro i
          rcases i with c | b | i
          · exact isAlg_mem A1 (hA1_gamma_mem ⟨c.1, lt_trans c.isLt ha⟩)
          · exact ih b.1 b.isLt (lt_trans b.isLt ha)
          · fin_cases i
            · simp [y, hu_mem_A1, isAlg_mem, hu_mem_A1]
            · simp only [y, Sum.elim_inr, Fin.val_one, one_ne_zero, if_false]
              exact isAlg_mem A1 hexp_mem_A1
        have hpoly : IsAlgebraic A1
            (MvPolynomial.aeval (R := RatFunc Fq) y P) :=
          isAlgebraic_aeval_of_forall (Fq := Fq) (K := K) A1 P y hy_alg
        rw [hP u]
        exact (isAlg_mem A1 (hA1_gamma_mem ⟨a, ha⟩)).add hpoly
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact hgamma0 a ha
  · exact hpart2
  · intro a ha
    exact hhyper1 a ha

end DenisAxSchanuel
