module

public import UnifiedDrinfeldSchanuel.Carlitz.Hyper.HasseTheta
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.CorollaryHyper

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # [P, Lemma 6.5]: hyperderivatives of `1/D_h` (H5b)

For `s ≤ N < h`: `∂^{[s]}(1/D_h) = R_s(T_h)/D_h` with `R_s = N_s/Q_N` (`hyperNum`, `hyperDen`).

Proof: `Φ = hasseSeries` is a ring hom with `Φ(θ) = θ + t`, so in characteristic `p`
`Φ(D_h) = ∏_{j<h} (c_j + t^{q^h} - t^{q^j})` with `c_j = T_h - T_j`. Modulo `t^{N+1}` this is
`∏_{j ≤ N} (c_j - t^{q^j}) ∏_{N<j<h} c_j`, whose inverse is `D_h^{-1} ∏_{j ≤ N} ∑_{m ≤ N} (t^{q^j}/c_j)^m`;
the `t^s`-coefficient of the latter is `D_h^{-1} ∑_{m} ∏_j c_j^{-m_j} = R_s(T_h)/D_h`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local notation "PS" => PowerSeries (KInf F)

omit [Fintype F] in
theorem charP_PS (p : ℕ) [CharP F p] : CharP PS p := by
  have := charP_KInf (F := F) p
  refine charP_of_injective_algebraMap (R := KInf F) (A := PS) (fun a b h => ?_) p
  have := congrArg (PowerSeries.coeff 0) h
  simpa using this

theorem D_eq_prod (h : ℕ) :
    D (Fq := F) h = ∏ i ∈ Finset.range h, (Tpow F h - Tpow F i) := by
  have := D_factorial_identity (Fq := F) h h le_rfl
  rw [Nat.sub_self, D_zero, one_pow, one_mul, ← eval_K, K, eval_prod] at this
  rw [this]
  apply Finset.prod_congr rfl
  intro i _
  simp [Tpow]

theorem polynomialMap_Tpow (n : ℕ) : polynomialMap (Tpow F n) = (theta : KInf F) ^ (q F ^ n) := by
  simp [Tpow, polynomialMap]

/-- `Φ(θ^{q^n}) = θ^{q^n} + t^{q^n}`. -/
theorem hasseSeries_Tpow (n : ℕ) :
    hasseSeries (polynomialMap (Tpow F n)) =
      PowerSeries.C (polynomialMap (Tpow F n)) + PowerSeries.X ^ (q F ^ n) := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  obtain ⟨f, hp, hq⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  have := charP_PS (F := F) p
  rw [polynomialMap_Tpow, map_pow, hasseSeries_theta, show q F = p ^ (f : ℕ) from hq, ← pow_mul,
    add_pow_char_pow, ← map_pow]

theorem polynomialMap_Tpow_sub_ne_zero {h j : ℕ} (hj : j ≠ h) :
    polynomialMap (Tpow F h - Tpow F j) ≠ 0 :=
  (map_ne_zero_iff _ polynomialMap_injective).mpr (sub_ne_zero.mpr (Tpow_ne_of_ne (Ne.symm hj)))

/-- **[P, Lemma 6.5]** `∂^{[s]}(1/D_h) = R_s(T_h)/D_h` for `s ≤ N < h`. -/
theorem hasseTheta_inv_D (N s h : ℕ) (hs : s ≤ N) (hh : N < h) :
    hasseTheta s (polynomialMap (D (Fq := F) h))⁻¹ =
      polynomialMap ((hyperNum (F := F) N s).eval (Tpow F h)) /
        (polynomialMap ((hyperDen (F := F) N).eval (Tpow F h)) * polynomialMap (D (Fq := F) h)) := by
  classical
  have hq2 : 2 ≤ q F := Fintype.one_lt_card
  have hqpow : ∀ n, n < q F ^ n := fun n => Nat.lt_pow_self hq2
  set c : ℕ → KInf F := fun j => polynomialMap (Tpow F h - Tpow F j)
  have hc : ∀ j < h, c j ≠ 0 := fun j hj => polynomialMap_Tpow_sub_ne_zero (by omega)
  set Dh : KInf F := polynomialMap (D (Fq := F) h)
  have hDprod : Dh = ∏ j ∈ Finset.range h, c j := by
    simp only [Dh, c, D_eq_prod, map_prod]
  have hD0 : Dh ≠ 0 := by
    rw [hDprod]; exact Finset.prod_ne_zero_iff.mpr fun j hj => hc j (Finset.mem_range.mp hj)
  -- the quotient by `t^{N+1}`
  set I : Ideal PS := Ideal.span {PowerSeries.X ^ (N + 1)}
  set π := Ideal.Quotient.mk I
  have hπX : ∀ n, N + 1 ≤ n → π (PowerSeries.X ^ n) = 0 := by
    intro n hn
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hn)
  -- `Φ(D_h)` modulo `t^{N+1}`
  have hΦD : hasseSeries Dh = ∏ j ∈ Finset.range h,
      (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) - PowerSeries.X ^ (q F ^ j)) := by
    rw [hDprod, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp only [c, map_sub, hasseSeries_Tpow]
    ring
  set y : ℕ → PS := fun j => PowerSeries.C (c j)⁻¹ * PowerSeries.X ^ (q F ^ j)
  set E : PS := PowerSeries.C Dh⁻¹ * ∏ j : Fin (N + 1), ∑ m ∈ Finset.range (N + 1), y j ^ m
  have hfac_low : ∀ j < h, j ≤ N → π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
      PowerSeries.X ^ (q F ^ j)) * π (∑ m ∈ Finset.range (N + 1), y j ^ m) = π (PowerSeries.C (c j)) := by
    intro j hj hjN
    have hcj := hc j hj
    have hsplit : PowerSeries.C (c j) - PowerSeries.X ^ (q F ^ j) =
        PowerSeries.C (c j) * (1 - y j) := by
      simp only [y, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcj, map_one, one_mul]
    rw [← map_mul, map_mul π, map_sub π, map_add π, hπX _ (by have := hqpow h; omega), add_zero,
      ← map_sub π, ← map_mul, hsplit, mul_assoc, mul_neg_geom_sum, map_mul, map_sub, map_one]
    have hy : π (y j ^ (N + 1)) = 0 := by
      simp only [y, mul_pow, map_mul, ← pow_mul]
      rw [hπX _ (by nlinarith [Nat.one_le_pow j (q F) (by omega)]), mul_zero]
    rw [hy, sub_zero, mul_one]
  have hfac_high : ∀ j < h, N < j → π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
      PowerSeries.X ^ (q F ^ j)) = π (PowerSeries.C (c j)) := by
    intro j _ hjN
    rw [map_sub, map_add, hπX _ (by have := hqpow h; omega), hπX _ (by have := hqpow j; omega),
      add_zero, sub_zero]
  have hΦE : π (hasseSeries Dh * E) = 1 := by
    rw [hΦD]
    simp only [E, map_mul, map_prod]
    have hrange : Finset.range h = Finset.range (N + 1) ∪ Finset.Ico (N + 1) h := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hrange, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    rw [show ∏ j : Fin (N + 1), π (∑ m ∈ Finset.range (N + 1), y j ^ m) =
        ∏ j ∈ Finset.range (N + 1), π (∑ m ∈ Finset.range (N + 1), y j ^ m) from
      Fin.prod_univ_eq_prod_range (fun j => π (∑ m ∈ Finset.range (N + 1), y j ^ m)) (N + 1)]
    have hlow : (∏ j ∈ Finset.range (N + 1), π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
        PowerSeries.X ^ (q F ^ j))) * ∏ j ∈ Finset.range (N + 1),
          π (∑ m ∈ Finset.range (N + 1), y j ^ m) =
        ∏ j ∈ Finset.range (N + 1), π (PowerSeries.C (c j)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj =>
        hfac_low j (by have := Finset.mem_range.mp hj; omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hhigh : ∏ j ∈ Finset.Ico (N + 1) h, π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
        PowerSeries.X ^ (q F ^ j)) = ∏ j ∈ Finset.Ico (N + 1) h, π (PowerSeries.C (c j)) :=
      Finset.prod_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact hfac_high j h2 (by omega)
    calc (∏ j ∈ Finset.range (N + 1), π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
            PowerSeries.X ^ (q F ^ j))) *
          (∏ j ∈ Finset.Ico (N + 1) h, π (PowerSeries.C (c j) + PowerSeries.X ^ (q F ^ h) -
            PowerSeries.X ^ (q F ^ j))) *
          (π (PowerSeries.C Dh⁻¹) * ∏ j ∈ Finset.range (N + 1),
            π (∑ m ∈ Finset.range (N + 1), y j ^ m))
        = π (PowerSeries.C Dh⁻¹) * ((∏ j ∈ Finset.range (N + 1), π (PowerSeries.C (c j))) *
            ∏ j ∈ Finset.Ico (N + 1) h, π (PowerSeries.C (c j))) := by
          rw [← hlow, hhigh]; ring
      _ = π (PowerSeries.C (Dh⁻¹ * ∏ j ∈ Finset.range h, c j)) := by
          rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), ← hrange,
            ← map_prod, ← map_prod, ← map_mul, ← map_mul]
      _ = 1 := by rw [← hDprod, inv_mul_cancel₀ hD0, map_one, map_one]
  -- `Φ(1/D_h) ≡ E`
  set G := hasseSeries Dh⁻¹
  have hΦG : hasseSeries Dh * G = 1 := by rw [← map_mul, mul_inv_cancel₀ hD0, map_one]
  have hGE : π G = π E := by
    calc π G = π G * π (hasseSeries Dh * E) := by rw [hΦE, mul_one]
      _ = π (hasseSeries Dh * G) * π E := by rw [map_mul, map_mul, map_mul]; ring
      _ = π E := by rw [hΦG, map_one, one_mul]
  have hcoef : PowerSeries.coeff s G = PowerSeries.coeff s E := by
    have hmem : G - E ∈ I := Ideal.Quotient.eq.mp hGE
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have := congrArg (PowerSeries.coeff s) hg
    rw [map_sub, PowerSeries.coeff_X_pow_mul'] at this
    simp only [show ¬ (N + 1 ≤ s) by omega, ↓reduceIte] at this
    exact sub_eq_zero.mp this
  rw [← coeff_hasseSeries, hcoef]
  -- both sides are `D_h^{-1} ∑_{m} ∏_j c_j^{-m_j}`
  have hcN : ∀ j : Fin (N + 1), c j ≠ 0 := fun j => hc j (by have := j.isLt; omega)
  have hmono : ∀ m : Fin (N + 1) → ℕ, ∏ j : Fin (N + 1), y j ^ m j =
      PowerSeries.C (∏ j : Fin (N + 1), (c j)⁻¹ ^ m j) *
        PowerSeries.X ^ (∑ j : Fin (N + 1), m j * q F ^ (j : ℕ)) := by
    intro m
    simp only [y, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hL : PowerSeries.coeff s E =
      Dh⁻¹ * ∑ m ∈ hyperExps (F := F) N s, ∏ j : Fin (N + 1), (c j)⁻¹ ^ m j := by
    simp only [E, PowerSeries.coeff_C_mul, Finset.prod_univ_sum, map_sum, hmono]
    congr 1
    rw [hyperExps, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : ∑ j : Fin (N + 1), m j * q F ^ (j : ℕ) = s
    · simp [hm]
    · simp [hm, Ne.symm hm]
  have hR : polynomialMap ((hyperNum (F := F) N s).eval (Tpow F h)) /
      (polynomialMap ((hyperDen (F := F) N).eval (Tpow F h)) * Dh) =
        Dh⁻¹ * ∑ m ∈ hyperExps (F := F) N s, ∏ j : Fin (N + 1), (c j)⁻¹ ^ m j := by
    have hLf : ∀ j : Fin (N + 1), polynomialMap ((Lfac (F := F) j).eval (Tpow F h)) = c j := by
      intro j; simp [Lfac, c]
    simp only [hyperNum, hyperDen, eval_finsetSum, eval_prod, eval_pow, map_sum, map_prod,
      map_pow, hLf]
    rw [div_eq_mul_inv, mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmN : ∀ j, m j ≤ N := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
    rw [← Finset.prod_inv_distrib, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have hsplit : c j ^ N = c j ^ (N - m j) * c j ^ m j := by
      rw [← pow_add, Nat.sub_add_cancel (hmN j)]
    rw [hsplit, inv_pow]
    field_simp [hcN j]
  rw [hL, hR]

end

end Carlitz
