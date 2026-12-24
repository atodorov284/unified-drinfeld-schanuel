module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT12
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Parameter choices (E1, E12, E13, R7e)

`exists_poly_lt_pow` (E1): `c (L + 1)^k < b^{⌊L/B⌋}` for all large `L`. The propositions
`ParamGrowth` (R7e), `ParamGrowth12` (E11 + E12) and `PeriodIndexBound` (E13) follow.
-/

namespace Carlitz

open Filter Topology

noncomputable section

/-- Polynomial against `2^m`. -/
theorem exists_poly_lt_two_pow (c k : ℕ) : ∃ M₀, ∀ m ≥ M₀, c * (m + 1) ^ k < 2 ^ m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two).comp
    (tendsto_add_atTop_nat 1)
  have hε : (0 : ℝ) < 1 / (2 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨M₀, fun m hm => ?_⟩
  have h1 := hM₀ m hm
  simp only [Function.comp_apply] at h1
  have h2 : ((m + 1 : ℕ) : ℝ) ^ k < (2 : ℝ) ^ (m + 1) / (2 * ((c : ℝ) + 1)) := by
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ (by positivity)]
    calc ((m + 1 : ℕ) : ℝ) ^ k * (2 * ((c : ℝ) + 1)) = 2 * ((c : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ^ k := by
          ring
      _ < 2 * ((c : ℝ) + 1) * (1 / (2 * ((c : ℝ) + 1)) * (2 : ℝ) ^ (m + 1)) := by
          gcongr
      _ = (2 : ℝ) ^ (m + 1) := by field_simp
  have h3 : (c : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k < (2 : ℝ) ^ m := by
    have hc : (c : ℝ) ≤ (c : ℝ) + 1 := by linarith
    have hpk : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by positivity
    calc (c : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k ≤ ((c : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hc hpk
      _ < ((c : ℝ) + 1) * ((2 : ℝ) ^ (m + 1) / (2 * ((c : ℝ) + 1))) := by gcongr
      _ = (2 : ℝ) ^ m := by rw [pow_succ]; field_simp
  exact_mod_cast h3

/-- **E1.** -/
theorem exists_poly_lt_pow (c k B b : ℕ) (hB : 0 < B) (hb : 2 ≤ b) :
    ∃ L₀, ∀ L ≥ L₀, c * (L + 1) ^ k < b ^ (L / B) := by
  obtain ⟨M₀, hM₀⟩ := exists_poly_lt_two_pow (c * B ^ k) k
  refine ⟨B * M₀, fun L hL => ?_⟩
  set m := L / B
  have hm : M₀ ≤ m := (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm]; exact hL)
  have hL1 : L + 1 ≤ B * (m + 1) := by
    have := Nat.lt_mul_div_succ L hB
    simp only [m]; omega
  calc c * (L + 1) ^ k ≤ c * (B * (m + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL1 _)
    _ = c * B ^ k * (m + 1) ^ k := by rw [mul_pow]; ring
    _ < 2 ^ m := hM₀ m hm
    _ ≤ b ^ m := Nat.pow_le_pow_left hb _

theorem geom_sum_lt_pow {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : ∑ i ∈ Finset.range n, q ^ i < q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : q ^ n * 2 ≤ q ^ n * q := Nat.mul_le_mul_left _ hq
    omega

variable {F : Type*} [Field F] [Fintype F]

/-- **E13.** -/
theorem periodIndexBound_holds : PeriodIndexBound F := by
  intro B L ν hB hν
  have hq : 2 ≤ q F := Fintype.one_lt_card
  have hS := geom_sum_lt_pow hq (L + 1)
  have hBlt : B < q F ^ (Nat.log (q F) B + 1) := Nat.lt_pow_succ_log_self (by omega) B
  have h1 : ν < q F ^ (L + Nat.log (q F) B + 2) := by
    calc ν ≤ B * ∑ i ∈ Finset.range (L + 1), q F ^ i := hν
      _ ≤ B * q F ^ (L + 1) := Nat.mul_le_mul_left _ hS.le
      _ < q F ^ (Nat.log (q F) B + 1) * q F ^ (L + 1) :=
          Nat.mul_lt_mul_of_pos_right hBlt (pow_pos (by omega) _)
      _ = q F ^ (L + Nat.log (q F) B + 2) := by rw [← pow_add]; congr 1; ring
  have h2 : q F ^ (L + Nat.log (q F) B + 2) ≤ q F ^ (L + Nat.log (q F) B + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **R7e.** -/
theorem paramGrowth_holds : ParamGrowth F := by
  intro p f b t D c₀ c₁ hp hq
  have hq2 : 2 ≤ q F := Fintype.one_lt_card
  set c := D * D * D ^ t * (c₁ + c₀ + 1)
  obtain ⟨g₀, hg₀⟩ := exists_poly_lt_pow c (D + 1) 1 (q F) one_pos hq2
  refine ⟨g₀, fun g hg => ?_⟩
  have h1 : c₁ * g + c₀ + 1 ≤ (c₁ + c₀ + 1) * (g + 1) := by nlinarith
  calc D * (D * (g + 1) ^ D) * D ^ t * (c₁ * g + c₀ + 1)
      ≤ D * (D * (g + 1) ^ D) * D ^ t * ((c₁ + c₀ + 1) * (g + 1)) := Nat.mul_le_mul_left _ h1
    _ = c * (g + 1) ^ (D + 1) := by simp only [c]; ring
    _ < q F ^ (g / 1) := hg₀ g hg
    _ = 1 * q F ^ g := by rw [Nat.div_one, one_mul]
    _ ≤ p ^ b * q F ^ g := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-- **E11 + E12.** -/
theorem paramGrowth12_holds : ParamGrowth12 F := by
  intro s t D B G c₀ c₁ hB
  have hq2 : 2 ≤ q F := Fintype.one_lt_card
  set K := c₁ + c₁ * G + c₀ + 1
  set c := ((1 + s) + D * (G + 1) ^ D * D ^ t * (B + 1) * K) * (D + B)
  obtain ⟨L₀, hL₀⟩ := exists_poly_lt_pow c (D + 1) B (q F) (by omega) hq2
  refine ⟨L₀, fun L hL => lt_of_le_of_lt ?_ (hL₀ L hL)⟩
  have hL1 : 1 ≤ L + 1 := by omega
  have hself : L + 1 ≤ (L + 1) ^ (D + 1) := Nat.le_self_pow (by omega) _
  have hA : 1 + s * L ≤ (1 + s) * (L + 1) ^ (D + 1) := by
    have : 1 + s * L ≤ (1 + s) * (L + 1) := by nlinarith
    exact this.trans (Nat.mul_le_mul_left _ hself)
  have hG : (L + G + 1) ^ D ≤ (G + 1) ^ D * (L + 1) ^ D := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _
  have hK : c₁ * (L + G) + c₀ + L + 1 ≤ K * (L + 1) := by
    have e : K * (L + 1) = c₁ * (L + G) + c₀ + L + 1 + (c₁ + c₁ * G * L + c₀ * L) := by
      simp only [K]; ring
    omega
  have hE : D * (L + G + 1) ^ D * D ^ t * (B + 1) * (c₁ * (L + G) + c₀ + L + 1) ≤
      D * (G + 1) ^ D * D ^ t * (B + 1) * K * (L + 1) ^ (D + 1) := by
    calc D * (L + G + 1) ^ D * D ^ t * (B + 1) * (c₁ * (L + G) + c₀ + L + 1)
        ≤ D * ((G + 1) ^ D * (L + 1) ^ D) * D ^ t * (B + 1) * (K * (L + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hG) le_rfl) le_rfl)
            hK
      _ = D * (G + 1) ^ D * D ^ t * (B + 1) * K * (L + 1) ^ (D + 1) := by ring
  calc (1 + s * L + D * (L + G + 1) ^ D * D ^ t * (B + 1) * (c₁ * (L + G) + c₀ + L + 1)) * (D + B)
      ≤ ((1 + s) * (L + 1) ^ (D + 1) +
          D * (G + 1) ^ D * D ^ t * (B + 1) * K * (L + 1) ^ (D + 1)) * (D + B) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add hA hE)
    _ = c * (L + 1) ^ (D + 1) := by simp only [c]; ring

end

end Carlitz
