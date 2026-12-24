module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT12
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.BlockLimit

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The leading-term limit of the column multipliers (E2, [P, (3.5)])

`θ^{-m q^h} Q(T_h) → lc(Q)` as `h → ∞` (`tendsto_normalized_eval`), for `Q ∈ A[T]` of degree
`m`. Applied to the twists `Q^{(r)}` and multiplied over `1 ≤ j ≤ g`, this gives
`C_r = θ^{-Λ_n} ∏_j Q^{(r)}(T_{n+j})^D → (lc(Q)^{Dg})^{q^r}` (`colMulLimit_holds`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **E2, one factor**: `θ^{-m q^{n+j}} Q'(T_{n+j}) → lc(Q')`, `m = deg Q'`. -/
theorem tendsto_normalized_eval (Q' : Polynomial (A F)) (j : ℕ) :
    Tendsto (fun n => (u : KInf F) ^ (Q'.natDegree * q F ^ (n + j)) *
      polynomialMap (Q'.eval (Tpow F (n + j)))) atTop (𝓝 (polynomialMap Q'.leadingCoeff)) := by
  set m := Q'.natDegree
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  have he (n : ℕ) : (u : KInf F) ^ (m * q F ^ (n + j)) * polynomialMap (Q'.eval (Tpow F (n + j))) =
      ∑ k ∈ Finset.range (m + 1), polynomialMap (Q'.coeff k) *
        (u : KInf F) ^ (q F ^ n * (q F ^ j * (m - k))) := by
    rw [eval_eq_sum_range, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, Tpow, map_pow, hX]
    have hsplit : (u : KInf F) ^ (m * q F ^ (n + j)) =
        (u : KInf F) ^ (q F ^ n * (q F ^ j * (m - k))) * (u : KInf F) ^ (q F ^ (n + j) * k) := by
      rw [← pow_add]
      congr 1
      rw [pow_add]
      have : m = (m - k) + k := by omega
      conv_lhs => rw [this]
      ring
    rw [hsplit, ← pow_mul]
    have h1 : (theta : KInf F) ^ (q F ^ (n + j) * k) * (u : KInf F) ^ (q F ^ (n + j) * k) = 1 :=
      theta_pow_mul_u_pow _
    calc (u : KInf F) ^ (q F ^ n * (q F ^ j * (m - k))) * (u : KInf F) ^ (q F ^ (n + j) * k) *
          (polynomialMap (Q'.coeff k) * (theta : KInf F) ^ (q F ^ (n + j) * k))
        = polynomialMap (Q'.coeff k) * (u : KInf F) ^ (q F ^ n * (q F ^ j * (m - k))) *
          ((theta : KInf F) ^ (q F ^ (n + j) * k) * (u : KInf F) ^ (q F ^ (n + j) * k)) := by ring
      _ = _ := by rw [h1, mul_one]
  simp_rw [he]
  have hlim : polynomialMap Q'.leadingCoeff = ∑ k ∈ Finset.range (m + 1),
      polynomialMap (Q'.coeff k) * (if k = m then 1 else 0) := by
    rw [Finset.sum_eq_single m (fun k _ hk => by simp only [hk, ↓reduceIte, mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)]
    simp only [↓reduceIte, mul_one]
    rfl
  rw [hlim]
  apply tendsto_finsetSum
  intro k hk
  apply Tendsto.const_mul
  by_cases hkm : k = m
  · simp only [hkm, Nat.sub_self, mul_zero, pow_zero, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [hkm, ↓reduceIte]
    have hk' : k < m := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkm
    exact tendsto_scaled_u_pow (F := F) (q F ^ j * (m - k))
      (Nat.mul_pos (pow_pos Fintype.card_pos _) (by omega))

theorem polyFrobenius_injective (r : ℕ) : Function.Injective (polyFrobenius (F := F) r) := by
  intro a b h
  have h0 : polyFrobenius (F := F) r (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [polyFrobenius_apply] at h0
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_pos Fintype.card_pos r).ne').mp h0)

/-- **E2.** -/
theorem colMulLimit_holds : ColMulLimit F := by
  intro R D g
  have hQ0 : R.Q ≠ 0 := fun h => R.hQ R.h₀ le_rfl (by rw [h, eval_zero])
  have hpm0 : polynomialMap (F := F) R.Q.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (leadingCoeff_ne_zero.mpr hQ0)
  refine ⟨polynomialMap R.Q.leadingCoeff ^ (D * g), pow_ne_zero _ hpm0, fun r => ?_⟩
  have hinj : Function.Injective (polyFrobenius (F := F) r).toRingHom := polyFrobenius_injective r
  have hdeg : (twist (F := F) r R.Q).natDegree = R.Q.natDegree := natDegree_map_eq_of_injective hinj _
  have hlc : (twist (F := F) r R.Q).leadingCoeff = R.Q.leadingCoeff ^ (q F ^ r) := by
    rw [twist, leadingCoeff_map_of_injective hinj]
    exact polyFrobenius_apply r _
  have he (n : ℕ) : R.colMul D g n r = ∏ j ∈ Finset.Icc 1 g,
      ((u : KInf F) ^ ((twist (F := F) r R.Q).natDegree * q F ^ (n + j)) *
        polynomialMap ((twist (F := F) r R.Q).eval (Tpow F (n + j)))) ^ D := by
    rw [KernelRel.colMul, Qtw_Qtot, ← Finset.prod_pow, hdeg]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hlim : (polynomialMap (F := F) R.Q.leadingCoeff ^ (D * g)) ^ (q F ^ r) =
      ∏ _j ∈ Finset.Icc 1 g, polynomialMap ((twist (F := F) r R.Q).leadingCoeff) ^ D := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, hlc, map_pow, ← pow_mul, ← pow_mul,
      ← pow_mul]
    ring_nf
  rw [hlim]
  exact tendsto_finsetProd _ fun j _ => (tendsto_normalized_eval _ j).pow D

end

end Carlitz
