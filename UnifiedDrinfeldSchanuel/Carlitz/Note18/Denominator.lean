module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.KernelValue
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Denominator

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The common denominator of the twisted approximants ([P, Lemma 2.2], `α = 1`)

For kernels `N/Q` and the twisted approximants
`X_r = (∑_{h₀ ≤ h ≤ n - r} N(T_h) / (Q(T_h) D_h))^{q^r}`, `r ≤ d`, the single polynomial

`G_n = D_n · ∏_{r ≤ d} ∏_{h₀ ≤ h ≤ n - r} Q(T_h)^{q^r}`

is a common denominator (`hasDenom_approx`), and `deg G_n ≤ n q^n + C q^n` with `C`
depending only on `d` and `Q` (`natDegree_Gden_le`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `D_h^{q^r}` divides `D_n` when `h + r ≤ n`. -/
theorem D_pow_dvd {h r n : ℕ} (hrn : h + r ≤ n) : D (Fq := F) h ^ (q F ^ r) ∣ D (Fq := F) n := by
  have hq : 1 ≤ q F := Fintype.card_pos
  have hD := D_factorial_identity (Fq := F) n (n - h) (by omega)
  rw [Nat.sub_sub_self (by omega)] at hD
  rw [hD]
  apply Dvd.dvd.mul_right
  rw [show n - h = r + (n - h - r) by omega, pow_add, pow_mul]
  exact dvd_pow_self _ (pow_ne_zero _ (by omega))

/-- The common denominator `G_n` of [P, Lemma 2.2] with `α = 1`. -/
def Gden (Q : Polynomial (A F)) (h₀ d n : ℕ) : A F :=
  D (Fq := F) n * ∏ r ∈ Finset.range (d + 1), ∏ h ∈ Finset.Ico h₀ (n - r + 1),
    Q.eval (Tpow F h) ^ (q F ^ r)

theorem Gden_ne_zero {Q : Polynomial (A F)} {h₀ : ℕ} (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0)
    (d n : ℕ) : Gden Q h₀ d n ≠ 0 := by
  have hq : 1 < q F := Fintype.one_lt_card
  refine mul_ne_zero (D_ne_zero hq n) ?_
  rw [Finset.prod_ne_zero_iff]
  intro r _
  rw [Finset.prod_ne_zero_iff]
  intro h hh
  exact pow_ne_zero _ (hQ h (Finset.mem_Ico.mp hh).1)

omit [Fintype F] in
/-- A fraction whose denominator divides `δ ≠ 0` has denominator `δ`. -/
theorem hasDenom_of_dvd {δ B : A F} (P : A F) (hδ : δ ≠ 0) (hB : B ∣ δ) :
    HasDenom δ (polynomialMap P / polynomialMap B) := by
  obtain ⟨c, rfl⟩ := hB
  have hc : c ≠ 0 := right_ne_zero_of_mul hδ
  refine ⟨P * c, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_right _ _ (polynomialMap_ne_zero hc)]

/-- [P, Lemma 2.2], `α = 1`: `G_n` is a common denominator of the twisted approximants. -/
theorem hasDenom_approx (N Q : Polynomial (A F)) {h₀ : ℕ}
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) {d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) :
    HasDenom (Gden Q h₀ d n)
      ((∑ h ∈ Finset.Ico h₀ (n - r + 1), kernelTerm N Q h) ^ (q F ^ r)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hsum : (∑ h ∈ Finset.Ico h₀ (n - r + 1), kernelTerm (F := F) N Q h) ^ (q F ^ r) =
      ∑ h ∈ Finset.Ico h₀ (n - r + 1), kernelTerm N Q h ^ (q F ^ r) := by
    rw [← tailFrobenius_apply, map_sum]
    simp only [tailFrobenius_apply]
  rw [hsum]
  apply HasDenom.sum
  intro h hh
  obtain ⟨hh₀, hhn⟩ := Finset.mem_Ico.mp hh
  rw [kernelTerm, div_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul]
  apply hasDenom_of_dvd _ (Gden_ne_zero hQ d n)
  rw [mul_comm, Gden]
  apply mul_dvd_mul (D_pow_dvd (by omega))
  exact (Finset.dvd_prod_of_mem (fun h => Q.eval (Tpow F h) ^ (q F ^ r))
    (Finset.mem_Ico.mpr ⟨hh₀, hhn⟩)).trans
    (Finset.dvd_prod_of_mem (fun r => ∏ h ∈ Finset.Ico h₀ (n - r + 1),
      Q.eval (Tpow F h) ^ (q F ^ r)) (Finset.mem_range.mpr (by omega)))

/-! ### The degree of `G_n` -/

theorem natDegree_eval_Tpow_le (Q : Polynomial (A F)) (h : ℕ) :
    (Q.eval (Tpow F h)).natDegree ≤ coeffBound Q + Q.natDegree * q F ^ h := by
  rw [eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro l hl
  refine (natDegree_mul_le).trans ?_
  have hl' : l ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Tpow, ← pow_mul, natDegree_X_pow]
  have := coeff_natDegree_le_coeffBound Q l
  have : q F ^ h * l ≤ Q.natDegree * q F ^ h := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hl'
  omega

/-- `∑_{h ≤ m} q^h ≤ 2 q^m`. -/
theorem sum_range_pow_le (m : ℕ) : ∑ h ∈ Finset.range (m + 1), q F ^ h ≤ 2 * q F ^ m := by
  have hq : 2 ≤ q F := Fintype.one_lt_card
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 2 * q F ^ m ≤ q F ^ m * q F := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hq
    omega

theorem natDegree_Gden_le (Q : Polynomial (A F)) (h₀ d n : ℕ) (hdn : d ≤ n) :
    (Gden Q h₀ d n).natDegree ≤
      n * q F ^ n + (d + 1) * (coeffBound Q * q F ^ d + 2 * Q.natDegree) * q F ^ n := by
  have hq : 2 ≤ q F := Fintype.one_lt_card
  set c := coeffBound Q
  set u := Q.natDegree
  have hn1 : n + 1 ≤ q F ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    have := Nat.pow_le_pow_left hq n
    omega
  refine (natDegree_mul_le).trans ?_
  rw [D_natDegree]
  refine Nat.add_le_add_left ?_ _
  refine (natDegree_prod_le _ _).trans ?_
  have hinner (r : ℕ) (hr : r ∈ Finset.range (d + 1)) :
      (∏ h ∈ Finset.Ico h₀ (n - r + 1), Q.eval (Tpow F h) ^ (q F ^ r)).natDegree ≤
        (c * q F ^ d + 2 * u) * q F ^ n := by
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ h ∈ Finset.Ico h₀ (n - r + 1), (Q.eval (Tpow F h) ^ (q F ^ r)).natDegree
        ≤ ∑ h ∈ Finset.range (n - r + 1), (c * q F ^ r + u * (q F ^ r * q F ^ h)) := by
          refine (Finset.sum_le_sum fun h _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun h hh => Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2) (fun _ _ _ => by omega))
          refine (natDegree_pow_le).trans ?_
          have := natDegree_eval_Tpow_le Q h
          calc q F ^ r * (Q.eval (Tpow F h)).natDegree
              ≤ q F ^ r * (c + u * q F ^ h) := Nat.mul_le_mul_left _ this
            _ = c * q F ^ r + u * (q F ^ r * q F ^ h) := by ring
      _ = (n - r + 1) * (c * q F ^ r) +
            u * (q F ^ r * ∑ h ∈ Finset.range (n - r + 1), q F ^ h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (n + 1) * (c * q F ^ d) + u * (q F ^ r * (2 * q F ^ (n - r))) := by
          refine Nat.add_le_add (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hrd))) ?_
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_range_pow_le _))
      _ = (n + 1) * (c * q F ^ d) + 2 * u * q F ^ n := by
          rw [show q F ^ r * (2 * q F ^ (n - r)) = 2 * (q F ^ r * q F ^ (n - r)) by ring,
            ← pow_add, Nat.add_sub_cancel' (by omega)]
          ring
      _ ≤ q F ^ n * (c * q F ^ d) + 2 * u * q F ^ n :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hn1) _
      _ = (c * q F ^ d + 2 * u) * q F ^ n := by ring
  calc ∑ r ∈ Finset.range (d + 1),
        (∏ h ∈ Finset.Ico h₀ (n - r + 1), Q.eval (Tpow F h) ^ (q F ^ r)).natDegree
      ≤ ∑ _r ∈ Finset.range (d + 1), (c * q F ^ d + 2 * u) * q F ^ n := Finset.sum_le_sum hinner
    _ = (d + 1) * (c * q F ^ d + 2 * u) * q F ^ n := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

end

end Carlitz
