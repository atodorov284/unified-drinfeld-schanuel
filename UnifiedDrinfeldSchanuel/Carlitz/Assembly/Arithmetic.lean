module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Elementary growth estimates for the Note 15 assembly

The cutoff `L` is chosen so that an exponential lower bound for the first
surviving period index beats a quadratic denominator count, and the scale
`M = q ^ (n + ⌊log_q n⌋ + 1)` satisfies `n q^n < M ≤ q n q^n`.
-/

namespace Carlitz

private theorem sq_succ_le_two_pow (t : ℕ) (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 2 * t + 3 ≤ (t + 1) ^ 2 := by nlinarith
    calc
      (t + 1 + 1) ^ 2 = (t + 1) ^ 2 + (2 * t + 3) := by ring
      _ ≤ 2 ^ t + 2 ^ t := Nat.add_le_add ih (h1.trans ih)
      _ = 2 ^ (t + 1) := by ring

/-- Exponential growth beats any quadratic. -/
theorem exists_quadratic_lt_two_pow (c : ℕ) : ∃ t : ℕ, c * (t + 1) ^ 2 < 2 ^ t := by
  refine ⟨2 * (4 * c + 6), ?_⟩
  set s := 4 * c + 6
  have hs : (s + 1) ^ 2 ≤ 2 ^ s := sq_succ_le_two_pow s (by omega)
  have hs' : 4 * c < 2 ^ s := (show 4 * c < s by omega).trans (Nat.lt_two_pow_self)
  have hsq : (2 * s + 1) ^ 2 ≤ 4 * (s + 1) ^ 2 := by
    calc
      (2 * s + 1) ^ 2 ≤ (2 * (s + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (s + 1) ^ 2 := by ring
  calc
    c * (2 * s + 1) ^ 2 ≤ c * (4 * (s + 1) ^ 2) := Nat.mul_le_mul_left _ hsq
    _ = 4 * c * (s + 1) ^ 2 := by ring
    _ ≤ 4 * c * 2 ^ s := Nat.mul_le_mul_left _ hs
    _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_right hs' (by positivity)
    _ = 2 ^ (2 * s) := by rw [← pow_add, ← two_mul]

/-- The aligned period scale lies between `n q^n` and `q n q^n`. -/
theorem scale_bounds {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    n * q ^ n < q ^ (n + Nat.log q n + 1) ∧ q ^ (n + Nat.log q n + 1) ≤ q * (n * q ^ n) := by
  have h1 : n < q ^ (Nat.log q n + 1) := Nat.lt_pow_succ_log_self hq n
  have h2 : q ^ Nat.log q n ≤ n := Nat.pow_log_le_self q hn
  have hpos : 0 < q ^ n := by positivity
  constructor
  · calc
      n * q ^ n < q ^ (Nat.log q n + 1) * q ^ n := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ = _ := by rw [← pow_add]; ring_nf
  · calc
      q ^ (n + Nat.log q n + 1) = q * (q ^ Nat.log q n * q ^ n) := by
        rw [← pow_add, ← pow_succ']; ring_nf
      _ ≤ q * (n * q ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)

end Carlitz
