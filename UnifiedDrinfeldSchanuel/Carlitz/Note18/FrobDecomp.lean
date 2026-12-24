module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.ThetaPowers

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Frobenius decomposition in `A = F[θ]`

Every `c ∈ F[θ]` is `∑_{s < p^b} θ^s d_s^{p^b}` with `d_s ∈ F[θ]` (`exists_frob_decomp`):
group the exponents by residue mod `p^b` and take `p^b`-th roots of the coefficients, which
exist since `F` is finite (Frobenius is injective, hence bijective).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **Frobenius decomposition** of `c ∈ F[θ]`. -/
theorem exists_frob_decomp (p b : ℕ) [hp : Fact p.Prime] [CharP F p] (c : A F) :
    ∃ d : Fin (p ^ b) → A F, c = ∑ s : Fin (p ^ b), X ^ (s : ℕ) * d s ^ (p ^ b) := by
  classical
  have hm : 0 < p ^ b := pow_pos hp.out.pos b
  have hinj : Function.Injective (fun a : F => a ^ (p ^ b)) := by
    intro x y hxy
    have h : (x - y) ^ (p ^ b) = 0 := by
      rw [sub_pow_char_pow]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (pow_eq_zero_iff hm.ne' |>.mp h)
  have hsurj : Function.Surjective (fun a : F => a ^ (p ^ b)) :=
    Finite.injective_iff_surjective.mp hinj
  set ρ := Function.surjInv hsurj
  have hρ : ∀ a, ρ a ^ (p ^ b) = a := Function.surjInv_eq hsurj
  set N := c.natDegree + 1
  refine ⟨fun s => ∑ j ∈ Finset.range N, C (ρ (c.coeff (s + p ^ b * j))) * X ^ j, ?_⟩
  have hpow : ∀ s : Fin (p ^ b),
      (∑ j ∈ Finset.range N, C (ρ (c.coeff (s + p ^ b * j))) * X ^ j : A F) ^ (p ^ b) =
        ∑ j ∈ Finset.range N, C (c.coeff (s + p ^ b * j)) * X ^ (p ^ b * j) := by
    intro s
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← C_pow, hρ, ← pow_mul, mul_comm j]
  simp only [hpow]
  ext k
  simp only [finsetSum_coeff, Finset.mul_sum]
  have hterm : ∀ (s : Fin (p ^ b)) (j : ℕ),
      (X ^ (s : ℕ) * (C (c.coeff (s + p ^ b * j)) * X ^ (p ^ b * j)) : A F).coeff k =
        if (s : ℕ) = k % p ^ b ∧ j = k / p ^ b then c.coeff k else 0 := by
    intro s j
    rw [show (X ^ (s : ℕ) * (C (c.coeff (s + p ^ b * j)) * X ^ (p ^ b * j)) : A F) =
      C (c.coeff (s + p ^ b * j)) * X ^ ((s : ℕ) + p ^ b * j) by ring, coeff_C_mul_X_pow]
    by_cases h : k = (s : ℕ) + p ^ b * j
    · have h1 : (s : ℕ) = k % p ^ b := by
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      have h2 : j = k / p ^ b := by
        rw [h, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt s.isLt, zero_add]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), ← h]
    · have h' : ¬ ((s : ℕ) = k % p ^ b ∧ j = k / p ^ b) := by
        rintro ⟨h1, h2⟩
        exact h (by rw [h1, h2, Nat.mod_add_div])
      simp only [h, h', ↓reduceIte]
  simp only [hterm]
  rw [Finset.sum_eq_single ⟨k % p ^ b, Nat.mod_lt _ hm⟩]
  · simp only [true_and, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · have hlt : c.natDegree < k := by
        have := Nat.div_le_self k (p ^ b)
        omega
      exact coeff_eq_zero_of_natDegree_lt hlt
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro j _
    have : ¬ ((s : ℕ) = k % p ^ b ∧ j = k / p ^ b) := fun h => hs (Fin.ext h.1)
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

end

end Carlitz
