module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Rest
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodDenom

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The arithmetic contradiction of [P, §4.4] (Theorem 1.1, `α = 1`)

Under the relation `P₀(x) = 0`, `z_n = -∑_r c'_r C_r P₀^{(r)}(X_r)` (`t11Aux_eq_neg`). Every
retained entry of the matrix (4.4) has denominator `G_n^D` (`hasDenom_t11Entry`), so the
cofactors have denominator `θ^{q^n NE} G_n^{Dd}`, and `z_n` has denominator
`J_n = θ^{q^n NE} G_n^{Dd} θ^{Λ_n} G_n^D` of degree `D(d+1) n q^n + O(q^n)`
(`hasDenom_t11Aux`). A nonzero `z_n` with `|z_n| ≤ θ^{C q^n - W* n q^n}` for infinitely many
`n` is then impossible once `W* > D(d+1)` (`false_of_t11`, [P, (4.12)–(4.13)]).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F) {D T : ℕ}

/-- Every entry of the matrix (4.4) has denominator `G_n^D`. -/
theorem hasDenom_t11Entry {Γ : Finset ℕ} {d n r : ℕ} (hr : r ≤ d) (hdn : d ≤ n)
    (y : R.T11Row Γ D T) : HasDenom (Gden R.Q R.h₀ d n ^ D) (t11Entry n y r) := by
  rw [R.t11Entry_eq, periodCoeffMap_eq_pow, ← map_pow]
  have h := ((HasDenom.poly (F := F) (Kcan r n y.1.1)).mul
    (R.hasDenom_mono hr (hr.trans hdn) y.2.1)).mul
    (HasDenom.poly (F := F) ((X ^ (y.2.2 : ℕ)) ^ (q F ^ r)))
  rwa [one_mul, mul_one] at h

/-- Under the relation, `z_n = -∑_r c'_r C_r P₀^{(r)}(X_r)` ([P, (4.9)]). -/
theorem t11Aux_eq_neg {g Ws n : ℕ} (y₀ : R.T11Row (lowWts F D g Ws) D T)
    (hrel : R.evalTw 0 R.x (R.P.coeff 0) = 0) :
    R.t11Aux g Ws y₀ n = -∑ r : Fin (R.t11Dim (lowWts F D g Ws) D T + 1),
      t11Cof y₀ n r * (R.colMul D g n r.val * R.pval r.val n 0) := by
  rw [t11Aux, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h0 : (0 : KInf F) ^ (q F ^ r.val) = 0 := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  rw [R.evalTw_pow r.val R.x, hrel, h0]
  ring

/-- **The denominator of `z_n`** ([P, §4.4]). -/
theorem hasDenom_t11Aux {g Ws n : ℕ} (y₀ : R.T11Row (lowWts F D g Ws) D T)
    (hdn : R.t11Dim (lowWts F D g Ws) D T ≤ n) (hPdeg : (R.P.coeff 0).totalDegree ≤ D)
    (hrel : R.evalTw 0 R.x (R.P.coeff 0) = 0) :
    HasDenom (X ^ (q F ^ n * BlockSystem.normExp (R.t11Block (lowWts F D g Ws) D T)
        (card_t11Row y₀) id) *
      (Gden R.Q R.h₀ (R.t11Dim (lowWts F D g Ws) D T) n ^ D) ^
        R.t11Dim (lowWts F D g Ws) D T *
      (X ^ (D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)) *
        Gden R.Q R.h₀ (R.t11Dim (lowWts F D g Ws) D T) n ^ D))
      (R.t11Aux g Ws y₀ n) := by
  have hneg : ∀ {δ : A F} {y : KInf F}, HasDenom δ y → HasDenom δ (-y) := by
    rintro δ y ⟨P, rfl⟩
    exact ⟨-P, by rw [map_neg, neg_div]⟩
  rw [R.t11Aux_eq_neg y₀ hrel]
  apply hneg
  apply HasDenom.sum
  intro r _
  have hr : r.val ≤ R.t11Dim (lowWts F D g Ws) D T := Nat.lt_succ_iff.mp r.isLt
  have hcof := BlockSystem.hasDenom_coeffVec (R.t11Block (lowWts F D g Ws) D T)
    (card_t11Row y₀) id (fun n y r => R.t11Norm (lowWts F D g Ws) D T n y r) y₀ n
    (fun y _ r => R.hasDenom_t11Entry (Nat.lt_succ_iff.mp r.isLt) hdn y) r
  exact hcof.mul ((R.hasDenom_colMul D g n r.val).mul (R.hasDenom_pval hr (hr.trans hdn) hPdeg))

/-- **[P, §4.4]: the arithmetic contradiction.** If `W* > D(d+1)`, then `z_n` cannot be
nonzero with `|z_n| ≤ θ^{C q^n - W* n q^n}` for infinitely many `n`. -/
theorem false_of_t11 {g Ws : ℕ} (y₀ : R.T11Row (lowWts F D g Ws) D T)
    (hPdeg : (R.P.coeff 0).totalDegree ≤ D) (hrel : R.evalTw 0 R.x (R.P.coeff 0) = 0)
    (hbig : D * (R.t11Dim (lowWts F D g Ws) D T + 1) < Ws) (C : ℕ)
    (hfreq : ∃ᶠ n in atTop, R.t11Aux g Ws y₀ n ≠ 0 ∧
      w (R.t11Aux g Ws y₀ n) ≤ exp (((C * q F ^ n : ℕ) : ℤ) - ((Ws * (n * q F ^ n) : ℕ) : ℤ))) :
    False := by
  set d := R.t11Dim (lowWts F D g Ws) D T
  set NE := BlockSystem.normExp (R.t11Block (lowWts F D g Ws) D T) (card_t11Row y₀) id
  set G1 := (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree)
  set G2 := D * R.Q.natDegree * (g * q F ^ g)
  set K := C + NE + D * (d + 1) * G1 + G2
  obtain ⟨n, ⟨hz, hw⟩, hn⟩ := (hfreq.and_eventually
    (eventually_ge_atTop (max d (K + 1)))).exists
  have hnd : d ≤ n := le_of_max_le_left hn
  have hnK : K + 1 ≤ n := le_of_max_le_right hn
  set Qn := q F ^ n
  set Gd := Gden R.Q R.h₀ d n
  set Λ := D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)
  obtain ⟨P, hP⟩ := R.hasDenom_t11Aux y₀ hnd hPdeg hrel
  have hGd : Gd ≠ 0 := Gden_ne_zero R.hQ d n
  have hδ : (X ^ (Qn * NE) * (Gd ^ D) ^ d * (X ^ Λ * Gd ^ D) : A F) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hGd)))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hGd))
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hP
    exact hz hP
  have hge := w_div_polynomial_ge P _ hP0 hδ
  rw [← hP] at hge
  have hle := hge.trans hw
  rw [exp_le_exp] at hle
  -- the degree of the denominator
  have hGdeg := natDegree_Gden_le R.Q R.h₀ d n hnd
  have hΛ : Λ ≤ G2 * Qn := by
    have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
      calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
            Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
              (by have := (Finset.mem_Icc.mp hj).2; omega)
        _ = g * q F ^ g * q F ^ n := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
            ring
    calc Λ ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := Nat.mul_le_mul_left _ hsum
      _ = G2 * Qn := by simp only [G2, Qn]; ring
  have hdeg : (X ^ (Qn * NE) * (Gd ^ D) ^ d * (X ^ Λ * Gd ^ D) : A F).natDegree ≤
      Qn * NE + D * (d + 1) * (n * Qn + G1 * Qn) + G2 * Qn := by
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hGd)))
        (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hGd)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hGd)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hGd),
      natDegree_X_pow, natDegree_X_pow, natDegree_pow, natDegree_pow]
    have hG' : Gd.natDegree ≤ n * Qn + G1 * Qn := by
      refine hGdeg.trans (le_of_eq ?_); simp only [G1, Qn]
    have e1 : d * (D * Gd.natDegree) + D * Gd.natDegree = D * (d + 1) * Gd.natDegree := by ring
    calc Qn * NE + d * (D * Gd.natDegree) + (Λ + D * Gd.natDegree)
        = Qn * NE + (d * (D * Gd.natDegree) + D * Gd.natDegree) + Λ := by ring
      _ ≤ Qn * NE + D * (d + 1) * (n * Qn + G1 * Qn) + G2 * Qn := by
          rw [e1]
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hG') _) hΛ
  -- integer bookkeeping
  have hdeg' := (Nat.cast_le (α := ℤ)).mpr hdeg
  have h1 : (D * (d + 1) + 1) * (n * Qn) ≤ Ws * (n * Qn) := Nat.mul_le_mul_right _ hbig
  have h2 : (K + 1) * Qn ≤ n * Qn := Nat.mul_le_mul_right _ hnK
  have hQ1 : 1 ≤ Qn := Nat.one_le_pow _ _ Fintype.card_pos
  have hQ1' : (1 : ℤ) ≤ (Qn : ℤ) := by exact_mod_cast hQ1
  have h1' := (Nat.cast_le (α := ℤ)).mpr h1
  have h2' := (Nat.cast_le (α := ℤ)).mpr h2
  push_cast at hdeg' h1' h2' hle
  simp only [K] at h2'
  push_cast at h2'
  linarith

end KernelRel

end

end Carlitz
