module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Tactic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Base-`q` carrying for the Carlitz factorial kernel

Note 18, §4.  For `K_r(T) = ∏_{i<r} (T - θ^{q^i})` and `T_h = θ^{q^h}`,
in the rational function field `k = F(θ)`,

`K_r(T_h)^q = K_r(T_{h+1}) * (T_{h+1} - θ^{q^r}) / (T_{h+1} - θ)`,

for `h ≥ 0`, `r ≥ 0`.  The core is the polynomial identity
`K_r(T_h)^q * (T_{h+1} - θ) = K_r(T_{h+1}) * (T_{h+1} - θ^{q^r})`, obtained from
Frobenius `(x - y)^q = x^q - y^q` (`FiniteField.card'` + `sub_pow_char_pow`,
`q = Carlitz.q F = p^n`, characteristic `p`), `∏ i < r, (T_{h+1} - θ^{q^{i+1}})`
and `Finset.prod_range_succ'`.  `T_{h+1} - θ = [h+1] ≠ 0` (`Carlitz.bracket_ne_zero`),
so division is legitimate in `RatFunc F`.
-/

namespace Carlitz

open Polynomial BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `K_r(T_h)`, evaluating the outer variable of `K` at `T_h`. -/
def Kat (r h : ℕ) : Polynomial F := (K F r).eval (Tpow F h)

lemma Kat_zero (h : ℕ) : Kat (F := F) 0 h = 1 := by simp [Kat, K_zero]

lemma Kat_succ (r h : ℕ) :
    Kat (F := F) (r + 1) h = Kat r h * (Tpow F h - Polynomial.X ^ (q F ^ r)) := by
  unfold Kat
  rw [K_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Frobenius in `F[X]` at exponent `q = Carlitz.q F`. -/
lemma sub_pow_q (x y : Polynomial F) :
    (x - y) ^ q F = x ^ q F - y ^ q F := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (K := F)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Polynomial F) p := Polynomial.charP
  have hq : q F = p ^ (n : ℕ) := hcard
  rw [hq]
  apply sub_pow_char_pow

/-- `K_r(T_h)^q = ∏_{i<r} (T_{h+1} - θ^{q^{i+1}})`. -/
lemma Kat_pow (r h : ℕ) :
    (Kat (F := F) r h) ^ q F =
      ∏ i ∈ Finset.range r, (Tpow F (h + 1) - Polynomial.X ^ (q F ^ (i + 1))) := by
  unfold Kat K Tpow
  rw [Polynomial.eval_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_pow_q]
  congr 1
  · -- `(θ^{q^h})^q = θ^{q^{h+1}}`
    rw [← pow_mul, ← pow_succ]
  · -- `(θ^{q^i})^q = θ^{q^{i+1}}`
    rw [← pow_mul, ← pow_succ]

/-- The polynomial carrying identity:
`K_r(T_h)^q * (T_{h+1} - θ) = K_r(T_{h+1}) * (T_{h+1} - θ^{q^r})`. -/
theorem Kat_pow_mul (r h : ℕ) :
    (Kat (F := F) r h) ^ q F * (Tpow F (h + 1) - Polynomial.X) =
      Kat (F := F) r (h + 1) * (Tpow F (h + 1) - Polynomial.X ^ (q F ^ r)) := by
  -- K_{r+1}(T_{h+1}) two ways
  have hKsucc : Kat (F := F) (r + 1) (h + 1) =
      Kat (F := F) r (h + 1) * (Tpow F (h + 1) - Polynomial.X ^ (q F ^ r)) := Kat_succ r (h + 1)
  have hKshift : Kat (F := F) (r + 1) (h + 1) =
      (Tpow F (h + 1) - Polynomial.X) *
        ∏ i ∈ Finset.range r, (Tpow F (h + 1) - Polynomial.X ^ (q F ^ (i + 1))) := by
    unfold Kat K Tpow
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_range_succ', pow_zero, pow_one]
    ring
  rw [Kat_pow, ← hKsucc, hKshift]
  ring

/-- `T_{h+1} - θ = [h+1] ≠ 0`. -/
lemma Tpow_succ_sub_X_ne_zero (h : ℕ) :
    Tpow F (h + 1) - Polynomial.X ≠ 0 := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hb : (1 : ℕ) < q F ^ (h + 1) := Nat.one_lt_pow (Nat.succ_ne_zero h) hq
  have := Carlitz.bracket_ne_zero (Fq := F) (h + 1) hb
  -- `bracket F (h+1) = X^{q^{h+1}} - X = Tpow F (h+1) - X`
  simpa [Carlitz.bracket, Tpow] using this

/-- The carrying identity in the rational function field `k = F(θ)`. -/
theorem Kat_pow_div (r h : ℕ) :
    let φ := algebraMap (Polynomial F) (RatFunc F)
    φ (Kat (F := F) r h) ^ q F =
      φ (Kat (F := F) r (h + 1)) *
        (φ (Tpow F (h + 1)) - φ (Polynomial.X ^ (q F ^ r))) /
        (φ (Tpow F (h + 1)) - φ Polynomial.X) := by
  intro φ
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective F
  have hne : φ (Tpow F (h + 1) - Polynomial.X) ≠ 0 :=
    (map_ne_zero_iff φ hφ).2 (Tpow_succ_sub_X_ne_zero h)
  have hpoly := Kat_pow_mul (F := F) r h
  -- map the polynomial identity into RatFunc
  have hmap : φ (Kat r h) ^ q F * φ (Tpow F (h + 1) - Polynomial.X) =
      φ (Kat r (h + 1)) * φ (Tpow F (h + 1) - Polynomial.X ^ (q F ^ r)) := by
    rw [← map_pow, ← map_mul, ← map_mul, hpoly]
  rw [map_sub, map_sub] at hmap
  -- `K^q * b = c` with `b = φ(T_{h+1}) - φθ`, `c = φK_r(T_{h+1}) * (φT_{h+1} - φθ^{q^r})`
  have hne' : φ (Tpow F (h + 1)) - φ Polynomial.X ≠ 0 := by rwa [← map_sub]
  exact (eq_div_iff hne').2 hmap

end

end Carlitz
