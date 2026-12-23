module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! Polynomial arithmetic of the Carlitz factorial. -/

namespace Carlitz

open Polynomial BigOperators

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `q` is the cardinality of the finite base field. -/
noncomputable def q (Fq : Type*) [Fintype Fq] : ℕ := Fintype.card Fq

/-- The Carlitz bracket `[h] = X^(q^h) - X` in `Fq[X]` (θ = X). -/
noncomputable def bracket (Fq : Type*) [Field Fq] [Fintype Fq] (h : ℕ) : Polynomial Fq :=
  Polynomial.X ^ (q Fq ^ h) - Polynomial.X

/-- Carlitz factorial denominator `D_0 = 1`, `D_h = [h] * D_{h-1}^q`. -/
noncomputable def D : (h : ℕ) → Polynomial Fq
  | 0 => 1
  | h + 1 => bracket Fq (h + 1) * (D h) ^ (q Fq)

@[simp] lemma D_zero : D (Fq := Fq) 0 = 1 := rfl

lemma D_succ (h : ℕ) :
    D (Fq := Fq) (h + 1) = bracket Fq (h + 1) * (D h) ^ (q Fq) := rfl

/-- Frobenius alignment factor `K_0(T)=1`, `K_r(T)=∏_{i=0}^{r-1} (T - X^(q^i))`. -/
noncomputable def K (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) : Polynomial (Polynomial Fq) :=
  ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (Polynomial.X ^ (q Fq ^ i)))

@[simp] lemma K_zero : K Fq 0 = 1 := by
  simp [K]

lemma K_succ (r : ℕ) :
    K Fq (r + 1) = K Fq r * (Polynomial.X - Polynomial.C (Polynomial.X ^ (q Fq ^ r))) := by
  simp [K, Finset.prod_range_succ]

/-- `T_h = θ^(q^h) = X^(q^h)` as an element of `Fq[X]`. -/
noncomputable def Tpow (Fq : Type*) [Field Fq] [Fintype Fq] (h : ℕ) : Polynomial Fq :=
  Polynomial.X ^ (q Fq ^ h)

/-- Basic nontriviality: `[h]` is nonzero when `q^h > 1` and `Fq` is a finite field. -/
lemma bracket_ne_zero (h : ℕ) (hh : 1 < q Fq ^ h) : bracket Fq h ≠ 0 := by
  classical
  intro hzero
  have hEq : (Polynomial.X ^ (q Fq ^ h) : Polynomial Fq) = Polynomial.X := sub_eq_zero.mp hzero
  have hnat := congrArg Polynomial.natDegree hEq
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hnat
  omega

lemma bracket_natDegree (h : ℕ) (hh : 1 < q Fq ^ h) : (bracket Fq h).natDegree = q Fq ^ h := by
  -- [h] = X^(q^h) - X has degree q^h
  unfold bracket
  have hdeg : (Polynomial.X : Polynomial Fq).natDegree < (Polynomial.X ^ (q Fq ^ h) : Polynomial Fq).natDegree := by
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    exact hh
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg]
  simp [Polynomial.natDegree_pow]

lemma D_ne_zero (hq : 1 < q Fq) : ∀ n : ℕ, D (Fq := Fq) n ≠ 0
  | 0 => by simp [D]
  | n + 1 => by
      have hq1 : 1 < (q Fq) ^ (n + 1) := by
        have hle : q Fq ≤ (q Fq) ^ (n + 1) := by
          have : (q Fq) ^ 1 ≤ (q Fq) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      have hbr : bracket Fq (n + 1) ≠ 0 := bracket_ne_zero (Fq := Fq) (h := n + 1) hq1
      have hDn : D (Fq := Fq) n ≠ 0 := D_ne_zero hq n
      simp [D, hbr, hDn]

/-- The factorial has degree `n * q^n` in the base variable. -/
theorem D_natDegree (n : ℕ) : (D (Fq := Fq) n).natDegree = n * q Fq ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : 1 < q Fq := Fintype.one_lt_card
    have hp : 1 < q Fq ^ (n + 1) := one_lt_pow₀ hq (by omega)
    rw [D_succ, natDegree_mul (bracket_ne_zero _ hp)
      (pow_ne_zero _ (D_ne_zero hq n)), bracket_natDegree _ hp, natDegree_pow, ih]
    rw [pow_succ]
    ring

end Carlitz
