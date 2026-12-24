module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.KernelValue

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Kernel dependence gives an affine `q`-linear relation

This is the easy direction of [P, Theorem 1.1], [P, §4.1], in the rational
case `α = 1`.  Suppose that a finite linear combination of the kernel
sequences `K_r(T_h) R_i^{(r)}(T_h)` vanishes for all sufficiently large `h`.
After dividing by `D_h` and summing the aligned tail identity of
`Note18.KernelValue`, the tail is zero, so the corresponding affine
`q`-linear combination of the values `S_1(R_i) = kernelValue N_i Q h₀` is
the finite algebraic approximant in `k`.

The rational functions are written with a common denominator `Q`, so
`R_i = N_i / Q`; this is the form used by `Note18.KernelValue` and by the
denominator estimates of [P, §2.2].
-/

namespace Carlitz

open Polynomial Filter Topology WithZero BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The kernel sequence `K_r(T_h) R^(r)(T_h)` for `R = N/Q`, before division
by `D_h`. -/
def kernelSequence (N Q : Polynomial (A F)) (r h : ℕ) : KInf F :=
  polynomialMap ((K F r).eval (Tpow F h)) *
    polynomialMap ((twist (F := F) r N).eval (Tpow F h)) /
      polynomialMap ((twist (F := F) r Q).eval (Tpow F h))

omit [Fintype F] in
private theorem fractionMap_div_poly (P Q : A F) :
    fractionMap (algebraMap (A F) (k F) P / algebraMap (A F) (k F) Q) =
      polynomialMap P / polynomialMap Q := by
  unfold fractionMap
  exact RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P Q

/-- **Easy direction of [P, Theorem 1.1], [P, §4.1].**  An eventual linear
relation among the kernel sequences `K_r(T_h) R_i^{(r)}(T_h)` gives a
nonzero affine `q`-linear relation among the factorial series values
`S_1(R_i) = kernelValue N_i Q h₀`. -/
theorem exists_affine_qLinear_relation
    {ι : Type*} [Fintype ι] (N : ι → Polynomial (A F)) (Q : Polynomial (A F))
    (h0 R : ℕ) (c : ι → ℕ → k F)
    (_hc : ∃ i, ∃ r ∈ Finset.range (R + 1), c i r ≠ 0)
    (hrel : ∀ᶠ h in atTop,
      ∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) * kernelSequence (F := F) (N i) Q r h = 0) :
    ∃ a : k F,
      (∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) * (kernelValue (N i) Q h0) ^ (q F ^ r)) =
        fractionMap a := by
  classical
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hrel
  let n := max n0 (h0 + R)
  have hn_ge_n0 : n0 ≤ n := le_max_left _ _
  have hn_ge : h0 + R ≤ n := le_max_right _ _
  have hr_le_n (r : ℕ) (hr : r ∈ Finset.range (R + 1)) : r ≤ n := by
    have := Finset.mem_range.mp hr
    omega
  have hh0 (r : ℕ) (hr : r ∈ Finset.range (R + 1)) : h0 ≤ n - r + 1 := by
    have := Finset.mem_range.mp hr
    omega
  have hD (h : ℕ) : polynomialMap (D (Fq := F) h) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr
      (D_ne_zero Fintype.one_lt_card h)
  -- The aligned tail at a fixed `n`, for a single `(i,r)`.
  have htail (i : ι) (r : ℕ) (hr : r ∈ Finset.range (R + 1)) :
      HasSum (fun m => alignedKernelTerm (F := F) (N i) Q r (n + 1 + m))
        ((kernelValue (N i) Q h0) ^ (q F ^ r) -
          (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm (F := F) (N i) Q h) ^
            (q F ^ r)) :=
    hasSum_alignedKernelTail (F := F) (N i) Q h0 n r (hr_le_n r hr) (hh0 r hr)
  -- Summing the scalar multiples of the tails.
  have hsum : HasSum
      (fun m => ∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) * alignedKernelTerm (F := F) (N i) Q r (n + 1 + m))
      (∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) *
          ((kernelValue (N i) Q h0) ^ (q F ^ r) -
            (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm (F := F) (N i) Q h) ^
              (q F ^ r))) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro r hr
    exact (htail i r hr).mul_left (fractionMap (c i r))
  -- For all sufficiently large `h`, the divided relation vanishes.
  have hrel_aligned (m : ℕ) :
      ∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) * alignedKernelTerm (F := F) (N i) Q r (n + 1 + m) = 0 := by
    have h := hn0 (n + 1 + m) (by omega)
    have hDne := hD (n + 1 + m)
    have hdiv : (∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) * kernelSequence (F := F) (N i) Q r (n + 1 + m)) /
          polynomialMap (D (Fq := F) (n + 1 + m)) = 0 := by
      rw [h, zero_div]
    rw [← hdiv]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_div_assoc]
    congr 1
    rw [alignedKernelTerm, kernelSequence]
    ring
  have htail_zero : (fun m => ∑ i, ∑ r ∈ Finset.range (R + 1),
      fractionMap (c i r) * alignedKernelTerm (F := F) (N i) Q r (n + 1 + m)) =
      fun _ => (0 : KInf F) := by
    funext m
    exact hrel_aligned m
  have hmain : (∑ i, ∑ r ∈ Finset.range (R + 1),
      fractionMap (c i r) *
        ((kernelValue (N i) Q h0) ^ (q F ^ r) -
          (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm (F := F) (N i) Q h) ^
            (q F ^ r))) = 0 := by
    rw [htail_zero] at hsum
    exact hsum.unique hasSum_zero
  -- The approximants are the image of an element of `k`.
  let a : k F := ∑ i, ∑ r ∈ Finset.range (R + 1),
    c i r *
      (∑ h ∈ Finset.Ico h0 (n - r + 1),
        algebraMap (A F) (k F) ((N i).eval (Tpow F h)) /
          (algebraMap (A F) (k F) (Q.eval (Tpow F h)) *
            algebraMap (A F) (k F) (D (Fq := F) h))) ^ (q F ^ r)
  refine ⟨a, ?_⟩
  have ha : fractionMap a =
      ∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) *
          (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm (F := F) (N i) Q h) ^
            (q F ^ r) := by
    unfold a
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, map_pow]
    congr 2
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [kernelTerm, ← map_mul, fractionMap_div_poly, map_mul]
  rw [ha]
  have hsplit : (∑ i, ∑ r ∈ Finset.range (R + 1),
      fractionMap (c i r) * (kernelValue (N i) Q h0) ^ (q F ^ r)) -
      (∑ i, ∑ r ∈ Finset.range (R + 1),
        fractionMap (c i r) *
          (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm (F := F) (N i) Q h) ^
            (q F ^ r)) = 0 := by
    rw [← Finset.sum_sub_distrib, ← hmain]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  exact sub_eq_zero.mp hsplit

end

end Carlitz
