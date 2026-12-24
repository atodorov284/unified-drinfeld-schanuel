module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.PeriodSide
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.LaurentModule
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.CofactorBound

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The simultaneous cancellation matrix of Note 15, §§6–7

Rows come in blocks. Block `0` holds the target row and the period rows
`(b, p)`, `b ∈ I₊`, `1 ≤ p + 1 ≤ L`. Block `j + 1`, `j < g`, holds one
exponential row for each basis vector `η_{b,a}` of
`V_b = span_F {ρ_{b,t} θ^i : t ≤ J, i ≤ L}`, where `ρ_{b,t}` are the
coefficients of `R_b`. Column `r` is the `r`-th Frobenius coordinate.

The cofactor vector of the target row annihilates all other rows, its
pairing with the target row converges to a nonzero limit (Lemma 2), and its
entries stay bounded.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Block weights: `0` for the period block and `q^β` for exponential block `β`. -/
def blockWeight (F : Type*) [Fintype F] (β : ℕ) : ℕ := if β = 0 then 0 else q F ^ β

theorem blockWeight_strictMono : StrictMono (blockWeight F) := by
  have hq : 1 < q F := Fintype.one_lt_card
  intro a b hab
  unfold blockWeight
  have hb : b ≠ 0 := by omega
  simp only [hb, ↓reduceIte]
  split_ifs with ha
  · exact pow_pos (by omega) _
  · exact pow_lt_pow_right₀ hq hab

/-- The fibers of a monotone labelling of `Fin m` are intervals. -/
theorem monotone_fiber_consecutive {m : ℕ} {f : Fin m → ℕ} (hf : Monotone f) (β : ℕ) :
    ∃ d offset : ℕ, ∃ e : Fin d ≃ {i // f i = β}, ∀ j, (e j).val.val = offset + j.val := by
  classical
  by_cases hne : ∃ i, f i = β
  · let S := Finset.univ.filter (fun i => f i = β)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, by simp [S, hi]⟩
    let lo := S.min' hS
    let hi := S.max' hS
    have hlo : f lo = β := by simpa [S] using S.min'_mem hS
    have hhi : f hi = β := by simpa [S] using S.max'_mem hS
    have hmid (k : Fin m) (h1 : lo ≤ k) (h2 : k ≤ hi) : f k = β :=
      le_antisymm (hhi ▸ hf h2) (hlo ▸ hf h1)
    have hbounds (k : Fin m) (hk : f k = β) : lo ≤ k ∧ k ≤ hi :=
      ⟨S.min'_le k (by simp [S, hk]), S.le_max' k (by simp [S, hk])⟩
    have hlohi : lo ≤ hi := S.min'_le_max' hS
    refine ⟨hi.val - lo.val + 1, lo.val, Equiv.ofBijective
      (fun j => ⟨⟨lo.val + j.val, by have := hi.isLt; omega⟩,
        hmid _ (Fin.le_iff_val_le_val.mpr (by simp))
          (Fin.le_iff_val_le_val.mpr (by simp; omega))⟩) ⟨?_, ?_⟩, fun j => rfl⟩
    · intro a b hab
      simp only [Subtype.mk.injEq, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
    · intro ⟨k, hk⟩
      obtain ⟨h1, h2⟩ := hbounds k hk
      rw [Fin.le_iff_val_le_val] at h1 h2
      refine ⟨⟨k.val - lo.val, by omega⟩, ?_⟩
      simp only [Subtype.mk.injEq]
      exact Fin.ext (by simp; omega)
  · refine ⟨0, 0, ?_, fun j => j.elim0⟩
    haveI : IsEmpty {i // f i = β} := ⟨fun ⟨i, hi⟩ => hne ⟨i, hi⟩⟩
    exact Equiv.equivOfIsEmpty _ _

namespace AffineData

variable (R : AffineData F)

open scoped Classical in
/-- The finite set spanning `V_b`. -/
def rowGenerators (L b : ℕ) : Finset (A F) :=
  (Finset.range (R.J + 1) ×ˢ Finset.range (L + 1)).image
    (fun ti => (R.kernelPoly b).coeff ti.1 * X ^ ti.2)

/-- The coefficient space `V_b`. -/
def rowSpace (L b : ℕ) : Submodule F (A F) :=
  Submodule.span F (R.rowGenerators L b : Set (A F))

instance (L b : ℕ) : FiniteDimensional F (R.rowSpace L b) :=
  FiniteDimensional.span_finset F _

/-- `r_b = dim V_b`. -/
def rowRank (L b : ℕ) : ℕ := Module.finrank F (R.rowSpace L b)

/-- The chosen basis `η_{b,a}` of `V_b`. -/
def rowBasis (L b : ℕ) : Module.Basis (Fin (R.rowRank L b)) F (R.rowSpace L b) :=
  Module.finBasis F (R.rowSpace L b)

/-- Note 15, (8). -/
theorem rowRank_le (L b : ℕ) : R.rowRank L b ≤ (R.J + 1) * (L + 1) := by
  classical
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))

theorem mem_rowSpace (L b t : ℕ) (ht : t ≤ R.J) (P : A F) (hP : P.natDegree ≤ L) :
    (R.kernelPoly b).coeff t * P ∈ R.rowSpace L b := by
  rw [P.as_sum_range' (L + 1) (by omega), Finset.mul_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  simp only [rowGenerators, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨t, i, ⟨by omega, Finset.mem_range.mp hi⟩, rfl⟩

/-- Period rows `(b, p)`. -/
abbrev PRow (L : ℕ) := {b // b ∈ R.Iplus} × Fin L

/-- Exponential row labels `(b, a)` within one block. -/
abbrev ERow (L : ℕ) := Σ b : {b // b ∈ R.I}, Fin (R.rowRank L b)

/-- All rows: target or period row, or exponential block and label. -/
abbrev Row (L g : ℕ) := Option (R.PRow L) ⊕ (Fin g × R.ERow L)

variable {R}

/-- The block of a row. -/
def rowBlock {L g : ℕ} : R.Row L g → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, _) => j.val + 1

variable (R)

/-- The natural matrix entry in row `x` and Frobenius column `r`. -/
def entry (L ν g n : ℕ) : R.Row L g → ℕ → KInf F
  | Sum.inl none, r => ∑ b ∈ R.Iplus,
      R.approx b r n * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b ν)
  | Sum.inl (some (b, p)), r =>
      R.approx b r n * prefixPow n r ^ (b : ℕ) * periodCoeffMap r (X ^ (p.val + 1))
  | Sum.inr (j, ⟨b, a⟩), r =>
      polynomialMap ((K F r).eval (Tpow F (n + j.val + 1))) * prefixPow n r ^ (b : ℕ) *
        periodCoeffMap r (R.rowBasis L b a : A F)

/-- The entry divided by its dominant power of `θ`. -/
def normEntry (L ν g n : ℕ) (x : R.Row L g) (r : ℕ) : KInf F :=
  (u : KInf F) ^ (q F ^ n * (blockWeight F (rowBlock x) * r)) * R.entry L ν g n x r

/-- The limiting vector whose Frobenius powers are the normalized limits. -/
def limitVec (L ν g : ℕ) : R.Row L g → KInf F
  | Sum.inl none => ∑ b ∈ R.Iplus, R.value b * H ^ b * polynomialMap (periodCoeff F b ν)
  | Sum.inl (some (b, p)) => R.value b * H ^ (b : ℕ) * polynomialMap (X ^ (p.val + 1))
  | Sum.inr (_, ⟨b, a⟩) => H ^ (b : ℕ) * polynomialMap (R.rowBasis L b a : A F)

omit [Fintype F] in
private theorem u_ne_zero : (u : KInf F) ≠ 0 := by
  intro hz
  have h := w_u (F := F)
  rw [hz, map_zero] at h
  exact exp_ne_zero h.symm

/-- `θ^{-r q^h} K_r(T_h) → 1` along `h = n + j + 1`. -/
theorem tendsto_normalized_kernel (r j : ℕ) :
    Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (q F ^ (j + 1) * r)) *
      polynomialMap ((K F r).eval (Tpow F (n + j + 1)))) atTop (𝓝 1) := by
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  have he (n : ℕ) : (u : KInf F) ^ (q F ^ n * (q F ^ (j + 1) * r)) *
      polynomialMap ((K F r).eval (Tpow F (n + j + 1))) =
        ∏ i ∈ Finset.range r,
          (1 - (u : KInf F) ^ (q F ^ n * q F ^ (j + 1)) * theta ^ (q F ^ i)) := by
    have hpow : (u : KInf F) ^ (q F ^ n * (q F ^ (j + 1) * r)) =
        ∏ _i ∈ Finset.range r, (u : KInf F) ^ (q F ^ n * q F ^ (j + 1)) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_assoc]
    rw [eval_K, Kr_eval, map_prod, hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sub, Tpow, map_pow, map_pow, hX, mul_sub]
    congr 1
    rw [theta, inv_pow, show q F ^ (n + j + 1) = q F ^ n * q F ^ (j + 1) by
      rw [← pow_add, Nat.add_assoc], mul_inv_cancel₀ (pow_ne_zero _ u_ne_zero)]
  simp_rw [he]
  rw [show (1 : KInf F) = ∏ _i ∈ Finset.range r, (1 - 0 * theta ^ (q F ^ 0)) by simp]
  apply tendsto_finsetProd
  intro i _
  have hq : 0 < q F := Fintype.card_pos
  have hz := tendsto_scaled_u_pow (F := F) (q F ^ (j + 1)) (pow_pos hq _)
  simpa using (tendsto_const_nhds.sub (hz.mul_const (theta ^ (q F ^ i))) :
    Tendsto (fun n => (1 : KInf F) - (u : KInf F) ^ (q F ^ n * q F ^ (j + 1)) *
      theta ^ (q F ^ i)) atTop (𝓝 (1 - 0 * theta ^ (q F ^ i))))

private theorem frob_mul_pow (a b c : KInf F) (r : ℕ) :
    (a * b * c) ^ (q F ^ r) = a ^ (q F ^ r) * b ^ (q F ^ r) * c ^ (q F ^ r) := by
  rw [mul_pow, mul_pow]

/-- The normalized entries converge to the Frobenius powers of `limitVec`. -/
theorem tendsto_normEntry (L ν g : ℕ) (x : R.Row L g) (r : ℕ) :
    Tendsto (fun n => R.normEntry L ν g n x r) atTop
      (𝓝 (R.limitVec L ν g x ^ (q F ^ r))) := by
  have hHb (b : ℕ) : (H (F := F) ^ b) ^ (q F ^ r) = (H ^ (q F ^ r)) ^ b := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rcases x with (_ | ⟨b, p⟩) | ⟨j, ⟨b, a⟩⟩
  · simp only [normEntry, rowBlock, blockWeight, ↓reduceIte, zero_mul, mul_zero, pow_zero, one_mul,
      entry, limitVec]
    rw [← tailFrobenius_apply, map_sum]
    apply tendsto_finsetSum
    intro b _
    rw [map_mul, map_mul, tailFrobenius_apply, tailFrobenius_apply, tailFrobenius_apply, hHb,
      ← periodCoeffMap_eq_pow]
    exact ((R.tendsto_approx b r).mul ((tendsto_prefixPow r).pow b)).mul_const _
  · simp only [normEntry, rowBlock, blockWeight, ↓reduceIte, zero_mul, mul_zero, pow_zero, one_mul,
      entry, limitVec]
    rw [frob_mul_pow, hHb, ← periodCoeffMap_eq_pow]
    exact ((R.tendsto_approx b r).mul ((tendsto_prefixPow r).pow b)).mul_const _
  · have hw : blockWeight F (rowBlock (Sum.inr (j, ⟨b, a⟩) : R.Row L g)) = q F ^ (j.val + 1) := by
      simp [rowBlock, blockWeight]
    have key (n : ℕ) : R.normEntry L ν g n (Sum.inr (j, ⟨b, a⟩)) r =
        (u : KInf F) ^ (q F ^ n * (q F ^ (j.val + 1) * r)) *
          polynomialMap ((K F r).eval (Tpow F (n + j.val + 1))) * prefixPow n r ^ (b : ℕ) *
            periodCoeffMap r (R.rowBasis L b a : A F) := by
      rw [normEntry, hw, entry]
      ring
    have hlim : R.limitVec L ν g (Sum.inr (j, ⟨b, a⟩)) ^ (q F ^ r) =
        1 * (H ^ (q F ^ r)) ^ (b : ℕ) * periodCoeffMap r (R.rowBasis L b a : A F) := by
      rw [limitVec, mul_pow, hHb, ← periodCoeffMap_eq_pow, one_mul]
    rw [hlim]
    refine Tendsto.congr (fun n => (key n).symm) ?_
    exact ((tendsto_normalized_kernel (F := F) r j.val).mul
      ((tendsto_prefixPow (F := F) r).pow (b : ℕ))).mul_const _

/-! ### Indexing the rows by `Fin` -/

/-- `d`: the number of rows other than the target row. -/
def dim (L g : ℕ) : ℕ := Fintype.card (R.PRow L) + g * Fintype.card (R.ERow L)

/-- Rows listed block by block. -/
def rowEquiv (L g : ℕ) : R.Row L g ≃ Fin (R.dim L g + 1) :=
  ((Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_option))
      ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by simp only [dim]; ring))

/-- The block of a `Fin` index. -/
def blk (L g : ℕ) (i : Fin (R.dim L g + 1)) : ℕ :=
  if (i : ℕ) < Fintype.card (R.PRow L) + 1 then 0
  else ((i : ℕ) - (Fintype.card (R.PRow L) + 1)) / Fintype.card (R.ERow L) + 1

theorem blk_monotone (L g : ℕ) : Monotone (R.blk L g) := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij
  unfold blk
  split_ifs with hi hj hj
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem blk_rowEquiv (L g : ℕ) (x : R.Row L g) :
    R.blk L g (R.rowEquiv L g x) = rowBlock x := by
  rcases x with o | ⟨j, y⟩
  · have hlt : ((R.rowEquiv L g (Sum.inl o)) : ℕ) < Fintype.card (R.PRow L) + 1 := by
      simp only [rowEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact Fin.isLt _
    simp only [blk, hlt, ↓reduceIte, rowBlock]
  · have hy := (Fintype.equivFin (R.ERow L) y).isLt
    have hval : ((R.rowEquiv L g (Sum.inr (j, y))) : ℕ) =
        Fintype.card (R.PRow L) + 1 +
          ((Fintype.equivFin (R.ERow L) y : ℕ) + Fintype.card (R.ERow L) * j) := by
      simp [rowEquiv, finProdFinEquiv]
    have hE : 0 < Fintype.card (R.ERow L) := by omega
    simp only [blk, hval, rowBlock, show ¬ (Fintype.card (R.PRow L) + 1 +
      ((Fintype.equivFin (R.ERow L) y : ℕ) + Fintype.card (R.ERow L) * j) <
        Fintype.card (R.PRow L) + 1) by omega, ↓reduceIte]
    rw [Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hE,
      Nat.div_eq_of_lt hy, zero_add]

/-- The normalized entries in `Fin` indexing. -/
def normMat (L ν g n : ℕ) (i r : Fin (R.dim L g + 1)) : KInf F :=
  R.normEntry L ν g n ((R.rowEquiv L g).symm i) r.val

/-- The cancellation matrix `𝓜_n`, augmented by the target row. -/
def mat (L ν g n : ℕ) : Matrix (Fin (R.dim L g + 1)) (Fin (R.dim L g + 1)) (KInf F) :=
  Matrix.of fun i r =>
    (theta : KInf F) ^ (q F ^ n * (blockWeight F (R.blk L g i) * r.val)) * R.normMat L ν g n i r

theorem mat_rowEquiv (L ν g n : ℕ) (x : R.Row L g) (r : Fin (R.dim L g + 1)) :
    R.mat L ν g n (R.rowEquiv L g x) r = R.entry L ν g n x r.val := by
  simp only [mat, normMat, Matrix.of_apply, Equiv.symm_apply_apply, normEntry, blk_rowEquiv,
    ← mul_assoc, theta, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ u_ne_zero), one_mul]

/-- The normalizing exponent `C_n / q^n` of the dominant allocation. -/
def normExp (L g : ℕ) : ℕ :=
  ∑ i : Fin (R.dim L g + 1), blockWeight F (R.blk L g i) * i.val

/-- The target row. -/
def targetIdx (L g : ℕ) : Fin (R.dim L g + 1) := R.rowEquiv L g (Sum.inl none)

/-- The normalized cofactor vector `c_r` of the target row. -/
def coeffVec (L ν g n : ℕ) (r : Fin (R.dim L g + 1)) : KInf F :=
  (u : KInf F) ^ (q F ^ n * R.normExp L g) * cofactor (R.mat L ν g n) (R.targetIdx L g) r

/-- Note 15, (9): `c` annihilates every row except the target row. -/
theorem sum_entry_mul_coeffVec (L ν g n : ℕ) (x : R.Row L g) (hx : x ≠ Sum.inl none) :
    ∑ r : Fin (R.dim L g + 1), R.entry L ν g n x r.val * R.coeffVec L ν g n r = 0 := by
  have hk : R.rowEquiv L g x ≠ R.targetIdx L g := fun h => hx ((R.rowEquiv L g).injective h)
  simp only [coeffVec, ← mat_rowEquiv, mul_left_comm _ ((u : KInf F) ^ _), ← Finset.mul_sum,
    cofactor_annihilate_retained _ _ _ hk, mul_zero]

/-- The pairing with the target row is the normalized determinant. -/
theorem sum_target_mul_coeffVec (L ν g n : ℕ) :
    ∑ r : Fin (R.dim L g + 1), R.entry L ν g n (Sum.inl none) r.val * R.coeffVec L ν g n r =
      (u : KInf F) ^ (q F ^ n * R.normExp L g) * (R.mat L ν g n).det := by
  simp only [coeffVec, ← mat_rowEquiv, mul_left_comm _ ((u : KInf F) ^ _), ← Finset.mul_sum]
  rw [targetIdx, cofactor_pair_deleted]

theorem tendsto_normMat (L ν g : ℕ) (i r : Fin (R.dim L g + 1)) :
    Tendsto (fun n => R.normMat L ν g n i r) atTop
      (𝓝 (R.limitVec L ν g ((R.rowEquiv L g).symm i) ^ (q F ^ r.val))) :=
  R.tendsto_normEntry L ν g _ r.val

/-- The cofactor vector stays bounded at infinity. -/
theorem coeffVec_bounded (L ν g : ℕ) (r : Fin (R.dim L g + 1)) :
    ∃ C : ℤ, ∀ᶠ n in atTop, w (R.coeffVec L ν g n r) ≤ exp C := by
  obtain ⟨c, hc⟩ := tendsto_normalizedCofactor (F := F) (R.blk_monotone L g)
    (blockWeight_strictMono (F := F)) (fun n => R.normMat L ν g n)
    (fun i r => R.limitVec L ν g ((R.rowEquiv L g).symm i) ^ (q F ^ r.val))
    (R.tendsto_normMat L ν g) (R.targetIdx L g) r
  exact eventually_w_le_exp_of_tendsto hc

/-- Lemma 2: if the limiting vector is `F`-linearly independent on every
block, the target pairing converges to a nonzero limit. -/
theorem exists_target_limit (L ν g : ℕ)
    (hper : LinearIndependent F (fun o : Option (R.PRow L) => R.limitVec L ν g (Sum.inl o)))
    (hexp : LinearIndependent F (fun y : R.ERow L =>
      H ^ (y.1 : ℕ) * polynomialMap (R.rowBasis L y.1 y.2 : A F))) :
    ∃ c : KInf F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.dim L g + 1),
      R.entry L ν g n (Sum.inl none) r.val * R.coeffVec L ν g n r) atTop (𝓝 c) := by
  classical
  let x : Fin (R.dim L g + 1) → KInf F := fun i => R.limitVec L ν g ((R.rowEquiv L g).symm i)
  have hdet := tendsto_weightedDet_blockDiagonal (F := F) (R.blk_monotone L g)
    (blockWeight_strictMono (F := F)) (fun n => R.normMat L ν g n)
    (fun i r => x i ^ (q F ^ r.val)) (R.tendsto_normMat L ν g)
  refine ⟨Matrix.det (fun i j : Fin (R.dim L g + 1) =>
    if R.blk L g i = R.blk L g j then x i ^ (q F ^ j.val) else 0), ?_, ?_⟩
  · apply det_blockMask_moore_ne_zero (F := F) (R.blk L g) x
    · intro β
      rw [linearIndependent_algebra_iff]
      have hrow (i : Fin (R.dim L g + 1)) :
          R.blk L g i = rowBlock ((R.rowEquiv L g).symm i) := by
        rw [← blk_rowEquiv, Equiv.apply_symm_apply]
      rcases β with _ | β
      · have hleft (i : {i // R.blk L g i = 0}) :
            ((R.rowEquiv L g).symm i.val).isLeft := by
          have h := (hrow i.val).symm.trans i.property
          rcases hs : (R.rowEquiv L g).symm i.val with o | ⟨j, y⟩
          · rfl
          · rw [hs] at h; simp [rowBlock] at h
        let f : {i // R.blk L g i = 0} → Option (R.PRow L) :=
          fun i => ((R.rowEquiv L g).symm i.val).getLeft (hleft i)
        have hf : Function.Injective f := by
          intro a b hab
          apply Subtype.ext
          apply (R.rowEquiv L g).symm.injective
          rw [← Sum.inl_getLeft _ (hleft a), ← Sum.inl_getLeft _ (hleft b)]
          exact congrArg Sum.inl hab
        have hx : (fun i : {i // R.blk L g i = 0} => x i.val) =
            (fun o => R.limitVec L ν g (Sum.inl o)) ∘ f := by
          funext i
          simp only [Function.comp_apply, x, f]
          rw [Sum.inl_getLeft]
        rw [hx]
        exact hper.comp f hf
      · have hright (i : {i // R.blk L g i = β + 1}) :
            ((R.rowEquiv L g).symm i.val).isRight := by
          have h := (hrow i.val).symm.trans i.property
          rcases hs : (R.rowEquiv L g).symm i.val with o | ⟨j, y⟩
          · rw [hs] at h; simp [rowBlock] at h
          · rfl
        let f : {i // R.blk L g i = β + 1} → R.ERow L :=
          fun i => (((R.rowEquiv L g).symm i.val).getRight (hright i)).2
        have hblock (i : {i // R.blk L g i = β + 1}) :
            (((R.rowEquiv L g).symm i.val).getRight (hright i)).1.val = β := by
          have h := (hrow i.val).symm.trans i.property
          rw [← Sum.inr_getRight _ (hright i)] at h
          simpa [rowBlock] using h
        have hf : Function.Injective f := by
          intro a b hab
          apply Subtype.ext
          apply (R.rowEquiv L g).symm.injective
          rw [← Sum.inr_getRight _ (hright a), ← Sum.inr_getRight _ (hright b)]
          congr 1
          exact Prod.ext (Fin.ext ((hblock a).trans (hblock b).symm)) hab
        have hx : (fun i : {i // R.blk L g i = β + 1} => x i.val) =
            (fun y : R.ERow L => H ^ (y.1 : ℕ) * polynomialMap (R.rowBasis L y.1 y.2 : A F)) ∘
              f := by
          funext i
          simp only [Function.comp_apply, x, f]
          conv_lhs => rw [← Sum.inr_getRight _ (hright i)]
          rfl
        rw [hx]
        exact hexp.comp f hf
    · exact fun β => monotone_fiber_consecutive (R.blk_monotone L g) β
  · simp_rw [sum_target_mul_coeffVec]
    exact hdet

end AffineData

end

end Carlitz
