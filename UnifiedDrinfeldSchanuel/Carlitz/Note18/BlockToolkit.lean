module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Matrix

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # A generic weighted block cancellation matrix

Rows form any finite type `ρ` with a block label `blockOf : ρ → ℕ`; block `β` carries
the weight `wt β` (strictly increasing). Entries in column `r` are
`θ^{q^n wt(β) r} a_n(x, r)` with normalized entries `a_n(x, r) → ξ(x)^{q^r}`. If the
limits `ξ` are `F`-linearly independent within each block, then the normalized
cofactor vector of a target row annihilates every other row, pairs with the target
row to a nonzero limit, and stays bounded (Note 15, Lemma 2; Note 18, §10).
-/

namespace Carlitz

open Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace BlockSystem

variable {ρ : Type*} [Fintype ρ] (blockOf : ρ → ℕ)

/-- Rows ordered lexicographically by block, then by an arbitrary enumeration. -/
@[instance_reducible]
def rowOrder : LinearOrder ρ :=
  LinearOrder.lift' (fun x => toLex (blockOf x, (Fintype.equivFin ρ x : ℕ)))
    (fun x y h => by
      have := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) h
      exact (Fintype.equivFin ρ).injective (Fin.ext this))

/-- The increasing enumeration of the rows. -/
def enum {d : ℕ} (hd : Fintype.card ρ = d + 1) : Fin (d + 1) ≃ ρ :=
  letI := rowOrder blockOf
  (Fintype.orderIsoFinOfCardEq ρ hd).toEquiv

theorem blockOf_enum_monotone {d : ℕ} (hd : Fintype.card ρ = d + 1) :
    Monotone (fun i => blockOf (enum blockOf hd i)) := by
  let := rowOrder blockOf
  intro i j hij
  set x := (Fintype.orderIsoFinOfCardEq ρ hd) i
  set y := (Fintype.orderIsoFinOfCardEq ρ hd) j
  have h0 : x ≤ y := (Fintype.orderIsoFinOfCardEq ρ hd).monotone hij
  have h : toLex (blockOf x, (Fintype.equivFin ρ x : ℕ)) ≤
      toLex (blockOf y, (Fintype.equivFin ρ y : ℕ)) := h0
  change blockOf x ≤ blockOf y
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

variable {d : ℕ} (hd : Fintype.card ρ = d + 1) (wt : ℕ → ℕ)

/-- The weighted matrix in `Fin` indexing. -/
def mat (a : ℕ → ρ → ℕ → KInf F) (n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) (KInf F) :=
  Matrix.of fun i r =>
    (theta : KInf F) ^ (q F ^ n * (wt (blockOf (enum blockOf hd i)) * r.val)) *
      a n (enum blockOf hd i) r.val

/-- The normalizing exponent of the dominant allocation. -/
def normExp : ℕ := ∑ i : Fin (d + 1), wt (blockOf (enum blockOf hd i)) * i.val

/-- The normalized cofactor vector of the target row `x₀`. -/
def coeffVec (a : ℕ → ρ → ℕ → KInf F) (x₀ : ρ) (n : ℕ) (r : Fin (d + 1)) : KInf F :=
  (u : KInf F) ^ (q F ^ n * normExp blockOf hd wt) *
    cofactor (mat blockOf hd wt a n) ((enum blockOf hd).symm x₀) r

/-- The natural entry `θ^{q^n wt(β) r} a_n(x, r)`. -/
def entry (a : ℕ → ρ → ℕ → KInf F) (n : ℕ) (x : ρ) (r : ℕ) : KInf F :=
  (theta : KInf F) ^ (q F ^ n * (wt (blockOf x) * r)) * a n x r

theorem mat_enum_symm (a : ℕ → ρ → ℕ → KInf F) (n : ℕ) (x : ρ) (r : Fin (d + 1)) :
    mat blockOf hd wt a n ((enum blockOf hd).symm x) r = entry blockOf wt a n x r.val := by
  simp [mat, entry]

/-- The cofactor vector annihilates every non-target row. -/
theorem sum_entry_mul_coeffVec (a : ℕ → ρ → ℕ → KInf F) (x₀ x : ρ) (hx : x ≠ x₀) (n : ℕ) :
    ∑ r : Fin (d + 1), entry blockOf wt a n x r.val * coeffVec blockOf hd wt a x₀ n r = 0 := by
  have hk : (enum blockOf hd).symm x ≠ (enum blockOf hd).symm x₀ :=
    fun h => hx ((enum blockOf hd).symm.injective h)
  simp only [coeffVec, ← mat_enum_symm blockOf hd wt a n x, mul_left_comm _ ((u : KInf F) ^ _),
    ← Finset.mul_sum, cofactor_annihilate_retained _ _ _ hk, mul_zero]

theorem sum_target_mul_coeffVec (a : ℕ → ρ → ℕ → KInf F) (x₀ : ρ) (n : ℕ) :
    ∑ r : Fin (d + 1), entry blockOf wt a n x₀ r.val * coeffVec blockOf hd wt a x₀ n r =
      (u : KInf F) ^ (q F ^ n * normExp blockOf hd wt) * (mat blockOf hd wt a n).det := by
  simp only [coeffVec, ← mat_enum_symm blockOf hd wt a n x₀, mul_left_comm _ ((u : KInf F) ^ _),
    ← Finset.mul_sum, cofactor_pair_deleted]

variable (hwt : StrictMono wt) (a : ℕ → ρ → ℕ → KInf F) (ξ : ρ → KInf F)
  (ha : ∀ x r, Tendsto (fun n => a n x r) atTop (𝓝 (ξ x ^ (q F ^ r))))

include hwt ha in
theorem coeffVec_bounded (x₀ : ρ) (r : Fin (d + 1)) :
    ∃ C : ℤ, ∀ᶠ n in atTop, w (coeffVec blockOf hd wt a x₀ n r) ≤ exp C := by
  obtain ⟨c, hc⟩ := tendsto_normalizedCofactor (F := F) (blockOf_enum_monotone blockOf hd) hwt
    (fun n i r => a n (enum blockOf hd i) r.val)
    (fun i r => ξ (enum blockOf hd i) ^ (q F ^ r.val))
    (fun i r => ha _ _) ((enum blockOf hd).symm x₀) r
  exact eventually_w_le_exp_of_tendsto hc

include hwt ha in
/-- Lemma 2: blockwise independence of the limits gives a nonzero target limit. -/
theorem exists_target_limit (x₀ : ρ)
    (hind : ∀ β, LinearIndependent F (fun x : {x // blockOf x = β} => ξ x.val)) :
    ∃ c : KInf F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (d + 1),
      entry blockOf wt a n x₀ r.val * coeffVec blockOf hd wt a x₀ n r) atTop (𝓝 c) := by
  classical
  let e := enum blockOf hd
  let blk : Fin (d + 1) → ℕ := fun i => blockOf (e i)
  let y : Fin (d + 1) → KInf F := fun i => ξ (e i)
  have hdet := tendsto_weightedDet_blockDiagonal (F := F) (blockOf_enum_monotone blockOf hd) hwt
    (fun n i r => a n (e i) r.val) (fun i r => y i ^ (q F ^ r.val)) (fun i r => ha _ _)
  refine ⟨Matrix.det (fun i j : Fin (d + 1) =>
    if blk i = blk j then y i ^ (q F ^ j.val) else 0), ?_, ?_⟩
  · apply det_blockMask_moore_ne_zero (F := F) blk y
    · intro β
      rw [linearIndependent_algebra_iff]
      let φ : {i // blk i = β} ≃ {x // blockOf x = β} :=
        e.subtypeEquiv (fun i => Iff.rfl)
      exact (hind β).comp φ φ.injective
    · exact fun β => monotone_fiber_consecutive (blockOf_enum_monotone blockOf hd) β
  · simp_rw [sum_target_mul_coeffVec]
    exact hdet

end BlockSystem

end

end Carlitz
