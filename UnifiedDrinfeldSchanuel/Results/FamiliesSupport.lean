module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.Families
public import UnifiedDrinfeldSchanuel.Transfer.Supporting
public import UnifiedDrinfeldSchanuel.Denis.Supporting
public import UnifiedDrinfeldSchanuel.Denis.Assembly

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Supporting statements for Theorem 8 and Theorem 1(b)

Drinfeld modules of every rank and fields satisfying `CinfField` exist, the power series that
define the observations, the functional columns and the hyperderivatives converge, and the
hypotheses of both assertions of Theorem 8 can be satisfied at once, in both settings. The
statements use only the definitions of `Defs.lean`.
-/

/-! ### Lab-side helper -/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- For the Carlitz family with lengths `l` and `k`-linearly independent centres `u` in a
`CinfField`, at the maximal ideal, all `∑ l_i` functional columns `𝒢(ξ)` are algebraically
independent over `L(t)`. This is the hypothesis `hD` that `denis_schanuel_proof` (private part
`denis_schanuel_proof_pos`, `Denis/Assembly.lean`) feeds to `theoremA_arithmetic_proof`; its
proof is copied from there. -/
theorem carlitzFamily_funCol_indep_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u)
    (l : Fin n → ℕ) (hl : ∀ i, 0 < l i) :
    ∃ s : Finset (carlitzFamily (Fq := Fq) (K := K) l hl).FunIdx, s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc ((carlitzFamily (Fq := Fq) (K := K) l hl).L
          (maxIdealPS (K := K) n)))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ _
          ((carlitzFamily (Fq := Fq) (K := K) l hl).funCol (arithEv u) (maxIdealPS n) j.1) :
            LaurentSeries ((carlitzFamily (Fq := Fq) (K := K) l hl).L
              (maxIdealPS (K := K) n)))) := by
  classical
  let F : Family Fq K := carlitzFamily (Fq := Fq) (K := K) l hl
  let 𝔭 : Ideal (MvPowerSeries (Fin n) K) := maxIdealPS (K := K) n
  let D0 : ℕ := ∑ i, l i
  obtain ⟨e, -, -, -, hcoeff, -⟩ := maxIdeal_transport (Fq := Fq) (K := K) l hl u
  let eR : F.L 𝔭 ≃+* K := e.toRingEquiv
  let eHom : F.L 𝔭 →+* K := eR.toRingHom
  let f : F.FunIdx → PowerSeries (F.L 𝔭) := F.funCol (arithEv u) 𝔭
  have hmaps_eq (j : F.FunIdx) :
      PowerSeries.map eHom (f j) =
        hasseT j.2.1.1 ((carlitzData (Fq := Fq) (K := K)).Gcol
          (u j.1) ⟨0, Nat.one_pos⟩) := by
    rcases j with ⟨i, a, j0⟩
    apply PowerSeries.ext
    intro b
    rw [PowerSeries.coeff_map]
    have hc := hcoeff i a j0 b
    change eHom _ = _
    simpa [eHom, eR, f, F, 𝔭, arithEv] using hc
  let idxFun : F.FunIdx → Fin n × Fin (D0 + 1) := fun j =>
    (j.1, ⟨j.2.1.1, by
      have hlt : j.2.1.1 < l j.1 := j.2.1.2
      have hle : l j.1 ≤ D0 := by
        dsimp [D0]
        exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j.1)
      omega⟩)
  have hidx_inj : Function.Injective idxFun := by
    intro j₁ j₂ h
    rcases j₁ with ⟨i₁, a₁, j₁⟩
    rcases j₂ with ⟨i₂, a₂, j₂⟩
    simp only [idxFun, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hi, ha⟩ := h
    subst hi
    have hafin : a₁ = a₂ := Fin.ext ha
    subst hafin
    have hprod : (a₁, j₁) = (a₁, j₂) := by
      apply Prod.ext
      · rfl
      · have : Subsingleton (Fin ((F.φ i₁).r)) := by
          rw [show (F.φ i₁).r = 1 by simp [F, carlitzData]]
          infer_instance
        exact Subsingleton.elim j₁ j₂
    rw [hprod]
  have hgen := Torsor.general_algebraicIndependent (Fq := Fq) (K := K) (N := D0) u hu
  have hD8 := functional_of_general (Fq := Fq) (K := K) (n := n) (N := D0) u hgen
  have hD8comp := hD8.comp idxFun hidx_inj
  have hfunInd : AlgebraicIndependent (RatFunc K)
      (fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map eHom (f j)) :
          LaurentSeries K)) := by
    have hfeq : (fun j : F.FunIdx =>
          (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map eHom (f j)) :
            LaurentSeries K)) =
        (fun j : F.FunIdx =>
          (HahnSeries.ofPowerSeries ℤ K
            (hasseT (idxFun j).2.1 ((carlitzData (Fq := Fq) (K := K)).Gcol
              (u (idxFun j).1) ⟨0, Nat.one_pos⟩)) : LaurentSeries K)) := by
      funext j
      rw [hmaps_eq j]
    rw [hfeq]
    simpa [Function.comp_def, idxFun] using hD8comp
  have hDfun : AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (f j) : LaurentSeries (F.L 𝔭))) :=
    algebraicIndependent_ratFunc_transport (L := F.L 𝔭) (K := K) eR f hfunInd
  have hcardFun : Fintype.card F.FunIdx = D0 := by
    change Fintype.card (Σ i : Fin n, Fin (l i) × Fin 1) = ∑ i, l i
    rw [Fintype.card_sigma]
    simp
  refine ⟨Finset.univ, ?_, ?_⟩
  · simpa using hcardFun
  · have hres := hDfun.comp (fun j : (Finset.univ : Finset F.FunIdx) => j.1)
      Subtype.val_injective
    simpa [Function.comp_def, f] using hres

end DenisAxSchanuel

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe u v w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Drinfeld data -/

/-- **Drinfeld data of every rank exist.** For every field `C ⊇ k`, every `s > 0` and every
`r > 0` there are Drinfeld data with `Q₀ = q^s` and rank `r`, namely `φ_T(Z) = θZ + Z^{Q₀^r}`
(`κ_r = 1`). -/
theorem exists_drinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (s r : ℕ)
    (hs : 0 < s) (hr : 0 < r) :
    ∃ φ : DrinfeldData Fq C, φ.s = s ∧ φ.r = r ∧ φ.κ r = 1 := by
  obtain ⟨φ, h1, h2, h3⟩ := DenisAxSchanuel.exists_drinfeldData (Fq := Fq) C s r hs hr
  exact ⟨φ.toRelease, h1, h2, h3⟩

/-- `Q₀ = q^s ≥ 2` for all Drinfeld data, so the exponent found by `Nat.find` in `addX` is
unique. -/
theorem two_le_Q0 {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C) :
    2 ≤ φ.Q0 :=
  DenisAxSchanuel.two_le_Q0 φ.toLab

/-! ### `C_∞`-like fields -/

/-- **`C_∞`-like fields exist in every universe** `max w u` (with `Fq : Type w`), e.g. a lift of
`C_∞`. So the hypothesis `[CinfField Fq K]` and the quantifications over `C_∞`-like fields `M`
in `AlgEntire` and `Family.NumColHyp` are never vacuous. -/
theorem exists_cinfField_univ (Fq : Type w) [Field Fq] [Fintype Fq] :
    ∃ (K : Type (max w u)) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K := by
  obtain ⟨K, i1, i2, h⟩ := DenisAxSchanuel.exists_cinfField_ulift.{u, w} Fq
  exact ⟨K, i1, i2, (DenisAxSchanuel.release_cinfField_iff K).2 h⟩

/-! ### Summability of the series in `obs`, `funCol`, `hyperObs`, `carlitzHyperExp` -/

section Summable

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- The series of the input `ξ_i` (`inputCoeff`) is summable (it has one term). -/
theorem summable_inputCoeff (Q : ℕ) (z : K) :
    Summable fun m => (DrinfeldData.inputCoeff : ℕ → K) m * z ^ (Q ^ m) :=
  DenisAxSchanuel.summable_inputCoeff Q z

/-- The exponential `e_φ(z) = ∑ c_m z^{Q₀^m}` converges at every `z` of a `C_∞`-like field. -/
theorem summable_expCoeff (φ : DrinfeldData Fq K) (z : K) :
    Summable fun m => φ.expCoeff m * z ^ (φ.Q0 ^ m) := by
  have h := DenisAxSchanuel.summable_expCoeff φ.toLab z
  rwa [DenisAxSchanuel.release_expCoeff_eq] at h

/-- The series `γ_{φ,j+1,a}(z)` (`colCoeff a j`) converges at every `z`. -/
theorem summable_colCoeff (φ : DrinfeldData Fq K) (a j : ℕ) (z : K) :
    Summable fun m => φ.colCoeff a j m * z ^ (φ.Q0 ^ m) := by
  have h := DenisAxSchanuel.summable_colCoeff φ.toLab a j z
  rwa [DenisAxSchanuel.release_colCoeff_eq] at h

/-- The series `e_φ(z/θ^{b+1})` (`funCoeff b`) converges at every `z`. -/
theorem summable_funCoeff (φ : DrinfeldData Fq K) (b : ℕ) (z : K) :
    Summable fun m => φ.funCoeff b m * z ^ (φ.Q0 ^ m) := by
  have h := DenisAxSchanuel.summable_funCoeff φ.toLab b z
  rwa [DenisAxSchanuel.release_funCoeff_eq] at h

/-- **The constant parts of the observations are genuine sums.** In setting (N), every
observation `obs (arithEv c) 𝔭 x` is the value `addVal` of an additive series `a` whose constant
part `∑' m, a_m c_i^{Q₀^m}` is the sum of a summable family. -/
theorem summable_obs_coeff (F : Family Fq K) (c : Fin F.n → K) (x : F.ObsIdx) :
    ∃ a : ℕ → K, Summable (fun m => a m * c x.1 ^ ((F.φ x.1).Q0 ^ m)) ∧
      ∀ 𝔭 : Ideal (MvPowerSeries (Fin F.n) K),
        F.obs (arithEv c) 𝔭 x = F.addVal (arithEv c) 𝔭 (F.φ x.1).Q0 a x.1 := by
  rcases x with ⟨i, _ | _ | ⟨a, j⟩⟩
  · exact ⟨_, summable_inputCoeff _ _, fun _ => rfl⟩
  · exact ⟨_, summable_expCoeff _ _, fun _ => rfl⟩
  · exact ⟨_, summable_colCoeff _ a.1 j.1 _, fun _ => rfl⟩

/-- **The constant parts of the functional columns are genuine sums.** In setting (N), the
coefficient of `t^b` in the functional column `funCol (arithEv c) 𝔭 ⟨i, (a, j)⟩` is
`binom(b+a, a) · addVal(funCoeff (b+a))^{Q₀^{j+1}}`, and the constant part
`∑' m, funCoeff_{b+a, m} c_i^{Q₀^m}` of that `addVal` is the sum of a summable family. -/
theorem summable_funCol_coeff (F : Family Fq K) (c : Fin F.n → K) (i : Fin F.n)
    (a : Fin (F.l i)) (j : Fin (F.φ i).r) (b : ℕ) :
    Summable (fun m => (F.φ i).funCoeff (b + a.1) m * c i ^ ((F.φ i).Q0 ^ m)) ∧
      ∀ 𝔭 : Ideal (MvPowerSeries (Fin F.n) K),
        PowerSeries.coeff b (F.funCol (arithEv c) 𝔭 ⟨i, (a, j)⟩) =
          ((b + a.1).choose a.1 : F.L 𝔭) *
            F.addVal (arithEv c) 𝔭 (F.φ i).Q0 ((F.φ i).funCoeff (b + a.1)) i ^
              ((F.φ i).Q0 ^ (j.1 + 1)) :=
  ⟨summable_funCoeff _ _ _, fun 𝔭 => by simp [Family.funCol]⟩

/-- **The coefficients of `e_r^{[a]}` give a convergent series** (`Family.hyperObs`): for
`r > 0`, `∑_m (∂^{[a]} D_{r,m}^{-1}) z^{q_r^m}` converges at every `z` of a `C_∞`-like field. -/
theorem summable_hyperObs_coeff {r : ℕ} (hr : 0 < r) (a : ℕ) (z : K) :
    Summable fun m => algebraMap (RatFunc Fq) K
        (expRankCoeff (Fq := Fq) r a (qRank (Fq := Fq) r ^ m)) * z ^ (qRank (Fq := Fq) r ^ m) := by
  have h := DenisAxSchanuel.summable_carlitzRankHyperCoeff (Fq := Fq) (K := K) hr a z
  unfold DenisAxSchanuel.carlitzRankHyperCoeff at h
  simp only [← DenisAxSchanuel.release_expRankCoeff_eq] at h
  exact h

/-- **The series defining `carlitzHyperExp a u` converges** for every `a` and every `u` in a
`C_∞`-like field, so `carlitzHyperExp a u = e_C^{[a]}(u)` is the value of a convergent sum. -/
theorem summable_carlitzHyperExp (a : ℕ) (u : K) :
    Summable fun m => algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m := by
  have h := DenisAxSchanuel.carlitzHyperExp_summable (Fq := Fq) (K := K) a u
  simp only [← DenisAxSchanuel.release_expRankCoeff_eq] at h
  exact h

end Summable

/-! ### Summability of the series in `numCol`, `evalEntire`, `shiftSeries` -/

/-- **The series inside `numCol` converge:** for every `C_∞`-like field `M`, every
`k`-embedding `ι : k̄_C → M`, every module `φ` over `C`, every `b` and every `z ∈ M`,
`∑_m ι(funCoeff_{b, m}) z^{Q₀^m}` converges. -/
theorem summable_numCol_coeff {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (φ : DrinfeldData Fq C) (b : ℕ)
    (z : M) : Summable fun m => algEmb ι (φ.funCoeff b m) * z ^ (φ.Q0 ^ m) := by
  have h := DenisAxSchanuel.summable_numCol_coeff ι φ.toLab b z
  rwa [DenisAxSchanuel.release_funCoeff_eq] at h

/-- **The series `evalEntire ι D u` converges** for an entire series `D` (`AlgEntire`), at every
point `u` of every `C_∞`-like field `M` (in the universe of `AlgEntire`) and every `ι`. -/
theorem summable_evalEntire {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    {D : MvPowerSeries (Fin n) C} (hD : AlgEntire.{u, v} Fq D) (M : Type u) [NormedField M]
    [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (u : Fin n → M) :
    Summable fun m : Fin n →₀ ℕ => algEmb ι (MvPowerSeries.coeff m D) * ∏ i, u i ^ (m i) :=
  DenisAxSchanuel.summable_evalEntire ((DenisAxSchanuel.release_algEntire_iff D).1 hD) M ι u

/-- **The coefficients of `shiftSeries c D` are genuine sums.** In setting (N), for a collection
`D` with `FiniteCoeffs` and entire (`AlgEntire`, `K : Type u`), every coefficient
`∑' m, D_m ∏ binom(m_i, β_i) c_i^{m_i - β_i}` of the Taylor expansion `D(c + X)` is the sum of a
summable family. -/
theorem summable_shiftSeries_coeff {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} {J : Type*} {D : J → MvPowerSeries (Fin n) K}
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j)) (c : Fin n → K)
    (j : J) (β : Fin n →₀ ℕ) :
    Summable fun m : Fin n →₀ ℕ => MvPowerSeries.coeff m (D j) *
      ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i) :=
  DenisAxSchanuel.summable_shiftSeries_coeff hDfin
    (fun j => (DenisAxSchanuel.release_algEntire_iff (D j)).1 (hDent j)) c j β

/-! ### Non-vacuity of the premises of `transfer_*` (first assertion) -/

/-- **Functional independence for Carlitz families** (`thm:functional` for `C`, family form).
Let `K` be a `C_∞`-like field, `u_1, …, u_n ∈ K` linearly independent over `k`, `l_i ≥ 1`, and
`F` the family of Carlitz modules `C = C^{(1)}` with lengths `l_i`. At the maximal ideal
`𝔭 = (X_1, …, X_n)` (so `ξ_i = u_i`), all `∑ l_i` entries of the functional columns
`𝒢_{C,l_i}(ξ_i)` are algebraically independent over `L(t)` inside `L((t))`. So the hypothesis
`hD` of `transfer_arithmetic` holds with `D₀ = ∑ l_i`. -/
theorem funCol_carlitz_indep_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u)
    (l : Fin n → ℕ) (hl : ∀ i, 0 < l i)
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    (h𝔭 : 𝔭 = RingHom.ker MvPowerSeries.constantCoeff) :
    ∃ s : Finset (Family.mk n (fun _ => carlitzRankData (Fq := Fq) 1 Nat.one_pos) l hl).FunIdx,
      s.card = ∑ i, l i ∧
      AlgebraicIndependent
        (RatFunc ((Family.mk n (fun _ => carlitzRankData (Fq := Fq) 1 Nat.one_pos) l hl).L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ _
          ((Family.mk n (fun _ => carlitzRankData (Fq := Fq) 1 Nat.one_pos) l hl).funCol
            (arithEv u) 𝔭 j.1) :
          LaurentSeries
            ((Family.mk n (fun _ => carlitzRankData (Fq := Fq) 1 Nat.one_pos) l hl).L 𝔭))) := by
  subst h𝔭
  obtain ⟨s, hs, hind⟩ := DenisAxSchanuel.carlitzFamily_funCol_indep_arith (Fq := Fq) u hu l hl
  exact ⟨s, hs, (DenisAxSchanuel.release_algebraicIndependent_funCol_iff
    (Family.mk n (fun _ => carlitzRankData (Fq := Fq) 1 Nat.one_pos) l hl) (arithEv u)
    (RingHom.ker MvPowerSeries.constantCoeff) s).1 hind⟩

/-- **Non-vacuity of `transfer_arithmetic` with `D₀ > 0`.** For every `C_∞`-like field `K` there
are a family, centres `c`, a prime `𝔭` of `K⟦X⟧`, an admissible `h` and `D₀ > 0` such that `D₀`
functional columns are algebraically independent over `L(t)`: all premises of
`transfer_arithmetic` hold, with a positive `D₀`. (The witness: one Carlitz module, length one,
`c = 1`, `𝔭` maximal, `h = 0`, `D₀ = 1`.) -/
theorem transfer_hyps_nonvacuous_arith (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] :
    ∃ (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))
      (_ : 𝔭.IsPrime) (h : ℕ) (_ : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) (D₀ : ℕ),
      0 < D₀ ∧ ∃ s : Finset F.FunIdx, s.card = D₀ ∧
        AlgebraicIndependent (RatFunc (F.L 𝔭))
          (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
            LaurentSeries (F.L 𝔭))) := by
  have hu : LinearIndependent (RatFunc Fq) (fun _ : Fin 1 => (1 : K)) :=
    linearIndependent_unique_iff.2 one_ne_zero
  have hl : ∀ _ : Fin 1, 0 < 1 := fun _ => Nat.one_pos
  let F : Family Fq K := ⟨1, fun _ => carlitzRankData 1 Nat.one_pos, fun _ => 1, hl⟩
  let 𝔭 : Ideal (MvPowerSeries (Fin F.n) K) := RingHom.ker MvPowerSeries.constantCoeff
  have h𝔭 : 𝔭.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hind⟩ := funCol_carlitz_indep_arith (Fq := Fq) (fun _ : Fin 1 => (1 : K)) hu
    (fun _ => 1) hl 𝔭 rfl
  refine ⟨F, fun _ => 1, 𝔭, h𝔭, 0, ?_, 1, Nat.one_pos, s, by simpa using hs, hind⟩
  exact_mod_cast ringKrullDim_nonneg_of_nontrivial

/-- **Non-vacuity of the premise `hD` of `transfer_relative`.** For every field `C ⊇ k` and every `n` there are a family with `n` inputs, a prime `𝔭`
(`𝔭 = 0`), an admissible `h` and `D₀` satisfying the hypothesis `hD` in setting (F). (The witness
is `h = D₀ = 0`; positive `D₀` in setting (N) is `transfer_hyps_nonvacuous_arith`.) -/
theorem transfer_hyps_nonvacuous_rel (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (n : ℕ) :
    ∃ (F : Family Fq C) (_ : F.n = n) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (_ : 𝔭.IsPrime)
      (h : ℕ) (_ : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) (D₀ : ℕ),
      ∃ s : Finset F.FunIdx, s.card = D₀ ∧
        AlgebraicIndependent (RatFunc (F.L 𝔭))
          (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
            LaurentSeries (F.L 𝔭))) := by
  obtain ⟨F, hn, 𝔭, h𝔭, h, hh, D₀, s, hs, hind⟩ :=
    DenisAxSchanuel.transfer_first_hyps_nonvacuous (Fq := Fq) C n (fun _ _ _ => 0)
  subst hn
  exact ⟨F.toRelease, rfl, 𝔭, h𝔭, h, hh, D₀, s, hs,
    (DenisAxSchanuel.release_algebraicIndependent_funCol_iff F.toRelease relEv 𝔭 s).1 hind⟩

/-! ### Non-vacuity of the premises of `transfer2_*` (second assertion) -/

/-- **Non-vacuity of `transfer2_relative` with `d > 0`.** For every algebraically closed
`C ⊇ k` in `Type u` and every `n > 0` there are a family with `n` inputs, a nonempty collection
`𝒟` of power series satisfying `FiniteCoeffs`, `AlgEntire` and `D_j ∉ 𝔭` for the prime
`𝔭 = 0`, and `NumColHyp` with `d = n > 0`: all premises of `transfer2_relative` hold at once
(with `h = 0`). (The witness: Carlitz modules, lengths one, `𝒟` the nonzero linear forms with coefficients in `k = 𝔽_q(θ)`.) -/
theorem transfer2_hyps_nonvacuous_rel (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] (n : ℕ) (hn : 0 < n) :
    ∃ (F : Family Fq C) (_ : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) C),
      (⊥ : Ideal (MvPowerSeries (Fin F.n) C)).IsPrime ∧
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧
        (∀ j, D j ∉ (⊥ : Ideal (MvPowerSeries (Fin F.n) C))) ∧ F.NumColHyp.{u, u} Fq D n := by
  obtain ⟨F, hF, J, hJ, D, hfin, hent, hne, hnum⟩ :=
    DenisAxSchanuel.transfer_second_hyps_nonvacuous_rel (Fq := Fq) C n hn
  exact ⟨F.toRelease, hF, J, hJ, D, Ideal.isPrime_bot, hfin,
    fun j => (DenisAxSchanuel.release_algEntire_iff (D j)).2 (hent j), hne,
    (DenisAxSchanuel.release_numColHyp_iff F.toRelease D n).2 hnum⟩

/-- **Non-vacuity of `transfer2_arithmetic` with `d > 0`.** For every `C_∞`-like field `K` in
`Type u`, every `n > 0` and all centres `c ∈ K^n` there are a family with `n` inputs, a nonempty
collection `𝒟` satisfying `FiniteCoeffs`, `AlgEntire` and `D_j(c + X) ∉ 𝔭` for the prime
`𝔭 = 0`, and `NumColHyp` with `d = n > 0`: all premises of `transfer2_arithmetic` hold at once
(with `h = 0`). -/
theorem transfer2_hyps_nonvacuous_arith (K : Type u) [NormedField K]
    [Algebra (RatFunc Fq) K] [CinfField Fq K] (n : ℕ) (hn : 0 < n) (c : Fin n → K) :
    ∃ (F : Family Fq K) (hF : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) K),
      (⊥ : Ideal (MvPowerSeries (Fin F.n) K)).IsPrime ∧
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧
        (∀ j, shiftSeries (hF ▸ c) (D j) ∉ (⊥ : Ideal (MvPowerSeries (Fin F.n) K))) ∧
        F.NumColHyp.{u, u} Fq D n := by
  obtain ⟨F, hF, J, hJ, D, hfin, hent, hne, hnum⟩ :=
    DenisAxSchanuel.transfer_second_hyps_nonvacuous_arith (Fq := Fq) K n hn c
  subst hF
  exact ⟨F.toRelease, rfl, J, hJ, D, Ideal.isPrime_bot, hfin,
    fun j => (DenisAxSchanuel.release_algEntire_iff (D j)).2 (hent j), hne,
    (DenisAxSchanuel.release_numColHyp_iff F.toRelease D F.n).2 hnum⟩

end UnifiedDrinfeldSchanuel
