module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.LowerBound.RegretLowerBound

import Mathlib.MeasureTheory.Integral.Prod

/-!
# General-`K` Lower-Bound Schedules and Fixed-Grid Determinism

Constructs the hard-instance schedule, stripe geometry, non-asymptotic horizon condition, and
fixed-grid determinism for general nonempty compact margin knowledge sets `K ⊆ marginKnowledgeSet`.

1. **General-`K` schedule**: `genCut`, `genTargetInvWidth`, `genSubdiv`, `genStripeLayout`,
   `genSubsetCard`, and `GenHorizonCond`, together with gap and cell-width bounds.
2. **Fixed-grid determinism**: fixed-grid policies produce a
   sample-independent and seed-independent batch grid (`runPolicy_grid_const_of_isFixedGrid`),
   yielding a deterministic bad-batch level `iStar` with unit probability
   (`lemma_exist_i_fixed_grid`).

## Main declarations

- `Papers.arxiv_2511_03708.genCut`, `Papers.arxiv_2511_03708.genTargetInvWidth`,
  `Papers.arxiv_2511_03708.genSubdiv`, `Papers.arxiv_2511_03708.genStripeLayout`,
  `Papers.arxiv_2511_03708.genSubsetCard`, `Papers.arxiv_2511_03708.GenHorizonCond`
- `Papers.arxiv_2511_03708.sqrt_genCut_mul_cellWidth_pow_le`
- `Papers.arxiv_2511_03708.runPolicy_grid_const_of_isFixedGrid`,
  `Papers.arxiv_2511_03708.lemma_exist_i_fixed_grid`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 6.2 (`Theorem 3`, lines 1899–1920): general-`K` schedule.
- Section 6.2 (`Theorem 4`, lines 1923–1940): fixed-grid deterministic worst-case
  bad-batch level `iStar`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### General-`K` schedule, variational gap, and horizon-threshold consequences -/

section GeneralSchedule

/-- Sample-size schedule `T_k = ⌈T^{u_k}⌉` (`k < M`) for an arbitrary grid `u ∈ ℝ^{M-1}`. -/
noncomputable def genCut (M T : ℕ) (u : EuclideanSpace ℝ (Fin (M - 1))) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k < M then Nat.ceil ((T : ℝ) ^ uExt M u k) else T

theorem genCut_def (M T : ℕ) (u : EuclideanSpace ℝ (Fin (M - 1))) (k : ℕ) :
    genCut M T u k =
      if k = 0 then 0 else if k < M then Nat.ceil ((T : ℝ) ^ uExt M u k) else T := by rfl

@[simp, grind =]
theorem genCut_zero (M T : ℕ) (u : EuclideanSpace ℝ (Fin (M - 1))) : genCut M T u 0 = 0 := by
  simp [genCut_def]

theorem genCut_of_ge {M T : ℕ} (hM : 1 ≤ M) (u : EuclideanSpace ℝ (Fin (M - 1))) {k : ℕ}
    (hk : M ≤ k) : genCut M T u k = T := by
  rw [genCut_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

@[simp, grind =]
theorem genCut_M {M T : ℕ} (hM : 1 ≤ M) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    genCut M T u M = T :=
  genCut_of_ge hM u le_rfl

/-- Target inverse cell width `16 * (M^5 * T^{u_m})^{1 / (2β + d)}` for general `u`. -/
noncomputable def genTargetInvWidth (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (m : Fin M) : ℝ :=
  16 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u m.val) ^ (1 / (2 * β + (d : ℝ)))

theorem genTargetInvWidth_def (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (m : Fin M) :
    genTargetInvWidth d M T β u m =
      16 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u m.val) ^ (1 / (2 * β + (d : ℝ))) := by rfl

/-- Stripe subdivision count `z_m` (`1` at `m = 0`, `⌈genTargetInvWidth / (2(M-1))⌉` for `1 ≤ m`).
-/
noncomputable def genSubdiv (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (m : Fin M) : ℕ :=
  if m.val = 0 then 1
  else max 1 (Nat.ceil (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)))

theorem genSubdiv_def (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) (m : Fin M) :
    genSubdiv d M T β u m =
      if m.val = 0 then 1
      else max 1 (Nat.ceil (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ))) := by rfl

theorem one_le_genSubdiv (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) (m : Fin M) :
    1 ≤ genSubdiv d M T β u m := by
  rw [genSubdiv_def]; split_ifs
  · exact le_rfl
  · exact le_max_left 1 _

/-- Split-stripe hard-instance geometry for general `(u, α)`. -/
noncomputable def genStripeLayout (d M T : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) : StripeLayout d M :=
  splitStripeSpec d M hd hM (genSubdiv d M T β u) (one_le_genSubdiv d M T β u)

theorem genStripeLayout_def (d M T : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    genStripeLayout d M T hd hM β u =
      splitStripeSpec d M hd hM (genSubdiv d M T β u) (one_le_genSubdiv d M T β u) := by rfl

/-- Active micro-cell count `s_m` per stripe for an arbitrary margin sequence `α`. -/
noncomputable def genSubsetCard (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M)
    (α : Fin M → ℝ≥0∞) (m : Fin M) : ℕ :=
  if m.val = 0 then S_lay.numCells m
  else min (S_lay.numCells m)
    (Nat.ceil ((2 * (M : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β)))

theorem genSubsetCard_def (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (α : Fin M → ℝ≥0∞)
    (m : Fin M) :
    genSubsetCard d M _T β S_lay α m =
      if m.val = 0 then S_lay.numCells m
      else min (S_lay.numCells m)
        (Nat.ceil ((2 * (M : ℝ))⁻¹ *
          (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β))) := by rfl

theorem one_le_genSubsetCard (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (α : Fin M → ℝ≥0∞)
    (m : Fin M) : 1 ≤ genSubsetCard d M _T β S_lay α m := by
  rw [genSubsetCard_def]; split_ifs
  · exact S_lay.numCells_pos m
  · refine le_min (S_lay.numCells_pos m) (Nat.ceil_pos.mpr ?_)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) m.isLt)
    have hw_pos : 0 < (S_lay.cellWidth m)⁻¹ := inv_pos.mpr (S_lay.cellWidth_pos m)
    exact mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hw_pos _)

theorem genSubsetCard_le_numCells (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M)
    (α : Fin M → ℝ≥0∞) (m : Fin M) : genSubsetCard d M _T β S_lay α m ≤ S_lay.numCells m := by
  rw [genSubsetCard_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

theorem genSubsetCard_eq_ceil {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (α : Fin M → ℝ≥0∞) {m : Fin M} (hm : 1 ≤ m.val) :
    genSubsetCard d M T β (genStripeLayout d M T hd hM β u) α m =
      Nat.ceil ((2 * (M : ℝ))⁻¹ *
        ((genStripeLayout d M T hd hM β u).cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β)) := by
  let S_lay := genStripeLayout d M T hd hM β u
  change genSubsetCard d M T β S_lay α m = _
  rw [genSubsetCard_def, ite_eq_right_iff.mpr (by omega)]
  refine min_eq_right (Nat.ceil_le.mpr ?_)
  have hinv_w : S_lay.invWidth m = 2 * (M - 1) := by
    simp [S_lay, genStripeLayout_def, splitStripeSpec_invWidth, show m.val ≠ 0 by omega]
  have hw_pos := S_lay.cellWidth_pos m
  have hinv_ge1 : 1 ≤ (S_lay.cellWidth m)⁻¹ := one_le_inv₀ hw_pos |>.mpr (S_lay.cellWidth_le_one m)
  have hnum_eq : (S_lay.numCells m : ℝ) =
      ((2 * (M - 1) : ℕ) : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d := by
    have hmul := S_lay.numCells_mul_cellWidth_pow m
    rw [hinv_w] at hmul
    rw [inv_pow, ← hmul, mul_assoc, mul_inv_cancel₀ (pow_pos hw_pos d).ne', mul_one]
  have hrpow_le : (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) ≤
      (S_lay.cellWidth m)⁻¹ ^ d := by
    have hnn : 0 ≤ (α m).toReal * β := mul_nonneg ENNReal.toReal_nonneg hβ0.le
    exact (Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by linarith)).trans_eq
      (Real.rpow_natCast _ d)
  have hcoeff_le : (2 * (M : ℝ))⁻¹ ≤ ((2 * (M - 1) : ℕ) : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M))
  rw [hnum_eq]
  exact mul_le_mul hcoeff_le hrpow_le (by positivity) (by positivity)

theorem genSubsetCard_le_formula {d M _T : ℕ} (hM : 2 ≤ M) (β : ℝ) (S_lay : StripeLayout d M)
    (α : Fin M → ℝ≥0∞) {m : Fin M} (hm : 1 ≤ m.val) :
    (genSubsetCard d M _T β S_lay α m : ℝ) ≤
      (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) + 1 := by
  have hm0 : m.val ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hw_pos := S_lay.cellWidth_pos m
  let X : ℝ := (2 * (M : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β)
  have hX_pos : 0 < X := mul_pos (inv_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (inv_pos.mpr hw_pos) _)
  rw [genSubsetCard_def, ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
  have hmin : ((min (S_lay.numCells m) (Nat.ceil X) : ℕ) : ℝ) ≤ (Nat.ceil X : ℝ) := by
    exact_mod_cast min_le_right (S_lay.numCells m) (Nat.ceil X)
  have hceil := Nat.ceil_lt_add_one hX_pos.le
  have hhalf : (2 * (M : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) hM_pos).mpr (by linarith)
  have hX_le : X ≤ (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) :=
    mul_le_mul_of_nonneg_right hhalf (by positivity)
  change ((min (S_lay.numCells m) (Nat.ceil X) : ℕ) : ℝ) ≤ _
  linarith

/-- Non-asymptotic large-horizon condition `(4 M^2)^{2β + d} ≤ T^{optExp d M β K}` for general
knowledge set `K`. -/
def GenHorizonCond (d M T : ℕ) (β : ℝ) (K : Set ℝ≥0∞) : Prop :=
  ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤ (T : ℝ) ^ optExp d M β K

theorem genHorizonCond_def (d M T : ℕ) (β : ℝ) (K : Set ℝ≥0∞) :
    GenHorizonCond d M T β K ↔
      ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤ (T : ℝ) ^ optExp d M β K := Iff.rfl

private lemma oracleExponent_nonneg_of_mem {d M : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (hα : α ∈ marginKnowledgeSet d β) : 0 ≤ oracleExponent d M β α := by
  by_cases htop : α = ⊤
  · subst htop; simp [oracleExponent_top]
  · have hle : α ≤ ENNReal.ofReal ((d : ℝ) / β) := by
      rw [marginKnowledgeSet_def] at hα
      exact hα.elim (fun h ↦ h.2) fun h ↦ absurd (Set.mem_singleton_iff.mp h) htop
    have hmem := batchGamma_mem_gammaInterval hd hβ0 hle
    rw [gammaInterval_def] at hmem
    have hg0 : 0 < batchGamma d β α := lt_of_lt_of_le (gMin_pos hd hβ0) hmem.1
    have hg1 : batchGamma d β α < 1 := lt_of_le_of_lt hmem.2 (gMax_lt_one hd hβ0)
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h htop, hFun_def]
    exact div_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr (pow_le_one₀ hg0.le hg1.le))

/-- Consecutive grid-gap lower bound and recursion equalities along an active margin sequence. -/
theorem active_seq_gap_bounds {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu_int : u ∈ uGridInterior M)
    {α : Fin M → ℝ≥0∞} (hαK : ∀ i, α i ∈ K)
    (hα_sub : ∀ i : Fin M, 1 ≤ i.val → α i ≤ ENNReal.ofReal ((d : ℝ) / β))
    (hact : ∀ i : Fin M, etaBranch d M β i u (α i) - (oracleExponent d M β (α i) : EReal) =
      (optExp d M β K : EReal)) :
    optExp d M β K < 1 ∧
    (uExt M u 1 = optExp d M β K + oracleExponent d M β (α ⟨0, by omega⟩)) ∧
    (∀ i : Fin M, 1 ≤ i.val → α i ≠ ⊤ ∧ batchGamma d β (α i) ∈ gammaInterval d β ∧
      uExt M u (i.val + 1) - batchGamma d β (α i) * uExt M u i.val =
        optExp d M β K + oracleExponent d M β (α i)) ∧
    (∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k) := by
  have hM1 : 1 ≤ M := by omega
  have hu := uGridInterior_subset_uGrid M hu_int
  have hstep := (mem_uGrid_iff_uExt_le hM1).mp hu
  have hu_bnd : ∀ m : ℕ, m ≤ M → 0 ≤ uExt M u m ∧ uExt M u m ≤ 1 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨(ih (by omega)).1.trans (hstep ⟨m, by omega⟩), ?_⟩
      by_cases hlt : m + 1 < M
      · rw [uExt_succ u ⟨m, by omega⟩]; exact ((mem_uGrid_iff.mp hu).2 ⟨m, by omega⟩).2
      · rw [show m + 1 = M by omega, uExt_M hM1]
  have h0_eq : uExt M u 1 = optExp d M β K + oracleExponent d M β (α ⟨0, hM1⟩) := by
    have h0 := hact ⟨0, hM1⟩
    by_cases htop : α ⟨0, hM1⟩ = ⊤
    · rw [htop, etaBranch_zero_top hM1 β u, oracleExponent_top, EReal.coe_zero, sub_zero] at h0
      rw [htop, oracleExponent_top, add_zero]
      exact EReal.coe_eq_coe_iff.mp h0
    · rw [etaBranch_of_ne_top _ _ htop, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
        etaBranchOfGamma_def, uExt_zero, mul_zero, sub_zero] at h0
      linarith
  have hopt_lt1 : optExp d M β K < 1 := by
    have h1 := ((mem_uGridInterior_iff.mp hu_int).2 ⟨0, by omega⟩).2
    rw [← uExt_one hM] at h1
    linarith [oracleExponent_nonneg_of_mem hd (M := M) hβ0 (hK_sub (hαK ⟨0, hM1⟩))]
  have hpos_eq : ∀ i : Fin M, 1 ≤ i.val → α i ≠ ⊤ ∧ batchGamma d β (α i) ∈ gammaInterval d β ∧
      uExt M u (i.val + 1) - batchGamma d β (α i) * uExt M u i.val =
        optExp d M β K + oracleExponent d M β (α i) := fun i hi ↦ by
    have hne : α i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hα_sub i hi)
    have hg := batchGamma_mem_gammaInterval hd hβ0 (hα_sub i hi)
    have hi_act := hact i
    rw [etaBranch_of_ne_top _ _ hne, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
      etaBranchOfGamma_def] at hi_act
    exact ⟨hne, hg, by linarith⟩
  refine ⟨hopt_lt1, h0_eq, hpos_eq, fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [uExt_zero, sub_zero, h0_eq]
    linarith [oracleExponent_nonneg_of_mem hd (M := M) hβ0 (hK_sub (hαK ⟨0, hM1⟩))]
  · obtain ⟨hne, hg_mem, hrec⟩ := hpos_eq ⟨k, hk⟩ hk1
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hg_mem
    set γ := batchGamma d β (α ⟨k, hk⟩)
    have h1g_pos : 0 < 1 - γ := sub_pos.mpr hγ_Ioo.2
    have hden_pos : 0 < 1 - γ ^ M := sub_pos.mpr (pow_lt_one₀ hγ_Ioo.1.le hγ_Ioo.2 (by omega))
    have hden_le : 1 - γ ^ M ≤ 1 := sub_le_self 1 (pow_nonneg hγ_Ioo.1.le M)
    have hh_ge : 1 - γ ≤ hFun M γ := by
      rw [hFun_def]; calc 1 - γ = (1 - γ) / 1 := (div_one _).symm
        _ ≤ (1 - γ) / (1 - γ ^ M) := div_le_div_of_nonneg_left h1g_pos.le hden_pos hden_le
    have hor : oracleExponent d M β (α ⟨k, hk⟩) = hFun M γ := by
      rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hmul_le : (1 - γ) * uExt M u k ≤ 1 - γ :=
      mul_le_of_le_one_right h1g_pos.le (hu_bnd k hk.le).2
    change uExt M u (k + 1) - γ * uExt M u k = optExp d M β K + oracleExponent d M β (α ⟨k, hk⟩)
      at hrec
    linarith

theorem uExt_mono_of_uGrid {M : ℕ} (hM : 1 ≤ M) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    uExt M u a ≤ uExt M u b := by
  have hstep := (mem_uGrid_iff_uExt_le hM).mp hu
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction c with
  | zero => simp
  | succ c ih => exact (ih (by omega) (by omega)).trans (hstep ⟨a + c, by omega⟩)

private lemma sixteen_le_rpow_optExp {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hHor : GenHorizonCond d M T β K) : (16 : ℝ) ≤ (T : ℝ) ^ optExp d M β K := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : (16 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
  have hexp : (1 : ℝ) ≤ 2 * β + (d : ℝ) := by linarith
  have h1 : (16 : ℝ) ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) := by
    calc (16 : ℝ) = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 16).symm
      _ ≤ (16 : ℝ) ^ (2 * β + (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  exact h1.trans hHor

theorem four_mul_sq_le_of_genHorizonCond {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) : 4 * (M : ℝ) ^ 2 ≤ (T : ℝ) := by
  have h16 := sixteen_le_rpow_optExp hd hM hβ0 hHor
  have hT_pos : 0 < (T : ℝ) := by
    by_contra h0
    have hT0 : (T : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg T)
    rw [hT0, Real.zero_rpow hψ_pos.ne'] at h16; linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by
    by_contra hlt; have hle1 : (T : ℝ) ≤ 1 := (not_le.mp hlt).le
    linarith [Real.rpow_le_one hT_pos.le hle1 hψ_pos.le]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : (1 : ℝ) ≤ 2 * β + (d : ℝ) := by linarith
  have h4M_ge1 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
  calc 4 * (M : ℝ) ^ 2 = ((4 : ℝ) * (M : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h4M_ge1 hexp
    _ ≤ (T : ℝ) ^ optExp d M β K := hHor
    _ ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hψ_lt.le
    _ = T := Real.rpow_one _

theorem M_le_T_of_genHorizonCond {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) : M ≤ T := by
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact_mod_cast (by nlinarith : (M : ℝ) ≤ T)

theorem genCut_le_two_mul_rpow {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) {k : ℕ} (hk : k < M) :
    (genCut M T u k : ℝ) ≤ 2 * (T : ℝ) ^ uExt M u k := by
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hu0 : 0 ≤ uExt M u k := by
    simpa [uExt_zero] using uExt_mono_of_uGrid (by omega) hu (Nat.zero_le k) hk.le
  have h1 : 1 ≤ (T : ℝ) ^ uExt M u k := Real.one_le_rpow hT1 hu0
  rw [genCut_def]; split_ifs with hk0
  · simp only [Nat.cast_zero]; exact mul_nonneg (by norm_num) (zero_le_one.trans h1)
  · linarith [Nat.ceil_lt_add_one (a := (T : ℝ) ^ uExt M u k) (by linarith)]

private lemma genCut_ge_rpow {M T : ℕ} (hM : 2 ≤ M) (u : EuclideanSpace ℝ (Fin (M - 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (T : ℝ) ^ uExt M u k ≤ (genCut M T u k : ℝ) := by
  rw [genCut_def, ite_eq_right_iff.mpr (by omega)]
  by_cases hlt : k < M
  · rw [ite_eq_left_iff.mpr (by omega)]; exact Nat.le_ceil _
  · have hk_eq : k = M := by omega
    subst hk_eq; rw [ite_eq_right_iff.mpr (by omega), uExt_M (by omega), Real.rpow_one]

theorem half_rpow_le_genCut_sub {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) {k : ℕ} (hk : k < M)
    (hgap : optExp d M β K ≤ uExt M u (k + 1) - uExt M u k) :
    (1 / 2 : ℝ) * (T : ℝ) ^ uExt M u (k + 1) ≤
      ((genCut M T u (k + 1) - genCut M T u k : ℕ) : ℝ) := by
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have h16_gap : (16 : ℝ) ≤ (T : ℝ) ^ (uExt M u (k + 1) - uExt M u k) :=
    (sixteen_le_rpow_optExp hd hM hβ0 hHor).trans (Real.rpow_le_rpow_of_exponent_le hT1 hgap)
  have hratio : 16 * (T : ℝ) ^ uExt M u k ≤ (T : ℝ) ^ uExt M u (k + 1) := by
    calc 16 * (T : ℝ) ^ uExt M u k
        ≤ (T : ℝ) ^ (uExt M u (k + 1) - uExt M u k) * (T : ℝ) ^ uExt M u k :=
          mul_le_mul_of_nonneg_right h16_gap (Real.rpow_nonneg hT_pos.le _)
      _ = (T : ℝ) ^ uExt M u (k + 1) := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
  have hhi : (T : ℝ) ^ uExt M u (k + 1) ≤ (genCut M T u (k + 1) : ℝ) :=
    genCut_ge_rpow hM u (by omega) hk
  have hlo : (genCut M T u k : ℝ) ≤ (1 / 8 : ℝ) * (T : ℝ) ^ uExt M u (k + 1) := by
    linarith [genCut_le_two_mul_rpow hd hM hβ0 hu hψ_pos hψ_lt hHor hk]
  have hpow_pos : 0 < (T : ℝ) ^ uExt M u (k + 1) := Real.rpow_pos_of_pos hT_pos _
  have hlt_nat : genCut M T u k ≤ genCut M T u (k + 1) := by
    exact_mod_cast (by linarith : (genCut M T u k : ℝ) ≤ (genCut M T u (k + 1) : ℝ))
  rw [Nat.cast_sub hlt_nat]; linarith

theorem monotone_genCut {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hgap : ∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k) :
    Monotone (genCut M T u) := by
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hstep (k : ℕ) (hk : k < M) : genCut M T u k ≤ genCut M T u (k + 1) := by
    have hsub := half_rpow_le_genCut_sub hd hM hβ0 hu hψ_pos hψ_lt hHor hk (hgap k hk)
    have hu0 : 0 ≤ uExt M u (k + 1) := by
      simpa [uExt_zero] using uExt_mono_of_uGrid (by omega) hu (Nat.zero_le (k + 1)) hk
    have hpow : (1 : ℝ) ≤ (T : ℝ) ^ uExt M u (k + 1) := Real.one_le_rpow hT1 hu0
    by_contra hlt; push Not at hlt
    have h0 : genCut M T u (k + 1) - genCut M T u k = 0 := by omega
    rw [h0, Nat.cast_zero] at hsub; linarith
  have hmono_on : ∀ a b : ℕ, a ≤ b → b ≤ M → genCut M T u a ≤ genCut M T u b := by
    intro a b hab hbM; obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction c with
    | zero => simp
    | succ c ih => exact (ih (by omega) (by omega)).trans (hstep (a + c) (by omega))
  intro a b hab
  by_cases hb : b ≤ M
  · exact hmono_on a b hab hb
  · have hM1 : 1 ≤ M := by omega
    rw [genCut_of_ge hM1 u (le_of_not_ge hb)]
    by_cases ha : a ≤ M
    · exact (hmono_on a M ha le_rfl).trans_eq (genCut_M hM1 u)
    · rw [genCut_of_ge hM1 u (le_of_not_ge ha)]

private lemma sixty_four_mul_sq_le_genTargetInvWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {β : ℝ} (hβ0 : 0 < β) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (hgap0 : optExp d M β K ≤ uExt M u 1 - uExt M u 0)
    {m : Fin M} (hm : 1 ≤ m.val) :
    64 * (M : ℝ) ^ 2 ≤ genTargetInvWidth d M T β u m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM5 : (1 : ℝ) ≤ (M : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hu_ge : optExp d M β K ≤ uExt M u m.val := by
    rw [uExt_zero, sub_zero] at hgap0
    exact hgap0.trans (uExt_mono_of_uGrid (by omega) hu hm (by omega))
  have hbase : ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤
      (M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u m.val :=
    hHor.trans ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu_ge).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hT_pos.le _) hM5))
  have hrpow := Real.rpow_le_rpow (by positivity) hbase (one_div_nonneg.mpr hden_pos.le)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hden_pos.ne', Real.rpow_one] at hrpow
  rw [genTargetInvWidth_def]; linarith

theorem genTargetInvWidth_le_invCellWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {m : Fin M} (hm : 1 ≤ m.val) :
    genTargetInvWidth d M T β u m ≤ ((genStripeLayout d M T hd hM β u).cellWidth m)⁻¹ := by
  have hm0 : m.val ≠ 0 := by omega
  have hden_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [genStripeLayout_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
    splitStripeSpec_subdiv, inv_inv, Nat.cast_mul, genSubdiv_def]
  simp only [hm0, ↓reduceIte, Nat.cast_max, Nat.cast_one]
  calc genTargetInvWidth d M T β u m
      = ((2 * (M - 1) : ℕ) : ℝ) *
          (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)) := by
        field_simp [hden_pos.ne']
    _ ≤ ((2 * (M - 1) : ℕ) : ℝ) *
          max 1 (Nat.ceil (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) :=
        mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (le_max_right _ _)) hden_pos.le

theorem invCellWidth_le_two_mul_genTargetInvWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {β : ℝ} (hβ0 : 0 < β) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (hgap0 : optExp d M β K ≤ uExt M u 1 - uExt M u 0)
    {m : Fin M} (hm : 1 ≤ m.val) :
    ((genStripeLayout d M T hd hM β u).cellWidth m)⁻¹ ≤ 2 * genTargetInvWidth d M T β u m := by
  have hm0 : m.val ≠ 0 := by omega
  have hden_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  have h64 := sixty_four_mul_sq_le_genTargetInvWidth hd hM hβ0 hu hψ_pos hψ_lt hHor hgap0 hm
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hden_le : ((2 * (M - 1) : ℕ) : ℝ) ≤ genTargetInvWidth d M T β u m := by
    have h1 : ((2 * (M - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M)
    nlinarith
  have hx1 : 1 ≤ genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ) :=
    (one_le_div hden_pos).mpr hden_le
  have hceil_ge1 : 1 ≤ Nat.ceil (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)) :=
    Nat.ceil_pos.mpr (by linarith)
  have hceil_lt := Nat.ceil_lt_add_one
    (a := genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)) (by linarith)
  rw [genStripeLayout_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
    splitStripeSpec_subdiv, inv_inv, Nat.cast_mul, genSubdiv_def]
  simp only [hm0, ↓reduceIte, max_eq_right hceil_ge1]
  calc ((2 * (M - 1) : ℕ) : ℝ) *
        (Nat.ceil (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ)
      ≤ ((2 * (M - 1) : ℕ) : ℝ) *
          (2 * (genTargetInvWidth d M T β u m / ((2 * (M - 1) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hden_pos.le
    _ = 2 * genTargetInvWidth d M T β u m := by field_simp [hden_pos.ne']

theorem two_mul_genSubdiv_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K)
    (hgap : ∀ k : ℕ, k < M → optExp d M β K ≤ uExt M u (k + 1) - uExt M u k)
    (m₁ m₂ : Fin M) (hm₁ : 1 ≤ m₁.val) (hlt : m₁.val < m₂.val) :
    2 * genSubdiv d M T β u m₁ ≤ genSubdiv d M T β u m₂ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hu_gap : optExp d M β K ≤ uExt M u m₂.val - uExt M u m₁.val := by
    have hg := hgap m₁.val m₁.isLt
    linarith [uExt_mono_of_uGrid (by omega) hu (by omega : m₁.val + 1 ≤ m₂.val) (by omega)]
  have hrpow_T : (16 : ℝ) ^ (2 * β + (d : ℝ)) ≤ (T : ℝ) ^ (uExt M u m₂.val - uExt M u m₁.val) :=
    (Real.rpow_le_rpow (by norm_num) (by nlinarith) hden_pos.le).trans
      (hHor.trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu_gap))
  have hA_ratio : 16 * genTargetInvWidth d M T β u m₁ ≤ genTargetInvWidth d M T β u m₂ := by
    rw [genTargetInvWidth_def, genTargetInvWidth_def]
    have hpow_mul : (16 : ℝ) ^ (2 * β + (d : ℝ)) * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u m₁.val) ≤
        (M : ℝ) ^ 5 * (T : ℝ) ^ uExt M u m₂.val := by
      calc _ = (M : ℝ) ^ 5 * ((16 : ℝ) ^ (2 * β + (d : ℝ)) * (T : ℝ) ^ uExt M u m₁.val) := by
              ring
        _ ≤ (M : ℝ) ^ 5 * ((T : ℝ) ^ (uExt M u m₂.val - uExt M u m₁.val) *
              (T : ℝ) ^ uExt M u m₁.val) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_T (Real.rpow_nonneg hT_pos.le _)) (by positivity)
        _ = _ := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
    have hr := Real.rpow_le_rpow (by positivity) hpow_mul (one_div_nonneg.mpr hden_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hden_pos.ne', Real.rpow_one] at hr
    nlinarith
  have hden2_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  have h64 := sixty_four_mul_sq_le_genTargetInvWidth hd hM hβ0 hu hψ_pos hψ_lt hHor
    (hgap 0 (by omega)) hm₁
  have hden2_le : ((2 * (M - 1) : ℕ) : ℝ) ≤ genTargetInvWidth d M T β u m₁ := by
    have : ((2 * (M - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M)
    nlinarith
  have hx1 : 1 ≤ genTargetInvWidth d M T β u m₁ / ((2 * (M - 1) : ℕ) : ℝ) :=
    (one_le_div hden2_pos).mpr hden2_le
  have hceil1_ge : 1 ≤ Nat.ceil (genTargetInvWidth d M T β u m₁ / ((2 * (M - 1) : ℕ) : ℝ)) :=
    Nat.ceil_pos.mpr (by linarith)
  have hceil2_ge :
      2 * (Nat.ceil (genTargetInvWidth d M T β u m₁ / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) ≤
        (Nat.ceil (genTargetInvWidth d M T β u m₂ / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) := by
    have hdiv : 16 * (genTargetInvWidth d M T β u m₁ / ((2 * (M - 1) : ℕ) : ℝ)) ≤
        genTargetInvWidth d M T β u m₂ / ((2 * (M - 1) : ℕ) : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hA_ratio hden2_pos.le
    have hceil_lt := Nat.ceil_lt_add_one
      (a := genTargetInvWidth d M T β u m₁ / ((2 * (M - 1) : ℕ) : ℝ)) (by linarith)
    exact le_trans (by linarith) (Nat.le_ceil _)
  rw [genSubdiv_def, genSubdiv_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), max_eq_right hceil1_ge]
  exact le_trans (by exact_mod_cast hceil2_ge) (le_max_right 1 _)

theorem genCellWidth_rpow_neg_mul_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) {m : Fin M} (hm : 1 ≤ m.val) {e : ℝ} (he : 0 ≤ e) :
    (genStripeLayout d M T hd hM β u).cellWidth m ^ ((2 * β + (d : ℝ)) * e) ≤
      (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
        (T : ℝ) ^ (-uExt M u m.val * e) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hTu_pos : 0 < (T : ℝ) ^ uExt M u m.val := Real.rpow_pos_of_pos hT_pos _
  have hA_pos : 0 < genTargetInvWidth d M T β u m := by rw [genTargetInvWidth_def]; positivity
  have hw_pos := (genStripeLayout d M T hd hM β u).cellWidth_pos m
  have hw_le : (genStripeLayout d M T hd hM β u).cellWidth m ≤
      (genTargetInvWidth d M T β u m)⁻¹ := by
    rw [← inv_inv ((genStripeLayout d M T hd hM β u).cellWidth m)]
    exact (inv_le_inv₀ (inv_pos.mpr hw_pos) hA_pos).mpr
      (genTargetInvWidth_le_invCellWidth (T := T) hd hM β u hm)
  have hcw : (genStripeLayout d M T hd hM β u).cellWidth m ^ ((2 * β + (d : ℝ)) * e) ≤
      (genTargetInvWidth d M T β u m) ^ (-((2 * β + (d : ℝ)) * e)) := by
    calc _ ≤ (genTargetInvWidth d M T β u m)⁻¹ ^ ((2 * β + (d : ℝ)) * e) :=
          Real.rpow_le_rpow hw_pos.le hw_le (by positivity)
      _ = (genTargetInvWidth d M T β u m ^ ((2 * β + (d : ℝ)) * e))⁻¹ :=
          Real.inv_rpow hA_pos.le _
      _ = _ := (Real.rpow_neg hA_pos.le _).symm
  refine hcw.trans_eq ?_
  rw [genTargetInvWidth_def, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by positivity),
    show (1 / (2 * β + (d : ℝ))) * -((2 * β + (d : ℝ)) * e) = -e by field_simp [hden_pos.ne'],
    Real.mul_rpow (by positivity) hTu_pos.le, ← Real.rpow_natCast (M : ℝ) 5,
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hT_pos.le, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg _ (by ring))) (congrArg _ (by ring))

theorem sqrt_genCut_mul_cellWidth_pow_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hψ_pos : 0 < optExp d M β K) (hψ_lt : optExp d M β K < 1)
    (hHor : GenHorizonCond d M T β K) (k : Fin M) :
    √((genCut M T u k.val : ℝ) *
        (genStripeLayout d M T hd hM β u).cellWidth k ^ (2 * β + (d : ℝ))) ≤ 1 / (4 * (M : ℝ)) := by
  let S_lay := genStripeLayout d M T hd hM β u
  change √((genCut M T u k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ))) ≤ _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
  · rw [hk0, genCut_zero, Nat.cast_zero, zero_mul, Real.sqrt_zero]; positivity
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h4 := four_mul_sq_le_of_genHorizonCond hd hM hβ0 hψ_pos hψ_lt hHor
    have hT_pos : (0 : ℝ) < T := by nlinarith
    have hcw := genCellWidth_rpow_neg_mul_le hd hM hβ0 (u := u) hψ_pos hψ_lt hHor hk1 (e := 1)
      zero_le_one
    simp only [mul_one] at hcw
    have h16_le : (16 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ 1 / 16 := by
      rw [show (1 / 16 : ℝ) = (16 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hT_inv : (T : ℝ) ^ uExt M u k.val * (T : ℝ) ^ (-uExt M u k.val) = 1 := by
      rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
    have hM5 : (M : ℝ) ^ (-5 : ℝ) = ((M : ℝ) ^ 5)⁻¹ := by
      rw [Real.rpow_neg hM_pos.le]; norm_cast
    have hcut_le := genCut_le_two_mul_rpow hd hM hβ0 hu hψ_pos hψ_lt hHor k.isLt
    have hprod_le : (genCut M T u k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ)) ≤
        (1 / (4 * (M : ℝ))) ^ 2 := by
      calc (genCut M T u k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ))
          ≤ (2 * (T : ℝ) ^ uExt M u k.val) *
              ((16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
                (T : ℝ) ^ (-uExt M u k.val)) :=
            mul_le_mul hcut_le hcw (Real.rpow_nonneg (S_lay.cellWidth_pos k).le _) (by positivity)
        _ = 2 * (16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) := by
            calc _ = 2 * (16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
                  ((T : ℝ) ^ uExt M u k.val * (T : ℝ) ^ (-uExt M u k.val)) := by ring
              _ = _ := by rw [hT_inv, mul_one]
        _ ≤ 2 * (1 / 16 : ℝ) * ((M : ℝ) ^ 5)⁻¹ := by rw [← hM5]; gcongr
        _ ≤ (1 / (4 * (M : ℝ))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, ← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hM3 : (8 : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith
            nlinarith [sq_nonneg (M : ℝ)]
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))

end GeneralSchedule

/-! ### Fixed-grid determinism -/

section FixedGridDeterminism

private theorem batchStep_fst_eq {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (b : Fin M) (st : (Fin (M + 1) → ℕ) × ObsVec d T) :
    (batchStep pol seed ω b st).1 = Function.update st.1 b.succ (if b.val + 1 = M then T else
      min (T - (M - 1 - b.val)) (max (st.1 b.castSucc + 1)
        (pol.nextEnd b seed (maskObs (st.1 b.castSucc) st.2)))) := rfl

private lemma batchStep_fst_eq_of_isFixedGrid {d M T : ℕ} (pol : BatchedPolicy d M T)
    (hfix : pol.IsFixedGrid) (seed₁ seed₂ : PolicySeed T) (ω₁ ω₂ : SampleSpace d T)
    (b : Fin M) {st₁ st₂ : (Fin (M + 1) → ℕ) × ObsVec d T} (hgrid : st₁.1 = st₂.1) :
    (batchStep pol seed₁ ω₁ b st₁).1 = (batchStep pol seed₂ ω₂ b st₂).1 := by
  rw [batchStep_fst_eq, batchStep_fst_eq, hgrid]
  congr 1
  split_ifs with hlast
  · rfl
  · rw [hfix b seed₁ seed₂ (maskObs (st₂.1 b.castSucc) st₁.2)
      (maskObs (st₂.1 b.castSucc) st₂.2)]

/-- Every fixed-grid policy produces a sample-independent and seed-independent batch grid. -/
theorem runPolicy_grid_const_of_isFixedGrid {d M T : ℕ} (pol : BatchedPolicy d M T)
    (hfix : pol.IsFixedGrid) (seed₁ seed₂ : PolicySeed T) (ω₁ ω₂ : SampleSpace d T) :
    (runPolicy pol seed₁ ω₁).1 = (runPolicy pol seed₂ ω₂).1 := by
  let init : (Fin (M + 1) → ℕ) × ObsVec d T := (fun _ ↦ 0, fun _ ↦ (0, false, 0))
  let fold : PolicySeed T → SampleSpace d T → ∀ k ≤ M, (Fin (M + 1) → ℕ) × ObsVec d T :=
    fun seed ω k hk ↦
      Fin.foldl k (fun st (b : Fin k) ↦ batchStep pol seed ω ⟨b.val, lt_of_lt_of_le b.isLt hk⟩ st)
        init
  suffices ∀ (k : ℕ) (hk : k ≤ M), (fold seed₁ ω₁ k hk).1 = (fold seed₂ ω₂ k hk).1 from
    this M le_rfl
  intro k hk
  induction k with
  | zero => simp [fold, Fin.foldl_zero]
  | succ k ih =>
    have hgrid := ih (Nat.le_of_succ_le hk)
    dsimp only [fold]
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact batchStep_fst_eq_of_isFixedGrid pol hfix seed₁ seed₂ ω₁ ω₂ ⟨k, hk⟩ hgrid

/-- For any fixed-grid policy `pol`, a single deterministic bad-batch index `iStar : Fin M` holds
almost surely (in fact everywhere) under `mixFullLaw`. -/
theorem lemma_exist_i_fixed_grid {d M T : ℕ} (hM : 2 ≤ M) (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (hs : ∀ m, s m ≤ S_lay.numCells m)
    {cut : ℕ → ℕ} (hcutM : cut M = T) (pol : BatchedPolicy d M T) (hfix : pol.IsFixedGrid) :
    ∃ iStar : Fin M,
      1 / (2 * (M : ℝ)) ≤
        (mixFullLaw S_lay hβ0 hL s iStar T).real
          {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1} := by
  let seed₀ : PolicySeed T := fun _ ↦ 0
  let ω₀ : SampleSpace d T := fun _ ↦ (0, 0, 0)
  let g₀ := (runPolicy pol seed₀ ω₀).1
  have hlast : cut M ≤ g₀ (Fin.last M) := by
    dsimp only [g₀]
    rw [runPolicy_grid_last (by omega : 1 ≤ M) pol seed₀ ω₀, hcutM]
  obtain ⟨iStar, hbad⟩ := iUnion_badBatchEvent_grid_of_le (by omega : 1 ≤ M) hlast
  have huniv : {p : PolicySeed T × SampleSpace d T |
      badBatchEvent cut iStar (runPolicy pol p.1 p.2).1} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ by
      change badBatchEvent cut iStar (runPolicy pol p.1 p.2).1
      rwa [runPolicy_grid_const_of_isFixedGrid pol hfix p.1 seed₀ p.2 ω₀]
  have := isProbabilityMeasure_mixFullLaw S_lay hβ0 hL s hs iStar T
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hle : 1 / (2 * (M : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * M)
  refine ⟨iStar, hle.trans_eq ?_⟩
  rw [huniv]; simp

end FixedGridDeterminism

end Papers.arxiv_2511_03708
