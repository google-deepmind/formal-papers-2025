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

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2511_03708.Variational.GeomPoly

/-!
# Variational Objective, Convexity, Existence, and Strict Positivity

Defines the exponent-grid domain `uGrid M`, its interior `uGridInterior M`, the variational payoff
`payoff`, the worst-case exponent objective `psiObj`, and the optimal regret-inflation exponent
`optExp` (`Section 3.1`, `Section 3.3`, and `Appendix B` of `arXiv:2511.03708v2`). Establishes
convexity, continuity, minimizer existence on `uGrid M`, and strict positivity `0 < optExp` when
`#K ≥ 2`.

## Main declarations

- `Papers.arxiv_2511_03708.uGrid`, `Papers.arxiv_2511_03708.uGridInterior`,
  `Papers.arxiv_2511_03708.mem_interior_uGrid_iff`
- `Papers.arxiv_2511_03708.uExt`, `Papers.arxiv_2511_03708.etaBranchOfGamma`,
  `Papers.arxiv_2511_03708.etaBranch`, `Papers.arxiv_2511_03708.payoff`,
  `Papers.arxiv_2511_03708.psiObj`, `Papers.arxiv_2511_03708.psiStd`,
  `Papers.arxiv_2511_03708.optExp`, `Papers.arxiv_2511_03708.optExpStd`
- `Papers.arxiv_2511_03708.convexOn_psiObj`, `Papers.arxiv_2511_03708.continuous_psiObj`,
  `Papers.arxiv_2511_03708.exists_isMinOn_psiObj`,
  `Papers.arxiv_2511_03708.optExp_pos_of_nontrivial`,
  `Papers.arxiv_2511_03708.optExpStd_pos`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 3.1: variational problem on `U_M × K`.
- Section 3.3 (`Proposition 3` part 1, `main.tex:561–574`: convexity, existence, strict positivity)
  and Appendix B (`Convexity`, `Existence of minimizer`, `Positive optimal value`).

## Formalization Notes

None.
-/

public section

open Optimization Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_03708

/-! ### Exponent grid, payoff, variational objective, convexity, and existence -/

section VariationalProblem

/-- Extended grid coordinates `(0, u_1, ..., u_{M-1}, 1)` on `ℕ → ℝ`. -/
def uExt (M : ℕ) (u : EuclideanSpace ℝ (Fin (M - 1))) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if hk : k - 1 < M - 1 then u ⟨k - 1, hk⟩
  else 1

@[simp, grind =]
theorem uExt_zero (M : ℕ) (u : EuclideanSpace ℝ (Fin (M - 1))) : uExt M u 0 = 0 := by
  simp [uExt]

@[simp, grind =]
theorem uExt_succ {M : ℕ} (u : EuclideanSpace ℝ (Fin (M - 1))) (i : Fin (M - 1)) :
    uExt M u (i.val + 1) = u i := by
  simp [uExt, i.isLt]

theorem uExt_one {M : ℕ} (hM : 2 ≤ M) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    uExt M u 1 = u ⟨0, by omega⟩ :=
  uExt_succ u ⟨0, by omega⟩

@[simp, grind =]
theorem uExt_M {M : ℕ} (hM : 1 ≤ M) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    uExt M u M = 1 := by
  have h1 : M ≠ 0 := by omega
  simp [uExt, h1]

/-- The feasible exponent grid `U_M = {u ∈ ℝ^{M-1} | 0 ≤ u_1 ≤ ... ≤ u_{M-1} ≤ 1}`. -/
def uGrid (M : ℕ) : Set (EuclideanSpace ℝ (Fin (M - 1))) :=
  {u | Monotone u ∧ ∀ i : Fin (M - 1), 0 ≤ u i ∧ u i ≤ 1}

/-- The interior `U_M° = {u ∈ ℝ^{M-1} | 0 < u_1 < ... < u_{M-1} < 1}`. -/
def uGridInterior (M : ℕ) : Set (EuclideanSpace ℝ (Fin (M - 1))) :=
  {u | StrictMono u ∧ ∀ i : Fin (M - 1), 0 < u i ∧ u i < 1}

theorem mem_uGrid_iff {M : ℕ} {u : EuclideanSpace ℝ (Fin (M - 1))} :
    u ∈ uGrid M ↔ Monotone u ∧ ∀ i : Fin (M - 1), 0 ≤ u i ∧ u i ≤ 1 := Iff.rfl

theorem mem_uGridInterior_iff {M : ℕ} {u : EuclideanSpace ℝ (Fin (M - 1))} :
    u ∈ uGridInterior M ↔ StrictMono u ∧ ∀ i : Fin (M - 1), 0 < u i ∧ u i < 1 := Iff.rfl

theorem uGridInterior_subset_uGrid (M : ℕ) : uGridInterior M ⊆ uGrid M :=
  fun _ ⟨hs, hb⟩ ↦ ⟨hs.monotone, fun i ↦ ⟨(hb i).1.le, (hb i).2.le⟩⟩

theorem convex_uGrid (M : ℕ) : Convex ℝ (uGrid M) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have := hu.1 hij; have := hv.1 hij
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · have := hu.2 i; have := hv.2 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith

theorem isCompact_uGrid (M : ℕ) : IsCompact (uGrid M) := by
  have heq : uGrid M = {u : EuclideanSpace ℝ (Fin (M - 1)) | ∀ i j, i ≤ j → u i ≤ u j} ∩
      ⋂ i : Fin (M - 1), {u | u i ∈ Set.Icc (0 : ℝ) 1} := by
    ext u; simp [mem_uGrid_iff, Monotone]
  rw [heq]
  have hclosed1 : IsClosed {u : EuclideanSpace ℝ (Fin (M - 1)) | ∀ i j, i ≤ j → u i ≤ u j} := by
    rw [show {u : EuclideanSpace ℝ (Fin (M - 1)) | ∀ i j, i ≤ j → u i ≤ u j} =
        ⋂ (i : Fin (M - 1)) (j : Fin (M - 1)) (_ : i ≤ j), {u | u i ≤ u j} by ext; simp]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin (M - 1) ↦ ℝ) i)
      (PiLp.continuous_apply 2 (fun _ : Fin (M - 1) ↦ ℝ) j)
  have hclosed2 : IsClosed (⋂ i : Fin (M - 1),
      {u : EuclideanSpace ℝ (Fin (M - 1)) | u i ∈ Set.Icc (0 : ℝ) 1}) :=
    isClosed_iInter fun i ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin (M - 1) ↦ ℝ) i)
  refine Metric.isCompact_of_isClosed_isBounded (hclosed1.inter hclosed2) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (M - 1)))]
  refine ⟨√((M - 1 : ℕ) : ℝ), fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  calc √(∑ i : Fin (M - 1), ‖u i‖ ^ 2)
      ≤ √(∑ _ : Fin (M - 1), (1 : ℝ)) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        have h : u i ∈ Set.Icc (0 : ℝ) 1 := Set.mem_iInter.1 hu.2 i
        rw [Real.norm_of_nonneg h.1, sq_le_one_iff_abs_le_one, abs_of_nonneg h.1]
        exact h.2
    _ = √((M - 1 : ℕ) : ℝ) := by simp

theorem nonempty_uGrid (M : ℕ) : (uGrid M).Nonempty :=
  ⟨(0 : EuclideanSpace ℝ (Fin (M - 1))), ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Every point of `uGridInterior M` belongs to `interior (uGrid M)`. -/
theorem uGridInterior_subset_interior_uGrid {M : ℕ} (hM : 2 ≤ M) :
    uGridInterior M ⊆ interior (uGrid M) := by
  intro u ⟨hs, hb⟩
  have hpos_i (i : Fin (M - 1)) : 0 < u i := (hb i).1
  have hlt1_i (i : Fin (M - 1)) : u i < 1 := (hb i).2
  let gaps : Finset ℝ := insert (u ⟨0, by omega⟩) (insert (1 - u ⟨M - 2, by omega⟩)
    (Finset.image (fun i : Fin (M - 2) ↦
      u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) Finset.univ))
  have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let r : ℝ := gaps.min' hgaps_ne / 3
  have hr_pos : 0 < r := by
    refine div_pos ((Finset.lt_min'_iff _ hgaps_ne).2 fun g hg ↦ ?_) (by norm_num)
    simp only [gaps, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with rfl | rfl | ⟨i, rfl⟩
    · exact hpos_i _
    · linarith [hlt1_i ⟨M - 2, by omega⟩]
    · exact sub_pos.mpr (hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  refine mem_interior.mpr ⟨Metric.ball u r, fun v hv ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr_pos⟩
  have hcoord (i : Fin (M - 1)) : |v i - u i| < r := by
    calc |v i - u i| = ‖(v - u) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) i
      _ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hr_le_min (g : ℝ) (hg : g ∈ gaps) : 3 * r ≤ g := by
    have := Finset.min'_le gaps g hg; dsimp only [r]; linarith
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hgap : 3 * r ≤ u j - u i := by
        have hstep : 3 * r ≤ u ⟨i.val + 1, by omega⟩ - u i :=
          hr_le_min _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩)))
        have hmono : u ⟨i.val + 1, by omega⟩ ≤ u j := hs.monotone (Fin.mk_le_mk.mpr hlt)
        linarith
      linarith [(abs_lt.1 (hcoord i)).2, (abs_lt.1 (hcoord j)).1]
  · have h0 : 3 * r ≤ u i := by
      have hgap0 : 3 * r ≤ u ⟨0, by omega⟩ := hr_le_min _ (Finset.mem_insert_self _ _)
      exact hgap0.trans (hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
    have h1 : 3 * r ≤ 1 - u i := by
      have hgap1 : 3 * r ≤ 1 - u ⟨M - 2, by omega⟩ :=
        hr_le_min _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hmono : u i ≤ u ⟨M - 2, by omega⟩ :=
        hs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    have hci := abs_lt.1 (hcoord i)
    constructor <;> linarith

/-- Every point of `interior (uGrid M)` belongs to `uGridInterior M`. -/
theorem interior_uGrid_subset_uGridInterior {M : ℕ} (_hM : 2 ≤ M) :
    interior (uGrid M) ⊆ uGridInterior M := by
  intro u hu
  have hu_mem : u ∈ uGrid M := interior_subset hu
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  obtain ⟨r, hr_pos, hball⟩ := hu
  let δ : ℝ := r / (2 * √((M - 1 : ℕ) : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hpert (v : EuclideanSpace ℝ (Fin (M - 1))) (hv : ∀ i, |v i - u i| ≤ δ) : v ∈ uGrid M := by
    refine hball (Metric.mem_ball.2 ?_)
    rw [dist_eq_norm]
    calc ‖v - u‖ ≤ √((M - 1 : ℕ) : ℝ) * ‖(WithLp.equiv 2 _) (v - u)‖ := by
          simpa [toEuclidean_def] using
            euclideanNorm_le_sqrt_mul_norm ((WithLp.equiv 2 _) (v - u))
      _ ≤ √((M - 1 : ℕ) : ℝ) * δ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
          intro i; simpa [Real.norm_eq_abs] using hv i
      _ < r := by
          dsimp only [δ]
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith [Real.sqrt_nonneg ((M - 1 : ℕ) : ℝ)]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_contra hle; push Not at hle
    have heq : u i = u j := le_antisymm (hu_mem.1 hij.le) hle
    let v : EuclideanSpace ℝ (Fin (M - 1)) :=
      (WithLp.equiv 2 _).symm fun k ↦ if k = i then u k + δ else u k
    have hv : v ∈ uGrid M := hpert v fun k ↦ by
      by_cases hk : k = i <;> simp [v, hk, abs_of_pos hδ_pos, hδ_pos.le]
    have hmono := hv.1 hij.le
    have hne : j ≠ i := hij.ne'
    have hvi : v i = u i + δ := by simp [v]
    have hvj : v j = u j := by simp [v, hne]
    rw [hvi, hvj, heq] at hmono
    linarith
  · constructor
    · by_contra h0; push Not at h0
      have heq0 : u i = 0 := le_antisymm h0 (hu_mem.2 i).1
      let v : EuclideanSpace ℝ (Fin (M - 1)) :=
        (WithLp.equiv 2 _).symm fun k ↦ if k = i then -δ else u k
      have hv := (hpert v fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [v, heq0, abs_of_pos hδ_pos]
        · simp [v, hk, hδ_pos.le]).2 i
      have hvi : v i = -δ := by simp [v]
      rw [hvi] at hv
      linarith
    · by_contra h1; push Not at h1
      have heq1 : u i = 1 := le_antisymm (hu_mem.2 i).2 h1
      let v : EuclideanSpace ℝ (Fin (M - 1)) :=
        (WithLp.equiv 2 _).symm fun k ↦ if k = i then 1 + δ else u k
      have hv := (hpert v fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [v, heq1, abs_of_pos hδ_pos]
        · simp [v, hk, hδ_pos.le]).2 i
      have hvi : v i = 1 + δ := by simp [v]
      rw [hvi] at hv
      linarith

/-- Characterization of `interior (uGrid M)` (`2 ≤ M`). -/
theorem mem_interior_uGrid_iff {M : ℕ} (hM : 2 ≤ M) {u : EuclideanSpace ℝ (Fin (M - 1))} :
    u ∈ interior (uGrid M) ↔ StrictMono u ∧ ∀ i : Fin (M - 1), 0 < u i ∧ u i < 1 :=
  ⟨fun hu ↦ interior_uGrid_subset_uGridInterior hM hu,
   fun hu ↦ uGridInterior_subset_interior_uGrid hM hu⟩

/-- Linear branch `η_i(u, γ) = u_i - γ u_{i-1}` (`u_0 = 0, u_M = 1`). -/
def etaBranchOfGamma (M : ℕ) (i : Fin M) (u : EuclideanSpace ℝ (Fin (M - 1))) (g : ℝ) : ℝ :=
  uExt M u (i.val + 1) - g * uExt M u i.val

/-- Definitional formula for `etaBranchOfGamma`. -/
theorem etaBranchOfGamma_def (M : ℕ) (i : Fin M) (u : EuclideanSpace ℝ (Fin (M - 1))) (g : ℝ) :
    etaBranchOfGamma M i u g = uExt M u (i.val + 1) - g * uExt M u i.val := by rfl

/-- Variational payoff branch `η_i(u, α)` in `EReal`:
`η_1(u, α) = u_1` for all `α` (including `α = ⊤`), `η_i(u, α) = u_i - γ(α) u_{i-1}` for finite
`α < ∞`, and `η_i(u, ∞) = -∞` (`⊥ : EReal`) for `i ≥ 2` (`1 ≤ i.val`), matching
`γ(∞) = ∞` and `Ψ_M(u, ∞) = u_1`. -/
noncomputable def etaBranch (d M : ℕ) (β : ℝ) (i : Fin M)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (α : ℝ≥0∞) : EReal :=
  if α = ⊤ then
    if i.val = 0 then (uExt M u 1 : EReal) else ⊥
  else (etaBranchOfGamma M i u (batchGamma d β α) : EReal)

/-- Definitional formula for `etaBranch`. -/
theorem etaBranch_def (d M : ℕ) (β : ℝ) (i : Fin M)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (α : ℝ≥0∞) :
    etaBranch d M β i u α =
      if α = ⊤ then
        if i.val = 0 then (uExt M u 1 : EReal) else ⊥
      else (etaBranchOfGamma M i u (batchGamma d β α) : EReal) := by rfl

theorem etaBranch_zero_top {d M : ℕ} (hM : 0 < M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    etaBranch d M β ⟨0, hM⟩ u ⊤ = (uExt M u 1 : EReal) := by
  simp [etaBranch]

@[simp]
theorem etaBranch_top_of_zero {d M : ℕ} {β : ℝ} {i : Fin M} (hi : i.val = 0)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    etaBranch d M β i u ⊤ = (uExt M u 1 : EReal) := by
  simp [etaBranch, hi]

@[simp]
theorem etaBranch_top_of_pos {d M : ℕ} {β : ℝ} {i : Fin M} (hi : 1 ≤ i.val)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    etaBranch d M β i u ⊤ = ⊥ := by
  have hne : i.val ≠ 0 := by omega
  simp [etaBranch, hne]

@[simp]
theorem etaBranch_zero {d M : ℕ} (hM : 0 < M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (α : ℝ≥0∞) :
    etaBranch d M β ⟨0, hM⟩ u α = (uExt M u 1 : EReal) := by
  by_cases hα : α = ⊤
  · subst hα; simp [etaBranch]
  · simp [etaBranch, etaBranchOfGamma, hα]

theorem etaBranch_of_ne_top {d M : ℕ} {β : ℝ} (i : Fin M)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    etaBranch d M β i u α = (etaBranchOfGamma M i u (batchGamma d β α) : EReal) := by
  simp [etaBranch, hα]

/-- Variational payoff `Ψ_M(u, α)`. -/
noncomputable def payoff (d M : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (α : ℝ≥0∞) : ℝ :=
  if α = ⊤ then uExt M u 1
  else if hM : 0 < M then
    (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β α)) - hFun M (batchGamma d β α)
  else 0

@[simp]
theorem payoff_top {d M : ℕ} {β : ℝ} (u : EuclideanSpace ℝ (Fin (M - 1))) :
    payoff d M β u ⊤ = uExt M u 1 := by
  simp [payoff]

/-- Explicit formula for `payoff` when `α ≠ ⊤`. -/
theorem payoff_eq_of_ne_top {d M : ℕ} (hM : 0 < M) {β : ℝ}
    {u : EuclideanSpace ℝ (Fin (M - 1))} {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    payoff d M β u α =
      (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β α)) - hFun M (batchGamma d β α) := by
  simp [payoff, hα, hM]

/-- Exact `EReal` representation `Ψ_M(u, α) = max_i η_i(u, α) - h_M(α)` valid for all
`α ∈ [0, ∞]`. -/
theorem coe_payoff_eq_sup'_etaBranch_sub {d M : ℕ} (hM : 0 < M) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (α : ℝ≥0∞) :
    (payoff d M β u α : EReal) =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i : Fin M ↦ etaBranch d M β i u α) -
        (oracleExponent d M β α : EReal) := by
  by_cases hα : α = ⊤
  · subst hα
    rw [payoff_top, oracleExponent_top, EReal.coe_zero, sub_zero]
    symm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [etaBranch_top_of_zero hi]
      · rw [etaBranch_top_of_pos hi]
        exact bot_le
    · calc (uExt M u 1 : EReal) = etaBranch d M β ⟨0, hM⟩ u ⊤ := (etaBranch_zero_top hM β u).symm
        _ ≤ Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
            (fun i : Fin M ↦ etaBranch d M β i u ⊤) :=
          Finset.le_sup' (f := fun i : Fin M ↦ etaBranch d M β i u ⊤) (Finset.mem_univ ⟨0, hM⟩)
  · rw [payoff_eq_of_ne_top hM hα, EReal.coe_sub, oracleExponent_def,
      ite_eq_right_iff.mpr fun h ↦ (hα h).elim]
    congr 1
    simp_rw [etaBranch_of_ne_top _ _ hα]
    exact Finset.apply_sup'_eq_sup'_comp ⟨⟨0, hM⟩, Finset.mem_univ _⟩ ((↑) : ℝ → EReal)
      (fun x y ↦ EReal.coe_strictMono.monotone.map_sup x y)

/-- Single affine branch function on parameter space `Fin M × ℝ≥0∞` for `CompactDanskinSubdiff`. -/
noncomputable def branchPayoff (d M : ℕ) (β : ℝ) (p : Fin M × ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin (M - 1))) : ℝ :=
  (etaBranch d M β p.1 u p.2).toReal - oracleExponent d M β p.2

/-- Definitional formula for `branchPayoff`. -/
theorem branchPayoff_def (d M : ℕ) (β : ℝ) (p : Fin M × ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    branchPayoff d M β p u =
      (etaBranch d M β p.1 u p.2).toReal - oracleExponent d M β p.2 := by rfl

/-- Compact parameter subset of `Fin M × ℝ≥0∞` corresponding to `K`. -/
def paramSet (M : ℕ) (hM : 1 ≤ M) (K : Set ℝ≥0∞) : Set (Fin M × ℝ≥0∞) :=
  ((Set.univ : Set (Fin M)) ×ˢ (K \ {⊤})) ∪ ({⟨0, hM⟩} ×ˢ (K ∩ {⊤}))

/-- Definitional formula for `paramSet`. -/
theorem paramSet_def (M : ℕ) (hM : 1 ≤ M) (K : Set ℝ≥0∞) :
    paramSet M hM K =
      ((Set.univ : Set (Fin M)) ×ˢ (K \ {⊤})) ∪ ({⟨0, hM⟩} ×ˢ (K ∩ {⊤})) := by rfl

/-- On `paramSet M hM K`, `branchPayoff` lifts faithfully to `etaBranch - oracleExponent` in
`EReal` (no branch has value `⊥` on `paramSet M hM K`). -/
theorem coe_branchPayoff_of_mem_paramSet {d M : ℕ} {hM : 1 ≤ M} {β : ℝ} {K : Set ℝ≥0∞}
    {p : Fin M × ℝ≥0∞} (hp : p ∈ paramSet M hM K) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    (branchPayoff d M β p u : EReal) =
      etaBranch d M β p.1 u p.2 - (oracleExponent d M β p.2 : EReal) := by
  rw [branchPayoff_def, EReal.coe_sub]
  congr 1
  rcases hp with ⟨_, _, hptop⟩ | ⟨hp1, _, hptop⟩
  · have hne : p.2 ≠ ⊤ := by simpa using hptop
    rw [etaBranch_of_ne_top _ _ hne, EReal.toReal_coe]
  · have hp1' : p.1 = ⟨0, hM⟩ := Set.mem_singleton_iff.1 hp1
    have hp2' : p.2 = ⊤ := Set.mem_singleton_iff.1 hptop
    rw [hp1', hp2', etaBranch_zero_top hM β u, EReal.toReal_coe]

/-- Objective function `ψ_{M, K}(u) = sup_{α ∈ K} Ψ_M(u, α)`. -/
noncomputable def psiObj (d M : ℕ) (β : ℝ) (K : Set ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin (M - 1))) : ℝ :=
  sSup ((fun α ↦ payoff d M β u α) '' K)

/-- Definitional formula for `psiObj`. -/
theorem psiObj_def (d M : ℕ) (β : ℝ) (K : Set ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiObj d M β K u = sSup ((fun α ↦ payoff d M β u α) '' K) := by rfl

/-- Standard variational objective `ψ_M(u)` over `K = [0, d/β] ∪ {∞}`. -/
noncomputable def psiStd (d M : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) : ℝ :=
  psiObj d M β (marginKnowledgeSet d β) u

/-- Definitional formula for `psiStd`. -/
theorem psiStd_def (d M : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiStd d M β u = psiObj d M β (marginKnowledgeSet d β) u := by rfl

/-- Optimal variational value `ψ_{M, K}^\star = inf_{u ∈ U_M} ψ_{M, K}(u)`. -/
noncomputable def optExp (d M : ℕ) (β : ℝ) (K : Set ℝ≥0∞) : ℝ :=
  sInf ((psiObj d M β K) '' uGrid M)

/-- Definitional formula for `optExp`. -/
theorem optExp_def (d M : ℕ) (β : ℝ) (K : Set ℝ≥0∞) :
    optExp d M β K = sInf ((psiObj d M β K) '' uGrid M) := by rfl

/-- Standard optimal variational exponent `ψ_M^\star`. -/
noncomputable def optExpStd (d M : ℕ) (β : ℝ) : ℝ :=
  optExp d M β (marginKnowledgeSet d β)

/-- Definitional formula for `optExpStd`. -/
theorem optExpStd_def (d M : ℕ) (β : ℝ) :
    optExpStd d M β = optExp d M β (marginKnowledgeSet d β) := by rfl

theorem paramSet_isCompact {M : ℕ} (hM : 1 ≤ M) {d : ℕ} {β : ℝ} (_hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β) :
    IsCompact (paramSet M hM K) := by
  have hfin : K \ {⊤} = K ∩ Set.Iic (ENNReal.ofReal ((d : ℝ) / β)) := by
    ext α; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      have := hK_sub h1
      simp only [marginKnowledgeSet_def, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
        at this
      rcases this with ⟨_, hle⟩ | htop
      · exact ⟨h1, hle⟩
      · exact (h2 htop).elim
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩
  rw [paramSet, hfin]
  exact (isCompact_univ.prod (hK_comp.inter_right isClosed_Iic)).union
    (isCompact_singleton.prod (hK_comp.inter_right isClosed_singleton))

theorem paramSet_nonempty {M : ℕ} (hM : 1 ≤ M) {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) :
    (paramSet M hM K).Nonempty := by
  rcases hK_ne with ⟨α, hα⟩
  by_cases htop : α = ⊤
  · subst htop
    exact ⟨(⟨0, hM⟩, ⊤), Or.inr ⟨rfl, hα, rfl⟩⟩
  · exact ⟨(⟨0, hM⟩, α), Or.inl ⟨Set.mem_univ _, hα, htop⟩⟩

theorem continuousOn_branchPayoff {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_sub : K ⊆ marginKnowledgeSet d β) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    ContinuousOn (fun p : Fin M × ℝ≥0∞ ↦ branchPayoff d M β p u) (paramSet M hM K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let fst : paramSet M hM K → Fin M := fun q ↦ q.1.1
  let snd : paramSet M hM K → ℝ≥0∞ := fun q ↦ q.1.2
  have hfst : Continuous fst := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous snd := continuous_snd.comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun ⟨p, hp⟩ ↦ ?_
  by_cases htop : p.2 = ⊤
  · have hnhds : {q : paramSet M hM K | q.1.2 = ⊤} ∈ 𝓝 ⟨p, hp⟩ := by
      have hopen : IsOpen {α : ℝ≥0∞ | ENNReal.ofReal ((d : ℝ) / β) < α} := isOpen_Ioi
      have hmem : ∀ q : paramSet M hM K,
          ENNReal.ofReal ((d : ℝ) / β) < q.1.2 ↔ q.1.2 = ⊤ := fun q ↦ by
        rcases q.2 with ⟨_, hqK, hqtop⟩ | ⟨_, _, hqtop⟩
        · have := hK_sub hqK
          simp only [marginKnowledgeSet_def, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
            at this
          rcases this with ⟨_, hle⟩ | htop'
          · exact ⟨fun hlt ↦ (not_le.mpr hlt hle).elim, fun hqt ↦ (hqtop hqt).elim⟩
          · exact (hqtop htop').elim
        · have hqt : q.1.2 = ⊤ := hqtop
          simp [hqt]
      have hnb := (hopen.preimage hsnd).mem_nhds ((hmem ⟨p, hp⟩).mpr htop)
      exact Filter.mem_of_superset hnb fun q hq ↦ (hmem q).mp hq
    have hconst : ∀ q : paramSet M hM K, q.1.2 = ⊤ →
        branchPayoff d M β q.1 u = uExt M u 1 := fun q hqt ↦ by
      have hq1 : q.1.1 = ⟨0, hM⟩ := by
        rcases q.2 with ⟨_, _, hqtop⟩ | ⟨hq1, _, _⟩
        · exact (hqtop hqt).elim
        · exact Set.mem_singleton_iff.1 hq1
      rw [branchPayoff_def, hq1, hqt, etaBranch_zero_top hM β u, EReal.toReal_coe,
        oracleExponent_top, sub_zero]
    refine ContinuousAt.congr (f := fun _ : paramSet M hM K ↦ uExt M u 1) continuousAt_const
      (Filter.eventually_of_mem hnhds fun q hq ↦ ?_)
    rw [Set.domRestrict_apply]
    exact (hconst q hq).symm
  · have hcont_toReal : ContinuousAt (fun q : paramSet M hM K ↦ q.1.2.toReal) ⟨p, hp⟩ :=
      ContinuousAt.comp (g := ENNReal.toReal) (f := snd)
        (ENNReal.continuousAt_toReal htop) hsnd.continuousAt
    have hcont_gamma : ContinuousAt (fun q : paramSet M hM K ↦ batchGamma d β q.1.2) ⟨p, hp⟩ := by
      simp_rw [batchGamma_def]
      exact (continuousAt_const.mul (hcont_toReal.add continuousAt_const)).div_const _
    have hle_d : p.2 ≤ ENNReal.ofReal ((d : ℝ) / β) := by
      rcases hp with ⟨_, hpK, _⟩ | ⟨_, _, hptop⟩
      · have := hK_sub hpK
        simp only [marginKnowledgeSet_def, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
          at this
        rcases this with ⟨_, hle⟩ | htop'
        · exact hle
        · exact (htop htop').elim
      · exact (htop hptop).elim
    have hg_mem := batchGamma_mem_gammaInterval hd hβ0 hle_d
    rw [gammaInterval_def] at hg_mem
    have hgm_lt : batchGamma d β p.2 < 1 := lt_of_le_of_lt hg_mem.2 (gMax_lt_one hd hβ0)
    have hgm_nn : 0 ≤ batchGamma d β p.2 := le_trans (gMin_pos hd hβ0).le hg_mem.1
    have hden_ne : 1 - (batchGamma d β p.2) ^ M ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hgm_nn hgm_lt (by omega)))
    have hnhds_ne : {q : paramSet M hM K | q.1.2 ≠ ⊤ ∧ q.1.1 = p.1} ∈ 𝓝 ⟨p, hp⟩ := by
      have hopen1 : IsOpen {α : ℝ≥0∞ | α < ⊤} := isOpen_Iio
      have hopen2 : IsOpen {i : Fin M | i = p.1} := isOpen_discrete _
      refine Filter.mem_of_superset
        (((hopen1.preimage hsnd).inter (hopen2.preimage hfst)).mem_nhds
          ⟨lt_top_iff_ne_top.mpr htop, rfl⟩)
        fun q ⟨hq1, hq2⟩ ↦ ⟨hq1.ne, hq2⟩
    have hfn_eq : (paramSet M hM K).domRestrict (fun q ↦ branchPayoff d M β q u) =ᶠ[𝓝 ⟨p, hp⟩]
        fun q ↦ (uExt M u (p.1.val + 1) - batchGamma d β q.1.2 * uExt M u p.1.val) -
          hFun M (batchGamma d β q.1.2) := by
      filter_upwards [hnhds_ne] with q ⟨hq1, hq2⟩
      rw [Set.domRestrict_apply, branchPayoff_def, etaBranch_of_ne_top _ _ hq1,
        EReal.toReal_coe, etaBranchOfGamma_def, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ (hq1 h).elim, hq2]
    refine ContinuousAt.congr ?_ hfn_eq.symm
    have hfun_eq : (fun q : paramSet M hM K ↦
          (uExt M u (p.1.val + 1) - batchGamma d β q.1.2 * uExt M u p.1.val) -
            hFun M (batchGamma d β q.1.2)) =
        fun q ↦ (uExt M u (p.1.val + 1) - batchGamma d β q.1.2 * uExt M u p.1.val) -
          (1 - batchGamma d β q.1.2) / (1 - (batchGamma d β q.1.2) ^ M) := by
      ext q; rw [hFun_def]
    rw [hfun_eq]
    exact ((continuousAt_const.sub (hcont_gamma.mul continuousAt_const)).sub
      ((continuousAt_const.sub hcont_gamma).div (continuousAt_const.sub (hcont_gamma.pow M))
        hden_ne))

theorem psiObj_eq_supEnvelope {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    psiObj d M β K u = Optimization.supEnvelope (paramSet M hM K) (branchPayoff d M β) u := by
  have hP_ne := paramSet_nonempty hM hK_ne
  have hP_comp := paramSet_isCompact hM hβ0 hK_comp hK_sub
  have hcont := continuousOn_branchPayoff hd hM hβ0 hK_sub u
  have hMpos : 0 < M := hM
  rw [psiObj]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨α, hαK, rfl⟩
    dsimp only
    by_cases htop : α = ⊤
    · subst htop
      have htop_mem : (⟨0, hM⟩, (⊤ : ℝ≥0∞)) ∈ paramSet M hM K := Or.inr ⟨rfl, hαK, rfl⟩
      have hle := le_supEnvelope hP_comp hcont htop_mem
      rw [branchPayoff_def, etaBranch_zero_top hM β u, EReal.toReal_coe,
        oracleExponent_top, sub_zero] at hle
      simpa [payoff_top] using hle
    · rw [payoff_eq_of_ne_top hMpos htop]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
        (fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β α))
      rw [hi]
      have hmem : (i, α) ∈ paramSet M hM K := Or.inl ⟨Set.mem_univ _, hαK, htop⟩
      have hle := le_supEnvelope hP_comp hcont hmem
      rw [branchPayoff_def, etaBranch_of_ne_top _ _ htop, EReal.toReal_coe,
        oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (htop h).elim] at hle
      exact hle
  · rw [supEnvelope_le_iff hP_ne hP_comp hcont]
    have hbdd : BddAbove ((fun α ↦ payoff d M β u α) '' K) := by
      obtain ⟨pmax, hpmax, hmax⟩ := hP_comp.exists_isMaxOn hP_ne hcont
      refine ⟨branchPayoff d M β pmax u, ?_⟩
      rintro _ ⟨α, hαK, rfl⟩
      dsimp only
      by_cases htop : α = ⊤
      · subst htop
        have hmem : (⟨0, hM⟩, (⊤ : ℝ≥0∞)) ∈ paramSet M hM K :=
          Or.inr ⟨Set.mem_singleton _, hαK, Set.mem_singleton _⟩
        have hle : branchPayoff d M β (⟨0, hM⟩, (⊤ : ℝ≥0∞)) u ≤ branchPayoff d M β pmax u :=
          hmax hmem
        rw [branchPayoff_def, etaBranch_zero_top hM β u, EReal.toReal_coe,
          oracleExponent_top, sub_zero] at hle
        simpa [payoff_top] using hle
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
          (fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β α))
        have hmem : (i, α) ∈ paramSet M hM K := Or.inl ⟨Set.mem_univ _, hαK, htop⟩
        have hpay : payoff d M β u α = branchPayoff d M β (i, α) u := by
          rw [payoff_eq_of_ne_top hMpos htop, hi, branchPayoff_def,
            etaBranch_of_ne_top _ _ htop, EReal.toReal_coe, oracleExponent_def,
            ite_eq_right_iff.mpr fun h ↦ (htop h).elim]
        exact hpay ▸ hmax hmem
    intro p hp
    rcases hp with ⟨_, hpK, hptop⟩ | ⟨hp1, hpK, hptop⟩
    · have hptop' : p.2 ≠ ⊤ := by simpa using hptop
      refine le_trans ?_ (le_csSup hbdd (Set.mem_image_of_mem _ hpK))
      rw [payoff_eq_of_ne_top hMpos hptop', branchPayoff_def,
        etaBranch_of_ne_top _ _ hptop', EReal.toReal_coe, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ (hptop' h).elim]
      exact sub_le_sub_right (Finset.le_sup' (f := fun i : Fin M ↦
        etaBranchOfGamma M i u (batchGamma d β p.2)) (Finset.mem_univ p.1)) _
    · have hp1' : p.1 = ⟨0, hM⟩ := Set.mem_singleton_iff.1 hp1
      have hpt : p.2 = ⊤ := Set.mem_singleton_iff.1 hptop
      have hbr : branchPayoff d M β p u = uExt M u 1 := by
        rw [branchPayoff_def, hp1', hpt, etaBranch_zero_top hM β u, EReal.toReal_coe,
          oracleExponent_top, sub_zero]
      have hpay : payoff d M β u p.2 = uExt M u 1 := by simp [payoff, hpt]
      rw [hbr, ← hpay]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hpK)

private lemma convexOn_branchPayoff {d M : ℕ} (β : ℝ) (p : Fin M × ℝ≥0∞) :
    ConvexOn ℝ Set.univ (branchPayoff d M β p) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have huExt (k : ℕ) : uExt M (a • x + b • y) k = a * uExt M x k + b * uExt M y k := by
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hk : k - 1 < M - 1
      · simp [uExt, h0, hk]
      · simp only [uExt, h0, ↓reduceIte, hk, ↓reduceDIte, mul_one]; linarith
  by_cases hptop : p.2 = ⊤
  · by_cases hi : p.1.val = 0
    · simp only [branchPayoff_def, hptop, etaBranch_top_of_zero hi, EReal.toReal_coe,
        oracleExponent_top, sub_zero, smul_eq_mul]
      linarith [huExt 1]
    · have hipos : 1 ≤ p.1.val := Nat.pos_of_ne_zero hi
      simp only [branchPayoff_def, hptop, etaBranch_top_of_pos hipos, EReal.toReal_bot,
        oracleExponent_top, sub_zero, smul_eq_mul, mul_zero, add_zero, le_rfl]
  · simp only [branchPayoff_def, etaBranch_of_ne_top _ _ hptop, EReal.toReal_coe,
      etaBranchOfGamma_def, smul_eq_mul, huExt]
    linarith [show a * oracleExponent d M β p.2 + b * oracleExponent d M β p.2 =
      oracleExponent d M β p.2 by linear_combination oracleExponent d M β p.2 * hab]

/-- Convexity of `psiObj` on `ℝ^{M-1}` (`Proposition 3` part 1, `main.tex:561–574`). -/
theorem convexOn_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) :
    ConvexOn ℝ Set.univ (psiObj d M β K) := by
  have hfn : psiObj d M β K = Optimization.supEnvelope (paramSet M hM K) (branchPayoff d M β) :=
    funext fun u ↦ psiObj_eq_supEnvelope hd hM hβ0 hK_ne hK_comp hK_sub u
  rw [hfn]
  exact convexOn_supEnvelope convex_univ (paramSet_nonempty hM hK_ne)
    (paramSet_isCompact hM hβ0 hK_comp hK_sub) (fun p _ ↦ convexOn_branchPayoff β p)
    (fun u _ ↦ continuousOn_branchPayoff hd hM hβ0 hK_sub u)

/-- Continuity of `psiObj` on `ℝ^{M-1}`. -/
theorem continuous_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) :
    Continuous (psiObj d M β K) := by
  have hfn : psiObj d M β K = Optimization.supEnvelope (paramSet M hM K) (branchPayoff d M β) :=
    funext fun u ↦ psiObj_eq_supEnvelope hd hM hβ0 hK_ne hK_comp hK_sub u
  rw [hfn]
  exact Optimization.continuous_supEnvelope (paramSet_nonempty hM hK_ne)
    (paramSet_isCompact hM hβ0 hK_comp hK_sub) (fun p _ ↦ convexOn_branchPayoff β p)
    (fun u ↦ continuousOn_branchPayoff hd hM hβ0 hK_sub u)

/-- Existence of a minimizer `u⋆ ∈ uGrid M` achieving `optExp`
(`Proposition 3` part 1, `main.tex:561–574`). -/
theorem exists_isMinOn_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) :
    ∃ u ∈ uGrid M, IsMinOn (psiObj d M β K) (uGrid M) u ∧ psiObj d M β K u = optExp d M β K := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_uGrid M).exists_isMinOn (nonempty_uGrid M)
    (continuous_psiObj hd hM hβ0 hK_ne hK_comp hK_sub).continuousOn
  refine ⟨u, hu, hmin, ?_⟩
  rw [optExp]
  have hbdd : BddBelow ((psiObj d M β K) '' uGrid M) :=
    ⟨psiObj d M β K u, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
  refine (le_antisymm (csInf_le hbdd ⟨u, hu, rfl⟩) (le_csInf ((nonempty_uGrid M).image _) ?_)).symm
  rintro _ ⟨v, hv, rfl⟩
  exact hmin hv

private lemma batchGamma_bounds_of_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (htop : α ≠ ⊤) (hα : α ∈ marginKnowledgeSet d β) :
    α ≤ ENNReal.ofReal ((d : ℝ) / β) ∧
      0 < batchGamma d β α ∧ batchGamma d β α < 1 := by
  have hle : α ≤ ENNReal.ofReal ((d : ℝ) / β) := by
    simpa [marginKnowledgeSet_def, htop] using hα
  have hg_mem := batchGamma_mem_gammaInterval hd hβ0 hle
  rw [gammaInterval_def] at hg_mem
  exact ⟨hle, lt_of_lt_of_le (gMin_pos hd hβ0) hg_mem.1,
    lt_of_le_of_lt hg_mem.2 (gMax_lt_one hd hβ0)⟩

private lemma sum_pow_mul_etaBranchOfGamma_eq_one {M : ℕ} (hM : 1 ≤ M)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (g : ℝ) :
    ∑ i : Fin M, g ^ (M - 1 - i.val) * etaBranchOfGamma M i u g = 1 := by
  have hid : ∑ i ∈ Finset.range M,
      (g ^ (M - 1 - i) * uExt M u (i + 1) - g ^ (M - i) * uExt M u i) = 1 := by
    have heq : ∑ i ∈ Finset.range M,
        (g ^ (M - 1 - i) * uExt M u (i + 1) - g ^ (M - i) * uExt M u i) =
        ∑ i ∈ Finset.range M,
          (g ^ (M - (i + 1)) * uExt M u (i + 1) - g ^ (M - i) * uExt M u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show M - (i + 1) = M - 1 - i by have := Finset.mem_range.mp hi; omega]
    rw [heq, Finset.sum_range_sub (fun i ↦ g ^ (M - i) * uExt M u i) M]
    simp [uExt_M hM, uExt_zero]
  simp_rw [etaBranchOfGamma]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      g ^ (M - 1 - i) * (uExt M u (i + 1) - g * uExt M u i)) M, ← hid]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM := Finset.mem_range.mp hi
  rw [mul_sub, show M - i = M - 1 - i + 1 by omega, pow_succ']
  ring

/-- For each single `α ∈ [0, d/β] ∪ {∞}`, the payoff attains `0` at its own oracle schedule. -/
theorem exists_payoff_eq_zero {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (hα : α ∈ marginKnowledgeSet d β) :
    ∃ u ∈ uGrid M, payoff d M β u α = 0 := by
  by_cases htop : α = ⊤
  · subst htop
    refine ⟨(0 : EuclideanSpace ℝ (Fin (M - 1))),
      ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rw [payoff_top, uExt_one hM]
    simp
  · obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_bounds_of_mem hd hβ0 htop hα
    set g := batchGamma d β α
    let S := geomPoly M g
    have hS_pos : 1 ≤ S := geomPoly_pos (by omega : 1 ≤ M) hg_pos.le
    let u : EuclideanSpace ℝ (Fin (M - 1)) :=
      (WithLp.equiv 2 _).symm fun i ↦ (∑ j ∈ Finset.range (i.val + 1), g ^ j) / S
    have hu_mem : u ∈ uGrid M := by
      refine ⟨fun i j hij ↦ div_le_div_of_nonneg_right ?_ (by linarith), fun i ↦ ⟨?_, ?_⟩⟩
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hij)) fun _ _ _ ↦ pow_nonneg hg_pos.le _
      · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hg_pos.le _) (by linarith)
      · change (∑ j ∈ Finset.range (i.val + 1), g ^ j) / geomPoly M g ≤ 1
        rw [geomPoly_def]
        exact div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun _ _ _ ↦ pow_nonneg hg_pos.le _)
          (by linarith [geomPoly_def M g])
    refine ⟨u, hu_mem, ?_⟩
    have hbranch (i : Fin M) : etaBranchOfGamma M i u g = hFun M g := by
      rw [etaBranchOfGamma, hFun_eq_inv_geomPoly hg_lt.ne]
      have hgeom (k : ℕ) (hk : k ≤ M) :
          uExt M u k = (∑ j ∈ Finset.range k, g ^ j) / S := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · by_cases hkm : k - 1 < M - 1
          · simp [uExt, hk0, hkm, u, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
          · have hkM : k = M := by omega
            subst k
            rw [uExt_M (by omega),
              show ∑ j ∈ Finset.range M, g ^ j = S from (geomPoly_def M g).symm,
              div_self (by linarith)]
      rw [hgeom (i.val + 1) i.isLt, hgeom i.val (Nat.le_of_lt i.isLt)]
      have hrec : ∑ j ∈ Finset.range (i.val + 1), g ^ j =
          1 + g * ∑ j ∈ Finset.range i.val, g ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp_rw [← pow_succ']
        ring
      have heq : ((∑ j ∈ Finset.range (i.val + 1), g ^ j) / S -
          g * ((∑ j ∈ Finset.range i.val, g ^ j) / S)) = 1 / S := by
        rw [hrec]; ring
      rw [heq, one_div]
    rw [payoff_eq_of_ne_top (by omega : 0 < M) htop]
    have hsup_eq : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i : Fin M ↦ etaBranchOfGamma M i u g) = hFun M g := by
      have hfn_eq : (fun i : Fin M ↦ etaBranchOfGamma M i u g) = fun _ ↦ hFun M g :=
        funext hbranch
      rw [hfn_eq]
      exact Finset.sup'_const _ _
    dsimp only [g] at hsup_eq
    rw [hsup_eq, sub_self]

/-- Every `payoff d M β u α` on `uGrid M` is nonnegative (`inf ≥ 0`). -/
theorem payoff_nonneg_of_mem_uGrid {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    {α : ℝ≥0∞} (hα : α ∈ marginKnowledgeSet d β) :
    0 ≤ payoff d M β u α := by
  by_cases htop : α = ⊤
  · subst htop
    rw [payoff_top, uExt_one hM]
    exact (hu.2 ⟨0, by omega⟩).1
  · obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_bounds_of_mem hd hβ0 htop hα
    set g := batchGamma d β α
    rw [payoff_eq_of_ne_top (by omega : 0 < M) htop, sub_nonneg, hFun_eq_inv_geomPoly hg_lt.ne]
    set m := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin M ↦ etaBranchOfGamma M i u g)
    have hm_ge (i : Fin M) : etaBranchOfGamma M i u g ≤ m :=
      Finset.le_sup' (f := fun j : Fin M ↦ etaBranchOfGamma M j u g) (Finset.mem_univ i)
    have hsum := sum_pow_mul_etaBranchOfGamma_eq_one (by omega : 1 ≤ M) u g
    have hle_sum : 1 ≤ m * geomPoly M g := by
      calc (1 : ℝ) = ∑ i : Fin M, g ^ (M - 1 - i.val) * etaBranchOfGamma M i u g := hsum.symm
        _ ≤ ∑ i : Fin M, g ^ (M - 1 - i.val) * m :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm_ge i) (pow_nonneg hg_pos.le _)
        _ = m * ∑ i : Fin M, g ^ (M - 1 - i.val) := by rw [← Finset.sum_mul, mul_comm]
        _ = m * geomPoly M g := by
            congr 1
            rw [geomPoly_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g ^ (M - 1 - k)) M,
              Finset.sum_range_reflect (fun k ↦ g ^ k) M]
    have hpoly_pos : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
    have hdiv : (geomPoly M g)⁻¹ ≤ m := by
      rw [inv_eq_one_div, div_le_iff₀ hpoly_pos]
      simpa [mul_comm] using hle_sum
    exact hdiv

/-- Different margin parameters cannot share a zero-payoff oracle schedule when `2 ≤ M`
(`Proposition 3` part 1, `main.tex:561–574`). -/
theorem payoff_zero_unique_alpha {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (_hu : u ∈ uGrid M)
    {α₁ α₂ : ℝ≥0∞} (h₁ : α₁ ∈ marginKnowledgeSet d β) (h₂ : α₂ ∈ marginKnowledgeSet d β)
    (hz₁ : payoff d M β u α₁ = 0) (hz₂ : payoff d M β u α₂ = 0) : α₁ = α₂ := by
  have helper {α : ℝ≥0∞} (htop : α ≠ ⊤) (hα : α ∈ marginKnowledgeSet d β)
      (hz : payoff d M β u α = 0) :
      u ⟨0, by omega⟩ = hFun M (batchGamma d β α) := by
    obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_bounds_of_mem hd hβ0 htop hα
    set g := batchGamma d β α
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin M ↦ etaBranchOfGamma M i u g) = hFun M g := by
      rw [payoff_eq_of_ne_top (by omega : 0 < M) htop, sub_eq_zero] at hz; exact hz
    have hbranch_le (i : Fin M) : etaBranchOfGamma M i u g ≤ hFun M g :=
      hsup ▸ Finset.le_sup' (f := fun j : Fin M ↦ etaBranchOfGamma M j u g) (Finset.mem_univ i)
    have hsum := sum_pow_mul_etaBranchOfGamma_eq_one (by omega : 1 ≤ M) u g
    have hsum_rhs : ∑ i : Fin M, g ^ (M - 1 - i.val) * hFun M g = 1 := by
      rw [← Finset.sum_mul, hFun_eq_inv_geomPoly hg_lt.ne]
      have hgeom_eq : ∑ i : Fin M, g ^ (M - 1 - i.val) = geomPoly M g := by
        rw [geomPoly_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g ^ (M - 1 - k)) M,
          Finset.sum_range_reflect (fun k ↦ g ^ k) M]
      have hpoly_pos : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
      rw [hgeom_eq, mul_inv_cancel₀ hpoly_pos.ne']
    have hdiff_zero :
        ∑ i : Fin M, g ^ (M - 1 - i.val) * (hFun M g - etaBranchOfGamma M i u g) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_rhs, hsum, sub_self]
    have hterm_zero : g ^ (M - 1 - (⟨0, by omega⟩ : Fin M).val) *
        (hFun M g - etaBranchOfGamma M ⟨0, by omega⟩ u g) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg hg_pos.le _) (sub_nonneg.mpr (hbranch_le i))).1 hdiff_zero
        ⟨0, by omega⟩ (Finset.mem_univ _)
    rcases mul_eq_zero.1 hterm_zero with hg0 | hsub0
    · exact ((pow_pos hg_pos _).ne' hg0).elim
    · have hu0 : etaBranchOfGamma M ⟨0, by omega⟩ u g = u ⟨0, by omega⟩ := by
        rw [etaBranchOfGamma, uExt_zero, mul_zero, sub_zero, ← uExt_succ u ⟨0, by omega⟩]
      linarith [sub_eq_zero.1 hsub0]
  have huExt1 : uExt M u 1 = u ⟨0, by omega⟩ := by rw [← uExt_succ u ⟨0, by omega⟩]
  by_cases h1 : α₁ = ⊤ <;> by_cases h2 : α₂ = ⊤
  · rw [h1, h2]
  · have hz1' : uExt M u 1 = 0 := by simpa [payoff, h1] using hz₁
    have hz2' := helper h2 h₂ hz₂
    have hu0 : u ⟨0, by omega⟩ = 0 := by linarith [hz1', huExt1]
    obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_bounds_of_mem hd hβ0 h2 h₂
    have hpoly_pos : 0 < geomPoly M (batchGamma d β α₂) := by
      linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
    rw [hFun_eq_inv_geomPoly hg_lt.ne] at hz2'
    linarith [inv_pos.mpr hpoly_pos]
  · have hz2' : uExt M u 1 = 0 := by simpa [payoff, h2] using hz₂
    have hz1' := helper h1 h₁ hz₁
    have hu0 : u ⟨0, by omega⟩ = 0 := by linarith [hz2', huExt1]
    obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_bounds_of_mem hd hβ0 h1 h₁
    have hpoly_pos : 0 < geomPoly M (batchGamma d β α₁) := by
      linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
    rw [hFun_eq_inv_geomPoly hg_lt.ne] at hz1'
    linarith [inv_pos.mpr hpoly_pos]
  · have hz1' := helper h1 h₁ hz₁
    have hz2' := helper h2 h₂ hz₂
    obtain ⟨_, hg_pos1, hg_lt1⟩ := batchGamma_bounds_of_mem hd hβ0 h1 h₁
    obtain ⟨_, hg_pos2, hg_lt2⟩ := batchGamma_bounds_of_mem hd hβ0 h2 h₂
    have hgeq : batchGamma d β α₁ = batchGamma d β α₂ :=
      (strictAnti_hFun hM).injOn ⟨hg_pos1, hg_lt1⟩ ⟨hg_pos2, hg_lt2⟩ (hz1'.symm.trans hz2')
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < 2 * β + d := by positivity
    rw [batchGamma_def, batchGamma_def] at hgeq
    have htr : α₁.toReal = α₂.toReal := by
      have hm := congrArg (fun x ↦ (2 * β + d) * x / β - 1) hgeq
      field_simp [hβ0.ne', hden_pos.ne'] at hm
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp htr

/-- Strict positivity `0 < optExp d M β K` whenever `#K ≥ 2` and `K ⊆ [0, d/β] ∪ {∞}`
(`Proposition 3` part 1, `main.tex:561–574`). -/
theorem optExp_pos_of_nontrivial {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β) :
    0 < optExp d M β K := by
  rcases hK_nontriv with ⟨α₁, hα₁, α₂, hα₂, hne⟩
  have hK_ne : K.Nonempty := ⟨α₁, hα₁⟩
  obtain ⟨u, hu, _, hopt⟩ := exists_isMinOn_psiObj hd (by omega : 1 ≤ M) hβ0 hK_ne hK_comp hK_sub
  rw [← hopt]
  have hbdd : BddAbove ((fun α ↦ payoff d M β u α) '' K) := by
    have hP_comp := paramSet_isCompact (by omega : 1 ≤ M) hβ0 hK_comp hK_sub
    have hcont := continuousOn_branchPayoff hd (by omega : 1 ≤ M) hβ0 hK_sub u
    have heq := psiObj_eq_supEnvelope hd (by omega : 1 ≤ M) hβ0 hK_ne hK_comp hK_sub u
    refine ⟨psiObj d M β K u, ?_⟩
    rintro _ ⟨α, hαK, rfl⟩
    dsimp only
    rw [heq]
    by_cases htop : α = ⊤
    · subst htop
      have hmem : (⟨0, by omega⟩, (⊤ : ℝ≥0∞)) ∈ paramSet M (by omega : 1 ≤ M) K :=
        Or.inr ⟨Set.mem_singleton _, hαK, Set.mem_singleton _⟩
      have hle := le_supEnvelope hP_comp hcont hmem
      rw [branchPayoff_def, etaBranch_zero_top (by omega : 0 < M) β u, EReal.toReal_coe,
        oracleExponent_top, sub_zero] at hle
      simpa [payoff_top] using hle
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β α))
      have hmem : (i, α) ∈ paramSet M (by omega : 1 ≤ M) K := Or.inl ⟨Set.mem_univ _, hαK, htop⟩
      have hle := le_supEnvelope hP_comp hcont hmem
      rw [branchPayoff_def, etaBranch_of_ne_top _ _ htop, EReal.toReal_coe, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ (htop h).elim] at hle
      simpa [payoff_eq_of_ne_top (by omega : 0 < M) htop, hi] using hle
  have hp₁ : 0 ≤ payoff d M β u α₁ := payoff_nonneg_of_mem_uGrid hd hM hβ0 hu (hK_sub hα₁)
  have hp₂ : 0 ≤ payoff d M β u α₂ := payoff_nonneg_of_mem_uGrid hd hM hβ0 hu (hK_sub hα₂)
  by_cases h1 : payoff d M β u α₁ = 0
  · have h2_pos : 0 < payoff d M β u α₂ :=
      lt_of_le_of_ne hp₂ fun h2 ↦ hne (payoff_zero_unique_alpha hd hM hβ0 hu (hK_sub hα₁)
        (hK_sub hα₂) h1 h2.symm)
    exact lt_of_lt_of_le h2_pos (le_csSup hbdd (Set.mem_image_of_mem _ hα₂))
  · exact lt_of_lt_of_le (lt_of_le_of_ne hp₁ (Ne.symm h1))
      (le_csSup hbdd (Set.mem_image_of_mem _ hα₁))

/-- Standard optimal exponent is strictly positive: `0 < optExpStd d M β`. -/
theorem optExpStd_pos {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    0 < optExpStd d M β :=
  optExp_pos_of_nontrivial hd hM hβ0
    ⟨0, by simp [marginKnowledgeSet_def], ⊤, by simp [marginKnowledgeSet_def], by simp⟩
    (isCompact_marginKnowledgeSet d β) Subset.rfl

end VariationalProblem

end Papers.arxiv_2511_03708
