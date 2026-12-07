module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2502_04749.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# User-Level Differential Privacy, Laplace Mechanism, and Worst-Case Error Metric

This module formalizes Subsections II-C and II-D (`prelim.tex`) of V. Arvind Rameshwar and Anshoo
Tandon, *Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`):

1. **User-level differential privacy and the Laplace mechanism** (Subsection II-C):
   - user-level neighbouring datasets (`UserLevelNeighbours`);
   - user-level $\varepsilon$-differential privacy (`IsUserLevelDP`, Definition II.1);
   - user-level $\ell_1$-sensitivity $\Delta_g$ (`userLevelSensitivity`, Definition II.2);
   - user-level $\varepsilon$-differential privacy of the vector Laplace mechanism
     $M^{\mathrm{Lap}}_g(\mathcal{D}) = g(\mathcal{D}) + \mathbf{Z}$ with
     $Z_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}(\Delta_g / \varepsilon)$
     (`isUserLevelDP_laplaceDPMechanism`, Theorem II.1 `\label{thm:dp}`).
2. **Worst-case estimation error** (Subsection II-D):
   - bias error $\beta^{(d)}(\overline{f}) = \sup_{\mathcal{D} \in \mathsf{D}}
     \lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1$ (`biasError`), Laplace noise
     error $\eta^{(d)}(\overline{f}) = \mathbb{E}[\lVert \mathbf{Z}\rVert_1] =
     d \Delta_{\overline{f}} / \varepsilon$ (`noiseError`), and total worst-case error
     $E_{\overline{f}}^{(d)} = \beta^{(d)}(\overline{f}) + \eta^{(d)}(\overline{f})$
     (`worstCaseError`), together with its triangle-inequality upper bound on the expected
     $\ell_1$-estimation error (`expectedL1Error_le_worstCaseError`).

## Main declarations

- `Papers.arxiv_2502_04749.UserLevelNeighbours`, `Papers.arxiv_2502_04749.IsUserLevelDP`,
  `Papers.arxiv_2502_04749.userLevelSensitivity`,
  `Papers.arxiv_2502_04749.laplaceVecMeasure`,
  `Papers.arxiv_2502_04749.isProbabilityMeasure_laplaceVecMeasure`,
  `Papers.arxiv_2502_04749.laplaceDPMechanism`,
  `Papers.arxiv_2502_04749.isProbabilityMeasure_laplaceDPMechanism`,
  `Papers.arxiv_2502_04749.isUserLevelDP_laplaceDPMechanism`
- `Papers.arxiv_2502_04749.biasError`, `Papers.arxiv_2502_04749.noiseError`,
  `Papers.arxiv_2502_04749.worstCaseError`,
  `Papers.arxiv_2502_04749.integral_l1Norm_laplacePiMeasure`,
  `Papers.arxiv_2502_04749.integral_l1Norm_laplaceVecMeasure`,
  `Papers.arxiv_2502_04749.noiseError_eq`,
  `Papers.arxiv_2502_04749.expectedL1Error`,
  `Papers.arxiv_2502_04749.expectedL1Error_le_worstCaseError`,
  `Papers.arxiv_2502_04749.expectedL1Error_le_worstCaseError_sSup`

## Source correspondence

- `prelim.tex:49-79` (`\label{sec:dp}`, Definitions II.1--II.2, Theorem II.1 `\label{thm:dp}`):
  `UserLevelNeighbours`, `IsUserLevelDP`, `userLevelSensitivity`, `laplaceDPMechanism`,
  `isUserLevelDP_laplaceDPMechanism`.
- `prelim.tex:81-104` (`\label{eq:eg}` and triangle-inequality bound): `biasError`, `noiseError`,
  `worstCaseError`, `integral_l1Norm_laplacePiMeasure`, `noiseError_eq`, `expectedL1Error`,
  `expectedL1Error_le_worstCaseError`, `expectedL1Error_le_worstCaseError_sSup`.

## Formalization Notes

None in Subsections II-C and II-D.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_04749

/-! ### Subsection II-C: User-level differential privacy and the Laplace mechanism -/

/-- Two datasets $\mathcal{D}_1, \mathcal{D}_2$ are user-level neighbours if they differ in the
sample tuple of exactly one user $\ell_0 \in [L]$ and agree on all users $\ell \ne \ell_0$. -/
def UserLevelNeighbours {L d : ℕ} {m : Fin L → ℕ} (D₁ D₂ : Dataset L d m) : Prop :=
  ∃ l₀ : Fin L, D₁ l₀ ≠ D₂ l₀ ∧ ∀ l : Fin L, l ≠ l₀ → D₁ l = D₂ l

/-- Unfolding formula for `UserLevelNeighbours`. -/
lemma userLevelNeighbours_def {L d : ℕ} {m : Fin L → ℕ} (D₁ D₂ : Dataset L d m) :
    UserLevelNeighbours D₁ D₂ =
      (∃ l₀ : Fin L, D₁ l₀ ≠ D₂ l₀ ∧ ∀ l : Fin L, l ≠ l₀ → D₁ l = D₂ l) := by
  unfold UserLevelNeighbours; rfl

/-- Symmetry of the user-level neighbour relation. -/
lemma UserLevelNeighbours.symm {L d : ℕ} {m : Fin L → ℕ} {D₁ D₂ : Dataset L d m}
    (h : UserLevelNeighbours D₁ D₂) : UserLevelNeighbours D₂ D₁ := by
  rcases h with ⟨l₀, hne, hEq⟩
  exact ⟨l₀, hne.symm, fun l hl ↦ (hEq l hl).symm⟩

/-- Irreflexivity of the user-level neighbour relation. -/
lemma not_userLevelNeighbours_self {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) :
    ¬ UserLevelNeighbours D D := by
  rintro ⟨l₀, hne, _⟩
  exact hne rfl

/-- Updating a single user's sample tuple to a distinct tuple produces a user-level neighbour. -/
lemma userLevelNeighbours_update {L d : ℕ} {m : Fin L → ℕ} [DecidableEq (Fin L)]
    (D : Dataset L d m) (l₀ : Fin L) (u : Fin (m l₀) → (Fin d → ℝ)) (hu : D l₀ ≠ u) :
    UserLevelNeighbours D (Function.update D l₀ u) := by
  rw [userLevelNeighbours_def]
  refine ⟨l₀, ?_, fun l hl ↦ (Function.update_of_ne hl u D).symm⟩
  simpa using hu

/-- A randomized mechanism $M : \mathsf{D} \to \mathrm{Measure}(\mathbb{R}^d)$ is user-level
$\varepsilon$-differentially private on $\mathsf{D}$ if for every pair of user-level neighbours
$\mathcal{D}_1, \mathcal{D}_2 \in \mathsf{D}$ and every measurable subset
$Y \subseteq \mathbb{R}^d$,
$\Pr[M(\mathcal{D}_1) \in Y] \le e^\varepsilon \Pr[M(\mathcal{D}_2) \in Y]$. -/
def IsUserLevelDP {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : Dataset L d m → Measure (Fin d → ℝ)) (ε : ℝ) : Prop :=
  ∀ D₁ ∈ ValidDataset L d m U, ∀ D₂ ∈ ValidDataset L d m U,
    UserLevelNeighbours D₁ D₂ →
      ∀ Y : Set (Fin d → ℝ), MeasurableSet Y →
        (M D₁).real Y ≤ Real.exp ε * (M D₂).real Y

/-- Unfolding formula for `IsUserLevelDP`. -/
lemma isUserLevelDP_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : Dataset L d m → Measure (Fin d → ℝ)) (ε : ℝ) :
    IsUserLevelDP U M ε =
      (∀ D₁ ∈ ValidDataset L d m U, ∀ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ →
          ∀ Y : Set (Fin d → ℝ), MeasurableSet Y →
            (M D₁).real Y ≤ Real.exp ε * (M D₂).real Y) := by
  unfold IsUserLevelDP; rfl

/-- Bridge from `InformationTheory.IsApproxIndistinguishable ε 0`: if $M(\mathcal{D}_1)$ and
$M(\mathcal{D}_2)$ are $(\varepsilon, 0)$-indistinguishable for all user-level neighbours
$\mathcal{D}_1, \mathcal{D}_2 \in \mathsf{D}$, then $M$ is user-level $\varepsilon$-DP. -/
lemma isUserLevelDP_of_isApproxIndistinguishable {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {M : Dataset L d m → Measure (Fin d → ℝ)}
    (h : ∀ D₁ ∈ ValidDataset L d m U, ∀ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ →
        InformationTheory.IsApproxIndistinguishable ε 0 (M D₁) (M D₂)) :
    IsUserLevelDP U M ε := by
  intro D₁ hD₁ D₂ hD₂ hNbr Y hY
  have hReal := ((h D₁ hD₁ D₂ hD₂ hNbr).approxIndistinguishableReal hY).1
  simpa [add_zero] using hReal

/-- The user-level sensitivity $\Delta_g$ of a function $g : \mathsf{D} \to \mathbb{R}^d$ is the
supremum of $\lVert g(\mathcal{D}_1) - g(\mathcal{D}_2)\rVert_1$ over all user-level neighbours
$\mathcal{D}_1, \mathcal{D}_2 \in \mathsf{D}$. -/
noncomputable def userLevelSensitivity {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
    UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)}

/-- Unfolding formula for `userLevelSensitivity`. -/
lemma userLevelSensitivity_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) :
    userLevelSensitivity U g =
      sSup {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)} := by
  unfold userLevelSensitivity; rfl

/-- If the pairwise $\ell_1$-differences of $g$ on user-level neighbours in $\mathsf{D}$ are
bounded above, then for any user-level neighbours $\mathcal{D}_1, \mathcal{D}_2 \in \mathsf{D}$,
$\lVert g(\mathcal{D}_1) - g(\mathcal{D}_2)\rVert_1 \le \Delta_g$. -/
lemma l1Norm_sub_le_userLevelSensitivity {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {g : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)})
    {D₁ D₂ : Dataset L d m} (hD₁ : D₁ ∈ ValidDataset L d m U)
    (hD₂ : D₂ ∈ ValidDataset L d m U) (hNbr : UserLevelNeighbours D₁ D₂) :
    l1Norm (g D₁ - g D₂) ≤ userLevelSensitivity U g :=
  le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩

/-- The user-level sensitivity is always nonnegative whenever pairwise neighbour differences are
bounded above (or the neighbour set is empty). -/
lemma userLevelSensitivity_nonneg {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {g : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)}) :
    0 ≤ userLevelSensitivity U g := by
  rw [userLevelSensitivity_def]
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)} with hemp | hne
  · rw [hemp, Real.sSup_empty]
  · rcases hne with ⟨r, D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    exact (l1Norm_nonneg _).trans (le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩)

/-- Vector Laplace distribution on $\mathbb{R}^d$ centered at `μ` with scale `b`: for $b > 0$,
this is the product Laplace probability measure `InformationTheory.laplacePiMeasure μ b`; for
$b \le 0$ (degenerate zero-scale limit $\mathrm{Lap}(0)^{\otimes d}$), it is the point mass
`Measure.dirac μ`, ensuring a genuine probability measure at $\Delta_g = 0$. -/
noncomputable def laplaceVecMeasure {d : ℕ} (μ : Fin d → ℝ) (b : ℝ) : Measure (Fin d → ℝ) :=
  if b ≤ 0 then Measure.dirac μ else InformationTheory.laplacePiMeasure μ b

/-- Unfolding formula for `laplaceVecMeasure`. -/
lemma laplaceVecMeasure_def {d : ℕ} (μ : Fin d → ℝ) (b : ℝ) :
    laplaceVecMeasure μ b =
      if b ≤ 0 then Measure.dirac μ else InformationTheory.laplacePiMeasure μ b := by
  unfold laplaceVecMeasure; rfl

/-- When $b \le 0$, `laplaceVecMeasure μ b = Measure.dirac μ`. -/
lemma laplaceVecMeasure_of_nonpos {d : ℕ} (μ : Fin d → ℝ) {b : ℝ} (hb : b ≤ 0) :
    laplaceVecMeasure μ b = Measure.dirac μ := by
  rw [laplaceVecMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]

/-- When $0 < b$, `laplaceVecMeasure μ b = InformationTheory.laplacePiMeasure μ b`. -/
lemma laplaceVecMeasure_of_pos {d : ℕ} (μ : Fin d → ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceVecMeasure μ b = InformationTheory.laplacePiMeasure μ b := by
  rw [laplaceVecMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hb.not_ge]

/-- `laplaceVecMeasure μ b` is always a probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_laplaceVecMeasure {d : ℕ} (μ : Fin d → ℝ) (b : ℝ) :
    IsProbabilityMeasure (laplaceVecMeasure μ b) := by
  by_cases hb : b ≤ 0
  · rw [laplaceVecMeasure_of_nonpos μ hb]
    infer_instance
  · rw [laplaceVecMeasure_of_pos μ (not_le.mp hb)]
    exact InformationTheory.isProbabilityMeasure_laplacePiMeasure (not_le.mp hb) μ

/-- Shifting `laplaceVecMeasure μ b` by `+ y` yields `laplaceVecMeasure (μ + y) b`. -/
lemma laplaceVecMeasure_map_add_const {d : ℕ} (μ y : Fin d → ℝ) (b : ℝ) :
    (laplaceVecMeasure μ b).map (· + y) = laplaceVecMeasure (μ + y) b := by
  by_cases hb : b ≤ 0
  · rw [laplaceVecMeasure_of_nonpos μ hb, laplaceVecMeasure_of_nonpos (μ + y) hb]
    exact Measure.map_dirac μ
  · rw [laplaceVecMeasure_of_pos μ (not_le.mp hb), laplaceVecMeasure_of_pos (μ + y) (not_le.mp hb)]
    exact InformationTheory.laplacePiMeasure_map_add_const μ y b

/-- The vector Laplace mechanism $M^{\mathrm{Lap}}_g(\mathcal{D}) = g(\mathcal{D}) + \mathbf{Z}$
where $Z_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}(\Delta_g / \varepsilon)$, modeled as
`laplaceVecMeasure (g D) (userLevelSensitivity U g / ε)`. -/
noncomputable def laplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) : Measure (Fin d → ℝ) :=
  laplaceVecMeasure (g D) (userLevelSensitivity U g / ε)

/-- Unfolding formula for `laplaceDPMechanism`. -/
lemma laplaceDPMechanism_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    laplaceDPMechanism U ε g D =
      laplaceVecMeasure (g D) (userLevelSensitivity U g / ε) := by
  unfold laplaceDPMechanism; rfl

/-- `laplaceDPMechanism U ε g D` is always a probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_laplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    IsProbabilityMeasure (laplaceDPMechanism U ε g D) :=
  isProbabilityMeasure_laplaceVecMeasure (g D) (userLevelSensitivity U g / ε)

/-- **Theorem II.1 (`\label{thm:dp}`, `prelim.tex:72-79`)**: For any $g : \mathsf{D} \to
\mathbb{R}^d$ with bounded user-level sensitivity $\Delta_g$ and any $\varepsilon > 0$, the
Laplace mechanism $M^{\mathrm{Lap}}_g(\mathcal{D}) = g(\mathcal{D}) + \mathbf{Z}$ with
$Z_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}(\Delta_g / \varepsilon)$ is user-level
$\varepsilon$-differentially private. -/
theorem isUserLevelDP_laplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {g : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)})
    (hε : 0 < ε) :
    IsUserLevelDP U (laplaceDPMechanism U ε g) ε := by
  have hΔ_nonneg : 0 ≤ userLevelSensitivity U g := userLevelSensitivity_nonneg hBdd
  rcases eq_or_lt_of_le hΔ_nonneg with h0 | hpos
  · intro D₁ hD₁ D₂ hD₂ hNbr Y _
    have hle : l1Norm (g D₁ - g D₂) ≤ 0 :=
      (l1Norm_sub_le_userLevelSensitivity hBdd hD₁ hD₂ hNbr).trans_eq h0.symm
    have heq : g D₁ = g D₂ :=
      sub_eq_zero.mp ((l1Norm_eq_zero_iff (g D₁ - g D₂)).mp (le_antisymm hle (l1Norm_nonneg _)))
    rw [laplaceDPMechanism_def, laplaceDPMechanism_def, heq]
    exact le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp hε.le)
  · refine isUserLevelDP_of_isApproxIndistinguishable fun D₁ hD₁ D₂ hD₂ hNbr ↦ ?_
    have hb : 0 < userLevelSensitivity U g / ε := div_pos hpos hε
    have hle : (∑ i : Fin d, |g D₁ i - g D₂ i|) / (userLevelSensitivity U g / ε) ≤ ε := by
      rw [div_le_iff₀ hb]
      have hsens : ∑ i : Fin d, |g D₁ i - g D₂ i| ≤ userLevelSensitivity U g := by
        simpa [l1Norm_def] using l1Norm_sub_le_userLevelSensitivity hBdd hD₁ hD₂ hNbr
      calc
        ∑ i : Fin d, |g D₁ i - g D₂ i| ≤ userLevelSensitivity U g := hsens
        _ = ε * (userLevelSensitivity U g / ε) := by field_simp [hε.ne']
    rw [laplaceDPMechanism_def, laplaceDPMechanism_def,
      laplaceVecMeasure_of_pos _ hb, laplaceVecMeasure_of_pos _ hb]
    exact (InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb (g D₁) (g D₂)).mono
      hle le_rfl

/-- Convenience wrapper for `isUserLevelDP_laplaceDPMechanism` when nonnegativity of sensitivity
is already in scope. -/
theorem isUserLevelDP_laplaceDPMechanism_of_nonneg {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {g : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)})
    (hε : 0 < ε) :
    IsUserLevelDP U (laplaceDPMechanism U ε g) ε :=
  isUserLevelDP_laplaceDPMechanism hBdd hε

/-! ### Subsection II-D: Worst-case estimation error metric -/

/-- The worst-case bias error
$\beta^{(d)}(\overline{f}) := \sup_{\mathcal{D} \in \mathsf{D}}
\lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1$ of an estimator $\overline{f}$ of the
sample mean $f$. -/
noncomputable def biasError {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  sSup ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidDataset L d m U)

/-- Unfolding formula for `biasError`. -/
lemma biasError_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    biasError U fBar =
      sSup ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidDataset L d m U) := by
  unfold biasError; rfl

/-- The expected $\ell_1$-norm $\mathbb{E}[\lVert \mathbf{Z}\rVert_1]$ of a zero-mean product
Laplace vector $\mathbf{Z} \sim \mathrm{Lap}(b)^{\otimes d}$ with scale $b > 0$ equals
$d \cdot b$. -/
theorem integral_l1Norm_laplacePiMeasure {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ z : Fin d → ℝ, l1Norm z ∂InformationTheory.laplacePiMeasure 0 b = (d : ℝ) * b := by
  have _ : ∀ i : Fin d, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have h1 : ∫ y : ℝ, |y| ∂TauCeti.Probability.laplaceMeasure 0 b = b := by
    have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 1
    simpa using h
  have hint1 : Integrable (fun y : ℝ ↦ |y|) (TauCeti.Probability.laplaceMeasure 0 b) := by
    have h := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 1
    simpa using h
  have hcoord : ∀ i : Fin d,
      ∫ z : Fin d → ℝ, |z i| ∂InformationTheory.laplacePiMeasure 0 b = b := by
    intro i
    have hm : AEStronglyMeasurable (fun y : ℝ ↦ |y|)
        ((InformationTheory.laplacePiMeasure (0 : Fin d → ℝ) b).map (Function.eval i)) :=
      continuous_abs.measurable.aestronglyMeasurable
    have hmap := InformationTheory.laplacePiMeasure_map_eval hb (0 : Fin d → ℝ) i
    simp only [Pi.zero_apply] at hmap
    calc
      ∫ z : Fin d → ℝ, |z i| ∂InformationTheory.laplacePiMeasure 0 b
          = ∫ y : ℝ, |y| ∂((InformationTheory.laplacePiMeasure (0 : Fin d → ℝ) b).map
              (Function.eval i)) :=
        (integral_map (measurable_pi_apply i).aemeasurable hm).symm
      _ = ∫ y : ℝ, |y| ∂TauCeti.Probability.laplaceMeasure 0 b := by rw [hmap]
      _ = b := h1
  have hint : ∀ i : Fin d,
      Integrable (fun z : Fin d → ℝ ↦ |z i|) (InformationTheory.laplacePiMeasure 0 b) := by
    intro i
    have hmap := InformationTheory.laplacePiMeasure_map_eval hb (0 : Fin d → ℝ) i
    simp only [Pi.zero_apply] at hmap
    have hi := hint1
    rw [← hmap] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hi
  simp_rw [l1Norm_def]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hcoord]
  simp

/-- Integrability of `l1Norm` under `InformationTheory.laplacePiMeasure 0 b`. -/
lemma integrable_l1Norm_laplacePiMeasure {d : ℕ} (b : ℝ) :
    Integrable (l1Norm : (Fin d → ℝ) → ℝ) (InformationTheory.laplacePiMeasure 0 b) := by
  by_cases hb : 0 < b
  · have _ : ∀ i : Fin d, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
      fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    have hint1 : Integrable (fun y : ℝ ↦ |y|) (TauCeti.Probability.laplaceMeasure 0 b) := by
      have h := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 1
      simpa using h
    have hint_coord : ∀ i : Fin d,
        Integrable (fun z : Fin d → ℝ ↦ |z i|) (InformationTheory.laplacePiMeasure 0 b) := by
      intro i
      have hmap := InformationTheory.laplacePiMeasure_map_eval hb (0 : Fin d → ℝ) i
      simp only [Pi.zero_apply] at hmap
      have hi := hint1
      rw [← hmap] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hi
    have hsum : ∀ s : Finset (Fin d),
        Integrable (fun z : Fin d → ℝ ↦ ∑ i ∈ s, |z i|)
          (InformationTheory.laplacePiMeasure 0 b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hEq : (fun z : Fin d → ℝ ↦ ∑ i ∈ insert a s, |z i|) =
            (fun z : Fin d → ℝ ↦ |z a| + ∑ i ∈ s, |z i|) := by
          ext z; exact Finset.sum_insert ha
        rw [hEq]
        exact (hint_coord a).add ih
    have hfun : (l1Norm : (Fin d → ℝ) → ℝ) = fun z ↦ ∑ i : Fin d, |z i| := by
      ext z; exact l1Norm_def z
    rw [hfun]
    exact hsum Finset.univ
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : (l1Norm : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 0 := by
        ext z
        simp [l1Norm_def]
      rw [h0]
      exact integrable_zero _ _ _
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [InformationTheory.laplacePiMeasure_of_nonpos (not_lt.mp hb)]
      exact integrable_zero_measure

/-- Integrability of `l1Norm` under `laplaceVecMeasure 0 b`. -/
lemma integrable_l1Norm_laplaceVecMeasure {d : ℕ} (b : ℝ) :
    Integrable (l1Norm : (Fin d → ℝ) → ℝ) (laplaceVecMeasure 0 b) := by
  by_cases hb : b ≤ 0
  · rw [laplaceVecMeasure_of_nonpos 0 hb]
    exact integrable_dirac (by simp)
  · rw [laplaceVecMeasure_of_pos 0 (not_le.mp hb)]
    exact integrable_l1Norm_laplacePiMeasure b

/-- Expected $\ell_1$-norm under `laplaceVecMeasure 0 b` for $b \ge 0$ equals $d \cdot b$. -/
theorem integral_l1Norm_laplaceVecMeasure {d : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    ∫ z : Fin d → ℝ, l1Norm z ∂laplaceVecMeasure 0 b = (d : ℝ) * b := by
  rcases eq_or_lt_of_le hb with rfl | hpos
  · rw [laplaceVecMeasure_of_nonpos 0 le_rfl, integral_dirac, l1Norm_zero, mul_zero]
  · rw [laplaceVecMeasure_of_pos 0 hpos, integral_l1Norm_laplacePiMeasure hpos]

/-- The error due to Laplace noise addition
$\eta^{(d)}(\overline{f}) := \mathbb{E}[\lVert \mathbf{Z}\rVert_1]$ where
$\mathbf{Z} \sim \mathrm{Lap}(\Delta_{\overline{f}} / \varepsilon)^{\otimes d}$. -/
noncomputable def noiseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  ∫ z : Fin d → ℝ,
    l1Norm z ∂laplaceVecMeasure 0 (userLevelSensitivity U fBar / ε)

/-- Unfolding formula for `noiseError`. -/
lemma noiseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    noiseError U ε fBar =
      ∫ z : Fin d → ℝ,
        l1Norm z ∂laplaceVecMeasure 0 (userLevelSensitivity U fBar / ε) := by
  unfold noiseError; rfl

/-- For $\Delta_{\overline{f}} \ge 0$ and $\varepsilon > 0$, the Laplace noise error equals
$\eta^{(d)}(\overline{f}) = d \cdot \Delta_{\overline{f}} / \varepsilon$. -/
theorem noiseError_eq {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {fBar : Dataset L d m → (Fin d → ℝ)}
    (hΔ : 0 ≤ userLevelSensitivity U fBar) (hε : 0 < ε) :
    noiseError U ε fBar = (d : ℝ) * userLevelSensitivity U fBar / ε := by
  rw [noiseError_def, integral_l1Norm_laplaceVecMeasure (div_nonneg hΔ hε.le), mul_div_assoc]

/-- The worst-case estimation error
$E_M = E_{\overline{f}}^{(d)} := \max_{\mathcal{D} \in \mathsf{D}}
\lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1 +
\mathbb{E}[\lVert \mathbf{Z}\rVert_1]$. -/
noncomputable def worstCaseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  biasError U fBar + noiseError U ε fBar

/-- Unfolding formula for `worstCaseError`. -/
lemma worstCaseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    worstCaseError U ε fBar = biasError U fBar + noiseError U ε fBar := by
  unfold worstCaseError; rfl

/-- The expected $\ell_1$-error under `laplaceDPMechanism U ε fBar D` equals the noise-space
expectation $\mathbb{E}_{\mathbf{Z}}[\lVert f(\mathcal{D}) - (\overline{f}(\mathcal{D}) +
\mathbf{Z})\rVert_1]$. -/
lemma integral_l1Norm_laplaceDPMechanism_eq {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    (∫ y : Fin d → ℝ, l1Norm (sampleMean m D - y) ∂laplaceDPMechanism U ε fBar D) =
      ∫ z : Fin d → ℝ, l1Norm (sampleMean m D - (fBar D + z))
        ∂laplaceVecMeasure 0 (userLevelSensitivity U fBar / ε) := by
  rw [laplaceDPMechanism_def, ← zero_add (fBar D),
    ← laplaceVecMeasure_map_add_const 0 (fBar D) (userLevelSensitivity U fBar / ε)]
  have hcont : Continuous fun y : Fin d → ℝ ↦ l1Norm (sampleMean m D - y) := by
    simp_rw [l1Norm_def]
    fun_prop
  rw [integral_map_of_stronglyMeasurable (by fun_prop) hcont.stronglyMeasurable]
  congr 1
  ext z
  rw [zero_add, add_comm z (fBar D)]

/-- For every dataset $\mathcal{D} \in \mathsf{D}$, the expected $\ell_1$-estimation error
$\mathbb{E}[\lVert f(\mathcal{D}) - M(\mathcal{D})\rVert_1]$ of the Laplace mechanism
$M(\mathcal{D}) = \overline{f}(\mathcal{D}) + \mathbf{Z}$ is upper-bounded by the worst-case error
$E_{\overline{f}}^{(d)}$. -/
theorem expectedL1Error_le_worstCaseError {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {fBar : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidDataset L d m U))
    {D : Dataset L d m} (hD : D ∈ ValidDataset L d m U) :
    (∫ y : Fin d → ℝ, l1Norm (sampleMean m D - y) ∂laplaceDPMechanism U ε fBar D) ≤
      worstCaseError U ε fBar := by
  rw [integral_l1Norm_laplaceDPMechanism_eq]
  let μ := laplaceVecMeasure (0 : Fin d → ℝ) (userLevelSensitivity U fBar / ε)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_laplaceVecMeasure 0 (userLevelSensitivity U fBar / ε)
  have hintZ : Integrable (l1Norm : (Fin d → ℝ) → ℝ) μ :=
    integrable_l1Norm_laplaceVecMeasure (userLevelSensitivity U fBar / ε)
  have hsub : ∀ z : Fin d → ℝ,
      sampleMean m D - (fBar D + z) = (sampleMean m D - fBar D) + (-z) := by
    intro z; ext i; simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hintlhs : Integrable (fun z : Fin d → ℝ ↦ l1Norm (sampleMean m D - (fBar D + z))) μ := by
    have hcont : Continuous fun z : Fin d → ℝ ↦ l1Norm (sampleMean m D - (fBar D + z)) := by
      simp_rw [l1Norm_def]
      fun_prop
    refine Integrable.mono' ((integrable_const (l1Norm (sampleMean m D - fBar D))).add hintZ)
      hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (l1Norm_nonneg _), hsub z]
    simpa [l1Norm_neg] using l1Norm_add_le (sampleMean m D - fBar D) (-z)
  have hle :
      (∫ z : Fin d → ℝ, l1Norm (sampleMean m D - (fBar D + z)) ∂μ) ≤
        ∫ z : Fin d → ℝ, (l1Norm (sampleMean m D - fBar D) + l1Norm z) ∂μ := by
    refine integral_mono hintlhs ((integrable_const _).add hintZ) fun z ↦ ?_
    rw [hsub z]
    simpa [l1Norm_neg] using l1Norm_add_le (sampleMean m D - fBar D) (-z)
  rw [integral_add (integrable_const _) hintZ, integral_const, probReal_univ, one_smul] at hle
  have hbias : l1Norm (sampleMean m D - fBar D) ≤ biasError U fBar :=
    le_csSup hBdd ⟨D, hD, rfl⟩
  rw [worstCaseError_def, noiseError_def]
  exact hle.trans (add_le_add_left hbias _)

/-- Worst-case expected $\ell_1$-estimation error
$E_M^{(1)} := \sup_{\mathcal{D} \in \mathsf{D}} \mathbb{E}[\lVert f(\mathcal{D}) -
M(\mathcal{D})\rVert_1]$ of the additive Laplace mechanism. -/
noncomputable def expectedL1Error {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  sSup ((fun D ↦ ∫ y : Fin d → ℝ, l1Norm (sampleMean m D - y) ∂laplaceDPMechanism U ε fBar D) ''
    ValidDataset L d m U)

/-- Unfolding formula for `expectedL1Error`. -/
lemma expectedL1Error_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    expectedL1Error U ε fBar =
      sSup ((fun D ↦ ∫ y : Fin d → ℝ, l1Norm (sampleMean m D - y) ∂laplaceDPMechanism U ε fBar D) ''
        ValidDataset L d m U) := by
  unfold expectedL1Error; rfl

/-- The worst-case expected $\ell_1$-error $E_M^{(1)}$ is bounded above by the worst-case
estimation error $E_{\overline{f}}^{(d)}$. -/
theorem expectedL1Error_le_worstCaseError_sSup {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {fBar : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidDataset L d m U))
    (hU : 0 ≤ U) :
    expectedL1Error U ε fBar ≤ worstCaseError U ε fBar := by
  rw [expectedL1Error_def]
  refine csSup_le ((validDataset_nonempty hU).image _) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact expectedL1Error_le_worstCaseError hBdd hD

end Papers.arxiv_2502_04749
