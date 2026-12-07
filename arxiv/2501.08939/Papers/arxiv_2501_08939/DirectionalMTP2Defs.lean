module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.TotalPositivity

/-!
# Directional Multivariate Total Positivity of Order Two (`MTPP₂(α)` and `MTP₂(α)`)

Formalization of Section 3 (Definitions 1–2, Propositions 1–2, Theorem 3, and Proposition 4) of
de Amo, Quesada-Molina, and Úbeda-Flores (2023/2025), *"Total positivity and dependence of
order statistics"* (`arXiv:2501.08939`):

- `Papers.arxiv_2501_08939.IsSignDirection`, `Papers.arxiv_2501_08939.dirMul`: sign
  direction vectors $\alpha \in \mathbb{R}^d$ with $|\alpha_i| = 1$ and coordinatewise scaling
  $\alpha \mathbf{x} = (\alpha_1 x_1, \dots, \alpha_d x_d)$.
- `Papers.arxiv_2501_08939.IsMTPP2Dir`, `Papers.arxiv_2501_08939.isMTPP2Dir_diag_eq`: pairwise
  total positivity of order two according to direction $\alpha$ ($\mathrm{MTPP}_2(\alpha)$,
  Definition 1 / Eq. (3.1)).
- `Papers.arxiv_2501_08939.isMTPP2Dir_neg_iff`: sign-reflection invariance
  $\mathrm{MTPP}_2(\alpha) \iff \mathrm{MTPP}_2(-\alpha)$ (Proposition 1).
- `Papers.arxiv_2501_08939.isMTPP2Dir_iff_isPairwiseTP2_dirMul`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_iff_isMTPP2Dir_one`: reduction to the positive orthant
  direction $\mathbf{1}$ (Proposition 2, label `pro:alfa`).
- `Papers.arxiv_2501_08939.IsMTP2Dir`: multivariate total positivity of order two according to
  direction $\alpha$ ($\mathrm{MTP}_2(\alpha)$, Definition 2).
- `Papers.arxiv_2501_08939.isMTP2Dir_implies_isMTPP2Dir`,
  `Papers.arxiv_2501_08939.isMTP2Dir_iff_isMTPP2Dir_of_pos`,
  `Papers.arxiv_2501_08939.isMTP2Dir_iff_isMTPP2Dir_of_prodSupport`: equivalence of
  $\mathrm{MTP}_2(\alpha)$ and $\mathrm{MTPP}_2(\alpha)$ for strictly positive or
  product-supported nonnegative functions (Theorem 3, label `pro:charac`).
- `Papers.arxiv_2501_08939.cutUpper`, `Papers.arxiv_2501_08939.cutLower`,
  `Papers.arxiv_2501_08939.isMTP2Dir_iff_cut_ineq_of_pos`,
  `Papers.arxiv_2501_08939.isMTP2Dir_iff_cut_ineq_of_prodSupport`: split-vector characterization
  of $\mathrm{MTP}_2(\alpha)$ (Proposition 4, label `pro:charden`).
-/

public section

namespace Papers.arxiv_2501_08939

open ProbabilityTheory

/-! ### 1. Sign Directions and Coordinatewise Directional Scaling -/

section SignDirections

variable {d : ℕ}

/-- A vector $\alpha \in \mathbb{R}^d$ is a **sign direction** if $|\alpha_i| = 1$ for every
coordinate $i \in \{0, \dots, d - 1\}$. -/
def IsSignDirection (α : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, |α i| = 1

/-- Definitional expansion of `IsSignDirection`. -/
theorem isSignDirection_def (α : Fin d → ℝ) :
    IsSignDirection α ↔ ∀ i : Fin d, |α i| = 1 :=
  Iff.rfl

/-- Characterization of `IsSignDirection` by $|\alpha_i| = 1$. -/
@[simp, grind =]
theorem isSignDirection_iff {α : Fin d → ℝ} :
    IsSignDirection α ↔ ∀ i : Fin d, |α i| = 1 :=
  Iff.rfl

/-- Each coordinate of a sign direction equals `1` or `-1`. -/
theorem IsSignDirection.eq_one_or_neg_one {α : Fin d → ℝ} (hα : IsSignDirection α) (i : Fin d) :
    α i = 1 ∨ α i = -1 :=
  abs_eq (by norm_num) |>.mp (hα i)

/-- Squaring any coordinate of a sign direction yields `1`. -/
theorem IsSignDirection.mul_self {α : Fin d → ℝ} (hα : IsSignDirection α) (i : Fin d) :
    α i * α i = 1 := by
  rcases hα.eq_one_or_neg_one i with h | h <;> simp [h]

/-- The all-ones vector `fun _ ↦ 1` is a sign direction. -/
theorem isSignDirection_one : IsSignDirection (fun _ : Fin d ↦ (1 : ℝ)) :=
  fun _ ↦ abs_one

/-- Negating a sign direction preserves `IsSignDirection`. -/
theorem IsSignDirection.neg {α : Fin d → ℝ} (hα : IsSignDirection α) :
    IsSignDirection (-α) :=
  fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact hα i

/-- Coordinatewise directional scaling $\alpha \mathbf{x} = (\alpha_0 x_0, \dots, \alpha_{d-1}
x_{d-1})$. -/
@[expose] def dirMul (α x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ α i * x i

/-- Definitional expansion of `dirMul`. -/
theorem dirMul_def (α x : Fin d → ℝ) :
    dirMul α x = fun i ↦ α i * x i :=
  rfl

/-- Coordinate evaluation of `dirMul`. -/
@[simp, grind =]
theorem dirMul_apply (α x : Fin d → ℝ) (i : Fin d) :
    dirMul α x i = α i * x i :=
  rfl

/-- Scaling by the all-ones direction is the identity. -/
@[simp]
theorem dirMul_one (x : Fin d → ℝ) :
    dirMul (fun _ : Fin d ↦ (1 : ℝ)) x = x := by
  ext i; simp

/-- Scaling by a sign direction is an involution: $\alpha (\alpha \mathbf{x}) = \mathbf{x}$. -/
theorem dirMul_dirMul {α : Fin d → ℝ} (hα : IsSignDirection α) (x : Fin d → ℝ) :
    dirMul α (dirMul α x) = x := by
  ext i
  simp [← mul_assoc, hα.mul_self i]

/-- Scaling by $-\alpha$ negates the scaled vector. -/
theorem dirMul_neg (α x : Fin d → ℝ) :
    dirMul (-α) x = dirMul α (-x) := by
  ext i; simp

/-- `dirMul α` commutes with `Function.update` via scaling the updated value by `α i`. -/
theorem dirMul_update (α x : Fin d → ℝ) (i : Fin d) (v : ℝ) :
    dirMul α (Function.update x i v) = Function.update (dirMul α x) i (α i * v) := by
  ext k
  simp only [dirMul_apply, Function.update_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Updating coordinates `i` and `j` of `x` by `α i * u` and `α j * v` agrees with applying
`dirMul α` to the two-coordinate update of `dirMul α x`. -/
theorem update_dirMul_eq_dirMul_update {α : Fin d → ℝ} (hα : IsSignDirection α)
    (x : Fin d → ℝ) (i j : Fin d) (u v : ℝ) :
    Function.update (Function.update x i (α i * u)) j (α j * v) =
      dirMul α (Function.update (Function.update (dirMul α x) i u) j v) := by
  rw [dirMul_update, dirMul_update, dirMul_dirMul hα]

end SignDirections

/-! ### 2. Pairwise Total Positivity According to a Direction (`MTPP₂(α)`, Definition 1) -/

section MTPP2Dir

variable {d : ℕ}

/-- **Definition 1 (`Total_positivity.tex`, Eq. (3.1))**: A function $f : \mathbb{R}^d \to
\mathbb{R}$ is **multivariate totally positive of order two in pairs according to the direction
$\alpha$** ($\mathrm{MTPP}_2(\alpha)$) if for every background vector $x \in \mathbb{R}^d$, every
pair of distinct coordinates $i \ne j$, and all $u \le u'$ and $v \le v'$ in $\mathbb{R}$,
$$f(x[i \mapsto \alpha_i u', j \mapsto \alpha_j v])\,
  f(x[i \mapsto \alpha_i u, j \mapsto \alpha_j v']) \le
  f(x[i \mapsto \alpha_i u, j \mapsto \alpha_j v])\,
  f(x[i \mapsto \alpha_i u', j \mapsto \alpha_j v']).$$ -/
def IsMTPP2Dir (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (i j : Fin d), i ≠ j → ∀ ⦃u u' v v' : ℝ⦄, u ≤ u' → v ≤ v' →
    f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
      f (Function.update (Function.update x i (α i * u)) j (α j * v')) ≤
    f (Function.update (Function.update x i (α i * u)) j (α j * v)) *
      f (Function.update (Function.update x i (α i * u')) j (α j * v'))

/-- Definitional expansion of `IsMTPP2Dir`. -/
theorem isMTPP2Dir_def (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsMTPP2Dir α f ↔
      ∀ (x : Fin d → ℝ) (i j : Fin d), i ≠ j → ∀ ⦃u u' v v' : ℝ⦄, u ≤ u' → v ≤ v' →
        f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u)) j (α j * v')) ≤
        f (Function.update (Function.update x i (α i * u)) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u')) j (α j * v')) :=
  Iff.rfl

/-- Characterization of `IsMTPP2Dir`. -/
@[simp, grind =]
theorem isMTPP2Dir_iff {α : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} :
    IsMTPP2Dir α f ↔
      ∀ (x : Fin d → ℝ) (i j : Fin d), i ≠ j → ∀ ⦃u u' v v' : ℝ⦄, u ≤ u' → v ≤ v' →
        f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u)) j (α j * v')) ≤
        f (Function.update (Function.update x i (α i * u)) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u')) j (α j * v')) :=
  Iff.rfl

/-- In Definition 1, the inequality holds automatically when `i = j` (both products coincide). -/
theorem isMTPP2Dir_diag_eq (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : Fin d) (u u' v v' : ℝ) :
    f (Function.update (Function.update x i (α i * u')) i (α i * v)) *
      f (Function.update (Function.update x i (α i * u)) i (α i * v')) =
    f (Function.update (Function.update x i (α i * u)) i (α i * v)) *
      f (Function.update (Function.update x i (α i * u')) i (α i * v')) := by
  simp only [Function.update_idem, mul_comm]

/-- **Proposition 1 (`Total_positivity.tex:125-126`)**: A function $f$ is $\mathrm{MTPP}_2(\alpha)$
if and only if it is $\mathrm{MTPP}_2(-\alpha)$. -/
theorem isMTPP2Dir_neg_iff (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsMTPP2Dir α f ↔ IsMTPP2Dir (-α) f := by
  suffices h : ∀ β : Fin d → ℝ, IsMTPP2Dir β f → IsMTPP2Dir (-β) f from
    ⟨h α, fun hneg ↦ neg_neg α ▸ h (-α) hneg⟩
  intro β hβ x i j hij u u' v v' hu hv
  have hstep := hβ x i j hij (neg_le_neg hu) (neg_le_neg hv)
  have hmul (c : Fin d) (t : ℝ) : (-β) c * t = β c * (-t) := by simp
  simpa only [hmul, mul_comm] using hstep

/-- **Proposition 2 (`Total_positivity.tex:135-136`, label `pro:alfa`, pairwise form)**: For a
sign direction $\alpha$, $f$ is $\mathrm{MTPP}_2(\alpha)$ if and only if $z \mapsto f(\alpha z)$
is pairwise $\mathrm{TP}_2$. -/
theorem isMTPP2Dir_iff_isPairwiseTP2_dirMul {α : Fin d → ℝ} (hα : IsSignDirection α)
    (f : (Fin d → ℝ) → ℝ) :
    IsMTPP2Dir α f ↔ IsPairwiseTP2 (fun z : Fin d → ℝ ↦ f (dirMul α z)) := by
  constructor
  · intro hf i j hij z u u' v v' hu hv
    simpa only [dirMul_update] using hf (dirMul α z) i j hij hu hv
  · intro hf x i j hij u u' v v' hu hv
    have hstep := hf i j hij (dirMul α x) hu hv
    simpa only [← update_dirMul_eq_dirMul_update hα] using hstep

/-- **Proposition 2 (`Total_positivity.tex:135-136`, label `pro:alfa`)**: For a sign direction
$\alpha$, $f$ is $\mathrm{MTPP}_2(\alpha)$ if and only if $z \mapsto f(\alpha z)$ is
$\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTPP2Dir_iff_isMTPP2Dir_one {α : Fin d → ℝ} (hα : IsSignDirection α)
    (f : (Fin d → ℝ) → ℝ) :
    IsMTPP2Dir α f ↔ IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (fun z : Fin d → ℝ ↦ f (dirMul α z)) := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα,
    isMTPP2Dir_iff_isPairwiseTP2_dirMul isSignDirection_one]
  simp only [dirMul_one]

/-- When $\alpha = \mathbf{1}$, `IsMTPP2Dir` coincides with `ProbabilityTheory.IsPairwiseTP2`. -/
theorem isMTPP2Dir_one_iff_isPairwiseTP2 (f : (Fin d → ℝ) → ℝ) :
    IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) f ↔ IsPairwiseTP2 f := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul isSignDirection_one]
  simp only [dirMul_one]

end MTPP2Dir

/-! ### 3. Directional $\mathrm{MTP}_2(\alpha)$ and Characterizations (Def. 2, Thm. 3, Prop. 4) -/

section MTP2DirAndCharacterizations

variable {d : ℕ}

/-- **Definition 2 (`Total_positivity.tex:140-143`)**: A function $f : \mathbb{R}^d \to
\mathbb{R}$ is **multivariate totally positive of order two according to the direction $\alpha$**
($\mathrm{MTP}_2(\alpha)$) if for all $x, y \in \mathbb{R}^d$,
$$f(\alpha x)\, f(\alpha y) \le f(\alpha (x \sqcup y))\, f(\alpha (x \sqcap y)).$$ -/
def IsMTP2Dir (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, f (dirMul α x) * f (dirMul α y) ≤
    f (dirMul α (x ⊔ y)) * f (dirMul α (x ⊓ y))

/-- Definitional expansion of `IsMTP2Dir`. -/
theorem isMTP2Dir_def (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsMTP2Dir α f ↔ ∀ x y : Fin d → ℝ,
      f (dirMul α x) * f (dirMul α y) ≤ f (dirMul α (x ⊔ y)) * f (dirMul α (x ⊓ y)) :=
  Iff.rfl

/-- Characterization of `IsMTP2Dir`. -/
@[simp, grind =]
theorem isMTP2Dir_iff {α : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} :
    IsMTP2Dir α f ↔ ∀ x y : Fin d → ℝ,
      f (dirMul α x) * f (dirMul α y) ≤ f (dirMul α (x ⊔ y)) * f (dirMul α (x ⊓ y)) :=
  Iff.rfl

/-- `IsMTP2Dir α f` is definitionally `IsMultivariateTP2 (fun z ↦ f (dirMul α z))`. -/
theorem isMTP2Dir_iff_isMultivariateTP2_dirMul (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsMTP2Dir α f ↔ IsMultivariateTP2 (fun z : Fin d → ℝ ↦ f (dirMul α z)) :=
  Iff.rfl

/-- **Theorem 3 (`Total_positivity.tex:147-148`, label `pro:charac`, forward direction)**:
Every $\mathrm{MTP}_2(\alpha)$ function is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTP2Dir_implies_isMTPP2Dir {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : (Fin d → ℝ) → ℝ} (hf : IsMTP2Dir α f) :
    IsMTPP2Dir α f :=
  (isMTPP2Dir_iff_isPairwiseTP2_dirMul hα f).mpr
    ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf).isPairwiseTP2

/-- **Theorem 3 (`Total_positivity.tex:147-148`, label `pro:charac`, strictly positive
equivalence)**: For a strictly positive function $f : \mathbb{R}^d \to (0, \infty)$ and a sign
direction $\alpha$, $f$ is $\mathrm{MTP}_2(\alpha)$ if and only if $f$ is
$\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTP2Dir_iff_isMTPP2Dir_of_pos {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : (Fin d → ℝ) → ℝ} (hpos : ∀ x, 0 < f x) :
    IsMTP2Dir α f ↔ IsMTPP2Dir α f := by
  rw [isMTP2Dir_iff_isMultivariateTP2_dirMul, isMTPP2Dir_iff_isPairwiseTP2_dirMul hα]
  exact isMultivariateTP2_iff_isPairwiseTP2_of_pos fun z ↦ hpos (dirMul α z)

/-- **Theorem 3 (`Total_positivity.tex:147-148`, label `pro:charac`, Karlin–Rinott product-support
equivalence)**: For a nonnegative function $f : \mathbb{R}^d \to [0, \infty)$ whose positivity set
$\{z \mid 0 < f(z)\}$ is a Cartesian product $\prod_{i=0}^{d-1} S_i$ (e.g., $(0, \infty)^d$ or any
open/closed box), $f$ is $\mathrm{MTP}_2(\alpha)$ if and only if $f$ is
$\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTP2Dir_iff_isMTPP2Dir_of_prodSupport {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : (Fin d → ℝ) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (S : Fin d → Set ℝ) (hsupp : ∀ z, 0 < f z ↔ ∀ i, z i ∈ S i) :
    IsMTP2Dir α f ↔ IsMTPP2Dir α f := by
  refine ⟨isMTP2Dir_implies_isMTPP2Dir hα, fun hf ↦ ?_⟩
  have hpw : IsPairwiseTP2 (fun z : Fin d → ℝ ↦ f (dirMul α z)) :=
    (isMTPP2Dir_iff_isPairwiseTP2_dirMul hα f).mp hf
  rw [isMTP2Dir_iff]
  intro x y
  rcases (hf_nonneg (dirMul α x)).eq_or_lt with hx0 | hx
  · rw [← hx0, zero_mul]
    exact mul_nonneg (hf_nonneg _) (hf_nonneg _)
  rcases (hf_nonneg (dirMul α y)).eq_or_lt with hy0 | hy
  · rw [← hy0, mul_zero]
    exact mul_nonneg (hf_nonneg _) (hf_nonneg _)
  have hxS : ∀ i, dirMul α x i ∈ S i := (hsupp _).mp hx
  have hyS : ∀ i, dirMul α y i ∈ S i := (hsupp _).mp hy
  let pick : Fin d → Bool → ℝ := fun i b ↦ if b then max (x i) (y i) else min (x i) (y i)
  let g : (Fin d → Bool) → ℝ := fun b ↦ f (dirMul α fun i ↦ pick i (b i))
  have hg_pos : ∀ b : Fin d → Bool, 0 < g b := fun b ↦ (hsupp _).mpr fun i ↦ by
    dsimp [pick]
    rcases le_total (x i) (y i) with hxy | hyx
    · cases b i
      · simpa [min_eq_left hxy] using hxS i
      · simpa [max_eq_right hxy] using hyS i
    · cases b i
      · simpa [min_eq_right hyx] using hyS i
      · simpa [max_eq_left hyx] using hxS i
  have hpick_mono : ∀ i, Monotone (pick i) := fun i a b hab ↦ by
    cases a <;> cases b
    · exact le_rfl
    · exact min_le_max
    · exact absurd hab (by decide)
    · exact le_rfl
  have hg_pw : IsPairwiseTP2 g := by
    intro i j hij b u u' v v' hu hv
    have hupd (a c : Bool) :
        (fun k ↦ pick k (Function.update (Function.update b i a) j c k)) =
          Function.update (Function.update (fun k ↦ pick k (b k)) i (pick i a)) j (pick j c) := by
      ext k; simp only [Function.update_apply]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · rfl
    dsimp only [g]
    rw [hupd u' v, hupd u v', hupd u v, hupd u' v']
    exact hpw i j hij (fun k ↦ pick k (b k)) (hpick_mono i hu) (hpick_mono j hv)
  have hg_mtp2 : IsMultivariateTP2 g := hg_pw.isMultivariateTP2_of_pos hg_pos
  let bx : Fin d → Bool := fun i ↦ decide (y i < x i)
  let by_ : Fin d → Bool := fun i ↦ decide (x i ≤ y i)
  have hbx : (fun i ↦ pick i (bx i)) = x := funext fun i ↦ by
    by_cases h : y i < x i
    · simp [pick, bx, h, max_eq_left h.le]
    · simp [pick, bx, h, min_eq_left (not_lt.mp h)]
  have hby : (fun i ↦ pick i (by_ i)) = y := funext fun i ↦ by
    by_cases h : x i ≤ y i
    · simp [pick, by_, h]
    · simp [pick, by_, h, min_eq_right (not_le.mp h).le]
  have hsup : (fun i ↦ pick i ((bx ⊔ by_) i)) = x ⊔ y := funext fun i ↦ by
    have h1 : (bx ⊔ by_) i = true := by
      change (decide (y i < x i) || decide (x i ≤ y i)) = true
      by_cases h : x i ≤ y i <;> simp [h, not_le.mp]
    simp [pick, h1]
  have hinf : (fun i ↦ pick i ((bx ⊓ by_) i)) = x ⊓ y := funext fun i ↦ by
    have h1 : (bx ⊓ by_) i = false := by
      change (decide (y i < x i) && decide (x i ≤ y i)) = false
      by_cases h : x i ≤ y i
      · simp [h, not_lt.mpr h]
      · simp [h]
    simp [pick, h1]
  have hstep := hg_mtp2 bx by_
  dsimp only [g] at hstep
  rwa [hbx, hby, hsup, hinf] at hstep

/-- Upper split vector $\mathbf{x}'^{j} = (x'_0, \dots, x'_{j-1}, x_j, \dots, x_{d-1})$ at
cut index $j \in \{1, \dots, d - 1\}$ (Eq. (3.2)). -/
def cutUpper (j : ℕ) (x x' : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ if (k : ℕ) < j then x' k else x k

/-- Coordinate evaluation of `cutUpper`. -/
@[simp, grind =]
theorem cutUpper_apply (j : ℕ) (x x' : Fin d → ℝ) (k : Fin d) :
    cutUpper j x x' k = if (k : ℕ) < j then x' k else x k := by
  unfold cutUpper; rfl

/-- Lower split vector $\mathbf{x}^{j} = (x_0, \dots, x_{j-1}, x'_j, \dots, x'_{d-1})$ at
cut index $j \in \{1, \dots, d - 1\}$ (Eq. (3.2)). -/
def cutLower (j : ℕ) (x x' : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ if (k : ℕ) < j then x k else x' k

/-- Coordinate evaluation of `cutLower`. -/
@[simp, grind =]
theorem cutLower_apply (j : ℕ) (x x' : Fin d → ℝ) (k : Fin d) :
    cutLower j x x' k = if (k : ℕ) < j then x k else x' k := by
  unfold cutLower; rfl

/-- When $x \le x'$, the coordinatewise supremum of `cutUpper j x x'` and `cutLower j x x'` is
$x'$. -/
theorem cutUpper_sup_cutLower {j : ℕ} {x x' : Fin d → ℝ} (hxx' : x ≤ x') :
    cutUpper j x x' ⊔ cutLower j x x' = x' := by
  ext k
  simp only [Pi.sup_apply, cutUpper, cutLower]
  split_ifs
  · exact sup_of_le_left (hxx' k)
  · exact sup_of_le_right (hxx' k)

/-- When $x \le x'$, the coordinatewise infimum of `cutUpper j x x'` and `cutLower j x x'` is
$x$. -/
theorem cutUpper_inf_cutLower {j : ℕ} {x x' : Fin d → ℝ} (hxx' : x ≤ x') :
    cutUpper j x x' ⊓ cutLower j x x' = x := by
  ext k
  simp only [Pi.inf_apply, cutUpper, cutLower]
  split_ifs
  · exact inf_of_le_right (hxx' k)
  · exact inf_of_le_left (hxx' k)

/-- **Proposition 4 (`Total_positivity.tex:175-180`, label `pro:charden`, forward direction)**:
If $h$ is $\mathrm{MTP}_2(\alpha)$, then for every $x \le x'$ in $\mathbb{R}^d$ and every cut
$1 \le j \le d - 1$, $h(\alpha x'^j)\, h(\alpha x^j) \le h(\alpha x)\, h(\alpha x')$. -/
theorem isMTP2Dir_implies_cut_ineq {α : Fin d → ℝ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsMTP2Dir α h) {x x' : Fin d → ℝ} (hxx' : x ≤ x')
    {j : ℕ} (_hj1 : 1 ≤ j) (_hjd : j ≤ d - 1) :
    h (dirMul α (cutUpper j x x')) * h (dirMul α (cutLower j x x')) ≤
      h (dirMul α x) * h (dirMul α x') := by
  have hstep := hh (cutUpper j x x') (cutLower j x x')
  rwa [cutUpper_sup_cutLower hxx', cutUpper_inf_cutLower hxx', mul_comm (h (dirMul α x'))] at hstep

/-- **Proposition 4 (`Total_positivity.tex:175-180`, label `pro:charden`, reduction to
$\mathrm{MTPP}_2(\alpha)$)**: If $h(\alpha x'^j)\, h(\alpha x^j) \le h(\alpha x)\, h(\alpha x')$
holds for all $x \le x'$ and $1 \le j \le d - 1$, then $h$ is $\mathrm{MTPP}_2(\alpha)$. -/
theorem cut_ineq_implies_isMTPP2Dir {α : Fin d → ℝ} (hα : IsSignDirection α)
    {h : (Fin d → ℝ) → ℝ}
    (hcut : ∀ ⦃x x' : Fin d → ℝ⦄, x ≤ x' → ∀ ⦃j : ℕ⦄, 1 ≤ j → j ≤ d - 1 →
      h (dirMul α (cutUpper j x x')) * h (dirMul α (cutLower j x x')) ≤
        h (dirMul α x) * h (dirMul α x')) :
    IsMTPP2Dir α h := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα]
  intro i j hij z u u' v v' hu hv
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j u u' v v'
  · have hji : (j : ℕ) < (i : ℕ) :=
      lt_of_le_of_ne (not_lt.mp hlt) (fun h_eq ↦ hij (Fin.ext h_eq).symm)
    have hcomm : ∀ a b : ℝ,
        Function.update (Function.update z i a) j b =
          Function.update (Function.update z j b) i a :=
      fun a b ↦ Function.update_comm hij a b z
    simpa only [hcomm, mul_comm] using this j i hij.symm hv hu hji
  let x : Fin d → ℝ := Function.update (Function.update z i u) j v
  let x' : Fin d → ℝ := Function.update (Function.update z i u') j v'
  have hxx' : x ≤ x' := by
    intro k
    simp only [x, x', Function.update_apply]
    split_ifs <;> simp_all
  have hj1 : 1 ≤ (j : ℕ) := by omega
  have hjd : (j : ℕ) ≤ d - 1 := by omega
  have hup : cutUpper (j : ℕ) x x' = Function.update (Function.update z i u') j v := by
    ext k
    simp only [cutUpper, x, x', Function.update_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj, hlt]
      · simp [hkj, hki]
  have hlo : cutLower (j : ℕ) x x' = Function.update (Function.update z i u) j v' := by
    ext k
    simp only [cutLower, x, x', Function.update_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj, hlt]
      · simp [hkj, hki]
  have hstep := hcut hxx' hj1 hjd
  rwa [hup, hlo] at hstep

/-- **Proposition 4 (`Total_positivity.tex:175-180`, label `pro:charden`, full equivalence
for strictly positive densities)**: When $h(x) > 0$ for all $x \in \mathbb{R}^d$, $h$ is
$\mathrm{MTP}_2(\alpha)$ if and only if Eq. (3.2) holds for all $x \le x'$ and $1 \le j \le d - 1$.
-/
theorem isMTP2Dir_iff_cut_ineq_of_pos {α : Fin d → ℝ} (hα : IsSignDirection α)
    {h : (Fin d → ℝ) → ℝ} (hpos : ∀ x, 0 < h x) :
    IsMTP2Dir α h ↔
      ∀ ⦃x x' : Fin d → ℝ⦄, x ≤ x' → ∀ ⦃j : ℕ⦄, 1 ≤ j → j ≤ d - 1 →
        h (dirMul α (cutUpper j x x')) * h (dirMul α (cutLower j x x')) ≤
          h (dirMul α x) * h (dirMul α x') :=
  ⟨fun hh _ _ hxx' _ hj1 hjd ↦ isMTP2Dir_implies_cut_ineq hh hxx' hj1 hjd,
   fun hcut ↦ (isMTP2Dir_iff_isMTPP2Dir_of_pos hα hpos).mpr (cut_ineq_implies_isMTPP2Dir hα hcut)⟩

/-- **Proposition 4 (`Total_positivity.tex:175-180`, label `pro:charden`, full equivalence
for product-supported densities)**: For a nonnegative function $h : \mathbb{R}^d \to [0, \infty)$
whose positivity set $\{z \mid 0 < h(z)\}$ is a Cartesian product $\prod_{i=0}^{d-1} S_i$, $h$ is
$\mathrm{MTP}_2(\alpha)$ if and only if Eq. (3.2) holds for all $x \le x'$ and $1 \le j \le d - 1$.
-/
theorem isMTP2Dir_iff_cut_ineq_of_prodSupport {α : Fin d → ℝ} (hα : IsSignDirection α)
    {h : (Fin d → ℝ) → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    (S : Fin d → Set ℝ) (hsupp : ∀ z, 0 < h z ↔ ∀ i, z i ∈ S i) :
    IsMTP2Dir α h ↔
      ∀ ⦃x x' : Fin d → ℝ⦄, x ≤ x' → ∀ ⦃j : ℕ⦄, 1 ≤ j → j ≤ d - 1 →
        h (dirMul α (cutUpper j x x')) * h (dirMul α (cutLower j x x')) ≤
          h (dirMul α x) * h (dirMul α x') :=
  ⟨fun hh _ _ hxx' _ hj1 hjd ↦ isMTP2Dir_implies_cut_ineq hh hxx' hj1 hjd,
   fun hcut ↦ (isMTP2Dir_iff_isMTPP2Dir_of_prodSupport hα hh_nonneg S hsupp).mpr
     (cut_ineq_implies_isMTPP2Dir hα hcut)⟩

private theorem witness_dirMTP2_nonseparable :
    let α : Fin 2 → ℝ := ![1, -1]
    let f : (Fin 2 → ℝ) → ℝ := fun z ↦ Real.exp (-(z 0 * z 1))
    IsSignDirection α ∧ (∀ z, 0 < f z) ∧ IsMTP2Dir α f ∧ IsMTPP2Dir α f := by
  let α : Fin 2 → ℝ := ![1, -1]
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ Real.exp (-(z 0 * z 1))
  have hα : IsSignDirection α := isSignDirection_iff.mpr fun i ↦ by
    fin_cases i <;> simp [α]
  have hpos : ∀ z, 0 < f z := fun z ↦ Real.exp_pos _
  have hmtp2 : IsMTP2Dir α f := by
    rw [isMTP2Dir_iff]
    intro x y
    simp only [f, dirMul_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h00 : (x ⊔ y) 0 = max (x 0) (y 0) := rfl
    have h01 : (x ⊔ y) 1 = max (x 1) (y 1) := rfl
    have h10 : (x ⊓ y) 0 = min (x 0) (y 0) := rfl
    have h11 : (x ⊓ y) 1 = min (x 1) (y 1) := rfl
    rw [h00, h01, h10, h11]
    rcases le_total (x 0) (y 0) with h0 | h0 <;> rcases le_total (x 1) (y 1) with h1 | h1 <;>
      simp [h0, h1] <;> nlinarith
  exact ⟨hα, hpos, hmtp2, isMTP2Dir_implies_isMTPP2Dir hα hmtp2⟩

end MTP2DirAndCharacterizations

end Papers.arxiv_2501_08939
