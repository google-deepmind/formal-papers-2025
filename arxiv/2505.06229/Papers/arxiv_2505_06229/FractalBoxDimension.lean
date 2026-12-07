module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.FractalInterpolation
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06229.SigmoidalKernel

/-!
# Box-Counting Dimension of $\alpha$-Fractal Graphs

Formalizes the box-counting dimension analysis for graphs of Barnsley–Navascués $\alpha$-fractal
interpolation functions $f^\alpha$ from Section 4 (Proposition 4.1) of Bhat,
Khan, and Mursaleen (`arXiv:2505.06229v2`).

Specifically, using the canonical `Metric.lowerBoxDim` and `Metric.upperBoxDim` invariants on
$\mathbb{R}$ and on $\mathbb{R} \times \mathbb{R}$ (equipped with the sup metric), we prove:
1. Exact box-counting dimensions $\underline{\dim}_{\mathrm{B}}([a, b]) =
   \overline{\dim}_{\mathrm{B}}([a, b]) = 1$ for any $a < b$, and
   $\underline{\dim}_{\mathrm{B}}(G(g)) = \overline{\dim}_{\mathrm{B}}(G(g)) = 1$ for graphs of
   Lipschitz functions on $[a, b]$.
2. Unconditional lower bounds $1 \le \underline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le
   \overline{\dim}_{\mathrm{B}}(G(f^\alpha))$ for any strictly monotone partition of $[p_0, p_N]$
   ($N \ge 1$) via the $1$-Lipschitz projection `Prod.fst`.
3. Repaired Proposition 4.1 for uniform $N$-subinterval partitions ($N \ge 2$) and $\mu$-Hölder
   ($0 < \mu \le 1$) or Lipschitz ($\mu = 1$) data $f, s$: via level-$k$ cylinder oscillation
   recursion and external box coverings over $N^k$ cylinders, we establish the sharp upper bounds
   $\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le 2 - \mu$ when $\kappa \le N^{1 - \mu}$, and
   $\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le \max(2 - \mu, 1 + \log_N \kappa)$ when
   $\kappa = \sum_{i=0}^{N-1} |\alpha_i| > 0$, specializing for Lipschitz $f, s$ to exact
   dimension $1$ when $\kappa \le 1$ and $\le 1 + \log_N \kappa$ when $\kappa > 1$.
4. Non-degenerate $N = 3$ witnesses in both regimes ($\kappa \le 1$ and $\kappa > 1$).

## Main declarations

- `Papers.arxiv_2505_06229.lowerBoxDim_Icc_eq_one`,
  `Papers.arxiv_2505_06229.upperBoxDim_Icc_eq_one`.
- `Papers.arxiv_2505_06229.lowerBoxDim_graph_of_lipschitzOnWith`,
  `Papers.arxiv_2505_06229.upperBoxDim_graph_of_lipschitzOnWith`.
- `Papers.arxiv_2505_06229.one_le_lowerBoxDim_alphaFractalGraph`,
  `Papers.arxiv_2505_06229.one_le_upperBoxDim_alphaFractalGraph`.
- `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_le`,
  `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_log`,
  `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_eq_one_of_lipschitzOn`,
  `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_lipschitzOn`,
  `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt`.
- `Papers.arxiv_2505_06229.exists_alphaFractalGraph_boxDim_eq_one_witness`,
  `Papers.arxiv_2505_06229.exists_alphaFractalGraph_boxDim_le_log_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Repaired Proposition 4.1 (lines 503–512):
    `Papers.arxiv_2505_06229.one_le_lowerBoxDim_alphaFractalGraph`,
    `Papers.arxiv_2505_06229.one_le_upperBoxDim_alphaFractalGraph`,
    `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_le`,
    `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_log`,
    `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_eq_one_of_lipschitzOn`,
    `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_lipschitzOn`,
    `Papers.arxiv_2505_06229.upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt`.

## Formalization Notes

- In `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`),
  Proposition 4.1 (lines 503–512) asserts the exact equality
  $D = 1 + \log_N \kappa$ for $\kappa > 1$ (and $D = 1$ otherwise) without requiring a uniform
  partition, without requiring Lipschitz ($\mu = 1$) regularity of $f, \ss$ (for $0 < \mu < 1$, a
  Hölder function $f$ alone can have graph box dimension $> 1$ even at $\alpha = 0$), and without
  ruling out cancellation between $f$ and $\alpha_i \ss$. The repaired bounds formalized here hold
  unconditionally on uniform partitions for all $0 < \mu \le 1$ and specialize to exact
  dimension $1$ for Lipschitz data with $\kappa \le 1$.
-/

public section

namespace Papers.arxiv_2505_06229

section IntervalsAndGraphs

open Set
open scoped NNReal

private lemma biLipschitzOnWith_affine_Icc {a b : ℝ} (hab : a < b) :
    let d : ℝ≥0 := ⟨b - a, (sub_pos.mpr hab).le⟩
    BiLipschitzOnWith d⁻¹ d (fun t : ℝ ↦ a + (b - a) * t) (Set.Icc (0 : ℝ) 1) ∧
      (fun t : ℝ ↦ a + (b - a) * t) '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
  have hd_pos : 0 < b - a := sub_pos.mpr hab
  let d : ℝ≥0 := ⟨b - a, hd_pos.le⟩
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let φ : ℝ → ℝ := fun t ↦ a + (b - a) * t
  have hdist : ∀ x y : ℝ, dist (φ x) (φ y) = (d : ℝ) * dist x y := fun x y ↦ by
    simp only [φ, Real.dist_eq]
    have hsub : a + (b - a) * x - (a + (b - a) * y) = (b - a) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos hd_pos]
    rfl
  refine ⟨biLipschitzOnWith_iff_dist.mpr fun x _ y _ ↦ ⟨?_, ?_⟩, ?_⟩
  · change dist x y ≤ ((d⁻¹ : ℝ≥0) : ℝ) * dist (φ x) (φ y)
    rw [hdist x y, NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  · rw [hdist x y]
  · ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hax, hxb⟩
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hax) hd_pos.le,
        (div_le_one hd_pos).mpr (by linarith)⟩, ?_⟩
      dsimp [φ]
      rw [mul_div_cancel₀ _ hd_pos.ne']
      ring

/-- The lower box-counting dimension of any nondegenerate compact interval $[a, b]$ ($a < b$) is
$1$. -/
theorem lowerBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) :
    Metric.lowerBoxDim (Set.Icc a b) = 1 := by
  obtain ⟨hbl, himg⟩ := biLipschitzOnWith_affine_Icc hab
  rw [← himg, hbl.lowerBoxDim_image, Metric.lowerBoxDim_Icc_zero_one]

/-- The upper box-counting dimension of any nondegenerate compact interval $[a, b]$ ($a < b$) is
$1$. -/
theorem upperBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) :
    Metric.upperBoxDim (Set.Icc a b) = 1 := by
  obtain ⟨hbl, himg⟩ := biLipschitzOnWith_affine_Icc hab
  rw [← himg, hbl.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]

private lemma biLipschitzOnWith_graph_of_lipschitzOnWith {L : ℝ≥0} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : LipschitzOnWith L g S) :
    BiLipschitzOnWith 1 (max 1 L) (fun x : ℝ ↦ (x, g x)) S := by
  refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · have h1 : (1 : ℝ) ≤ ((max 1 L : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left (1 : ℝ≥0) L
    exact (one_mul (dist x y)).symm.le.trans (mul_le_mul_of_nonneg_right h1 dist_nonneg)
  · have hL : (L : ℝ) ≤ ((max 1 L : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right (1 : ℝ≥0) L
    exact (hg.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)

/-- The graph of any $L$-Lipschitz function on $[a, b]$ ($a < b$) has lower box-counting dimension
$1$ in $\mathbb{R} \times \mathbb{R}$. -/
theorem lowerBoxDim_graph_of_lipschitzOnWith {a b : ℝ} (hab : a < b) {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzOnWith L g (Set.Icc a b)) :
    Metric.lowerBoxDim ((fun x : ℝ ↦ (x, g x)) '' Set.Icc a b) = 1 := by
  rw [(biLipschitzOnWith_graph_of_lipschitzOnWith hg).lowerBoxDim_image,
    lowerBoxDim_Icc_eq_one hab]

/-- The graph of any $L$-Lipschitz function on $[a, b]$ ($a < b$) has upper box-counting dimension
$1$ in $\mathbb{R} \times \mathbb{R}$. -/
theorem upperBoxDim_graph_of_lipschitzOnWith {a b : ℝ} (hab : a < b) {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzOnWith L g (Set.Icc a b)) :
    Metric.upperBoxDim ((fun x : ℝ ↦ (x, g x)) '' Set.Icc a b) = 1 := by
  rw [(biLipschitzOnWith_graph_of_lipschitzOnWith hg).upperBoxDim_image,
    upperBoxDim_Icc_eq_one hab]

private lemma lowerBoxDim_image_le_of_lipschitzOnWith_one {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith 1 f A) :
    Metric.lowerBoxDim (f '' A) ≤ Metric.lowerBoxDim A := by
  by_cases hA : Bornology.IsBounded A
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := C) (s := s) ⟨?_, fun δ hδ ↦ ?_⟩
    · obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hA
      refine Metric.isBounded_iff.mpr ⟨max D 0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hfx : dist (f x) (f y) ≤ 1 * dist x y := by simpa using hf.dist_le_mul x hx y hy
      exact hfx.trans (by simpa using (hD hx hy).trans (le_max_left D 0))
    · obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ
      refine ⟨ε, hε0, hεδ, ?_⟩
      have hcov_img : Metric.coveringNumber ε (f '' A) ≤ Metric.coveringNumber ε A := by
        simpa only [one_mul] using Metric.coveringNumber_image_le_of_lipschitzOnWith hf
      exact (ENat.toENNReal_mono hcov_img).trans hcov
  · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hA]
    exact le_top

private lemma fst_image_alphaFractalGraph {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hα : Dynamics.IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N))) :
    Prod.fst '' alphaFractalGraph hp hα hs hf h0 hN = Set.Icc (p 0) (p (Fin.last N)) := by
  ext x
  simp only [mem_image, mem_alphaFractalGraph_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨t, ht, heq⟩, rfl⟩
    have hta : t = a := (Prod.ext_iff.mp heq).1
    exact hta ▸ ht
  · intro hx
    exact ⟨x, alphaFractalFun hp hα hs hf h0 hN x, ⟨x, hx, rfl⟩, rfl⟩

/-- Every $\alpha$-fractal graph over a strictly monotone partition of $[p_0, p_N]$ ($N \ge 1$)
has lower box-counting dimension at least $1$. -/
theorem one_le_lowerBoxDim_alphaFractalGraph {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hα : Dynamics.IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N))) :
    1 ≤ Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) := by
  have hlt : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hfst : LipschitzOnWith 1 (Prod.fst : ℝ × ℝ → ℝ)
      (alphaFractalGraph hp hα hs hf h0 hN) :=
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      exact le_max_left _ _
  calc
    (1 : ENNReal) = Metric.lowerBoxDim (Set.Icc (p 0) (p (Fin.last N))) :=
        (lowerBoxDim_Icc_eq_one hlt).symm
    _ = Metric.lowerBoxDim (Prod.fst '' alphaFractalGraph hp hα hs hf h0 hN) := by
        rw [fst_image_alphaFractalGraph]
    _ ≤ Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) :=
        lowerBoxDim_image_le_of_lipschitzOnWith_one hfst

/-- Every $\alpha$-fractal graph over a strictly monotone partition of $[p_0, p_N]$ ($N \ge 1$)
has upper box-counting dimension at least $1$. -/
theorem one_le_upperBoxDim_alphaFractalGraph {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hα : Dynamics.IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N))) :
    1 ≤ Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) :=
  (one_le_lowerBoxDim_alphaFractalGraph hp hα hs hf h0 hN).trans
    (Metric.lowerBoxDim_le_upperBoxDim _)

end IntervalsAndGraphs

section UniformPartitionAndCylinders

open Dynamics Set

private lemma fifScaleCoeff_eq_inv_of_uniform {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (i : Fin N) :
    fifScaleCoeff p i = (N : ℝ)⁻¹ := by
  have hba : p (Fin.last N) - p 0 ≠ 0 :=
    (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fifScaleCoeff_apply, hp_unif i.succ, hp_unif i.castSucc]
  have hnum :
      (p 0 + ((i.succ : ℕ) : ℝ) * ((p (Fin.last N) - p 0) / N)) -
        (p 0 + ((i.castSucc : ℕ) : ℝ) * ((p (Fin.last N) - p 0) / N)) =
        (p (Fin.last N) - p 0) / N := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hnum]
  field_simp [hba, hN0]

private lemma fifSubMap_sub_of_uniform {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (i : Fin N) (t₁ t₂ : ℝ) :
    fifSubMap p i t₁ - fifSubMap p i t₂ = (N : ℝ)⁻¹ * (t₁ - t₂) := by
  rw [fifSubMap_apply, fifSubMap_apply, fifScaleCoeff_eq_inv_of_uniform hp hp_unif i]
  ring

private noncomputable def cylMap {N : ℕ} (p : Fin (N + 1) → ℝ) :
    ∀ k : ℕ, (Fin k → Fin N) → ℝ → ℝ
  | 0, _, t => t
  | k + 1, w, t => fifSubMap p (w 0) (cylMap p k (Fin.tail w) t)

private noncomputable def cylSet {N : ℕ} (p : Fin (N + 1) → ℝ) (k : ℕ) (w : Fin k → Fin N) :
    Set ℝ :=
  cylMap p k w '' Set.Icc (p 0) (p (Fin.last N))

private lemma cylMap_mem_Icc {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p) :
    ∀ (k : ℕ) (w : Fin k → Fin N) {t : ℝ},
      t ∈ Set.Icc (p 0) (p (Fin.last N)) →
      cylMap p k w t ∈ Set.Icc (p 0) (p (Fin.last N))
  | 0, _, _, ht => ht
  | k + 1, w, t, ht => by
      have hsub : cylMap p k (Fin.tail w) t ∈ Set.Icc (p 0) (p (Fin.last N)) :=
        cylMap_mem_Icc hp k (Fin.tail w) ht
      have himg : fifSubMap p (w 0) (cylMap p k (Fin.tail w) t) ∈
          Set.Icc (p (w 0).castSucc) (p (w 0).succ) :=
        (image_fifSubMap_Icc hp (w 0)) ▸ mem_image_of_mem _ hsub
      exact Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _)) himg

private lemma cylSet_subset_Icc {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (k : ℕ) (w : Fin k → Fin N) :
    cylSet p k w ⊆ Set.Icc (p 0) (p (Fin.last N)) := by
  rintro _ ⟨t, ht, rfl⟩
  exact cylMap_mem_Icc hp k w ht

private lemma iUnion_cylSet_eq_Icc {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) :
    ∀ k : ℕ, (⋃ w : Fin k → Fin N, cylSet p k w) = Set.Icc (p 0) (p (Fin.last N))
  | 0 => by
      refine Subset.antisymm (iUnion_subset fun w ↦ cylSet_subset_Icc hp 0 w) fun x hx ↦ ?_
      exact mem_iUnion.mpr ⟨Fin.elim0, x, hx, rfl⟩
  | k + 1 => by
      refine Subset.antisymm (iUnion_subset fun w ↦ cylSet_subset_Icc hp (k + 1) w)
        fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hp.monotone).symm ▸ hx)
      obtain ⟨u, hu, hux⟩ := (image_fifSubMap_Icc hp i).symm ▸ hi
      obtain ⟨w', hw'⟩ := mem_iUnion.mp ((iUnion_cylSet_eq_Icc hp k).symm ▸ hu)
      obtain ⟨t, ht, rfl⟩ := hw'
      refine mem_iUnion.mpr ⟨Fin.cons i w', t, ht, ?_⟩
      simpa [cylMap] using hux

private lemma cylMap_sub {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N)) :
    ∀ (k : ℕ) (w : Fin k → Fin N) (t₁ t₂ : ℝ),
      cylMap p k w t₁ - cylMap p k w t₂ = ((N : ℝ)⁻¹) ^ k * (t₁ - t₂)
  | 0, _, t₁, t₂ => by simp [cylMap]
  | k + 1, w, t₁, t₂ => by
      rw [cylMap, cylMap, fifSubMap_sub_of_uniform hp hp_unif (w 0),
        cylMap_sub hp hp_unif k (Fin.tail w), pow_succ']
      ring

private lemma dist_cylMap_mid_le {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (k : ℕ) (w : Fin k → Fin N) {t : ℝ} (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    dist (cylMap p k w t) (cylMap p k w ((p 0 + p (Fin.last N)) / 2)) ≤
      (p (Fin.last N) - p 0) / (2 * (N : ℝ) ^ k) := by
  rw [Real.dist_eq, cylMap_sub hp hp_unif k w, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)]
  have hmid : |t - (p 0 + p (Fin.last N)) / 2| ≤ (p (Fin.last N) - p 0) / 2 :=
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc
    ((N : ℝ)⁻¹) ^ k * |t - (p 0 + p (Fin.last N)) / 2|
      ≤ ((N : ℝ)⁻¹) ^ k * ((p (Fin.last N) - p 0) / 2) :=
        mul_le_mul_of_nonneg_left hmid (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)
    _ = (p (Fin.last N) - p 0) / (2 * (N : ℝ) ^ k) := by
        rw [inv_pow]
        ring

private lemma dist_le_of_mem_cylSet {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (k : ℕ) (w : Fin k → Fin N) {x y : ℝ}
    (hx : x ∈ cylSet p k w) (hy : y ∈ cylSet p k w) :
    dist x y ≤ (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, ht₂, rfl⟩ := hy
  rw [Real.dist_eq, cylMap_sub hp hp_unif k w, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)]
  have hdiff : |t₁ - t₂| ≤ p (Fin.last N) - p 0 := abs_le.mpr
    ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  calc
    ((N : ℝ)⁻¹) ^ k * |t₁ - t₂| ≤ ((N : ℝ)⁻¹) ^ k * (p (Fin.last N) - p 0) :=
        mul_le_mul_of_nonneg_left hdiff (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)
    _ = (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by
        rw [inv_pow]
        ring

private def wordConsEquiv (N k : ℕ) : Fin N × (Fin k → Fin N) ≃ (Fin (k + 1) → Fin N) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by ext <;> simp
  right_inv w := by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

end UniformPartitionAndCylinders

section CylinderOscillationAndCovering

open Dynamics Filter Set
open scoped NNReal Topology

private noncomputable def cylOsc {N : ℕ} (p : Fin (N + 1) → ℝ) (g : ℝ → ℝ)
    (k : ℕ) (w : Fin k → Fin N) : ℝ :=
  Metric.diam (g '' cylSet p k w)

private noncomputable def sumCylOsc {N : ℕ} (p : Fin (N + 1) → ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ w : Fin k → Fin N, cylOsc p g k w

private lemma isBounded_image_cylSet {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))))
    (k : ℕ) (w : Fin k → Fin N) :
    Bornology.IsBounded (g '' cylSet p k w) :=
  (isCompact_Icc.image_of_continuousOn hg).isBounded.subset
    (image_mono (cylSet_subset_Icc hp k w))

private lemma cylOsc_succ_le {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0}
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (k : ℕ) (w : Fin (k + 1) → Fin N) :
    cylOsc p (alphaFractalFun hp hα hs hf h0 hN) (k + 1) w ≤
      |α (w 0)| * cylOsc p (alphaFractalFun hp hα hs hf h0 hN) k (Fin.tail w) +
        (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ) +
        |α (w 0)| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ) := by
  let g := alphaFractalFun hp hα hs hf h0 hN
  have hg_cont : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))) :=
    continuousOn_alphaFractalFun hp hα hs hf h0 hN
  have hRHS_nonneg : 0 ≤
      |α (w 0)| * cylOsc p g k (Fin.tail w) +
        (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ) +
        |α (w 0)| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ) := by
    have hL : 0 ≤ p (Fin.last N) - p 0 :=
      (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))).le
    have h1 : 0 ≤ |α (w 0)| * cylOsc p g k (Fin.tail w) :=
      mul_nonneg (abs_nonneg _) Metric.diam_nonneg
    have h2 : 0 ≤ (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ) :=
      mul_nonneg Kf.coe_nonneg (Real.rpow_nonneg (div_nonneg hL (by positivity)) _)
    have h3 : 0 ≤ |α (w 0)| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) Ks.coe_nonneg)
        (Real.rpow_nonneg (div_nonneg hL (by positivity)) _)
    linarith
  refine Metric.diam_le_of_forall_dist_le hRHS_nonneg ?_
  rintro _ ⟨x, ⟨t₁, ht₁, rfl⟩, rfl⟩ _ ⟨y, ⟨t₂, ht₂, rfl⟩, rfl⟩
  let u₁ := cylMap p k (Fin.tail w) t₁
  let u₂ := cylMap p k (Fin.tail w) t₂
  have hu₁_cyl : u₁ ∈ cylSet p k (Fin.tail w) := ⟨t₁, ht₁, rfl⟩
  have hu₂_cyl : u₂ ∈ cylSet p k (Fin.tail w) := ⟨t₂, ht₂, rfl⟩
  have hu₁_Icc : u₁ ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    cylSet_subset_Icc hp k (Fin.tail w) hu₁_cyl
  have hu₂_Icc : u₂ ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    cylSet_subset_Icc hp k (Fin.tail w) hu₂_cyl
  have hx₁_cyl : fifSubMap p (w 0) u₁ ∈ cylSet p (k + 1) w := ⟨t₁, ht₁, rfl⟩
  have hx₂_cyl : fifSubMap p (w 0) u₂ ∈ cylSet p (k + 1) w := ⟨t₂, ht₂, rfl⟩
  have hx₁_Icc : fifSubMap p (w 0) u₁ ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    cylSet_subset_Icc hp (k + 1) w hx₁_cyl
  have hx₂_Icc : fifSubMap p (w 0) u₂ ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    cylSet_subset_Icc hp (k + 1) w hx₂_cyl
  have h1 := alphaFractalFun_fifSubMap_eq hp hα hs hf h0 hN (w 0) hu₁_Icc
  have h2 := alphaFractalFun_fifSubMap_eq hp hα hs hf h0 hN (w 0) hu₂_Icc
  change dist (g (fifSubMap p (w 0) u₁)) (g (fifSubMap p (w 0) u₂)) ≤ _
  have hsub : g (fifSubMap p (w 0) u₁) - g (fifSubMap p (w 0) u₂) =
      α (w 0) * (g u₁ - g u₂) + (f (fifSubMap p (w 0) u₁) - f (fifSubMap p (w 0) u₂)) -
        α (w 0) * (s u₁ - s u₂) := by
    change alphaFractalFun hp hα hs hf h0 hN (fifSubMap p (w 0) u₁) -
        alphaFractalFun hp hα hs hf h0 hN (fifSubMap p (w 0) u₂) = _
    rw [h1, h2]
    ring
  have htri : dist (g (fifSubMap p (w 0) u₁)) (g (fifSubMap p (w 0) u₂)) ≤
      |α (w 0)| * dist (g u₁) (g u₂) +
        dist (f (fifSubMap p (w 0) u₁)) (f (fifSubMap p (w 0) u₂)) +
        |α (w 0)| * dist (s u₁) (s u₂) := by
    calc
      dist (g (fifSubMap p (w 0) u₁)) (g (fifSubMap p (w 0) u₂))
        = |α (w 0) * (g u₁ - g u₂) +
            (f (fifSubMap p (w 0) u₁) - f (fifSubMap p (w 0) u₂)) -
            α (w 0) * (s u₁ - s u₂)| := by rw [Real.dist_eq, hsub]
      _ ≤ |α (w 0) * (g u₁ - g u₂) +
            (f (fifSubMap p (w 0) u₁) - f (fifSubMap p (w 0) u₂))| +
            |α (w 0) * (s u₁ - s u₂)| := abs_sub _ _
      _ ≤ (|α (w 0) * (g u₁ - g u₂)| +
            |f (fifSubMap p (w 0) u₁) - f (fifSubMap p (w 0) u₂)|) +
            |α (w 0) * (s u₁ - s u₂)| := add_le_add (abs_add_le _ _) le_rfl
      _ = |α (w 0)| * dist (g u₁) (g u₂) +
            dist (f (fifSubMap p (w 0) u₁)) (f (fifSubMap p (w 0) u₂)) +
            |α (w 0)| * dist (s u₁) (s u₂) := by
          simp only [abs_mul, Real.dist_eq]
  have hg_osc : dist (g u₁) (g u₂) ≤ cylOsc p g k (Fin.tail w) :=
    Metric.dist_le_diam_of_mem (isBounded_image_cylSet hp hg_cont k (Fin.tail w))
      (mem_image_of_mem g hu₁_cyl) (mem_image_of_mem g hu₂_cyl)
  have hf_bound : dist (f (fifSubMap p (w 0) u₁)) (f (fifSubMap p (w 0) u₂)) ≤
      (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ) :=
    hf_hol.dist_le_of_le hx₁_Icc hx₂_Icc
      (dist_le_of_mem_cylSet hp hp_unif (k + 1) w hx₁_cyl hx₂_cyl)
  have hs_bound : dist (s u₁) (s u₂) ≤
      (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ) :=
    hs_hol.dist_le_of_le hu₁_Icc hu₂_Icc
      (dist_le_of_mem_cylSet hp hp_unif k (Fin.tail w) hu₁_cyl hu₂_cyl)
  have hmul_g := mul_le_mul_of_nonneg_left hg_osc (abs_nonneg (α (w 0)))
  have hmul_s := mul_le_mul_of_nonneg_left hs_bound (abs_nonneg (α (w 0)))
  linarith

private lemma sumCylOsc_succ_le {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (k : ℕ) :
    let g := alphaFractalFun hp hα hs hf h0 hN
    let κ := ∑ i : Fin N, |α i|
    let C₀ := ((Kf : ℝ) + κ * (Ks : ℝ)) * (p (Fin.last N) - p 0) ^ (μ : ℝ)
    sumCylOsc p g (k + 1) ≤ κ * sumCylOsc p g k + C₀ * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := by
  intro g κ C₀
  have hL_pos : 0 < p (Fin.last N) - p 0 := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have h1μ : 0 ≤ 1 - (μ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμ1)
  have hr_one : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (μ : ℝ)) := Real.one_le_rpow hN_one h1μ
  have hsplit : sumCylOsc p g (k + 1) =
      ∑ i : Fin N, ∑ w' : Fin k → Fin N, cylOsc p g (k + 1) (Fin.cons i w') := by
    rw [sumCylOsc, ← Fintype.sum_equiv (wordConsEquiv N k)
      (fun q ↦ cylOsc p g (k + 1) (Fin.cons q.1 q.2))
      (fun w ↦ cylOsc p g (k + 1) w) (fun _ ↦ rfl)]
    exact Fintype.sum_prod_type _
  have hbound : sumCylOsc p g (k + 1) ≤
      ∑ i : Fin N, ∑ w' : Fin k → Fin N,
        (|α i| * cylOsc p g k w' +
          (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ) +
          |α i| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ)) := by
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w' _ ↦ ?_
    have hstep := cylOsc_succ_le hp hp_unif hα hs hf h0 hN hf_hol hs_hol k (Fin.cons i w')
    simpa [wordConsEquiv] using hstep
  have hterm1 : (∑ i : Fin N, ∑ w' : Fin k → Fin N, |α i| * cylOsc p g k w') =
      κ * sumCylOsc p g k := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sumCylOsc]
    rfl
  have hcard : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    simp [Fintype.card_fin]
  have hpow_id : ∀ m : ℕ,
      (N : ℝ) ^ m * ((p (Fin.last N) - p 0) / (N : ℝ) ^ m) ^ (μ : ℝ) =
        (p (Fin.last N) - p 0) ^ (μ : ℝ) * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ m := fun m ↦ by
    have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN_pos m
    rw [Real.div_rpow hL_pos.le hNm_pos.le, ← Real.rpow_natCast (N : ℝ) m,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast ((N : ℝ) ^ (1 - (μ : ℝ))) m,
      ← Real.rpow_mul hN_pos.le, mul_comm (1 - (μ : ℝ)) (m : ℝ)]
    calc
      (N : ℝ) ^ (m : ℝ) * ((p (Fin.last N) - p 0) ^ (μ : ℝ) / (N : ℝ) ^ ((m : ℝ) * (μ : ℝ)))
        = (p (Fin.last N) - p 0) ^ (μ : ℝ) *
            ((N : ℝ) ^ (m : ℝ) * ((N : ℝ) ^ ((m : ℝ) * (μ : ℝ)))⁻¹) := by ring
      _ = (p (Fin.last N) - p 0) ^ (μ : ℝ) *
            ((N : ℝ) ^ (m : ℝ) * (N : ℝ) ^ (-((m : ℝ) * (μ : ℝ)))) := by
          rw [Real.rpow_neg hN_pos.le]
      _ = (p (Fin.last N) - p 0) ^ (μ : ℝ) * (N : ℝ) ^ ((m : ℝ) * (1 - (μ : ℝ))) := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          ring
  have hterm2 :
      (∑ _i : Fin N, ∑ _w' : Fin k → Fin N,
        (Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ)) =
        (Kf : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
    calc
      (N : ℝ) * ((N : ℝ) ^ k *
          ((Kf : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ)))
        = (Kf : ℝ) * ((N : ℝ) ^ (k + 1) *
            ((p (Fin.last N) - p 0) / (N : ℝ) ^ (k + 1)) ^ (μ : ℝ)) := by
          rw [pow_succ']
          ring
      _ = (Kf : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) *
            ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := by
          rw [hpow_id (k + 1)]
          ring
  have hterm3 :
      (∑ i : Fin N, ∑ _w' : Fin k → Fin N,
        |α i| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ)) ≤
        κ * (Ks : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) *
          ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hfac : ∀ i : Fin N,
        (N : ℝ) ^ k * (|α i| * (Ks : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ)) =
          |α i| * ((Ks : ℝ) *
            ((N : ℝ) ^ k * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ^ (μ : ℝ))) :=
      fun _ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, hpow_id k]
    have hpow_le : ((N : ℝ) ^ (1 - (μ : ℝ))) ^ k ≤ ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hr_one) k) hr_one
    have hcoeff_nonneg : 0 ≤ κ * (Ks : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) Ks.coe_nonneg)
        (Real.rpow_nonneg hL_pos.le _)
    calc
      κ * ((Ks : ℝ) * ((p (Fin.last N) - p 0) ^ (μ : ℝ) * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ k))
        = (κ * (Ks : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ)) * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ k := by
            ring
      _ ≤ (κ * (Ks : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ)) *
            ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
  simp_rw [Finset.sum_add_distrib] at hbound
  have hfinal : sumCylOsc p g (k + 1) ≤
      κ * sumCylOsc p g k +
        ((Kf : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) +
         κ * (Ks : ℝ) * (p (Fin.last N) - p 0) ^ (μ : ℝ) *
           ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1)) := by
    linarith [hbound, hterm1, hterm2, hterm3]
  refine hfinal.trans_eq ?_
  dsimp only [C₀]
  ring

private lemma sumCylOsc_le {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (k : ℕ) :
    let g := alphaFractalFun hp hα hs hf h0 hN
    let κ := ∑ i : Fin N, |α i|
    let C₀ := ((Kf : ℝ) + κ * (Ks : ℝ)) * (p (Fin.last N) - p 0) ^ (μ : ℝ)
    let M := max κ ((N : ℝ) ^ (1 - (μ : ℝ)))
    sumCylOsc p g k ≤ (sumCylOsc p g 0 + (k : ℝ) * C₀) * M ^ k := by
  intro g κ C₀ M
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have h1μ : 0 ≤ 1 - (μ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμ1)
  have hr_one : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (μ : ℝ)) := Real.one_le_rpow hN_one h1μ
  have hM_nonneg : 0 ≤ M := (zero_le_one.trans hr_one).trans (le_max_right _ _)
  have hκ_le_M : κ ≤ M := le_max_left _ _
  have hr_le_M : (N : ℝ) ^ (1 - (μ : ℝ)) ≤ M := le_max_right _ _
  induction k with
  | zero => simp
  | succ k ih =>
      have hrec := sumCylOsc_succ_le hp hp_unif hα hs hf h0 hN hμ1 hf_hol hs_hol k
      have hsum_nonneg : 0 ≤ sumCylOsc p g k := Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg
      have h1 : κ * sumCylOsc p g k ≤ M * ((sumCylOsc p g 0 + (k : ℝ) * C₀) * M ^ k) :=
        mul_le_mul hκ_le_M ih hsum_nonneg hM_nonneg
      have h2 : C₀ * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) ≤ C₀ * M ^ (k + 1) := by
        have hC₀_nonneg : 0 ≤ C₀ := by
          have hL : 0 ≤ p (Fin.last N) - p 0 :=
            (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))).le
          exact mul_nonneg (add_nonneg Kf.coe_nonneg
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) Ks.coe_nonneg))
            (Real.rpow_nonneg hL _)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hr_one) hr_le_M (k + 1)) hC₀_nonneg
      calc
        sumCylOsc p g (k + 1)
          ≤ κ * sumCylOsc p g k + C₀ * ((N : ℝ) ^ (1 - (μ : ℝ))) ^ (k + 1) := hrec
        _ ≤ M * ((sumCylOsc p g 0 + (k : ℝ) * C₀) * M ^ k) + C₀ * M ^ (k + 1) :=
            add_le_add h1 h2
        _ = (sumCylOsc p g 0 + ((k + 1 : ℕ) : ℝ) * C₀) * M ^ (k + 1) := by
            push_cast
            rw [pow_succ']
            ring

private lemma coveringNumber_alphaFractalGraph_le {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (k : ℕ) :
    let G := alphaFractalGraph hp hα hs hf h0 hN
    let g := alphaFractalFun hp hα hs hf h0 hN
    let L := p (Fin.last N) - p 0
    let δ : ℝ := L / (N : ℝ) ^ k
    let κ := ∑ i : Fin N, |α i|
    let C₀ := ((Kf : ℝ) + κ * (Ks : ℝ)) * L ^ (μ : ℝ)
    let M := max κ ((N : ℝ) ^ (1 - (μ : ℝ)))
    (Metric.coveringNumber (Real.toNNReal δ) G : ENNReal) ≤
      ENNReal.ofReal ((2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L + 1) * ((N : ℝ) * M) ^ k) := by
  intro G g L δ κ C₀ M
  have hL_pos : 0 < L := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) k
  have hδ_pos : 0 < δ := div_pos hL_pos hNk_pos
  let r_nn : ℝ≥0 := Real.toNNReal (δ / 2)
  have hr_eq : (r_nn : ℝ) = δ / 2 := Real.coe_toNNReal _ (div_pos hδ_pos two_pos).le
  have h2r_eq : 2 * r_nn = Real.toNNReal δ := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hr_eq, Real.coe_toNNReal _ hδ_pos.le]
    ring
  let mid : ℝ := (p 0 + p (Fin.last N)) / 2
  have hmid_mem : mid ∈ Set.Icc (p 0) (p (Fin.last N)) := by
    have hlt : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let cw : (Fin k → Fin N) → ℝ := fun w ↦ cylMap p k w mid
  let oscw : (Fin k → Fin N) → ℝ := fun w ↦ cylOsc p g k w
  let Mw : (Fin k → Fin N) → ℕ := fun w ↦ ⌊2 * oscw w / δ⌋₊
  let ypt : (Fin k → Fin N) → ℕ → ℝ :=
    fun w j ↦ (g (cw w) - oscw w) + ((j : ℝ) + 1 / 2) * δ
  let C_fin : Finset (ℝ × ℝ) :=
    Finset.univ.biUnion fun w : Fin k → Fin N ↦
      (Finset.range (Mw w + 1)).image fun j ↦ (cw w, ypt w j)
  have hg_cont : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))) :=
    continuousOn_alphaFractalFun hp hα hs hf h0 hN
  have hcov : Metric.IsCover r_nn G (C_fin : Set (ℝ × ℝ)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro z hz
    rw [mem_alphaFractalGraph_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp ((iUnion_cylSet_eq_Icc hp k).symm ▸ hx)
    obtain ⟨t, ht, rfl⟩ := hw
    have hcx_cyl : cylMap p k w t ∈ cylSet p k w := ⟨t, ht, rfl⟩
    have hcw_cyl : cw w ∈ cylSet p k w := ⟨mid, hmid_mem, rfl⟩
    have hdist_y : dist (g (cylMap p k w t)) (g (cw w)) ≤ oscw w :=
      Metric.dist_le_diam_of_mem (isBounded_image_cylSet hp hg_cont k w)
        (mem_image_of_mem g hcx_cyl) (mem_image_of_mem g hcw_cyl)
    rw [Real.dist_eq] at hdist_y
    have hy_nonneg : 0 ≤ g (cylMap p k w t) - (g (cw w) - oscw w) := by
      linarith [(abs_le.mp hdist_y).1]
    have hy_le : g (cylMap p k w t) - (g (cw w) - oscw w) ≤ 2 * oscw w := by
      linarith [(abs_le.mp hdist_y).2]
    let j : ℕ := ⌊(g (cylMap p k w t) - (g (cw w) - oscw w)) / δ⌋₊
    have hj_le : j ≤ Mw w := Nat.floor_mono (div_le_div_of_nonneg_right hy_le hδ_pos.le)
    have hj_mem : j ∈ Finset.range (Mw w + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    refine mem_iUnion₂.mpr ⟨(cw w, ypt w j),
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_univ w, Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩⟩), ?_⟩
    have hfl_le : (j : ℝ) * δ ≤ g (cylMap p k w t) - (g (cw w) - oscw w) :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hy_nonneg hδ_pos.le))
    have hlt_fl : g (cylMap p k w t) - (g (cw w) - oscw w) < ((j : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
    have hdist_vert : dist (g (cylMap p k w t)) (ypt w j) ≤ δ / 2 := by
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by dsimp [ypt]; linarith, by dsimp [ypt]; linarith⟩
    have hdist_horiz : dist (cylMap p k w t) (cw w) ≤ δ / 2 :=
      (dist_cylMap_mid_le hp hp_unif k w ht).trans_eq (by dsimp [δ, L]; ring)
    rw [Metric.mem_closedBall, Prod.dist_eq, hr_eq]
    exact max_le hdist_horiz hdist_vert
  have hcov_num : Metric.coveringNumber (Real.toNNReal δ) G ≤ (C_fin.card : ℕ∞) := by
    rw [← h2r_eq]
    refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber r_nn G).trans ?_
    exact hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard C_fin)
  have hcard_real : (C_fin.card : ℝ) ≤ (2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L + 1) *
      ((N : ℝ) * M) ^ k := by
    have hcard_nat : C_fin.card ≤ ∑ w : Fin k → Fin N, (Mw w + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦ ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range (Mw w + 1))
    have hcard_r : (C_fin.card : ℝ) ≤ ∑ w : Fin k → Fin N, (2 * oscw w / δ + 1) := by
      refine (Nat.cast_le.mpr hcard_nat).trans ?_
      push_cast
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hMw : (Mw w : ℝ) ≤ 2 * oscw w / δ :=
        Nat.floor_le (div_nonneg (mul_nonneg two_pos.le Metric.diam_nonneg) hδ_pos.le)
      linarith
    have hsum_eq : (∑ w : Fin k → Fin N, (2 * oscw w / δ + 1)) =
        2 * (N : ℝ) ^ k / L * sumCylOsc p g k + (N : ℝ) ^ k := by
      rw [Finset.sum_add_distrib]
      have hcard_words : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
        simp [Fintype.card_fin]
      have hsum_osc : (∑ w : Fin k → Fin N, 2 * oscw w / δ) =
          2 * (N : ℝ) ^ k / L * sumCylOsc p g k := by
        have hterm : ∀ w : Fin k → Fin N, 2 * oscw w / δ = (2 * (N : ℝ) ^ k / L) * oscw w :=
          fun w ↦ by
            dsimp [δ]
            field_simp [hL_pos.ne', hNk_pos.ne']
        simp_rw [hterm, ← Finset.mul_sum]
        rfl
      rw [hsum_osc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_words]
    have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    have h1μ : 0 ≤ 1 - (μ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμ1)
    have hM_one : 1 ≤ M := (Real.one_le_rpow hN_one h1μ).trans (le_max_right _ _)
    have hMk_one : 1 ≤ M ^ k := one_le_pow₀ hM_one
    have hosc_le := sumCylOsc_le hp hp_unif hα hs hf h0 hN hμ1 hf_hol hs_hol k
    have hmul_le : 2 * (N : ℝ) ^ k / L * sumCylOsc p g k ≤
        2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L * ((N : ℝ) * M) ^ k := by
      have h1 := mul_le_mul_of_nonneg_left hosc_le
        (div_nonneg (mul_nonneg two_pos.le hNk_pos.le) hL_pos.le)
      refine h1.trans_eq ?_
      rw [mul_pow]
      ring
    have hNk_le : (N : ℝ) ^ k ≤ ((N : ℝ) * M) ^ k := by
      rw [mul_pow]
      exact le_mul_of_one_le_right hNk_pos.le hMk_one
    linarith [hcard_r, hsum_eq, hmul_le, hNk_le]
  calc
    (Metric.coveringNumber (Real.toNNReal δ) G : ENNReal)
      ≤ ((C_fin.card : ℕ∞) : ENNReal) := ENat.toENNReal_mono hcov_num
    _ = ENNReal.ofReal (C_fin.card : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L + 1) * ((N : ℝ) * M) ^ k) :=
        ENNReal.ofReal_le_ofReal hcard_real

end CylinderOscillationAndCovering

section RepairedProposition41

open Dynamics Filter Set
open scoped NNReal Topology

private lemma upperBoxDim_alphaFractalGraph_le_log_aux {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N)))) :
    Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤
      ENNReal.ofReal
        (1 + Real.log (max (∑ i : Fin N, |α i|) ((N : ℝ) ^ (1 - (μ : ℝ)))) / Real.log N) := by
  let κ := ∑ i : Fin N, |α i|
  let M := max κ ((N : ℝ) ^ (1 - (μ : ℝ)))
  let G := alphaFractalGraph hp hα hs hf h0 hN
  let g := alphaFractalFun hp hα hs hf h0 hN
  let L := p (Fin.last N) - p 0
  have hL_pos : 0 < L := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have h1μ : 0 ≤ 1 - (μ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμ1)
  have hM_ge1 : 1 ≤ M := (Real.one_le_rpow hN_gt1.le h1μ).trans (le_max_right _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hG_compact : IsCompact G := isCompact_univariateFIFGraph hp hα _ _
  have hG_bdd : Bornology.IsBounded G := hG_compact.isBounded
  have hG_tb : TotallyBounded G := hG_compact.totallyBounded
  have hG_ne : G.Nonempty := nonempty_univariateFIFGraph hp hα _ _
  have hcov_ne_top : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε G ≠ ⊤ := fun ε hε ↦ by
    obtain ⟨D, hDG, hD_fin, hD_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε.ne' hG_tb
    exact ((hD_cov.coveringNumber_le_encard hDG).trans_lt hD_fin.encard_lt_top).ne
  let Ncnt : ℝ → ℕ := fun ρ ↦ (Metric.coveringNumber (Real.toNNReal (L * ρ)) G).toNat
  have hNcnt_ge : ∀ ρ ∈ Set.Ioo 0 (1 : ℝ),
      Metric.coveringNumber (Real.toNNReal (L * ρ)) G ≤ (Ncnt ρ : ℕ∞) := fun ρ hρ ↦ by
    have hε : 0 < Real.toNNReal (L * ρ) := Real.toNNReal_pos.mpr (mul_pos hL_pos hρ.1)
    dsimp [Ncnt]
    rw [ENat.natCast_toNat (hcov_ne_top _ hε)]
  have hNcnt_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → Ncnt ρ₂ ≤ Ncnt ρ₁ :=
    fun ρ₁ ρ₂ hρ₁ hρ₁₂ _ ↦ by
      have hε₁ : 0 < Real.toNNReal (L * ρ₁) := Real.toNNReal_pos.mpr (mul_pos hL_pos hρ₁)
      have hε₂ : 0 < Real.toNNReal (L * ρ₂) :=
        Real.toNNReal_pos.mpr (mul_pos hL_pos (hρ₁.trans_le hρ₁₂))
      have hle_nn : Real.toNNReal (L * ρ₁) ≤ Real.toNNReal (L * ρ₂) :=
        Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hρ₁₂ hL_pos.le)
      have hcov_le := Metric.coveringNumber_anti hle_nn (A := G)
      rwa [← ENat.natCast_le_natCast, ENat.natCast_toNat (hcov_ne_top _ hε₂),
        ENat.natCast_toNat (hcov_ne_top _ hε₁)]
  have hr0 : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hr1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN_gt1
  have hdim_le : Metric.upperBoxDim G ≤
      limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹))))
        atTop := by
    refine (Metric.upperBoxDim_le_limsup_log_div_neg_log hG_bdd hL_pos one_pos hNcnt_ge).trans_eq ?_
    exact Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hNcnt_anti
  let C₀ : ℝ := ((Kf : ℝ) + κ * (Ks : ℝ)) * L ^ (μ : ℝ)
  let A₁ : ℝ := 2 * sumCylOsc p g 0 / L + 1
  let A₂ : ℝ := 2 * C₀ / L
  have hA₁_ge1 : 1 ≤ A₁ := by
    have hosc0_nn : 0 ≤ sumCylOsc p g 0 := Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg
    have h0_nn : 0 ≤ 2 * sumCylOsc p g 0 / L :=
      div_nonneg (mul_nonneg two_pos.le hosc0_nn) hL_pos.le
    dsimp [A₁]
    linarith
  have hA₂_nn : 0 ≤ A₂ := by
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (add_nonneg Kf.coe_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) Ks.coe_nonneg))
      (Real.rpow_nonneg hL_pos.le _)
    exact div_nonneg (mul_nonneg two_pos.le hC₀_nn) hL_pos.le
  let u : ℕ → ℝ := fun k ↦
    (Real.log (A₁ + A₂) / (k : ℝ) + Real.log (k : ℝ) / (k : ℝ)) / Real.log N +
      (1 + Real.log M / Real.log N)
  have hev : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (Real.log (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹))) ≤
        ENNReal.ofReal (u k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLrk_eq : L * (N : ℝ)⁻¹ ^ k = L / (N : ℝ) ^ k := by
      rw [inv_pow, div_eq_mul_inv]
    have hεk_pos : 0 < Real.toNNReal (L * (N : ℝ)⁻¹ ^ k) :=
      Real.toNNReal_pos.mpr (mul_pos hL_pos (pow_pos hr0 k))
    have hcov_pos : 0 < Ncnt ((N : ℝ)⁻¹ ^ k) := by
      have hp0 : 0 < Metric.coveringNumber (Real.toNNReal (L * (N : ℝ)⁻¹ ^ k)) G :=
        Metric.coveringNumber_pos_iff.mpr hG_ne
      have htop := hcov_ne_top _ hεk_pos
      by_contra h0
      have h0' : (Metric.coveringNumber (Real.toNNReal (L * (N : ℝ)⁻¹ ^ k)) G).toNat = 0 :=
        Nat.eq_zero_of_not_pos h0
      have hcast : Metric.coveringNumber (Real.toNNReal (L * (N : ℝ)⁻¹ ^ k)) G = 0 := by
        rw [← ENat.natCast_toNat htop, h0']; rfl
      exact hp0.ne' hcast
    have hNcnt_real_pos : (0 : ℝ) < (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) := Nat.cast_pos.mpr hcov_pos
    have hcov_bound :
        (Metric.coveringNumber (Real.toNNReal (L / (N : ℝ) ^ k)) G : ENNReal) ≤
          ENNReal.ofReal ((2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L + 1) *
            ((N : ℝ) * M) ^ k) :=
      coveringNumber_alphaFractalGraph_le hp hp_unif hα hs hf h0 hN hμ1 hf_hol hs_hol k
    have hcov_eq : (Metric.coveringNumber (Real.toNNReal (L * (N : ℝ)⁻¹ ^ k)) G : ENNReal) =
        ENNReal.ofReal (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      exact congrArg ENat.toENNReal (ENat.natCast_toNat (hcov_ne_top _ hεk_pos)).symm
    rw [← hLrk_eq, hcov_eq] at hcov_bound
    have hNcnt_le : (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) ≤ (A₁ + (k : ℝ) * A₂) * ((N : ℝ) * M) ^ k := by
      have hle_r : (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) ≤
          (2 * (sumCylOsc p g 0 + (k : ℝ) * C₀) / L + 1) * ((N : ℝ) * M) ^ k :=
        not_lt.mp fun hlt ↦
          not_lt.mpr hcov_bound ((ENNReal.ofReal_lt_ofReal_iff hNcnt_real_pos).mpr hlt)
      refine hle_r.trans_eq ?_
      dsimp [A₁, A₂]
      ring_nf
    have hA_le : A₁ + (k : ℝ) * A₂ ≤ (k : ℝ) * (A₁ + A₂) := by
      nlinarith [hA₁_ge1, hA₂_nn]
    have hNM_pos : 0 < (N : ℝ) * M := mul_pos hN_pos hM_pos
    have hlog_le : Real.log (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) ≤
        Real.log (A₁ + A₂) + Real.log (k : ℝ) + (k : ℝ) * Real.log ((N : ℝ) * M) := by
      have h1 := Real.log_le_log hNcnt_real_pos hNcnt_le
      have hA_pos : 0 < A₁ + (k : ℝ) * A₂ := by positivity
      have hprod : Real.log ((A₁ + (k : ℝ) * A₂) * ((N : ℝ) * M) ^ k) =
          Real.log (A₁ + (k : ℝ) * A₂) + (k : ℝ) * Real.log ((N : ℝ) * M) := by
        rw [Real.log_mul hA_pos.ne' (pow_pos hNM_pos k).ne', Real.log_pow]
      have h2 := Real.log_le_log hA_pos hA_le
      rw [Real.log_mul hk_pos.ne' (by positivity)] at h2
      linarith
    have hneg_log : -Real.log (N : ℝ)⁻¹ = Real.log (N : ℝ) := by rw [Real.log_inv, neg_neg]
    have hdiv_le : Real.log (Ncnt ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹)) ≤
        u k := by
      rw [hneg_log]
      have hlogNM : Real.log ((N : ℝ) * M) = Real.log (N : ℝ) + Real.log M :=
        Real.log_mul hN_pos.ne' hM_pos.ne'
      have hdiv := div_le_div_of_nonneg_right hlog_le (mul_pos hk_pos hlogN_pos).le
      refine hdiv.trans_eq ?_
      dsimp [u]
      rw [hlogNM]
      field_simp [hk_pos.ne', hlogN_pos.ne']
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have htend_log_div : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have htend_const_div : Tendsto (fun k : ℕ ↦ Real.log (A₁ + A₂) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_u : Tendsto u atTop (𝓝 (1 + Real.log M / Real.log N)) := by
    have hnum : Tendsto (fun k : ℕ ↦ Real.log (A₁ + A₂) / (k : ℝ) + Real.log (k : ℝ) / (k : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using htend_const_div.add htend_log_div
    have hfrac := hnum.div_const (Real.log (N : ℝ))
    simpa only [zero_div, zero_add] using hfrac.add tendsto_const_nhds
  have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (u k)) atTop
      (𝓝 (ENNReal.ofReal (1 + Real.log M / Real.log N))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend_u
  exact hdim_le.trans ((limsup_le_limsup hev).trans_eq htend_enn.limsup_eq)

/-- Repaired Proposition 4.1 (small-$\kappa$ regime): for a uniform $N$-subinterval partition
($N \ge 2$) and $\mu$-Hölder functions $f, \ss$ ($0 < \mu \le 1$) matching at the endpoints, if
$\kappa = \sum_{i=0}^{N-1} |\alpha_i| \le N^{1 - \mu}$, then
$\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le 2 - \mu$. -/
theorem upperBoxDim_alphaFractalGraph_le_of_le {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : ∑ i : Fin N, |α i| ≤ (N : ℝ) ^ ((1 : ℝ) - (μ : ℝ))) :
    Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤ ENNReal.ofReal (2 - (μ : ℝ)) := by
  have haux :=
    upperBoxDim_alphaFractalGraph_le_log_aux hN2 hp hp_unif hα hs hf h0 hN hμ1 hf_hol hs_hol
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hmax : max (∑ i : Fin N, |α i|) ((N : ℝ) ^ ((1 : ℝ) - (μ : ℝ))) =
      (N : ℝ) ^ ((1 : ℝ) - (μ : ℝ)) := max_eq_right hκ
  rw [hmax, Real.log_rpow hN_pos, mul_div_cancel_right₀ _ hlogN_ne] at haux
  refine haux.trans_eq ?_
  congr 1
  ring

/-- Repaired Proposition 4.1 (general $\kappa > 0$ regime): for a uniform $N$-subinterval partition
($N \ge 2$) and $\mu$-Hölder functions $f, \ss$ ($0 < \mu \le 1$) matching at the endpoints, if
$\kappa = \sum_{i=0}^{N-1} |\alpha_i| > 0$, then
$\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le \max(2 - \mu, 1 + \log_N \kappa)$. -/
theorem upperBoxDim_alphaFractalGraph_le_log {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks μ : ℝ≥0} (hμ1 : μ ≤ 1)
    (hf_hol : HolderOnWith Kf μ f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_hol : HolderOnWith Ks μ s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : 0 < ∑ i : Fin N, |α i|) :
    Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤
      ENNReal.ofReal (max (2 - (μ : ℝ)) (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N)) := by
  have haux :=
    upperBoxDim_alphaFractalGraph_le_log_aux hN2 hp hp_unif hα hs hf h0 hN hμ1 hf_hol hs_hol
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  refine haux.trans_eq ?_
  congr 1
  rcases le_total (∑ i : Fin N, |α i|) ((N : ℝ) ^ ((1 : ℝ) - (μ : ℝ))) with hle | hge
  · have hlog_le : Real.log (∑ i : Fin N, |α i|) ≤ (1 - (μ : ℝ)) * Real.log (N : ℝ) := by
      have h := Real.log_le_log hκ hle
      rwa [Real.log_rpow hN_pos] at h
    have hdiv : Real.log (∑ i : Fin N, |α i|) / Real.log (N : ℝ) ≤ 1 - (μ : ℝ) :=
      (div_le_iff₀ hlogN_pos).mpr hlog_le
    rw [max_eq_right hle, Real.log_rpow hN_pos, mul_div_cancel_right₀ _ hlogN_pos.ne']
    have h1 : 1 + Real.log (∑ i : Fin N, |α i|) / Real.log (N : ℝ) ≤ 2 - (μ : ℝ) := by linarith
    rw [max_eq_left h1]
    ring
  · have hlog_ge : (1 - (μ : ℝ)) * Real.log (N : ℝ) ≤ Real.log (∑ i : Fin N, |α i|) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hge
      rwa [Real.log_rpow hN_pos] at h
    have hdiv : 1 - (μ : ℝ) ≤ Real.log (∑ i : Fin N, |α i|) / Real.log (N : ℝ) :=
      (le_div_iff₀ hlogN_pos).mpr hlog_ge
    rw [max_eq_left hge]
    have h1 : 2 - (μ : ℝ) ≤ 1 + Real.log (∑ i : Fin N, |α i|) / Real.log (N : ℝ) := by linarith
    rw [max_eq_right h1]

/-- Repaired Proposition 4.1 (Lipschitz small-$\kappa$ specialization): on a uniform $N$-subinterval
partition ($N \ge 2$), if $f, \ss$ are Lipschitz on $[p_0, p_N]$ and
$\kappa = \sum_{i=0}^{N-1} |\alpha_i| \le 1$, then both the lower and upper box-counting dimensions
of $G(f^\alpha)$ equal $1$. -/
theorem upperBoxDim_alphaFractalGraph_eq_one_of_lipschitzOn {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks : ℝ≥0}
    (hf_lip : LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_lip : LipschitzOnWith Ks s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : ∑ i : Fin N, |α i| ≤ 1) :
    Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 := by
  have hlo : 1 ≤ Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) :=
    one_le_lowerBoxDim_alphaFractalGraph hp hα hs hf h0 hN
  have hκ' : ∑ i : Fin N, |α i| ≤ (N : ℝ) ^ ((1 : ℝ) - ((1 : ℝ≥0) : ℝ)) := by
    simpa using hκ
  have hhi : Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤ 1 := by
    have h := upperBoxDim_alphaFractalGraph_le_of_le hN2 hp hp_unif hα hs hf h0 hN (μ := 1)
      le_rfl (holderOnWith_one.mpr hf_lip) (holderOnWith_one.mpr hs_lip) hκ'
    exact h.trans_eq (by norm_num)
  have hmid := Metric.lowerBoxDim_le_upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN)
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- Repaired Proposition 4.1 (Lipschitz $\kappa > 0$ specialization): on a uniform $N$-subinterval
partition ($N \ge 2$), if $f, \ss$ are Lipschitz on $[p_0, p_N]$ and $\kappa > 0$, then
$\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le \max(1, 1 + \log_N \kappa)$. -/
theorem upperBoxDim_alphaFractalGraph_le_of_lipschitzOn {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks : ℝ≥0}
    (hf_lip : LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_lip : LipschitzOnWith Ks s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : 0 < ∑ i : Fin N, |α i|) :
    Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤
      ENNReal.ofReal (max 1 (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N)) := by
  have h := upperBoxDim_alphaFractalGraph_le_log hN2 hp hp_unif hα hs hf h0 hN (μ := 1)
    le_rfl (holderOnWith_one.mpr hf_lip) (holderOnWith_one.mpr hs_lip) hκ
  exact h.trans_eq (by norm_num)

/-- Repaired Proposition 4.1 (Lipschitz $\kappa > 1$ specialization): on a uniform $N$-subinterval
partition ($N \ge 2$), if $f, \ss$ are Lipschitz on $[p_0, p_N]$ and $\kappa > 1$, then
$\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le 1 + \log_N \kappa$. -/
theorem upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks : ℝ≥0}
    (hf_lip : LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_lip : LipschitzOnWith Ks s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : 1 < ∑ i : Fin N, |α i|) :
    Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤
      ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) := by
  have h := upperBoxDim_alphaFractalGraph_le_of_lipschitzOn hN2 hp hp_unif hα hs hf h0 hN
    hf_lip hs_lip (zero_lt_one.trans hκ)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hN2
  have hdiv_nn : 0 ≤ Real.log (∑ i : Fin N, |α i|) / Real.log (N : ℝ) :=
    div_nonneg (Real.log_pos hκ).le (Real.log_pos hN_gt1).le
  rwa [max_eq_right (le_add_of_nonneg_right hdiv_nn)] at h

end RepairedProposition41

section Witnesses

open Dynamics

private noncomputable def boxWitnessScalesSmall : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 3
  | ⟨1, _⟩ => -(1 / 4)
  | ⟨2, _⟩ => 1 / 3

private noncomputable def boxWitnessScalesLarge : Fin 3 → ℝ := fun _ ↦ 1 / 2

private lemma strictMono_boxWitnessNodes : StrictMono (uniformPartition 0 3 3) :=
  strictMono_uniformPartition (by norm_num) 3

private lemma isRBVerticallyContractive_boxWitnessScalesSmall :
    IsRBVerticallyContractive boxWitnessScalesSmall := by
  intro i
  fin_cases i <;> norm_num [boxWitnessScalesSmall]

private lemma isRBVerticallyContractive_boxWitnessScalesLarge :
    IsRBVerticallyContractive boxWitnessScalesLarge := by
  intro _
  norm_num [boxWitnessScalesLarge]

private lemma lipschitzOnWith_quadWitness :
    LipschitzOnWith 4 (fun x : ℝ ↦ x * (4 - x)) (Set.Icc 0 3) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hfac : x * (4 - x) - y * (4 - y) = (4 - (x + y)) * (x - y) := by ring
  rw [hfac, abs_mul]
  have hbd : |4 - (x + y)| ≤ 4 := abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- Non-degenerate $N = 3$ witness ($\kappa = 11/12 \le 1$, $\ss(x) = x \ne f(x) = x(4 - x)$ on
$[0, 3]$) verifying exact box-counting dimension $\underline{\dim}_{\mathrm{B}}(G(f^\alpha)) =
\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) = 1$. -/
theorem exists_alphaFractalGraph_boxDim_eq_one_witness :
    ∃ (p : Fin 4 → ℝ) (α : Fin 3 → ℝ) (s f : ℝ → ℝ)
      (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))))
      (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))))
      (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last 3)) = f (p (Fin.last 3))),
      s 1 ≠ f 1 ∧
      Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) = 1 := by
  let p := uniformPartition 0 3 3
  let s : ℝ → ℝ := fun x ↦ x
  let f : ℝ → ℝ := fun x ↦ x * (4 - x)
  have hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have h0 : s (p 0) = f (p 0) := by
    rw [show p 0 = 0 from uniformPartition_zero 0 3 3]
    norm_num [s, f]
  have hN : s (p (Fin.last 3)) = f (p (Fin.last 3)) := by
    rw [show p (Fin.last 3) = 3 from uniformPartition_last 0 3 (by norm_num : 0 < 3)]
    norm_num [s, f]
  have hf_lip : LipschitzOnWith 4 f (Set.Icc (p 0) (p (Fin.last 3))) := by
    rw [show p 0 = 0 from uniformPartition_zero 0 3 3,
      show p (Fin.last 3) = 3 from uniformPartition_last 0 3 (by norm_num : 0 < 3)]
    exact lipschitzOnWith_quadWitness
  have hs_lip : LipschitzOnWith 1 s (Set.Icc (p 0) (p (Fin.last 3))) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by simp [s]
  have hκ : ∑ i : Fin 3, |boxWitnessScalesSmall i| ≤ 1 := by
    norm_num [Fin.sum_univ_three, boxWitnessScalesSmall]
  have hdim := upperBoxDim_alphaFractalGraph_eq_one_of_lipschitzOn (by norm_num : 2 ≤ 3)
    strictMono_boxWitnessNodes (uniformPartition_eq_linear 0 3 (by norm_num))
    isRBVerticallyContractive_boxWitnessScalesSmall hs hf h0 hN hf_lip hs_lip hκ
  exact ⟨p, boxWitnessScalesSmall, s, f, strictMono_boxWitnessNodes,
    isRBVerticallyContractive_boxWitnessScalesSmall, hs, hf, h0, hN,
    by norm_num [s, f], hdim.1, hdim.2⟩

/-- Non-degenerate $N = 3$ Lipschitz witness with $\kappa = 3/2 > 1$ ($\alpha_i = 1/2$, $\ss(x) = x
\ne f(x) = x(4 - x)$ on $[0, 3]$) verifying $1 \le \underline{\dim}_{\mathrm{B}}(G(f^\alpha))$
and $\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) \le 1 + \log_3(3/2)$. -/
theorem exists_alphaFractalGraph_boxDim_le_log_witness :
    ∃ (p : Fin 4 → ℝ) (α : Fin 3 → ℝ) (s f : ℝ → ℝ)
      (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))))
      (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))))
      (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last 3)) = f (p (Fin.last 3))),
      s 1 ≠ f 1 ∧
      1 ≤ Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) ≤
        ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 3) := by
  let p := uniformPartition 0 3 3
  let s : ℝ → ℝ := fun x ↦ x
  let f : ℝ → ℝ := fun x ↦ x * (4 - x)
  have hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have h0 : s (p 0) = f (p 0) := by
    rw [show p 0 = 0 from uniformPartition_zero 0 3 3]
    norm_num [s, f]
  have hN : s (p (Fin.last 3)) = f (p (Fin.last 3)) := by
    rw [show p (Fin.last 3) = 3 from uniformPartition_last 0 3 (by norm_num : 0 < 3)]
    norm_num [s, f]
  have hf_lip : LipschitzOnWith 4 f (Set.Icc (p 0) (p (Fin.last 3))) := by
    rw [show p 0 = 0 from uniformPartition_zero 0 3 3,
      show p (Fin.last 3) = 3 from uniformPartition_last 0 3 (by norm_num : 0 < 3)]
    exact lipschitzOnWith_quadWitness
  have hs_lip : LipschitzOnWith 1 s (Set.Icc (p 0) (p (Fin.last 3))) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by simp [s]
  have hκ_eq : ∑ i : Fin 3, |boxWitnessScalesLarge i| = 3 / 2 := by
    norm_num [Fin.sum_univ_three, boxWitnessScalesLarge]
  have hκ : 1 < ∑ i : Fin 3, |boxWitnessScalesLarge i| := by
    rw [hκ_eq]
    norm_num
  have hlo := one_le_lowerBoxDim_alphaFractalGraph strictMono_boxWitnessNodes
    isRBVerticallyContractive_boxWitnessScalesLarge hs hf h0 hN
  have hhi := upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt (by norm_num : 2 ≤ 3)
    strictMono_boxWitnessNodes (uniformPartition_eq_linear 0 3 (by norm_num))
    isRBVerticallyContractive_boxWitnessScalesLarge hs hf h0 hN hf_lip hs_lip hκ
  have hhi' : Metric.upperBoxDim (alphaFractalGraph strictMono_boxWitnessNodes
      isRBVerticallyContractive_boxWitnessScalesLarge hs hf h0 hN) ≤
        ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 3) := by
    refine hhi.trans_eq ?_
    rw [hκ_eq]
    norm_num
  exact ⟨p, boxWitnessScalesLarge, s, f, strictMono_boxWitnessNodes,
    isRBVerticallyContractive_boxWitnessScalesLarge, hs, hf, h0, hN,
    by norm_num [s, f], hlo, hhi'⟩

end Witnesses

end Papers.arxiv_2505_06229
