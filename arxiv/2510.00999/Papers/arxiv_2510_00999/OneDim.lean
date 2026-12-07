module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.BoxIntegral.IntervalIntegral

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# One-Dimensional Flux Derivative, Trisection Lemma, Mean Value Theorem, and FTC

Formalization of the one-dimensional foundations of Fadel, Sá Earp, and Silva,
*The exterior derivative and the mean value equality in $\mathbb{R}^n$*
(`arXiv:2510.00999v3`, dated `2026-03-24`).

## Main declarations

- `hasDerivAt_iff_flux_limit_oneDim`: equivalence between classical differentiability at an interior
  point and the infinitesimal flux limit over shrinking closed intervals containing the point.
- `trisection_lemma_oneDim`: existence of a strictly interior closed subinterval of one-third
  length preserving the average slope of a continuous function.
- `hasDerivAt_mean_value_theorem_oneDim` and `mean_value_theorem_oneDim`: the one-dimensional Mean
  Value Theorem proved via iterated trisection, nested compact intervals, and the flux
  characterization of the derivative.
- `second_ftc_riemann` and `second_ftc_riemann_eq`: the Second Fundamental Theorem of Calculus for
  the Riemann box integral, deduced from the Mean Value Theorem over arbitrary tagged partitions.

## Source correspondence

- `sections/introduction.tex`:
  - Lemma 2 (`sections/introduction.tex:35–55`): `hasDerivAt_iff_flux_limit_oneDim`.
  - Lemma 1 (`sections/introduction.tex:13–23`): `trisection_lemma_oneDim`.
- `sections/repercussions-of-trisection-lemma.tex`:
  - Proof of Lemma 1 (`sections/repercussions-of-trisection-lemma.tex:7–15`):
    `trisection_lemma_oneDim`.
  - Theorem 3 (`sections/repercussions-of-trisection-lemma.tex:23–27`):
    `hasDerivAt_mean_value_theorem_oneDim`, `mean_value_theorem_oneDim`.
  - Theorem 4 (`sections/repercussions-of-trisection-lemma.tex:67–71`):
    `second_ftc_riemann`, `second_ftc_riemann_eq`.

## Formalization Notes

None.
-/

public section

open scoped Topology NNReal

namespace Papers.arxiv_2510_00999

/-- A real function on an open set `U ⊆ ℝ` has derivative `L` at `x ∈ U` if and only if its
normalized boundary flux `(f b - f a) / (b - a)` converges to `L` as non-degenerate closed
intervals `[a, b] ⊆ U` containing `x` shrink in length to `0`. -/
theorem hasDerivAt_iff_flux_limit_oneDim {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ U) (L : ℝ) :
    HasDerivAt f L x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, a < b → x ∈ Set.Icc a b → Set.Icc a b ⊆ U →
        b - a < δ → |(f b - f a) / (b - a) - L| < ε := by
  constructor
  · intro hf ε hε
    let f₀ : ℝ → ℝ := fun y ↦ f x + L * (y - x)
    let f₁ : ℝ → ℝ := fun y ↦ f y - f₀ y
    let ρ : ℝ → ℝ := fun y ↦ if y = x then 0 else f₁ y / |y - x|
    have hρ_tendsto : Filter.Tendsto (fun y ↦ |ρ y|) (𝓝 x) (𝓝 0) := by
      have ht := hasDerivAt_iff_tendsto.mp hf
      have h_eq : (fun y ↦ ‖y - x‖⁻¹ * ‖f y - f x - (y - x) • L‖) = fun y ↦ |ρ y| := by
        ext y
        by_cases hy : y = x
        · simp [ρ, hy]
        · have hyx : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hy)
          simp only [ρ, hy, ↓reduceIte, f₁, f₀, Real.norm_eq_abs, smul_eq_mul]
          rw [abs_div, abs_abs, mul_comm L (y - x), sub_add_eq_sub_sub, inv_mul_eq_div]
      rwa [h_eq] at ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hρ_tendsto (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun a b hab hxab _ hba ↦ ?_⟩
    have hρ_bound (y : ℝ) (hy : |y - x| < δ) : |ρ y| < ε / 2 := by
      have hy' : dist y x < δ := by simpa only [Real.dist_eq] using hy
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hδ hy'
    have hxa : |a - x| < δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxab.1), neg_sub]
      linarith [hxab.2]
    have hxb : |b - x| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxab.2)]
      linarith [hxab.1]
    have hρa : |ρ a| < ε / 2 := hρ_bound a hxa
    have hρb : |ρ b| < ε / 2 := hρ_bound b hxb
    have hf₁_eq (y : ℝ) : f₁ y = |y - x| * ρ y := by
      by_cases hy : y = x
      · simp [f₁, f₀, ρ, hy]
      · have hyx : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hy)
        simp only [ρ, hy, ↓reduceIte]
        field_simp
    have hsub_eq : (f b - f a) / (b - a) - L = (f₁ b - f₁ a) / (b - a) := by
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      simp only [f₁, f₀]
      field_simp
      ring
    rw [hsub_eq, abs_div, abs_of_pos (sub_pos.mpr hab), div_lt_iff₀ (sub_pos.mpr hab)]
    rw [hf₁_eq b, hf₁_eq a]
    calc
      |(|b - x| * ρ b - |a - x| * ρ a)|
        ≤ |(|b - x| * ρ b)| + |(|a - x| * ρ a)| := abs_sub _ _
      _ = |b - x| * |ρ b| + |a - x| * |ρ a| := by simp only [abs_mul, abs_abs]
      _ ≤ (b - a) * |ρ b| + (b - a) * |ρ a| := by
        have h1 : |b - x| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr hxab.2)]
          linarith [hxab.1]
        have h2 : |a - x| ≤ b - a := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxab.1), neg_sub]
          linarith [hxab.2]
        gcongr
      _ = (b - a) * (|ρ b| + |ρ a|) := by ring
      _ < (b - a) * (ε / 2 + ε / 2) := by gcongr
      _ = ε * (b - a) := by ring
  · intro hlim
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x hx
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
    refine ⟨min r δ, lt_min hr_pos hδ_pos, fun y hy_ne hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist
    have hyr : |y - x| < r := hy_dist.trans_le (min_le_left _ _)
    have hyδ : |y - x| < δ := hy_dist.trans_le (min_le_right _ _)
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hy_ne) with hyx | hxy
    · have hsubU : Set.Icc y x ⊆ U := fun z hz ↦ hrU (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub]
        rw [abs_of_neg (sub_neg.mpr hyx), neg_sub] at hyr
        linarith [hz.1])
      have hltδ : x - y < δ := by
        rw [abs_of_neg (sub_neg.mpr hyx), neg_sub] at hyδ
        exact hyδ
      have hres := hδ y x hyx (Set.right_mem_Icc.mpr hyx.le) hsubU hltδ
      have hsl : (f y - f x) / (y - x) = (f x - f y) / (x - y) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx.ne
        have hne' : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
        field_simp
        ring
      simpa only [slope_def_field, Real.dist_eq, hsl] using hres
    · have hsubU : Set.Icc x y ⊆ U := fun z hz ↦ hrU (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
        rw [abs_of_pos (sub_pos.mpr hxy)] at hyr
        linarith [hz.2])
      have hltδ : y - x < δ := by
        rw [abs_of_pos (sub_pos.mpr hxy)] at hyδ
        exact hyδ
      have hres := hδ x y hxy (Set.left_mem_Icc.mpr hxy.le) hsubU hltδ
      simpa only [slope_def_field, Real.dist_eq] using hres

/-- **Trisection Lemma**: for any continuous function `f` on a non-degenerate closed interval
`[a, b]`, there exists a closed subinterval `[a', b'] ⊂ (a, b)` of length `(b - a) / 3` having
the same average slope `(f b' - f a') / (b' - a') = (f b - f a) / (b - a)`. -/
theorem trisection_lemma_oneDim {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧
      b' - a' = (b - a) / 3 ∧ (f b' - f a') / (b' - a') = (f b - f a) / (b - a) := by
  set h := (b - a) / 3
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by norm_num)
  have h3h : a + 2 * h + h = b := by dsimp [h]; ring
  set α := (f b - f a) / (b - a)
  let m : ℝ → ℝ := fun x ↦ (f (x + h) - f x) / h - α
  have hm_sum : m a + m (a + h) + m (a + 2 * h) = 0 := by
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hh_ne : h ≠ 0 := hh_pos.ne'
    dsimp [m, α]
    rw [show a + 2 * h + h = b from h3h, show a + h + h = a + 2 * h by ring]
    dsimp [h]
    field_simp
    ring
  have hm_cont : ContinuousOn m (Set.Icc a (a + 2 * h)) := by
    have hsub1 : Set.Icc a (a + 2 * h) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc_right (by linarith)
    have hsub2 : Set.MapsTo (fun x ↦ x + h) (Set.Icc a (a + 2 * h)) (Set.Icc a b) :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (((hf.comp (continuousOn_id.add continuousOn_const) hsub2).sub
      (hf.mono hsub1)).div_const h).sub continuousOn_const
  have from_root {u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ a + 2 * h)
      (hroot : (m u < 0 ∧ 0 < m v) ∨ (0 < m u ∧ m v < 0)) :
      ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧
        b' - a' = (b - a) / 3 ∧ (f b' - f a') / (b' - a') = (f b - f a) / (b - a) := by
    have hcont_uv : ContinuousOn m (Set.Icc u v) :=
      hm_cont.mono (Set.Icc_subset_Icc hau hvb)
    have hmem : ∃ c ∈ Set.Icc u v, m c = 0 := by
      rcases hroot with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact intermediate_value_Icc huv.le hcont_uv ⟨hu.le, hv.le⟩
      · exact intermediate_value_Icc' huv.le hcont_uv ⟨hv.le, hu.le⟩
    obtain ⟨c, hc, hmc⟩ := hmem
    have hcu : u < c := lt_of_le_of_ne hc.1 fun heq ↦ by
      rcases hroot with ⟨hu, _⟩ | ⟨hu, _⟩ <;> linarith [heq ▸ hmc]
    have hcv : c < v := lt_of_le_of_ne hc.2 fun heq ↦ by
      rcases hroot with ⟨_, hv⟩ | ⟨_, hv⟩ <;> linarith [heq ▸ hmc]
    refine ⟨c, c + h, by linarith, by linarith, by linarith, by ring, ?_⟩
    have hslope : (f (c + h) - f c) / h = α := sub_eq_zero.mp hmc
    simpa only [add_sub_cancel_left] using hslope
  rcases lt_trichotomy (m (a + h)) 0 with hneg | hzero | hpos
  · have hpos_end : 0 < m a ∨ 0 < m (a + 2 * h) := by
      by_contra! hle
      linarith
    rcases hpos_end with hma | hma2
    · exact from_root le_rfl (by linarith) (by linarith) (Or.inr ⟨hma, hneg⟩)
    · exact from_root (by linarith) (by linarith) le_rfl (Or.inl ⟨hneg, hma2⟩)
  · refine ⟨a + h, a + 2 * h, by linarith, by linarith, by linarith, by ring, ?_⟩
    have hslope : (f (a + h + h) - f (a + h)) / h = α := sub_eq_zero.mp hzero
    rw [show a + 2 * h - (a + h) = h by ring, show a + 2 * h = a + h + h by ring]
    exact hslope
  · have hneg_end : m a < 0 ∨ m (a + 2 * h) < 0 := by
      by_contra! hge
      linarith
    rcases hneg_end with hma | hma2
    · exact from_root le_rfl (by linarith) (by linarith) (Or.inl ⟨hma, hpos⟩)
    · exact from_root (by linarith) (by linarith) le_rfl (Or.inr ⟨hpos, hma2⟩)

/-- **One-dimensional Mean Value Theorem (`HasDerivAt` form)**: a function continuous on `[a, b]`
and differentiable on `(a, b)` attains the average slope `(f b - f a) / (b - a)` as its derivative
at an interior point `c ∈ (a, b)`, proved via iterated trisection, Cantor's nested-interval
intersection theorem, and `hasDerivAt_iff_flux_limit_oneDim`. -/
theorem hasDerivAt_mean_value_theorem_oneDim {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Set.Ioo a b, HasDerivAt f ((f b - f a) / (b - a)) c := by
  classical
  let step (p : ℝ × ℝ) : ℝ × ℝ :=
    if h : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b then
      let htri := trisection_lemma_oneDim h.2.1 (hfc.mono (Set.Icc_subset_Icc h.1 h.2.2))
      (Classical.choose htri, Classical.choose (Classical.choose_spec htri))
    else p
  have hstep (p : ℝ × ℝ) (hp : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) :
      p.1 < (step p).1 ∧ (step p).1 < (step p).2 ∧ (step p).2 < p.2 ∧
        (step p).2 - (step p).1 = (p.2 - p.1) / 3 ∧
        (f (step p).2 - f (step p).1) / ((step p).2 - (step p).1) =
          (f p.2 - f p.1) / (p.2 - p.1) := by
    simp only [step, dite_eq_left hp]
    set htri := trisection_lemma_oneDim hp.2.1 (hfc.mono (Set.Icc_subset_Icc hp.1 hp.2.2))
    exact Classical.choose_spec (Classical.choose_spec htri)
  let seq : ℕ → ℝ × ℝ := fun n ↦ step^[n] (a, b)
  have hseq (n : ℕ) :
      a ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ b ∧
        (seq n).2 - (seq n).1 = (b - a) / 3 ^ n ∧
        (f (seq n).2 - f (seq n).1) / ((seq n).2 - (seq n).1) = (f b - f a) / (b - a) := by
    induction n with
    | zero =>
      dsimp only [seq]
      rw [Function.iterate_zero, id_eq]
      exact ⟨le_rfl, hab, le_rfl, by simp, rfl⟩
    | succ n ih =>
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (a, b)
      rw [hsucc]
      obtain ⟨ha1, h12, h2b, hlen, hslope⟩ := ih
      obtain ⟨hs1, hs12, hs2, hslen, hsslope⟩ := hstep (seq n) ⟨ha1, h12, h2b⟩
      refine ⟨ha1.trans hs1.le, hs12, hs2.le.trans h2b, ?_, hsslope.trans hslope⟩
      rw [hslen, hlen, pow_succ]
      ring
  have hnest (n : ℕ) :
      (seq n).1 < (seq (n + 1)).1 ∧ (seq (n + 1)).2 < (seq n).2 := by
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (a, b)
    rw [hsucc]
    obtain ⟨ha1, h12, h2b, _, _⟩ := hseq n
    obtain ⟨hs1, _, hs2, _, _⟩ := hstep (seq n) ⟨ha1, h12, h2b⟩
    exact ⟨hs1, hs2⟩
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (seq n).1 (seq n).2
  have hI_anti (n : ℕ) : I (n + 1) ⊆ I n :=
    Set.Icc_subset_Icc (hnest n).1.le (hnest n).2.le
  have hI_nonempty (n : ℕ) : (I n).Nonempty :=
    ⟨(seq n).1, Set.left_mem_Icc.mpr (hseq n).2.1.le⟩
  obtain ⟨c, hc_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I hI_anti hI_nonempty isCompact_Icc (fun _ ↦ isClosed_Icc)
  have hI_sub_Ioo {n : ℕ} (hn : 1 ≤ n) : I n ⊆ Set.Ioo a b := by
    have hsub1 : I n ⊆ I 1 := (antitone_nat_of_succ_le hI_anti) hn
    have h1_lt : a < (seq 1).1 ∧ (seq 1).2 < b := by
      simpa only [seq, Function.iterate_zero, id_eq] using hnest 0
    exact hsub1.trans fun x hx ↦ ⟨h1_lt.1.trans_le hx.1, hx.2.trans_lt h1_lt.2⟩
  have hc_Ioo : c ∈ Set.Ioo a b := hI_sub_Ioo le_rfl (Set.mem_iInter.mp hc_inter 1)
  have hfc_diff : DifferentiableAt ℝ f c := hfd c hc_Ioo
  have hslope_eq : deriv f c = (f b - f a) / (b - a) := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := (hasDerivAt_iff_flux_limit_oneDim isOpen_Ioo hc_Ioo
      (deriv f c)).mp hfc_diff.hasDerivAt ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (sub_pos.mpr hab))
      (by norm_num : (1 : ℝ) / 3 < 1)
    let n := N + 1
    have hlen_lt : (seq n).2 - (seq n).1 < δ := by
      rw [(hseq n).2.2.2.1]
      have hpow_lt : (1 / 3 : ℝ) ^ n < δ / (b - a) := by
        have hlt : (1 / 3 : ℝ) ^ (N + 1) ≤ (1 / 3 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
        exact hlt.trans_lt hN
      have h_eq : (b - a) / 3 ^ n = (b - a) * (1 / 3 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      rw [h_eq]
      exact (mul_lt_mul_of_pos_left hpow_lt (sub_pos.mpr hab)).trans_eq
        (mul_div_cancel₀ δ (sub_pos.mpr hab).ne')
    have hbound := hδ (seq n).1 (seq n).2 (hseq n).2.1 (Set.mem_iInter.mp hc_inter n)
      (hI_sub_Ioo (Nat.le_add_left 1 N)) hlen_lt
    rw [(hseq n).2.2.2.2] at hbound
    rw [Real.dist_eq, abs_sub_comm]
    exact hbound.le
  refine ⟨c, hc_Ioo, ?_⟩
  rw [← hslope_eq]
  exact hfc_diff.hasDerivAt

/-- **One-dimensional Mean Value Theorem (`deriv` form)**: for `f` continuous on `[a, b]` and
differentiable on `(a, b)`, there exists `c ∈ (a, b)` with
`deriv f c = (f b - f a) / (b - a)`. -/
theorem mean_value_theorem_oneDim {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc, hdc⟩ := hasDerivAt_mean_value_theorem_oneDim hab hfc hfd
  exact ⟨c, hc, hdc.deriv⟩

/-- **Second Fundamental Theorem of Calculus (Riemann box integral)**: if `f : ℝ → ℝ` is continuous
on `[a, b]`, differentiable on `(a, b)`, and `deriv f` is Riemann box-integrable on
`intervalBox a b hab`, then its Riemann box integral equals `f b - f a`. -/
theorem second_ftc_riemann {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hint : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann
      (fun t : Fin 1 → ℝ ↦ deriv f (t 0)) BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.HasIntegral (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann
      (fun t : Fin 1 → ℝ ↦ deriv f (t 0)) BoxIntegral.BoxAdditiveMap.volume (f b - f a) := by
  classical
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  let g : (Fin 1 → ℝ) → ℝ := fun t ↦ deriv f (t 0)
  let y := BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann g
    BoxIntegral.BoxAdditiveMap.volume
  let diffMap : BoxIntegral.BoxAdditiveMap (Fin 1) ℝ ⊤ :=
    ⟨fun J ↦ f (J.upper 0) - f (J.lower 0),
      (BoxIntegral.BoxAdditiveMap.ofMapSplitAdd (fun J ↦ f (J.upper 0) - f (J.lower 0)) ⊤
        (fun J _ i x hx ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0
          simp only [BoxIntegral.Box.splitLower_def hx, BoxIntegral.Box.splitUpper_def hx,
            ← WithBot.some_eq_coe, Option.elim', Function.update_self]
          ring)).sum_partition_boxes'⟩
  have hy_eq : y = f b - f a := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨r, hrCond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hint.hasIntegral ε hε
    let R : ℝ≥0 → (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun c _ ↦
      ⟨(r c 0 : ℝ) / 2, half_pos (r c 0).2⟩
    obtain ⟨π₀, hπ₀_base, hπ₀_part⟩ :=
      BoxIntegral.IntegrationParams.exists_memBaseSet_isPartition
        BoxIntegral.IntegrationParams.Riemann I le_rfl (R I.distortion)
    have htag_ex (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.toPrepartition) :
        ∃ ξ ∈ Set.Ioo (J.lower 0) (J.upper 0),
          deriv f ξ = (f (J.upper 0) - f (J.lower 0)) / (J.upper 0 - J.lower 0) := by
      have hbounds := BoxIntegral.Box.le_iff_bounds.mp (π₀.toPrepartition.le_of_mem hJ)
      have haJ : a ≤ J.lower 0 := by
        simpa only [I, TauCeti.BoxIntegral.intervalBox_lower] using hbounds.1 0
      have hJb : J.upper 0 ≤ b := by
        simpa only [I, TauCeti.BoxIntegral.intervalBox_upper] using hbounds.2 0
      exact mean_value_theorem_oneDim (J.lower_lt_upper 0)
        (hfc.mono (Set.Icc_subset_Icc haJ hJb))
        (fun x hx ↦ hfd x (Set.Ioo_subset_Ioo haJ hJb hx))
    let tag (J : BoxIntegral.Box (Fin 1)) : Fin 1 → ℝ :=
      if hJ : J ∈ π₀.toPrepartition then fun _ ↦ Classical.choose (htag_ex J hJ)
      else I.upper
    have htag_mem_J (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.toPrepartition) :
        tag J ∈ BoxIntegral.Box.Icc J := by
      rw [BoxIntegral.Box.Icc_def, Set.mem_Icc]
      have hξ := (Classical.choose_spec (htag_ex J hJ)).1
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          simp only [tag, dite_eq_left hJ]
          first | exact hξ.1.le | exact hξ.2.le
    have htag_mem (J : BoxIntegral.Box (Fin 1)) : tag J ∈ BoxIntegral.Box.Icc I := by
      by_cases hJ : J ∈ π₀.toPrepartition
      · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.toPrepartition.le_of_mem hJ) (htag_mem_J J hJ)
      · simp only [tag, dite_eq_right hJ]
        exact I.upper_mem_Icc
    let π' : BoxIntegral.TaggedPrepartition I := ⟨π₀.toPrepartition, tag, htag_mem⟩
    have hπ'_sub : π'.IsSubordinate (r I.distortion) := by
      intro J hJ z hz
      have hJ₀ : J ∈ π₀ := hJ
      have hJ_pre : J ∈ π₀.toPrepartition := hJ
      have hsub₀ := hπ₀_base.isSubordinate J hJ₀
      have hz₀ : dist z (π₀.tag J) ≤ (r I.distortion 0 : ℝ) / 2 :=
        Metric.mem_closedBall.mp (hsub₀ hz)
      have ht₀ : dist (π₀.tag J) (tag J) ≤ (r I.distortion 0 : ℝ) / 2 := by
        simpa only [dist_comm] using Metric.mem_closedBall.mp (hsub₀ (htag_mem_J J hJ_pre))
      rw [Metric.mem_closedBall, hrCond I.distortion rfl (tag J)]
      calc
        dist z (tag J) ≤ dist z (π₀.tag J) + dist (π₀.tag J) (tag J) :=
          dist_triangle z (π₀.tag J) (tag J)
        _ ≤ (r I.distortion 0 : ℝ) / 2 + (r I.distortion 0 : ℝ) / 2 := add_le_add hz₀ ht₀
        _ = (r I.distortion 0 : ℝ) := add_halves _
    have hπ'_hen : π'.IsHenstock := fun J hJ ↦ htag_mem_J J hJ
    have hπ'_base :
        BoxIntegral.IntegrationParams.Riemann.MemBaseSet I I.distortion (r I.distortion) π' :=
      ⟨hπ'_sub, fun _ ↦ hπ'_hen, fun hD ↦ by simp [BoxIntegral.IntegrationParams.Riemann] at hD,
        fun hD ↦ by simp [BoxIntegral.IntegrationParams.Riemann] at hD⟩
    have hsum_eq : BoxIntegral.integralSum g BoxIntegral.BoxAdditiveMap.volume π' = f b - f a := by
      calc
        BoxIntegral.integralSum g BoxIntegral.BoxAdditiveMap.volume π'
          = ∑ J ∈ π'.boxes, (J.upper 0 - J.lower 0) * deriv f (tag J 0) := by
            change (∑ J ∈ π'.boxes, BoxIntegral.BoxAdditiveMap.volume J (g (tag J))) = _
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            simp only [BoxIntegral.BoxAdditiveMap.volume_apply, Finset.univ_unique,
              Fin.default_eq_zero, Finset.prod_singleton, smul_eq_mul, g]
        _ = ∑ J ∈ π'.boxes, (f (J.upper 0) - f (J.lower 0)) := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            have hJ₀ : J ∈ π₀.toPrepartition := hJ
            have hξ := (Classical.choose_spec (htag_ex J hJ₀)).2
            have htag0 : tag J 0 = Classical.choose (htag_ex J hJ₀) := by
              simp only [tag, dite_eq_left hJ₀]
            rw [htag0, hξ, mul_div_cancel₀ _ (sub_pos.mpr (J.lower_lt_upper 0)).ne']
        _ = diffMap I := diffMap.sum_partition_boxes le_top hπ₀_part
        _ = f (I.upper 0) - f (I.lower 0) := rfl
        _ = f b - f a := by
          simp only [I, TauCeti.BoxIntegral.intervalBox_lower,
            TauCeti.BoxIntegral.intervalBox_upper]
    have hdist := hr I.distortion π' hπ'_base hπ₀_part
    rwa [hsum_eq, dist_comm] at hdist
  simpa only [← hy_eq] using hint.hasIntegral

/-- Equality form of `second_ftc_riemann` giving the value of `BoxIntegral.integral` directly. -/
theorem second_ftc_riemann_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hint : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann
      (fun t : Fin 1 → ℝ ↦ deriv f (t 0)) BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.integral (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann
      (fun t : Fin 1 → ℝ ↦ deriv f (t 0)) BoxIntegral.BoxAdditiveMap.volume = f b - f a :=
  (second_ftc_riemann hab hfc hfd hint).integral_eq

end Papers.arxiv_2510_00999
