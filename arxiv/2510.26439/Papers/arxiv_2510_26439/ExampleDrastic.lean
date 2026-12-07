module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Mengyu Luo, and Jie Zhang,
"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?",
arXiv:2510.26439 (v2), https://arxiv.org/abs/2510.26439.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilisticMetric.TriangleConvolution

/-!
# The Drastic Triangle Function $\tau_D$ (`arXiv:2510.26439v2`)

This module formalizes Example 2.13 of Hongliang Lai, Mengyu Luo, and Jie Zhang, *"When is the
operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?"* (`arXiv:2510.26439v2`, Section 2):
although the drastic product $T_D$ (`TNorm.drastic`) is not left-continuous, the additive supremum
convolution $\tau_D = \tau_{T_D, +}$ (`tauAddOp ⇑TNorm.drastic`) admits the closed-form formula
$$\tau_D(f, g)(x) = \max\{f(x - g^\wedge(1)),\, g(x - f^\wedge(1))\} \qquad (x < \infty),$$
where $f^\wedge(1) = \sup\{t \in [0, \infty] \mid f(t) < 1\}$ (`f.quasiInv 1`) and $x - r$ is
truncated subtraction on $\mathbb{R}_{\ge 0}^\infty$ (`max (0, x - r)`), together with
$\tau_D(f, g)(\infty) = 1$. From this closed-form expression, $\tau_D$ maps $\Delta^+ \times
\Delta^+$ into $\Delta^+$ and satisfies all triangle-function axioms (commutativity, associativity,
coordinatewise monotonicity, and unit identity $\varepsilon_0$), witnessing that left-continuity of
$T$ is sufficient but not necessary for $\tau_{T, +}$ to be a triangle function on $\Delta^+$.

## Main declarations

* `Papers.arxiv_2510_26439.tauAddOp_drastic_apply_of_lt_top`: closed-form formula for
  `tauAddOp ⇑TNorm.drastic f g x` at finite `x : ℝ≥0∞` (`x < ⊤`).
* `Papers.arxiv_2510_26439.tauAddOp_drastic_top`: boundary value
  `tauAddOp ⇑TNorm.drastic f g ⊤ = 1`.
* `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauAddOp_drastic`:
  `tauAddOp ⇑TNorm.drastic` maps `Δ⁺ × Δ⁺` into `Δ⁺`.
* `Papers.arxiv_2510_26439.tauDrastic`: the bundled operation `Δ⁺ → Δ⁺ → Δ⁺` realizing
  `tauAddOp ⇑TNorm.drastic`, with evaluation lemmas `tauDrastic_apply`,
  `tauDrastic_apply_of_lt_top` (`@[simp]`), and `tauDrastic_apply_top`.
* `Papers.arxiv_2510_26439.quasiInv_one_tauDrastic`: additivity `(tauDrastic f g).quasiInv 1 =
  f.quasiInv 1 + g.quasiInv 1`.
* `Papers.arxiv_2510_26439.isTriangleFunction_tauDrastic`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauAddOp_drastic`: `tauDrastic` is a triangle
  function on `Δ⁺` (`tauAddOp ⇑TNorm.drastic` is a raw triangle function).
* `Papers.arxiv_2510_26439.not_isLeftContinuousOp_drastic_and_isRawTriangleFunction`:
  `⇑TNorm.drastic` is not left-continuous yet `tauAddOp ⇑TNorm.drastic` is a raw triangle function.
* `Papers.arxiv_2510_26439.unitTruncQuasiInvOne`,
  `Papers.arxiv_2510_26439.erratum_example_drastic_unit_domain_false`: counterexample for the
  `[0, 1]` domain slip in the paper's display of $f^\wedge(1)$.

## Source correspondence

* Example 2.13 (`main.tex`, lines 763–771):
  `Papers.arxiv_2510_26439.tauAddOp_drastic_apply_of_lt_top`,
  `Papers.arxiv_2510_26439.tauAddOp_drastic_top`,
  `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauAddOp_drastic`,
  `Papers.arxiv_2510_26439.tauDrastic`,
  `Papers.arxiv_2510_26439.quasiInv_one_tauDrastic`,
  `Papers.arxiv_2510_26439.isTriangleFunction_tauDrastic`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauAddOp_drastic`,
  `Papers.arxiv_2510_26439.not_isLeftContinuousOp_drastic_and_isRawTriangleFunction`.

## Formalization Notes

* In `main.tex`, lines 767–768 (`arXiv:2510.26439v2`, Example 2.13), the quasi-inverse $f^\wedge(1)$
  is displayed with supremum over $t \in [0, 1]$ rather than $t \in [0, \infty]$; see
  `Papers.arxiv_2510_26439.unitTruncQuasiInvOne` and
  `Papers.arxiv_2510_26439.erratum_example_drastic_unit_domain_false`.
* At the endpoint $x = \infty$, $\tau_D(f, g)(\infty) = 1$ (`tauAddOp_drastic_top`), while the
  difference $x - g^\wedge(1)$ encounters the indeterminate form $\infty - \infty$ when
  $g^\wedge(1) = \infty$ (e.g., $g = \varepsilon_\infty$); accordingly, the closed-form subtraction
  identity `tauAddOp_drastic_apply_of_lt_top` is stated for finite $x < \infty$.
-/

public section

noncomputable section

open Set ProbabilityTheory ProbabilityTheory.DistanceDistributionFun
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_26439

/-! ### 1. Closed-Form Formula for `τ_D` -/

private lemma tnormDrastic_apply_eq_max_ite (a b : I) :
    TNorm.drastic a b = max (if b = 1 then a else 0) (if a = 1 then b else 0) := by
  classical
  rw [TNorm.drastic_apply]
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · subst ha hb; simp
  · subst ha; simp [hb, unitInterval.le_one']
  · subst hb; simp [ha, unitInterval.le_one']
  · have hmax : max a b ≠ 1 := mt unitInterval.max_eq_one_iff.mp (not_or.mpr ⟨ha, hb⟩)
    simp [ha, hb, hmax]

private lemma iSup_apply_sub_eq_apply_sub_quasiInv (f g : DistanceDistributionFun)
    {x : ℝ≥0∞} (hx : x < ⊤) :
    (⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : u + v = x) (_ : g v = 1), f u) = f (x - g.quasiInv 1) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ iSup_le fun hgv ↦ ?_
    have hq_le_v : g.quasiInv 1 ≤ v := by
      by_contra hlt
      push Not at hlt
      exact (g.apply_lt_one_of_lt_quasiInv_one hlt).ne hgv
    have hu_eq : u = x - v := by
      have hv_ne : v ≠ ⊤ := ((le_add_self : v ≤ u + v).trans_lt (huv.symm ▸ hx)).ne
      exact ENNReal.eq_sub_of_add_eq hv_ne huv
    rw [hu_eq]
    exact f.monotone (tsub_le_tsub_left hq_le_v x)
  · by_cases hx_le : x ≤ g.quasiInv 1
    · rw [tsub_eq_zero_of_le hx_le, f.map_zero]
      exact unitInterval.nonneg'
    · have hq_lt_x : g.quasiInv 1 < x := lt_of_not_ge hx_le
      have hx0 : 0 < x - g.quasiInv 1 := tsub_pos_of_lt hq_lt_x
      have hxtop : x - g.quasiInv 1 < ⊤ := tsub_le_self.trans_lt hx
      rw [f.apply_eq_iSup_lt hx0 hxtop]
      refine iSup₂_le fun u hu ↦ ?_
      have hux : u < x := hu.trans_le tsub_le_self
      set v : ℝ≥0∞ := x - u
      have huv : u + v = x := add_tsub_cancel_of_le hux.le
      have hq_lt_v : g.quasiInv 1 < v := by
        rw [lt_tsub_iff_right] at hu
        have hadd_lt : u + g.quasiInv 1 < u + v := by rwa [huv]
        exact (ENNReal.add_lt_add_iff_left (hux.trans hx).ne).mp hadd_lt
      have hgv : g v = 1 := g.apply_eq_one_of_quasiInv_one_lt hq_lt_v
      exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv (le_iSup_of_le hgv le_rfl)))

/-- Closed-form formula for the drastic additive convolution `τ_D(f, g)(x)` at any finite
`x ∈ [0, ∞)`:
`tauAddOp ⇑TNorm.drastic f g x = max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1))`. -/
theorem tauAddOp_drastic_apply_of_lt_top (f g : DistanceDistributionFun) {x : ℝ≥0∞}
    (hx : x < ⊤) :
    tauAddOp (⇑TNorm.drastic) f g x =
      max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) := by
  have hL_le : tauAddOp (⇑TNorm.drastic) f g x ≤
      max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) := by
    rw [tauAddOp_eq]
    refine tauOp_le fun u v huv ↦ ?_
    rw [tconormAdd_def] at huv
    rw [tnormDrastic_apply_eq_max_ite]
    refine max_le ?_ ?_
    · by_cases hgv : g v = 1
      · rw [ite_eq_left hgv]
        have h1 : (⨆ (u' : ℝ≥0∞) (v' : ℝ≥0∞) (_ : u' + v' = x) (_ : g v' = 1), f u') =
            f (x - g.quasiInv 1) := iSup_apply_sub_eq_apply_sub_quasiInv f g hx
        calc
          f u ≤ ⨆ (u' : ℝ≥0∞) (v' : ℝ≥0∞) (_ : u' + v' = x) (_ : g v' = 1), f u' :=
            le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv (le_iSup_of_le hgv le_rfl)))
          _ = f (x - g.quasiInv 1) := h1
          _ ≤ max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) := le_max_left _ _
      · rw [ite_eq_right hgv]; exact unitInterval.nonneg'
    · by_cases hfu : f u = 1
      · rw [ite_eq_left hfu]
        have h2 : (⨆ (v' : ℝ≥0∞) (u' : ℝ≥0∞) (_ : v' + u' = x) (_ : f u' = 1), g v') =
            g (x - f.quasiInv 1) := iSup_apply_sub_eq_apply_sub_quasiInv g f hx
        calc
          g v ≤ ⨆ (v' : ℝ≥0∞) (u' : ℝ≥0∞) (_ : v' + u' = x) (_ : f u' = 1), g v' :=
            le_iSup_of_le v (le_iSup_of_le u (le_iSup_of_le ((add_comm v u).trans huv)
              (le_iSup_of_le hfu le_rfl)))
          _ = g (x - f.quasiInv 1) := h2
          _ ≤ max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) := le_max_right _ _
      · rw [ite_eq_right hfu]; exact unitInterval.nonneg'
  have hR_le : max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) ≤
      tauAddOp (⇑TNorm.drastic) f g x := by
    rw [tauAddOp_eq]
    refine max_le ?_ ?_
    · rw [← iSup_apply_sub_eq_apply_sub_quasiInv f g hx]
      refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ iSup_le fun hgv ↦ ?_
      have hev : f u = TNorm.drastic (f u) (g v) := by rw [hgv, TNorm.drastic.one_right]
      exact hev.le.trans (le_tauOp (L := tconormAdd) ((tconormAdd_def u v).trans huv))
    · rw [← iSup_apply_sub_eq_apply_sub_quasiInv g f hx]
      refine iSup_le fun v ↦ iSup_le fun u ↦ iSup_le fun hvu ↦ iSup_le fun hfu ↦ ?_
      have hev : g v = TNorm.drastic (f u) (g v) := by rw [hfu, TNorm.drastic.one_left]
      exact hev.le.trans
        (le_tauOp (L := tconormAdd) ((tconormAdd_def u v).trans ((add_comm u v).trans hvu)))
  exact le_antisymm hL_le hR_le

/-- Value of `tauAddOp ⇑TNorm.drastic f g` at `⊤`: `tauAddOp ⇑TNorm.drastic f g ⊤ = 1`. -/
theorem tauAddOp_drastic_top (f g : DistanceDistributionFun) :
    tauAddOp (⇑TNorm.drastic) f g ⊤ = 1 := by
  rw [tauAddOp_eq]
  exact tauOp_top TNorm.drastic.isTNorm.toIsTNormPreOp
    (isTConorm_tconormAdd.isTConormPreOp_of_continuous continuous_tconormAdd) f g

/-! ### 2. Bundled `tauDrastic` and Direct Proof of Triangle Function Axioms -/

private lemma continuousWithinAt_shift_sub (f : DistanceDistributionFun) (r : ℝ≥0∞)
    {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    ContinuousWithinAt (fun t : ℝ≥0∞ ↦ f (t - r)) (Set.Iio x) x := by
  have hmono : Monotone (fun t : ℝ≥0∞ ↦ f (t - r)) :=
    fun _ _ hab ↦ f.monotone (tsub_le_tsub_right hab r)
  rw [continuousWithinAt_Iio_iff_eq_iSup_lt hmono hx0 hxtop]
  refine le_antisymm ?_ (iSup₂_le fun _ ht ↦ hmono ht.le)
  by_cases hle : x ≤ r
  · rw [tsub_eq_zero_of_le hle, f.map_zero]
    exact unitInterval.nonneg'
  · have hlt : r < x := lt_of_not_ge hle
    have hsub0 : 0 < x - r := tsub_pos_of_lt hlt
    have hsub_top : x - r < ⊤ := tsub_le_self.trans_lt hxtop
    rw [f.apply_eq_iSup_lt hsub0 hsub_top]
    refine iSup₂_le fun s hs ↦ ?_
    have hr_ne : r ≠ ⊤ := (hlt.trans hxtop).ne
    have hsr_lt : s + r < x := by
      rw [lt_tsub_iff_right] at hs
      exact hs
    have hs_eq : (s + r) - r = s := ENNReal.add_sub_cancel_right hr_ne
    exact le_iSup₂_of_le (s + r) hsr_lt (by rw [hs_eq])

/-- `tauAddOp ⇑TNorm.drastic` maps `Δ⁺ × Δ⁺` into `Δ⁺`. -/
theorem mapsIntoDistanceDistribution_tauAddOp_drastic :
    MapsIntoDistanceDistribution (tauAddOp ⇑TNorm.drastic) := by
  intro f g
  have hmono : Monotone (tauAddOp (⇑TNorm.drastic) f g) := by
    rw [show tauAddOp (⇑TNorm.drastic) f g = tauOp (⇑TNorm.drastic) tconormAdd f g from
      funext (tauAddOp_eq (⇑TNorm.drastic) f g)]
    exact tauOp_monotone TNorm.drastic.isTNorm.toIsTNormPreOp
      (isTConorm_tconormAdd.isTConormPreOp_of_continuous continuous_tconormAdd) f g
  have hzero : tauAddOp (⇑TNorm.drastic) f g 0 = 0 := by
    rw [tauAddOp_eq]
    exact tauOp_zero_of_isTConorm TNorm.drastic.isTNorm.toIsTNormPreOp isTConorm_tconormAdd f g
  refine ⟨hzero, tauAddOp_drastic_top f g, hmono, fun x hx0 hxtop ↦ ?_⟩
  rw [continuousWithinAt_Iio_iff_eq_iSup_lt hmono hx0 hxtop,
    tauAddOp_drastic_apply_of_lt_top f g hxtop]
  refine le_antisymm ?_ ?_
  · have hc1 : ContinuousWithinAt (fun t ↦ f (t - g.quasiInv 1)) (Set.Iio x) x :=
      continuousWithinAt_shift_sub f (g.quasiInv 1) hx0 hxtop
    have hc2 : ContinuousWithinAt (fun t ↦ g (t - f.quasiInv 1)) (Set.Iio x) x :=
      continuousWithinAt_shift_sub g (f.quasiInv 1) hx0 hxtop
    have h1 : f (x - g.quasiInv 1) =
        ⨆ (t : ℝ≥0∞) (_ : t < x), f (t - g.quasiInv 1) :=
      (continuousWithinAt_Iio_iff_eq_iSup_lt
        (fun _ _ h ↦ f.monotone (tsub_le_tsub_right h _)) hx0 hxtop).mp hc1
    have h2 : g (x - f.quasiInv 1) =
        ⨆ (t : ℝ≥0∞) (_ : t < x), g (t - f.quasiInv 1) :=
      (continuousWithinAt_Iio_iff_eq_iSup_lt
        (fun _ _ h ↦ g.monotone (tsub_le_tsub_right h _)) hx0 hxtop).mp hc2
    refine max_le ?_ ?_
    · rw [h1]
      refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
      rw [tauAddOp_drastic_apply_of_lt_top f g (ht.trans hxtop)]
      exact le_max_left _ _
    · rw [h2]
      refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
      rw [tauAddOp_drastic_apply_of_lt_top f g (ht.trans hxtop)]
      exact le_max_right _ _
  · refine iSup₂_le fun t ht ↦ ?_
    rw [tauAddOp_drastic_apply_of_lt_top f g (ht.trans hxtop)]
    exact max_le_max (f.monotone (tsub_le_tsub_right ht.le _))
      (g.monotone (tsub_le_tsub_right ht.le _))

/-- The drastic triangle operation `τ_D : Δ⁺ → Δ⁺ → Δ⁺` realizing `tauAddOp ⇑TNorm.drastic`. -/
def tauDrastic (f g : DistanceDistributionFun) : DistanceDistributionFun :=
  toTriangleOp (tauAddOp ⇑TNorm.drastic) mapsIntoDistanceDistribution_tauAddOp_drastic f g

/-- Definitional unfolding of `tauDrastic`. -/
theorem tauDrastic_def (f g : DistanceDistributionFun) :
    tauDrastic f g =
      toTriangleOp (tauAddOp ⇑TNorm.drastic) mapsIntoDistanceDistribution_tauAddOp_drastic f g := by
  rw [tauDrastic]

/-- Definitional evaluation of `tauDrastic`. -/
theorem tauDrastic_apply (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauDrastic f g x = tauAddOp (⇑TNorm.drastic) f g x := by
  rw [tauDrastic_def, toTriangleOp_apply]

/-- Closed-form evaluation of `tauDrastic` at finite `x < ⊤`. -/
@[simp]
theorem tauDrastic_apply_of_lt_top (f g : DistanceDistributionFun) {x : ℝ≥0∞} (hx : x < ⊤) :
    tauDrastic f g x = max (f (x - g.quasiInv 1)) (g (x - f.quasiInv 1)) := by
  rw [tauDrastic_apply, tauAddOp_drastic_apply_of_lt_top f g hx]

/-- Boundary value of `tauDrastic` at `⊤`. -/
theorem tauDrastic_apply_top (f g : DistanceDistributionFun) :
    tauDrastic f g ⊤ = 1 := by
  rw [tauDrastic_apply, tauAddOp_drastic_top f g]

private lemma apply_sub_lt_one_of_lt_add (f : DistanceDistributionFun) {t b : ℝ≥0∞}
    (ht : t < f.quasiInv 1 + b) : f (t - b) < 1 := by
  by_cases hb : b = ⊤
  · subst hb
    simp
  · by_cases hle : t ≤ b
    · rw [tsub_eq_zero_of_le hle, f.map_zero]
      exact zero_lt_one
    · have hlt : b < t := lt_of_not_ge hle
      exact f.apply_lt_one_of_lt_quasiInv_one ((ENNReal.sub_lt_iff_lt_right hb hlt.le).mpr ht)

/-- The quasi-inverse at `1` is additive under `tauDrastic`:
`(tauDrastic f g).quasiInv 1 = f.quasiInv 1 + g.quasiInv 1`. -/
theorem quasiInv_one_tauDrastic (f g : DistanceDistributionFun) :
    (tauDrastic f g).quasiInv 1 = f.quasiInv 1 + g.quasiInv 1 := by
  refine le_antisymm ?_ ?_
  · rw [quasiInv_def]
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have httop : t < ⊤ := by
      by_contra hnot
      have htop : t = ⊤ := top_unique (not_lt.mp hnot)
      rw [htop, (tauDrastic f g).map_top] at ht
      exact lt_irrefl (1 : I) ht
    rw [tauDrastic_apply_of_lt_top f g httop] at ht
    have hf_lt : f (t - g.quasiInv 1) < 1 := lt_of_le_of_lt (le_max_left _ _) ht
    have hq_lt : f.quasiInv 1 < t - g.quasiInv 1 :=
      lt_tsub_iff_right.mpr ((add_comm (g.quasiInv 1) (f.quasiInv 1)) ▸ hlt)
    exact hf_lt.ne (f.apply_eq_one_of_quasiInv_one_lt hq_lt)
  · by_contra hlt
    push Not at hlt
    obtain ⟨t, hqt, htsum⟩ := exists_between hlt
    have httop : t < ⊤ := lt_of_lt_of_le htsum le_top
    have htau_eq : tauDrastic f g t = 1 := (tauDrastic f g).apply_eq_one_of_quasiInv_one_lt hqt
    rw [tauDrastic_apply_of_lt_top f g httop] at htau_eq
    have h1 : f (t - g.quasiInv 1) < 1 := apply_sub_lt_one_of_lt_add f htsum
    have h2 : g (t - f.quasiInv 1) < 1 :=
      apply_sub_lt_one_of_lt_add g ((add_comm (f.quasiInv 1) (g.quasiInv 1)) ▸ htsum)
    exact (max_lt h1 h2).ne htau_eq

/-- `tauDrastic` is a triangle function on `Δ⁺`. -/
theorem isTriangleFunction_tauDrastic : IsTriangleFunction tauDrastic := by
  refine IsTriangleFunction.of_step_zero_left ?_ ?_ ?_ ?_
  · intro f g
    ext x
    by_cases hx : x = ⊤
    · simp [hx]
    · simp only [tauDrastic_apply_of_lt_top _ _ (lt_top_iff_ne_top.mpr hx)]
      exact congrArg Subtype.val (max_comm _ _)
  · intro f g h
    ext x
    by_cases hx : x = ⊤
    · simp [hx]
    · have hxtop : x < ⊤ := lt_top_iff_ne_top.mpr hx
      simp only [tauDrastic_apply_of_lt_top _ _ hxtop, quasiInv_one_tauDrastic]
      have hsub1 : x - h.quasiInv 1 < ⊤ := tsub_le_self.trans_lt hxtop
      have hsub2 : x - f.quasiInv 1 < ⊤ := tsub_le_self.trans_lt hxtop
      rw [tauDrastic_apply_of_lt_top f g hsub1, tauDrastic_apply_of_lt_top g h hsub2]
      rw [tsub_tsub, tsub_tsub, tsub_tsub, tsub_tsub, add_comm (g.quasiInv 1) (h.quasiInv 1),
        add_comm (f.quasiInv 1) (g.quasiInv 1), add_comm (h.quasiInv 1) (f.quasiInv 1)]
      exact congrArg Subtype.val (max_assoc _ _ _)
  · intro f₁ f₂ g₁ g₂ hf hg x
    rw [tauDrastic_apply, tauDrastic_apply, tauAddOp_eq, tauAddOp_eq]
    exact tauOp_mono_args TNorm.drastic.isTNorm.toIsTNormPreOp tconormAdd hf hg x
  · intro f
    ext x
    rw [tauDrastic_apply, tauAddOp_eq,
      tauOp_step_zero_left TNorm.drastic.isTNorm.toIsTNormPreOp isTConorm_tconormAdd
        continuous_tconormAdd f x]

/-- The raw supremum convolution `tauAddOp ⇑TNorm.drastic` is a raw triangle function on `Δ⁺`. -/
theorem isRawTriangleFunction_tauAddOp_drastic :
    IsRawTriangleFunction (tauAddOp ⇑TNorm.drastic) :=
  ⟨tauDrastic, isTriangleFunction_tauDrastic, tauDrastic_apply⟩

/-- Left-continuity of `T` is sufficient but not necessary for `tauAddOp T` to be a triangle
function on `Δ⁺`: `⇑TNorm.drastic` is not left-continuous, yet `tauAddOp ⇑TNorm.drastic` is a raw
triangle function. -/
theorem not_isLeftContinuousOp_drastic_and_isRawTriangleFunction :
    ¬ IsLeftContinuousOp (⇑TNorm.drastic) ∧ IsRawTriangleFunction (tauAddOp ⇑TNorm.drastic) :=
  ⟨not_isLeftContinuousOp_drastic, isRawTriangleFunction_tauAddOp_drastic⟩

/-! ### 3. Erratum Witness for the `[0, 1]` Domain Slip in `f.quasiInv 1` -/

/-- Literal `[0, 1]`-restricted supremum `sup {t ∈ [0, 1] | f t < 1}` written in the paper's
display for $f^\wedge(1)$. -/
def unitTruncQuasiInvOne (f : DistanceDistributionFun) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | t ≤ 1 ∧ f t < 1}

/-- Definitional unfolding of `unitTruncQuasiInvOne`. -/
theorem unitTruncQuasiInvOne_def (f : DistanceDistributionFun) :
    unitTruncQuasiInvOne f = sSup {t : ℝ≥0∞ | t ≤ 1 ∧ f t < 1} := by
  rw [unitTruncQuasiInvOne]

/-- Counterexample showing that replacing `f.quasiInv 1 = sSup {t | f t < 1}` by the `[0, 1]`
supremum `unitTruncQuasiInvOne f = sSup {t ≤ 1 | f t < 1}` invalidates the closed-form formula
for `tauAddOp ⇑TNorm.drastic` at `f = g = step 2` and `x = 7 / 2`. -/
theorem erratum_example_drastic_unit_domain_false :
    tauAddOp (⇑TNorm.drastic) (step 2) (step 2) ((7 : ℝ≥0∞) / 2) ≠
      max (step 2 ((7 : ℝ≥0∞) / 2 - unitTruncQuasiInvOne (step 2)))
        (step 2 ((7 : ℝ≥0∞) / 2 - unitTruncQuasiInvOne (step 2))) := by
  have hxtop : (7 : ℝ≥0∞) / 2 < ⊤ :=
    ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hq2 : (step (2 : ℝ≥0∞)).quasiInv 1 = 2 := by
    rw [quasiInv_one_eq_sSup]
    refine le_antisymm (sSup_le fun t ht ↦ ?_) ?_
    · by_contra hgt
      push Not at hgt
      have ht1 : step (2 : ℝ≥0∞) t = 1 := step_apply_of_lt hgt
      have ht_lt : step (2 : ℝ≥0∞) t < 1 := ht
      rw [ht1] at ht_lt
      exact lt_irrefl (1 : I) ht_lt
    · refine le_sSup ?_
      change step (2 : ℝ≥0∞) 2 < 1
      rw [step_apply_of_le le_rfl (by norm_num)]
      exact zero_lt_one
  have hsub_le : (7 : ℝ≥0∞) / 2 - 2 ≤ 2 := by
    have h72 : (7 : ℝ≥0∞) / 2 ≤ 4 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
    exact tsub_le_iff_right.mpr (by simpa [show (2 : ℝ≥0∞) + 2 = 4 by norm_num] using h72)
  have hlhs : tauAddOp (⇑TNorm.drastic) (step 2) (step 2) ((7 : ℝ≥0∞) / 2) = 0 := by
    rw [tauAddOp_drastic_apply_of_lt_top (step 2) (step 2) hxtop, hq2, max_self]
    exact step_apply_of_le hsub_le (tsub_le_self.trans_lt hxtop)
  have htrunc : unitTruncQuasiInvOne (step 2) = 1 := by
    rw [unitTruncQuasiInvOne_def]
    refine le_antisymm (sSup_le fun _ ht ↦ ht.1) (le_sSup ?_)
    refine ⟨le_rfl, ?_⟩
    rw [step_apply_of_le (by norm_num) ENNReal.one_lt_top]
    exact zero_lt_one
  have hrhs_lt : (2 : ℝ≥0∞) < (7 : ℝ≥0∞) / 2 - 1 := by
    rw [lt_tsub_iff_right, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    norm_num
  have hrhs :
      max (step 2 ((7 : ℝ≥0∞) / 2 - unitTruncQuasiInvOne (step 2)))
        (step 2 ((7 : ℝ≥0∞) / 2 - unitTruncQuasiInvOne (step 2))) = 1 := by
    rw [htrunc, max_self, step_apply_of_lt hrhs_lt]
  rw [hlhs, hrhs]
  exact zero_ne_one

end Papers.arxiv_2510_26439

end
