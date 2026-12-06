module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Time-optimal synchronisation to self-sustained oscillations under
   bounded control", arXiv:2507.19560, https://arxiv.org/abs/2507.19560, DOI:
   https://doi.org/10.1103/ydzs-l1zd. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19560.BangBangAndTerminal
public import Papers.arxiv_2507_19560.CriticalAndFinalBang

/-!
# Van der Pol Terminal Bang Rules, Multi-Bang Protocols, and Critical Switch Counting

Formalizes the van der Pol oscillator specialization, multi-bang control structure, and
critical-trajectory `x₁`-axis crossing count from `arXiv:2507.19560v2` (`main.tex:204-258`,
Eq. `(21)` and Figs. `1–3`):

1. **Van der Pol terminal bang sign rules (`main.tex:217, 247`)**:
   - `Papers.arxiv_2507_19560.vdp_terminal_bang_exterior`: for `h(x) = x^2 - 1`, `V(x) = x^2 / 2`,
     any exterior approach to the limit cycle satisfies `sgn(Ff) = -sgn(x₂(tf))` when `x₂(tf) ≠ 0`,
     and `sgn(Ff) = -sgn(x₁(tf))` at `(±x_lc^max, 0)` when `K < x_lc^max` (`BL+` and `BR-`).
   - `Papers.arxiv_2507_19560.vdp_terminal_bang_interior`: reversed terminal bang signs for
     interior approaches (`sgn(Ff) = sgn(x₂(tf))` when `x₂(tf) ≠ 0`, and
     `sgn(Ff) = sgn(x₁(tf))` at `(±x_lc^max, 0)` when `K < x_lc^max`).
   - `Papers.arxiv_2507_19560.exterior_axis_initial_two_bang_criterion`: any zero-switch (1-bang)
     exterior PMP extremal terminating at a non-extreme limit cycle point `x₂(tf) ≠ 0` satisfies
     `p₂(tf / 2) * x₂(tf) < 0` and `F(tf / 2) * x₂(tf) < 0` (ruling out `F(0⁺) * x₂(tf) > 0`;
     cf. `main.tex:217-227`).
2. **Bang-bang protocols and critical-trajectory axis-crossing count (`main.tex:229-249`)**:
   - `Papers.arxiv_2507_19560.IsBangBangProtocol`: `n`-bang piecewise-constant protocol
     alternating between `+K` and `-K` across `0 = τ₀ < τ₁ < ⋯ < τₙ = tf`.
   - `Papers.arxiv_2507_19560.IsPMPExtremal.isBangBangProtocol_one_of_zero_free` and
     `Papers.arxiv_2507_19560.IsPMPExtremal.isBangBangProtocol_two_of_single_switch`: 1-bang
     and 2-bang characterizations from zero and one interior switching times of `p₂`.
   - `Papers.arxiv_2507_19560.IsCriticalTrajectory.axis_crossings_eq_bang_switches`: along an
     `n`-bang critical trajectory satisfying `V'(x₁(t)) ≠ F(t)` at interior `x₁`-axis crossings on
     each open bang interval `(τ_k, τ_{k+1})`, `{t ∈ (0, tf) | x₂(t) = 0}` coincides with the
     `n - 1` interior switching times `τ₁, …, τ_{n-1}`.
3. **Intended-domain non-vacuity witnesses (`main.tex:212`)**:
   - `Papers.arxiv_2507_19560.vanDerPol_paper_param_isLienard` (`μ = 0.1`),
     `Papers.arxiv_2507_19560.isBangBangProtocol_one_witness`, and
     `Papers.arxiv_2507_19560.isBangBangProtocol_two_witness`.

## Main declarations

* `Papers.arxiv_2507_19560.vdp_terminal_bang_exterior`, `vdp_terminal_bang_interior`
* `Papers.arxiv_2507_19560.exterior_axis_initial_two_bang_criterion`
* `Papers.arxiv_2507_19560.IsBangBangProtocol`
* `Papers.arxiv_2507_19560.IsPMPExtremal.isBangBangProtocol_one_of_zero_free`
* `Papers.arxiv_2507_19560.IsPMPExtremal.isBangBangProtocol_two_of_single_switch`
* `Papers.arxiv_2507_19560.IsCriticalTrajectory.axis_crossings_eq_bang_switches`
* `Papers.arxiv_2507_19560.vanDerPol_paper_param_isLienard`
* `Papers.arxiv_2507_19560.isBangBangProtocol_one_witness`, `isBangBangProtocol_two_witness`

## Source correspondence

* `main.tex` (`arXiv:2507.19560v2`):
  Numerical analysis setup (`main.tex:204-213`), Exterior points (`main.tex:215-244`),
  Interior points (`main.tex:245-258`), Eq. `(21)`, and Figs. `1–3`.

## Formalization Notes

* `IsCriticalTrajectory.axis_crossings_eq_bang_switches` assumes the sharp non-degeneracy
  condition `V'(x₁(t)) ≠ F(t)` at interior `x₁`-axis crossings on each open bang interval
  `(τ_k, τ_{k+1})`, which applies both outside and inside the limit cycle (including crossings
  with `|V'(x₁)| ≤ K`).
* `exterior_axis_initial_two_bang_criterion` establishes the terminal sign obstruction for 1-bang
  exterior PMP extremals (`p₂(tf / 2) * x₂(tf) < 0 ∧ F(tf / 2) * x₂(tf) < 0`); the global
  observation in `main.tex:227` (`Fig. 1`, left, `K = 2`) that two bangs are always necessary from
  the `x₁`-axis is a numerical property of the optimal phase portrait at large `K`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_19560

/-! ### 1. Van der Pol Terminal Bang Rules and Exterior Axis Criterion -/

/-- **Van der Pol exterior terminal bang rule (`main.tex:217`)**: for the van der Pol oscillator
`h(x) = x^2 - 1`, `V(x) = x^2 / 2` with `μ > 0`, any trajectory approaching `{χ_lc = 0}` from
the exterior (`χ_lc > 0` on `(tf - δ, tf)`) under constant control `|Ff| = K > 0` satisfies
`sgn(Ff) = -sgn(x₂(tf))` when `x₂(tf) ≠ 0`, and `sgn(Ff) = -sgn(x₁(tf))` when `x₂(tf) = 0` and
`K < x_lc^max` (`BL+` at `(-x_lc^max, 0)` and `BR-` at `(+x_lc^max, 0)`). -/
theorem vdp_terminal_bang_exterior {μ δ K tf Ff : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ)
    (lc : @LimitCycleDefiningFunction μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      (ODE.isLienard_vanDerPol hμ))
    (hδ : 0 < δ) (hK : 0 < K) (hFf_abs : |Ff| = K)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x
        (ODE.drivenLienardField μ ODE.vanDerPolDamping ODE.vanDerPolPotential (x t, Ff))
        (Icc (tf - δ) tf) t)
    (hmem : @LimitCycleDefiningFunction.memCycle μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      (ODE.isLienard_vanDerPol hμ) lc (x tf))
    (hext : ∀ t ∈ Ioo (tf - δ) tf,
      @LimitCycleDefiningFunction.isExterior μ ODE.vanDerPolDamping ODE.vanDerPolPotential
        (ODE.isLienard_vanDerPol hμ) lc (x t)) :
    (x tf 1 ≠ 0 → Real.sign Ff = -Real.sign (x tf 1)) ∧
      (x tf 1 = 0 →
        K < @LimitCycleDefiningFunction.xMax μ ODE.vanDerPolDamping ODE.vanDerPolPotential
          (ODE.isLienard_vanDerPol hμ) lc →
        Real.sign Ff = -Real.sign (x tf 0)) := by
  have instL : ODE.IsLienard μ ODE.vanDerPolDamping ODE.vanDerPolPotential :=
    ODE.isLienard_vanDerPol hμ
  have hFf_ne : Ff ≠ 0 := by intro h0; rw [h0, abs_zero] at hFf_abs; linarith
  refine ⟨fun hx2_ne ↦ ?_, fun hx2_eq hK_lt ↦ ?_⟩
  · obtain ⟨_, hneg, hpos⟩ :=
      terminal_bang_sign_of_exterior_of_snd_ne_zero hδ hFf_ne hx_deriv hmem hx2_ne hext
    rcases lt_trichotomy (x tf 1) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_pos (hneg hlt), neg_neg]
    · exact absurd heq hx2_ne
    · rw [Real.sign_of_pos hgt, Real.sign_of_neg (hpos hgt)]
  · obtain ⟨hL, -, hR, -⟩ :=
      small_bound_extreme_terminal_bang hδ hK (by simpa using hK_lt) hFf_abs hx_deriv hmem
    rcases lc.eq_extremes_of_mem_zero_of_snd_eq_zero (x tf)
        ((lc.memCycle_iff (x tf)).mp hmem) hx2_eq with hr | hl
    · rw [hR hr hext, show x tf 0 = lc.xMax by rw [hr]; simp,
        Real.sign_of_neg (by linarith), Real.sign_of_pos lc.xMax_pos]
    · rw [hL hl hext, show x tf 0 = -lc.xMax by rw [hl]; simp,
        Real.sign_of_pos hK, Real.sign_of_neg (by linarith [lc.xMax_pos]), neg_neg]

/-- **Van der Pol interior terminal bang rule (`main.tex:247`)**: for the van der Pol oscillator
`h(x) = x^2 - 1`, `V(x) = x^2 / 2` with `μ > 0`, any trajectory approaching `{χ_lc = 0}` from
the interior (`χ_lc < 0` on `(tf - δ, tf)`) under constant control `|Ff| = K > 0` satisfies
`sgn(Ff) = sgn(x₂(tf))` when `x₂(tf) ≠ 0`, and `sgn(Ff) = sgn(x₁(tf))` when `x₂(tf) = 0` and
`K < x_lc^max`. -/
theorem vdp_terminal_bang_interior {μ δ K tf Ff : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ)
    (lc : @LimitCycleDefiningFunction μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      (ODE.isLienard_vanDerPol hμ))
    (hδ : 0 < δ) (hK : 0 < K) (hFf_abs : |Ff| = K)
    (hx_deriv : ∀ t ∈ Icc (tf - δ) tf,
      HasDerivWithinAt x
        (ODE.drivenLienardField μ ODE.vanDerPolDamping ODE.vanDerPolPotential (x t, Ff))
        (Icc (tf - δ) tf) t)
    (hmem : @LimitCycleDefiningFunction.memCycle μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      (ODE.isLienard_vanDerPol hμ) lc (x tf))
    (hint : ∀ t ∈ Ioo (tf - δ) tf,
      @LimitCycleDefiningFunction.isInterior μ ODE.vanDerPolDamping ODE.vanDerPolPotential
        (ODE.isLienard_vanDerPol hμ) lc (x t)) :
    (x tf 1 ≠ 0 → Real.sign Ff = Real.sign (x tf 1)) ∧
      (x tf 1 = 0 →
        K < @LimitCycleDefiningFunction.xMax μ ODE.vanDerPolDamping ODE.vanDerPolPotential
          (ODE.isLienard_vanDerPol hμ) lc →
        Real.sign Ff = Real.sign (x tf 0)) := by
  have instL : ODE.IsLienard μ ODE.vanDerPolDamping ODE.vanDerPolPotential :=
    ODE.isLienard_vanDerPol hμ
  have hFf_ne : Ff ≠ 0 := by intro h0; rw [h0, abs_zero] at hFf_abs; linarith
  refine ⟨fun hx2_ne ↦ ?_, fun hx2_eq hK_lt ↦ ?_⟩
  · obtain ⟨_, hneg, hpos⟩ :=
      terminal_bang_sign_of_interior_of_snd_ne_zero hδ hFf_ne hx_deriv hmem hx2_ne hint
    rcases lt_trichotomy (x tf 1) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_neg (hneg hlt)]
    · exact absurd heq hx2_ne
    · rw [Real.sign_of_pos hgt, Real.sign_of_pos (hpos hgt)]
  · obtain ⟨-, hL, -, hR⟩ :=
      small_bound_extreme_terminal_bang hδ hK (by simpa using hK_lt) hFf_abs hx_deriv hmem
    rcases lc.eq_extremes_of_mem_zero_of_snd_eq_zero (x tf)
        ((lc.memCycle_iff (x tf)).mp hmem) hx2_eq with hr | hl
    · rw [hR hr hint, show x tf 0 = lc.xMax by rw [hr]; simp,
        Real.sign_of_pos hK, Real.sign_of_pos lc.xMax_pos]
    · rw [hL hl hint, show x tf 0 = -lc.xMax by rw [hl]; simp,
        Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith [lc.xMax_pos])]

private lemma const_strict_sign_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_ne : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∨ (∀ t ∈ Ioo a b, f t < 0) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hsub : ∀ {s t : ℝ}, s ∈ Ioo a b → t ∈ Ioo a b → uIcc s t ⊆ Ioo a b :=
    fun hs ht r hr ↦ ⟨(lt_min hs.1 ht.1).trans_le hr.1, hr.2.trans_lt (max_lt hs.2 ht.2)⟩
  rcases lt_or_gt_of_ne (hf_ne t₀ ht₀) with hneg₀ | hpos₀
  · right; intro t ht; by_contra hge; push Not at hge
    have hpos_t : 0 < f t := lt_of_le_of_ne hge (hf_ne t ht).symm
    obtain ⟨s, hs_uicc, hs_zero⟩ := intermediate_value_uIcc (hf_cont.mono (hsub ht₀ ht))
      ((uIcc_of_le (hneg₀.le.trans hpos_t.le)).symm.subset ⟨hneg₀.le, hpos_t.le⟩)
    exact hf_ne s (hsub ht₀ ht hs_uicc) hs_zero
  · left; intro t ht; by_contra hle; push Not at hle
    have hneg_t : f t < 0 := lt_of_le_of_ne hle (hf_ne t ht)
    obtain ⟨s, hs_uicc, hs_zero⟩ := intermediate_value_uIcc (hf_cont.mono (hsub ht₀ ht))
      ((uIcc_of_ge (hneg_t.le.trans hpos₀.le)).symm.subset ⟨hneg_t.le, hpos₀.le⟩)
    exact hf_ne s (hsub ht₀ ht hs_uicc) hs_zero

private lemma hasDerivWithinAt_of_const_control_on_Ioo
    {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
    {lc : LimitCycleDefiningFunction μ h V} {K tf a b c : ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}
    (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (ha0 : 0 ≤ a) (hab : a < b) (hbtf : b ≤ tf)
    (hF : ∀ t ∈ Ioo a b, F t = c) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, c)) (Icc a b) t := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ ODE.drivenLienardField μ h V (x τ, F τ)
  let gc : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ ODE.drivenLienardField μ h V (x τ, c)
  have hg_decomp : g = fun τ ↦ ODE.classicalLienardField μ h V (x τ) + ODE.vec2 0 (F τ) :=
    funext fun τ ↦ by rw [ODE.vec2_ext_iff]; simp [g]
  have hint_g : IntegrableOn g (Icc 0 tf) volume := by
    rw [hg_decomp]
    have h1 : IntegrableOn (fun τ ↦ ODE.classicalLienardField μ h V (x τ)) (Icc 0 tf) volume :=
      ((ODE.contDiff_lienardField μ h V).continuous.comp_continuousOn ext.cont_x).integrableOn_Icc
    have hvec_cont : Continuous (fun u : ℝ ↦ ODE.vec2 0 u) :=
      ODE.continuous_iff_coord.mpr ⟨continuous_const, continuous_id⟩
    have h2 : IntegrableOn (fun τ ↦ ODE.vec2 0 (F τ)) (Icc 0 tf) volume := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        (hvec_cont.comp_aestronglyMeasurable ext.control_meas) K ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hnorm : ‖ODE.vec2 0 (F τ)‖ = |F τ| := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), ODE.norm_sq_eq_add_sq, sq_abs]; simp
      rw [hnorm]; exact ext.control_bound τ hτ
    exact h1.add h2
  have ha_mem : a ∈ Icc 0 tf := ⟨ha0, hab.le.trans hbtf⟩
  have hgc_cont : ContinuousOn gc (Icc a b) := by
    have hdecomp : gc = fun τ ↦ ODE.classicalLienardField μ h V (x τ) + ODE.vec2 0 c :=
      funext fun τ ↦ by rw [ODE.vec2_ext_iff]; simp [gc]
    rw [hdecomp]
    exact (((ODE.contDiff_lienardField μ h V).continuous.comp_continuousOn ext.cont_x).mono
      (Icc_subset_Icc ha0 hbtf)).add continuousOn_const
  have hx_eq : ∀ s ∈ Icc a b, x s = x a + ∫ τ in a..s, gc τ := by
    intro s hs
    have hs_mem : s ∈ Icc 0 tf := ⟨ha0.trans hs.1, hs.2.trans hbtf⟩
    have hi1 : IntervalIntegrable g volume 0 a :=
      (uIcc_of_le ha0 ▸ hint_g.mono_set (Icc_subset_Icc_right ha_mem.2)).intervalIntegrable
    have hi2 : IntervalIntegrable g volume a s :=
      (uIcc_of_le hs.1 ▸ hint_g.mono_set (Icc_subset_Icc ha0 hs_mem.2)).intervalIntegrable
    have hsplit : (∫ τ in (0 : ℝ)..s, g τ) = (∫ τ in (0 : ℝ)..a, g τ) + ∫ τ in a..s, g τ :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc a s → g τ = gc τ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with τ hτs hτ_uIoc
      rw [uIoc_of_le hs.1] at hτ_uIoc
      simp [g, gc, hF τ ⟨hτ_uIoc.1, lt_of_le_of_ne hτ_uIoc.2 hτs |>.trans_le hs.2⟩]
    rw [ext.state_integral s hs_mem, ext.state_integral a ha_mem, hsplit,
      intervalIntegral.integral_congr_ae hae]; abel
  intro t ht
  have hftc : HasDerivWithinAt (fun s ↦ ∫ τ in a..s, gc τ) (gc t) (Icc a b) t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · have hsm : StronglyMeasurableAtFilter gc (𝓝[>] a) volume :=
        ⟨Icc a b, Icc_mem_nhdsGT hab, hgc_cont.aestronglyMeasurable measurableSet_Icc⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a)
        ((hgc_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc le_rfl) hsm
        ((hgc_cont a ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab))).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hsm : StronglyMeasurableAtFilter gc (𝓝[≤] t) volume :=
          ⟨Icc a t, Icc_mem_nhdsLE hab, hgc_cont.aestronglyMeasurable measurableSet_Icc⟩
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic t)
          (hgc_cont.intervalIntegrable_of_Icc hab.le) hsm
          ((hgc_cont t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab))).mono Icc_subset_Iic_self
      · have hsm : StronglyMeasurableAtFilter gc (𝓝 t) volume :=
          ⟨Icc a b, Icc_mem_nhds hta htb, hgc_cont.aestronglyMeasurable measurableSet_Icc⟩
        exact (intervalIntegral.integral_hasDerivAt_right
          ((hgc_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) hsm
          ((hgc_cont t ht).continuousAt (Icc_mem_nhds hta htb))).hasDerivWithinAt
  exact (hftc.const_add (x a)).congr hx_eq (hx_eq t ht)

/-- **Exterior 1-bang terminal sign obstruction (`main.tex:217-227`)**: if an exterior PMP
extremal has no interior switching points (`p₂(t) ≠ 0` on `(0, tf)`) and terminates at a
non-extreme limit cycle state (`x₂(tf) ≠ 0`), then `p₂(tf / 2) * x₂(tf) < 0` and
`F(tf / 2) * x₂(tf) < 0`. Consequently, no 1-bang exterior PMP extremal can reach a non-extreme
state with `F(0⁺) * x₂(tf) > 0`. -/
theorem exterior_axis_initial_two_bang_criterion
    {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
    {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}
    (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (hp2 : ∀ t ∈ Ioo 0 tf, p t 1 ≠ 0)
    (hxtf : x tf 1 ≠ 0)
    (hext : ∀ t ∈ Ioo 0 tf, lc.isExterior (x t)) :
    p (tf / 2) 1 * x tf 1 < 0 ∧ F (tf / 2) * x tf 1 < 0 := by
  have hp2_cont : ContinuousOn (fun t ↦ p t 1) (Ioo 0 tf) :=
    (ODE.proj1CLM.continuous.comp_continuousOn ext.cont_p).mono Ioo_subset_Icc_self
  have hmid : tf / 2 ∈ Ioo 0 tf := ⟨half_pos ext.tf_pos, half_lt_self ext.tf_pos⟩
  have hδ : 0 < tf / 2 := half_pos ext.tf_pos
  have hsub_eq : tf - tf / 2 = tf / 2 := by ring
  have hext_half : ∀ t ∈ Ioo (tf - tf / 2) tf, lc.isExterior (x t) :=
    fun t ht ↦ hext t ⟨by linarith [ht.1], ht.2⟩
  have hconcl : ∀ c : ℝ, c ≠ 0 → (∀ t ∈ Ioo 0 tf, F t = c) → 0 < p (tf / 2) 1 * c →
      p (tf / 2) 1 * x tf 1 < 0 ∧ F (tf / 2) * x tf 1 < 0 := by
    intro c hc hFc hpc
    have hx_deriv : ∀ t ∈ Icc (tf - tf / 2) tf,
        HasDerivWithinAt x (ODE.drivenLienardField μ h V (x t, c)) (Icc (tf - tf / 2) tf) t := by
      rw [hsub_eq]
      exact hasDerivWithinAt_of_const_control_on_Ioo ext hδ.le (half_lt_self ext.tf_pos) le_rfl
        fun t ht ↦ hFc t ⟨hδ.trans ht.1, ht.2⟩
    obtain ⟨hprod, -, -⟩ := terminal_bang_sign_of_exterior_of_snd_ne_zero
      hδ hc hx_deriv ext.terminal_on_lc hxtf hext_half
    refine ⟨?_, by rw [hFc (tf / 2) hmid]; linarith⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have : p (tf / 2) 1 < 0 := by nlinarith
      have : 0 < x tf 1 := by nlinarith
      nlinarith
    · have : 0 < p (tf / 2) 1 := by nlinarith
      have : x tf 1 < 0 := by nlinarith
      nlinarith
  rcases const_strict_sign_on_Ioo ext.tf_pos hp2_cont hp2 with hpos | hneg
  · exact hconcl K ext.K_pos.ne' (fun t ht ↦ ext.control_eq_K_of_p2_pos (Ioo_subset_Icc_self ht)
      (hpos t ht)) (mul_pos (hpos (tf / 2) hmid) ext.K_pos)
  · exact hconcl (-K) (neg_ne_zero.mpr ext.K_pos.ne') (fun t ht ↦
      ext.control_eq_neg_K_of_p2_neg (Ioo_subset_Icc_self ht) (hneg t ht))
      (mul_pos_of_neg_of_neg (hneg (tf / 2) hmid) (neg_lt_zero.mpr ext.K_pos))

/-! ### 2. Bang-Bang Protocols, 1- and 2-Bang Characterizations, and Critical Switch Count -/

/-- An `n`-bang control protocol on `(0, tf)` with amplitude `K > 0`: a strictly increasing
partition `0 = τ₀ < τ₁ < ⋯ < τₙ = tf` and initial sign `σ ∈ {+1, -1}` such that
`F(t) = σ (-1)^k K` on each open subinterval `(τ_k, τ_{k+1})` (`main.tex:229-249`). -/
@[nolint defsWithUnderscore]
def IsBangBangProtocol (n : ℕ) (K tf : ℝ) (F : ℝ → ℝ) : Prop :=
  1 ≤ n ∧ 0 < tf ∧ 0 < K ∧ ∃ (τ : ℕ → ℝ) (σ : ℝ),
    (σ = 1 ∨ σ = -1) ∧ τ 0 = 0 ∧ τ n = tf ∧ StrictMonoOn τ (Iic n) ∧
    ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)), F t = σ * (-1 : ℝ) ^ k * K

theorem isBangBangProtocol_def (n : ℕ) (K tf : ℝ) (F : ℝ → ℝ) :
    IsBangBangProtocol n K tf F =
      (1 ≤ n ∧ 0 < tf ∧ 0 < K ∧ ∃ (τ : ℕ → ℝ) (σ : ℝ),
        (σ = 1 ∨ σ = -1) ∧ τ 0 = 0 ∧ τ n = tf ∧ StrictMonoOn τ (Iic n) ∧
        ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)), F t = σ * (-1 : ℝ) ^ k * K) :=
  propext Iff.rfl

@[simp] theorem isBangBangProtocol_iff {n : ℕ} {K tf : ℝ} {F : ℝ → ℝ} :
    IsBangBangProtocol n K tf F ↔
      1 ≤ n ∧ 0 < tf ∧ 0 < K ∧ ∃ (τ : ℕ → ℝ) (σ : ℝ),
        (σ = 1 ∨ σ = -1) ∧ τ 0 = 0 ∧ τ n = tf ∧ StrictMonoOn τ (Iic n) ∧
        ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)), F t = σ * (-1 : ℝ) ^ k * K :=
  Iff.rfl

private lemma exists_sign_change_of_hasDerivAt_zero {g : ℝ → ℝ} {a b ts v : ℝ}
    (ha : a < ts) (hb : ts < b) (hg_ts : g ts = 0)
    (hg_deriv : HasDerivAt g v ts) (hv : 0 < v) :
    (∃ t₁ ∈ Ioo a ts, g t₁ < 0) ∧ (∃ t₂ ∈ Ioo ts b, 0 < g t₂) := by
  have htend : Tendsto (fun t ↦ (t - ts)⁻¹ * g t) (𝓝[≠] ts) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).congr fun t ↦ by
      rw [slope_def_field, hg_ts, sub_zero, div_eq_inv_mul]
  have hev_pos : ∀ᶠ t in 𝓝[≠] ts, 0 < (t - ts)⁻¹ * g t := (tendsto_order.mp htend).1 0 hv
  refine ⟨?_, ?_⟩
  · obtain ⟨t₁, ht₁_ioo, ht₁_prod⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT ha) (nhdsLT_le_nhdsNE ts hev_pos)).exists
    have hinv_neg : (t₁ - ts)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ht₁_ioo.2)
    exact ⟨t₁, ht₁_ioo, by nlinarith⟩
  · obtain ⟨t₂, ht₂_ioo, ht₂_prod⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hb) (nhdsGT_le_nhdsNE ts hev_pos)).exists
    have hinv_pos : 0 < (t₂ - ts)⁻¹ := inv_pos.mpr (sub_pos.mpr ht₂_ioo.1)
    exact ⟨t₂, ht₂_ioo, by nlinarith⟩

namespace IsPMPExtremal

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
  {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
  {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}

/-- Any PMP extremal with no interior zero of `p₂` on `(0, tf)` is a 1-bang protocol. -/
theorem isBangBangProtocol_one_of_zero_free (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (hp2 : ∀ t ∈ Ioo 0 tf, p t 1 ≠ 0) :
    IsBangBangProtocol 1 K tf F := by
  have hp2_cont : ContinuousOn (fun t ↦ p t 1) (Ioo 0 tf) :=
    (ODE.proj1CLM.continuous.comp_continuousOn ext.cont_p).mono Ioo_subset_Icc_self
  let τ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else tf
  have hτ_mono : StrictMonoOn τ (Iic 1) := fun i hi j hj hij ↦ by
    rw [mem_Iic] at hi hj; simp [τ, (by omega : i = 0), (by omega : j = 1), ext.tf_pos]
  refine ⟨le_rfl, ext.tf_pos, ext.K_pos, τ, ?_⟩
  rcases const_strict_sign_on_Ioo ext.tf_pos hp2_cont hp2 with hpos | hneg
  · refine ⟨1, Or.inl rfl, rfl, rfl, hτ_mono, fun k hk t ht ↦ ?_⟩
    interval_cases k; simp only [τ, ↓reduceIte, zero_add, one_ne_zero] at ht
    rw [ext.control_eq_K_of_p2_pos (Ioo_subset_Icc_self ht) (hpos t ht)]; norm_num
  · refine ⟨-1, Or.inr rfl, rfl, rfl, hτ_mono, fun k hk t ht ↦ ?_⟩
    interval_cases k; simp only [τ, ↓reduceIte, zero_add, one_ne_zero] at ht
    rw [ext.control_eq_neg_K_of_p2_neg (Ioo_subset_Icc_self ht) (hneg t ht)]; norm_num

/-- Any PMP extremal with a unique interior switching point `ts ∈ (0, tf)` where `p₂(ts) = 0` is a
2-bang protocol switching at `ts` (`main.tex:227`). -/
theorem isBangBangProtocol_two_of_single_switch (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    {ts : ℝ} (hts : ts ∈ Ioo 0 tf) (hp2_ts : p ts 1 = 0)
    (hp2_off : ∀ t ∈ Ioo 0 tf, t ≠ ts → p t 1 ≠ 0) :
    IsBangBangProtocol 2 K tf F := by
  have hts_cc : ts ∈ Icc 0 tf := Ioo_subset_Icc_self hts
  have hp1_ne : p ts 0 ≠ 0 := fun hp1 ↦ by
    have hham := ext.hamiltonian_zero ts hts_cc
    rw [pontryaginHamiltonian_apply, hp1, hp2_ts] at hham
    rcases ext.nontrivial ts hts_cc with hp_ne | hp₀_ne
    · exact hp_ne (ODE.vec2_ext_iff.mpr ⟨hp1, hp2_ts⟩)
    · exact hp₀_ne (by linarith)
  have hp2_deriv : HasDerivAt (fun t ↦ p t 1) (-p ts 0) ts := by
    have hd := ODE.proj1CLM.hasFDerivAt.comp_hasDerivAt ts
      ((ext.costate_deriv ts hts_cc).hasDerivAt (Icc_mem_nhds hts.1 hts.2))
    change HasDerivAt (fun t ↦ p t 1) (costateField μ h V (x ts) (p ts) 1) ts at hd
    rw [costateField_one_coord, hp2_ts, mul_zero, add_zero] at hd; exact hd
  have hp2_cont_L : ContinuousOn (fun t ↦ p t 1) (Ioo 0 ts) :=
    (ODE.proj1CLM.continuous.comp_continuousOn ext.cont_p).mono
      ((Ioo_subset_Ioo_right hts.2.le).trans Ioo_subset_Icc_self)
  have hp2_cont_R : ContinuousOn (fun t ↦ p t 1) (Ioo ts tf) :=
    (ODE.proj1CLM.continuous.comp_continuousOn ext.cont_p).mono
      ((Ioo_subset_Ioo_left hts.1.le).trans Ioo_subset_Icc_self)
  have hp2_ne_L : ∀ t ∈ Ioo 0 ts, p t 1 ≠ 0 :=
    fun t ht ↦ hp2_off t ⟨ht.1, ht.2.trans hts.2⟩ ht.2.ne
  have hp2_ne_R : ∀ t ∈ Ioo ts tf, p t 1 ≠ 0 :=
    fun t ht ↦ hp2_off t ⟨hts.1.trans ht.1, ht.2⟩ ht.1.ne'
  let τ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then ts else tf
  have hτ_mono : StrictMonoOn τ (Iic 2) := fun i hi j hj hij ↦ by
    rw [mem_Iic] at hi hj
    interval_cases i <;> interval_cases j <;> simp [τ, hts.1, hts.2, ext.tf_pos]
  refine ⟨by norm_num, ext.tf_pos, ext.K_pos, τ, ?_⟩
  rcases lt_or_gt_of_ne hp1_ne with hp1_neg | hp1_pos
  · obtain ⟨⟨t₁, ht₁, hp2_t₁⟩, ⟨t₂, ht₂, hp2_t₂⟩⟩ :=
      exists_sign_change_of_hasDerivAt_zero hts.1 hts.2 hp2_ts hp2_deriv (neg_pos.mpr hp1_neg)
    have hL_neg : ∀ t ∈ Ioo 0 ts, p t 1 < 0 :=
      (const_strict_sign_on_Ioo hts.1 hp2_cont_L hp2_ne_L).resolve_left
        fun hpos ↦ not_lt.mpr (hpos t₁ ht₁).le hp2_t₁
    have hR_pos : ∀ t ∈ Ioo ts tf, 0 < p t 1 :=
      (const_strict_sign_on_Ioo hts.2 hp2_cont_R hp2_ne_R).resolve_right
        fun hneg ↦ not_lt.mpr (hneg t₂ ht₂).le hp2_t₂
    refine ⟨-1, Or.inr rfl, rfl, rfl, hτ_mono, fun k hk t ht ↦ ?_⟩
    interval_cases k
    · simp only [τ, ↓reduceIte, zero_add, one_ne_zero] at ht
      rw [ext.control_eq_neg_K_of_p2_neg ⟨ht.1.le, ht.2.le.trans hts.2.le⟩ (hL_neg t ht)]; norm_num
    · simp only [τ] at ht; norm_num at ht
      rw [ext.control_eq_K_of_p2_pos ⟨hts.1.le.trans ht.1.le, ht.2.le⟩ (hR_pos t ht)]; norm_num
  · obtain ⟨⟨t₁, ht₁, hp2_t₁⟩, ⟨t₂, ht₂, hp2_t₂⟩⟩ :=
      exists_sign_change_of_hasDerivAt_zero (g := fun t ↦ -p t 1) hts.1 hts.2
        (by simp [hp2_ts]) hp2_deriv.neg (neg_pos.mpr (neg_lt_zero.mpr hp1_pos))
    have hL_pos : ∀ t ∈ Ioo 0 ts, 0 < p t 1 :=
      (const_strict_sign_on_Ioo hts.1 hp2_cont_L hp2_ne_L).resolve_right
        fun hneg ↦ not_lt.mpr (hneg t₁ ht₁).le (neg_lt_zero.mp hp2_t₁)
    have hR_neg : ∀ t ∈ Ioo ts tf, p t 1 < 0 :=
      (const_strict_sign_on_Ioo hts.2 hp2_cont_R hp2_ne_R).resolve_left
        fun hpos ↦ not_lt.mpr (hpos t₂ ht₂).le (neg_pos.mp hp2_t₂)
    refine ⟨1, Or.inl rfl, rfl, rfl, hτ_mono, fun k hk t ht ↦ ?_⟩
    interval_cases k
    · simp only [τ, ↓reduceIte, zero_add, one_ne_zero] at ht
      rw [ext.control_eq_K_of_p2_pos ⟨ht.1.le, ht.2.le.trans hts.2.le⟩ (hL_pos t ht)]; norm_num
    · simp only [τ] at ht; norm_num at ht
      rw [ext.control_eq_neg_K_of_p2_neg ⟨hts.1.le.trans ht.1.le, ht.2.le⟩ (hR_neg t ht)]; norm_num

end IsPMPExtremal

private lemma partition_Ioo_by_grid {n : ℕ} {τ : ℕ → ℝ} (hτ0 : τ 0 = 0)
    (m : ℕ) (hm : m ≤ n) :
    ∀ t ∈ Ioo 0 (τ m),
      (∃ k ∈ Finset.Ico 1 m, τ k = t) ∨ (∃ k < m, t ∈ Ioo (τ k) (τ (k + 1))) := by
  induction m with
  | zero => intro t ht; rw [hτ0] at ht; exact absurd (ht.1.trans ht.2) (lt_irrefl 0)
  | succ m ih =>
    intro t ht
    rcases lt_trichotomy t (τ m) with hlt | heq | hgt
    · rcases ih (Nat.le_of_succ_le hm) t ⟨ht.1, hlt⟩ with ⟨k, hk, hτk⟩ | ⟨k, hk, ht_ioo⟩
      · exact Or.inl ⟨k, Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩, hτk⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, ht_ioo⟩
    · have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, hτ0] at heq; linarith [ht.1]
      exact Or.inl ⟨m, Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm_ne, Nat.lt_succ_self m⟩,
        heq.symm⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, ⟨hgt, ht.2⟩⟩

namespace IsCriticalTrajectory

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
  {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
  {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}

/-- **Critical-trajectory `x₁`-axis crossing count (`main.tex:195, 236, 249`)**: along a
non-degenerate `n`-bang critical trajectory (`V'(x₁(t)) ≠ F(t)` at interior `x₁`-axis crossings
on each open bang interval `(τ_k, τ_{k+1})`, covering crossings with `|V'(x₁)| ≤ K`), every
interior switching time `τ_k` (`1 ≤ k < n`) satisfies `p₂(τ_k) = 0` and `x₂(τ_k) = 0`, every
interior `x₁`-axis crossing equals a unique `τ_k` (`1 ≤ k < n`), and `{t ∈ (0, tf) | x₂(t) = 0}`
has exact cardinality `n - 1`. -/
theorem axis_crossings_eq_bang_switches
    (hcrit : IsCriticalTrajectory μ h V lc K tf x p F p₀)
    {n : ℕ} {τ : ℕ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ0 : τ 0 = 0) (hτn : τ n = tf) (hτ_mono : StrictMonoOn τ (Iic n))
    (hF_bang : ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)), F t = σ * (-1 : ℝ) ^ k * K)
    (hp2_off : ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)), p t 1 ≠ 0)
    (h_nondeg : ∀ k < n, ∀ t ∈ Ioo (τ k) (τ (k + 1)),
      x t 1 = 0 → deriv V (x t 0) ≠ F t) :
    (∀ k : ℕ, 1 ≤ k → k < n → p (τ k) 1 = 0 ∧ x (τ k) 1 = 0) ∧
      (∀ t ∈ Ioo 0 tf, x t 1 = 0 ↔ ∃ k ∈ Finset.Ico 1 n, τ k = t) ∧
      {t ∈ Ioo 0 tf | x t 1 = 0} = ((Finset.Ico 1 n).image τ : Set ℝ) ∧
      ((Finset.Ico 1 n).image τ).card = n - 1 := by
  obtain ⟨hext, -⟩ := isCriticalTrajectory_iff.mp hcrit
  have hτ_mem_Ioo : ∀ k : ℕ, 1 ≤ k → k < n → τ k ∈ Ioo 0 tf := fun k hk1 hkn ↦
    ⟨hτ0 ▸ hτ_mono (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr hkn.le) hk1,
      hτn ▸ hτ_mono (mem_Iic.mpr hkn.le) (mem_Iic.mpr le_rfl) hkn⟩
  have hswitch : ∀ k : ℕ, 1 ≤ k → k < n → p (τ k) 1 = 0 ∧ x (τ k) 1 = 0 := by
    intro k hk1 hkn
    have hkm1_lt : k - 1 < k := Nat.sub_lt hk1 zero_lt_one
    have hkm1_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hτ_prev_lt : τ (k - 1) < τ k :=
      hτ_mono (mem_Iic.mpr (hkm1_lt.le.trans hkn.le)) (mem_Iic.mpr hkn.le) hkm1_lt
    have hτ_next_lt : τ k < τ (k + 1) :=
      hτ_mono (mem_Iic.mpr hkn.le) (mem_Iic.mpr hkn) (Nat.lt_succ_self k)
    have hτ_prev_nonneg : 0 ≤ τ (k - 1) :=
      (Nat.eq_zero_or_pos (k - 1)).elim (fun h0 ↦ by rw [h0, hτ0])
        fun hpos ↦ (hτ_mem_Ioo (k - 1) hpos (hkm1_lt.trans hkn)).1.le
    have hτ_next_le : τ (k + 1) ≤ tf :=
      (eq_or_lt_of_le (Nat.succ_le_of_lt hkn)).elim (fun h ↦ by change τ k.succ ≤ tf; rw [h, hτn])
        fun hlt ↦ (hτ_mem_Ioo (k + 1) (by omega) hlt).2.le
    let t₁ : ℝ := (τ (k - 1) + τ k) / 2; let t₂ : ℝ := (τ k + τ (k + 1)) / 2
    have ht₁_ioo : t₁ ∈ Ioo (τ (k - 1)) (τ (k - 1 + 1)) := by
      rw [hkm1_eq]; exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    have ht₂_ioo : t₂ ∈ Ioo (τ k) (τ (k + 1)) := ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
    have ht₁_cc : t₁ ∈ Icc 0 tf :=
      ⟨hτ_prev_nonneg.trans ht₁_ioo.1.le,
        (hkm1_eq ▸ ht₁_ioo.2.le).trans (hτ_mem_Ioo k hk1 hkn).2.le⟩
    have ht₂_cc : t₂ ∈ Icc 0 tf :=
      ⟨(hτ_mem_Ioo k hk1 hkn).1.le.trans ht₂_ioo.1.le, ht₂_ioo.2.le.trans hτ_next_le⟩
    have hp2_t₁_ne : p t₁ 1 ≠ 0 := hp2_off (k - 1) (hkm1_lt.trans hkn) t₁ ht₁_ioo
    have hp2_t₂_ne : p t₂ 1 ≠ 0 := hp2_off k hkn t₂ ht₂_ioo
    have hsgn₁ : Real.sign (p t₁ 1) = σ * (-1 : ℝ) ^ (k - 1) := by
      have h1 := hext.control_eq_sign_mul_K ht₁_cc hp2_t₁_ne
      rw [hF_bang (k - 1) (hkm1_lt.trans hkn) t₁ ht₁_ioo] at h1
      exact mul_right_cancel₀ hext.K_pos.ne' h1.symm
    have hsgn₂ : Real.sign (p t₂ 1) = -(σ * (-1 : ℝ) ^ (k - 1)) := by
      have h2 := hext.control_eq_sign_mul_K ht₂_cc hp2_t₂_ne
      rw [hF_bang k hkn t₂ ht₂_ioo, show (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) by
        conv_lhs => rw [← hkm1_eq, pow_succ]; ring] at h2
      exact mul_right_cancel₀ hext.K_pos.ne' (h2.symm.trans (by ring))
    have hσ_sq : (σ * (-1 : ℝ) ^ (k - 1)) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul, neg_one_sq, one_pow, mul_one]
      rcases hσ with rfl | rfl <;> norm_num
    have hsgn_prod : Real.sign (p t₁ 1) * Real.sign (p t₂ 1) = -1 := by
      rw [hsgn₁, hsgn₂]; linarith [hσ_sq]
    have ht₁_lt_t₂ : t₁ < t₂ := (hkm1_eq ▸ ht₁_ioo.2).trans ht₂_ioo.1
    have hp2_cont : ContinuousOn (fun t ↦ p t 1) (uIcc t₁ t₂) := by
      rw [uIcc_of_le ht₁_lt_t₂.le]
      exact (ODE.proj1CLM.continuous.comp_continuousOn hext.cont_p).mono
        (Icc_subset_Icc ht₁_cc.1 ht₂_cc.2)
    have hzero_mem : (0 : ℝ) ∈ uIcc (p t₁ 1) (p t₂ 1) := by
      rcases lt_or_gt_of_ne hp2_t₁_ne with h1_neg | h1_pos
      · rcases lt_trichotomy (p t₂ 1) 0 with h2_neg | h2_eq | h2_pos
        · rw [Real.sign_of_neg h1_neg, Real.sign_of_neg h2_neg] at hsgn_prod; norm_num at hsgn_prod
        · exact absurd h2_eq hp2_t₂_ne
        · rw [uIcc_of_le (h1_neg.le.trans h2_pos.le)]; exact ⟨h1_neg.le, h2_pos.le⟩
      · rcases lt_trichotomy (p t₂ 1) 0 with h2_neg | h2_eq | h2_pos
        · rw [uIcc_of_ge (h2_neg.le.trans h1_pos.le)]; exact ⟨h2_neg.le, h1_pos.le⟩
        · exact absurd h2_eq hp2_t₂_ne
        · rw [Real.sign_of_pos h1_pos, Real.sign_of_pos h2_pos] at hsgn_prod; norm_num at hsgn_prod
    obtain ⟨s, hs_icc, hs_zero⟩ := intermediate_value_uIcc (f := fun t ↦ p t 1) hp2_cont hzero_mem
    rw [uIcc_of_le ht₁_lt_t₂.le] at hs_icc
    have hs_eq : s = τ k := by
      rcases lt_trichotomy s (τ k) with hlt | rfl | hgt
      · exact absurd hs_zero (hp2_off (k - 1) (hkm1_lt.trans hkn) s
          ⟨ht₁_ioo.1.trans_le hs_icc.1, hkm1_eq.symm ▸ hlt⟩)
      · rfl
      · exact absurd hs_zero (hp2_off k hkn s ⟨hgt, hs_icc.2.trans_lt ht₂_ioo.2⟩)
    have hp2_τk : p (τ k) 1 = 0 := hs_eq ▸ hs_zero
    exact ⟨hp2_τk,
      hcrit.snd_eq_zero_of_p2_eq_zero (Ioo_subset_Icc_self (hτ_mem_Ioo k hk1 hkn)) hp2_τk⟩
  have hiff : ∀ t ∈ Ioo 0 tf, x t 1 = 0 ↔ ∃ k ∈ Finset.Ico 1 n, τ k = t := by
    intro t ht
    refine ⟨fun hx2 ↦ ?_, fun ⟨k, hk, hkt⟩ ↦ hkt ▸ (hswitch k (Finset.mem_Ico.mp hk).1
      (Finset.mem_Ico.mp hk).2).2⟩
    refine (partition_Ioo_by_grid hτ0 n le_rfl t (hτn.symm ▸ ht)).resolve_right
      fun ⟨k, hk, ht_ioo⟩ ↦ hp2_off k hk t ht_ioo
        (hcrit.p2_eq_zero_of_snd_eq_zero (Ioo_subset_Icc_self ht) hx2
          (h_nondeg k hk t ht_ioo hx2))
  have hset : {t ∈ Ioo 0 tf | x t 1 = 0} = ((Finset.Ico 1 n).image τ : Set ℝ) := by
    ext t; simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_Ico]
    refine ⟨fun ⟨ht, hx2⟩ ↦ ?_, fun ⟨k, ⟨hk1, hkn⟩, hkt⟩ ↦
      hkt ▸ ⟨hτ_mem_Ioo k hk1 hkn, (hswitch k hk1 hkn).2⟩⟩
    obtain ⟨k, hk, rfl⟩ := (hiff t ht).mp hx2; rw [Finset.mem_Ico] at hk; exact ⟨k, hk, rfl⟩
  have hinj : Set.InjOn τ (Finset.Ico 1 n : Set ℕ) :=
    hτ_mono.injOn.mono fun k hk ↦ mem_Iic.mpr (Finset.mem_Ico.mp hk).2.le
  exact ⟨hswitch, hiff, hset, by rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]⟩

end IsCriticalTrajectory

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- The benchmark damping value `μ = 0.1` (`1 / 10`) used throughout the numerical analysis of
`arXiv:2507.19560v2` (`main.tex:212`) satisfies `ODE.IsLienard`. -/
theorem vanDerPol_paper_param_isLienard :
    ODE.IsLienard (1 / 10) ODE.vanDerPolDamping ODE.vanDerPolPotential :=
  ODE.isLienard_vanDerPol (by norm_num)

/-- Concrete 1-bang protocol witness (`K = 1`, `tf = 1`, `F ≡ +1`) establishing joint
non-vacuity of `IsBangBangProtocol` in the single-bang regime. -/
theorem isBangBangProtocol_one_witness : IsBangBangProtocol 1 1 1 (fun _ ↦ 1) := by
  let τ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  refine ⟨le_rfl, zero_lt_one, zero_lt_one, τ, 1, Or.inl rfl, rfl, rfl,
    fun i hi j hj hij ↦ ?_, fun k hk t _ ↦ ?_⟩
  · rw [mem_Iic] at hi hj; simp [τ, (by omega : i = 0), (by omega : j = 1)]
  · interval_cases k; norm_num

/-- Concrete 2-bang protocol witness (`K = 1`, `tf = 2`, switching at `τ₁ = 1` from `+1` to `-1`)
establishing joint non-vacuity of `IsBangBangProtocol` in the two-bang regime. -/
theorem isBangBangProtocol_two_witness :
    IsBangBangProtocol 2 1 2 (fun t ↦ if t < 1 then 1 else -1) := by
  let τ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 2
  refine ⟨by norm_num, by norm_num, zero_lt_one, τ, 1, Or.inl rfl, rfl, rfl,
    fun i hi j hj hij ↦ ?_, fun k hk t ht ↦ ?_⟩
  · rw [mem_Iic] at hi hj; interval_cases i <;> interval_cases j <;> simp [τ]
  · interval_cases k
    · simp only [τ, ↓reduceIte, zero_add, one_ne_zero] at ht
      simp only [ht.2, ↓reduceIte]; norm_num
    · simp only [τ] at ht; norm_num at ht
      simp only [not_lt.mpr ht.1.le, ↓reduceIte]; norm_num

end Papers.arxiv_2507_19560
