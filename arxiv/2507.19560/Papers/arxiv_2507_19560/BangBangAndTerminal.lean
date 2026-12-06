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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2507_19560.PontryaginModel

/-!
# Bang-Bang Optimal Control, Absence of Singular Arcs, and Terminal Costate Conditions

Formalizes Main Results 1 and 2 and their Appendix derivations from `arXiv:2507.19560v2`
(`main.tex:176-194` and `main.tex:302-341`, Eqs. `(10)–(16)`):

1. **Reflection symmetry and positive costate rescaling (`IsPMPExtremal.neg`,
   `IsPMPExtremal.smul_costate`)**: invariance of PMP extremals under `(x, p, F) ↦ (-x, -p, -F)`
   and under positive rescaling `(p, p₀) ↦ (c • p, c * p₀)` (`c > 0`).
2. **Main Result 1 — Bang-bang structure and Kelley condition (`Eqs. (10), (12)–(14)`)**:
   - `IsPMPExtremal.control_eq_K_of_p2_pos`, `IsPMPExtremal.control_eq_neg_K_of_p2_neg`,
     `IsPMPExtremal.control_eq_sign_mul_K`, `IsPMPExtremal.abs_control_eq_K_of_p2_ne_zero`:
     whenever `p₂(t) ≠ 0`, the optimal control attains the extreme bound
     `F(t) = sgn(p₂(t)) K`.
   - `IsPMPExtremal.no_singular_arc` and `IsPMPExtremal.dense_p2_ne_zero`: `p₂` cannot vanish
     identically on any nontrivial open subinterval of `[0, t_f]`, so `{t ∈ [0, t_f] | p₂(t) ≠ 0}`
     is dense in `[0, t_f]`.
3. **Main Result 2 — Terminal costate characterization (`Eqs. (11a)–(11b), (15)–(16)`)**:
   - `IsPMPExtremal.terminal_p2_mul_F_add_p0`: `p₂(t_f) F(t_f) + p₀ = 0`.
   - Non-extreme terminal points `(x₁(t_f), x₂(t_f)) ≠ (±x_lc^max, 0)`:
     `IsPMPExtremal.terminal_p2_ne_zero_of_ne_extremes`,
     `IsPMPExtremal.terminal_costate_of_ne_extremes`,
     `IsPMPExtremal.terminal_costate_normalized_of_ne_extremes`, and
     `IsPMPExtremal.exists_normalized_costate_of_ne_extremes` (`Eq. (11a)`).
   - Extreme terminal points `(x₁(t_f), x₂(t_f)) = (±x_lc^max, 0)`:
     `IsPMPExtremal.terminal_p2_and_p0_eq_zero_of_extreme`,
     `IsPMPExtremal.terminal_p1_sign_of_extreme`, and
     `IsPMPExtremal.exists_normalized_costate_of_extreme` (`Eq. (11b)`).

## Main declarations

* `Papers.arxiv_2507_19560.IsPMPExtremal.neg`
* `Papers.arxiv_2507_19560.IsPMPExtremal.smul_costate`
* `Papers.arxiv_2507_19560.IsPMPExtremal.control_eq_sign_mul_K`
* `Papers.arxiv_2507_19560.IsPMPExtremal.no_singular_arc`
* `Papers.arxiv_2507_19560.IsPMPExtremal.dense_p2_ne_zero`
* `Papers.arxiv_2507_19560.IsPMPExtremal.exists_normalized_costate_of_ne_extremes`
* `Papers.arxiv_2507_19560.IsPMPExtremal.exists_normalized_costate_of_extreme`

## Source correspondence

* `main.tex` (`arXiv:2507.19560v2`):
  Main Result 1 (`Eq. (10)`, Appendix Eqs. `(12)–(14)`) and Main Result 2
  (`Eqs. (11a)–(11b)`, Appendix Eqs. `(15a)–(16)`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_19560

private lemma pontryaginHamiltonian_smul_costate (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F c : ℝ) :
    pontryaginHamiltonian μ h V x (c • p) (c * p₀) F =
      c * pontryaginHamiltonian μ h V x p p₀ F := by
  simp only [pontryaginHamiltonian_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma costateField_smul (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    costateField μ h V x (c • p) = c • costateField μ h V x p := by
  rw [ODE.vec2_ext_iff]
  simp only [costateField_zero_coord, costateField_one_coord, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

private lemma nhdsWithin_Ioo_sdiff_singleton_neBot {a b : ℝ} (hab : a < b) :
    NeBot (𝓝[Ioo a b \ {b}] b) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ((b - a) / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le1 : δ ≤ (b - a) / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 2 := min_le_right _ _
  refine ⟨b - δ, ⟨⟨by linarith, by linarith⟩, by simp [hδ_pos.ne']⟩, ?_⟩
  rw [Real.dist_eq, sub_sub_cancel, abs_of_pos hδ_pos]
  linarith

namespace IsPMPExtremal

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
  {lc : LimitCycleDefiningFunction μ h V} {K tf : ℝ}
  {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → ℝ} {p₀ : ℝ}

/-! ### 1. Reflection Symmetry and Positive Costate Rescaling -/

/-- Reflection symmetry of PMP extremals under `(x, p, F) ↦ (-x, -p, -F)`. -/
theorem neg (ext : IsPMPExtremal μ h V lc K tf x p F p₀) :
    IsPMPExtremal μ h V lc K tf (fun t ↦ -x t) (fun t ↦ -p t) (fun t ↦ -F t) p₀ where
  tf_pos := ext.tf_pos
  K_pos := ext.K_pos
  control_meas := ext.control_meas.neg
  control_bound t ht := by
    rw [abs_neg]
    exact ext.control_bound t ht
  cont_x := ext.cont_x.neg
  cont_p := ext.cont_p.neg
  state_integral t ht := by
    have hneg_int :
        (∫ τ in (0 : ℝ)..t, ODE.drivenLienardField μ h V (-x τ, -F τ)) =
          -(∫ τ in (0 : ℝ)..t, ODE.drivenLienardField μ h V (x τ, F τ)) := by
      simp_rw [ODE.drivenLienardField_neg μ h V]
      exact intervalIntegral.integral_neg
    rw [hneg_int, ext.state_integral t ht, neg_add]
  costate_deriv t ht := by
    rw [costateField_neg_symmetry]
    exact (ext.costate_deriv t ht).neg
  p₀_nonpos := ext.p₀_nonpos
  nontrivial t ht :=
    (ext.nontrivial t ht).imp (fun hp hneg ↦ hp (neg_eq_zero.mp hneg)) id
  hamiltonian_max t ht u hu := by
    have hneg_u : -u ∈ Icc (-K) K := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have heq := pontryaginHamiltonian_neg_symmetry μ h V (x t) (p t) p₀ (-u)
    rw [neg_neg] at heq
    rw [heq]
    exact ext.hamiltonian_max t ht (-u) hneg_u
  hamiltonian_zero t ht := by
    rw [pontryaginHamiltonian_neg_symmetry]
    exact ext.hamiltonian_zero t ht
  terminal_on_lc :=
    (lc.memCycle_iff (-x tf)).mpr ((lc.even_χ (x tf)).trans
      ((lc.memCycle_iff (x tf)).mp ext.terminal_on_lc))
  transversality := by
    rw [ODE.lienardField_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact ext.transversality

/-- Positive rescaling invariance of PMP extremals under `(p, p₀) ↦ (c • p, c * p₀)` for `c > 0`. -/
theorem smul_costate (ext : IsPMPExtremal μ h V lc K tf x p F p₀) {c : ℝ} (hc : 0 < c) :
    IsPMPExtremal μ h V lc K tf x (fun t ↦ c • p t) F (c * p₀) where
  tf_pos := ext.tf_pos
  K_pos := ext.K_pos
  control_meas := ext.control_meas
  control_bound := ext.control_bound
  cont_x := ext.cont_x
  cont_p := ext.cont_p.const_smul c
  state_integral := ext.state_integral
  costate_deriv t ht := by
    rw [costateField_smul]
    exact (ext.costate_deriv t ht).const_smul c
  p₀_nonpos := mul_nonpos_of_nonneg_of_nonpos hc.le ext.p₀_nonpos
  nontrivial t ht :=
    (ext.nontrivial t ht).imp
      (fun hp hcp ↦ hp ((smul_eq_zero.mp hcp).resolve_left hc.ne'))
      (fun hp₀ hcp₀ ↦ hp₀ ((mul_eq_zero.mp hcp₀).resolve_left hc.ne'))
  hamiltonian_max t ht u hu := by
    rw [pontryaginHamiltonian_smul_costate]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (ext.hamiltonian_max t ht u hu)
  hamiltonian_zero t ht := by
    rw [pontryaginHamiltonian_smul_costate, ext.hamiltonian_zero t ht, mul_zero]
  terminal_on_lc := ext.terminal_on_lc
  transversality := by
    rw [real_inner_smul_left, ext.transversality, mul_zero]

/-! ### 2. Main Result 1: Bang-Bang Optimal Control and Kelley Condition -/

/-- Where `p₂(t) > 0`, Hamiltonian maximisation forces `F(t) = +K` (`Main Result 1`). -/
theorem control_eq_K_of_p2_pos (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    {t : ℝ} (ht : t ∈ Icc 0 tf) (hp2 : 0 < p t 1) : F t = K := by
  have hK_mem : K ∈ Icc (-K) K := ⟨by linarith [ext.K_pos], le_rfl⟩
  have hmax := ext.hamiltonian_max t ht K hK_mem
  have hzero := ext.hamiltonian_zero t ht
  rw [pontryaginHamiltonian_linear_in_F] at hmax hzero
  have hle : K ≤ F t := le_of_mul_le_mul_left (by linarith) hp2
  exact le_antisymm (abs_le.mp (ext.control_bound t ht)).2 hle

/-- Where `p₂(t) < 0`, Hamiltonian maximisation forces `F(t) = -K` (`Main Result 1`). -/
theorem control_eq_neg_K_of_p2_neg (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    {t : ℝ} (ht : t ∈ Icc 0 tf) (hp2 : p t 1 < 0) : F t = -K := by
  have hnegK_mem : -K ∈ Icc (-K) K := ⟨le_rfl, by linarith [ext.K_pos]⟩
  have hmax := ext.hamiltonian_max t ht (-K) hnegK_mem
  have hzero := ext.hamiltonian_zero t ht
  rw [pontryaginHamiltonian_linear_in_F] at hmax hzero
  have hge : F t ≤ -K := by nlinarith
  exact le_antisymm hge (abs_le.mp (ext.control_bound t ht)).1

/-- Bang-bang optimal control law `F(t) = sgn(p₂(t)) K` wherever `p₂(t) ≠ 0` (`Eq. (10)`). -/
theorem control_eq_sign_mul_K (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    {t : ℝ} (ht : t ∈ Icc 0 tf) (hp2 : p t 1 ≠ 0) : F t = Real.sign (p t 1) * K := by
  rcases lt_trichotomy (p t 1) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul]
    exact ext.control_eq_neg_K_of_p2_neg ht hneg
  · exact absurd hzero hp2
  · rw [Real.sign_of_pos hpos, one_mul]
    exact ext.control_eq_K_of_p2_pos ht hpos

/-- Wherever `p₂(t) ≠ 0`, the optimal control saturates the bound `|F(t)| = K`. -/
theorem abs_control_eq_K_of_p2_ne_zero (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    {t : ℝ} (ht : t ∈ Icc 0 tf) (hp2 : p t 1 ≠ 0) : |F t| = K := by
  rcases lt_or_gt_of_ne hp2 with hneg | hpos
  · rw [ext.control_eq_neg_K_of_p2_neg ht hneg, abs_neg, abs_of_pos ext.K_pos]
  · rw [ext.control_eq_K_of_p2_pos ht hpos, abs_of_pos ext.K_pos]

/-- **Kelley condition (`Eqs. (12)–(14)`)**: no singular arc can occur on any nontrivial open
subinterval `(t₁, t₂) ⊆ [0, t_f]`. -/
theorem no_singular_arc (ext : IsPMPExtremal μ h V lc K tf x p F p₀) :
    ¬ ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ Ioo t₁ t₂ ⊆ Icc 0 tf ∧ ∀ t ∈ Ioo t₁ t₂, p t 1 = 0 := by
  rintro ⟨t₁, t₂, ht12, hsub, hp2_zero⟩
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀_Ioo : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  have ht₀_Icc : t₀ ∈ Icc 0 tf := hsub ht₀_Ioo
  have hnhds : Ioo t₁ t₂ ∈ 𝓝[Icc 0 tf] t₀ :=
    nhdsWithin_le_nhds (Ioo_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
  have hd_zero : HasDerivWithinAt (fun t ↦ p t 1) 0 (Icc 0 tf) t₀ :=
    (hasDerivWithinAt_const t₀ (Icc 0 tf) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds hp2_zero) (hp2_zero t₀ ht₀_Ioo)
  have hd_ode : HasDerivWithinAt (fun t ↦ p t 1)
      (costateField μ h V (x t₀) (p t₀) 1) (Icc 0 tf) t₀ := by
    have hcd := ext.costate_deriv t₀ ht₀_Icc
    rw [← ODE.vec2_eta (costateField μ h V (x t₀) (p t₀))] at hcd
    exact (ODE.hasDerivWithinAt_iff_coord.mp hcd).2
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 tf) t₀ :=
    uniqueDiffOn_Icc ext.tf_pos t₀ ht₀_Icc
  have hcf_zero : costateField μ h V (x t₀) (p t₀) 1 = 0 :=
    (hd_ode.derivWithin huniq).symm.trans (hd_zero.derivWithin huniq)
  have hp2_t₀ : p t₀ 1 = 0 := hp2_zero t₀ ht₀_Ioo
  have hp1_t₀ : p t₀ 0 = 0 := by
    simp only [costateField_one_coord, hp2_t₀, mul_zero, add_zero, neg_eq_zero] at hcf_zero
    exact hcf_zero
  have hp_t₀ : p t₀ = 0 := ODE.vec2_ext_iff.mpr ⟨hp1_t₀, hp2_t₀⟩
  have hp₀_zero : p₀ = 0 := by
    have hz := ext.hamiltonian_zero t₀ ht₀_Icc
    simp only [pontryaginHamiltonian_apply, hp1_t₀, hp2_t₀, zero_mul, add_zero, zero_add] at hz
    exact hz
  rcases ext.nontrivial t₀ ht₀_Icc with hp_ne | hp₀_ne
  · exact hp_ne hp_t₀
  · exact hp₀_ne hp₀_zero

/-- The non-switching locus `{t ∈ [0, t_f] | p₂(t) ≠ 0}` is dense in `[0, t_f]`. -/
theorem dense_p2_ne_zero (ext : IsPMPExtremal μ h V lc K tf x p F p₀) :
    Icc 0 tf ⊆ closure {t ∈ Icc 0 tf | p t 1 ≠ 0} := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hnone
  push Not at hnone
  let t₁ : ℝ := max 0 (t - ε / 2)
  let t₂ : ℝ := min tf (t + ε / 2)
  have ht12 : t₁ < t₂ := by
    have h0tf : 0 < tf := ext.tf_pos
    have h0t : 0 < t + ε / 2 := by linarith [ht.1]
    have httf : t - ε / 2 < tf := by linarith [ht.2]
    have htt : t - ε / 2 < t + ε / 2 := by linarith
    exact max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨h0tf, h0t⟩, lt_min_iff.mpr ⟨httf, htt⟩⟩
  have hsub : Ioo t₁ t₂ ⊆ Icc 0 tf := fun s hs ↦
    ⟨(le_max_left 0 (t - ε / 2)).trans hs.1.le, hs.2.le.trans (min_le_left tf (t + ε / 2))⟩
  refine ext.no_singular_arc ⟨t₁, t₂, ht12, hsub, fun s hs ↦ ?_⟩
  have hs_lo : t - ε / 2 < s := (le_max_right 0 (t - ε / 2)).trans_lt hs.1
  have hs_hi : s < t + ε / 2 := hs.2.trans_le (min_le_right tf (t + ε / 2))
  have hdist : dist s t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  by_contra hp2
  exact not_lt_of_ge (hnone s ⟨hsub hs, hp2⟩) (dist_comm s t ▸ hdist)

/-! ### 3. Main Result 2: Terminal Costate Conditions -/

/-- Combining terminal Hamiltonian vanishing and transversality yields `p₂(t_f) F(t_f) + p₀ = 0`
(`Eq. (16)`). -/
theorem terminal_p2_mul_F_add_p0 (ext : IsPMPExtremal μ h V lc K tf x p F p₀) :
    p tf 1 * F tf + p₀ = 0 := by
  have htf : tf ∈ Icc 0 tf := ⟨ext.tf_pos.le, le_rfl⟩
  have h0 := ext.hamiltonian_zero tf htf
  have htrans := ext.transversality
  simp only [pontryaginHamiltonian_apply] at h0
  rw [ODE.inner_vec2] at htrans
  simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord] at htrans
  linarith

/-- **Main Result 2, Case (i) non-degeneracy**: when `x(t_f)` is not an extreme point
`(±x_lc^max, 0)` of the limit cycle, `p₂(t_f) ≠ 0`, `p₀ < 0`, and `F(t_f) ≠ 0`. -/
theorem terminal_p2_ne_zero_of_ne_extremes (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ne_r : x tf ≠ ODE.vec2 lc.xMax 0) (h_ne_l : x tf ≠ ODE.vec2 (-lc.xMax) 0) :
    p tf 1 ≠ 0 ∧ p₀ < 0 ∧ F tf ≠ 0 := by
  have hx2_ne : x tf 1 ≠ 0 :=
    lc.snd_ne_zero_of_memCycle_of_ne_extremes ext.terminal_on_lc h_ne_r h_ne_l
  have htf : tf ∈ Icc 0 tf := ⟨ext.tf_pos.le, le_rfl⟩
  have hp2_ne : p tf 1 ≠ 0 := by
    intro hp2
    have htrans := ext.transversality
    rw [ODE.inner_vec2] at htrans
    simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord, hp2, zero_mul,
      add_zero] at htrans
    have hp1 : p tf 0 = 0 := (mul_eq_zero.mp htrans).resolve_right hx2_ne
    have hp_zero : p tf = 0 := ODE.vec2_ext_iff.mpr ⟨hp1, hp2⟩
    have hp₀_zero : p₀ = 0 := by
      have hrel := ext.terminal_p2_mul_F_add_p0
      rw [hp2, zero_mul, zero_add] at hrel
      exact hrel
    rcases ext.nontrivial tf htf with hp_ne | hp₀_ne
    · exact hp_ne hp_zero
    · exact hp₀_ne hp₀_zero
  have hF_ne : F tf ≠ 0 := by
    have habs := ext.abs_control_eq_K_of_p2_ne_zero htf hp2_ne
    intro hF0
    rw [hF0, abs_zero] at habs
    linarith [ext.K_pos]
  have hp₀_ne : p₀ ≠ 0 := by
    intro hp₀0
    have hrel := ext.terminal_p2_mul_F_add_p0
    rw [hp₀0, add_zero] at hrel
    rcases mul_eq_zero.mp hrel with hp20 | hF0
    · exact hp2_ne hp20
    · exact hF_ne hF0
  exact ⟨hp2_ne, lt_of_le_of_ne ext.p₀_nonpos hp₀_ne, hF_ne⟩

/-- Unnormalized terminal costate formulas at a non-extreme limit-cycle point (`Eq. (11a)`). -/
theorem terminal_costate_of_ne_extremes (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ne_r : x tf ≠ ODE.vec2 lc.xMax 0) (h_ne_l : x tf ≠ ODE.vec2 (-lc.xMax) 0) :
    p tf 1 = -p₀ / F tf ∧
      p tf 0 = (-p₀) * (μ * h (x tf 0) * x tf 1 + deriv V (x tf 0)) / (F tf * x tf 1) := by
  obtain ⟨_, _, hF_ne⟩ := ext.terminal_p2_ne_zero_of_ne_extremes h_ne_r h_ne_l
  have hx2_ne : x tf 1 ≠ 0 :=
    lc.snd_ne_zero_of_memCycle_of_ne_extremes ext.terminal_on_lc h_ne_r h_ne_l
  have hp2_eq : p tf 1 = -p₀ / F tf :=
    eq_div_of_mul_eq hF_ne (by linarith [ext.terminal_p2_mul_F_add_p0])
  have htrans := ext.transversality
  rw [ODE.inner_vec2] at htrans
  simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord] at htrans
  have hp1_mul : p tf 0 * x tf 1 =
      ((-p₀) * (μ * h (x tf 0) * x tf 1 + deriv V (x tf 0))) / F tf := by
    rw [← div_mul_eq_mul_div, ← hp2_eq]
    linarith
  have hp1_eq : p tf 0 =
      (-p₀) * (μ * h (x tf 0) * x tf 1 + deriv V (x tf 0)) / (F tf * x tf 1) := by
    rw [← div_div]
    exact eq_div_of_mul_eq hx2_ne hp1_mul
  exact ⟨hp2_eq, hp1_eq⟩

/-- Normalized terminal costate formulas when `p₀ = -1` at a non-extreme limit-cycle point
(`Eq. (11a)`). -/
theorem terminal_costate_normalized_of_ne_extremes (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ne_r : x tf ≠ ODE.vec2 lc.xMax 0) (h_ne_l : x tf ≠ ODE.vec2 (-lc.xMax) 0)
    (hp₀ : p₀ = -1) :
    p tf 0 = (μ * h (x tf 0) * x tf 1 + deriv V (x tf 0)) / (F tf * x tf 1) ∧
      p tf 1 = 1 / F tf := by
  obtain ⟨hp2_eq, hp1_eq⟩ := ext.terminal_costate_of_ne_extremes h_ne_r h_ne_l
  rw [hp₀, neg_neg, one_mul] at hp1_eq
  rw [hp₀, neg_neg] at hp2_eq
  exact ⟨hp1_eq, hp2_eq⟩

/-- **Main Result 2, Case (i) (`Eq. (11a)`)**: existence of a normalized costate trajectory `p'`
with `p₀' = -1` realizing `Eq. (11a)` at any non-extreme limit-cycle point. -/
theorem exists_normalized_costate_of_ne_extremes (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ne_r : x tf ≠ ODE.vec2 lc.xMax 0) (h_ne_l : x tf ≠ ODE.vec2 (-lc.xMax) 0) :
    ∃ p' : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPMPExtremal μ h V lc K tf x p' F (-1) ∧
      p' tf 0 = (μ * h (x tf 0) * x tf 1 + deriv V (x tf 0)) / (F tf * x tf 1) ∧
      p' tf 1 = 1 / F tf := by
  obtain ⟨_, hp₀_neg, _⟩ := ext.terminal_p2_ne_zero_of_ne_extremes h_ne_r h_ne_l
  have hneg_pos : 0 < -p₀ := neg_pos.mpr hp₀_neg
  let c : ℝ := (-p₀)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hneg_pos
  have hcp₀ : c * p₀ = -1 := by
    dsimp only [c]
    rw [inv_neg, neg_mul, inv_mul_cancel₀ hp₀_neg.ne]
  have ext' : IsPMPExtremal μ h V lc K tf x (fun t ↦ c • p t) F (-1) := by
    rw [← hcp₀]
    exact ext.smul_costate hc_pos
  exact ⟨fun t ↦ c • p t, ext',
    ext'.terminal_costate_normalized_of_ne_extremes h_ne_r h_ne_l rfl⟩

/-- **Main Result 2, Case (ii) abnormal vanishing**: when `x(t_f) = (±x_lc^max, 0)`, both
`p₂(t_f) = 0` and `p₀ = 0`, while `p₁(t_f) ≠ 0`. -/
theorem terminal_p2_and_p0_eq_zero_of_extreme (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ext : x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0) :
    p tf 1 = 0 ∧ p₀ = 0 ∧ p tf 0 ≠ 0 := by
  have hx0_ne : x tf 0 ≠ 0 := by
    rcases h_ext with hr | hl
    · rw [hr, ODE.vec2_zero]
      exact lc.xMax_pos.ne'
    · rw [hl, ODE.vec2_zero]
      exact neg_ne_zero.mpr lc.xMax_pos.ne'
  have hx2_zero : x tf 1 = 0 := by
    rcases h_ext with hr | hl
    · rw [hr, ODE.vec2_one]
    · rw [hl, ODE.vec2_one]
  have hdV_ne : deriv V (x tf 0) ≠ 0 := (ODE.deriv_V_eq_zero_iff μ h V).not.mpr hx0_ne
  have htrans := ext.transversality
  rw [ODE.inner_vec2] at htrans
  simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord, hx2_zero, mul_zero,
    zero_sub, zero_add] at htrans
  have hp2_zero : p tf 1 = 0 := by
    rcases mul_eq_zero.mp htrans with hp2 | hneg_dV
    · exact hp2
    · exact absurd (neg_eq_zero.mp hneg_dV) hdV_ne
  have hp₀_zero : p₀ = 0 := by
    have hrel := ext.terminal_p2_mul_F_add_p0
    rw [hp2_zero, zero_mul, zero_add] at hrel
    exact hrel
  have hp1_ne : p tf 0 ≠ 0 := by
    intro hp1
    have hp_zero : p tf = 0 := ODE.vec2_ext_iff.mpr ⟨hp1, hp2_zero⟩
    rcases ext.nontrivial tf ⟨ext.tf_pos.le, le_rfl⟩ with hp_ne | hp₀_ne
    · exact hp_ne hp_zero
    · exact hp₀_ne hp₀_zero
  exact ⟨hp2_zero, hp₀_zero, hp1_ne⟩

/-- Sign of `p₁(t_f)` at an extreme terminal point `(±x_lc^max, 0)` determined by the final bang
`F(t) = F_f` on `(t_f - δ, t_f)` (`main.tex:341`, `Eq. (11b)`). -/
theorem terminal_p1_sign_of_extreme (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ext : x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0)
    {δ Ff : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ tf) (_hFf : Ff ≠ 0)
    (hF_const : ∀ t ∈ Ioo (tf - δ) tf, F t = Ff) :
    (0 < Ff → 0 < p tf 0) ∧ (Ff < 0 → p tf 0 < 0) := by
  obtain ⟨hp2_zero, _, hp1_ne⟩ := ext.terminal_p2_and_p0_eq_zero_of_extreme h_ext
  have htf_mem : tf ∈ Icc 0 tf := ⟨ext.tf_pos.le, le_rfl⟩
  have hsub_Ioo : Ioo (tf - δ) tf ⊆ Icc 0 tf := fun t ht ↦
    ⟨by linarith [ht.1], ht.2.le⟩
  have hd_p2 : HasDerivWithinAt (fun t ↦ p t 1) (-p tf 0) (Ioo (tf - δ) tf) tf := by
    have hcd := ext.costate_deriv tf htf_mem
    rw [← ODE.vec2_eta (costateField μ h V (x tf) (p tf))] at hcd
    have hd_all := (ODE.hasDerivWithinAt_iff_coord.mp hcd).2
    simp only [costateField_one_coord, hp2_zero, mul_zero, add_zero] at hd_all
    exact hd_all.mono hsub_Ioo
  have htnd : Tendsto (slope (fun t ↦ p t 1) tf) (𝓝[Ioo (tf - δ) tf \ {tf}] tf) (𝓝 (-p tf 0)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd_p2
  have : NeBot (𝓝[Ioo (tf - δ) tf \ {tf}] tf) :=
    nhdsWithin_Ioo_sdiff_singleton_neBot (by linarith)
  refine ⟨fun hFf_pos ↦ ?_, fun hFf_neg ↦ ?_⟩
  · have hslope_nonpos : ∀ᶠ t in 𝓝[Ioo (tf - δ) tf \ {tf}] tf,
        slope (fun t ↦ p t 1) tf t ≤ 0 := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
      have ht_Ioo : t ∈ Ioo (tf - δ) tf := ht.1
      have hp2_nonneg : 0 ≤ p t 1 := by
        by_contra hlt
        push Not at hlt
        have hF_eq := ext.control_eq_neg_K_of_p2_neg (hsub_Ioo ht_Ioo) hlt
        rw [hF_const t ht_Ioo] at hF_eq
        linarith [ext.K_pos]
      rw [slope_def_field, hp2_zero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hp2_nonneg (sub_nonpos.mpr ht_Ioo.2.le)
    have hnonpos : -p tf 0 ≤ 0 := le_of_tendsto htnd hslope_nonpos
    exact lt_of_le_of_ne (by linarith) hp1_ne.symm
  · have hslope_nonneg : ∀ᶠ t in 𝓝[Ioo (tf - δ) tf \ {tf}] tf,
        0 ≤ slope (fun t ↦ p t 1) tf t := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
      have ht_Ioo : t ∈ Ioo (tf - δ) tf := ht.1
      have hp2_nonpos : p t 1 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hF_eq := ext.control_eq_K_of_p2_pos (hsub_Ioo ht_Ioo) hgt
        rw [hF_const t ht_Ioo] at hF_eq
        linarith [ext.K_pos]
      rw [slope_def_field, hp2_zero, sub_zero]
      exact div_nonneg_of_nonpos hp2_nonpos (sub_nonpos.mpr ht_Ioo.2.le)
    have hnonneg : 0 ≤ -p tf 0 := ge_of_tendsto htnd hslope_nonneg
    exact lt_of_le_of_ne (by linarith) hp1_ne

/-- **Main Result 2, Case (ii) (`Eq. (11b)`)**: existence of a normalized abnormal costate
trajectory `p'` with `p₀' = 0` realizing `p₁'(t_f) = sgn(F_f)` and `p₂'(t_f) = 0` at an extreme
limit-cycle point `(±x_lc^max, 0)`. -/
theorem exists_normalized_costate_of_extreme (ext : IsPMPExtremal μ h V lc K tf x p F p₀)
    (h_ext : x tf = ODE.vec2 lc.xMax 0 ∨ x tf = ODE.vec2 (-lc.xMax) 0)
    {δ Ff : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ tf) (hFf : Ff ≠ 0)
    (hF_const : ∀ t ∈ Ioo (tf - δ) tf, F t = Ff) :
    ∃ p' : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPMPExtremal μ h V lc K tf x p' F 0 ∧
      p' tf 0 = Real.sign Ff ∧
      p' tf 1 = 0 := by
  obtain ⟨hp2_zero, hp₀_zero, hp1_ne⟩ := ext.terminal_p2_and_p0_eq_zero_of_extreme h_ext
  obtain ⟨h_pos_imp, h_neg_imp⟩ := ext.terminal_p1_sign_of_extreme h_ext hδ_pos hδ_le hFf hF_const
  let c : ℝ := |p tf 0|⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (abs_pos.mpr hp1_ne)
  have hcp₀ : c * p₀ = 0 := by rw [hp₀_zero, mul_zero]
  have ext' : IsPMPExtremal μ h V lc K tf x (fun t ↦ c • p t) F 0 := by
    rw [← hcp₀]
    exact ext.smul_costate hc_pos
  refine ⟨fun t ↦ c • p t, ext', ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, c]
    rcases lt_or_gt_of_ne hFf with hFf_neg | hFf_pos
    · have hp1_neg : p tf 0 < 0 := h_neg_imp hFf_neg
      rw [Real.sign_of_neg hFf_neg, abs_of_neg hp1_neg, inv_neg, neg_mul,
        inv_mul_cancel₀ hp1_ne]
    · have hp1_pos : 0 < p tf 0 := h_pos_imp hFf_pos
      rw [Real.sign_of_pos hFf_pos, abs_of_pos hp1_pos, inv_mul_cancel₀ hp1_ne]
  · simp only [PiLp.smul_apply, smul_eq_mul, hp2_zero, mul_zero]

end IsPMPExtremal

end Papers.arxiv_2507_19560
