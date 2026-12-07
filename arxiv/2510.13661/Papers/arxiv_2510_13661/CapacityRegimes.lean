module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.GeneralizedEigenproblem

import Mathlib.Topology.Order.Compact

/-!
# Exact 2-Variable LP Vertex Minimization and Capacity Regimes

Formalization of the exact 2-variable diagonal multiplier linear program, extreme-point attainment,
and the three-regime piecewise capacity characterization (rate-dominant, leakage-dominant, and
interior pairwise-intersection regimes) for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and
Hariprasad Manjunath, *Local Information-Theoretic Security via Euclidean Geometry*
(`arXiv:2510.13661v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.lpMinOpt`,
  `Papers.arxiv_2510_13661.lpRateCap`,
  `Papers.arxiv_2510_13661.lpLeakageCap`,
  `Papers.arxiv_2510_13661.lpInterVertices`,
  `Papers.arxiv_2510_13661.lpAllVertices`:
  exact 2-variable diagonal LP optimal value, axial regime capacities $C_R$ and $C_\Theta$,
  strictly positive interior intersection vertices $\mathcal{V}_{\mathrm{inter}}$, and full
  candidate vertex set.
- `Papers.arxiv_2510_13661.exists_lpMinOpt_attained_at_vertex`:
  attainment of the 2-variable LP infimum at a candidate vertex in `lpAllVertices`.
- `Papers.arxiv_2510_13661.lpMinOpt_eq_min_vertices`,
  `Papers.arxiv_2510_13661.lpMinOpt_eq_min_regimes`,
  `Papers.arxiv_2510_13661.lpMinOpt_eq_min_of_inter_empty`:
  repaired piecewise regime formulas expressing the dual LP value as the minimum over the
  rate-dominant, leakage-dominant, and interior regimes.

## Source correspondence

- Section V-D Theorem 10 (`thm_c_lic_regimes`, `eq:clic_max_over_regimes_v2`,
  `eq:c_inter_definition_v2`, `eq:valid_pair_conditions`) and Appendix G
  (`ath_SIC_EIT_v12.tex:869-899`, `1585-1652`).

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`):
because the Lagrangian dual minimizes $\rho R + \nu \Theta$ over feasible multipliers
$(\rho, \nu)$, the optimal dual LP value in Section V-D Theorem 10 is the **minimum** (not
maximum) over feasible candidate vertices $\{C_R, C_\Theta, C_{\mathrm{inter}}\}$, without needing
an external cap $C_{\max}$.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2510_13661

/-! ### Exact 2-Variable LP Minimization and Operational Regimes -/

section ExactLPMinimization

/-- Optimal value $\inf \{ \rho R + \nu \Theta \mid (\rho, \nu) \text{ feasible} \}$ of the
2-variable diagonal multiplier LP. -/
def lpMinOpt {ι : Type*} (a b : ι → ℝ) (R Θ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν ∧ v = ρ * R + ν * Θ}

/-- Definitional unfolding of `lpMinOpt`. -/
theorem lpMinOpt_def {ι : Type*} (a b : ι → ℝ) (R Θ : ℝ) :
    lpMinOpt a b R Θ =
      sInf {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν ∧ v = ρ * R + ν * Θ} := by rfl

/-- Rate-dominant candidate capacity $C_R = (\max_j b_j) R$. -/
def lpRateCap {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℝ) (R : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty b) * R

/-- Definitional unfolding of `lpRateCap`. -/
theorem lpRateCap_def {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℝ) (R : ℝ) :
    lpRateCap b R = (Finset.univ.sup' Finset.univ_nonempty b) * R := by rfl

/-- Leakage-dominant candidate capacity $C_\Theta = (\max_j b_j / a_j) \Theta$. -/
def lpLeakageCap {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (Θ : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j)) * Θ

/-- Definitional unfolding of `lpLeakageCap`. -/
theorem lpLeakageCap_def {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (Θ : ℝ) :
    lpLeakageCap a b Θ =
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j)) * Θ := by rfl

/-- Set $\mathcal{V}_{\mathrm{inter}}$ of all strictly positive interior feasible vertices formed
by the intersection of two non-parallel active eigenmode constraint lines. -/
def lpInterVertices {ι : Type*} (a b : ι → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ j k : ι, a j ≠ a k ∧ p.2 = (b j - b k) / (a j - a k) ∧ p.1 = b j - p.2 * a j ∧
    0 < p.1 ∧ 0 < p.2 ∧ IsDiagLPFeasible a b p.1 p.2}

/-- Definitional unfolding of `lpInterVertices`. -/
theorem lpInterVertices_def {ι : Type*} (a b : ι → ℝ) :
    lpInterVertices a b =
      {p | ∃ j k : ι, a j ≠ a k ∧ p.2 = (b j - b k) / (a j - a k) ∧ p.1 = b j - p.2 * a j ∧
        0 < p.1 ∧ 0 < p.2 ∧ IsDiagLPFeasible a b p.1 p.2} := by rfl

/-- Membership characterization for `lpInterVertices`. -/
theorem mem_lpInterVertices_iff {ι : Type*} (a b : ι → ℝ) (p : ℝ × ℝ) :
    p ∈ lpInterVertices a b ↔
      ∃ j k : ι, a j ≠ a k ∧ p.2 = (b j - b k) / (a j - a k) ∧ p.1 = b j - p.2 * a j ∧
        0 < p.1 ∧ 0 < p.2 ∧ IsDiagLPFeasible a b p.1 p.2 := by rfl

/-- Set of all candidate LP vertices: the rate-axis vertex, the leakage-axis vertex, and all
feasible interior pairwise-intersection vertices. -/
def lpAllVertices {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) : Set (ℝ × ℝ) :=
  {(Finset.univ.sup' Finset.univ_nonempty b, 0),
    (0, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j))} ∪ lpInterVertices a b

/-- Definitional unfolding of `lpAllVertices`. -/
theorem lpAllVertices_def {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) :
    lpAllVertices a b =
      {(Finset.univ.sup' Finset.univ_nonempty b, 0),
        (0, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j))} ∪
      lpInterVertices a b := by rfl

/-- Membership characterization for `lpAllVertices`. -/
theorem mem_lpAllVertices_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (p : ℝ × ℝ) :
    p ∈ lpAllVertices a b ↔
      p = (Finset.univ.sup' Finset.univ_nonempty b, 0) ∨
      p = (0, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j)) ∨
      p ∈ lpInterVertices a b := by
  simp only [lpAllVertices_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma isDiagLPFeasible_of_mem_lpAllVertices {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j) {p : ℝ × ℝ}
    (hp : p ∈ lpAllVertices a b) : IsDiagLPFeasible a b p.1 p.2 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rcases (mem_lpAllVertices_iff a b p).mp hp with rfl | rfl | hpI
  · refine ⟨(hb j₀).trans (Finset.le_sup' b (Finset.mem_univ j₀)), le_rfl, fun j ↦ ?_⟩
    simpa only [zero_mul, add_zero] using Finset.le_sup' b (Finset.mem_univ j)
  · refine ⟨le_rfl,
      (div_nonneg (hb j₀) (ha j₀).le).trans
        (Finset.le_sup' (fun j ↦ b j / a j) (Finset.mem_univ j₀)),
      fun j ↦ ?_⟩
    rw [zero_add]
    exact (div_le_iff₀ (ha j)).mp (Finset.le_sup' (fun j ↦ b j / a j) (Finset.mem_univ j))
  · exact ((mem_lpInterVertices_iff a b p).mp hpI).choose_spec.choose_spec.2.2.2.2.2

private lemma mem_lpInterVertices_of_two_active {ι : Type*} {a b : ι → ℝ} {ρ ν : ℝ}
    (hfeas : IsDiagLPFeasible a b ρ ν) (hρ : 0 < ρ) (hν : 0 < ν) {j k : ι} (hne : a j ≠ a k)
    (hj : ρ + ν * a j = b j) (hk : ρ + ν * a k = b k) : (ρ, ν) ∈ lpInterVertices a b := by
  rw [mem_lpInterVertices_iff]
  have hdiff : a j - a k ≠ 0 := sub_ne_zero.mpr hne
  have hν_eq : ν = (b j - b k) / (a j - a k) := by
    rw [eq_div_iff hdiff]
    linarith
  have hρ_eq : ρ = b j - ν * a j := by linarith
  exact ⟨j, k, hne, hν_eq, hρ_eq, hρ, hν, hfeas⟩

/-- Vertex attainment for the exact 2-variable diagonal LP: under `a > 0`, `b ≥ 0`, `R > 0`, and
`Θ > 0`, `lpMinOpt a b R Θ` is attained at some vertex in `lpAllVertices a b`. -/
theorem exists_lpMinOpt_attained_at_vertex {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} {R Θ : ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j)
    (hR : 0 < R) (hΘ : 0 < Θ) :
    ∃ p ∈ lpAllVertices a b, p.1 * R + p.2 * Θ = lpMinOpt a b R Θ := by
  classical
  set bMax := Finset.univ.sup' Finset.univ_nonempty b with hbMax_def
  set rMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ b j / a j) with hrMax_def
  have hrate_mem : (bMax, 0) ∈ lpAllVertices a b :=
    (mem_lpAllVertices_iff a b _).mpr (Or.inl rfl)
  have hleak_mem : (0, rMax) ∈ lpAllVertices a b :=
    (mem_lpAllVertices_iff a b _).mpr (Or.inr (Or.inl rfl))
  have hrate_feas : IsDiagLPFeasible a b bMax 0 :=
    isDiagLPFeasible_of_mem_lpAllVertices ha hb hrate_mem
  have hleak_feas : IsDiagLPFeasible a b 0 rMax :=
    isDiagLPFeasible_of_mem_lpAllVertices ha hb hleak_mem
  let obj : ℝ × ℝ → ℝ := fun p ↦ p.1 * R + p.2 * Θ
  let K : Set (ℝ × ℝ) := {p | IsDiagLPFeasible a b p.1 p.2 ∧ obj p ≤ lpRateCap b R}
  have hrate_K : (bMax, 0) ∈ K := ⟨hrate_feas, by simp [obj, lpRateCap_def, hbMax_def]⟩
  have hK_ne : K.Nonempty := ⟨(bMax, 0), hrate_K⟩
  have hK_sub : K ⊆ Icc 0 (lpRateCap b R / R) ×ˢ Icc 0 (lpRateCap b R / Θ) := by
    rintro ⟨ρ, ν⟩ ⟨⟨hρ, hν, _⟩, hobj⟩
    simp only [obj] at hobj
    refine ⟨⟨hρ, (le_div_iff₀ hR).mpr ?_⟩, ⟨hν, (le_div_iff₀ hΘ).mpr ?_⟩⟩
    · nlinarith
    · nlinarith
  have hK_closed : IsClosed K := by
    have hEq : K = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩
        (⋂ j : ι, {p : ℝ × ℝ | b j ≤ p.1 + p.2 * a j}) ∩
        {p : ℝ × ℝ | obj p ≤ lpRateCap b R} := by
      ext ⟨ρ, ν⟩
      simp only [K, isDiagLPFeasible_iff, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
      tauto
    rw [hEq]
    refine (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const
        (continuous_fst.add (continuous_snd.mul continuous_const)))).inter
      (isClosed_le ((continuous_fst.mul continuous_const).add
        (continuous_snd.mul continuous_const)) continuous_const)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hobj_cont : Continuous obj :=
    (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  obtain ⟨⟨ρS, νS⟩, ⟨hfeasS, _⟩, hminS⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
  have hS_le : obj (ρS, νS) ≤ lpRateCap b R :=
    (hminS hrate_K).trans_eq (by simp [obj, lpRateCap_def, hbMax_def])
  have hopt_le : ∀ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν → obj (ρS, νS) ≤ obj (ρ, ν) := by
    intro ρ ν hfeas
    by_cases hle : obj (ρ, ν) ≤ lpRateCap b R
    · exact hminS ⟨hfeas, hle⟩
    · linarith
  have hopt_eq : obj (ρS, νS) = lpMinOpt a b R Θ := by
    rw [lpMinOpt_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨obj (ρS, νS), ρS, νS, hfeasS, rfl⟩ ?_
      rintro _ ⟨ρ, ν, hfeas, rfl⟩
      exact hopt_le ρ ν hfeas
    · refine csInf_le ⟨0, ?_⟩ ⟨ρS, νS, hfeasS, rfl⟩
      rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
      exact add_nonneg (mul_nonneg hρ hR.le) (mul_nonneg hν hΘ.le)
  have h_axis_rho0 : ∀ ν : ℝ, IsDiagLPFeasible a b 0 ν → obj (0, ν) = lpMinOpt a b R Θ →
      ∃ p ∈ lpAllVertices a b, p.1 * R + p.2 * Θ = lpMinOpt a b R Θ := by
    intro ν hfeas hval
    have hle : rMax ≤ ν := Finset.sup'_le _ _ fun j _ ↦ by
      have hj := hfeas.2.2 j
      rw [zero_add] at hj
      exact (div_le_iff₀ (ha j)).mpr hj
    have hge : obj (ρS, νS) ≤ obj (0, rMax) := hopt_le 0 rMax hleak_feas
    have h1 : obj (0, rMax) ≤ obj (0, ν) := by simp only [obj]; nlinarith
    exact ⟨(0, rMax), hleak_mem, by simp only [obj] at hge h1 hval hopt_eq; linarith⟩
  have h_axis_nu0 : ∀ ρ : ℝ, IsDiagLPFeasible a b ρ 0 → obj (ρ, 0) = lpMinOpt a b R Θ →
      ∃ p ∈ lpAllVertices a b, p.1 * R + p.2 * Θ = lpMinOpt a b R Θ := by
    intro ρ hfeas hval
    have hle : bMax ≤ ρ := Finset.sup'_le _ _ fun j _ ↦ by
      simpa using hfeas.2.2 j
    have hge : obj (ρS, νS) ≤ obj (bMax, 0) := hopt_le bMax 0 hrate_feas
    have h1 : obj (bMax, 0) ≤ obj (ρ, 0) := by simp only [obj]; nlinarith
    exact ⟨(bMax, 0), hrate_mem, by simp only [obj] at hge h1 hval hopt_eq; linarith⟩
  by_cases hρ0 : ρS = 0
  · subst hρ0; exact h_axis_rho0 νS hfeasS hopt_eq
  by_cases hν0 : νS = 0
  · subst hν0; exact h_axis_nu0 ρS hfeasS hopt_eq
  have hρ_pos : 0 < ρS := lt_of_le_of_ne hfeasS.1 (Ne.symm hρ0)
  have hν_pos : 0 < νS := lt_of_le_of_ne hfeasS.2.1 (Ne.symm hν0)
  let s : ι → ℝ := fun j ↦ ρS + νS * a j - b j
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ sub_nonneg.mpr (hfeasS.2.2 j)
  let A : Finset ι := Finset.univ.filter fun j ↦ s j = 0
  by_cases hA_emp : A = ∅
  · have hs_pos : ∀ j, 0 < s j := fun j ↦ by
      have hnot : j ∉ A := by simp [hA_emp]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact lt_of_le_of_ne (hs_nn j) (Ne.symm hnot)
    set δ := min ρS (Finset.univ.inf' Finset.univ_nonempty s)
    have hδ_pos : 0 < δ := lt_min hρ_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hs_pos j)
    have hfeas' : IsDiagLPFeasible a b (ρS - δ) νS := by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), hν_pos.le, fun j ↦ ?_⟩
      have hδj : δ ≤ s j := (min_le_right _ _).trans (Finset.inf'_le s (Finset.mem_univ j))
      simp only [s] at hδj
      linarith
    have hless := hopt_le (ρS - δ) νS hfeas'
    simp only [obj] at hless
    nlinarith
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_emp
  by_cases htwo : ∃ j ∈ A, ∃ k ∈ A, a j ≠ a k
  · obtain ⟨j, hjA, k, hkA, hne⟩ := htwo
    have hj : ρS + νS * a j = b j := sub_eq_zero.mp (Finset.mem_filter.mp hjA).2
    have hk : ρS + νS * a k = b k := sub_eq_zero.mp (Finset.mem_filter.mp hkA).2
    have hmem : (ρS, νS) ∈ lpInterVertices a b :=
      mem_lpInterVertices_of_two_active hfeasS hρ_pos hν_pos hne hj hk
    exact ⟨(ρS, νS), (mem_lpAllVertices_iff a b _).mpr (Or.inr (Or.inr hmem)), hopt_eq⟩
  obtain ⟨j₀, hj₀A⟩ := hA_ne
  set a₀ := a j₀
  have ha₀ : 0 < a₀ := ha j₀
  have hall_eq : ∀ j ∈ A, a j = a₀ := fun j hj ↦ by
    by_contra hne
    exact htwo ⟨j, hj, j₀, hj₀A, hne⟩
  have hs_pos_of_notMem : ∀ j, j ∉ A → 0 < s j := fun j hj ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact lt_of_le_of_ne (hs_nn j) (Ne.symm hj)
  by_cases hslope : Θ - a₀ * R ≠ 0
  · let g : ι → ℝ := fun j ↦ if j ∈ A then 1 else s j / (|a j - a₀| + 1)
    have hg_pos : ∀ j, 0 < g j := fun j ↦ by
      by_cases hj : j ∈ A
      · simp [g, hj]
      · simp only [g, hj, ↓reduceIte]
        exact div_pos (hs_pos_of_notMem j hj) (by positivity)
    set M_step := min (ρS / a₀) (min νS (Finset.univ.inf' Finset.univ_nonempty g)) with hM_def
    have hM_pos : 0 < M_step :=
      lt_min (div_pos hρ_pos ha₀) (lt_min hν_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hg_pos j))
    set ε := M_step / 2 with hε_def
    have hε_pos : 0 < ε := half_pos hM_pos
    have hε_le_M : ε ≤ M_step := half_le_self hM_pos.le
    have hline_feas : ∀ t : ℝ, |t| ≤ ε → IsDiagLPFeasible a b (ρS - t * a₀) (νS + t) := by
      intro t ht
      have ht_M : |t| ≤ M_step := ht.trans hε_le_M
      have ht_rho : |t| ≤ ρS / a₀ := ht_M.trans (min_le_left _ _)
      have ht_nu : |t| ≤ νS := ht_M.trans ((min_le_right _ _).trans (min_le_left _ _))
      refine ⟨?_, ?_, fun j ↦ ?_⟩
      · have : t * a₀ ≤ ρS := (le_div_iff₀ ha₀).mp ((le_abs_self t).trans ht_rho)
        linarith
      · linarith [neg_abs_le t]
      · have hexp : (ρS - t * a₀) + (νS + t) * a j - b j = s j + t * (a j - a₀) := by
          simp only [s]; ring
        suffices h : 0 ≤ s j + t * (a j - a₀) by linarith
        by_cases hj : j ∈ A
        · rw [(Finset.mem_filter.mp hj).2, hall_eq j hj]; ring_nf; exact le_rfl
        · have ht_g : |t| ≤ s j / (|a j - a₀| + 1) := by
            have hle1 : M_step ≤ g j := (min_le_right _ _).trans
              ((min_le_right _ _).trans (Finset.inf'_le g (Finset.mem_univ j)))
            simpa [g, hj] using ht_M.trans hle1
          have hden : 0 < |a j - a₀| + 1 := by positivity
          have habs : |t * (a j - a₀)| ≤ s j := by
            rw [abs_mul]
            calc |t| * |a j - a₀| ≤ |t| * (|a j - a₀| + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
              _ ≤ s j := (le_div_iff₀ hden).mp ht_g
          linarith [neg_abs_le (t * (a j - a₀))]
    let t : ℝ := if Θ - a₀ * R < 0 then ε else -ε
    have ht_abs : |t| ≤ ε := by
      by_cases hlt : Θ - a₀ * R < 0 <;> simp [t, hlt, abs_of_pos hε_pos]
    have hobj_lt : obj (ρS - t * a₀, νS + t) < obj (ρS, νS) := by
      have hdiff : obj (ρS - t * a₀, νS + t) - obj (ρS, νS) = t * (Θ - a₀ * R) := by
        simp only [obj]; ring
      have hneg : t * (Θ - a₀ * R) < 0 := by
        by_cases hlt : Θ - a₀ * R < 0
        · simp only [t, hlt, ↓reduceIte]
          exact mul_neg_of_pos_of_neg hε_pos hlt
        · simp only [t, hlt, ↓reduceIte]
          have hgt : 0 < Θ - a₀ * R := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hslope)
          nlinarith
      linarith
    linarith [hopt_le (ρS - t * a₀) (νS + t) (hline_feas t ht_abs)]
  · push Not at hslope
    have hobj_const : ∀ t : ℝ, obj (ρS - t * a₀, νS + t) = lpMinOpt a b R Θ := fun t ↦ by
      rw [← hopt_eq]
      simp only [obj]
      calc (ρS - t * a₀) * R + (νS + t) * Θ
          = ρS * R + νS * Θ + t * (Θ - a₀ * R) := by ring
        _ = ρS * R + νS * Θ := by rw [hslope, mul_zero, add_zero]
    let B : Finset ι := Finset.univ.filter fun m ↦ a m < a₀
    have hB_notA : ∀ m ∈ B, m ∉ A := fun m hmB hmA ↦
      lt_irrefl a₀ (hall_eq m hmA ▸ (Finset.mem_filter.mp hmB).2)
    have hB_pos : ∀ m ∈ B, 0 < s m / (a₀ - a m) := fun m hmB ↦
      div_pos (hs_pos_of_notMem m (hB_notA m hmB)) (sub_pos.mpr (Finset.mem_filter.mp hmB).2)
    by_cases hB_emp : B = ∅
    · set tS := ρS / a₀
      have htS_pos : 0 < tS := div_pos hρ_pos ha₀
      have hfeas_end : IsDiagLPFeasible a b 0 (νS + tS) := by
        refine ⟨le_rfl, by linarith, fun m ↦ ?_⟩
        have hm_ge : a₀ ≤ a m := by
          by_contra hlt
          push Not at hlt
          have : m ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
          simp [hB_emp] at this
        have hzero : ρS - tS * a₀ = 0 := by
          simp only [tS, div_mul_cancel₀ _ ha₀.ne', sub_self]
        have hexp : 0 + (νS + tS) * a m - b m = s m + tS * (a m - a₀) := by
          have : (ρS - tS * a₀) + (νS + tS) * a m - b m = s m + tS * (a m - a₀) := by
            simp only [s]; ring
          rwa [hzero] at this
        have hnn : 0 ≤ s m + tS * (a m - a₀) :=
          add_nonneg (hs_nn m) (mul_nonneg htS_pos.le (sub_nonneg.mpr hm_ge))
        linarith
      have hobj_end : obj (0, νS + tS) = lpMinOpt a b R Θ := by
        have hzero : ρS - tS * a₀ = 0 := by simp only [tS, div_mul_cancel₀ _ ha₀.ne', sub_self]
        simpa [hzero] using hobj_const tS
      exact h_axis_rho0 (νS + tS) hfeas_end hobj_end
    · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_emp
      set tB := B.inf' hB_ne fun m ↦ s m / (a₀ - a m) with htB_def
      have htB_pos : 0 < tB := (Finset.lt_inf'_iff _).mpr hB_pos
      set tS := min (ρS / a₀) tB
      have htS_pos : 0 < tS := lt_min (div_pos hρ_pos ha₀) htB_pos
      have hfeas_tS : IsDiagLPFeasible a b (ρS - tS * a₀) (νS + tS) := by
        refine ⟨?_, by linarith, fun m ↦ ?_⟩
        · have : tS * a₀ ≤ ρS := (le_div_iff₀ ha₀).mp (min_le_left _ _)
          linarith
        · have hexp : (ρS - tS * a₀) + (νS + tS) * a m - b m = s m + tS * (a m - a₀) := by
            simp only [s]; ring
          suffices h : 0 ≤ s m + tS * (a m - a₀) by linarith
          by_cases hmB : m ∈ B
          · have hlt : a m < a₀ := (Finset.mem_filter.mp hmB).2
            have hle : tS ≤ s m / (a₀ - a m) :=
              (min_le_right _ _).trans (Finset.inf'_le _ hmB)
            have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hle
            linarith
          · have hge : a₀ ≤ a m := by
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmB
              exact hmB
            exact add_nonneg (hs_nn m) (mul_nonneg htS_pos.le (sub_nonneg.mpr hge))
      by_cases hhit : ρS / a₀ ≤ tB
      · have htS_eq : tS = ρS / a₀ := min_eq_left hhit
        have hzero : ρS - tS * a₀ = 0 := by
          rw [htS_eq, div_mul_cancel₀ _ ha₀.ne', sub_self]
        have hfeas0 : IsDiagLPFeasible a b 0 (νS + tS) := by rwa [hzero] at hfeas_tS
        have hobj0 : obj (0, νS + tS) = lpMinOpt a b R Θ := by
          simpa [hzero] using hobj_const tS
        exact h_axis_rho0 (νS + tS) hfeas0 hobj0
      · have hlt_tB : tB < ρS / a₀ := not_le.mp hhit
        have htS_eq : tS = tB := min_eq_right hlt_tB.le
        obtain ⟨mS, hmSB, hmS_eq⟩ := Finset.exists_mem_eq_inf' hB_ne fun m ↦ s m / (a₀ - a m)
        have htB_eq : tB = s mS / (a₀ - a mS) := htB_def.trans hmS_eq
        have hρ'_pos : 0 < ρS - tS * a₀ := by
          have : tS * a₀ < ρS := (lt_div_iff₀ ha₀).mp (htS_eq ▸ hlt_tB)
          linarith
        have hν'_pos : 0 < νS + tS := by linarith
        have hj₀_act : (ρS - tS * a₀) + (νS + tS) * a j₀ = b j₀ := by
          have h0 : s j₀ = 0 := (Finset.mem_filter.mp hj₀A).2
          simp only [s] at h0
          change (ρS - tS * a₀) + (νS + tS) * a₀ = b j₀
          linarith
        have hmS_lt : a mS < a₀ := (Finset.mem_filter.mp hmSB).2
        have hmS_act : (ρS - tS * a₀) + (νS + tS) * a mS = b mS := by
          have hsub : 0 < a₀ - a mS := sub_pos.mpr hmS_lt
          have hmul : tS * (a₀ - a mS) = s mS := by
            rw [htS_eq, htB_eq, div_mul_cancel₀ _ hsub.ne']
          simp only [s] at hmul
          linarith
        have hmem : (ρS - tS * a₀, νS + tS) ∈ lpInterVertices a b :=
          mem_lpInterVertices_of_two_active hfeas_tS hρ'_pos hν'_pos
            (ne_of_gt hmS_lt) hj₀_act hmS_act
        exact ⟨(ρS - tS * a₀, νS + tS),
          (mem_lpAllVertices_iff a b _).mpr (Or.inr (Or.inr hmem)), hobj_const tS⟩

/-- Vertex-set characterization of the 2-variable diagonal LP: `lpMinOpt a b R Θ` equals the
infimum of `ρ * R + ν * Θ` over `lpAllVertices a b`. -/
theorem lpMinOpt_eq_min_vertices {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} {R Θ : ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j)
    (hR : 0 < R) (hΘ : 0 < Θ) :
    lpMinOpt a b R Θ = sInf ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpAllVertices a b) := by
  obtain ⟨pS, hpS_mem, hpS_eq⟩ := exists_lpMinOpt_attained_at_vertex ha hb hR hΘ
  have hV_bdd : BddBelow ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpAllVertices a b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb hp
    exact add_nonneg (mul_nonneg hf.1 hR.le) (mul_nonneg hf.2.1 hΘ.le)
  have hF_bdd : BddBelow {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν ∧ v = ρ * R + ν * Θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, hf, rfl⟩
    exact add_nonneg (mul_nonneg hf.1 hR.le) (mul_nonneg hf.2.1 hΘ.le)
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨pS, hpS_mem, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [lpMinOpt_def]
    exact csInf_le hF_bdd ⟨p.1, p.2, isDiagLPFeasible_of_mem_lpAllVertices ha hb hp, rfl⟩
  · rw [← hpS_eq]
    exact csInf_le hV_bdd ⟨pS, hpS_mem, rfl⟩

/-- Piecewise regime characterization of `lpMinOpt` when feasible interior vertices exist:
`lpMinOpt` equals the minimum over the rate-dominant, leakage-dominant, and interior regimes. -/
theorem lpMinOpt_eq_min_regimes {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} {R Θ : ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j)
    (hR : 0 < R) (hΘ : 0 < Θ) (hinter : (lpInterVertices a b).Nonempty) :
    lpMinOpt a b R Θ =
      min (min (lpRateCap b R) (lpLeakageCap a b Θ))
        (sInf ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpInterVertices a b)) := by
  obtain ⟨pS, hpS_mem, hpS_eq⟩ := exists_lpMinOpt_attained_at_vertex ha hb hR hΘ
  have hF_bdd : BddBelow {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν ∧ v = ρ * R + ν * Θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, hf, rfl⟩
    exact add_nonneg (mul_nonneg hf.1 hR.le) (mul_nonneg hf.2.1 hΘ.le)
  have hI_bdd : BddBelow ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpInterVertices a b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b p).mpr (Or.inr (Or.inr hp)))
    exact add_nonneg (mul_nonneg hf.1 hR.le) (mul_nonneg hf.2.1 hΘ.le)
  have hle_R : lpMinOpt a b R Θ ≤ lpRateCap b R := by
    rw [lpMinOpt_def, lpRateCap_def]
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b _).mpr (Or.inl rfl))
    exact (csInf_le hF_bdd ⟨_, 0, hf, rfl⟩).trans (by simp)
  have hle_Θ : lpMinOpt a b R Θ ≤ lpLeakageCap a b Θ := by
    rw [lpMinOpt_def, lpLeakageCap_def]
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b _).mpr (Or.inr (Or.inl rfl)))
    exact (csInf_le hF_bdd ⟨0, _, hf, rfl⟩).trans (by simp)
  have hle_I : lpMinOpt a b R Θ ≤
      sInf ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpInterVertices a b) := by
    refine le_csInf (hinter.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [lpMinOpt_def]
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b p).mpr (Or.inr (Or.inr hp)))
    exact csInf_le hF_bdd ⟨p.1, p.2, hf, rfl⟩
  refine le_antisymm (le_min (le_min hle_R hle_Θ) hle_I) ?_
  rw [← hpS_eq]
  rcases (mem_lpAllVertices_iff a b pS).mp hpS_mem with rfl | rfl | hpI
  · simp only [zero_mul, add_zero, ← lpRateCap_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · simp only [zero_mul, zero_add, ← lpLeakageCap_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (csInf_le hI_bdd ⟨pS, hpI, rfl⟩)

/-- Piecewise regime characterization of `lpMinOpt` when no feasible interior vertices exist:
`lpMinOpt` equals `min (lpRateCap b R) (lpLeakageCap a b Θ)`. -/
theorem lpMinOpt_eq_min_of_inter_empty {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} {R Θ : ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j)
    (hR : 0 < R) (hΘ : 0 < Θ) (hemp : lpInterVertices a b = ∅) :
    lpMinOpt a b R Θ = min (lpRateCap b R) (lpLeakageCap a b Θ) := by
  obtain ⟨pS, hpS_mem, hpS_eq⟩ := exists_lpMinOpt_attained_at_vertex ha hb hR hΘ
  have hF_bdd : BddBelow {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible a b ρ ν ∧ v = ρ * R + ν * Θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, hf, rfl⟩
    exact add_nonneg (mul_nonneg hf.1 hR.le) (mul_nonneg hf.2.1 hΘ.le)
  have hle_R : lpMinOpt a b R Θ ≤ lpRateCap b R := by
    rw [lpMinOpt_def, lpRateCap_def]
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b _).mpr (Or.inl rfl))
    exact (csInf_le hF_bdd ⟨_, 0, hf, rfl⟩).trans (by simp)
  have hle_Θ : lpMinOpt a b R Θ ≤ lpLeakageCap a b Θ := by
    rw [lpMinOpt_def, lpLeakageCap_def]
    have hf := isDiagLPFeasible_of_mem_lpAllVertices ha hb
      ((mem_lpAllVertices_iff a b _).mpr (Or.inr (Or.inl rfl)))
    exact (csInf_le hF_bdd ⟨0, _, hf, rfl⟩).trans (by simp)
  refine le_antisymm (le_min hle_R hle_Θ) ?_
  rw [← hpS_eq]
  rcases (mem_lpAllVertices_iff a b pS).mp hpS_mem with rfl | rfl | hpI
  · simp only [zero_mul, add_zero, ← lpRateCap_def]
    exact min_le_left _ _
  · simp only [zero_mul, zero_add, ← lpLeakageCap_def]
    exact min_le_right _ _
  · rw [hemp] at hpI
    exact hpI.elim

end ExactLPMinimization

end Papers.arxiv_2510_13661

end
