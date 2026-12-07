module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11256.PolyhedralCLF

/-!
# Nonlinear Program for CLF Synthesis

Formalization of the configuration-constrained CLF design nonlinear program in Section 3.3 of
Villanueva,
Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control
Lyapunov Functions* (`arXiv:2512.11256v2`). See `Papers/arxiv_2512_11256/DesignCorollary.lean`
for Corollary 1 and
`Papers/arxiv_2512_11256/NonfacetCounterexample.lean` for the 1D non-facet interpolation
counterexample.

## Main declarations

- `Papers.arxiv_2512_11256.augmentedNormalMatrix`,
  `Papers.arxiv_2512_11256.augmentedHeightVec`, `Papers.arxiv_2512_11256.linfRowNorm`,
  `Papers.arxiv_2512_11256.linfRowNorm_eq_sSup`,
  `Papers.arxiv_2512_11256.disturbanceSupport`,
  `Papers.arxiv_2512_11256.mulVec_le_disturbanceSupport`,
  `Papers.arxiv_2512_11256.disturbanceSupport_le`: stacked polyhedral constraint data
  $(G, h)$, dual $\ell_1$ row norms, and disturbance support bounds.
- `Papers.arxiv_2512_11256.IsDesignProblemFeasible`,
  `Papers.arxiv_2512_11256.IsDesignProblemFeasibleL2`,
  `Papers.arxiv_2512_11256.IsDesignProblemFeasibleL2.to_isDesignProblemFeasible`,
  `Papers.arxiv_2512_11256.designProblemVarCount`,
  `Papers.arxiv_2512_11256.designProblemConstraintCount`,
  `Papers.arxiv_2512_11256.domainObjective`,
  `combinedDesignObjective`: NLP feasibility, Euclidean-norm variant, variable/constraint
  counts, and
  objectives.
- `Papers.arxiv_2512_11256.IsDesignProblemFeasible.gamma_starRadius_le_lam`,
  `Papers.arxiv_2512_11256.IsDesignProblemFeasible.sigma_starRadius_le_kap`,
  `Papers.arxiv_2512_11256.IsDesignProblemFeasibleL2.gamma_starRadiusL2_le_lam`,
  `Papers.arxiv_2512_11256.IsDesignProblemFeasibleL2.sigma_starRadiusL2_le_kap`: margin bounds
  in terms of product $\ell_\infty$ and Euclidean star-radii.
- `Papers.arxiv_2512_11256.design_problem_implies_vertex_dissipation`,
  `Papers.arxiv_2512_11256.design_problem_l2_implies_vertex_dissipation`,
  `Papers.arxiv_2512_11256.design_problem_implies_facet_vertex_dissipation`,
  `Papers.arxiv_2512_11256.design_problem_implies_active_vertex_dissipation`,
  `Papers.arxiv_2512_11256.design_problem_implies_active_facet_vertex_dissipation`: vertex
  dissipation bridges from feasible points of Eq. (18).
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix

/-! ### Stacked Constraint Matrices and Worst-Case Support Bounds -/

/-- Stacked facet normal matrix $G \in \mathbb{R}^{(\nf_1 + \nf_2) \times n_{\mathrm{x}}}$ with
$G^\top = [G_1^\top, G_2^\top]$. -/
def augmentedNormalMatrix {n_x f_1 f_2 : ℕ}
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ) :
    Matrix (Fin (f_1 + f_2)) (Fin n_x) ℝ :=
  Matrix.of fun r k ↦ Fin.addCases (fun i ↦ G₁ i k) (fun i ↦ G₂ i k) r

/-- Stacked epigraph height vector $h \in \mathbb{R}^{\nf_1 + \nf_2}$ with
$h^\top = [0^\top, h_2^\top]$. -/
def augmentedHeightVec {f_1 f_2 : ℕ} (h₂ : Fin f_2 → ℝ) : Fin (f_1 + f_2) → ℝ :=
  Fin.addCases (fun _ ↦ 0) h₂

@[simp] theorem augmentedNormalMatrix_castAdd {n_x f_1 f_2 : ℕ}
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (i : Fin f_1) (k : Fin n_x) :
    augmentedNormalMatrix G₁ G₂ (Fin.castAdd f_2 i) k = G₁ i k := by simp [augmentedNormalMatrix]

@[simp] theorem augmentedNormalMatrix_natAdd {n_x f_1 f_2 : ℕ}
    (G₁ : Matrix (Fin f_1) (Fin n_x) ℝ) (G₂ : Matrix (Fin f_2) (Fin n_x) ℝ)
    (i : Fin f_2) (k : Fin n_x) :
    augmentedNormalMatrix G₁ G₂ (Fin.natAdd f_1 i) k = G₂ i k := by simp [augmentedNormalMatrix]

@[simp] theorem augmentedHeightVec_castAdd {f_1 f_2 : ℕ} (h₂ : Fin f_2 → ℝ) (i : Fin f_1) :
    augmentedHeightVec h₂ (Fin.castAdd f_2 i) = 0 := by simp [augmentedHeightVec]

@[simp] theorem augmentedHeightVec_natAdd {f_1 f_2 : ℕ} (h₂ : Fin f_2 → ℝ) (i : Fin f_2) :
    augmentedHeightVec h₂ (Fin.natAdd f_1 i) = h₂ i := by simp [augmentedHeightVec]

/-- Dual $\ell_1$ row norm $g_j = \max_{\|n\|_\infty \le 1} G_j n = \sum_{k=1}^{n_{\mathrm{x}}}
|G_{j,k}|$. -/
def linfRowNorm {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) : ℝ := ∑ k : Fin n, |G j k|

theorem linfRowNorm_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    linfRowNorm G j = ∑ k : Fin n, |G j k| := by rfl

theorem linfRowNorm_nonneg {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    0 ≤ linfRowNorm G j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- If $\|\varepsilon\|_\infty \le r$, then $(G \varepsilon)_j \le r g_j$. -/
theorem mulVec_le_mul_linfRowNorm {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {ε : Fin n → ℝ} {r : ℝ} (hε : ‖ε‖ ≤ r) (j : Fin m) :
    (G *ᵥ ε) j ≤ r * linfRowNorm G j := by
  simp only [mulVec, dotProduct, linfRowNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc G j k * ε k ≤ |G j k * ε k| := le_abs_self _
    _ = |G j k| * |ε k| := abs_mul _ _
    _ ≤ |G j k| * r := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ε k).trans hε) (abs_nonneg _)
    _ = r * |G j k| := mul_comm _ _

/-- Exact attainment of $g_j = \max_{\|n\|_\infty \le 1} G_j n$ on the unit $\ell_\infty$ ball. -/
theorem linfRowNorm_eq_sSup {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    linfRowNorm G j = sSup ((fun v : Fin n → ℝ ↦ (G *ᵥ v) j) '' {v | ‖v‖ ≤ 1}) := by
  have hub : ∀ y ∈ (fun v : Fin n → ℝ ↦ (G *ᵥ v) j) '' {v | ‖v‖ ≤ 1}, y ≤ linfRowNorm G j := by
    rintro _ ⟨v, hv, rfl⟩; simpa using mulVec_le_mul_linfRowNorm G hv j
  refine le_antisymm ?_ (csSup_le ⟨0, 0, by simp, by simp⟩ hub)
  let v_star : Fin n → ℝ := fun k ↦ if 0 ≤ G j k then 1 else -1
  have hv_norm : ‖v_star‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    dsimp [v_star]; split_ifs <;> norm_num
  rw [show linfRowNorm G j = (G *ᵥ v_star) j from by
    simp only [mulVec, dotProduct, linfRowNorm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [v_star]; split_ifs with hk
    · rw [mul_one, abs_of_nonneg hk]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hk)]]
  exact le_csSup ⟨linfRowNorm G j, hub⟩ ⟨v_star, hv_norm, rfl⟩

/-- Disturbance support vector $\overline{w}_j = \max_{w \in \mathbb{W}} G_j w$. -/
noncomputable def disturbanceSupport {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (𝕎 : Set (Fin n → ℝ)) (j : Fin m) : ℝ :=
  sSup ((fun w : Fin n → ℝ ↦ (G *ᵥ w) j) '' 𝕎)

theorem disturbanceSupport_def {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (𝕎 : Set (Fin n → ℝ)) (j : Fin m) :
    disturbanceSupport G 𝕎 j = sSup ((fun w : Fin n → ℝ ↦ (G *ᵥ w) j) '' 𝕎) := by rfl

private theorem continuous_mulVec_coord {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    Continuous (fun w : Fin n → ℝ ↦ (G *ᵥ w) j) := by simp only [mulVec, dotProduct]; fun_prop

/-- For compact $\mathbb{W}$ and every $w \in \mathbb{W}$, $(G w)_j \le \overline{w}_j$. -/
theorem mulVec_le_disturbanceSupport {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {𝕎 : Set (Fin n → ℝ)} (h𝕎 : IsCompact 𝕎) {w : Fin n → ℝ} (hw : w ∈ 𝕎) (j : Fin m) :
    (G *ᵥ w) j ≤ disturbanceSupport G 𝕎 j :=
  le_csSup (h𝕎.image (continuous_mulVec_coord G j)).bddAbove ⟨w, hw, rfl⟩

/-- If $\mathbb{W}$ is nonempty and $(G w)_j \le c$ for all $w \in \mathbb{W}$, then
$\overline{w}_j \le c$. -/
theorem disturbanceSupport_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) {𝕎 : Set (Fin n → ℝ)}
    (h𝕎 : 𝕎.Nonempty) (j : Fin m) {c : ℝ} (hc : ∀ w ∈ 𝕎, (G *ᵥ w) j ≤ c) :
    disturbanceSupport G 𝕎 j ≤ c := by
  refine csSup_le (h𝕎.image _) ?_; rintro _ ⟨w, hw, rfl⟩; exact hc w hw

/-! ### Nonlinear Program for CLF Design -/

/-- Feasibility of a decision tuple $(d, u, y, z, \lambda, \kappa)$ for the
configuration-constrained CLF design problem. -/
structure IsDesignProblemFeasible {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ)) (γ α σ β : ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (d : ℝ) (u : Fin v → (Fin n_u → ℝ))
    (y : Fin v → ℝ) (z : Fin (f_1 + f_2) → ℝ) (lam kap : Fin v → ℝ) : Prop where
  dissipation_ineq : ∀ i : Fin v, L (T.vertex z i) (u i) + kap i - d + y i ≤ dotProduct (T.s i) z
  epigraph_step_ineq : ∀ (i : Fin v) (r : Fin (f_1 + f_2)),
    (augmentedNormalMatrix T.G₁ T.G₂ *ᵥ f (T.vertex z i) (u i)) r +
      augmentedHeightVec T.h₂ r * y i + disturbanceSupport (augmentedNormalMatrix T.G₁ T.G₂) 𝕎 r +
      lam i * linfRowNorm (augmentedNormalMatrix T.G₁ T.G₂) r ≤ z r
  nonlinearity_margin_nonneg : ∀ i : Fin v, 0 ≤ lam i
  nonlinearity_margin_bound :
    ∀ i : Fin v, ∀ j ∈ T.facetNbr i, γ * ‖(T.vertex z i - T.vertex z j, u i - u j)‖ ^ α ≤ lam i
  nonconvexity_margin_nonneg : ∀ i : Fin v, 0 ≤ kap i
  nonconvexity_margin_bound :
    ∀ i : Fin v, ∀ j ∈ T.facetNbr i, σ * ‖(T.vertex z i - T.vertex z j, u i - u j)‖ ^ β ≤ kap i
  config_cone : ∀ r : Fin e, (T.E *ᵥ z) r ≤ 0
  vertex_in_stateSet : ∀ i : Fin v, T.vertex z i ∈ 𝕏
  input_in_inputSet : ∀ i : Fin v, u i ∈ 𝕌

/-- Feasibility of a decision tuple $(d, u, y, z, \lambda, \kappa)$ for the Euclidean-norm
configuration-constrained CLF design problem. -/
structure IsDesignProblemFeasibleL2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ)) (γ α σ β : ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (d : ℝ) (u : Fin v → (Fin n_u → ℝ))
    (y : Fin v → ℝ) (z : Fin (f_1 + f_2) → ℝ) (lam kap : Fin v → ℝ) : Prop where
  dissipation_ineq : ∀ i : Fin v, L (T.vertex z i) (u i) + kap i - d + y i ≤ dotProduct (T.s i) z
  epigraph_step_ineq : ∀ (i : Fin v) (r : Fin (f_1 + f_2)),
    (augmentedNormalMatrix T.G₁ T.G₂ *ᵥ f (T.vertex z i) (u i)) r +
      augmentedHeightVec T.h₂ r * y i + disturbanceSupport (augmentedNormalMatrix T.G₁ T.G₂) 𝕎 r +
      lam i * linfRowNorm (augmentedNormalMatrix T.G₁ T.G₂) r ≤ z r
  nonlinearity_margin_nonneg : ∀ i : Fin v, 0 ≤ lam i
  nonlinearity_margin_bound : ∀ i : Fin v, ∀ j ∈ T.facetNbr i,
    γ * ‖euclidPairEquiv (T.vertex z i - T.vertex z j, u i - u j)‖ ^ α ≤ lam i
  nonconvexity_margin_nonneg : ∀ i : Fin v, 0 ≤ kap i
  nonconvexity_margin_bound : ∀ i : Fin v, ∀ j ∈ T.facetNbr i,
    σ * ‖euclidPairEquiv (T.vertex z i - T.vertex z j, u i - u j)‖ ^ β ≤ kap i
  config_cone : ∀ r : Fin e, (T.E *ᵥ z) r ≤ 0
  vertex_in_stateSet : ∀ i : Fin v, T.vertex z i ∈ 𝕏
  input_in_inputSet : ∀ i : Fin v, u i ∈ 𝕌

/-- Any Euclidean-norm feasible tuple of Eq. (18) is also feasible in the
product $\ell_\infty$ norm because `‖(x, u)‖ ≤ ‖euclidPairEquiv (x, u)‖`. -/
theorem IsDesignProblemFeasibleL2.to_isDesignProblemFeasible {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} {γ α σ β : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) :
    IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap where
  dissipation_ineq := hfeas.dissipation_ineq
  epigraph_step_ineq := hfeas.epigraph_step_ineq
  nonlinearity_margin_nonneg := hfeas.nonlinearity_margin_nonneg
  nonlinearity_margin_bound i j hj := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (norm_pair_le_norm_euclidPairEquiv _ _) hα) hγ).trans
    (hfeas.nonlinearity_margin_bound i j hj)
  nonconvexity_margin_nonneg := hfeas.nonconvexity_margin_nonneg
  nonconvexity_margin_bound i j hj := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (norm_pair_le_norm_euclidPairEquiv _ _) hβ) hσ).trans
    (hfeas.nonconvexity_margin_bound i j hj)
  config_cone := hfeas.config_cone
  vertex_in_stateSet := hfeas.vertex_in_stateSet
  input_in_inputSet := hfeas.input_in_inputSet

/-- Total scalar decision-variable count $1 + \nv(n_{\mathrm{u}} + 3) + \nf$ of
Eq. (18) (`CLF.tex` line 506). -/
def designProblemVarCount (n_u f_1 f_2 v : ℕ) : ℕ := 1 + v * (n_u + 3) + (f_1 + f_2)

theorem designProblemVarCount_def (n_u f_1 f_2 v : ℕ) :
    designProblemVarCount n_u f_1 f_2 v = 1 + v * (n_u + 3) + (f_1 + f_2) := by rfl

/-- Total constraint count $\nv(3 + \nf + n_{\mathbb{X}} + n_{\mathbb{U}}) + \nne$ of
Eq. (18) (`CLF.tex` line 506). -/
def designProblemConstraintCount (f_1 f_2 v e n_X n_U : ℕ) : ℕ :=
  v * (3 + (f_1 + f_2) + n_X + n_U) + e

theorem designProblemConstraintCount_def (f_1 f_2 v e n_X n_U : ℕ) :
    designProblemConstraintCount f_1 f_2 v e n_X n_U =
      v * (3 + (f_1 + f_2) + n_X + n_U) + e := by rfl

/-- Stage-1 domain maximization objective $\sum_{i=1}^{\nf_1} z_i$ (`CLF.tex` line 502). -/
def domainObjective {f_1 f_2 : ℕ} (z : Fin (f_1 + f_2) → ℝ) : ℝ :=
  ∑ i : Fin f_1, z (Fin.castAdd f_2 i)

theorem domainObjective_def {f_1 f_2 : ℕ} (z : Fin (f_1 + f_2) → ℝ) :
    domainObjective z = ∑ i : Fin f_1, z (Fin.castAdd f_2 i) := by rfl

/-- Combined scalarized objective $\rho(z, d) = d - \omega \sum_{i=1}^{\nf_1} z_i$
(Eq. (18), `CLF.tex` line 504). -/
def combinedDesignObjective {f_1 f_2 : ℕ} (ω : ℝ) (z : Fin (f_1 + f_2) → ℝ) (d : ℝ) : ℝ :=
  d - ω * domainObjective z

theorem combinedDesignObjective_def {f_1 f_2 : ℕ} (ω : ℝ) (z : Fin (f_1 + f_2) → ℝ) (d : ℝ) :
    combinedDesignObjective ω z d = d - ω * domainObjective z := by rfl

private theorem starRadius_general_le {v : ℕ} (nbr : Fin v → Finset (Fin v))
    (distFn : Fin v → Fin v → ℝ) (hd0 : ∀ i, distFn i i = 0) {c p : ℝ}
    {m : Fin v → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, ∀ j ∈ nbr i, c * (distFn i j) ^ p ≤ m i)
    (i : Fin v) (hp_ne : p ≠ 0 ∨ (nbr i).Nonempty) :
    c * (Finset.sup' (insert i (nbr i)) (Finset.insert_nonempty i _)
      (fun j ↦ distFn i j)) ^ p ≤ m i := by
  by_cases hp : p = 0
  · obtain ⟨j₀, hj₀⟩ := hp_ne.resolve_left (not_not.mpr hp)
    subst hp
    simpa [Real.rpow_zero] using hm i j₀ hj₀
  · obtain ⟨j_max, hj_max, hmax_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.insert_nonempty i (nbr i)) (fun j ↦ distFn i j)
    rw [hmax_eq]; rcases Finset.mem_insert.mp hj_max with hji | hj_nbr
    · rw [hji, hd0, Real.zero_rpow hp, mul_zero]; exact hm0 i
    · exact hm i j_max hj_nbr

theorem IsDesignProblemFeasible.gamma_starRadius_le_lam {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)} {γ α σ β : ℝ}
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v)
    (hα_ne : 0 < α ∨ (T.facetNbr i).Nonempty) :
    γ * (starRadius T z u i) ^ α ≤ lam i :=
  starRadius_def T z u i ▸ starRadius_general_le T.facetNbr
    (fun a b ↦ ‖(T.vertex z a - T.vertex z b, u a - u b)‖) (fun _ ↦ by simp)
    hfeas.nonlinearity_margin_nonneg hfeas.nonlinearity_margin_bound i (hα_ne.imp_left ne_of_gt)

theorem IsDesignProblemFeasible.sigma_starRadius_le_kap {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)} {γ α σ β : ℝ}
    (hβ : 1 ≤ β) {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v) :
    σ * (starRadius T z u i) ^ β ≤ kap i :=
  starRadius_def T z u i ▸ starRadius_general_le T.facetNbr
    (fun a b ↦ ‖(T.vertex z a - T.vertex z b, u a - u b)‖) (fun _ ↦ by simp)
    hfeas.nonconvexity_margin_nonneg hfeas.nonconvexity_margin_bound i (Or.inl (by linarith))

theorem IsDesignProblemFeasibleL2.gamma_starRadiusL2_le_lam {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} {γ α σ β : ℝ}
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v)
    (hα_ne : 0 < α ∨ (T.facetNbr i).Nonempty) :
    γ * (starRadiusL2 T z u i) ^ α ≤ lam i :=
  starRadiusL2_def T z u i ▸ starRadius_general_le T.facetNbr
    (fun a b ↦ ‖euclidPairEquiv (T.vertex z a - T.vertex z b, u a - u b)‖) (fun _ ↦ by simp)
    hfeas.nonlinearity_margin_nonneg hfeas.nonlinearity_margin_bound i (hα_ne.imp_left ne_of_gt)

theorem IsDesignProblemFeasibleL2.sigma_starRadiusL2_le_kap {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} {γ α σ β : ℝ} (hβ : 1 ≤ β)
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v) :
    σ * (starRadiusL2 T z u i) ^ β ≤ kap i :=
  starRadiusL2_def T z u i ▸ starRadius_general_le T.facetNbr
    (fun a b ↦ ‖euclidPairEquiv (T.vertex z a - T.vertex z b, u a - u b)‖) (fun _ ↦ by simp)
    hfeas.nonconvexity_margin_nonneg hfeas.nonconvexity_margin_bound i (Or.inl (by linarith))

private theorem design_problem_vertex_dissipation_core {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ} {r_bound κ_bound : ℝ}
    (hdiss_ineq : ∀ i : Fin v, L (T.vertex z i) (u i) + kap i - d + y i ≤ dotProduct (T.s i) z)
    (hepi_ineq : ∀ (i : Fin v) (r : Fin (f_1 + f_2)),
      (augmentedNormalMatrix T.G₁ T.G₂ *ᵥ f (T.vertex z i) (u i)) r +
        augmentedHeightVec T.h₂ r * y i + disturbanceSupport (augmentedNormalMatrix T.G₁ T.G₂) 𝕎 r +
        lam i * linfRowNorm (augmentedNormalMatrix T.G₁ T.G₂) r ≤ z r)
    (hcone : ∀ r : Fin e, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏)
    (i : Fin v) (hr_le : r_bound ≤ lam i) (hκ_le : κ_bound ≤ kap i) :
    ⨆ δ ∈ disturbanceInflation r_bound 𝕎,
      ((L (T.vertex z i) (u i) + κ_bound : ℝ) : EReal) + indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) := by
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨ε, hε, w, hw, rfl⟩ := mem_disturbanceInflation_iff.mp hδ
  have hε_le : ‖ε‖ ≤ lam i := le_trans hε hr_le
  have h_epi : (f (T.vertex z i) (u i) + (ε + w), y i) ∈ polyhedralEpigraph T.G₁ T.G₂ T.h₂ z := by
    let G := augmentedNormalMatrix T.G₁ T.G₂
    have h_step : ∀ r : Fin (f_1 + f_2),
        (G *ᵥ (f (T.vertex z i) (u i) + (ε + w))) r + augmentedHeightVec T.h₂ r * y i ≤ z r := by
      intro r
      have hlin : (G *ᵥ (f (T.vertex z i) (u i) + (ε + w))) r =
          (G *ᵥ f (T.vertex z i) (u i)) r + (G *ᵥ ε) r + (G *ᵥ w) r := by
        rw [mulVec_add, mulVec_add]; simp [add_assoc]
      linarith [mulVec_le_mul_linfRowNorm G hε_le r,
        mulVec_le_disturbanceSupport G h𝕎_comp hw r, hepi_ineq i r]
    rw [mem_polyhedralEpigraph_iff, mem_pwaDomain_iff]
    exact ⟨fun r₁ ↦ by simpa [G, mulVec, dotProduct] using h_step (Fin.castAdd f_2 r₁),
      fun r₂ ↦ by simpa [G, mulVec, dotProduct] using h_step (Fin.natAdd f_1 r₂)⟩
  have hM_next := (mem_polyhedralEpigraph_iff_pwaCLF_le T.h₂_neg z _).mp h_epi
  rw [indicatorEReal_of_mem (hv_X i), add_zero, T.pwaCLF_vertex_eq hcone i]
  exact ((add_le_add (EReal.coe_le_coe_iff.mpr (by linarith [hκ_le])) hM_next).trans
    (show ((L (T.vertex z i) (u i) + kap i : ℝ) : EReal) + (y i : EReal) ≤
      ((dotProduct (T.s i) z + d : ℝ) : EReal) from by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [hdiss_ineq i])).trans_eq
    (EReal.coe_add _ _)

/-- Any feasible point of Eq. (18) satisfies the vertex dissipation
inequalities of Theorem 1. -/
theorem design_problem_implies_vertex_dissipation {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎_comp : IsCompact 𝕎) {γ α σ β : ℝ} (hβ : 1 ≤ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v)
    (hα_ne : 0 < α ∨ (T.facetNbr i).Nonempty) :
    ⨆ δ ∈ disturbanceInflation (γ * (starRadius T z u i) ^ α) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadius T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) :=
  design_problem_vertex_dissipation_core h𝕎_comp T hfeas.dissipation_ineq hfeas.epigraph_step_ineq
    hfeas.config_cone hfeas.vertex_in_stateSet i
    (hfeas.gamma_starRadius_le_lam i hα_ne) (hfeas.sigma_starRadius_le_kap hβ i)

/-- Any Euclidean-norm feasible point of Eq. (18) satisfies the Euclidean
star-radius vertex dissipation inequalities (`starRadiusL2`). -/
theorem design_problem_l2_implies_vertex_dissipation {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎_comp : IsCompact 𝕎) {γ α σ β : ℝ} (hβ : 1 ≤ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v)
    (hα_ne : 0 < α ∨ (T.facetNbr i).Nonempty) :
    ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ α) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadiusL2 T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) :=
  design_problem_vertex_dissipation_core h𝕎_comp T hfeas.dissipation_ineq hfeas.epigraph_step_ineq
    hfeas.config_cone hfeas.vertex_in_stateSet i
    (hfeas.gamma_starRadiusL2_le_lam i hα_ne) (hfeas.sigma_starRadiusL2_le_kap hβ i)

private theorem scaled_facetDiameter_rpow_le {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (k : Fin v) :
    c * (facetDiameter T z u k) ^ p ≤ (2 ^ p * c) * (starRadius T z u k) ^ p := by
  have hk_star : 0 ≤ starRadius T z u k := starRadius_def T z u k ▸ (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖(T.vertex z k - T.vertex z j, u k - u j)‖)
      (Finset.mem_insert_self k _))
  have hk_fac : 0 ≤ facetDiameter T z u k := facetDiameter_def T z u k ▸ (norm_nonneg _).trans
    ((Finset.le_sup' (fun b ↦ ‖(T.vertex z k - T.vertex z b, u k - u b)‖)
      (Finset.mem_insert_self k _)).trans
      (Finset.le_sup' (fun a ↦ Finset.sup' (insert k (T.facetNbr k)) (Finset.insert_nonempty k _)
        fun b ↦ ‖(T.vertex z a - T.vertex z b, u a - u b)‖) (Finset.mem_insert_self k _)))
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_fac
    (facetDiameter_le_two_mul_starRadius T z u k) hp) hc).trans_eq
    (by rw [Real.mul_rpow (by norm_num) hk_star]; ring)

/-- Any feasible point of Eq. (18) with rescaled constants
$2^\alpha \gamma, 2^\beta \sigma$ satisfies the facet-diameter vertex dissipation inequalities
(`facetDiameter`). -/
theorem design_problem_implies_facet_vertex_dissipation {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ α σ β : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hσ : 0 ≤ σ) (hβ : 1 ≤ β) (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    (i : Fin v) (hα_ne : 0 < α ∨ (T.facetNbr i).Nonempty) :
    ⨆ δ ∈ disturbanceInflation (γ * (facetDiameter T z u i) ^ α) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (facetDiameter T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) :=
  design_problem_vertex_dissipation_core h𝕎_comp T hfeas.dissipation_ineq hfeas.epigraph_step_ineq
    hfeas.config_cone hfeas.vertex_in_stateSet i
    ((scaled_facetDiameter_rpow_le T z u hγ hα i).trans (hfeas.gamma_starRadius_le_lam i hα_ne))
    ((scaled_facetDiameter_rpow_le T z u hσ (le_trans zero_le_one hβ) i).trans
      (hfeas.sigma_starRadius_le_kap hβ i))

/-- Active-neighbor star-radius vertex dissipation inequality for any feasible point of
Eq. (18) with exponent $\alpha \ge 0$ (including $\alpha = 0$ even when
$\mathcal{N}_i = \emptyset$). -/
theorem design_problem_implies_active_vertex_dissipation {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ α σ β : ℝ} (hα : 0 ≤ α)
    (hβ : 1 ≤ β) (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) (i : Fin v) :
    ⨆ δ ∈ disturbanceInflation
        (if (T.facetNbr i).Nonempty then γ * (starRadius T z u i) ^ α else 0) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadius T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) := by
  split_ifs with hne
  · rcases lt_or_eq_of_le hα with hα_pos | rfl
    · exact design_problem_implies_vertex_dissipation h𝕎_comp hβ T hfeas i (Or.inl hα_pos)
    · exact design_problem_implies_vertex_dissipation h𝕎_comp hβ T hfeas i (Or.inr hne)
  · exact design_problem_vertex_dissipation_core h𝕎_comp T hfeas.dissipation_ineq
      hfeas.epigraph_step_ineq hfeas.config_cone hfeas.vertex_in_stateSet i
      (hfeas.nonlinearity_margin_nonneg i) (hfeas.sigma_starRadius_le_kap hβ i)

/-- Active-neighbor facet-diameter vertex dissipation inequality for any feasible point of
Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$ and
exponent $\alpha \ge 0$ (including $\alpha = 0$ even when $\mathcal{N}_i = \emptyset$). -/
theorem design_problem_implies_active_facet_vertex_dissipation {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ α σ β : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hσ : 0 ≤ σ) (hβ : 1 ≤ β) (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    (i : Fin v) :
    ⨆ δ ∈ disturbanceInflation
        (if (T.facetNbr i).Nonempty then γ * (facetDiameter T z u i) ^ α else 0) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (facetDiameter T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) := by
  split_ifs with hne
  · exact design_problem_implies_facet_vertex_dissipation h𝕎_comp hγ hα hσ hβ T hfeas i (Or.inr hne)
  · exact design_problem_vertex_dissipation_core h𝕎_comp T hfeas.dissipation_ineq
      hfeas.epigraph_step_ineq hfeas.config_cone hfeas.vertex_in_stateSet i
      (hfeas.nonlinearity_margin_nonneg i)
      ((scaled_facetDiameter_rpow_le T z u hσ (le_trans zero_le_one hβ) i).trans
        (hfeas.sigma_starRadius_le_kap hβ i))

end Papers.arxiv_2512_11256
