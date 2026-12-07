module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01488.NominalMPC

/-!
# Nominal DC-TMPC Convexity, Trajectory Updates, and Recursive Feasibility

Formalizes the convexity of `\label{opt:mpc}`(b)--(l), trajectory update rules, `t = 0`
initialization, and recursive feasibility / infinite-horizon constraint satisfaction from
Section 4 of Niels Krausch, Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and
Mariano Nicolas Cruz Bournazou, *"Deep learning adaptive Model Predictive Control of Fed-Batch
Cultivations"* (`arXiv:2502.01488v2`, `batch_bioreactor_tmpc.tex:467, 540-592`).

## Main declarations

- `simplexVertex_affine`, `convex_isNominalMPCFeasible`: convexity of the nominal DC-TMPC feasible
  set `\label{opt:mpc}`(b)--(l) in `(c, \alpha, \beta, l_x, l_u)`
  (`batch_bioreactor_tmpc.tex:467, 724`).
- `iterUpdateState`, `iterUpdateControl`, `iterUpdateRollout`, `iterUpdatePerturbation`,
  `iterUpdateRollout_eq_iterUpdateState`: inner-loop iteration update (`\label{eq:iter_update}`,
  `batch_bioreactor_tmpc.tex:540-549`).
- `sampleUpdateControl`, `sampleUpdateRollout`, `sampleUpdatePerturbation`,
  `sampleUpdateRollout_eq_iterUpdateState`: next-sampling-instant update
  (`\label{eq:sample_update}`, `batch_bioreactor_tmpc.tex:556-566`).
- `fallbackShiftControl`, `fallbackShiftState`, `fallbackShiftSeq`, `terminalShiftAlpha`,
  `terminalShiftBeta`, `terminalShift_isVertexTubeStepFeasible`, `IsTerminalInvariantRegime`,
  `fallbackShift_recursive_feasibility`: fallback time-shift update (`\label{eq:fallback_update}`,
  `batch_bioreactor_tmpc.tex:568-586`) and full 1-step recursive feasibility.
- `initNominalTraj_at_zero`, `nominal_mpc_feasible_all_steps_of_feasible_init`,
  `nominal_mpc_closed_loop_forever`: `t = 0` initialization (`batch_bioreactor_tmpc.tex:587`),
  infinite-horizon inductive recursive feasibility from `t = 0` feasibility, and forever
  closed-loop constraint satisfaction `(x(n\delta), u(n\delta)) \in \mathbb{X} \times \mathbb{U}`
  (`batch_bioreactor_tmpc.tex:585-591`).

## Source correspondence

- Convexity of `\label{opt:mpc}` (`batch_bioreactor_tmpc.tex:467, 724`) -> `simplexVertex_affine`,
  `convex_isNominalMPCFeasible`
- `\label{eq:iter_update}` (`batch_bioreactor_tmpc.tex:541-549`) -> `iterUpdateState`,
  `iterUpdateControl`, `iterUpdateRollout`, `iterUpdatePerturbation`,
  `iterUpdateRollout_eq_iterUpdateState`
- `\label{eq:sample_update}` (`batch_bioreactor_tmpc.tex:557-566`) -> `sampleUpdateControl`,
  `sampleUpdateRollout`, `sampleUpdatePerturbation`, `sampleUpdateRollout_eq_iterUpdateState`
- `\label{eq:fallback_update}` and recursive feasibility (`batch_bioreactor_tmpc.tex:568-592`) ->
  `fallbackShiftControl`, `fallbackShiftState`, `fallbackShiftSeq`, `terminalShiftAlpha`,
  `terminalShiftBeta`, `terminalShift_isVertexTubeStepFeasible`, `IsTerminalInvariantRegime`,
  `fallbackShift_recursive_feasibility`, `initNominalTraj_at_zero`,
  `nominal_mpc_feasible_all_steps_of_feasible_init`, `nominal_mpc_closed_loop_forever`

## Formalization Notes

None in this module (note: `\label{eq:fallback_update}`(d) at `batch_bioreactor_tmpc.tex:580` prints
`x^\circ_{N+1} \gets \Phi(x_k^\circ, u_N^\circ)` with subscript `k` instead of `N` in
`\Phi(x_N^\circ, u_N^\circ)`).
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Convexity of the Nominal DC-TMPC Feasible Set -/

/-- Affine linearity of the simplex vertex parameterization `(\alpha, \beta) \mapsto s^j`. -/
theorem simplexVertex_affine {nx : ℕ} (a b : ℝ)
    (α₁ α₂ : Fin nx → ℝ) (β₁ β₂ : ℝ) (j : Option (Fin nx)) :
    simplexVertex (a • α₁ + b • α₂) (a * β₁ + b * β₂) j =
      a • simplexVertex α₁ β₁ j + b • simplexVertex α₂ β₂ j := by
  cases j with
  | none =>
    ext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | some r =>
    ext i
    simp only [simplexVertex_some_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- **Convexity of the Nominal DC-TMPC Feasible Set** (`batch_bioreactor_tmpc.tex:467, 724`):
When `\mathbb{X}, \mathbb{U}` are convex, `\delta \ge 0`, and `f_1, f_2` are componentwise
convex in `(x, u)`, the feasible set of `\label{opt:mpc}`(b)--(l) is convex in the decision
variables `(c, \alpha, \beta, l_x, l_u)`. -/
theorem convex_isNominalMPCFeasible {nx : ℕ} (N Nterm : ℕ) (pIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    (hf₁ : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₁ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hf₂ : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₂ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ) :
    Convex ℝ
      {z : (ℕ → ℝ) × (ℕ → Fin nx → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
        IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
          xCur uPrev xTerm z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} := by
  rintro ⟨c₁, α₁, β₁, lx₁, lu₁⟩ hz₁ ⟨c₂, α₂, β₂, lx₂, lu₂⟩ hz₂ a b ha hb hab
  change IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
    xCur uPrev xTerm c₁ α₁ β₁ lx₁ lu₁ at hz₁
  change IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
    xCur uPrev xTerm c₂ α₂ β₂ lx₂ lu₂ at hz₂
  change IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
    xCur uPrev xTerm (a • c₁ + b • c₂) (a • α₁ + b • α₂) (a • β₁ + b • β₂)
    (a • lx₁ + b • lx₂) (a • lu₁ + b • lu₂)
  simp only [isNominalMPCFeasible_def, isVertexStateInputFeasible_iff,
    isVertexTubeStepFeasible_iff, isVertexStageCostXFeasible_iff,
    isVertexStageCostUStepFeasible_iff, isVertexStageCostUInitFeasible_iff,
    isInitialTubeFeasible_iff, isTerminalWindowFeasible_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hxu₁, htube₁, hlx₁, hluS₁, hlu0₁, hinit₁, hterm₁⟩
  rcases hz₂ with ⟨hxu₂, htube₂, hlx₂, hluS₂, hlu0₂, hinit₂, hterm₂⟩
  have hc_at : ∀ k : ℕ, (a • c₁ + b • c₂) k = a * c₁ k + b * c₂ k := fun _ ↦ rfl
  have hα_at : ∀ k : ℕ, (a • α₁ + b • α₂) k = a • α₁ k + b • α₂ k := fun _ ↦ rfl
  have hβ_at : ∀ k : ℕ, (a • β₁ + b • β₂) k = a * β₁ k + b * β₂ k := fun _ ↦ rfl
  have hlx_at : ∀ k : ℕ, (a • lx₁ + b • lx₂) k = a * lx₁ k + b * lx₂ k := fun _ ↦ rfl
  have hlu_at : ∀ k : ℕ, (a • lu₁ + b • lu₂) k = a * lu₁ k + b * lu₂ k := fun _ ↦ rfl
  have hconst : ∀ q : ℝ, a * q + b * q = q := fun q ↦ by rw [← add_mul, hab, one_mul]
  have hvert : ∀ (k : ℕ) (j : Option (Fin nx)),
      simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j =
        a • simplexVertex (α₁ k) (β₁ k) j + b • simplexVertex (α₂ k) (β₂ k) j :=
    fun k j ↦ simplexVertex_affine a b (α₁ k) (α₂ k) (β₁ k) (β₂ k) j
  have hjoin : ∀ (k : ℕ) (j : Option (Fin nx)),
      joinStateControl
        (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
        (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
          (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) =
      a • joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
            (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
        b • joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
            (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
    intro k j
    rw [hvert k j, hc_at k]
    have hx_comb :
        xNom k + (a • simplexVertex (α₁ k) (β₁ k) j + b • simplexVertex (α₂ k) (β₂ k) j) =
          a • (xNom k + simplexVertex (α₁ k) (β₁ k) j) +
            b • (xNom k + simplexVertex (α₂ k) (β₂ k) j) := by
      ext r
      have hc := hconst (xNom k r)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hu_comb :
        uNom k + twoDofControl (K k) (a * c₁ k + b * c₂ k)
            (a • simplexVertex (α₁ k) (β₁ k) j + b • simplexVertex (α₂ k) (β₂ k) j) =
          a * (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
            b * (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
      simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc := hconst (uNom k)
      linarith
    rw [hx_comb, hu_comb, joinStateControl_affine]
  have hf_le : ∀ (f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ),
      (∀ i : Fin nx, ConvexOn ℝ univ
        (fun y : Fin (nx + 1) → ℝ ↦ f (fun r ↦ y r.castSucc) (y (Fin.last nx)) i)) →
      ∀ (k : ℕ) (j : Option (Fin nx)) (i : Fin nx),
      f (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
          (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) i ≤
        a * f (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) i +
          b * f (xNom k + simplexVertex (α₂ k) (β₂ k) j)
                (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) i := by
    intro f hf k j i
    have hineq := (hf i).2 (mem_univ _) (mem_univ _) ha hb hab (x :=
      joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
        (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) (y :=
      joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
        (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))
    rw [← hjoin k j] at hineq
    have hx_l :
        (fun r : Fin nx ↦ joinStateControl
          (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
          (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) r.castSucc) =
          xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j := by
      ext r; exact joinStateControl_castSucc _ _ r
    have hx₁ :
        (fun r : Fin nx ↦ joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) r.castSucc) =
          xNom k + simplexVertex (α₁ k) (β₁ k) j := by
      ext r; exact joinStateControl_castSucc _ _ r
    have hx₂ :
        (fun r : Fin nx ↦ joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) r.castSucc) =
          xNom k + simplexVertex (α₂ k) (β₂ k) j := by
      ext r; exact joinStateControl_castSucc _ _ r
    simpa only [hx_l, hx₁, hx₂, joinStateControl_last, smul_eq_mul] using hineq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk j
    have h₁ := hxu₁ k hk j
    have h₂ := hxu₂ k hk j
    constructor
    · have hx_eq :
          xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j =
            a • (xNom k + simplexVertex (α₁ k) (β₁ k) j) +
              b • (xNom k + simplexVertex (α₂ k) (β₂ k) j) := by
        rw [hvert k j]
        ext r
        have hc := hconst (xNom k r)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hx_eq]
      exact hX h₁.1 h₂.1 ha hb hab
    · have hu_eq :
          uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
              (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) =
            a • (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
              b • (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
        rw [hvert k j, hc_at k]
        simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hc := hconst (uNom k)
        linarith
      rw [hu_eq]
      exact hU h₁.2 h₂.2 ha hb hab
  · intro k hk
    refine ⟨fun j i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := (htube₁ k hk).1 j i
      have h2 := (htube₂ k hk).1 j i
      have hf2 := mul_le_mul_of_nonneg_left (hf_le f₂ hf₂ k j i) hδ
      have hF :
          (F₁ k *ᵥ (a • simplexVertex (α₁ k) (β₁ k) j +
              b • simplexVertex (α₂ k) (β₂ k) j)) i =
            a * (F₁ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
              b * (F₁ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
        rw [mulVec_add, mulVec_smul, mulVec_smul]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hvs1 :
          simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i =
            a * simplexVertex (α₁ k) (β₁ k) j i + b * simplexVertex (α₂ k) (β₂ k) j i := by
        rw [hvert k j]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hc1 := hconst (δ * f₂ (xNom k) (uNom k) i)
      have hc2 := hconst (δ * wMinVec i)
      rw [hα_at (k + 1)]
      have hα_rhs :
          (a • α₁ (k + 1) + b • α₂ (k + 1)) i = a * α₁ (k + 1) i + b * α₂ (k + 1) i := rfl
      rw [hα_rhs]
      simp only [tubeAlphaRHS_apply] at h1 h2 ⊢
      rw [hc_at k] at hf2 ⊢
      rw [hvs1, hvert k j, hF, ← hvert k j]
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      linarith
    · have h1 := (htube₁ k hk).2 j
      have h2 := (htube₂ k hk).2 j
      have hsum_le :
          ∑ i : Fin nx,
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i +
              δ * (f₁ (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
                (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
                  (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) i -
                f₁ (xNom k) (uNom k) i) -
              (F₂ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) i -
              B₂ k i * (a * c₁ k + b * c₂ k)) ≤
          ∑ i : Fin nx,
            (a * (simplexVertex (α₁ k) (β₁ k) j i +
                δ * (f₁ (xNom k + simplexVertex (α₁ k) (β₁ k) j)
                  (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) i -
                  f₁ (xNom k) (uNom k) i) -
                (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i - B₂ k i * c₁ k) +
              b * (simplexVertex (α₂ k) (β₂ k) j i +
                δ * (f₁ (xNom k + simplexVertex (α₂ k) (β₂ k) j)
                  (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) i -
                  f₁ (xNom k) (uNom k) i) -
                (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i - B₂ k i * c₂ k)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hf1 := mul_le_mul_of_nonneg_left (hf_le f₁ hf₁ k j i) hδ
        rw [hc_at k] at hf1
        have hF :
            (F₂ k *ᵥ (a • simplexVertex (α₁ k) (β₁ k) j +
                b • simplexVertex (α₂ k) (β₂ k) j)) i =
              a * (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
                b * (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
          rw [mulVec_add, mulVec_smul, mulVec_smul]
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hc1 := hconst (δ * f₁ (xNom k) (uNom k) i)
        have hvs :
            simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i =
              a * simplexVertex (α₁ k) (β₁ k) j i + b * simplexVertex (α₂ k) (β₂ k) j i := by
          rw [hvert k j]
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hFs :
            (F₂ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) i =
              a * (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
                b * (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
          rw [hvert k j, hF]
        rw [hc_at k]
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      rw [hβ_at (k + 1)]
      simp only [tubeBetaRHS_def] at h1 h2 ⊢
      rw [hc_at k] at hsum_le ⊢
      have hc := hconst (δ * wMax)
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      linarith
  · intro k hk j
    have h1 := hlx₁ k hk j
    have h2 := hlx₂ k hk j
    have hvs :
        simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j pIdx =
          a * simplexVertex (α₁ k) (β₁ k) j pIdx + b * simplexVertex (α₂ k) (β₂ k) j pIdx := by
      rw [hvert k j]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := hconst (xNom k pIdx)
    rw [hlx_at k, Pi.add_apply, hvs]
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    simp only [Pi.add_apply] at hmul
    linarith
  · intro k hk j
    have h1 := hluS₁ k hk j
    have h2 := hluS₂ k hk j
    have hlin :
        (uNom (k + 1) + twoDofControl (K (k + 1)) ((a • c₁ + b • c₂) (k + 1))
            (simplexVertex ((a • α₁ + b • α₂) (k + 1)) ((a • β₁ + b • β₂) (k + 1)) j) -
          (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j))) =
        a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j))) := by
      rw [hvert k j, hvert (k + 1) j, hc_at k, hc_at (k + 1)]
      simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc₁ := hconst (uNom (k + 1))
      have hc₂ := hconst (uNom k)
      linarith
    rw [hlu_at (k + 1)]
    rw [hlin]
    have ha' : a = 1 - b := by linarith
    have hsq_le :
        (a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))) ^ 2 ≤
        a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) ^ 2 +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j))) ^ 2 := by
      have hdiff : 0 ≤ a * b * ((uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
          (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
        (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) -
        (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
          (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
        (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      subst ha'
      nlinarith
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    linarith
  · intro j
    have h1 := hlu0₁ j
    have h2 := hlu0₂ j
    have hlin :
        uNom 0 + twoDofControl (K 0) ((a • c₁ + b • c₂) 0)
            (simplexVertex ((a • α₁ + b • α₂) 0) ((a • β₁ + b • β₂) 0) j) - uPrev =
          a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) +
            b * (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev) := by
      rw [hvert 0 j, hc_at 0]
      simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc₁ := hconst (uNom 0)
      have hc₂ := hconst uPrev
      linarith
    rw [hlu_at 0, hlin]
    have ha' : a = 1 - b := by linarith
    have hdiff :
        0 ≤ a * b *
          ((uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) -
           (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hsq_le :
        (a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) +
          b * (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev)) ^ 2 ≤
        a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) ^ 2 +
          b * (uNom 0 + twoDofControl (K 0) (c₂ 0)
            (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev) ^ 2 := by
      subst ha'
      nlinarith
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    linarith
  · constructor
    · intro i
      have h1 := hinit₁.1 i
      have h2 := hinit₂.1 i
      have hc := hconst (xNom 0 i - xCur i)
      rw [hα_at 0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · have h1 := hinit₁.2
      have h2 := hinit₂.2
      have hc := hconst (∑ i : Fin nx, (xCur i - xNom 0 i))
      rw [hβ_at 0]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro k hk
    rcases hterm₁ k hk with ⟨hc1, hx1⟩
    rcases hterm₂ k hk with ⟨hc2, hx2⟩
    constructor
    · rw [hc_at (N - k), hc1, hc2]
      ring
    · intro j i
      have h1 := hx1 j i
      have h2 := hx2 j i
      have hvs :
          simplexVertex ((a • α₁ + b • α₂) (N - k)) ((a • β₁ + b • β₂) (N - k)) j i =
            a * simplexVertex (α₁ (N - k)) (β₁ (N - k)) j i +
              b * simplexVertex (α₂ (N - k)) (β₂ (N - k)) j i := by
        rw [hvert (N - k) j]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcx := hconst (xNom (N - k) i)
      have hct := hconst (xTerm i)
      rw [Pi.add_apply, hvs]
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      simp only [Pi.add_apply] at hmul
      linarith

/-! ### 2. Trajectory Update Rules (12)--(14) -/

/-- Nominal state trajectory rollout `x_{k+1}^\circ \gets \Phi(x_k^\circ, u_k^\circ)` under the
nominal 1-step ODE solver map `\Phi` (`\label{eq:iter_update}`(c) and
`\label{eq:sample_update}`(c), `batch_bioreactor_tmpc.tex:547, 563`). -/
def iterUpdateState {nx : ℕ} (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (uUpdated : ℕ → ℝ) : ℕ → Fin nx → ℝ
  | 0 => x0
  | k + 1 => Φ (iterUpdateState Φ x0 uUpdated k) (uUpdated k)

@[simp, grind =]
theorem iterUpdateState_zero {nx : ℕ} (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (uUpdated : ℕ → ℝ) :
    iterUpdateState Φ x0 uUpdated 0 = x0 := by
  rfl

@[simp, grind =]
theorem iterUpdateState_succ {nx : ℕ} (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (uUpdated : ℕ → ℝ) (k : ℕ) :
    iterUpdateState Φ x0 uUpdated (k + 1) =
      Φ (iterUpdateState Φ x0 uUpdated k) (uUpdated k) := by
  rfl

/-- Single-step iteration update for the nominal control
`u_k^\circ \gets u_k^\circ + K_k s_k + c_k^\ast`
(`\label{eq:iter_update}`(a), `batch_bioreactor_tmpc.tex:543`). -/
def iterUpdateControl {nx : ℕ} (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) : ℝ :=
  uNom k + twoDofControl (K k) (cStar k) (s k)

theorem iterUpdateControl_def {nx : ℕ} (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) :
    iterUpdateControl uNom K s cStar k = uNom k + twoDofControl (K k) (cStar k) (s k) := by
  rfl

@[simp, grind =]
theorem iterUpdateControl_apply {nx : ℕ} (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) :
    iterUpdateControl uNom K s cStar k = uNom k + (K k ⬝ᵥ s k + cStar k) := by
  simp [iterUpdateControl]

/-- Next-sampling-instant control update
`u_k^\circ \gets u_{k+1}^\circ + K_{k+1} s_k + c_{k+1}^\ast` for `k < N` and `u_N^\circ \gets u^r`
(`\label{eq:sample_update}`(a), `batch_bioreactor_tmpc.tex:559, 566`). -/
def sampleUpdateControl {nx : ℕ} (N : ℕ) (uRef : ℝ)
    (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then uNom (k + 1) + twoDofControl (K (k + 1)) (cStar (k + 1)) (s k) else uRef

theorem sampleUpdateControl_of_lt {nx : ℕ} {N : ℕ} (uRef : ℝ)
    (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ)
    {k : ℕ} (hk : k < N) :
    sampleUpdateControl N uRef uNom K s cStar k =
      uNom (k + 1) + twoDofControl (K (k + 1)) (cStar (k + 1)) (s k) := by
  simp [sampleUpdateControl, hk]

@[simp, grind =]
theorem sampleUpdateControl_horizon {nx : ℕ} (N : ℕ) (uRef : ℝ)
    (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (s : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) :
    sampleUpdateControl N uRef uNom K s cStar N = uRef := by
  simp [sampleUpdateControl]

/-- Fallback time-shifted nominal control trajectory
`u_k^\circ \gets u_{k+1}^\circ` for `k < N` and `u_N^\circ \gets u^r`
(`\label{eq:fallback_update}`(a),(c), `batch_bioreactor_tmpc.tex:574, 578`). -/
def fallbackShiftControl (N : ℕ) (uRef : ℝ) (uNom : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then uNom (k + 1) else uRef

theorem fallbackShiftControl_def (N : ℕ) (uRef : ℝ) (uNom : ℕ → ℝ) (k : ℕ) :
    fallbackShiftControl N uRef uNom k = if k < N then uNom (k + 1) else uRef := by
  rfl

theorem fallbackShiftControl_of_lt {N : ℕ} (uRef : ℝ) (uNom : ℕ → ℝ) {k : ℕ} (hk : k < N) :
    fallbackShiftControl N uRef uNom k = uNom (k + 1) := by
  simp [fallbackShiftControl, hk]

@[simp, grind =]
theorem fallbackShiftControl_horizon (N : ℕ) (uRef : ℝ) (uNom : ℕ → ℝ) :
    fallbackShiftControl N uRef uNom N = uRef := by
  simp [fallbackShiftControl]

/-- Fallback time-shifted nominal state trajectory
`x_k^\circ \gets x_{k+1}^\circ` for `k < N` and `x_N^\circ \gets \Phi(x_N^\circ, u^r)`
(`\label{eq:fallback_update}`(b),(d), `batch_bioreactor_tmpc.tex:576, 580`). -/
def fallbackShiftState {nx : ℕ} (N : ℕ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNom : ℕ → Fin nx → ℝ) (k : ℕ) : Fin nx → ℝ :=
  if k < N then xNom (k + 1) else Φ (xNom N) uRef

theorem fallbackShiftState_def {nx : ℕ} (N : ℕ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNom : ℕ → Fin nx → ℝ) (k : ℕ) :
    fallbackShiftState N Φ uRef xNom k =
      if k < N then xNom (k + 1) else Φ (xNom N) uRef := by
  rfl

theorem fallbackShiftState_of_lt {nx : ℕ} {N : ℕ}
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNom : ℕ → Fin nx → ℝ) {k : ℕ} (hk : k < N) :
    fallbackShiftState N Φ uRef xNom k = xNom (k + 1) := by
  simp [fallbackShiftState, hk]

@[simp, grind =]
theorem fallbackShiftState_horizon {nx : ℕ} (N : ℕ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNom : ℕ → Fin nx → ℝ) :
    fallbackShiftState N Φ uRef xNom N = Φ (xNom N) uRef := by
  simp [fallbackShiftState]

/-- Shifted sequence helper `\tilde{z}_k = z_{k+1}` for `k < N` and `z_{\mathrm{tail}}`
at `k \ge N`. -/
def fallbackShiftSeq {α : Type*} (N : ℕ) (zTail : α) (z : ℕ → α) (k : ℕ) : α :=
  if k < N then z (k + 1) else zTail

theorem fallbackShiftSeq_of_lt {α : Type*} {N : ℕ} (zTail : α) (z : ℕ → α)
    {k : ℕ} (hk : k < N) :
    fallbackShiftSeq N zTail z k = z (k + 1) := by
  simp [fallbackShiftSeq, hk]

@[simp, grind =]
theorem fallbackShiftSeq_horizon {α : Type*} (N : ℕ) (zTail : α) (z : ℕ → α) :
    fallbackShiftSeq N zTail z N = zTail := by
  simp [fallbackShiftSeq]

/-- Sequential state-and-perturbation trajectory update (`\label{eq:iter_update}`(a)--(c),
`batch_bioreactor_tmpc.tex:540-549`): starting from `(x_0^{\circ,\mathrm{new}}, s_0) =
(x_0^\circ, x(t) - x_0^\circ)`, updates `u_k^{\circ,\mathrm{new}} = u_k^\circ + K_k s_k +
c_k^\ast`, `s_{k+1} = \Phi(x_k^{\circ,\mathrm{new}}, u_k^{\circ,\mathrm{new}}) - x_{k+1}^\circ`,
and `x_{k+1}^{\circ,\mathrm{new}} = \Phi(x_k^{\circ,\mathrm{new}}, u_k^{\circ,\mathrm{new}})`. -/
def iterUpdateRollout {nx : ℕ} (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xCur : Fin nx → ℝ) (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) : ℕ → (Fin nx → ℝ) × (Fin nx → ℝ)
  | 0 => (xNom 0, xCur - xNom 0)
  | k + 1 =>
    let prev := iterUpdateRollout Φ xCur xNom uNom K cStar k
    let uk := uNom k + twoDofControl (K k) (cStar k) prev.2
    let xNext := Φ prev.1 uk
    (xNext, xNext - xNom (k + 1))

/-- Updated perturbation sequence `\{s_k\}` from `\label{eq:iter_update}`(b)
(`batch_bioreactor_tmpc.tex:545`). -/
def iterUpdatePerturbation {nx : ℕ} (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xCur : Fin nx → ℝ) (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) : Fin nx → ℝ :=
  (iterUpdateRollout Φ xCur xNom uNom K cStar k).2

/-- Next-sampling-instant sequential rollout (`\label{eq:sample_update}`(a)--(c),
`batch_bioreactor_tmpc.tex:556-566`): starts at `(x(t+\delta), 0)` and updates
`u_k^{\circ,\mathrm{new}}`, `s_{k+1}`, and `x_{k+1}^{\circ,\mathrm{new}}` inductively. -/
def sampleUpdateRollout {nx : ℕ} (N : ℕ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNextCur : Fin nx → ℝ) (xNomOld : ℕ → Fin nx → ℝ) (uNomOld : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) : ℕ → (Fin nx → ℝ) × (Fin nx → ℝ)
  | 0 => (xNextCur, 0)
  | k + 1 =>
    let prev := sampleUpdateRollout N Φ uRef xNextCur xNomOld uNomOld K cStar k
    let uk := if k < N then uNomOld (k + 1) + twoDofControl (K (k + 1)) (cStar (k + 1)) prev.2
      else uRef
    let xNext := Φ prev.1 uk
    (xNext, xNext - xNomOld (k + 1))

/-- Next-sampling-instant perturbation `s_k` from `\label{eq:sample_update}`(b)
(`batch_bioreactor_tmpc.tex:561`). -/
def sampleUpdatePerturbation {nx : ℕ} (N : ℕ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNextCur : Fin nx → ℝ) (xNomOld : ℕ → Fin nx → ℝ) (uNomOld : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) : Fin nx → ℝ :=
  (sampleUpdateRollout N Φ uRef xNextCur xNomOld uNomOld K cStar k).2

/-- At every step `k`, the iteration rollout `(12)` agrees with `iterUpdateState` under the
updated control sequence `iterUpdateControl`. -/
theorem iterUpdateRollout_eq_iterUpdateState {nx : ℕ}
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xCur : Fin nx → ℝ) (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) :
    (iterUpdateRollout Φ xCur xNom uNom K cStar k).1 =
      iterUpdateState Φ (xNom 0)
        (iterUpdateControl uNom K (iterUpdatePerturbation Φ xCur xNom uNom K cStar) cStar) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Φ (iterUpdateRollout Φ xCur xNom uNom K cStar k).1
        (uNom k + twoDofControl (K k) (cStar k)
          (iterUpdateRollout Φ xCur xNom uNom K cStar k).2) =
      Φ (iterUpdateState Φ (xNom 0)
        (iterUpdateControl uNom K (iterUpdatePerturbation Φ xCur xNom uNom K cStar) cStar) k)
        (iterUpdateControl uNom K (iterUpdatePerturbation Φ xCur xNom uNom K cStar) cStar k)
    rw [ih]
    rfl

/-- At every step `k`, the sample update rollout `(13)` agrees with `iterUpdateState` starting at
`x(t + \delta)` under `sampleUpdateControl`. -/
theorem sampleUpdateRollout_eq_iterUpdateState {nx : ℕ} (N : ℕ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (xNextCur : Fin nx → ℝ) (xNomOld : ℕ → Fin nx → ℝ) (uNomOld : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (cStar : ℕ → ℝ) (k : ℕ) :
    (sampleUpdateRollout N Φ uRef xNextCur xNomOld uNomOld K cStar k).1 =
      iterUpdateState Φ xNextCur
        (sampleUpdateControl N uRef uNomOld K
          (sampleUpdatePerturbation N Φ uRef xNextCur xNomOld uNomOld K cStar) cStar) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Φ (sampleUpdateRollout N Φ uRef xNextCur xNomOld uNomOld K cStar k).1
        (if k < N then uNomOld (k + 1) + twoDofControl (K (k + 1)) (cStar (k + 1))
          (sampleUpdateRollout N Φ uRef xNextCur xNomOld uNomOld K cStar k).2
        else uRef) =
      Φ (iterUpdateState Φ xNextCur
        (sampleUpdateControl N uRef uNomOld K
          (sampleUpdatePerturbation N Φ uRef xNextCur xNomOld uNomOld K cStar) cStar) k)
        (sampleUpdateControl N uRef uNomOld K
          (sampleUpdatePerturbation N Φ uRef xNextCur xNomOld uNomOld K cStar) cStar k)
    rw [ih]
    rfl

/-! ### 3. Terminal Invariance, Fallback Recursive Feasibility, and Closed-Loop Forever -/

/-- Canonical terminal tube cross-section parameter `\alpha_{\mathrm{tail}}` computed as the
coordinatewise vertex supremum of `tubeAlphaRHS` over `s_N^j` with `c_N = 0`. -/
noncomputable def terminalShiftAlpha {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N wMinVec : Fin nx → ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) (i : Fin nx) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
    tubeAlphaRHS δ f₂ xNomN uNomN KN F₁N B₁N wMinVec 0 (simplexVertex αN βN j) i

theorem terminalShiftAlpha_def {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N wMinVec : Fin nx → ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) (i : Fin nx) :
    terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN i =
      Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
        tubeAlphaRHS δ f₂ xNomN uNomN KN F₁N B₁N wMinVec 0 (simplexVertex αN βN j) i := by
  rfl

/-- Canonical terminal tube parameter `\beta_{\mathrm{tail}}` computed as the vertex supremum of
`tubeBetaRHS` over `s_N^j` with `c_N = 0`. -/
noncomputable def terminalShiftBeta {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₂N : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
    tubeBetaRHS δ f₁ xNomN uNomN KN F₂N B₂N wMax 0 (simplexVertex αN βN j)

theorem terminalShiftBeta_def {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₂N : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN =
      Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
        tubeBetaRHS δ f₁ xNomN uNomN KN F₂N B₂N wMax 0 (simplexVertex αN βN j) := by
  rfl

/-- The canonical terminal shift `(terminalShiftAlpha, terminalShiftBeta)` satisfies
`IsVertexTubeStepFeasible` from step `N` automatically whenever `c_N = 0`. -/
theorem terminalShift_isVertexTubeStepFeasible {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsVertexTubeStepFeasible δ f₁ f₂ xNomN uNomN KN F₁N F₂N B₁N B₂N wMinVec wMax 0 αN βN
      (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
      (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) := by
  rw [isVertexTubeStepFeasible_iff]
  constructor
  · intro j i
    exact Finset.le_sup' (f := fun r : Option (Fin nx) ↦
      tubeAlphaRHS δ f₂ xNomN uNomN KN F₁N B₁N wMinVec 0 (simplexVertex αN βN r) i)
      (Finset.mem_univ j)
  · intro j
    exact Finset.le_sup' (f := fun r : Option (Fin nx) ↦
      tubeBetaRHS δ f₁ xNomN uNomN KN F₂N B₂N wMax 0 (simplexVertex αN βN r))
      (Finset.mem_univ j)

/-- Positive invariance of the terminal set `{x ∈ \mathbb{X} : x \le x_{\mathrm{term}}}` under
reference control `u^r` (`batch_bioreactor_tmpc.tex:531, 566`): whenever `x_N^\circ \in \mathbb{X}`,
`u_N^\circ \in \mathbb{U}`, `x_N^\circ + s_N^j \in \mathbb{X}`, and
`x_N^\circ + s_N^j \le x_{\mathrm{term}}` for all `j`, the terminal state-input pairs satisfy
`(x_N^\circ + s_N^j, u_N^\circ + K_N s_N^j) \in \mathbb{X} \times \mathbb{U}` and the propagated
terminal nominal state and simplex stay inside `\mathbb{X} \cap \{x : x \le x_{\mathrm{term}}\}`. -/
def IsTerminalInvariantRegime {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) : Prop :=
  xNomN ∈ X →
    uNomN ∈ U →
    (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
    (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
      IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
        Φ xNomN uRef ∈ X ∧
        (∀ j : Option (Fin nx),
          Φ xNomN uRef + simplexVertex
            (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
            (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j ∈ X) ∧
        ∀ j : Option (Fin nx), ∀ i : Fin nx,
          (Φ xNomN uRef + simplexVertex
            (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
            (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j) i ≤ xTerm i

theorem isTerminalInvariantRegime_def {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm xNomN uNomN KN
        F₁N F₂N B₁N B₂N wMinVec wMax αN βN =
      (xNomN ∈ X →
        uNomN ∈ U →
        (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
        (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
          IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
            Φ xNomN uRef ∈ X ∧
            (∀ j : Option (Fin nx),
              Φ xNomN uRef + simplexVertex
                (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
                (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j ∈ X) ∧
            ∀ j : Option (Fin nx), ∀ i : Fin nx,
              (Φ xNomN uRef + simplexVertex
                (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
                (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j) i ≤ xTerm i) := by
  rfl

@[simp, grind =]
theorem isTerminalInvariantRegime_iff {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm xNomN uNomN KN
        F₁N F₂N B₁N B₂N wMinVec wMax αN βN ↔
      (xNomN ∈ X →
        uNomN ∈ U →
        (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
        (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
          IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
            Φ xNomN uRef ∈ X ∧
            (∀ j : Option (Fin nx),
              Φ xNomN uRef + simplexVertex
                (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
                (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j ∈ X) ∧
            ∀ j : Option (Fin nx), ∀ i : Fin nx,
              (Φ xNomN uRef + simplexVertex
                (terminalShiftAlpha δ f₂ xNomN uNomN KN F₁N B₁N wMinVec αN βN)
                (terminalShiftBeta δ f₁ xNomN uNomN KN F₂N B₂N wMax αN βN) j) i ≤ xTerm i) := by
  rfl

/-- **Fallback Shift Recursive Feasibility Theorem** (`batch_bioreactor_tmpc.tex:568-586`):
Given a feasible solution `(c, \alpha, \beta)` of `\label{opt:mpc}` at time `t` with
`x_N^\circ \in \mathbb{X}`, `u_N^\circ \in \mathbb{U}`, `x_N^\circ + s_N^j \in \mathbb{X}`, and
terminal positive invariance `IsTerminalInvariantRegime`, for any disturbance `w_0 \in \mathbb{W}`
the next state `x(t + \delta)` satisfies `x(t + \delta) - x_1^\circ \in \mathbb{S}_1`, and the
fallback time-shifted trajectory `\label{eq:fallback_update}`(a)--(d) with
`(terminalShiftAlpha, terminalShiftBeta)` yields a complete `IsNominalMPCFeasible` solution
(all constraints `\label{opt:mpc}`(b)--(l)) at time `t + \delta`. -/
theorem fallbackShift_recursive_feasibility {nx : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (pIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) (uNextPrev : ℝ) (w0 : Fin nx → ℝ)
    (hf₁_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) i))
    (hf₂_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) i))
    (hf₁_lb : IsFirstOrderLowerBound δ f₁ (xNom 0) (uNom 0) (K 0) (F₁ 0) (B₁ 0))
    (hf₂_lb : IsFirstOrderLowerBound δ f₂ (xNom 0) (uNom 0) (K 0) (F₂ 0) (B₂ 0))
    (hw0_min : ∀ i : Fin nx, wMinVec i ≤ w0 i) (hw0_max : ∑ i : Fin nx, w0 i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N,
      IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
        wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm xNom c α β)
    (hxNomN : xNom N ∈ X) (huNomN : uNom N ∈ U)
    (hXTerm : ∀ j : Option (Fin nx), xNom N + simplexVertex (α N) (β N) j ∈ X)
    (hinv : IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm (xNom N) (uNom N) (K N)
      (F₁ N) (F₂ N) (B₁ N) (B₂ N) wMinVec wMax (α N) (β N)) :
    let xNext := xNom 1 + dcPerturbationStep δ f₁ f₂ (xNom 0) (uNom 0) (xCur - xNom 0)
      (twoDofControl (K 0) (c 0) (xCur - xNom 0)) w0
    let αTail := terminalShiftAlpha δ f₂ (xNom N) (uNom N) (K N) (F₁ N) (B₁ N) wMinVec (α N) (β N)
    let βTail := terminalShiftBeta δ f₁ (xNom N) (uNom N) (K N) (F₂ N) (B₂ N) wMax (α N) (β N)
    let xNom' := fallbackShiftState N Φ uRef xNom
    let uNom' := fallbackShiftControl N uRef uNom
    let K' := fun k ↦ K (k + 1)
    let F₁' := fun k ↦ F₁ (k + 1)
    let F₂' := fun k ↦ F₂ (k + 1)
    let B₁' := fun k ↦ B₁ (k + 1)
    let B₂' := fun k ↦ B₂ (k + 1)
    let c' := fallbackShiftSeq N 0 c
    let α' := fallbackShiftSeq N αTail α
    let β' := fallbackShiftSeq N βTail β
    ∃ lx' lu' : ℕ → ℝ,
      IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom' uNom' K' F₁' F₂' B₁' B₂'
        wMinVec wMax xNext uNextPrev xTerm c' α' β' lx' lu' := by
  intro xNext αTail βTail xNom' uNom' K' F₁' F₂' B₁' B₂' c' α' β'
  have hs0 : xCur - xNom 0 ∈ simplexTube (α 0) (β 0) :=
    (initial_perturbation_mem_simplexTube xCur (xNom 0) (α 0) (β 0)).mp hinit
  have h0lt : 0 < N := hN
  have htube0 := (isVertexTubeStepFeasible_iff δ f₁ f₂ (xNom 0) (uNom 0) (K 0) (F₁ 0) (F₂ 0)
    (B₁ 0) (B₂ 0) wMinVec wMax (c 0) (α 0) (β 0) (α 1) (β 1)).mp (htube 0 h0lt)
  have hxNext : xNext - xNom 1 ∈ simplexTube (α 1) (β 1) := by
    have hstep := simplexTube_step_of_vertex_constraints hδ f₁ f₂ (xNom 0) (uNom 0) (K 0)
      (F₁ 0) (F₂ 0) (B₁ 0) (B₂ 0) wMinVec wMax (c 0) hf₁_conv hf₂_conv hf₁_lb hf₂_lb
      hs0 hw0_min hw0_max htube0.1 htube0.2
    have heq : xNext - xNom 1 =
        dcPerturbationStep δ f₁ f₂ (xNom 0) (uNom 0) (xCur - xNom 0)
          (twoDofControl (K 0) (c 0) (xCur - xNom 0)) w0 := by
      simp only [xNext]
      exact add_sub_cancel_left _ _
    rwa [heq]
  rw [isTerminalWindowFeasible_iff] at hterm
  have hcN : c N = 0 := by
    have h0 := (hterm 0 (Nat.zero_le Nterm)).1
    simpa using h0
  have hterm0 :
      ∀ j : Option (Fin nx), ∀ i : Fin nx,
        (xNom N + simplexVertex (α N) (β N) j) i ≤ xTerm i := by
    simpa using (hterm 0 (Nat.zero_le Nterm)).2
  obtain ⟨hxuN, _, _, htermTail⟩ := hinv hxNomN huNomN hXTerm hterm0
  have hinit' : IsInitialTubeFeasible xNext (xNom' 0) (α' 0) (β' 0) := by
    simp only [xNom', α', β', fallbackShiftState, fallbackShiftSeq, h0lt, ↓reduceIte, zero_add]
    exact (initial_perturbation_mem_simplexTube xNext (xNom 1) (α 1) (β 1)).mpr hxNext
  have hxu' : ∀ k < N,
      IsVertexStateInputFeasible X U (xNom' k) (uNom' k) (K' k) (c' k) (α' k) (β' k) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, ↓reduceIte, K']
      exact hxu (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, ↓reduceIte, K', hk_eq, hcN]
      exact hxuN
  have htube' : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom' k) (uNom' k) (K' k) (F₁' k) (F₂' k)
        (B₁' k) (B₂' k) wMinVec wMax (c' k) (α' k) (β' k) (α' (k + 1)) (β' (k + 1)) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, hk1, ↓reduceIte, K', F₁', F₂', B₁', B₂']
      exact htube (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, hk_eq, lt_irrefl, ↓reduceIte, K', F₁', F₂', B₁', B₂', hcN]
      exact terminalShift_isVertexTubeStepFeasible δ f₁ f₂ (xNom N) (uNom N) (K N)
        (F₁ N) (F₂ N) (B₁ N) (B₂ N) wMinVec wMax (α N) (β N)
  have hterm' : IsTerminalWindowFeasible N Nterm xTerm xNom' c' α' β' := by
    rw [isTerminalWindowFeasible_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, xNom', c', α', β', fallbackShiftState, fallbackShiftSeq,
        lt_irrefl, ↓reduceIte]
      exact ⟨trivial, htermTail⟩
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsub_lt : N - k < N := Nat.sub_lt h0lt hk_pos
      have hidx : N - k + 1 = N - (k - 1) := by omega
      have hkm1 : k - 1 ≤ Nterm := Nat.le_trans (Nat.sub_le k 1) hk
      simp only [xNom', c', α', β', fallbackShiftState, fallbackShiftSeq, hsub_lt, ↓reduceIte,
        hidx]
      exact hterm (k - 1) hkm1
  exact isNominalMPCFeasible_of_core N Nterm pIdx X U δ f₁ f₂ xNom' uNom' K' F₁' F₂' B₁' B₂'
    wMinVec wMax xNext uNextPrev xTerm c' α' β' hinit' hxu' htube' hterm'

/-- **Initialization at `t = 0`** (`batch_bioreactor_tmpc.tex:587`):
Setting `x_0^\circ = x(0)`, `u_k^\circ = u^r`, `c_k^\ast = 0`, and computing
`\{x_k^\circ\}_{k=1:N}` via `iterUpdateState` satisfies `x_0^\circ = x(0)` and the initial
simplex containment `s_0 = x(0) - x_0^\circ = 0 \in \mathbb{S}(0, 0)`. -/
theorem initNominalTraj_at_zero {nx : ℕ}
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (x0 : Fin nx → ℝ) (uRef : ℝ) :
    let xNom0 := iterUpdateState Φ x0 (fun _ ↦ uRef)
    xNom0 0 = x0 ∧ IsInitialTubeFeasible x0 (xNom0 0) 0 0 := by
  refine ⟨rfl, ?_⟩
  rw [isInitialTubeFeasible_iff]
  simp [iterUpdateState_zero]

private structure NominalClosedLoopState (nx : ℕ) where
  xCur : Fin nx → ℝ
  xNom : ℕ → Fin nx → ℝ
  uNom : ℕ → ℝ
  c : ℕ → ℝ
  α : ℕ → Fin nx → ℝ
  β : ℕ → ℝ

private noncomputable def nominalClosedLoopStep {nx : ℕ} (N : ℕ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (w : ℕ → Fin nx → ℝ) (n : ℕ) (st : NominalClosedLoopState nx) : NominalClosedLoopState nx :=
  let KN := Kfn (st.xNom N) (st.uNom N)
  let F₁N := F₁fn (st.xNom N) (st.uNom N)
  let F₂N := F₂fn (st.xNom N) (st.uNom N)
  let B₁N := B₁fn (st.xNom N) (st.uNom N)
  let B₂N := B₂fn (st.xNom N) (st.uNom N)
  let αTail := terminalShiftAlpha δ f₂ (st.xNom N) (st.uNom N) KN F₁N B₁N wMinVec (st.α N) (st.β N)
  let βTail := terminalShiftBeta δ f₁ (st.xNom N) (st.uNom N) KN F₂N B₂N wMax (st.α N) (st.β N)
  { xCur := st.xNom 1 + dcPerturbationStep δ f₁ f₂ (st.xNom 0) (st.uNom 0)
      (st.xCur - st.xNom 0)
      (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) (w n)
    xNom := fallbackShiftState N Φ uRef st.xNom
    uNom := fallbackShiftControl N uRef st.uNom
    c := fallbackShiftSeq N 0 st.c
    α := fallbackShiftSeq N αTail st.α
    β := fallbackShiftSeq N βTail st.β }

private lemma nominal_closedLoop_step_feasible {nx : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    {uRef : ℝ} (huRef : uRef ∈ U) (xTerm : Fin nx → ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (hf₁_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₁_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₁ xNom uNom (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom))
    (hf₂_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₂ xNom uNom (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom))
    (hinv : ∀ xNomN αN βN,
      IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm xNomN uRef (Kfn xNomN uRef)
        (F₁fn xNomN uRef) (F₂fn xNomN uRef) (B₁fn xNomN uRef) (B₂fn xNomN uRef)
        wMinVec wMax αN βN)
    {w : Fin nx → ℝ} (hw_min : ∀ i, wMinVec i ≤ w i) (hw_max : ∑ i, w i ≤ wMax)
    (st : NominalClosedLoopState nx)
    (hinit : IsInitialTubeFeasible st.xCur (st.xNom 0) (st.α 0) (st.β 0))
    (hxu : ∀ k < N,
      IsVertexStateInputFeasible X U (st.xNom k) (st.uNom k)
        (Kfn (st.xNom k) (st.uNom k)) (st.c k) (st.α k) (st.β k))
    (htube : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (st.xNom k) (st.uNom k)
        (Kfn (st.xNom k) (st.uNom k)) (F₁fn (st.xNom k) (st.uNom k))
        (F₂fn (st.xNom k) (st.uNom k)) (B₁fn (st.xNom k) (st.uNom k))
        (B₂fn (st.xNom k) (st.uNom k)) wMinVec wMax (st.c k) (st.α k) (st.β k)
        (st.α (k + 1)) (st.β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm st.xNom st.c st.α st.β)
    (hxNomN : st.xNom N ∈ X) (huNomN : st.uNom N = uRef)
    (hXTerm : ∀ j : Option (Fin nx), st.xNom N + simplexVertex (st.α N) (st.β N) j ∈ X) :
    let αTail := terminalShiftAlpha δ f₂ (st.xNom N) (st.uNom N) (Kfn (st.xNom N) (st.uNom N))
      (F₁fn (st.xNom N) (st.uNom N)) (B₁fn (st.xNom N) (st.uNom N)) wMinVec (st.α N) (st.β N)
    let βTail := terminalShiftBeta δ f₁ (st.xNom N) (st.uNom N) (Kfn (st.xNom N) (st.uNom N))
      (F₂fn (st.xNom N) (st.uNom N)) (B₂fn (st.xNom N) (st.uNom N)) wMax (st.α N) (st.β N)
    let xNext := st.xNom 1 + dcPerturbationStep δ f₁ f₂ (st.xNom 0) (st.uNom 0)
      (st.xCur - st.xNom 0)
      (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) w
    let xNom' := fallbackShiftState N Φ uRef st.xNom
    let uNom' := fallbackShiftControl N uRef st.uNom
    let c' := fallbackShiftSeq N 0 st.c
    let α' := fallbackShiftSeq N αTail st.α
    let β' := fallbackShiftSeq N βTail st.β
    IsInitialTubeFeasible xNext (xNom' 0) (α' 0) (β' 0) ∧
      (∀ k < N,
        IsVertexStateInputFeasible X U (xNom' k) (uNom' k)
          (Kfn (xNom' k) (uNom' k)) (c' k) (α' k) (β' k)) ∧
      (∀ k < N,
        IsVertexTubeStepFeasible δ f₁ f₂ (xNom' k) (uNom' k)
          (Kfn (xNom' k) (uNom' k)) (F₁fn (xNom' k) (uNom' k))
          (F₂fn (xNom' k) (uNom' k)) (B₁fn (xNom' k) (uNom' k))
          (B₂fn (xNom' k) (uNom' k)) wMinVec wMax (c' k) (α' k) (β' k)
          (α' (k + 1)) (β' (k + 1))) ∧
      IsTerminalWindowFeasible N Nterm xTerm xNom' c' α' β' ∧
      xNom' N ∈ X ∧
      uNom' N = uRef ∧
      ∀ j : Option (Fin nx), xNom' N + simplexVertex (α' N) (β' N) j ∈ X := by
  intro αTail βTail xNext xNom' uNom' c' α' β'
  have hs0 := (initial_perturbation_mem_simplexTube st.xCur (st.xNom 0) (st.α 0) (st.β 0)).mp hinit
  have htube0 := (isVertexTubeStepFeasible_iff δ f₁ f₂ (st.xNom 0) (st.uNom 0)
    (Kfn (st.xNom 0) (st.uNom 0)) (F₁fn (st.xNom 0) (st.uNom 0))
    (F₂fn (st.xNom 0) (st.uNom 0)) (B₁fn (st.xNom 0) (st.uNom 0))
    (B₂fn (st.xNom 0) (st.uNom 0)) wMinVec wMax (st.c 0) (st.α 0) (st.β 0)
    (st.α 1) (st.β 1)).mp (htube 0 hN)
  have hstep := simplexTube_step_of_vertex_constraints hδ f₁ f₂ (st.xNom 0) (st.uNom 0)
    (Kfn (st.xNom 0) (st.uNom 0)) (F₁fn (st.xNom 0) (st.uNom 0))
    (F₂fn (st.xNom 0) (st.uNom 0)) (B₁fn (st.xNom 0) (st.uNom 0))
    (B₂fn (st.xNom 0) (st.uNom 0)) wMinVec wMax (st.c 0)
    (hf₁_conv _ _ _ _) (hf₂_conv _ _ _ _) (hf₁_lb _ _) (hf₂_lb _ _)
    hs0 hw_min hw_max htube0.1 htube0.2
  have hxNext : xNext - st.xNom 1 ∈ simplexTube (st.α 1) (st.β 1) := by
    have heq : xNext - st.xNom 1 = dcPerturbationStep δ f₁ f₂ (st.xNom 0) (st.uNom 0)
        (st.xCur - st.xNom 0)
        (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) w := by
      simp only [xNext]; exact add_sub_cancel_left _ _
    rwa [heq]
  rw [isTerminalWindowFeasible_iff] at hterm
  have hcN : st.c N = 0 := by simpa using (hterm 0 (Nat.zero_le Nterm)).1
  have hterm0 : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      (st.xNom N + simplexVertex (st.α N) (st.β N) j) i ≤ xTerm i := by
    simpa using (hterm 0 (Nat.zero_le Nterm)).2
  have hinvN : IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm (st.xNom N) (st.uNom N)
      (Kfn (st.xNom N) (st.uNom N)) (F₁fn (st.xNom N) (st.uNom N))
      (F₂fn (st.xNom N) (st.uNom N)) (B₁fn (st.xNom N) (st.uNom N))
      (B₂fn (st.xNom N) (st.uNom N)) wMinVec wMax (st.α N) (st.β N) := by
    rw [huNomN]
    exact hinv (st.xNom N) (st.α N) (st.β N)
  obtain ⟨hxuN, hxNomNext, hXTermNext, htermTail⟩ :=
    hinvN hxNomN (huNomN ▸ huRef) hXTerm hterm0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0lt : 0 < N := hN
    simp only [xNom', α', β', fallbackShiftState, fallbackShiftSeq, h0lt, ↓reduceIte, zero_add]
    exact (initial_perturbation_mem_simplexTube xNext (st.xNom 1) (st.α 1) (st.β 1)).mpr hxNext
  · intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, ↓reduceIte]
      exact hxu (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, ↓reduceIte, hk_eq, hcN]
      exact hxuN
  · intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, hk1, ↓reduceIte]
      exact htube (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β', fallbackShiftState, fallbackShiftControl,
        fallbackShiftSeq, hk, hk_eq, lt_irrefl, ↓reduceIte, hcN]
      exact terminalShift_isVertexTubeStepFeasible δ f₁ f₂ (st.xNom N) (st.uNom N)
        (Kfn (st.xNom N) (st.uNom N)) (F₁fn (st.xNom N) (st.uNom N))
        (F₂fn (st.xNom N) (st.uNom N)) (B₁fn (st.xNom N) (st.uNom N))
        (B₂fn (st.xNom N) (st.uNom N)) wMinVec wMax (st.α N) (st.β N)
  · rw [isTerminalWindowFeasible_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, xNom', c', α', β', fallbackShiftState, fallbackShiftSeq,
        lt_irrefl, ↓reduceIte]
      exact ⟨trivial, htermTail⟩
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsub_lt : N - k < N := Nat.sub_lt hN hk_pos
      have hidx : N - k + 1 = N - (k - 1) := by omega
      have hkm1 : k - 1 ≤ Nterm := Nat.le_trans (Nat.sub_le k 1) hk
      simp only [xNom', c', α', β', fallbackShiftState, fallbackShiftSeq, hsub_lt, ↓reduceIte, hidx]
      exact hterm (k - 1) hkm1
  · simp only [xNom', fallbackShiftState_horizon]
    exact hxNomNext
  · simp only [uNom', fallbackShiftControl_horizon]
  · simp only [xNom', α', β', fallbackShiftState_horizon, fallbackShiftSeq_horizon]
    exact hXTermNext

/-- **Infinite-Horizon Recursive Feasibility from `t = 0` Feasibility**
(`batch_bioreactor_tmpc.tex:585-591`):
If `\label{opt:mpc}` is feasible at `t = 0` with `x_N^\circ \in \mathbb{X}`, `u_N^\circ = u^r`,
`x_N^\circ + s_N^j \in \mathbb{X}`, and terminal positive invariance on
`{x \in \mathbb{X} : x \le x_{\mathrm{term}}}`, then under the closed-loop fallback update and
disturbances `w_n \in \mathbb{W}`, there exists an infinite sequence of nominal trajectories and
feasible solutions `(c_n, \alpha_n, \beta_n, l_{x,n}, l_{u,n})` of `\label{opt:mpc}`(b)--(l) for
all `n \ge 0` whose closed-loop states and inputs satisfy `(x_n, u_n) \in \mathbb{X} \times
\mathbb{U}` for every `n \in \mathbb{N}`. -/
theorem nominal_mpc_feasible_all_steps_of_feasible_init {nx : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (pIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    {uRef : ℝ} (huRef : uRef ∈ U) (xTerm : Fin nx → ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (hf₁_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₁_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₁ xNom uNom (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom))
    (hf₂_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₂ xNom uNom (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom))
    (hinv : ∀ xNomN αN βN,
      IsTerminalInvariantRegime X U δ f₁ f₂ Φ uRef xTerm xNomN uRef (Kfn xNomN uRef)
        (F₁fn xNomN uRef) (F₂fn xNomN uRef) (B₁fn xNomN uRef) (B₂fn xNomN uRef)
        wMinVec wMax αN βN)
    (x0 : Fin nx → ℝ) (xNom0 : ℕ → Fin nx → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
    (c0 : ℕ → ℝ) (α0 : ℕ → Fin nx → ℝ) (β0 lx0 lu0 : ℕ → ℝ)
    (hfeas0 : IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom0 uNom0
      (fun k ↦ Kfn (xNom0 k) (uNom0 k))
      (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
      (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
      wMinVec wMax x0 uInitPrev xTerm c0 α0 β0 lx0 lu0)
    (hxNom0N : xNom0 N ∈ X) (huNom0N : uNom0 N = uRef)
    (hX0N : ∀ j : Option (Fin nx), xNom0 N + simplexVertex (α0 N) (β0 N) j ∈ X)
    (w : ℕ → Fin nx → ℝ)
    (hw_min : ∀ n i, wMinVec i ≤ w n i) (hw_max : ∀ n, ∑ i, w n i ≤ wMax) :
    ∃ (xState : ℕ → Fin nx → ℝ) (xNom : ℕ → ℕ → Fin nx → ℝ)
      (uNom : ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℝ) (α : ℕ → ℕ → Fin nx → ℝ)
      (β lx lu : ℕ → ℕ → ℝ),
      xState 0 = x0 ∧
      (∀ n, xState (n + 1) = xNom n 1 + dcPerturbationStep δ f₁ f₂ (xNom n 0) (uNom n 0)
        (xState n - xNom n 0)
        (twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0) (xState n - xNom n 0)) (w n)) ∧
      (∀ n,
        let uPrev := if n = 0 then uInitPrev
          else uNom (n - 1) 0 + twoDofControl (Kfn (xNom (n - 1) 0) (uNom (n - 1) 0))
            (c (n - 1) 0) (xState (n - 1) - xNom (n - 1) 0)
        IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ (xNom n) (uNom n)
          (fun k ↦ Kfn (xNom n k) (uNom n k))
          (fun k ↦ F₁fn (xNom n k) (uNom n k)) (fun k ↦ F₂fn (xNom n k) (uNom n k))
          (fun k ↦ B₁fn (xNom n k) (uNom n k)) (fun k ↦ B₂fn (xNom n k) (uNom n k))
          wMinVec wMax (xState n) uPrev xTerm (c n) (α n) (β n) (lx n) (lu n) ∧
        xState n ∈ X ∧
        uNom n 0 + twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0)
          (xState n - xNom n 0) ∈ U) := by
  let seq : ℕ → NominalClosedLoopState nx :=
    Nat.rec { xCur := x0, xNom := xNom0, uNom := uNom0, c := c0, α := α0, β := β0 }
      (nominalClosedLoopStep N δ f₁ f₂ Φ uRef Kfn F₁fn F₂fn B₁fn B₂fn wMinVec wMax w)
  have hcore : ∀ n : ℕ,
      IsInitialTubeFeasible (seq n).xCur ((seq n).xNom 0) ((seq n).α 0) ((seq n).β 0) ∧
      (∀ k < N, IsVertexStateInputFeasible X U ((seq n).xNom k) ((seq n).uNom k)
        (Kfn ((seq n).xNom k) ((seq n).uNom k)) ((seq n).c k) ((seq n).α k) ((seq n).β k)) ∧
      (∀ k < N, IsVertexTubeStepFeasible δ f₁ f₂ ((seq n).xNom k) ((seq n).uNom k)
        (Kfn ((seq n).xNom k) ((seq n).uNom k)) (F₁fn ((seq n).xNom k) ((seq n).uNom k))
        (F₂fn ((seq n).xNom k) ((seq n).uNom k)) (B₁fn ((seq n).xNom k) ((seq n).uNom k))
        (B₂fn ((seq n).xNom k) ((seq n).uNom k)) wMinVec wMax
        ((seq n).c k) ((seq n).α k) ((seq n).β k) ((seq n).α (k + 1)) ((seq n).β (k + 1))) ∧
      IsTerminalWindowFeasible N Nterm xTerm (seq n).xNom (seq n).c (seq n).α (seq n).β ∧
      (seq n).xNom N ∈ X ∧
      (seq n).uNom N = uRef ∧
      ∀ j : Option (Fin nx), (seq n).xNom N + simplexVertex ((seq n).α N) ((seq n).β N) j ∈ X := by
    intro n
    induction n with
    | zero =>
      rw [isNominalMPCFeasible_def] at hfeas0
      rcases hfeas0 with ⟨hxu0, htube0, _, _, _, hinit0, hterm0⟩
      exact ⟨hinit0, hxu0, htube0, hterm0, hxNom0N, huNom0N, hX0N⟩
    | succ n ih =>
      exact nominal_closedLoop_step_feasible hN hNterm hδ f₁ f₂ Φ huRef xTerm Kfn F₁fn F₂fn
        B₁fn B₂fn wMinVec wMax hf₁_conv hf₂_conv hf₁_lb hf₂_lb hinv
        (hw_min n) (hw_max n) (seq n) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
        ih.2.2.2.2.1 ih.2.2.2.2.2.1 ih.2.2.2.2.2.2
  have hfull : ∀ n : ℕ, ∃ lx lu : ℕ → ℝ,
      let uPrev := if n = 0 then uInitPrev
        else (seq (n - 1)).uNom 0 +
          twoDofControl (Kfn ((seq (n - 1)).xNom 0) ((seq (n - 1)).uNom 0))
            ((seq (n - 1)).c 0) ((seq (n - 1)).xCur - (seq (n - 1)).xNom 0)
      IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ (seq n).xNom (seq n).uNom
        (fun k ↦ Kfn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ F₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ F₂fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ B₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ B₂fn ((seq n).xNom k) ((seq n).uNom k))
        wMinVec wMax (seq n).xCur uPrev xTerm (seq n).c (seq n).α (seq n).β lx lu := by
    intro n
    exact isNominalMPCFeasible_of_core N Nterm pIdx X U δ f₁ f₂ (seq n).xNom (seq n).uNom
      (fun k ↦ Kfn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ F₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ F₂fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ B₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ B₂fn ((seq n).xNom k) ((seq n).uNom k))
      wMinVec wMax (seq n).xCur _ xTerm (seq n).c (seq n).α (seq n).β
      (hcore n).1 (hcore n).2.1 (hcore n).2.2.1 (hcore n).2.2.2.1
  refine ⟨fun n ↦ (seq n).xCur, fun n ↦ (seq n).xNom, fun n ↦ (seq n).uNom,
    fun n ↦ (seq n).c, fun n ↦ (seq n).α, fun n ↦ (seq n).β,
    fun n ↦ (hfull n).choose, fun n ↦ (hfull n).choose_spec.choose,
    rfl, fun _ ↦ rfl, fun n ↦ ⟨(hfull n).choose_spec.choose_spec, ?_⟩⟩
  exact nominal_mpc_closed_loop_step_constraints hX hU (hcore n).1 ((hcore n).2.1 0 hN)

/-- **Closed-Loop Constraint Satisfaction for All Time Steps `n \ge 0`**
(`batch_bioreactor_tmpc.tex:585-591`):
If any closed-loop DC-TMPC execution yields a feasible solution `(11b)`, `(11i)--(11j)` at each
sampling instant `t = n \delta`, then `(x(n\delta), u(n\delta)) \in \mathbb{X} \times \mathbb{U}`
for every `n \in \mathbb{N}`. -/
theorem nominal_mpc_closed_loop_forever {nx : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    (xState : ℕ → Fin nx → ℝ)
    (xNom : ℕ → ℕ → Fin nx → ℝ) (uNom : ℕ → ℕ → ℝ) (K : ℕ → ℕ → Fin nx → ℝ)
    (c : ℕ → ℕ → ℝ) (α : ℕ → ℕ → Fin nx → ℝ) (β : ℕ → ℕ → ℝ)
    (hinit : ∀ n : ℕ, IsInitialTubeFeasible (xState n) (xNom n 0) (α n 0) (β n 0))
    (hxu : ∀ n : ℕ, ∀ k < N,
      IsVertexStateInputFeasible X U (xNom n k) (uNom n k) (K n k) (c n k) (α n k) (β n k)) :
    ∀ n : ℕ,
      xState n ∈ X ∧
        uNom n 0 + twoDofControl (K n 0) (c n 0) (xState n - xNom n 0) ∈ U :=
  fun n ↦ nominal_mpc_closed_loop_step_constraints hX hU (hinit n) (hxu n 0 hN)

end Papers.arxiv_2502_01488
