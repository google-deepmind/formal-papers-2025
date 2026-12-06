module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2502_00248.NNControl

/-!
# Region of Attraction Invariance, Falsification, and Closed-Loop NN Stability

Positive invariance, maximality, topological neighborhood-falsification shrinkage, closed-loop
continuity, and end-to-end closed-loop neural-network stability on the region of attraction
$\Phi(r) = \{x \in \mathcal{X} \mid \forall k \in \mathbb{N},\, \psi^k(x) \in \mathcal{X}\}$. All
results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00248.regionOfAttraction_subset`,
  `Papers.arxiv_2502_00248.equilibrium_mem_regionOfAttraction`,
  `Papers.arxiv_2502_00248.isPositiveInvariantSet_regionOfAttraction`,
  `Papers.arxiv_2502_00248.isGreatest_regionOfAttraction`, and
  `Papers.arxiv_2502_00248.forall_mem_of_mem_regionOfAttraction`: subset inclusion, equilibrium
  containment, positive invariance, greatest-invariant-set characterization, and trajectory
  containment in $\mathcal{X}$.
- `Papers.arxiv_2502_00248.not_mem_regionOfAttraction_of_exit`,
  `Papers.arxiv_2502_00248.exists_isOpen_disjoint_regionOfAttraction_of_exit`, and
  `Papers.arxiv_2502_00248.regionOfAttraction_falsification_shrink`: finite-time exit
  falsification and open-neighborhood shrinkage of candidate region-of-attraction estimates.
- `Papers.arxiv_2502_00248.continuous_annClosedLoopStep` and
  `Papers.arxiv_2502_00248.annControl_stability_on_regionOfAttraction`: continuity of the
  `NeuralNetwork.ANN` closed-loop transition map and end-to-end closed-loop Lyapunov stability and
  ultimate tracking-error convergence from initial states in $\Phi(r)$.

## Source correspondence

- `main.tex:693-704` (Section 5.2, Eq. (29)): `regionOfAttraction_subset`,
  `equilibrium_mem_regionOfAttraction`, `isPositiveInvariantSet_regionOfAttraction`,
  `isGreatest_regionOfAttraction`, `forall_mem_of_mem_regionOfAttraction`.
- `main.tex:705-712`: `not_mem_regionOfAttraction_of_exit`,
  `exists_isOpen_disjoint_regionOfAttraction_of_exit`, `regionOfAttraction_falsification_shrink`,
  `continuous_annClosedLoopStep`.
- `main.tex:524-635, 693-702` (Theorem 3, Eq. (29)):
  `annControl_stability_on_regionOfAttraction`.

## Formalization Notes

See `README.md#formalization-notes` for the cross-step optimality feasibility condition
inherited by `annControl_stability_on_regionOfAttraction` when $P^\ast(t)$ varies with time.
-/

namespace Papers.arxiv_2502_00248

open scoped Matrix

public section

/-! ### Region of Attraction Invariance, Maximality, and Falsification -/

/-- The region of attraction $\Phi(r)$ is contained in the operating region $\mathcal{X}$. -/
theorem regionOfAttraction_subset {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (𝒳 : Set (Fin n → ℝ)) :
    regionOfAttraction ψ 𝒳 ⊆ 𝒳 := by
  intro x hx
  exact ((mem_regionOfAttraction_iff ψ 𝒳 x).mp hx).1

/-- Any steady-state equilibrium $\bar{x}_r \in \mathcal{X}$ fixed by the closed-loop transition
map $\psi$ belongs to the region of attraction `regionOfAttraction ψ 𝒳`. -/
theorem equilibrium_mem_regionOfAttraction {n : ℕ} {ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {𝒳 : Set (Fin n → ℝ)} {xr : Fin n → ℝ} (hxr : xr ∈ 𝒳) (hfix : ψ xr = xr) :
    xr ∈ regionOfAttraction ψ 𝒳 := by
  rw [mem_regionOfAttraction_iff]
  refine ⟨hxr, fun k ↦ ?_⟩
  have hk : (ψ^[k]) xr = xr := by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hk]
  exact hxr

/-- The region of attraction `regionOfAttraction ψ 𝒳` is a positively invariant set inside the
operating region $\mathcal{X}$ under the closed-loop map $\psi$. -/
theorem isPositiveInvariantSet_regionOfAttraction {n : ℕ}
    (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (𝒳 : Set (Fin n → ℝ)) :
    Dynamics.IsPositiveInvariantSet ψ 𝒳 (regionOfAttraction ψ 𝒳) := by
  rw [Dynamics.isPositiveInvariantSet_iff]
  refine ⟨regionOfAttraction_subset ψ 𝒳, fun x hx ↦ ?_⟩
  have hmem := (mem_regionOfAttraction_iff ψ 𝒳 x).mp hx
  rw [mem_regionOfAttraction_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa only [Function.iterate_one] using hmem.2 1
  · rw [← Function.iterate_succ_apply]
    exact hmem.2 (k + 1)

/-- `regionOfAttraction ψ 𝒳` is the greatest positively invariant subset of the operating region
$\mathcal{X}$ under $\psi$. -/
theorem isGreatest_regionOfAttraction {n : ℕ}
    (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (𝒳 : Set (Fin n → ℝ)) :
    IsGreatest {Ω : Set (Fin n → ℝ) | Dynamics.IsPositiveInvariantSet ψ 𝒳 Ω}
      (regionOfAttraction ψ 𝒳) := by
  refine ⟨isPositiveInvariantSet_regionOfAttraction ψ 𝒳, fun Ω hΩ x hx ↦ ?_⟩
  obtain ⟨hΩ_sub, hΩ_step⟩ := Dynamics.isPositiveInvariantSet_iff.mp hΩ
  have hiter : ∀ k : ℕ, (ψ^[k]) x ∈ Ω := by
    intro k
    induction k with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hΩ_step _ ih
  rw [mem_regionOfAttraction_iff]
  exact ⟨hΩ_sub hx, fun k ↦ hΩ_sub (hiter k)⟩

/-- Any state $\tilde{x}$ whose closed-loop trajectory exits $\mathcal{X}$ at some finite step
$t \in \mathbb{N}$ does not belong to `regionOfAttraction ψ 𝒳`. -/
theorem not_mem_regionOfAttraction_of_exit {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {𝒳 : Set (Fin n → ℝ)} {xtilde : Fin n → ℝ}
    (hexit : ∃ t : ℕ, (ψ^[t]) xtilde ∉ 𝒳) :
    xtilde ∉ regionOfAttraction ψ 𝒳 := by
  rintro hx
  obtain ⟨t, ht⟩ := hexit
  exact ht (((mem_regionOfAttraction_iff ψ 𝒳 xtilde).mp hx).2 t)

/-- Topological neighborhood falsification of the region of attraction: when the operating region
$\mathcal{X}$ is closed and the closed-loop transition map $\psi$ is continuous, any state
$\tilde{x}$ whose trajectory exits $\mathcal{X}$ admits an open neighborhood completely disjoint
from `regionOfAttraction ψ 𝒳`. -/
theorem exists_isOpen_disjoint_regionOfAttraction_of_exit {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {𝒳 : Set (Fin n → ℝ)} {xtilde : Fin n → ℝ}
    (hclosed : IsClosed 𝒳) (hcont : Continuous ψ)
    (hexit : ∃ t : ℕ, (ψ^[t]) xtilde ∉ 𝒳) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ xtilde ∈ U ∧ Disjoint U (regionOfAttraction ψ 𝒳) := by
  obtain ⟨t, ht⟩ := hexit
  refine ⟨(ψ^[t]) ⁻¹' 𝒳ᶜ, hclosed.isOpen_compl.preimage (hcont.iterate t), ht, ?_⟩
  exact Set.disjoint_left.mpr fun y hyU hyRoA ↦
    hyU (((mem_regionOfAttraction_iff ψ 𝒳 y).mp hyRoA).2 t)

/-- Iterative neighborhood-removal shrinkage step of the region-of-attraction falsification
procedure: given any candidate outer estimate `cand` containing `regionOfAttraction ψ 𝒳` and a
point `xtilde` whose trajectory exits a closed operating region `𝒳` under continuous `ψ`, there is
an open neighborhood `U` of `xtilde` such that `regionOfAttraction ψ 𝒳 ⊆ cand \ U`. -/
theorem regionOfAttraction_falsification_shrink {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {𝒳 cand : Set (Fin n → ℝ)} {xtilde : Fin n → ℝ}
    (hclosed : IsClosed 𝒳) (hcont : Continuous ψ)
    (hcand : regionOfAttraction ψ 𝒳 ⊆ cand)
    (hexit : ∃ t : ℕ, (ψ^[t]) xtilde ∉ 𝒳) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ xtilde ∈ U ∧ regionOfAttraction ψ 𝒳 ⊆ cand \ U := by
  obtain ⟨U, hUopen, hxU, hdisj⟩ :=
    exists_isOpen_disjoint_regionOfAttraction_of_exit hclosed hcont hexit
  exact ⟨U, hUopen, hxU, fun y hy ↦ ⟨hcand hy, Set.disjoint_right.mp hdisj hy⟩⟩

/-- Any trajectory initialized inside `regionOfAttraction ψ 𝒳` and evolving under $x(t+1) =
\psi(x(t))$ remains inside the operating region $\mathcal{X}$ for all $t \in \mathbb{N}$. -/
theorem forall_mem_of_mem_regionOfAttraction {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {𝒳 : Set (Fin n → ℝ)} {x : ℕ → Fin n → ℝ}
    (hx0 : x 0 ∈ regionOfAttraction ψ 𝒳)
    (hstep : ∀ t : ℕ, x (t + 1) = ψ (x t)) (t : ℕ) :
    x t ∈ 𝒳 := by
  have hiter : ∀ k : ℕ, x k = (ψ^[k]) (x 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => rw [hstep m, ih, Function.iterate_succ_apply']
  rw [hiter t]
  exact ((mem_regionOfAttraction_iff ψ 𝒳 (x 0)).mp hx0).2 t

/-! ### Continuity and End-to-End Stability of the `NeuralNetwork.ANN` Closed-Loop System -/

/-- Continuity of the closed-loop transition map `annClosedLoopStep sys Φ a hin hout r` when the
drift field `sys.f`, input matrix field `sys.g`, and scalar activation `a` are continuous. -/
theorem continuous_annClosedLoopStep {n p m : ℕ}
    {sys : AffineNonlinearSystem n p m} (hf : Continuous sys.f) (hg : Continuous sys.g)
    (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = n + m) (hout : Φ.outDim = p + n * n) (r : Fin m → ℝ) :
    Continuous (annClosedLoopStep sys Φ a hin hout r) := by
  have hu := continuous_annControlInput Φ ha hin hout r
  refine continuous_pi fun i ↦ ?_
  have hcoord : (fun x : Fin n → ℝ ↦ annClosedLoopStep sys Φ a hin hout r x i) =
      fun x ↦ sys.f x i + ∑ j : Fin p, sys.g x i j * annControlInput Φ a hin hout x r j := by
    ext x
    simp [annClosedLoopStep_apply, AffineNonlinearSystem.step_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  fun_prop

/-- End-to-end closed-loop region-of-attraction stability and ultimate tracking-error convergence
for a feedforward `NeuralNetwork.ANN` controller: any trajectory initialized in
`regionOfAttraction (annClosedLoopStep sys Φ a hin hout r) 𝒳` automatically remains in
`𝒳` for all time and satisfies strict perturbed Lyapunov decrease outside the `nnErrorThreshold`
ball, uniform state-error boundedness, and asymptotic ultimate boundedness. -/
theorem annControl_stability_on_regionOfAttraction {n p m : ℕ} [NeZero n]
    {sys : AffineNonlinearSystem n p m} {𝒳 : Set (Fin n → ℝ)}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {Φ : NeuralNetwork.ANN} {a : ℝ → ℝ} {hin : Φ.inDim = n + m} {hout : Φ.outDim = p + n * n}
    {r : Fin m → ℝ} {xr : Fin n → ℝ} {ur : Fin p → ℝ} {δ μf μg θ : ℝ}
    {x : ℕ → Fin n → ℝ} {uStar : ℕ → Fin p → ℝ} {PStar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ) (hlip : HasLipschitzDynamics sys 𝒳 μf μg)
    (hss : IsSteadyStateAdmissible sys 𝒳 r xr ur)
    (hx0 : x 0 ∈ regionOfAttraction (annClosedLoopStep sys Φ a hin hout r) 𝒳)
    (hx_step : ∀ t : ℕ, x (t + 1) = annClosedLoopStep sys Φ a hin hout r (x t))
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (x t)) (sys.inputMatrixAt (x t)) θ (x t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible (sys.jacobianAt (x (t + 1)))
      (sys.inputMatrixAt (x (t + 1))) xr θ (x (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    (hbdd_du : BddAbove (Set.range fun t : ℕ ↦
      euclidNorm (annControlInput Φ a hin hout (x t) r - uStar t)))
    (hbdd_dP : BddAbove (Set.range fun t : ℕ ↦
      matrixOpNorm (annLyapunovMatrix Φ a hin hout (x t) r - PStar t)))
    (hθ : nnMinTheta (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
      (supLambdaMax fun k : ℕ ↦ (hopt k).posDef)
      (supDeltaPNorm fun t : ℕ ↦ annLyapunovMatrix Φ a hin hout (x t) r - PStar t) μg
      (supDeltaUNorm fun t : ℕ ↦ annControlInput Φ a hin hout (x t) r - uStar t) < θ) :
    (∀ t : ℕ, x t ∈ 𝒳) ∧
      (∀ t : ℕ, nnErrorThreshold (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)
            (supLambdaMax fun k : ℕ ↦ (hopt k).posDef)
            δ (supDeltaPNorm fun k : ℕ ↦ annLyapunovMatrix Φ a hin hout (x k) r - PStar k) μg
            (matrixOpNorm (sys.g xr))
            (supDeltaUNorm fun k : ℕ ↦ annControlInput Φ a hin hout (x k) r - uStar k) θ <
          euclidNorm (x t - xr) →
        lyapunovFun xr (annLyapunovMatrix Φ a hin hout (x (t + 1)) r) (x (t + 1)) -
          lyapunovFun xr (annLyapunovMatrix Φ a hin hout (x t) r) (x t) < 0) ∧
      (∃ M : ℝ, ∀ t : ℕ, euclidNorm (x t - xr) ≤ M) ∧
      (∃ ϑ : ℝ, 0 < ϑ ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (x t - xr) ≤ ϑ) := by
  have hx_mem : ∀ t : ℕ, x t ∈ 𝒳 := forall_mem_of_mem_regionOfAttraction hx0 hx_step
  exact ⟨hx_mem, annControl_stability_and_convergence hlin hlip hss hx_mem hx_step
    hopt hcross hbdd_max hpos_min hbdd_du hbdd_dP hθ⟩

end

end Papers.arxiv_2502_00248
