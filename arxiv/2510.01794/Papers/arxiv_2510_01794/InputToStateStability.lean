module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.DiscreteISS
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Papers.arxiv_2510_01794.PolyhedralSelection

/-!
# Input-to-State Stability of Deadbeat Robust Model Predictive Control

This module formalizes Theorem 17 of Georg Schildbach, *Robust MPC for
Large-scale Linear Systems* (`arXiv:2510.01794v2`) by establishing the ISS-Lyapunov bounds for the
DRMPC value function $V_N$ and applying `isDiscreteISSOn_of_issLyapunov`:

1. **Lower bound on $V_N$ (`drmpcValue_ge_of_mem_drmpcFeasibleSet`)**:
   proves $\varepsilon_1(\|x_0\|) \le V_N(x_0)$ for every $x_0 \in \mathcal{X}_N$.
2. **Feasible trajectory invariance (`controlTrajectory_mem_drmpcFeasibleSet`)**:
   proves that every predicted nominal state $x_{j|0}$ ($j \le N$) along a DRMPC-feasible
   trajectory starting in $\mathcal{X}_N$ remains in $\mathcal{X}_N$.
3. **Global $\mathcal{K}_\infty$ upper bound (`exists_isClassKInf_drmpcValue_le`)**:
   constructs $\alpha_2 \in \mathcal{K}_\infty$ with $V_N(x_0) \le \alpha_2(\|x_0\|)$ on
   $\mathcal{X}_N$ via polyhedral linear selection (`exists_matrixPolyhedron_fst_linear_selection`)
   on the joint H-representation of $\mathcal{X}_N$ when $0 \in \mathbb{X}_M$, and vacuously
   when $0 \notin \mathbb{X}_M$ ($\mathcal{X}_N = \emptyset$).
4. **One-step ISS-Lyapunov decrease (`exists_isClassK_drmpcValue_step_le` and
   `exists_isClassK_drmpcValue_step_le_of_tempered`)**:
   proves $V_N(A x_0 + B \kappa_N(x_0) + d_0) - V_N(x_0) \le -\alpha_3(\|x_0\|) +
   \sigma(\|d_0\|)$ for $\alpha_3 \in \mathcal{K}_\infty$ and $\sigma \in \mathcal{K}$ using
   `drmpcObjective_shiftedDRMPCInput_add` either under uniform continuity of $\ell$ on
   $\mathbb{X} \times \mathbb{U}$ or under tempered growth/continuity bounds covering quadratic
   stage costs on unbounded polyhedra.
5. **Theorem 17 (`isDiscreteISSOn_drmpc`, `isDiscreteISSOn_drmpc_of_isPolytope`,
   `isDiscreteISSOn_drmpc_of_tempered`, `isDiscreteISSOn_drmpc_of_quadratic`, and
   `isDiscreteISSOn_drmpc_of_posDef`)**:
   concludes that the closed-loop DRMPC system is input-to-state stable on $\mathcal{X}_N$ across
   both uniformly continuous stage costs, continuous stage costs on compact polytopes, and
   quadratic / positive-definite stage costs on unbounded polyhedra, with an unbounded quadratic
   witness `exists_isDiscreteISSOn_drmpc_quadratic_unbounded_witness`.

## Main declarations

- `Papers.arxiv_2510_01794.drmpcValue_ge_of_mem_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.controlTrajectory_mem_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.exists_isClassKInf_drmpcValue_le`,
  `Papers.arxiv_2510_01794.exists_isClassK_drmpcValue_step_le`,
  `Papers.arxiv_2510_01794.exists_isClassK_drmpcValue_step_le_of_tempered`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc_of_isPolytope`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc_of_tempered`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc_of_quadratic`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_drmpc_of_posDef`,
  `Papers.arxiv_2510_01794.exists_isDiscreteISSOn_drmpc_quadratic_unbounded_witness`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 4.3, Theorem 17 (`RMPCforLSLinear_vs.tex:553`):
  `drmpcValue_ge_of_mem_drmpcFeasibleSet`, `exists_isClassKInf_drmpcValue_le`,
  `exists_isClassK_drmpcValue_step_le`, `exists_isClassK_drmpcValue_step_le_of_tempered`,
  `isDiscreteISSOn_drmpc`, `isDiscreteISSOn_drmpc_of_isPolytope`,
  `isDiscreteISSOn_drmpc_of_tempered`, `isDiscreteISSOn_drmpc_of_quadratic`,
  `isDiscreteISSOn_drmpc_of_posDef`.

## Formalization notes

- Theorem 17 (`RMPCforLSLinear_vs.tex:553`) is established here under:
  (i) `UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌)` (`isDiscreteISSOn_drmpc`),
  (ii) compact polytope constraints and `ContinuousOn` (`isDiscreteISSOn_drmpc_of_isPolytope`), or
  (iii) tempered/quadratic growth bounds on unbounded polyhedra
  (`isDiscreteISSOn_drmpc_of_tempered`, `isDiscreteISSOn_drmpc_of_quadratic`,
  `isDiscreteISSOn_drmpc_of_posDef`), together with $0 \in \mathbb{U}_M$ inherited from Theorem 14.
  See `Papers/arxiv_2510_01794/StabilitySharpness.lean` for counterexamples when continuity on
  compact sets or tempered/uniform continuity on unbounded polyhedra is dropped.
-/

public section

namespace Papers.arxiv_2510_01794

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Lower and upper $\mathcal{K}_\infty$ bounds on the DRMPC value function -/

section DRMPCValueBounds

private lemma bddBelow_drmpcObjective {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (h0D : (0 : n → ℝ) ∈ 𝔻) {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂) {x₀ : n → ℝ} (hx₀X : x₀ ∈ 𝕏) :
    BddBelow (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_nonneg fun j _ ↦ by
    have hvj : v j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hv.1 j)
    have hxj : Matrix.controlTrajectory A B x₀ (extendInputZero v) j.1 ∈ 𝕏 := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0, Matrix.controlTrajectory_zero]
        exact hx₀X
      · have hprev := hv.2.1 ⟨j.1 - 1, by omega⟩
        rw [Nat.sub_add_cancel hjpos] at hprev
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
    exact (hℓ.1.isClassK.nonneg (norm_nonneg _)).trans (hℓ.2.2 _ hxj _ hvj).1

/-- **Lower bound on the DRMPC optimal value function $V_N$**: for $N \ge 1$, $0 \in \mathbb{D}$,
and stage cost bounded below by $\varepsilon_1(\|x\|)$, every $x_0 \in \mathcal{X}_N$ satisfies
$\varepsilon_1(\|x_0\|) \le V_N(x_0)$. -/
theorem drmpcValue_ge_of_mem_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ} (hN : 1 ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) :
    ε₁ ‖x₀‖ ≤ drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ := by
  obtain ⟨hx₀X, u₀, hu₀⟩ := hx₀
  have hne : (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}).Nonempty :=
    ⟨drmpcObjective ℓ A B x₀ u₀, ⟨u₀, hu₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨u, ⟨hu_in, hx_in, _⟩, rfl⟩
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j) := by
    intro j _
    have huj : u j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hu_in j)
    have hxj : Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1 ∈ 𝕏 := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rwa [hj0, Matrix.controlTrajectory_zero]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjpos
        have hk_eq : j.1 = k + 1 := by omega
        rw [hk_eq]
        have hxk := tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (k + 1))
          (hx_in ⟨k, by omega⟩)
        exact hxk
    exact (hℓ.1.isClassK.nonneg (norm_nonneg _)).trans (hℓ.2.2 _ hxj _ huj).1
  have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hle_sum := Finset.single_le_sum hterm_nonneg h0_mem
  rw [Matrix.controlTrajectory_zero] at hle_sum
  have hu0_in : u ⟨0, by omega⟩ ∈ 𝕌 := by
    simpa [tightenedInputSet_zero] using hu_in ⟨0, by omega⟩
  exact (hℓ.2.2 x₀ hx₀X (u ⟨0, by omega⟩) hu0_in).1.trans hle_sum

/-- Along any DRMPC-feasible trajectory starting from $x_0 \in \mathcal{X}_N$, every predicted
nominal state $x_{j|0}$ ($j \le N$) remains inside $\mathcal{X}_N$. -/
lemma controlTrajectory_mem_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N)
    {u : Fin N → m → ℝ} (hfeas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u)
    {j : ℕ} (hj : j ≤ N) :
    Matrix.controlTrajectory A B x₀ (extendInputZero u) j ∈
      drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
  have hgen : ∀ (k : ℕ) (z : n → ℝ) (v : Fin N → m → ℝ),
      z ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N →
      IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N z v →
      k ≤ N →
      Matrix.controlTrajectory A B z (extendInputZero v) k ∈
        drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
    intro k
    induction k with
    | zero => intro z _ hz _ _; simpa using hz
    | succ k ih =>
      intro z v _ hv hkN
      have h0N : 0 < N := by omega
      have hstep_eq :
          Matrix.controlTrajectory A B z (extendInputZero v) (k + 1) =
            Matrix.controlTrajectory A B
              (dtStep A B z (v ⟨0, h0N⟩) 0)
              (extendInputZero (shiftedDRMPCInput K v 0)) k := by
        clear ih
        induction k with
        | zero =>
          simp [Matrix.controlTrajectory_succ, dtStep_def, extendInputZero_of_lt v h0N]
        | succ k ihk =>
          rw [Matrix.controlTrajectory_succ, ihk (by omega), Matrix.controlTrajectory_succ,
            extendInputZero_of_lt _ (by omega : k < N), shiftedDRMPCInput_zero]
      rw [hstep_eq]
      obtain ⟨hz1, hv1⟩ := hv.step hK hM1 hMN h0D h0U h0D
      exact ih _ _ ⟨hz1, shiftedDRMPCInput K v 0, hv1⟩ hv1 (Nat.le_of_succ_le hkN)
  exact hgen j x₀ u hx₀ hfeas hj

private lemma exists_linear_drmpcValue_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂) :
    ∃ C_x : ℝ, 1 ≤ C_x ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N,
        drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ (N : ℝ) * ε₂ (C_x * ‖x₀‖) := by
  have hN_pos : 0 < N := by omega
  by_cases h0X_M : (0 : n → ℝ) ∈ tightenedStateSet 𝕏 𝔻 A B K M
  · have h0X : (0 : n → ℝ) ∈ 𝕏 := by
      have hsub := tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le M) h0X_M
      rwa [tightenedStateSet_zero] at hsub
    have hfeas0 : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N 0 0 := by
      have hext0 : extendInputZero (0 : Fin N → m → ℝ) = 0 := by
        ext k r
        simp [extendInputZero_def]
      have htraj0 : ∀ k : ℕ, Matrix.controlTrajectory A B (0 : n → ℝ) 0 k = 0 := by
        intro k
        rw [Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · exact zero_mem_tightenedInputSet_of_mem_M h0D h0U j.1
      · rw [hext0, htraj0]
        exact zero_mem_tightenedStateSet_of_mem_M h0D hM1 h0X_M (j.1 + 1)
      · rw [hext0, htraj0]
    obtain ⟨p, G, h, _, h_poly_iff⟩ :=
      drmpcFeasibleSet_eq_fst_image_matrixPolyhedron A B hX hU ⟨0, h0D⟩ hD_cpt K N
    have h0_poly : (0 : n ⊕ (Fin N × m) → ℝ) ∈ Matrix.matrixPolyhedron G h := by
      rw [h_poly_iff]
      exact ⟨h0X, hfeas0⟩
    obtain ⟨C, hC_pos, hC⟩ := exists_matrixPolyhedron_fst_linear_selection G h h0_poly
    let opA (k : ℕ) : ℝ := ‖(A ^ k).mulVecLin.toContinuousLinearMap‖
    let opAB (k : ℕ) : ℝ := ‖(A ^ k * B).mulVecLin.toContinuousLinearMap‖
    let C_x : ℝ :=
      1 + ∑ j : Fin N, (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r))
    have hCx_ge_one : 1 ≤ C_x := by
      have hsum_nonneg :
          0 ≤ ∑ j : Fin N, (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) :=
        Finset.sum_nonneg fun j _ ↦
          add_nonneg (norm_nonneg _)
            (mul_nonneg hC_pos.le (Finset.sum_nonneg fun r _ ↦ norm_nonneg _))
      dsimp [C_x]
      linarith
    have hCx_pos : 0 < C_x := lt_of_lt_of_le zero_lt_one hCx_ge_one
    refine ⟨C_x, hCx_ge_one, fun x₀ hx₀ ↦ ?_⟩
    have hx₀X : x₀ ∈ 𝕏 := hx₀.1
    obtain ⟨u₀, hu₀⟩ := hx₀.2
    let u_vec₀ : Fin N × m → ℝ := fun q ↦ u₀ q.1 q.2
    have h_elim0 : Sum.elim x₀ u_vec₀ ∈ Matrix.matrixPolyhedron G h := by
      rw [h_poly_iff]
      exact ⟨hx₀X, hu₀⟩
    obtain ⟨u_vec, hu_poly, hu_norm⟩ := hC x₀ ⟨u_vec₀, h_elim0⟩
    let u : Fin N → m → ℝ := fun j r ↦ u_vec (j, r)
    have hu_feas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u :=
      ((h_poly_iff (Sum.elim x₀ u_vec)).mp hu_poly).2
    have hu_j_norm : ∀ j : Fin N, ‖u j‖ ≤ C * ‖x₀‖ := by
      intro j
      have hj_le : ‖u j‖ ≤ ‖u_vec‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg u_vec)]
        intro r
        exact norm_le_pi_norm u_vec (j, r)
      exact hj_le.trans hu_norm
    have hval_le : drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ drmpcObjective ℓ A B x₀ u :=
      csInf_le (bddBelow_drmpcObjective h0D hℓ hx₀X) ⟨u, hu_feas, rfl⟩
    have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j) ≤
          ε₂ (C_x * ‖x₀‖) := by
      intro j _
      have huj : u j ∈ 𝕌 := tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hu_feas.1 j)
      have hxj_mem : Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1 ∈ 𝕏 := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, Matrix.controlTrajectory_zero]
          exact hx₀X
        · have hprev := hu_feas.2.1 ⟨j.1 - 1, by omega⟩
          rw [Nat.sub_add_cancel hjpos] at hprev
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
      have hxj_norm :
          ‖Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1‖ ≤ C_x * ‖x₀‖ := by
        rw [Matrix.controlTrajectory_eq_pow_add_sum]
        have hA_bound : ‖(A ^ j.1) *ᵥ x₀‖ ≤ opA j.1 * ‖x₀‖ :=
          (A ^ j.1).mulVecLin.toContinuousLinearMap.le_opNorm x₀
        have hsum_bound :
            ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ ≤
              (C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
          calc ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖
              ≤ ∑ r ∈ Finset.range j.1, ‖(A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ :=
                norm_sum_le _ _
            _ ≤ ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) * (C * ‖x₀‖) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hrN : r < N := lt_trans (Finset.mem_range.mp hr) j.2
                rw [extendInputZero_of_lt u hrN]
                exact ((A ^ (j.1 - 1 - r) * B).mulVecLin.toContinuousLinearMap.le_opNorm
                  (u ⟨r, hrN⟩)).trans
                  (mul_le_mul_of_nonneg_left (hu_j_norm ⟨r, hrN⟩) (norm_nonneg _))
            _ = (C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
                rw [← Finset.sum_mul]
                ring
        have hcoeff_le :
            opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) ≤ C_x := by
          have hsingle :
              opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r) ≤
                ∑ i : Fin N, (opA i.1 + C * ∑ r ∈ Finset.range i.1, opAB (i.1 - 1 - r)) :=
            Finset.single_le_sum
              (f := fun i : Fin N ↦ opA i.1 + C * ∑ r ∈ Finset.range i.1, opAB (i.1 - 1 - r))
              (fun i _ ↦ by dsimp [opA, opAB]; positivity)
              (Finset.mem_univ j)
          dsimp [C_x]
          linarith
        calc ‖(A ^ j.1) *ᵥ x₀ +
                ∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖
            ≤ ‖(A ^ j.1) *ᵥ x₀‖ +
                ‖∑ r ∈ Finset.range j.1, (A ^ (j.1 - 1 - r) * B) *ᵥ extendInputZero u r‖ :=
              norm_add_le _ _
          _ ≤ (opA j.1 + C * ∑ r ∈ Finset.range j.1, opAB (j.1 - 1 - r)) * ‖x₀‖ := by
              linarith
          _ ≤ C_x * ‖x₀‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg x₀)
      exact (hℓ.2.2 _ hxj_mem _ huj).2.trans
        (hℓ.2.1.isClassK.monotoneOn (norm_nonneg _)
          (mul_nonneg hCx_pos.le (norm_nonneg x₀)) hxj_norm)
    calc drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀
        ≤ drmpcObjective ℓ A B x₀ u := hval_le
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)), ε₂ (C_x * ‖x₀‖) := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * ε₂ (C_x * ‖x₀‖) := by simp
  · refine ⟨1, le_rfl, fun x₀ hx₀ ↦ ?_⟩
    exfalso
    obtain ⟨_, u, _, hx_in, hx_term⟩ := hx₀
    have hlast := hx_in ⟨N - 1, by omega⟩
    rw [Nat.sub_add_cancel hN_pos, hx_term, tightenedStateSet_of_ge 𝕏 𝔻 A B K hM1 hMN] at hlast
    exact h0X_M hlast

/-- **Global $\mathcal{K}_\infty$ upper bound on $V_N$**: when $\mathbb{X}, \mathbb{U}$ are
convex polyhedra, $\mathbb{D}$ is compact with $0 \in \mathbb{D}$, $0 \in \mathbb{U}_M$, and
$1 \le M \le N$, there exists $\alpha_2 \in \mathcal{K}_\infty$ such that
$V_N(x_0) \le \alpha_2(\|x_0\|)$ for all $x_0 \in \mathcal{X}_N$. -/
theorem exists_isClassKInf_drmpcValue_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂) :
    ∃ α₂ : ℝ → ℝ, ODE.IsClassKInf α₂ ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N, drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ α₂ ‖x₀‖ := by
  obtain ⟨C_x, hCx_ge_one, hV_le⟩ :=
    exists_linear_drmpcValue_le hX hU hD_cpt hM1 hMN h0D h0U hℓ
  have hCx_pos : 0 < C_x := lt_of_lt_of_le zero_lt_one hCx_ge_one
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨fun r ↦ (N : ℝ) * ε₂ (C_x * r),
    (hℓ.2.1.comp (ODE.isClassKInf_mul_left hCx_pos)).const_mul hN_pos, hV_le⟩

end DRMPCValueBounds

/-! ### 2. One-step ISS-Lyapunov decrease and Theorem 17 -/

section DRMPCISSTheorem

private lemma abs_sub_le_of_uniformContinuousOn_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {f : E → ℝ}
    (hf : UniformContinuousOn f S) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ q ∈ S, dist q p ≤ R → |f q - f p| ≤ B := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp hf 1 zero_lt_one
  let R₀ : ℝ := max R 0
  let K_steps : ℕ := Nat.ceil (R₀ / δ) + 1
  have hK_pos : (0 : ℝ) < (K_steps : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨(K_steps : ℝ), hK_pos.le, fun p hp q hq hdist ↦ ?_⟩
  let z : ℕ → E := fun k ↦
    (1 - (k : ℝ) / (K_steps : ℝ)) • p + ((k : ℝ) / (K_steps : ℝ)) • q
  have hz_mem : ∀ k ≤ K_steps, z k ∈ S := by
    intro k hk
    have ht0 : 0 ≤ (k : ℝ) / (K_steps : ℝ) := div_nonneg (Nat.cast_nonneg k) hK_pos.le
    have ht1 : (k : ℝ) / (K_steps : ℝ) ≤ 1 :=
      (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk)
    exact hS hp hq (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
  have hz_step_dist : ∀ k < K_steps, dist (z (k + 1)) (z k) < δ := by
    intro k _
    have hdiff : z (k + 1) - z k = ((K_steps : ℝ)⁻¹) • (q - p) := by
      dsimp [z]
      rw [Nat.cast_succ]
      have : (K_steps : ℝ) ≠ 0 := hK_pos.ne'
      have h1 : (1 - ((k : ℝ) + 1) / (K_steps : ℝ)) - (1 - (k : ℝ) / (K_steps : ℝ)) =
          -((K_steps : ℝ)⁻¹) := by
        field_simp
        ring
      have h2 : ((k : ℝ) + 1) / (K_steps : ℝ) - (k : ℝ) / (K_steps : ℝ) =
          (K_steps : ℝ)⁻¹ := by
        field_simp
        ring
      rw [← sub_add_sub_comm, ← sub_smul, ← sub_smul, h1, h2, neg_smul, add_comm,
        ← sub_eq_add_neg, ← smul_sub]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hK_pos), ← dist_eq_norm]
    have hR₀_lt : R₀ < (K_steps : ℝ) * δ := by
      have hceil : R₀ / δ ≤ (Nat.ceil (R₀ / δ) : ℝ) := Nat.le_ceil (R₀ / δ)
      have hlt : R₀ / δ < (K_steps : ℝ) := by
        dsimp [K_steps]
        rw [Nat.cast_succ]
        linarith
      exact (div_lt_iff₀ hδ).mp hlt
    have hdist_le : dist q p ≤ R₀ := hdist.trans (le_max_left R 0)
    calc (K_steps : ℝ)⁻¹ * dist q p
        ≤ (K_steps : ℝ)⁻¹ * R₀ := mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.mpr hK_pos.le)
      _ < (K_steps : ℝ)⁻¹ * ((K_steps : ℝ) * δ) :=
        mul_lt_mul_of_pos_left hR₀_lt (inv_pos.mpr hK_pos)
      _ = δ := inv_mul_cancel_left₀ hK_pos.ne' δ
  let g : ℕ → ℝ := fun k ↦ f (z k)
  have hg0 : g 0 = f p := by simp [g, z]
  have hgK : g K_steps = f q := by simp [g, z, hK_pos.ne']
  have htele : f q - f p = ∑ k ∈ Finset.range K_steps, (g (k + 1) - g k) := by
    rw [← hgK, ← hg0, Finset.sum_range_sub g K_steps]
  calc |f q - f p|
      = |∑ k ∈ Finset.range K_steps, (g (k + 1) - g k)| := by rw [htele]
    _ ≤ ∑ k ∈ Finset.range K_steps, |g (k + 1) - g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range K_steps, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkK : k < K_steps := Finset.mem_range.mp hk
        have hclose := hunif (z (k + 1)) (hz_mem (k + 1) hkK) (z k) (hz_mem k hkK.le)
          (hz_step_dist k hkK)
        rw [Real.dist_eq] at hclose
        exact hclose.le
    _ = (K_steps : ℝ) := by simp

/-- **One-step ISS-Lyapunov decrease of the DRMPC value function $V_N$**:
when $\mathbb{X}$ and $\mathbb{U}$ are convex and $\ell$ is uniformly continuous on
$\mathbb{X} \times \mathbb{U}$, there exists a $\mathcal{K}$-function $\sigma$ such that
$V_N(A x_0 + B \kappa_N(x_0) + d_0) - V_N(x_0) \le -\varepsilon_1(\|x_0\|) + \sigma(\|d_0\|)$
for all $x_0 \in \mathcal{X}_N$ and $d_0 \in \mathbb{D}$. -/
theorem exists_isClassK_drmpcValue_step_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    (hX_conv : Convex ℝ 𝕏) (hU_conv : Convex ℝ 𝕌)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_uc : UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    ∃ σ : ℝ → ℝ, ODE.IsClassK σ ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N, ∀ d₀ ∈ 𝔻,
        drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ (dtStep A B x₀ (κ x₀) d₀) -
          drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ -ε₁ ‖x₀‖ + σ ‖d₀‖ := by
  let C_Phi : ℝ := 1 + ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖
  let C_K : ℝ := 1 + ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖
  have hCPhi_pos : 0 < C_Phi := by
    have : 0 ≤ ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_Phi]; linarith
  have hCK_pos : 0 < C_K := by
    have : 0 ≤ ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_K]; linarith
  let modSet : ℝ → Set ℝ := fun w ↦
    insert 0 {r : ℝ | ∃ (p q : (n → ℝ) × (m → ℝ)),
      p ∈ 𝕏 ×ˢ 𝕌 ∧ q ∈ 𝕏 ×ˢ 𝕌 ∧ ‖q.1 - p.1‖ ≤ C_Phi * w ∧ ‖q.2 - p.2‖ ≤ C_K * w ∧
      r = |ℓ q.1 q.2 - ℓ p.1 p.2|}
  let ω : ℝ → ℝ := fun w ↦ sSup (modSet w)
  have hXY_conv : Convex ℝ (𝕏 ×ˢ 𝕌) := hX_conv.prod hU_conv
  have hω_bdd : ∀ w, BddAbove (modSet w) := fun w ↦ by
    obtain ⟨B, hB0, hB⟩ := abs_sub_le_of_uniformContinuousOn_convex hXY_conv hℓ_uc
      (max C_Phi C_K * max w 0)
    refine ⟨B, ?_⟩
    rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
    · exact hB0
    · have hw0 : 0 ≤ w :=
        nonneg_of_mul_nonneg_right ((norm_nonneg (q.1 - p.1)).trans hx) hCPhi_pos
      have hdist : dist q p ≤ max C_Phi C_K * max w 0 := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        refine max_le ?_ ?_
        · exact hx.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hw0).trans
            (mul_le_mul_of_nonneg_left (le_max_left w 0) (by positivity)))
        · exact hu.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hw0).trans
            (mul_le_mul_of_nonneg_left (le_max_left w 0) (by positivity)))
      exact hB p hp q hq hdist
  have hω_nonneg : ∀ w, 0 ≤ ω w := fun w ↦ le_csSup (hω_bdd w) (Set.mem_insert 0 _)
  have hω_mono : MonotoneOn ω (Set.Ici 0) := by
    intro w₁ _ w₂ _ hle
    refine csSup_le_csSup (hω_bdd w₂) ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
    · exact Set.mem_insert 0 _
    · exact Or.inr ⟨p, q, hp, hq,
        hx.trans (mul_le_mul_of_nonneg_left hle hCPhi_pos.le),
        hu.trans (mul_le_mul_of_nonneg_left hle hCK_pos.le), rfl⟩
  have hω_tendsto : Filter.Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp hℓ_uc (ε / 2) (half_pos hε)
    refine ⟨min (δ / C_Phi) (δ / C_K), lt_min (div_pos hδ hCPhi_pos) (div_pos hδ hCK_pos),
      fun w hw hdist ↦ ?_⟩
    have hw_pos : 0 < w := Set.mem_Ioi.mp hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw_pos.le] at hdist
    have hw_Phi : C_Phi * w < δ :=
      (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_left _ _)) hCPhi_pos).trans_eq
        (mul_div_cancel₀ δ hCPhi_pos.ne')
    have hw_K : C_K * w < δ :=
      (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hCK_pos).trans_eq
        (mul_div_cancel₀ δ hCK_pos.ne')
    have hω_le : ω w ≤ ε / 2 := by
      refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨p, q, hp, hq, hx, hu, rfl⟩)
      · exact (half_pos hε).le
      · have hdist_pq : dist q p < δ := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact max_lt (hx.trans_lt hw_Phi) (hu.trans_lt hw_K)
        have hclose := hunif q hq p hp hdist_pq
        rw [Real.dist_eq] at hclose
        exact hclose.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg w)]
    linarith
  obtain ⟨ω_tilde, hω_tilde, hω_le_tilde⟩ :=
    exists_isClassKInf_ge_of_monotoneOn (fun w _ ↦ hω_nonneg w) hω_mono hω_tendsto
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let σ : ℝ → ℝ := fun w ↦ (M : ℝ) * ω_tilde w + ε₂ (C_Phi * w)
  have hσ : ODE.IsClassK σ :=
    (hω_tilde.isClassK.const_mul hM_pos).add
      (hℓ.2.1.isClassK.comp (ODE.isClassK_mul_left hCPhi_pos))
  refine ⟨σ, hσ, fun x₀ hx₀ d₀ hd₀ ↦ ?_⟩
  obtain ⟨u_star, hopt, hκ_eq⟩ := hκ x₀ hx₀
  have hN_pos : 0 < N := by omega
  have hκx₀ : κ x₀ = u_star ⟨0, hN_pos⟩ := hκ_eq hN_pos
  let x₁ := dtStep A B x₀ (κ x₀) d₀
  let u₁ := shiftedDRMPCInput K u_star d₀
  have hstep_feas : x₁ ∈ 𝕏 ∧ IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₁ u₁ := by
    have hs := hopt.1.step hK hM1 hMN h0D h0U hd₀
    simpa [x₁, u₁, hκx₀] using hs
  have hV_x₁_le : drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₁ ≤ drmpcObjective ℓ A B x₁ u₁ :=
    csInf_le (bddBelow_drmpcObjective h0D hℓ hstep_feas.1) ⟨u₁, hstep_feas.2, rfl⟩
  have hV_x₀_eq : drmpcObjective ℓ A B x₀ u_star = drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ :=
    hopt.objective_eq_drmpcValue
  have h0U_all : (0 : m → ℝ) ∈ 𝕌 :=
    tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le M) h0U
  have h0X_all : (0 : n → ℝ) ∈ 𝕏 := by
    have hlast := hopt.1.2.1 ⟨N - 1, by omega⟩
    rw [Nat.sub_add_cancel hN_pos, hopt.1.2.2] at hlast
    exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le N) hlast
  have hℓ0 : ℓ 0 0 = 0 := hℓ.apply_zero_zero h0X_all h0U_all
  have hcost_id := drmpcObjective_shiftedDRMPCInput_add hK hM1 hMN hℓ0 hopt.1.2.2 d₀
  have hterm_diff :
      ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) ≤
          ω ‖d₀‖ + (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
    intro j _
    let p : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1),
        extendInputZero u_star (j.1 + 1))
    let q : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1,
        u₁ ⟨j.1, by omega⟩)
    have hp_mem : p ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · have hjN : j.1 < N := lt_of_lt_of_le j.2 hMN
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (j.1 + 1))
          (hopt.1.2.1 ⟨j.1, hjN⟩)
      · dsimp [p]
        by_cases hj1N : j.1 + 1 < N
        · rw [extendInputZero_of_lt u_star hj1N]
          exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _) (hopt.1.1 ⟨j.1 + 1, hj1N⟩)
        · rw [extendInputZero_of_ge u_star (by omega : N ≤ j.1 + 1)]
          exact h0U_all
    have hq_mem : q ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · dsimp [q]
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, Matrix.controlTrajectory_zero]
          exact hstep_feas.1
        · have hprev := hstep_feas.2.2.1 ⟨j.1 - 1, by omega⟩
          rw [Nat.sub_add_cancel hjpos] at hprev
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
      · exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _)
          (hstep_feas.2.1 ⟨j.1, by omega⟩)
    have hdx : ‖q.1 - p.1‖ ≤ C_Phi * ‖d₀‖ := by
      dsimp [p, q, x₁, u₁]
      rw [hκx₀, controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u_star d₀ (by omega : j.1 ≤ N)]
      rw [← Matrix.controlTrajectory_succ, add_sub_cancel_left]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp only [hj0, ↓reduceDIte]
        have h1 : 1 ≤ C_Phi := by
          have hs := Finset.sum_nonneg
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) ↦
              norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
          dsimp [C_Phi]; linarith
        nlinarith [norm_nonneg d₀]
      · have hj0' : ¬ (j.1 = 0) := Nat.ne_of_gt hjpos
        simp only [hj0', j.2, ↓reduceDIte]
        have hop :=
          (auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
        have hle_sum :
            ‖(auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap‖ ≤
              C_Phi := by
          have hs := Finset.single_le_sum
            (fun i _ ↦ norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
            (Finset.mem_univ (⟨j.1 - 1, by omega⟩ : Fin M))
          dsimp [C_Phi]; linarith
        exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdu : ‖q.2 - p.2‖ ≤ C_K * ‖d₀‖ := by
      dsimp [p, q, u₁]
      rw [shiftedDRMPCInput_of_lt K u_star d₀ j.2, add_sub_cancel_left]
      have hop := (K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
      have hle_sum : ‖(K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap‖ ≤ C_K := by
        have hs := Finset.single_le_sum
          (fun i _ ↦ norm_nonneg (K i).mulVecLin.toContinuousLinearMap)
          (Finset.mem_univ (⟨j.1, j.2⟩ : Fin M))
        dsimp [C_K]; linarith
      exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdiff_le_ω : |ℓ q.1 q.2 - ℓ p.1 p.2| ≤ ω ‖d₀‖ :=
      le_csSup (hω_bdd ‖d₀‖) (Or.inr ⟨p, q, hp_mem, hq_mem, hdx, hdu, rfl⟩)
    have hnonneg_if : 0 ≤ (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
      split_ifs
      · exact hℓ.2.1.isClassK.nonneg (mul_nonneg hCPhi_pos.le (norm_nonneg d₀))
      · exact le_rfl
    exact (le_abs_self _).trans (hdiff_le_ω.trans (le_add_of_nonneg_right hnonneg_if))
  have hsum_diff :
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩)) -
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
          (extendInputZero u_star (j.1 + 1))) ≤
      σ ‖d₀‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : Fin M,
          (ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
            ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
              (extendInputZero u_star (j.1 + 1)))
        ≤ ∑ j : Fin M, (ω ‖d₀‖ + if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) :=
          Finset.sum_le_sum hterm_diff
      _ = (M : ℝ) * ω ‖d₀‖ +
            ∑ j : Fin M, (if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (M : ℝ) * ω_tilde ‖d₀‖ + ε₂ (C_Phi * ‖d₀‖) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (hω_le_tilde ‖d₀‖ (norm_nonneg d₀)) hM_pos.le) ?_
          have hε₂_nn : 0 ≤ ε₂ (C_Phi * ‖d₀‖) :=
            hℓ.2.1.isClassK.nonneg (mul_nonneg hCPhi_pos.le (norm_nonneg d₀))
          by_cases hNM_eq : N = M
          · subst hNM_eq
            have hsingle :
                (∑ j : Fin N, if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) =
                  ε₂ (C_Phi * ‖d₀‖) := by
              rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
              · simp [Nat.sub_add_cancel hM1]
              · intro b _ hb
                have hne : b.1 + 1 ≠ N := by
                  intro heq; apply hb; ext; simp; omega
                simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsingle]
          · have hlt : M < N := lt_of_le_of_ne hMN (Ne.symm hNM_eq)
            have hzero :
                (∑ j : Fin M, if j.1 + 1 = N then ε₂ (C_Phi * ‖d₀‖) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : j.1 + 1 ≠ N := by have := j.2; omega
              simp [hne]
            rw [hzero]
            exact hε₂_nn
  have hu₀_in : u_star ⟨0, hN_pos⟩ ∈ 𝕌 := by
    simpa [tightenedInputSet_zero] using hopt.1.1 ⟨0, hN_pos⟩
  have hℓ_x₀ : ε₁ ‖x₀‖ ≤ ℓ x₀ (u_star ⟨0, hN_pos⟩) := (hℓ.2.2 x₀ hx₀.1 _ hu₀_in).1
  have hcost_id' :
      drmpcObjective ℓ A B x₁ u₁ + ℓ x₀ (u_star ⟨0, hN_pos⟩) +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) =
      drmpcObjective ℓ A B x₀ u_star +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) := by
    simpa [x₁, u₁, hκx₀] using hcost_id
  linarith

/-- **Theorem 17 (`RMPCforLSLinear_vs.tex:553`, input-to-state stability of DRMPC)**:
for convex polyhedra $\mathbb{X}$ and $\mathbb{U}$, compact disturbance set $\mathbb{D}$ with
$0 \in \mathbb{D}$, deadbeat gain sequence `K` of horizon $1 \le M \le N$ with
$0 \in \mathbb{U}_M$, and a stage cost $\ell$ satisfying Assumption 16 (`HasStageCostBounds`)
that is uniformly continuous on $\mathbb{X} \times \mathbb{U}$, the closed-loop system under
the DRMPC feedback law $\kappa_N$ (`IsDRMPCFeedbackLaw`) is input-to-state stable on
$\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_uc : UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  have hrpi := isFeedbackRPISet_drmpcFeasibleSet hK hM1 hMN h0D h0U hκ
  obtain ⟨α₂, hα₂, hV_le⟩ :=
    exists_isClassKInf_drmpcValue_le hX hU hD_cpt hM1 hMN h0D h0U hℓ
  obtain ⟨σ, hσ, hV_step⟩ :=
    exists_isClassK_drmpcValue_step_le hK hM1 hMN h0D h0U hX.convex hU.convex hℓ hℓ_uc hκ
  exact isDiscreteISSOn_of_issLyapunov hrpi (drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ)
    hℓ.1 hα₂ hℓ.1 hσ
    (fun x hx ↦ ⟨drmpcValue_ge_of_mem_drmpcFeasibleSet (by omega) h0D hℓ hx, hV_le x hx⟩)
    hV_step

/-- **Theorem 17 (`RMPCforLSLinear_vs.tex:553`, polytope specialization)**:
when $\mathbb{X}$, $\mathbb{U}$, and $\mathbb{D}$ are convex polytopes (`Convex.IsPolytope`)
and $\ell$ is continuous on $\mathbb{X} \times \mathbb{U}$ satisfying Assumption 16
(`HasStageCostBounds`), the closed-loop DRMPC system is input-to-state stable on
$\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc_of_isPolytope {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX_poly : Convex.IsPolytope 𝕏) (hU_poly : Convex.IsPolytope 𝕌) (hD_poly : Convex.IsPolytope 𝔻)
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hℓ_cont : ContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) :=
  isDiscreteISSOn_drmpc (isConvexPolyhedron_of_isPolytope hX_poly)
    (isConvexPolyhedron_of_isPolytope hU_poly) hD_poly.isCompact hK hM1 hMN h0D h0U hℓ
    ((hX_poly.isCompact.prod hU_poly.isCompact).uniformContinuousOn_of_continuous hℓ_cont) hκ

/-- **One-step ISS-Lyapunov decrease for tempered stage costs on unbounded polyhedra**:
when $\varepsilon_2$ and $\varepsilon_1$ are polynomially/linearly comparable under dilations and
$\ell$ satisfies a $\theta$-relative continuity bound
$\ell(q) - \ell(p) \le \theta \varepsilon_1(\|p_1\|) + \omega_\theta(\mathrm{dist}(q, p))$ on
$\mathbb{X} \times \mathbb{U}$, the DRMPC value function $V_N$ satisfies the ISS-Lyapunov
decrease inequality with $\alpha_3 = \frac{1}{2} \varepsilon_1$. -/
theorem exists_isClassK_drmpcValue_step_le_of_tempered {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hε_comp : ∀ c : ℝ, 1 ≤ c →
      ∃ K_c : ℝ, 0 < K_c ∧ ∀ r : ℝ, 0 ≤ r → ε₂ (c * r) ≤ K_c * ε₁ r)
    (hℓ_mod : ∀ θ : ℝ, 0 < θ → ∃ ω : ℝ → ℝ, ODE.IsClassK ω ∧
      ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌,
        ℓ q.1 q.2 - ℓ p.1 p.2 ≤ θ * ε₁ ‖p.1‖ + ω (dist q p))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    ∃ σ : ℝ → ℝ, ODE.IsClassK σ ∧
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N, ∀ d₀ ∈ 𝔻,
        drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ (dtStep A B x₀ (κ x₀) d₀) -
          drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ ≤ -((1 / 2 : ℝ) * ε₁ ‖x₀‖) + σ ‖d₀‖ := by
  obtain ⟨C_x, hCx_ge_one, hV_le⟩ :=
    exists_linear_drmpcValue_le (A := A) (B := B) hX hU hD_cpt hM1 hMN h0D h0U hℓ
  obtain ⟨K_c, hKc_pos, hKc⟩ := hε_comp C_x hCx_ge_one
  have hN_pos : 0 < N := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let θ : ℝ := 1 / (2 * (M : ℝ) * (N : ℝ) * K_c)
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨ω, hω, hω_bound⟩ := hℓ_mod θ hθ_pos
  let C_Phi : ℝ := 1 + ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖
  let C_K : ℝ := 1 + ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖
  let C_d : ℝ := max C_Phi C_K
  have hCPhi_pos : 0 < C_Phi := by
    have : 0 ≤ ∑ i : Fin M, ‖(auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_Phi]; linarith
  have hCK_pos : 0 < C_K := by
    have : 0 ≤ ∑ i : Fin M, ‖(K i).mulVecLin.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_K]; linarith
  have hCd_pos : 0 < C_d := lt_of_lt_of_le hCPhi_pos (le_max_left _ _)
  let σ : ℝ → ℝ := fun w ↦ (M : ℝ) * ω (C_d * w)
  have hσ : ODE.IsClassK σ := (hω.comp (ODE.isClassK_mul_left hCd_pos)).const_mul hM_pos
  refine ⟨σ, hσ, fun x₀ hx₀ d₀ hd₀ ↦ ?_⟩
  obtain ⟨u_star, hopt, hκ_eq⟩ := hκ x₀ hx₀
  have hκx₀ : κ x₀ = u_star ⟨0, hN_pos⟩ := hκ_eq hN_pos
  let x₁ := dtStep A B x₀ (κ x₀) d₀
  let u₁ := shiftedDRMPCInput K u_star d₀
  have hstep_feas : x₁ ∈ 𝕏 ∧ IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₁ u₁ := by
    have hs := hopt.1.step hK hM1 hMN h0D h0U hd₀
    simpa [x₁, u₁, hκx₀] using hs
  have hV_x₁_le : drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₁ ≤ drmpcObjective ℓ A B x₁ u₁ :=
    csInf_le (bddBelow_drmpcObjective h0D hℓ hstep_feas.1) ⟨u₁, hstep_feas.2, rfl⟩
  have hV_x₀_eq : drmpcObjective ℓ A B x₀ u_star = drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ :=
    hopt.objective_eq_drmpcValue
  have h0U_all : (0 : m → ℝ) ∈ 𝕌 :=
    tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le M) h0U
  have h0X_all : (0 : n → ℝ) ∈ 𝕏 := by
    have hlast := hopt.1.2.1 ⟨N - 1, by omega⟩
    rw [Nat.sub_add_cancel hN_pos, hopt.1.2.2] at hlast
    exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le N) hlast
  have hℓ0 : ℓ 0 0 = 0 := hℓ.apply_zero_zero h0X_all h0U_all
  have hcost_id := drmpcObjective_shiftedDRMPCInput_add hK hM1 hMN hℓ0 hopt.1.2.2 d₀
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) i.1) (u_star i) := by
    intro i _
    have hui : u_star i ∈ 𝕌 :=
      tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le i.1) (hopt.1.1 i)
    have hxi : Matrix.controlTrajectory A B x₀ (extendInputZero u_star) i.1 ∈ 𝕏 := by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rw [hi0, Matrix.controlTrajectory_zero]; exact hx₀.1
      · have hprev := hopt.1.2.1 ⟨i.1 - 1, by omega⟩
        rw [Nat.sub_add_cancel hipos] at hprev
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le i.1) hprev
    exact (hℓ.1.isClassK.nonneg (norm_nonneg _)).trans (hℓ.2.2 _ hxi _ hui).1
  have hterm_diff :
      ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) ≤
          (1 / (2 * (M : ℝ))) * ε₁ ‖x₀‖ + ω (C_d * ‖d₀‖) := by
    intro j _
    let p : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1),
        extendInputZero u_star (j.1 + 1))
    let q : (n → ℝ) × (m → ℝ) :=
      (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1,
        u₁ ⟨j.1, by omega⟩)
    have hp_mem : p ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · have hjN : j.1 < N := lt_of_lt_of_le j.2 hMN
        exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (j.1 + 1))
          (hopt.1.2.1 ⟨j.1, hjN⟩)
      · dsimp [p]
        by_cases hj1N : j.1 + 1 < N
        · rw [extendInputZero_of_lt u_star hj1N]
          exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _) (hopt.1.1 ⟨j.1 + 1, hj1N⟩)
        · rw [extendInputZero_of_ge u_star (by omega : N ≤ j.1 + 1)]
          exact h0U_all
    have hq_mem : q ∈ 𝕏 ×ˢ 𝕌 := by
      refine ⟨?_, ?_⟩
      · dsimp [q]
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, Matrix.controlTrajectory_zero]
          exact hstep_feas.1
        · have hprev := hstep_feas.2.2.1 ⟨j.1 - 1, by omega⟩
          rw [Nat.sub_add_cancel hjpos] at hprev
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le j.1) hprev
      · exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le _)
          (hstep_feas.2.1 ⟨j.1, by omega⟩)
    have hdx : ‖q.1 - p.1‖ ≤ C_Phi * ‖d₀‖ := by
      dsimp [p, q, x₁, u₁]
      rw [hκx₀, controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u_star d₀ (by omega : j.1 ≤ N)]
      rw [← Matrix.controlTrajectory_succ, add_sub_cancel_left]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp only [hj0, ↓reduceDIte]
        have h1 : 1 ≤ C_Phi := by
          have hs := Finset.sum_nonneg
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) ↦
              norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
          dsimp [C_Phi]; linarith
        nlinarith [norm_nonneg d₀]
      · have hj0' : ¬ (j.1 = 0) := Nat.ne_of_gt hjpos
        simp only [hj0', j.2, ↓reduceDIte]
        have hop :=
          (auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
        have hle_sum :
            ‖(auxSensMatrix A B K ⟨j.1 - 1, by omega⟩).mulVecLin.toContinuousLinearMap‖ ≤
              C_Phi := by
          have hs := Finset.single_le_sum
            (fun i _ ↦ norm_nonneg (auxSensMatrix A B K i).mulVecLin.toContinuousLinearMap)
            (Finset.mem_univ (⟨j.1 - 1, by omega⟩ : Fin M))
          dsimp [C_Phi]; linarith
        exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdu : ‖q.2 - p.2‖ ≤ C_K * ‖d₀‖ := by
      dsimp [p, q, u₁]
      rw [shiftedDRMPCInput_of_lt K u_star d₀ j.2, add_sub_cancel_left]
      have hop := (K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap.le_opNorm d₀
      have hle_sum : ‖(K ⟨j.1, j.2⟩).mulVecLin.toContinuousLinearMap‖ ≤ C_K := by
        have hs := Finset.single_le_sum
          (fun i _ ↦ norm_nonneg (K i).mulVecLin.toContinuousLinearMap)
          (Finset.mem_univ (⟨j.1, j.2⟩ : Fin M))
        dsimp [C_K]; linarith
      exact hop.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg d₀))
    have hdist_le : dist q p ≤ C_d * ‖d₀‖ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      refine max_le ?_ ?_
      · exact hdx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg d₀))
      · exact hdu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg d₀))
    have hp1_le : ε₁ ‖p.1‖ ≤ (N : ℝ) * K_c * ε₁ ‖x₀‖ := by
      by_cases hj1N : j.1 + 1 < N
      · have hle_obj : ℓ p.1 p.2 ≤ drmpcObjective ℓ A B x₀ u_star := by
          have hsingle := Finset.single_le_sum hterm_nonneg
            (Finset.mem_univ (⟨j.1 + 1, hj1N⟩ : Fin N))
          dsimp [p]
          rw [extendInputZero_of_lt u_star hj1N]
          exact hsingle
        have hle_val : ℓ p.1 p.2 ≤ (N : ℝ) * ε₂ (C_x * ‖x₀‖) :=
          hle_obj.trans (by rw [hV_x₀_eq]; exact hV_le x₀ hx₀)
        have hε_le : ε₁ ‖p.1‖ ≤ ℓ p.1 p.2 := (hℓ.2.2 p.1 hp_mem.1 p.2 hp_mem.2).1
        have hcomp : ε₂ (C_x * ‖x₀‖) ≤ K_c * ε₁ ‖x₀‖ := hKc ‖x₀‖ (norm_nonneg x₀)
        calc ε₁ ‖p.1‖ ≤ ℓ p.1 p.2 := hε_le
          _ ≤ (N : ℝ) * ε₂ (C_x * ‖x₀‖) := hle_val
          _ ≤ (N : ℝ) * (K_c * ε₁ ‖x₀‖) :=
            mul_le_mul_of_nonneg_left hcomp hN_pos_real.le
          _ = (N : ℝ) * K_c * ε₁ ‖x₀‖ := by ring
      · have hjN_eq : j.1 + 1 = N := by have := j.2; omega
        have hp1_zero : p.1 = 0 := by
          change Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1) = 0
          rw [hjN_eq, hopt.1.2.2]
        rw [hp1_zero, norm_zero, hℓ.1.1.map_zero]
        exact mul_nonneg (mul_nonneg hN_pos_real.le hKc_pos.le)
          (hℓ.1.isClassK.nonneg (norm_nonneg x₀))
    have hω_le : ω (dist q p) ≤ ω (C_d * ‖d₀‖) :=
      hω.monotoneOn dist_nonneg (mul_nonneg hCd_pos.le (norm_nonneg d₀)) hdist_le
    have hθ_eq : θ * ((N : ℝ) * K_c * ε₁ ‖x₀‖) = (1 / (2 * (M : ℝ))) * ε₁ ‖x₀‖ := by
      dsimp [θ]
      field_simp
    calc ℓ q.1 q.2 - ℓ p.1 p.2
        ≤ θ * ε₁ ‖p.1‖ + ω (dist q p) := hω_bound p hp_mem q hq_mem
      _ ≤ θ * ((N : ℝ) * K_c * ε₁ ‖x₀‖) + ω (C_d * ‖d₀‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hp1_le hθ_pos.le) hω_le
      _ = (1 / (2 * (M : ℝ))) * ε₁ ‖x₀‖ + ω (C_d * ‖d₀‖) := by rw [hθ_eq]
  have hsum_diff :
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩)) -
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
          (extendInputZero u_star (j.1 + 1))) ≤
      (1 / 2 : ℝ) * ε₁ ‖x₀‖ + σ ‖d₀‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : Fin M,
          (ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) -
            ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
              (extendInputZero u_star (j.1 + 1)))
        ≤ ∑ _j : Fin M, ((1 / (2 * (M : ℝ))) * ε₁ ‖x₀‖ + ω (C_d * ‖d₀‖)) :=
          Finset.sum_le_sum hterm_diff
      _ = (M : ℝ) * ((1 / (2 * (M : ℝ))) * ε₁ ‖x₀‖) + (M : ℝ) * ω (C_d * ‖d₀‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) * ε₁ ‖x₀‖ + σ ‖d₀‖ := by
          have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
          dsimp [σ]
          field_simp
  have hu₀_in : u_star ⟨0, hN_pos⟩ ∈ 𝕌 := by
    simpa [tightenedInputSet_zero] using hopt.1.1 ⟨0, hN_pos⟩
  have hℓ_x₀ : ε₁ ‖x₀‖ ≤ ℓ x₀ (u_star ⟨0, hN_pos⟩) := (hℓ.2.2 x₀ hx₀.1 _ hu₀_in).1
  have hcost_id' :
      drmpcObjective ℓ A B x₁ u₁ + ℓ x₀ (u_star ⟨0, hN_pos⟩) +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u_star) (j.1 + 1))
            (extendInputZero u_star (j.1 + 1)) =
      drmpcObjective ℓ A B x₀ u_star +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ ⟨j.1, by omega⟩) := by
    simpa [x₁, u₁, hκx₀] using hcost_id
  linarith

/-- **Theorem 17 (`RMPCforLSLinear_vs.tex:553`, tempered stage-cost specialization)**:
on possibly unbounded convex polyhedra $\mathbb{X}$ and $\mathbb{U}$, any stage cost satisfying
Assumption 16 (`HasStageCostBounds`) with dilation-comparable bounds $\varepsilon_1, \varepsilon_2$
and $\theta$-relative continuity on $\mathbb{X} \times \mathbb{U}$ yields input-to-state stability
on $\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc_of_tempered {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (hε_comp : ∀ c : ℝ, 1 ≤ c →
      ∃ K_c : ℝ, 0 < K_c ∧ ∀ r : ℝ, 0 ≤ r → ε₂ (c * r) ≤ K_c * ε₁ r)
    (hℓ_mod : ∀ θ : ℝ, 0 < θ → ∃ ω : ℝ → ℝ, ODE.IsClassK ω ∧
      ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌,
        ℓ q.1 q.2 - ℓ p.1 p.2 ≤ θ * ε₁ ‖p.1‖ + ω (dist q p))
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  have hrpi := isFeedbackRPISet_drmpcFeasibleSet hK hM1 hMN h0D h0U hκ
  obtain ⟨α₂, hα₂, hV_le⟩ :=
    exists_isClassKInf_drmpcValue_le hX hU hD_cpt hM1 hMN h0D h0U hℓ
  obtain ⟨σ, hσ, hV_step⟩ :=
    exists_isClassK_drmpcValue_step_le_of_tempered hX hU hD_cpt hK hM1 hMN h0D h0U hℓ
      hε_comp hℓ_mod hκ
  have hα₃ : ODE.IsClassKInf (fun r ↦ (1 / 2 : ℝ) * ε₁ r) := hℓ.1.const_mul (by norm_num)
  exact isDiscreteISSOn_of_issLyapunov hrpi (drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ)
    hℓ.1 hα₂ hα₃ hσ
    (fun x hx ↦ ⟨drmpcValue_ge_of_mem_drmpcFeasibleSet (by omega) h0D hℓ hx, hV_le x hx⟩)
    hV_step

/-- **Theorem 17 (`RMPCforLSLinear_vs.tex:553`, quadratic stage-cost specialization)**:
on possibly unbounded convex polyhedra $\mathbb{X}$ and $\mathbb{U}$, any quadratically bounded
stage cost $c_1 \|x\|^2 \le \ell(x, u) \le c_2 \|x\|^2$ satisfying the quadratic variation bound
$\ell(q_1, q_2) - \ell(p_1, p_2) \le L_1 \|p_1\| \mathrm{dist}(q, p) + L_2 \mathrm{dist}(q, p)^2$
renders the closed-loop DRMPC system input-to-state stable on $\mathcal{X}_N$. -/
theorem isDiscreteISSOn_drmpc_of_quadratic {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {c₁ c₂ L₁ L₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (_hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hℓ_bounds : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, c₁ * ‖x‖ ^ 2 ≤ ℓ x u ∧ ℓ x u ≤ c₂ * ‖x‖ ^ 2)
    (hℓ_var : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌,
      ℓ q.1 q.2 - ℓ p.1 p.2 ≤ L₁ * ‖p.1‖ * dist q p + L₂ * dist q p ^ 2)
    {κ : (n → ℝ) → (m → ℝ)} (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  let ε₁ : ℝ → ℝ := fun r ↦ c₁ * r ^ 2
  let ε₂ : ℝ → ℝ := fun r ↦ c₂ * r ^ 2
  have hε₁ : ODE.IsClassKInf ε₁ := (ODE.isClassKInf_pow two_ne_zero).const_mul hc₁
  have hε₂ : ODE.IsClassKInf ε₂ := (ODE.isClassKInf_pow two_ne_zero).const_mul hc₂
  have hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ := ⟨hε₁, hε₂, hℓ_bounds⟩
  have hε_comp : ∀ c : ℝ, 1 ≤ c →
      ∃ K_c : ℝ, 0 < K_c ∧ ∀ r : ℝ, 0 ≤ r → ε₂ (c * r) ≤ K_c * ε₁ r := by
    intro c hc
    refine ⟨c₂ * c ^ 2 / c₁, by positivity, fun r _ ↦ ?_⟩
    dsimp [ε₁, ε₂]
    have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
    apply le_of_eq
    field_simp
  have hℓ_mod : ∀ θ : ℝ, 0 < θ → ∃ ω : ℝ → ℝ, ODE.IsClassK ω ∧
      ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌,
        ℓ q.1 q.2 - ℓ p.1 p.2 ≤ θ * ε₁ ‖p.1‖ + ω (dist q p) := by
    intro θ hθ
    let C_ω : ℝ := L₁ ^ 2 / (4 * θ * c₁) + L₂ + 1
    have hCω_pos : 0 < C_ω := by positivity
    refine ⟨fun r ↦ C_ω * r ^ 2, (ODE.isClassKInf_pow two_ne_zero).isClassK.const_mul hCω_pos,
      fun p hp q hq ↦ ?_⟩
    have hsq : 0 ≤ (2 * θ * c₁ * ‖p.1‖ - L₁ * dist q p) ^ 2 := sq_nonneg _
    have hden : 0 < 4 * θ * c₁ := by positivity
    have hquad : L₁ * ‖p.1‖ * dist q p ≤
        θ * (c₁ * ‖p.1‖ ^ 2) + (L₁ ^ 2 / (4 * θ * c₁)) * dist q p ^ 2 := by
      have hquad_mul : 4 * θ * c₁ * (L₁ * ‖p.1‖ * dist q p) ≤
          4 * θ * c₁ * (θ * (c₁ * ‖p.1‖ ^ 2) + (L₁ ^ 2 / (4 * θ * c₁)) * dist q p ^ 2) := by
        have hdiv : 4 * θ * c₁ * ((L₁ ^ 2 / (4 * θ * c₁)) * dist q p ^ 2) =
            L₁ ^ 2 * dist q p ^ 2 := by
          have hden_ne : 4 * θ * c₁ ≠ 0 := hden.ne'
          field_simp
        nlinarith [hsq, hdiv]
      exact le_of_mul_le_mul_left hquad_mul hden
    have hvar := hℓ_var p hp q hq
    have hdist_sq : 0 ≤ dist q p ^ 2 := sq_nonneg _
    have hCω_eq : C_ω * dist q p ^ 2 =
        (L₁ ^ 2 / (4 * θ * c₁)) * dist q p ^ 2 + L₂ * dist q p ^ 2 + dist q p ^ 2 := by
      dsimp [C_ω]; ring
    change ℓ q.1 q.2 - ℓ p.1 p.2 ≤ θ * (c₁ * ‖p.1‖ ^ 2) + C_ω * dist q p ^ 2
    linarith
  exact isDiscreteISSOn_drmpc_of_tempered hX hU hD_cpt hK hM1 hMN h0D h0U hℓ hε_comp hℓ_mod hκ

/-- **Theorem 17 (`RMPCforLSLinear_vs.tex:553`, positive-definite quadratic cost)**:
for any positive-definite state weight matrix $Q \succ 0$ (`Matrix.PosDef Q`), the canonical
quadratic stage cost $\ell(x, u) = x^\top Q x$ ensures input-to-state stability of the
closed-loop DRMPC system on $\mathcal{X}_N$ even on unbounded polyhedra $\mathbb{X}$ and
$\mathbb{U}$. -/
theorem isDiscreteISSOn_drmpc_of_posDef {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hX : TauCeti.IsConvexPolyhedron 𝕏) (hU : TauCeti.IsConvexPolyhedron 𝕌)
    (hD_cpt : IsCompact 𝔻) (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {κ : (n → ℝ) → (m → ℝ)}
    (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N (fun x _ ↦ x ⬝ᵥ Q *ᵥ x) κ) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  let C_Q : ℝ := (Fintype.card n : ℝ) * ‖Q.mulVecLin.toContinuousLinearMap‖ + 1
  have hCQ_pos : 0 < C_Q := by
    have : 0 ≤ (Fintype.card n : ℝ) * ‖Q.mulVecLin.toContinuousLinearMap‖ := by positivity
    dsimp [C_Q]; linarith
  have hbilin : ∀ u v : n → ℝ, |u ⬝ᵥ Q *ᵥ v| ≤ C_Q * ‖u‖ * ‖v‖ := by
    intro u v
    have hsum : |u ⬝ᵥ Q *ᵥ v| ≤ ∑ i : n, |u i * (Q *ᵥ v) i| := by
      simpa [dotProduct] using Finset.abs_sum_le_sum_abs (fun i ↦ u i * (Q *ᵥ v) i) Finset.univ
    have hterm : ∀ i : n, |u i * (Q *ᵥ v) i| ≤ ‖u‖ * ‖Q *ᵥ v‖ := by
      intro i
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm (Q *ᵥ v) i)
        (abs_nonneg _) (norm_nonneg u)
    have hQv : ‖Q *ᵥ v‖ ≤ ‖Q.mulVecLin.toContinuousLinearMap‖ * ‖v‖ :=
      Q.mulVecLin.toContinuousLinearMap.le_opNorm v
    calc |u ⬝ᵥ Q *ᵥ v|
        ≤ ∑ _i : n, ‖u‖ * ‖Q *ᵥ v‖ := (hsum.trans (Finset.sum_le_sum fun i _ ↦ hterm i))
      _ = (Fintype.card n : ℝ) * (‖u‖ * ‖Q *ᵥ v‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card n : ℝ) * (‖u‖ * (‖Q.mulVecLin.toContinuousLinearMap‖ * ‖v‖)) := by
          gcongr
      _ = ((Fintype.card n : ℝ) * ‖Q.mulVecLin.toContinuousLinearMap‖) * ‖u‖ * ‖v‖ := by ring
      _ ≤ C_Q * ‖u‖ * ‖v‖ := by
          have h0 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
          dsimp [C_Q]
          nlinarith
  have hc₁_ex : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : n → ℝ, c₁ * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
    by_cases hn : Nonempty n
    · have hS_cpt : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
      have hS_ne : (Metric.sphere (0 : n → ℝ) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hf_cont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ Q *ᵥ x) := by
        have hL : Continuous (fun x : n → ℝ ↦ Q *ᵥ x) :=
          Q.mulVecLin.toContinuousLinearMap.continuous
        exact continuous_id.dotProduct hL
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
      have hx_min_norm : ‖x_min‖ = 1 := mem_sphere_zero_iff_norm.mp hx_min_mem
      have hx_min_ne : x_min ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx_min_norm; norm_num at hx_min_norm
      have hc₁_pos : 0 < x_min ⬝ᵥ Q *ᵥ x_min := by
        simpa using hQ.dotProduct_mulVec_pos hx_min_ne
      refine ⟨x_min ⬝ᵥ Q *ᵥ x_min, hc₁_pos, fun x ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : n → ℝ := (‖x‖⁻¹) • x
        have hy_mem : y ∈ Metric.sphere (0 : n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hx_norm_pos), inv_mul_cancel₀ hx_norm_pos.ne']
        have hy_min : x_min ⬝ᵥ Q *ᵥ x_min ≤ y ⬝ᵥ Q *ᵥ y := hx_min hy_mem
        have hy_quad : y ⬝ᵥ Q *ᵥ y = (‖x‖⁻¹) ^ 2 * (x ⬝ᵥ Q *ᵥ x) := by
          dsimp [y]
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hy_quad] at hy_min
        have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_norm_pos
        calc (x_min ⬝ᵥ Q *ᵥ x_min) * ‖x‖ ^ 2
            ≤ ((‖x‖⁻¹) ^ 2 * (x ⬝ᵥ Q *ᵥ x)) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hy_min hsq_pos.le
          _ = x ⬝ᵥ Q *ᵥ x := by
              rw [inv_pow]
              field_simp [hsq_pos.ne']
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hx0 : x = 0 := by ext i; exact False.elim (hn ⟨i⟩)
      subst hx0; simp
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hc₁_ex
  refine isDiscreteISSOn_drmpc_of_quadratic (L₁ := 2 * C_Q) (L₂ := C_Q) hX hU hD_cpt hK hM1 hMN
    h0D h0U hc₁_pos hCQ_pos (by positivity) hCQ_pos.le ?_ ?_ hκ
  · intro x _ _ _
    refine ⟨hc₁ x, ?_⟩
    have hle := (le_abs_self (x ⬝ᵥ Q *ᵥ x)).trans (hbilin x x)
    linarith [show C_Q * ‖x‖ * ‖x‖ = C_Q * ‖x‖ ^ 2 by ring]
  · intro p _ q _
    have hdiff : q.1 ⬝ᵥ Q *ᵥ q.1 - p.1 ⬝ᵥ Q *ᵥ p.1 =
        (q.1 - p.1) ⬝ᵥ Q *ᵥ p.1 + p.1 ⬝ᵥ Q *ᵥ (q.1 - p.1) +
          (q.1 - p.1) ⬝ᵥ Q *ᵥ (q.1 - p.1) := by
      have hq_eq : q.1 = p.1 + (q.1 - p.1) := (add_sub_cancel p.1 q.1).symm
      conv_lhs => rw [hq_eq]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    rw [hdiff]
    have h1 := (le_abs_self ((q.1 - p.1) ⬝ᵥ Q *ᵥ p.1)).trans (hbilin (q.1 - p.1) p.1)
    have h2 := (le_abs_self (p.1 ⬝ᵥ Q *ᵥ (q.1 - p.1))).trans (hbilin p.1 (q.1 - p.1))
    have h3 := (le_abs_self ((q.1 - p.1) ⬝ᵥ Q *ᵥ (q.1 - p.1))).trans
      (hbilin (q.1 - p.1) (q.1 - p.1))
    have hdx_dist : ‖q.1 - p.1‖ ≤ dist q p := by
      rw [Prod.dist_eq, dist_eq_norm]
      exact le_max_left _ _
    calc (q.1 - p.1) ⬝ᵥ Q *ᵥ p.1 + p.1 ⬝ᵥ Q *ᵥ (q.1 - p.1) +
            (q.1 - p.1) ⬝ᵥ Q *ᵥ (q.1 - p.1)
        ≤ 2 * C_Q * ‖p.1‖ * ‖q.1 - p.1‖ + C_Q * ‖q.1 - p.1‖ * ‖q.1 - p.1‖ := by linarith
      _ ≤ 2 * C_Q * ‖p.1‖ * dist q p + C_Q * dist q p ^ 2 := by
          have hmul1 : 2 * C_Q * ‖p.1‖ * ‖q.1 - p.1‖ ≤ 2 * C_Q * ‖p.1‖ * dist q p :=
            mul_le_mul_of_nonneg_left hdx_dist (by positivity)
          have hmul2 : C_Q * ‖q.1 - p.1‖ * ‖q.1 - p.1‖ ≤ C_Q * dist q p ^ 2 := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hdx_dist 2) hCQ_pos.le
          linarith

/-- **Non-vacuity witness for quadratic stage costs on unbounded polyhedra**:
on `Fin 2 → ℝ` with $A = I_2$, $B = I_2$, $M = 1$, $N = 2$, $K_0 = -I_2$, unbounded polyhedra
$\mathbb{X} = \mathbb{R}^2$, $\mathbb{U} = \mathbb{R}^2$, compact disturbance polytope
$\mathbb{D} = \{d \mid \|d\|_\infty \le 1\}$, and quadratic stage cost $\ell(x, u) = x^\top I_2 x$,
$\ell$ is **not** uniformly continuous on $\mathbb{X} \times \mathbb{U}$, yet a DRMPC feedback law
$\kappa$ exists and renders the closed-loop system input-to-state stable on $\mathcal{X}_2$. -/
theorem exists_isDiscreteISSOn_drmpc_quadratic_unbounded_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (𝕏 𝔻 : Set (Fin 2 → ℝ)) (𝕌 : Set (Fin 2 → ℝ))
      (ℓ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (κ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsDeadbeatGainSeq A B 1 K ∧
        TauCeti.IsConvexPolyhedron 𝕏 ∧ TauCeti.IsConvexPolyhedron 𝕌 ∧ IsCompact 𝔻 ∧
        (0 : Fin 2 → ℝ) ∈ 𝔻 ∧
        (0 : Fin 2 → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K 1 ∧
        ¬ UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌) ∧
        IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ ∧
        IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
  let 𝕏 : Set (Fin 2 → ℝ) := Set.univ
  let 𝕌 : Set (Fin 2 → ℝ) := Set.univ
  let 𝔻 : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ℓ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x _ ↦ x ⬝ᵥ Q *ᵥ x
  let κ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ -x
  have hK : IsDeadbeatGainSeq A B 1 K := by
    rw [isDeadbeatGainSeq_iff]
    simp [A, B, K]
  have hQ : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    have hsq : 0 < x 0 * x 0 + x 1 * x 1 := by
      rcases hne with h0 | h1
      · have : 0 < x 0 * x 0 := mul_self_pos.mpr h0
        linarith [mul_self_nonneg (x 1)]
      · have : 0 < x 1 * x 1 := mul_self_pos.mpr h1
        linarith [mul_self_nonneg (x 0)]
    simpa [Q, dotProduct, Fin.sum_univ_two] using hsq
  have hD_cpt : IsCompact 𝔻 := isCompact_closedBall 0 1
  have h0D : (0 : Fin 2 → ℝ) ∈ 𝔻 := mem_closedBall_self zero_le_one
  have h0U : (0 : Fin 2 → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K 1 := by
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K zero_lt_one, tightenedInputSet_zero,
      Set.mem_pontryaginDiff_iff]
    intro _ _; trivial
  have hnot_uc : ¬ UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌) := by
    intro huc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hclose⟩ := huc 1 zero_lt_one
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / δ)
    let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then (k₀ : ℝ) else 0
    let x₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then (k₀ : ℝ) + δ / 2 else 0
    have hdist : dist (x₁, (0 : Fin 2 → ℝ)) (x₂, (0 : Fin 2 → ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hle : ‖x₁ - x₂‖ ≤ δ / 2 := by
        rw [pi_norm_le_iff_of_nonneg (half_pos hδ).le]
        intro i
        fin_cases i
        · have h0 : ‖(x₁ - x₂) 0‖ = δ / 2 := by
            simp [x₁, x₂, abs_of_pos hδ]
          exact h0.le
        · have h1 : ‖(x₁ - x₂) 1‖ = 0 := by simp [x₁, x₂]
          exact h1.le.trans (half_pos hδ).le
      exact lt_of_le_of_lt hle (half_lt_self hδ)
    have hdiff := hclose (x₁, 0) ⟨trivial, trivial⟩ (x₂, 0) ⟨trivial, trivial⟩ hdist
    have hval1 : ℓ x₁ 0 = (k₀ : ℝ) ^ 2 := by
      simp [ℓ, Q, dotProduct, x₁, Fin.sum_univ_two]; ring
    have hval2 : ℓ x₂ 0 = ((k₀ : ℝ) + δ / 2) ^ 2 := by
      simp [ℓ, Q, dotProduct, x₂, Fin.sum_univ_two]; ring
    change |ℓ x₁ 0 - ℓ x₂ 0| < 1 at hdiff
    rw [hval1, hval2] at hdiff
    have hk₀_pos : 0 < (k₀ : ℝ) := lt_trans (div_pos one_pos hδ) hk₀
    have hk_prod : 1 < (k₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hk₀
    have hneg : (k₀ : ℝ) ^ 2 - ((k₀ : ℝ) + δ / 2) ^ 2 = -((k₀ : ℝ) * δ + δ ^ 2 / 4) := by ring
    rw [hneg, abs_neg, abs_of_pos (by positivity)] at hdiff
    have hsq : 0 < δ ^ 2 / 4 := by positivity
    linarith
  have hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ := by
    intro x₀ _
    let u_star : Fin 2 → Fin 2 → ℝ := fun j ↦ if j.1 = 0 then -x₀ else 0
    have hfeas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K 2 x₀ u_star := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · fin_cases j
        · rw [tightenedInputSet_zero]; trivial
        · rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K zero_lt_one, tightenedInputSet_zero,
            Set.mem_pontryaginDiff_iff]
          intro _ _; trivial
      · fin_cases j
        · rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]; intro _ _; trivial
        · rw [tightenedStateSet_of_ge 𝕏 𝔻 A B K le_rfl (by omega : 1 ≤ 2), tightenedStateSet_one,
            Set.mem_pontryaginDiff_iff]
          intro _ _; trivial
      · rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ,
          Matrix.controlTrajectory_zero, extendInputZero_of_lt u_star zero_lt_two,
          extendInputZero_of_lt u_star one_lt_two]
        simp [A, B, u_star]
    have hopt : IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K 2 ℓ x₀ u_star := by
      refine ⟨hfeas, fun v _ ↦ ?_⟩
      have h1_zero : Matrix.controlTrajectory A B x₀ (extendInputZero u_star) 1 = 0 := by
        rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
          extendInputZero_of_lt u_star zero_lt_two]
        simp [A, B, u_star]
      have hℓ_nn : ∀ x u : Fin 2 → ℝ, 0 ≤ ℓ x u := fun x _ ↦ by
        simp [ℓ, Q, dotProduct, Fin.sum_univ_two]
        linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      rw [drmpcObjective_def, drmpcObjective_def]
      simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one,
        h1_zero]
      have h00 : ℓ 0 (u_star 1) = 0 := by simp [ℓ, Q]
      have h0_eq : u_star 0 = κ x₀ := rfl
      have h1_nn : 0 ≤ ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero v) 1) (v 1) :=
        hℓ_nn _ (v 1)
      have hx₀_eq : ℓ x₀ (u_star 0) = ℓ x₀ (v 0) := rfl
      linarith
    exact ⟨u_star, hopt, fun _ ↦ rfl⟩
  refine ⟨A, B, K, 𝕏, 𝔻, 𝕌, ℓ, κ, hK, TauCeti.isConvexPolyhedron_univ,
    TauCeti.isConvexPolyhedron_univ, hD_cpt, h0D, h0U, hnot_uc, hκ, ?_⟩
  exact isDiscreteISSOn_drmpc_of_posDef TauCeti.isConvexPolyhedron_univ
    TauCeti.isConvexPolyhedron_univ hD_cpt hK le_rfl (by omega) h0D h0U hQ hκ

end DRMPCISSTheorem

end Papers.arxiv_2510_01794
