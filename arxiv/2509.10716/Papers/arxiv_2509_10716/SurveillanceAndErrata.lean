module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2509_10716.CombinatorialSafety

/-!
# Section III (Part 4): Theorem 1 Errata Counterexample ($j > r$) and Multi-Agent Surveillance

Formalizes the remaining Section III results of Ong, Lee, Molnar, Panagou, and Ames
(`arXiv:2509.10716v2`, p. 3):

1. **Full-Hypothesis Errata Counterexample for $j > r$ in Theorem 1, Eq. (17)**:
   - `counterexample_thm1_eq17_j_gt_r` refutes the differential inequality (17) for inactive
     order statistics $j > r$ (using $p = 2, r = 1, j = 2$) under every hypothesis of Theorem 1:
     primitive $C^1$ CBFs, a genuine $2$-choose-$1$ Combinatorial CBF, an open neighborhood
     $\mathcal{D} = \mathbb{R}^2 \supset \mathcal{C}$, a globally continuous feedback controller
     satisfying Eq. (16) on $\mathcal{D}$, and a global forward closed-loop trajectory starting in
     $\mathcal{C}$ along which Eq. (17) fails strictly at every $t \ge 0$.
2. **Remark 1 & Example 2 (Multi-Agent Circular/Spherical Surveillance in $\mathbb{R}^d$)**:
   - Canonical multi-agent state stacking and block extraction (`agentBlock`, `stackAgents`) via
     `finProdFinEquiv : Fin p × Fin d ≃ Fin (p * d)`.
   - Primitive surveillance barrier functions $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$
     (`surveillanceAgentBarrier`), safe-set cardinality characterization
     (`surveillance_maxR_nonneg_iff`), $C^1$ regularity (`contDiff_surveillanceAgentBarrier`),
     decoupled single-integrator Lie derivative (`barrierDeriv_surveillanceAgentBarrier`), and
     the Combinatorial CBF certificate (`isCombinatorialCBF_surveillance`) for all $p, d, r$,
     $R > 0$, center $c \in \mathbb{R}^d$, and extended class-$\mathcal{K}$ function $\alpha$.
   - Exact specializations for Example 2 ($p = 3$ robots, $r = 2$) in $\mathbb{R}^2$
     (`example2_threeRobot_twoChoose_surveillance_2d`) and $\mathbb{R}^3$
     (`example2_threeRobot_twoChoose_surveillance_3d`), each with a non-vacuous $2$-of-$3$
     safe configuration witness.
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function Metric Set Topology
open scoped InnerProductSpace

/-! ## 1. Full-Hypothesis Errata Counterexample for $j > r$ in Theorem 1 (Eq. (17)) -/

section ErrataCounterexample

private lemma coord_eq_innerSL_single {p : ℕ} (k : Fin p) :
    (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp k) =
      innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) := by
  funext z
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]

private lemma singleIntegrator_ctrlAffineSys {p : ℕ}
    (z u : EuclideanSpace ℝ (Fin p)) :
    ctrlAffineSys (fun _ : EuclideanSpace ℝ (Fin p) ↦ 0)
      (fun i _ ↦ EuclideanSpace.single i (1 : ℝ)) z u = u := by
  ext j
  simp only [ctrlAffineSys_def, zero_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Counterexample to $j \ge r$ in Theorem 1, Eq. (17) (`arXiv:2509.10716v2`, p. 3,
`version_journal.tex` lines 437–440 and 457–461)**:
For $n = 2, m = 2, p = 2, r = 1$ (0-indexed `r = 0 : Fin 2`, $2$-choose-$1$ CBF), consider the
planar single-integrator system $\dot{\mathbf{x}} = \mathbf{u}$ ($\mathbf{f} = 0$,
$\mathbf{g}_i = \mathbf{e}_i$), primitive $C^1$ CBFs $h_1(x_1, x_2) = x_1$ and
$h_2(x_1, x_2) = x_2$, $\alpha(s) = s \in \mathcal{K}^{\rm e}$, open neighborhood
$\mathcal{D} = \mathbb{R}^2 \supset \mathcal{C}$, and the globally continuous feedback controller
$$\mathbf{k}(\mathbf{x}) = \bigl(\max\{0, -(h(\mathbf{x}) + |x_1 - h(\mathbf{x})|)\},\;
-(h(\mathbf{x}) + |x_2 - h(\mathbf{x})|)\bigr)^\top$$
where $h(\mathbf{x}) = \max\{x_1, x_2\}$. Then:
1. Each $h_k$ is a scalar Control Barrier Function (Definition 1);
2. $h = \max^1 \{h_1, h_2\}$ is a genuine $2$-choose-$1$ Combinatorial CBF (Definition 4);
3. $\mathcal{D} = \mathbb{R}^2$ is an open neighborhood containing $\mathcal{C}$, $\mathbf{k}$ is
   continuous on $\mathbb{R}^2$, and $\mathbf{k}$ satisfies the combinatorial barrier condition
   (16) on all of $\mathcal{D} = \mathbb{R}^2$;
4. The closed-loop trajectory $\mathbf{x}(t) = (1, 2 - 2 e^t)^\top$ starts at
   $\mathbf{x}(0) = (1, 0)^\top \in \mathcal{C}$ and solves $\dot{\mathbf{x}} =
   \mathbf{k}(\mathbf{x})$ globally on $[0, \infty)$;
5. Yet for the inactive rank $j = 2 > r = 1$ (0-indexed `1 : Fin 2`),
   $\max^2 \{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\} = 2 - 2 e^t$ for all $t \ge 0$, so at
   **every** $t \ge 0$,
   $$\frac{d}{dt} \max^2\{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\} = -2 e^t < 2 e^t - 2 =
   -\alpha(\max^2\{h_1(\mathbf{x}(t)), h_2(\mathbf{x}(t))\}),$$
   refuting Eq. (17) for $j > r$ on all of $[0, \infty)$ under every hypothesis of Theorem 1. -/
theorem counterexample_thm1_eq17_j_gt_r :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ ↦ EuclideanSpace.single i 1
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k z ↦ z.ofLp k
    let α : ℝ → ℝ := id
    let k_ctrl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2
        ![max 0 (-pivotShift (maxR (0 : Fin 2) h) (h 0) z),
          -pivotShift (maxR (0 : Fin 2) h) (h 1) z]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![1, 2 - 2 * Real.exp t]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    (∀ k : Fin 2, IsControlBarrierFunction f g (h k)) ∧
    IsCombinatorialCBF (0 : Fin 2) f g h α ∧
    (IsOpen D ∧ ODE.superlevelSafeSet (maxR (0 : Fin 2) h) ⊆ D) ∧
    Continuous k_ctrl ∧
    SatisfiesCombinatorialBarrierCondOn f g h (maxR (0 : Fin 2) h) α k_ctrl D ∧
    (x 0 ∈ ODE.superlevelSafeSet (maxR (0 : Fin 2) h) ∧
      ODE.IsGlobalForwardODESol (closedLoopField f g k_ctrl) D (x 0) x) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (maxR (1 : Fin 2) h ∘ x) (-2 * Real.exp t) t ∧
      -2 * Real.exp t < -α (maxR (1 : Fin 2) h (x t))) := by
  intro f g h α k_ctrl x D
  have hh_cd : ∀ k : Fin 2, ContDiff ℝ 1 (h k) := fun k ↦ by
    change ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp k)
    rw [coord_eq_innerSL_single k]
    exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff
  have hderiv : ∀ (k : Fin 2) (z u : EuclideanSpace ℝ (Fin 2)),
      barrierDeriv f g (h k) z u = u.ofLp k := by
    intro k z u
    rw [barrierDeriv_eq_fderiv_ctrlAffineSys, singleIntegrator_ctrlAffineSys]
    change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp k) z) u = u.ofLp k
    rw [coord_eq_innerSL_single k, ContinuousLinearMap.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  refine ⟨?_, ?_, ⟨isOpen_univ, subset_univ _⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [isControlBarrierFunction_def]
    refine ⟨hh_cd k, id, ODE.isExtendedClassK_id, fun z hz ↦
      ⟨WithLp.toLp 2 ![1, 1], ?_⟩⟩
    rw [hderiv]
    have hz0 : 0 ≤ h k z := ODE.mem_superlevelSafeSet_iff.mp hz
    have hu_pos : (0 : ℝ) < (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp k := by
      fin_cases k <;> simp
    change -h k z < _
    linarith
  · rw [isCombinatorialCBF_def, isCombinatorialCBFWithPivot_def]
    refine ⟨hh_cd, ODE.isExtendedClassK_id, fun z hz ↦ ⟨WithLp.toLp 2 ![1, 1], fun k ↦ ?_⟩⟩
    rw [hderiv]
    have hpiv_nn : 0 ≤ pivotShift (maxR (0 : Fin 2) h) (h k) z :=
      (ODE.mem_superlevelSafeSet_iff.mp hz).trans (le_pivotShift_left _ _ z)
    have hu_pos : (0 : ℝ) < (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp k := by
      fin_cases k <;> simp
    change -pivotShift (maxR (0 : Fin 2) h) (h k) z < _
    linarith
  · have hmax_cont : Continuous (maxR (0 : Fin 2) h) :=
      continuous_maxR (0 : Fin 2) fun k ↦ (hh_cd k).continuous
    have hpiv_cont : ∀ k : Fin 2, Continuous (pivotShift (maxR (0 : Fin 2) h) (h k)) := fun k ↦ by
      have heq : pivotShift (maxR (0 : Fin 2) h) (h k) =
          fun z ↦ maxR (0 : Fin 2) h z + |h k z - maxR (0 : Fin 2) h z| := by
        funext z
        exact pivotShift_def _ _ z
      rw [heq]
      have hhk : Continuous (h k) := (hh_cd k).continuous
      fun_prop
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun z ↦ max 0 (-pivotShift (maxR (0 : Fin 2) h) (h 0) z))
      exact continuous_const.max (hpiv_cont 0).neg
    · change Continuous (fun z ↦ -pivotShift (maxR (0 : Fin 2) h) (h 1) z)
      exact (hpiv_cont 1).neg
  · rw [satisfiesCombinatorialBarrierCondOn_def]
    intro z _ k
    rw [hderiv]
    fin_cases k
    · change -pivotShift (maxR (0 : Fin 2) h) (h 0) z ≤
        max 0 (-pivotShift (maxR (0 : Fin 2) h) (h 0) z)
      exact le_max_right _ _
    · change -pivotShift (maxR (0 : Fin 2) h) (h 1) z ≤
        -pivotShift (maxR (0 : Fin 2) h) (h 1) z
      exact le_rfl
  · rw [ODE.mem_superlevelSafeSet_iff, maxR_fin2_zero_eq_max]
    simp [h, x]
  · refine ⟨rfl, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
    have h_exp : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (Set.mem_Ici.mp ht)
    have hcl : closedLoopField f g k_ctrl (x t) = WithLp.toLp 2 ![0, -2 * Real.exp t] := by
      rw [closedLoopField_def, ← ctrlAffineSys_def, singleIntegrator_ctrlAffineSys]
      have hx0 : h 0 (x t) = 1 := by simp [h, x]
      have hx1 : h 1 (x t) = 2 - 2 * Real.exp t := by simp [h, x]
      have hmax : maxR (0 : Fin 2) h (x t) = 1 := by
        rw [maxR_fin2_zero_eq_max, hx0, hx1]
        exact max_eq_left (by linarith)
      ext i
      fin_cases i
      · change max 0 (-pivotShift (maxR (0 : Fin 2) h) (h 0) (x t)) = 0
        rw [pivotShift_def, hmax, hx0, sub_self, abs_zero, add_zero]
        exact max_eq_left (by norm_num)
      · change -pivotShift (maxR (0 : Fin 2) h) (h 1) (x t) = -2 * Real.exp t
        rw [pivotShift_def, hmax, hx1, abs_of_nonpos (by linarith)]
        ring
    rw [hcl]
    have hx_decomp : x = fun s : ℝ ↦
        (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 - 2 * Real.exp s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s
      ext i
      fin_cases i <;> simp [x, EuclideanSpace.single]
    have hv_decomp : (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(2 * Real.exp t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        WithLp.toLp 2 ![0, -2 * Real.exp t] := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp s) (-(2 * Real.exp t)) t :=
      ((Real.hasDerivAt_exp t).const_mul 2).const_sub 2
    have htoLp : HasDerivAt x (WithLp.toLp 2 ![0, -2 * Real.exp t]) t := by
      rw [hx_decomp, ← hv_decomp]
      exact (hd1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hd2.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    exact htoLp.hasDerivWithinAt
  · intro t ht
    have h_exp : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (Set.mem_Ici.mp ht)
    have hxt : ∀ s : ℝ, maxR (1 : Fin 2) h (x s) = min 1 (2 - 2 * Real.exp s) := by
      intro s
      rw [maxR_fin2_one_eq_min]
      simp [h, x]
    have hfn : (maxR (1 : Fin 2) h ∘ x) = fun s : ℝ ↦ min 1 (2 - 2 * Real.exp s) := by
      funext s
      exact hxt s
    have hlt_exp : Real.log (1 / 2) < t := by
      have hlog : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith [Set.mem_Ici.mp ht]
    have hev : (maxR (1 : Fin 2) h ∘ x) =ᶠ[𝓝 t] fun s : ℝ ↦ 2 - 2 * Real.exp s := by
      rw [hfn]
      filter_upwards [Ioi_mem_nhds hlt_exp] with s hs
      have h12 : (1 / 2 : ℝ) < Real.exp s := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
        exact Real.exp_strictMono (Set.mem_Ioi.mp hs)
      exact min_eq_right (by linarith)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp s) (-2 * Real.exp t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp s) (-(2 * Real.exp t)) t :=
        ((Real.hasDerivAt_exp t).const_mul 2).const_sub 2
      have h2 : -(2 * Real.exp t) = -2 * Real.exp t := by ring
      rwa [h2] at h1
    have hval : maxR (1 : Fin 2) h (x t) = 2 - 2 * Real.exp t := by
      rw [hxt t]
      exact min_eq_right (by linarith)
    exact ⟨hd_exp.congr_of_eventuallyEq hev, by rw [hval]; simp [α]; linarith⟩

end ErrataCounterexample

/-! ## 2. Remark 1 & Example 2: Multi-Agent Surveillance in General Dimension $d$ -/

section MultiAgentSurveillance

variable {p d : ℕ}

/-- Extract the $k$-th robot's state $\mathbf{x}_k \in \mathbb{R}^d$ from the stacked
multi-agent state $\mathbf{x} = [\mathbf{x}_1^\top \cdots \mathbf{x}_p^\top]^\top
\in \mathbb{R}^{p d}$ via `finProdFinEquiv : Fin p × Fin d ≃ Fin (p * d)`. -/
def agentBlock (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ x.ofLp (finProdFinEquiv (k, j)))

theorem agentBlock_def (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) :
    agentBlock k x = WithLp.toLp 2 (fun j : Fin d ↦ x.ofLp (finProdFinEquiv (k, j))) := by
  rfl

@[simp]
theorem agentBlock_ofLp_apply (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) (j : Fin d) :
    (agentBlock k x).ofLp j = x.ofLp (finProdFinEquiv (k, j)) := by
  rfl

/-- Stack $p$ individual agent vectors $\mathbf{x}_1, \dots, \mathbf{x}_p \in \mathbb{R}^d$ into
the joint multi-agent vector $\mathbf{x} = [\mathbf{x}_1^\top \cdots \mathbf{x}_p^\top]^\top
\in \mathbb{R}^{p d}$ via `finProdFinEquiv.symm`. -/
def stackAgents (xs : Fin p → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (p * d)) :=
  WithLp.toLp 2 (fun idx : Fin (p * d) ↦
    (xs (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2)

theorem stackAgents_def (xs : Fin p → EuclideanSpace ℝ (Fin d)) :
    stackAgents xs = WithLp.toLp 2 (fun idx : Fin (p * d) ↦
      (xs (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2) := by
  rfl

@[simp]
theorem stackAgents_ofLp_apply (xs : Fin p → EuclideanSpace ℝ (Fin d)) (idx : Fin (p * d)) :
    (stackAgents xs).ofLp idx =
      (xs (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2 := by
  rfl

@[simp]
theorem agentBlock_stackAgents (xs : Fin p → EuclideanSpace ℝ (Fin d)) (k : Fin p) :
    agentBlock k (stackAgents xs) = xs k := by
  ext j
  simp

@[simp]
theorem stackAgents_agentBlock (x : EuclideanSpace ℝ (Fin (p * d))) :
    stackAgents (fun k ↦ agentBlock k x) = x := by
  ext idx
  simp only [stackAgents_ofLp_apply, agentBlock_ofLp_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private def agentBlockCLM (k : Fin p) :
    EuclideanSpace ℝ (Fin (p * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := agentBlock k
      map_add' := fun x y ↦ by
        ext j
        simp
      map_smul' := fun a x ↦ by
        ext j
        simp }

private lemma agentBlockCLM_apply (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) :
    agentBlockCLM k x = agentBlock k x := rfl

/-- Primitive circular/spherical surveillance barrier function for agent $k$ (Remark 1 &
Example 2, p. 3): $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$, where $R$ is the region
radius and $c \in \mathbb{R}^d$ is the region center. -/
def surveillanceAgentBarrier (R : ℝ) (c : EuclideanSpace ℝ (Fin d)) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin (p * d))) : ℝ :=
  R ^ 2 - ‖c - agentBlock k x‖ ^ 2

theorem surveillanceAgentBarrier_def (R : ℝ) (c : EuclideanSpace ℝ (Fin d)) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin (p * d))) :
    surveillanceAgentBarrier R c k x = R ^ 2 - ‖c - agentBlock k x‖ ^ 2 := by
  rfl

/-- Agent $k$ satisfies $h_k(\mathbf{x}) \ge 0$ if and only if $\mathbf{x}_k$ lies inside the
closed ball $\overline{B}(c, R)$ (Example 2, p. 3). -/
theorem surveillanceAgentBarrier_nonneg_iff {R : ℝ} (hR : 0 ≤ R)
    (c : EuclideanSpace ℝ (Fin d)) (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) :
    0 ≤ surveillanceAgentBarrier R c k x ↔ ‖c - agentBlock k x‖ ≤ R := by
  rw [surveillanceAgentBarrier_def, sub_nonneg]
  exact sq_le_sq₀ (norm_nonneg _) hR

/-- **Exact $p$-choose-$r$ multi-agent surveillance safe-set characterization (Remark 1 &
Example 2, p. 3)**: $\mathbf{x}$ lies in the safe set of $\max^r \{h_k\}_{k=1}^p$ if and only if
at least $r$ agents (0-indexed `r.val + 1`) lie inside the closed ball $\overline{B}(c, R)$. -/
theorem surveillance_maxR_nonneg_iff (r : Fin p) {R : ℝ} (hR : 0 ≤ R)
    (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin (p * d))) :
    x ∈ ODE.superlevelSafeSet (maxR r (surveillanceAgentBarrier R c)) ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ ‖c - agentBlock k x‖ ≤ R).card := by
  rw [mem_safeSet_maxR_iff]
  have hfilt : (Finset.univ.filter fun k : Fin p ↦ 0 ≤ surveillanceAgentBarrier R c k x) =
      (Finset.univ.filter fun k : Fin p ↦ ‖c - agentBlock k x‖ ≤ R) := by
    ext k
    simp [surveillanceAgentBarrier_nonneg_iff hR]
  rw [hfilt]

/-- Each primitive surveillance barrier function $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$
is $C^1$ (in fact smooth) on $\mathbb{R}^{p d}$. -/
theorem contDiff_surveillanceAgentBarrier (R : ℝ) (c : EuclideanSpace ℝ (Fin d)) (k : Fin p) :
    ContDiff ℝ 1 (surveillanceAgentBarrier R c k) := by
  have heq : surveillanceAgentBarrier R c k =
      fun x ↦ R ^ 2 - inner ℝ (c - agentBlockCLM k x) (c - agentBlockCLM k x) := by
    funext x
    rw [surveillanceAgentBarrier_def, real_inner_self_eq_norm_sq, agentBlockCLM_apply]
  rw [heq]
  have hsub : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (p * d)) ↦ c - agentBlockCLM k x) :=
    contDiff_const.sub (agentBlockCLM k).contDiff
  exact contDiff_const.sub (ContDiff.inner ℝ hsub hsub)

private lemma hasFDerivAt_surveillanceAgentBarrier (R : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (k : Fin p) (x : EuclideanSpace ℝ (Fin (p * d))) :
    HasFDerivAt (surveillanceAgentBarrier R c k)
      (((2 : ℝ) • innerSL ℝ (c - agentBlock k x)).comp (agentBlockCLM k)) x := by
  have heq : surveillanceAgentBarrier R c k =
      fun z ↦ R ^ 2 - inner ℝ (c - agentBlockCLM k z) (c - agentBlockCLM k z) := by
    funext z
    rw [surveillanceAgentBarrier_def, real_inner_self_eq_norm_sq, agentBlockCLM_apply]
  rw [heq]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (p * d)) ↦ c - agentBlockCLM k z)
      (-agentBlockCLM k) x := by
    have h0 := (hasFDerivAt_const c x).sub (agentBlockCLM k).hasFDerivAt
    have hfn : ((fun _ : EuclideanSpace ℝ (Fin (p * d)) ↦ c) - fun z ↦ agentBlockCLM k z) =
        fun z ↦ c - agentBlockCLM k z := rfl
    rw [hfn, zero_sub] at h0
    exact h0
  have hinner : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (p * d)) ↦
        inner ℝ (c - agentBlockCLM k z) (c - agentBlockCLM k z))
      (-(((2 : ℝ) • innerSL ℝ (c - agentBlock k x)).comp (agentBlockCLM k))) x := by
    have h1 := HasFDerivAt.inner ℝ hsub hsub
    convert h1 using 1
    ext u
    simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      agentBlockCLM_apply, smul_eq_mul, inner_neg_left, inner_neg_right]
    rw [real_inner_comm (agentBlock k u)]
    ring
  have hdiff := (hasFDerivAt_const (R ^ 2) x).sub hinner
  have hfn : ((fun _ : EuclideanSpace ℝ (Fin (p * d)) ↦ R ^ 2) -
      fun z ↦ inner ℝ (c - agentBlockCLM k z) (c - agentBlockCLM k z)) =
      fun z ↦ R ^ 2 - inner ℝ (c - agentBlockCLM k z) (c - agentBlockCLM k z) := rfl
  rw [hfn, zero_sub, neg_neg] at hdiff
  exact hdiff

/-- Decoupled single-integrator Lie derivative of the primitive surveillance barrier:
$\dot{h}_k(\mathbf{x}, \mathbf{u}) = 2 \langle c - \mathbf{x}_k, \mathbf{u}_k \rangle$. -/
theorem barrierDeriv_surveillanceAgentBarrier (R : ℝ) (c : EuclideanSpace ℝ (Fin d)) (k : Fin p)
    (x u : EuclideanSpace ℝ (Fin (p * d))) :
    barrierDeriv (fun _ : EuclideanSpace ℝ (Fin (p * d)) ↦ 0)
      (fun i _ ↦ EuclideanSpace.single i (1 : ℝ))
      (surveillanceAgentBarrier R c k) x u =
      2 * inner ℝ (c - agentBlock k x) (agentBlock k u) := by
  rw [barrierDeriv_eq_fderiv_ctrlAffineSys, singleIntegrator_ctrlAffineSys,
    (hasFDerivAt_surveillanceAgentBarrier R c k x).fderiv]
  simp [innerSL_apply_apply, agentBlockCLM_apply, inner_sub_left]

/-- Each primitive surveillance barrier $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$ with
$R > 0$ is a scalar Control Barrier Function (Definition 1) for the decoupled multi-agent
single-integrator system $\dot{\mathbf{x}}_k = \mathbf{u}_k$. -/
theorem isControlBarrierFunction_surveillanceAgentBarrier {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin d)) (k : Fin p) :
    IsControlBarrierFunction (fun _ : EuclideanSpace ℝ (Fin (p * d)) ↦ 0)
      (fun i _ ↦ EuclideanSpace.single i (1 : ℝ))
      (surveillanceAgentBarrier R c k) := by
  rw [isControlBarrierFunction_def]
  refine ⟨contDiff_surveillanceAgentBarrier R c k, id, ODE.isExtendedClassK_id, fun x hx ↦ ?_⟩
  refine ⟨stackAgents (fun j ↦ c - agentBlock j x), ?_⟩
  rw [barrierDeriv_surveillanceAgentBarrier, agentBlock_stackAgents, real_inner_self_eq_norm_sq]
  have hx0 : 0 ≤ surveillanceAgentBarrier R c k x := ODE.mem_superlevelSafeSet_iff.mp hx
  by_cases hck : c = agentBlock k x
  · have hval : surveillanceAgentBarrier R c k x = R ^ 2 := by
      simp [surveillanceAgentBarrier_def, hck]
    have hnorm : ‖c - agentBlock k x‖ = 0 := by rw [hck, sub_self, norm_zero]
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    rw [id_eq, hval, hnorm]
    norm_num
    exact hR2
  · have hpos : 0 < ‖c - agentBlock k x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hck))
    simp only [id_eq]
    linarith

/-- **Multi-agent surveillance Combinatorial CBF theorem (Remark 1 & Example 2, p. 3)**:
For any number of robots $p$, workspace dimension $d$, threshold $r \in [p]$, radius $R > 0$,
center $c \in \mathbb{R}^d$, and extended class-$\mathcal{K}$ function $\alpha$, the
$p$-choose-$r$ barrier $h(\mathbf{x}) = \max^r \{R^2 - \|c - \mathbf{x}_k\|_2^2\}_{k=1}^p$
is a valid Combinatorial CBF (Definition 4) for the decoupled single-integrator system
$\dot{\mathbf{x}}_k = \mathbf{u}_k$. The radial inward feedback $\mathbf{u}_k = c - \mathbf{x}_k$
strictly satisfies the pivoted barrier inequality for every robot $k$ simultaneously on
$\mathcal{C}$. -/
theorem isCombinatorialCBF_surveillance (r : Fin p) {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin d)) {α : ℝ → ℝ} (hα : ODE.IsExtendedClassK α) :
    IsCombinatorialCBF r (fun _ : EuclideanSpace ℝ (Fin (p * d)) ↦ 0)
      (fun i _ ↦ EuclideanSpace.single i (1 : ℝ))
      (surveillanceAgentBarrier R c) α := by
  rw [isCombinatorialCBF_def, isCombinatorialCBFWithPivot_def]
  refine ⟨fun k ↦ contDiff_surveillanceAgentBarrier R c k, hα, fun x hx ↦ ?_⟩
  refine ⟨stackAgents (fun k ↦ c - agentBlock k x), fun k ↦ ?_⟩
  rw [barrierDeriv_surveillanceAgentBarrier, agentBlock_stackAgents, real_inner_self_eq_norm_sq]
  have hpiv_nn :
      0 ≤ pivotShift (maxR r (surveillanceAgentBarrier R c))
        (surveillanceAgentBarrier R c k) x :=
    (ODE.mem_superlevelSafeSet_iff.mp hx).trans (le_pivotShift_left _ _ x)
  have hα_nn :
      0 ≤ α (pivotShift (maxR r (surveillanceAgentBarrier R c))
        (surveillanceAgentBarrier R c k) x) :=
    (extendedClassK_nonneg_iff hα).mpr hpiv_nn
  by_cases hck : c = agentBlock k x
  · have hval : surveillanceAgentBarrier R c k x = R ^ 2 := by
      simp [surveillanceAgentBarrier_def, hck]
    have hR2_le : R ^ 2 ≤ pivotShift (maxR r (surveillanceAgentBarrier R c))
        (surveillanceAgentBarrier R c k) x := by
      rw [← hval]
      exact le_pivotShift_right _ _ x
    have hα_pos :
        0 < α (pivotShift (maxR r (surveillanceAgentBarrier R c))
          (surveillanceAgentBarrier R c k) x) :=
      (extendedClassK_pos_iff hα).mpr (lt_of_lt_of_le (sq_pos_of_pos hR) hR2_le)
    have hnorm : ‖c - agentBlock k x‖ = 0 := by rw [hck, sub_self, norm_zero]
    rw [hnorm]
    norm_num
    exact hα_pos
  · have hpos : 0 < ‖c - agentBlock k x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hck))
    linarith

/-- **Example 2 (Planar 3-Robot 2-Choose-3 Circular Surveillance, p. 3)**:
For $p = 3$ planar robots ($\mathbf{x}_k \in \mathbb{R}^2$), circular region $\overline{B}(c, R)$
of radius $R > 0$, and any extended class-$\mathcal{K}$ function $\alpha$:
1. Each $h_k(\mathbf{x}) = R^2 - \|c - \mathbf{x}_k\|_2^2$ is a primitive CBF;
2. $h = \max^2 \{h_1, h_2, h_3\}$ (0-indexed `r = 1 : Fin 3`) is a $3$-choose-$2$ Combinatorial CBF;
3. $\mathbf{x} \in \mathcal{C}$ if and only if at least $2$ of the $3$ robots lie inside the
   circle $\overline{B}(c, R)$;
4. There exists a genuine $2$-of-$3$ safe configuration with robots $0, 1$ inside the circle and
   robot $2$ strictly outside the circle. -/
theorem example2_threeRobot_twoChoose_surveillance_2d {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) {α : ℝ → ℝ} (hα : ODE.IsExtendedClassK α) :
    let f : EuclideanSpace ℝ (Fin (3 * 2)) → EuclideanSpace ℝ (Fin (3 * 2)) := fun _ ↦ 0
    let g : Fin (3 * 2) → EuclideanSpace ℝ (Fin (3 * 2)) → EuclideanSpace ℝ (Fin (3 * 2)) :=
      fun i _ ↦ EuclideanSpace.single i 1
    let h := surveillanceAgentBarrier (p := 3) R c
    (∀ k : Fin 3, IsControlBarrierFunction f g (h k)) ∧
    IsCombinatorialCBF (1 : Fin 3) f g h α ∧
    (∀ x, x ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) ↔
      2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ ‖c - agentBlock k x‖ ≤ R).card) ∧
    (∃ x : EuclideanSpace ℝ (Fin (3 * 2)),
      x ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) ∧
      ‖c - agentBlock (0 : Fin 3) x‖ ≤ R ∧
      ‖c - agentBlock (1 : Fin 3) x‖ ≤ R ∧
      R < ‖c - agentBlock (2 : Fin 3) x‖) := by
  intro f g h
  refine ⟨fun k ↦ isControlBarrierFunction_surveillanceAgentBarrier hR c k,
    isCombinatorialCBF_surveillance (1 : Fin 3) hR c hα,
    fun x ↦ surveillance_maxR_nonneg_iff (1 : Fin 3) hR.le c x, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin (3 * 2)) :=
    stackAgents ![c, c, c + (2 * R) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]
  have h0 : ‖c - agentBlock (0 : Fin 3) x₀‖ ≤ R := by
    simp [x₀, hR.le]
  have h1 : ‖c - agentBlock (1 : Fin 3) x₀‖ ≤ R := by
    simp [x₀, hR.le]
  have h2_norm : ‖c - agentBlock (2 : Fin 3) x₀‖ = 2 * R := by
    have hsub : c - agentBlock (2 : Fin 3) x₀ =
        -((2 * R) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simp [x₀]
    rw [hsub, norm_neg, norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 2 * R)]
    simp
  have h2 : R < ‖c - agentBlock (2 : Fin 3) x₀‖ := by
    rw [h2_norm]
    linarith
  have hsafe : x₀ ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) := by
    rw [surveillance_maxR_nonneg_iff (1 : Fin 3) hR.le c x₀]
    have hsub_fin : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun k : Fin 3 ↦ ‖c - agentBlock k x₀‖ ≤ R) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    calc (1 : Fin 3).val + 1 = ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).card := by decide
      _ ≤ (Finset.univ.filter (fun k : Fin 3 ↦ ‖c - agentBlock k x₀‖ ≤ R)).card :=
        Finset.card_le_card hsub_fin
  exact ⟨x₀, hsafe, h0, h1, h2⟩

/-- **Example 2 (3D Spherical 3-Robot 2-Choose-3 Surveillance, p. 3)**:
Spatial $\mathbb{R}^3$ specialization of multi-agent surveillance for $p = 3$ robots, spherical
region $\overline{B}(c, R)$ of radius $R > 0$, and any extended class-$\mathcal{K}$ function
$\alpha$, proving the primitive CBFs, the $3$-choose-$2$ Combinatorial CBF property, the
cardinality safe-set characterization, and a non-vacuous $2$-of-$3$ configuration witness. -/
theorem example2_threeRobot_twoChoose_surveillance_3d {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 3)) {α : ℝ → ℝ} (hα : ODE.IsExtendedClassK α) :
    let f : EuclideanSpace ℝ (Fin (3 * 3)) → EuclideanSpace ℝ (Fin (3 * 3)) := fun _ ↦ 0
    let g : Fin (3 * 3) → EuclideanSpace ℝ (Fin (3 * 3)) → EuclideanSpace ℝ (Fin (3 * 3)) :=
      fun i _ ↦ EuclideanSpace.single i 1
    let h := surveillanceAgentBarrier (p := 3) R c
    (∀ k : Fin 3, IsControlBarrierFunction f g (h k)) ∧
    IsCombinatorialCBF (1 : Fin 3) f g h α ∧
    (∀ x, x ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) ↔
      2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ ‖c - agentBlock k x‖ ≤ R).card) ∧
    (∃ x : EuclideanSpace ℝ (Fin (3 * 3)),
      x ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) ∧
      ‖c - agentBlock (0 : Fin 3) x‖ ≤ R ∧
      ‖c - agentBlock (1 : Fin 3) x‖ ≤ R ∧
      R < ‖c - agentBlock (2 : Fin 3) x‖) := by
  intro f g h
  refine ⟨fun k ↦ isControlBarrierFunction_surveillanceAgentBarrier hR c k,
    isCombinatorialCBF_surveillance (1 : Fin 3) hR c hα,
    fun x ↦ surveillance_maxR_nonneg_iff (1 : Fin 3) hR.le c x, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin (3 * 3)) :=
    stackAgents ![c, c, c + (2 * R) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)]
  have h0 : ‖c - agentBlock (0 : Fin 3) x₀‖ ≤ R := by
    simp [x₀, hR.le]
  have h1 : ‖c - agentBlock (1 : Fin 3) x₀‖ ≤ R := by
    simp [x₀, hR.le]
  have h2_norm : ‖c - agentBlock (2 : Fin 3) x₀‖ = 2 * R := by
    have hsub : c - agentBlock (2 : Fin 3) x₀ =
        -((2 * R) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      simp [x₀]
    rw [hsub, norm_neg, norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 2 * R)]
    simp
  have h2 : R < ‖c - agentBlock (2 : Fin 3) x₀‖ := by
    rw [h2_norm]
    linarith
  have hsafe : x₀ ∈ ODE.superlevelSafeSet (maxR (1 : Fin 3) h) := by
    rw [surveillance_maxR_nonneg_iff (1 : Fin 3) hR.le c x₀]
    have hsub_fin : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun k : Fin 3 ↦ ‖c - agentBlock k x₀‖ ≤ R) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    calc (1 : Fin 3).val + 1 = ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).card := by decide
      _ ≤ (Finset.univ.filter (fun k : Fin 3 ↦ ‖c - agentBlock k x₀‖ ≤ R)).card :=
        Finset.card_le_card hsub_fin
  exact ⟨x₀, hsafe, h0, h1, h2⟩

end MultiAgentSurveillance

end

end Papers.arxiv_2509_10716
