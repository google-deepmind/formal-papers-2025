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

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Papers.arxiv_2509_10716.CombinatorialSafety

/-!
# Section III (Part 3): Combinatorial CBF-QP (Eq. (18)), Slater Domain, and Continuity

Formalizes the minimum-norm combinatorial CBF-QP controller (Eq. (18)), the open Slater
strictly-feasible neighborhood $\mathcal{D} \supseteq \mathcal{C}$, continuity of the CBF-QP
controller on $\mathcal{D}$, and the full Theorem 1 CBF-QP control-invariance package from
Section III of Ong, Lee, Molnar, Panagou, and Ames (`arXiv:2509.10716v2`), proved under standard
Lean axioms:

1. **Feasible Set Geometry**:
   - Closedness (`isClosed_combinatorialQPFeasibleSet`) and convexity
     (`convex_combinatorialQPFeasibleSet`) of `combinatorialQPFeasibleSet`.
2. **Minimum-Norm Combinatorial CBF-QP (Eq. (18))**:
   - Hilbert-space projection controller `combinatorialCBFQP` and optimality/uniqueness
     characterization `combinatorialCBFQP_spec`.
3. **Slater Domain and Controller Continuity (Proof of Theorem 1)**:
   - Open Slater set `combinatorialSlaterSet`, openness and feasibility package
     `isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond`, continuity on the Slater domain
     `continuousOn_combinatorialCBFQP`, and the complete Theorem 1 CBF-QP safety package
     `combinatorialSafety_slater_and_cbfQP`.
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function Metric Set Topology

section CombinatorialCBFQP

variable {n m p : ℕ}

/-- **Closedness of the combinatorial CBF-QP feasible set (Eq. (18))**:
At every state $\mathbf{x} \in \mathbb{R}^n$, `combinatorialQPFeasibleSet f g h h_piv α x` is
closed in $\mathbb{R}^m$. -/
theorem isClosed_combinatorialQPFeasibleSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (combinatorialQPFeasibleSet f g h h_piv α x) := by
  have heq : combinatorialQPFeasibleSet f g h h_piv α x =
      ⋂ k : Fin p,
        (fun u ↦ barrierDeriv f g (h k) x u) ⁻¹' Ici (-α (pivotShift h_piv (h k) x)) := by
    ext u
    simp [mem_combinatorialQPFeasibleSet_iff]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_Ici.preimage ?_
  have hfun : (fun u : EuclideanSpace ℝ (Fin m) ↦ barrierDeriv f g (h k) x u) =
      fun u ↦
        ODE.lieDeriv f (h k) x + ∑ i : Fin m, ODE.lieDeriv (g i) (h k) x * u.ofLp i := by
    funext u
    exact barrierDeriv_def f g (h k) x u
  rw [hfun]
  fun_prop

private lemma barrierDeriv_affine_comb
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h_k : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    barrierDeriv f g h_k x (a • u₁ + b • u₂) =
      a * barrierDeriv f g h_k x u₁ + b * barrierDeriv f g h_k x u₂ := by
  have hctrl_aff : ctrlAffineSys f g x (a • u₁ + b • u₂) =
      a • ctrlAffineSys f g x u₁ + b • ctrlAffineSys f g x u₂ := by
    simp only [ctrlAffineSys_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, mul_smul]
    calc f x + (∑ i : Fin m, a • u₁.ofLp i • g i x + ∑ i : Fin m, b • u₂.ofLp i • g i x)
        = (a + b) • f x +
            (∑ i : Fin m, a • u₁.ofLp i • g i x + ∑ i : Fin m, b • u₂.ofLp i • g i x) := by
          rw [hab, one_smul]
      _ = (a • f x + ∑ i : Fin m, a • u₁.ofLp i • g i x) +
            (b • f x + ∑ i : Fin m, b • u₂.ofLp i • g i x) := by
          rw [add_smul]; abel
  simp only [barrierDeriv_eq_fderiv_ctrlAffineSys, hctrl_aff, map_add, map_smul, smul_eq_mul]

/-- **Convexity of the combinatorial CBF-QP feasible set (Eq. (18))**:
At every state $\mathbf{x} \in \mathbb{R}^n$, `combinatorialQPFeasibleSet f g h h_piv α x` is
convex in $\mathbb{R}^m$. -/
theorem convex_combinatorialQPFeasibleSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (combinatorialQPFeasibleSet f g h h_piv α x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_combinatorialQPFeasibleSet_iff] at hu₁ hu₂ ⊢
  intro k
  rw [barrierDeriv_affine_comb f g (h k) x u₁ u₂ hab]
  have h1 := mul_le_mul_of_nonneg_left (hu₁ k) ha
  have h2 := mul_le_mul_of_nonneg_left (hu₂ k) hb
  have h3 : a * (-α (pivotShift h_piv (h k) x)) + b * (-α (pivotShift h_piv (h k) x)) =
      -α (pivotShift h_piv (h k) x) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Combinatorial CBF-QP Controller (Eq. (18))**:
At each state $\mathbf{x} \in \mathbb{R}^n$ where `combinatorialQPFeasibleSet f g h h_piv α x` is
nonempty, `combinatorialCBFQP` selects the unique control input $\mathbf{u} \in \mathbb{R}^m$
minimizing $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ subject to the $p$ linear barrier
inequalities $\dot{h}_k(\mathbf{x}, \mathbf{u}) \ge -\alpha(h(\mathbf{x}) +
|h_k(\mathbf{x}) - h(\mathbf{x})|)$. -/
def combinatorialCBFQP
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if hne : (combinatorialQPFeasibleSet f g h h_piv α x).Nonempty then
    (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hne
      (isClosed_combinatorialQPFeasibleSet f g h h_piv α x)
      (convex_combinatorialQPFeasibleSet f g h h_piv α x) (k_des x)).exists.choose
  else k_des x

/-- Whenever `combinatorialQPFeasibleSet f g h h_piv α x` is nonempty, `combinatorialCBFQP` is the
unique global minimizer of the quadratic objective `cbfQPObj k_des x` over the feasible set and
satisfies all $p$ combinatorial barrier inequalities (16). -/
theorem combinatorialCBFQP_spec
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (combinatorialQPFeasibleSet f g h h_piv α x).Nonempty) :
    combinatorialCBFQP f g h h_piv α k_des x ∈
      combinatorialQPFeasibleSet f g h h_piv α x ∧
    (∀ u ∈ combinatorialQPFeasibleSet f g h h_piv α x,
      cbfQPObj k_des x (combinatorialCBFQP f g h h_piv α k_des x) ≤ cbfQPObj k_des x u) ∧
    (∀ u ∈ combinatorialQPFeasibleSet f g h h_piv α x,
      cbfQPObj k_des x u ≤ cbfQPObj k_des x (combinatorialCBFQP f g h h_piv α k_des x) →
      u = combinatorialCBFQP f g h h_piv α k_des x) := by
  have hexU := VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hne
    (isClosed_combinatorialQPFeasibleSet f g h h_piv α x)
    (convex_combinatorialQPFeasibleSet f g h h_piv α x) (k_des x)
  have hmem : combinatorialCBFQP f g h h_piv α k_des x ∈
      VariationalAnalysis.nearestPts (combinatorialQPFeasibleSet f g h h_piv α x) (k_des x) := by
    simp only [combinatorialCBFQP, hne, ↓reduceDIte]
    exact hexU.exists.choose_spec
  have huniq : ∀ y ∈ VariationalAnalysis.nearestPts
      (combinatorialQPFeasibleSet f g h h_piv α x) (k_des x),
      y = combinatorialCBFQP f g h h_piv α k_des x := by
    intro y hy
    simp only [combinatorialCBFQP, hne, ↓reduceDIte]
    exact hexU.unique hy hexU.exists.choose_spec
  rw [VariationalAnalysis.mem_nearestPts_iff] at hmem
  refine ⟨hmem.1, fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · simp only [cbfQPObj_def]
    have hd := hmem.2 u hu
    rw [dist_comm (k_des x), dist_comm (k_des x) u, dist_eq_norm, dist_eq_norm] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  · apply huniq u
    rw [VariationalAnalysis.mem_nearestPts_iff]
    refine ⟨hu, fun z hz ↦ ?_⟩
    have hd1 : dist (k_des x) u ≤ dist (k_des x) (combinatorialCBFQP f g h h_piv α k_des x) := by
      rw [dist_comm, dist_comm (k_des x), dist_eq_norm, dist_eq_norm]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
        (by simpa [cbfQPObj_def, sq] using hle)
    exact hd1.trans (hmem.2 z hz)

/-- **Slater strictly-feasible neighborhood $\mathcal{D}$ (Proof of Theorem 1)**:
The set of states $\mathbf{x} \in \mathbb{R}^n$ at which there exists an input $\mathbf{u}$
satisfying the strict combinatorial CBF inequality (15). -/
def combinatorialSlaterSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ u : EuclideanSpace ℝ (Fin m),
    ∀ k : Fin p, -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u}

theorem combinatorialSlaterSet_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) :
    combinatorialSlaterSet f g h h_piv α =
      {x | ∃ u : EuclideanSpace ℝ (Fin m),
        ∀ k : Fin p, -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u} := by
  rfl

@[simp, grind =]
theorem mem_combinatorialSlaterSet_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {h_piv : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ combinatorialSlaterSet f g h h_piv α ↔
      ∃ u : EuclideanSpace ℝ (Fin m),
        ∀ k : Fin p, -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u := by
  rfl

/-- **Slater Neighborhood Theorem (Proof of Theorem 1)**:
If $\mathbf{f}$ and $\mathbf{g}_i$ are continuous, each $h_k$ is $C^1$, $h_{\rm piv}$ is
continuous, and $\alpha \in \mathcal{K}^{\rm e}$, then `combinatorialSlaterSet f g h h_piv α` is
an open set $\mathcal{D}$ on which `combinatorialCBFQP` is everywhere feasible and satisfies the
barrier condition (16); furthermore, if $h_{\rm piv}$ is a Combinatorial CBF (Definition 4), then
$\mathcal{C} = \{h_{\rm piv} \ge 0\} \subseteq \mathcal{D}$. -/
theorem isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {h_piv : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hpiv : Continuous h_piv) (hα : ODE.IsExtendedClassK α)
    (k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOpen (combinatorialSlaterSet f g h h_piv α) ∧
    (∀ x ∈ combinatorialSlaterSet f g h h_piv α,
      (combinatorialQPFeasibleSet f g h h_piv α x).Nonempty) ∧
    SatisfiesCombinatorialBarrierCondOn f g h h_piv α
      (combinatorialCBFQP f g h h_piv α k_des) (combinatorialSlaterSet f g h h_piv α) ∧
    (IsCombinatorialCBFWithPivot f g h h_piv α →
      ODE.superlevelSafeSet h_piv ⊆ combinatorialSlaterSet f g h h_piv α) := by
  have hop : IsOpen (combinatorialSlaterSet f g h h_piv α) := by
    have heq : combinatorialSlaterSet f g h h_piv α =
        ⋃ u : EuclideanSpace ℝ (Fin m), ⋂ k : Fin p,
          {x | -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u} := by
      ext x
      simp [mem_combinatorialSlaterSet_iff]
    rw [heq]
    refine isOpen_iUnion fun u ↦ isOpen_iInter_of_finite fun k ↦ ?_
    have hcont_lhs : Continuous (fun x ↦ -α (pivotShift h_piv (h k) x)) := by
      have h1 : (fun x ↦ -α (pivotShift h_piv (h k) x)) =
          fun x ↦ -α (h_piv x + |h k x - h_piv x|) := by
        funext x
        rw [pivotShift_def]
      rw [h1]
      have hhk : Continuous (h k) := (hh k).continuous
      have hαc : Continuous α := hα.continuous
      fun_prop
    have hcont_rhs : Continuous (fun x ↦ barrierDeriv f g (h k) x u) := by
      have h1 : Continuous (fun x ↦ fderiv ℝ (h k) x) := (hh k).continuous_fderiv one_ne_zero
      have h2 : Continuous (fun x ↦ ctrlAffineSys f g x u) := by
        have heq2 : (fun x ↦ ctrlAffineSys f g x u) =
            fun x ↦ f x + ∑ i : Fin m, u.ofLp i • g i x := by
          funext x
          exact ctrlAffineSys_def f g x u
        rw [heq2]
        fun_prop
      have heq3 : (fun x ↦ barrierDeriv f g (h k) x u) =
          fun x ↦ fderiv ℝ (h k) x (ctrlAffineSys f g x u) := by
        funext x
        exact barrierDeriv_eq_fderiv_ctrlAffineSys f g (h k) x u
      rw [heq3]
      exact h1.clm_apply h2
    exact isOpen_lt hcont_lhs hcont_rhs
  have hne : ∀ x ∈ combinatorialSlaterSet f g h h_piv α,
      (combinatorialQPFeasibleSet f g h h_piv α x).Nonempty := by
    intro x hx
    rw [mem_combinatorialSlaterSet_iff] at hx
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, mem_combinatorialQPFeasibleSet_iff.mpr fun k ↦ (hu k).le⟩
  have hBC : SatisfiesCombinatorialBarrierCondOn f g h h_piv α
      (combinatorialCBFQP f g h h_piv α k_des) (combinatorialSlaterSet f g h h_piv α) := by
    rw [satisfiesCombinatorialBarrierCondOn_def]
    intro x hx k
    exact mem_combinatorialQPFeasibleSet_iff.mp
      (combinatorialCBFQP_spec f g h h_piv α k_des (hne x hx)).1 k
  have hsub : IsCombinatorialCBFWithPivot f g h h_piv α →
      ODE.superlevelSafeSet h_piv ⊆ combinatorialSlaterSet f g h h_piv α := by
    intro hCBF x hx
    rw [isCombinatorialCBFWithPivot_def] at hCBF
    rw [mem_combinatorialSlaterSet_iff]
    exact hCBF.2.2 x hx
  exact ⟨hop, hne, hBC, hsub⟩

/-- **Continuity of the Combinatorial CBF-QP Controller on the Slater Neighborhood (Theorem 1 &
Theorem 2, Eq. (18))**:
If $\mathbf{f}, \mathbf{g}_i$, $h_{\rm piv}$, and the desired controller $\mathbf{k}_{\rm d}$ are
continuous, each $h_k$ is $C^1$, and $\alpha \in \mathcal{K}^{\rm e}$, then the minimum-norm
CBF-QP controller `combinatorialCBFQP` is **continuous on the open Slater neighborhood**
`combinatorialSlaterSet f g h h_piv α`. -/
theorem continuousOn_combinatorialCBFQP
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {h_piv : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hpiv : Continuous h_piv) (hα : ODE.IsExtendedClassK α)
    (hk_des : Continuous k_des) :
    ContinuousOn (combinatorialCBFQP f g h h_piv α k_des)
      (combinatorialSlaterSet f g h h_piv α) := by
  set D := combinatorialSlaterSet f g h h_piv α
  set k_qp := combinatorialCBFQP f g h h_piv α k_des
  obtain ⟨hD_open, hD_ne, _, _⟩ := isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond
    hf hg hh hpiv hα k_des
  have hcont_cond : ∀ k : Fin p,
      Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        barrierDeriv f g (h k) q.1 q.2 + α (pivotShift h_piv (h k) q.1)) := by
    intro k
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        barrierDeriv f g (h k) q.1 q.2) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          barrierDeriv f g (h k) q.1 q.2) =
          fun q ↦ fderiv ℝ (h k) q.1 (f q.1 + ∑ i : Fin m, q.2.ofLp i • g i q.1) := by
        funext q
        rw [barrierDeriv_eq_fderiv_ctrlAffineSys, ctrlAffineSys_def]
      rw [heq]
      have hfd : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          fderiv ℝ (h k) q.1) := ((hh k).continuous_fderiv one_ne_zero).comp continuous_fst
      have hsum : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          ∑ i : Fin m, q.2.ofLp i • g i q.1) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin m))
          (by simpa using continuous_const) fun i s hi hs ↦ ?_
        simp only [Finset.sum_insert hi]
        exact (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_snd).smul
          ((hg i).comp continuous_fst)).add hs
      have hvec : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          f q.1 + ∑ i : Fin m, q.2.ofLp i • g i q.1) :=
        (hf.comp continuous_fst).add hsum
      exact hfd.clm_apply hvec
    have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        α (pivotShift h_piv (h k) q.1)) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          α (pivotShift h_piv (h k) q.1)) =
          fun q ↦ α (h_piv q.1 + |h k q.1 - h_piv q.1|) := by
        funext q
        rw [pivotShift_def]
      rw [heq]
      have hhk : Continuous (h k) := (hh k).continuous
      have hαc : Continuous α := hα.continuous
      fun_prop
    exact h1.add h2
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hseq⟩ := hnot
  choose x_seq hx_dist hx_far using fun j : ℕ ↦
    hseq (1 / ((j : ℝ) + 1)) (by positivity)
  have hx_lim : Tendsto x_seq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun j hj ↦ (hx_dist j).trans_le ?_⟩
    have hjN : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
    exact (one_div_le_one_div_of_le (by positivity) hjN).trans hN.le
  have hx₀_mem : x₀ ∈ D := hx₀
  rw [mem_combinatorialSlaterSet_iff] at hx₀
  obtain ⟨u_s, hu_s⟩ := hx₀
  have hcont_at_u : ∀ (u : EuclideanSpace ℝ (Fin m)) (k : Fin p),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        barrierDeriv f g (h k) x u + α (pivotShift h_piv (h k) x)) :=
    fun u k ↦ (hcont_cond k).comp (continuous_id.prodMk continuous_const)
  have hus_ev : ∀ᶠ j in atTop,
      u_s ∈ combinatorialQPFeasibleSet f g h h_piv α (x_seq j) := by
    have hall : ∀ᶠ j in atTop, ∀ k : Fin p,
        0 < barrierDeriv f g (h k) (x_seq j) u_s +
          α (pivotShift h_piv (h k) (x_seq j)) := by
      rw [Filter.eventually_all]
      intro k
      have hpos : 0 < barrierDeriv f g (h k) x₀ u_s + α (pivotShift h_piv (h k) x₀) := by
        linarith [hu_s k]
      exact ((hcont_at_u u_s k).continuousAt.tendsto.comp hx_lim).eventually
        (Ioi_mem_nhds hpos)
    filter_upwards [hall] with j hj
    rw [mem_combinatorialQPFeasibleSet_iff]
    intro k
    linarith [hj k]
  have hD_ev : ∀ᶠ j in atTop, x_seq j ∈ D :=
    hx_lim.eventually (hD_open.mem_nhds hx₀_mem)
  have hkdes_lim : Tendsto (k_des ∘ x_seq) atTop (𝓝 (k_des x₀)) :=
    hk_des.continuousAt.tendsto.comp hx_lim
  have hkdes_ev : ∀ᶠ j in atTop, dist (k_des (x_seq j)) (k_des x₀) < 1 / 2 :=
    hkdes_lim.eventually (Metric.ball_mem_nhds (k_des x₀) (by norm_num))
  set R : ℝ := dist u_s (k_des x₀) + 1
  have hbdd_ev : ∀ᶠ j in atTop,
      x_seq j ∈ D ∧ k_qp (x_seq j) ∈ Metric.closedBall (k_des x₀) R := by
    filter_upwards [hD_ev, hus_ev, hkdes_ev] with j hjD hjus hjkd
    refine ⟨hjD, ?_⟩
    rw [Metric.mem_closedBall]
    have hopt :=
      (combinatorialCBFQP_spec f g h h_piv α k_des (hD_ne (x_seq j) hjD)).2.1 u_s hjus
    have hdist_le : dist (k_qp (x_seq j)) (k_des (x_seq j)) ≤ dist u_s (k_des (x_seq j)) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
        (by simpa [cbfQPObj_def, sq] using hopt)
    have htri1 := dist_triangle (k_qp (x_seq j)) (k_des (x_seq j)) (k_des x₀)
    have htri2 := dist_triangle u_s (k_des x₀) (k_des (x_seq j))
    rw [dist_comm (k_des x₀) (k_des (x_seq j))] at htri2
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbdd_ev
  obtain ⟨u_lim, _, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_closedBall (k_des x₀) R).tendsto_subseq
      (fun l : ℕ ↦ (hN (l + N) (Nat.le_add_left N l)).2)
  let ψ : ℕ → ℕ := fun l ↦ φ l + N
  have hψ_top : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun l ↦ Nat.le_add_right (φ l) N) hφ_mono.tendsto_atTop
  have hx_sub : Tendsto (fun l ↦ x_seq (ψ l)) atTop (𝓝 x₀) := hx_lim.comp hψ_top
  have hD_sub : ∀ l, x_seq (ψ l) ∈ D := fun l ↦ (hN (ψ l) (Nat.le_add_left N (φ l))).1
  have hu_lim_feas : u_lim ∈ combinatorialQPFeasibleSet f g h h_piv α x₀ := by
    rw [mem_combinatorialQPFeasibleSet_iff]
    intro k
    have htend := (hcont_cond k).continuousAt.tendsto.comp (hx_sub.prodMk_nhds hu_lim)
    have hge : ∀ l, (0 : ℝ) ≤
        barrierDeriv f g (h k) (x_seq (ψ l)) (k_qp (x_seq (ψ l))) +
          α (pivotShift h_piv (h k) (x_seq (ψ l))) := fun l ↦ by
      have hf_l := mem_combinatorialQPFeasibleSet_iff.mp
        (combinatorialCBFQP_spec f g h h_piv α k_des (hD_ne _ (hD_sub l))).1 k
      linarith
    have hlim0 : (0 : ℝ) ≤
        barrierDeriv f g (h k) x₀ u_lim + α (pivotShift h_piv (h k) x₀) :=
      ge_of_tendsto' htend hge
    linarith
  have hobj_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      cbfQPObj k_des q.1 q.2) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        cbfQPObj k_des q.1 q.2) = fun q ↦ ‖q.2 - k_des q.1‖ ^ 2 := by
      funext q
      exact cbfQPObj_def k_des q.1 q.2
    rw [heq]
    fun_prop
  set u₀ := k_qp x₀
  have hu₀_feas : u₀ ∈ combinatorialQPFeasibleSet f g h h_piv α x₀ :=
    (combinatorialCBFQP_spec f g h h_piv α k_des (hD_ne x₀ hx₀_mem)).1
  have hle_theta : ∀ θ : ℝ, 0 < θ → θ < 1 →
      cbfQPObj k_des x₀ u_lim ≤ cbfQPObj k_des x₀ ((1 - θ) • u₀ + θ • u_s) := by
    intro θ hθ0 hθ1
    set u_θ := (1 - θ) • u₀ + θ • u_s
    have huθ_ev : ∀ᶠ l in atTop,
        u_θ ∈ combinatorialQPFeasibleSet f g h h_piv α (x_seq (ψ l)) := by
      have hall : ∀ᶠ l in atTop, ∀ k : Fin p,
          0 < barrierDeriv f g (h k) (x_seq (ψ l)) u_θ +
            α (pivotShift h_piv (h k) (x_seq (ψ l))) := by
        rw [Filter.eventually_all]
        intro k
        have hpos : 0 < barrierDeriv f g (h k) x₀ u_θ + α (pivotShift h_piv (h k) x₀) := by
          have haff := barrierDeriv_affine_comb f g (h k) x₀ u₀ u_s (sub_add_cancel 1 θ)
          have h1 : (1 - θ) * (-α (pivotShift h_piv (h k) x₀)) ≤
              (1 - θ) * barrierDeriv f g (h k) x₀ u₀ :=
            mul_le_mul_of_nonneg_left
              (mem_combinatorialQPFeasibleSet_iff.mp hu₀_feas k) (by linarith)
          have h2 : θ * (-α (pivotShift h_piv (h k) x₀)) <
              θ * barrierDeriv f g (h k) x₀ u_s :=
            mul_lt_mul_of_pos_left (hu_s k) hθ0
          have hsum : (1 - θ) * (-α (pivotShift h_piv (h k) x₀)) +
              θ * (-α (pivotShift h_piv (h k) x₀)) =
              -α (pivotShift h_piv (h k) x₀) := by ring
          linarith
        exact ((hcont_at_u u_θ k).continuousAt.tendsto.comp hx_sub).eventually
          (Ioi_mem_nhds hpos)
      filter_upwards [hall] with l hl
      rw [mem_combinatorialQPFeasibleSet_iff]
      intro k
      linarith [hl k]
    have hle_ev : ∀ᶠ l in atTop,
        cbfQPObj k_des (x_seq (ψ l)) (k_qp (x_seq (ψ l))) ≤
          cbfQPObj k_des (x_seq (ψ l)) u_θ := by
      filter_upwards [huθ_ev] with l hl
      exact (combinatorialCBFQP_spec f g h h_piv α k_des (hD_ne _ (hD_sub l))).2.1 u_θ hl
    have htend_lhs := hobj_cont.continuousAt.tendsto.comp (hx_sub.prodMk_nhds hu_lim)
    have htend_rhs : Tendsto (fun l ↦ cbfQPObj k_des (x_seq (ψ l)) u_θ) atTop
        (𝓝 (cbfQPObj k_des x₀ u_θ)) :=
      hobj_cont.continuousAt.tendsto.comp (hx_sub.prodMk_nhds (tendsto_const_nhds (x := u_θ)))
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev
  have hlim_opt : cbfQPObj k_des x₀ u_lim ≤ cbfQPObj k_des x₀ u₀ := by
    have hθ_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have huθ_tend : Tendsto (fun j : ℕ ↦
        (1 - (1 : ℝ) / ((j : ℝ) + 2)) • u₀ + ((1 : ℝ) / ((j : ℝ) + 2)) • u_s) atTop (𝓝 u₀) := by
      have h1 : Tendsto (fun j : ℕ ↦ (1 - (1 : ℝ) / ((j : ℝ) + 2)) • u₀) atTop
          (𝓝 (((1 : ℝ) - 0) • u₀)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend).smul (tendsto_const_nhds (x := u₀))
      have h2 : Tendsto (fun j : ℕ ↦ ((1 : ℝ) / ((j : ℝ) + 2)) • u_s) atTop
          (𝓝 ((0 : ℝ) • u_s)) :=
        hθ_tend.smul (tendsto_const_nhds (x := u_s))
      simpa using h1.add h2
    have hobj_tend : Tendsto (fun j : ℕ ↦ cbfQPObj k_des x₀
        ((1 - (1 : ℝ) / ((j : ℝ) + 2)) • u₀ + ((1 : ℝ) / ((j : ℝ) + 2)) • u_s)) atTop
        (𝓝 (cbfQPObj k_des x₀ u₀)) :=
      (hobj_cont.comp ((continuous_const (y := x₀)).prodMk continuous_id)).continuousAt.tendsto.comp
        huθ_tend
    exact ge_of_tendsto' hobj_tend fun j ↦
      hle_theta (1 / ((j : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j])
  have hu_eq : u_lim = u₀ :=
    (combinatorialCBFQP_spec f g h h_piv α k_des (hD_ne x₀ hx₀_mem)).2.2
      u_lim hu_lim_feas hlim_opt
  have hdist_tend : Tendsto (fun l ↦ dist (k_qp (x_seq (ψ l))) u₀) atTop (𝓝 0) := by
    rw [← hu_eq]
    exact tendsto_iff_dist_tendsto_zero.mp hu_lim
  have hε_le : ε ≤ 0 := ge_of_tendsto' hdist_tend fun l ↦ hx_far (ψ l)
  linarith

/-- **Theorem 1 (Full Combinatorial Safety & CBF-QP Control Invariance Package, Eqs. (15)–(18))**:
If $h(\mathbf{x}) = \max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ is a $p$-choose-$r$ Combinatorial CBF
for the continuous control-affine system (1), and $\mathbf{k}_{\rm d}$ is continuous, then the
Slater domain $\mathcal{D} = \mathrm{combinatorialSlaterSet}\ f\ g\ h\ (\max^r h)\ \alpha$ is an
open neighborhood of $\mathcal{C} = \{\max^r h \ge 0\}$ on which the combinatorial CBF-QP
controller (18) is everywhere well-defined, **continuous**, satisfies the $p$ barrier inequalities
(16), renders $\mathcal{C}$ forward invariant, and guarantees at least $r + 1$ primitive
constraints hold at all times $t \ge 0$ along every closed-loop solution in $\mathcal{D}$. -/
theorem combinatorialSafety_slater_and_cbfQP
    (r : Fin p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hCBF : IsCombinatorialCBF r f g h α) (hk_des : Continuous k_des) :
    let h_piv := maxR r h
    let D := combinatorialSlaterSet f g h h_piv α
    let k_qp := combinatorialCBFQP f g h h_piv α k_des
    IsOpen D ∧
    ODE.superlevelSafeSet h_piv ⊆ D ∧
    ContinuousOn k_qp D ∧
    SatisfiesCombinatorialBarrierCondOn f g h h_piv α k_qp D ∧
    ODE.IsForwardInvariantOn (closedLoopField f g k_qp) D (ODE.superlevelSafeSet h_piv) := by
  intro h_piv D k_qp
  have hCBF_piv : IsCombinatorialCBFWithPivot f g h h_piv α := by
    rwa [isCombinatorialCBF_def] at hCBF
  have hCBF' := (isCombinatorialCBFWithPivot_def f g h h_piv α).mp hCBF_piv
  have hpiv_cont : Continuous h_piv := continuous_maxR r fun k ↦ (hCBF'.1 k).continuous
  obtain ⟨hop, _, hBC, hsub⟩ := isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond
    hf hg hCBF'.1 hpiv_cont hCBF'.2.1 k_des
  have hcont : ContinuousOn k_qp D :=
    continuousOn_combinatorialCBFQP hf hg hCBF'.1 hpiv_cont hCBF'.2.1 hk_des
  exact ⟨hop, hsub hCBF_piv, hcont, hBC,
    (combinatorialSafety_isForwardInvariantOn r hCBF'.1 hCBF'.2.1 hBC).1⟩

end CombinatorialCBFQP

end

end Papers.arxiv_2509_10716
