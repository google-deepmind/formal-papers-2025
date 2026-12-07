module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.AssumptionComparisons
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Minimax, Quadratic N-Player, and Mobile Robot Control Games

Formalizes the quadratic and distributed control game classes from Section 4 and Appendices C–D of
Yoon–Choudhury–Loizou (`arXiv:2501.08263v2`):

- **Regularized bilinear minimax game** (`1_arxiv.tex:609-615, 1522-1537`):
  `bilinearMinimaxGame`, `lmax_bilinearMinimaxGame`, `existsUnique_equilibrium_bilinearMinimaxGame`,
  and `bilinearMinimaxGame_zero_witness`.
- **Quadratic `n`-player game** (`1_arxiv.tex:673-685, 1392-1427, 1538-1543`):
  `quadNPlayerGame`, `isStronglyMonotoneOperator_quadNPlayerGame`,
  `existsUnique_equilibrium_quadNPlayerGame`, and `quadNPlayerGame_zero_witness`.
- **Distributed mobile robot control** (`1_arxiv.tex:740-746, 1428-1445`): `robotControlGame`
  under diagonal dominance and the concrete 5-robot instance `robotControl5Game`.
-/

public section

open scoped InnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2501_08263

section QuadraticHelpers

private lemma piLp_norm_sq_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) : ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 E x

private lemma piLp_inner_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x y : PiLp 2 E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, ⟪x.ofLp i, y.ofLp i⟫_ℝ := by
  simpa [RCLike.inner_apply, mul_comm] using PiLp.inner_apply (𝕜 := ℝ) x y

private lemma continuous_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset γ) (f : γ → α → β)
    (hf : ∀ c ∈ s, Continuous (f c)) : Continuous fun a ↦ ∑ c ∈ s, f c a := by classical
  exact Finset.induction_on s (fun _ ↦ continuous_const) (fun a s ha ih h ↦ by
    simp_rw [Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self a s)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))) hf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_add {f g : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {f g : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_sum {ι : Type*} (s : Finset ι) (f : ι → H → ℝ) (f' : ι → H) (x : H)
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by classical
  exact Finset.induction_on s (fun _ ↦ by simp [hasGradientAt_const]) (fun a s ha ih h ↦ by
    simpa only [Finset.sum_insert ha] using hasGradientAt_add
      (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) hf

private lemma hasGradientAt_half_norm_sq_sub (a : ℝ) (c x : H) :
    HasGradientAt (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2) (a • (x - c)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr <| (((hasFDerivAt_id x).sub_const c).norm_sq.const_mul
    (a / 2)).congr_fderiv (by ext v; simp; ring)

private lemma hasGradientAt_half_quad_form {A : H →L[ℝ] H} (hAsym : IsSelfAdjoint A) (x : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪y, A y⟫_ℝ) (A x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr <|
    (((hasFDerivAt_id x).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv (by
      ext v; simp [real_inner_comm v (A x), ← A.adjoint_inner_left, hAsym.adjoint_eq]; ring)

private lemma hasGradientAt_inner_left (g y : H) : HasGradientAt (fun z : H ↦ ⟪g, z⟫_ℝ) g y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ g).hasFDerivAt

private lemma hasGradientAt_inner_right (g y : H) : HasGradientAt (fun z : H ↦ ⟪z, g⟫_ℝ) g y := by
  simpa only [real_inner_comm] using hasGradientAt_inner_left g y

end QuadraticHelpers

section BilinearMinimax

/-! ### (D) Regularized Bilinear Minimax Game (`1_arxiv.tex:609-615, 1522-1537`) -/

/-- For `0 ≤ μ`, `Lmax (fun _ : Fin 2 ↦ μ) = μ` (`1_arxiv.tex:1536`). -/
theorem lmax_bilinearMinimaxGame {μ : ℝ} (hμ : 0 ≤ μ) : Lmax (fun _ : Fin 2 ↦ μ) = μ :=
  le_antisymm ((lmax_le_iff hμ).mpr fun _ ↦ le_rfl) (le_lmax (fun _ : Fin 2 ↦ μ) 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Regularized two-player bilinear minimax game (`1_arxiv.tex:1526`):
`ℒ(u, v) = (μ / 2) ‖u‖² + ⟨g, u⟩ + ⟨u, B v⟩ - ⟨h, v⟩ - (μ / 2) ‖v‖²`. -/
@[expose] noncomputable def bilinearMinimaxGame (μ : ℝ) (B : H →L[ℝ] H) (g h : H) :
    MpFLGame (Fin 2) (fun _ ↦ H) where
  f i x :=
    let L := (μ / 2) * ‖x.ofLp 0‖ ^ 2 + ⟪g, x.ofLp 0⟫_ℝ + ⟪x.ofLp 0, B (x.ofLp 1)⟫_ℝ -
      ⟪h, x.ofLp 1⟫_ℝ - (μ / 2) * ‖x.ofLp 1‖ ^ 2
    if i = 0 then L else -L
  grad i x :=
    if i = 0 then μ • x.ofLp 0 + g + B (x.ofLp 1) else μ • x.ofLp 1 + h - B.adjoint (x.ofLp 0)

/-- Objective evaluation for player 0 in `bilinearMinimaxGame`. -/
@[simp] theorem bilinearMinimaxGame_f_zero (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (x : PiLp 2 fun _ : Fin 2 ↦ H) : (bilinearMinimaxGame μ B g h).f 0 x =
      (μ / 2) * ‖x.ofLp 0‖ ^ 2 + ⟪g, x.ofLp 0⟫_ℝ + ⟪x.ofLp 0, B (x.ofLp 1)⟫_ℝ -
        ⟪h, x.ofLp 1⟫_ℝ - (μ / 2) * ‖x.ofLp 1‖ ^ 2 := rfl

/-- Objective evaluation for player 1 in `bilinearMinimaxGame`. -/
@[simp] theorem bilinearMinimaxGame_f_one (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (x : PiLp 2 fun _ : Fin 2 ↦ H) : (bilinearMinimaxGame μ B g h).f 1 x =
      -((μ / 2) * ‖x.ofLp 0‖ ^ 2 + ⟪g, x.ofLp 0⟫_ℝ + ⟪x.ofLp 0, B (x.ofLp 1)⟫_ℝ -
        ⟪h, x.ofLp 1⟫_ℝ - (μ / 2) * ‖x.ofLp 1‖ ^ 2) := rfl

/-- Gradient evaluation for player 0 in `bilinearMinimaxGame`. -/
@[simp] theorem bilinearMinimaxGame_grad_zero (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (x : PiLp 2 fun _ : Fin 2 ↦ H) :
    (bilinearMinimaxGame μ B g h).grad 0 x = μ • x.ofLp 0 + g + B (x.ofLp 1) := rfl

/-- Gradient evaluation for player 1 in `bilinearMinimaxGame`. -/
@[simp] theorem bilinearMinimaxGame_grad_one (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (x : PiLp 2 fun _ : Fin 2 ↦ H) :
    (bilinearMinimaxGame μ B g h).grad 1 x = μ • x.ofLp 1 + h - B.adjoint (x.ofLp 0) := rfl

private lemma bilinearMinimaxGame_slice_hasGradientAt (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (i : Fin 2) (x : PiLp 2 fun _ : Fin 2 ↦ H) (y : H) :
    HasGradientAt (fun z ↦ (bilinearMinimaxGame μ B g h).f i (updatePlayer x i z))
      ((bilinearMinimaxGame μ B g h).grad i (updatePlayer x i y)) y := by
  have hg : HasGradientAt (fun z : H ↦ (μ / 2) * ‖z‖ ^ 2) (μ • y) y := by
    simpa using hasGradientAt_half_norm_sq_sub μ 0 y
  fin_cases i
  · have ht := hasGradientAt_sub (hasGradientAt_add (hasGradientAt_add hg
        (hasGradientAt_inner_left g y)) (hasGradientAt_inner_right (B (x.ofLp 1)) y))
      (hasGradientAt_const y (⟪h, x.ofLp 1⟫_ℝ + (μ / 2) * ‖x.ofLp 1‖ ^ 2))
    rw [show μ • y + g + B (x.ofLp 1) - 0 = (bilinearMinimaxGame μ B g h).grad 0
      (updatePlayer x 0 y) by simp] at ht
    exact ht.congr_of_eventuallyEq (.of_forall fun z ↦ by simp [bilinearMinimaxGame]; ring)
  · have hB : HasGradientAt (fun z : H ↦ ⟪x.ofLp 0, B z⟫_ℝ) (B.adjoint (x.ofLp 0)) y := by
      simpa only [B.adjoint_inner_left] using hasGradientAt_inner_left (B.adjoint (x.ofLp 0)) y
    have ht := hasGradientAt_add (hasGradientAt_const y (-((μ / 2) * ‖x.ofLp 0‖ ^ 2 +
        ⟪g, x.ofLp 0⟫_ℝ))) (hasGradientAt_sub (hasGradientAt_add hg (hasGradientAt_inner_left h y))
      hB)
    rw [show 0 + (μ • y + h - B.adjoint (x.ofLp 0)) = (bilinearMinimaxGame μ B g h).grad 1
      (updatePlayer x 1 y) by simp] at ht
    exact ht.congr_of_eventuallyEq (.of_forall fun z ↦ by simp [bilinearMinimaxGame]; ring)

private lemma bilinearMinimaxGame_cvx_sm {μ : ℝ} (hμ : 0 ≤ μ) (B : H →L[ℝ] H) (g h : H) :
    HasCVX (bilinearMinimaxGame μ B g h) ∧ HasSM (bilinearMinimaxGame μ B g h) (fun _ ↦ μ) :=
  slice_smul_cvx_sm (fun _ ↦ hμ) (bilinearMinimaxGame_slice_hasGradientAt μ B g h)
    fun i _ y z ↦ by fin_cases i <;> simp [smul_sub]

/-- `bilinearMinimaxGame` satisfies `(CVX)` whenever `0 ≤ μ` (`1_arxiv.tex:1526-1536`). -/
theorem hasCVX_bilinearMinimaxGame {μ : ℝ} (hμ : 0 ≤ μ) (B : H →L[ℝ] H) (g h : H) :
    HasCVX (bilinearMinimaxGame μ B g h) := (bilinearMinimaxGame_cvx_sm hμ B g h).1

/-- `bilinearMinimaxGame` satisfies `(SM)` with `L₀ = L₁ = μ` for `0 ≤ μ`
(`1_arxiv.tex:1532-1536`). -/
theorem hasSM_bilinearMinimaxGame {μ : ℝ} (hμ : 0 ≤ μ) (B : H →L[ℝ] H) (g h : H) :
    HasSM (bilinearMinimaxGame μ B g h) (fun _ ↦ μ) := (bilinearMinimaxGame_cvx_sm hμ B g h).2

private lemma bilinearMinimax_grad_sub (μ : ℝ) (B : H →L[ℝ] H) (g h : H)
    (x y : PiLp 2 fun _ : Fin 2 ↦ H) : (jointGrad (bilinearMinimaxGame μ B g h) x -
      jointGrad (bilinearMinimaxGame μ B g h) y).ofLp 0 =
      μ • (x.ofLp 0 - y.ofLp 0) + B (x.ofLp 1 - y.ofLp 1) ∧
    (jointGrad (bilinearMinimaxGame μ B g h) x -
      jointGrad (bilinearMinimaxGame μ B g h) y).ofLp 1 =
      μ • (x.ofLp 1 - y.ofLp 1) - B.adjoint (x.ofLp 0 - y.ofLp 0) := by
  simp only [WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply, bilinearMinimaxGame_grad_zero,
    bilinearMinimaxGame_grad_one, smul_sub, map_sub]; constructor <;> abel

/-- `jointGrad (bilinearMinimaxGame μ B g h)` is `μ`-strongly monotone (`1_arxiv.tex:1530`). -/
theorem isStronglyMonotoneOperator_bilinearMinimaxGame (μ : ℝ) (B : H →L[ℝ] H) (g h : H) :
    IsStronglyMonotoneOperator μ (jointGrad (bilinearMinimaxGame μ B g h)) := by
  intro x y; rcases bilinearMinimax_grad_sub μ B g h x y with ⟨h0, h1⟩
  rw [piLp_inner_eq_sum, piLp_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    B.adjoint_inner_left, real_inner_comm (B (x.ofLp 1 - y.ofLp 1))]
  rw [← inner_sub_left, ← inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith

/-- `jointGrad (bilinearMinimaxGame μ B g h)` is `√(‖B‖² + μ²)`-Lipschitz (`1_arxiv.tex:1530`). -/
theorem lipschitzWith_bilinearMinimaxGame (μ : ℝ) (B : H →L[ℝ] H) (g h : H) :
    LipschitzWith (Real.toNNReal √(‖B‖ ^ 2 + μ ^ 2))
      (jointGrad (bilinearMinimaxGame μ B g h)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rcases bilinearMinimax_grad_sub μ B g h x y with ⟨h0, h1⟩
  set du := x.ofLp 0 - y.ofLp 0; set dv := x.ofLp 1 - y.ofLp 1
  have hBdv := (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm dv) 2).trans_eq (mul_pow _ _ _)
  have hBdu := (pow_le_pow_left₀ (norm_nonneg _) (B.adjoint.le_opNorm du) 2).trans_eq
    (by rw [mul_pow, LinearIsometryEquiv.norm_map])
  have hadj : ⟪dv, B.adjoint du⟫_ℝ = ⟪B dv, du⟫_ℝ := by
    rw [real_inner_comm, B.adjoint_inner_left, real_inner_comm]
  rw [mul_pow, Real.sq_sqrt (by positivity), piLp_norm_sq_eq_sum, piLp_norm_sq_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, norm_add_sq_real, norm_sub_sq_real, norm_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_left, hadj, real_inner_comm (B dv) du]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]; nlinarith

private noncomputable def bilinearMinimaxLin (μ : ℝ) (B : H →L[ℝ] H) :
    (PiLp 2 fun _ : Fin 2 ↦ H) →L[ℝ] (PiLp 2 fun _ : Fin 2 ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦
    if i = 0 then μ • x.ofLp 0 + B (x.ofLp 1) else μ • x.ofLp 1 - B.adjoint (x.ofLp 0)
  map_add' x y := by ext i; fin_cases i <;> simp [smul_add, map_add] <;> abel
  map_smul' c x := by ext i; fin_cases i <;> simp [smul_comm c μ, map_smul, smul_sub]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_const.smul (PiLp.continuous_apply 2 _ 0)).add
        (B.continuous.comp (PiLp.continuous_apply 2 _ 1))
    · exact (continuous_const.smul (PiLp.continuous_apply 2 _ 1)).sub
        (B.adjoint.continuous.comp (PiLp.continuous_apply 2 _ 0))

/-- For `0 < μ`, `bilinearMinimaxGame μ B g h` admits a unique equilibrium `xStar` satisfying
`jointGrad = 0`, `(QSM)` with `μ`, and `(SCO)` with `(‖B‖² + μ²) / μ` (`1_arxiv.tex:1522-1537`). -/
theorem existsUnique_equilibrium_bilinearMinimaxGame {μ : ℝ} (hμ : 0 < μ) (B : H →L[ℝ] H)
    (g h : H) :
    ∃! xStar : PiLp 2 fun _ : Fin 2 ↦ H,
      IsEquilibrium (bilinearMinimaxGame μ B g h).f xStar ∧
      jointGrad (bilinearMinimaxGame μ B g h) xStar = 0 ∧
      HasQSM (bilinearMinimaxGame μ B g h) xStar μ ∧
      HasSCO (bilinearMinimaxGame μ B g h) xStar ((‖B‖ ^ 2 + μ ^ 2) / μ) := by
  have hsq : (Real.toNNReal √(‖B‖ ^ 2 + μ ^ 2) : ℝ) ^ 2 / μ = (‖B‖ ^ 2 + μ ^ 2) / μ := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  exact hsq ▸ existsUnique_equilibrium_of_affine_lip (E := fun _ : Fin 2 ↦ H)
    (bilinearMinimaxLin μ B) (WithLp.toLp 2 fun i ↦ if i = 0 then g else h)
    (fun x ↦ by ext i; fin_cases i <;> simp [bilinearMinimaxLin] <;> abel)
    (hasCVX_bilinearMinimaxGame hμ.le B g h) hμ
    (isStronglyMonotoneOperator_bilinearMinimaxGame μ B g h)
    (Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (lipschitzWith_bilinearMinimaxGame μ B g h)

/-- Concrete joint witness at `xStar = 0` for `bilinearMinimaxGame μ B 0 0` (`0 < μ`)
(`1_arxiv.tex:1522-1537`). -/
theorem bilinearMinimaxGame_zero_witness {μ : ℝ} (hμ : 0 < μ) (B : H →L[ℝ] H) :
    HasCVX (bilinearMinimaxGame μ B 0 0) ∧ HasSM (bilinearMinimaxGame μ B 0 0) (fun _ ↦ μ) ∧
    Lmax (fun _ : Fin 2 ↦ μ) = μ ∧ IsUniqueEquilibrium (bilinearMinimaxGame μ B 0 0).f 0 ∧
    HasQSM (bilinearMinimaxGame μ B 0 0) 0 μ ∧
    HasSCO (bilinearMinimaxGame μ B 0 0) 0 ((‖B‖ ^ 2 + μ ^ 2) / μ) := by
  obtain ⟨xStar, ⟨_, _, hqsm, hsco⟩, _⟩ := existsUnique_equilibrium_bilinearMinimaxGame hμ B 0 0
  have hcvx := hasCVX_bilinearMinimaxGame hμ.le B 0 0
  have h0 : xStar = 0 := (hqsm.1.2 0 ((isEquilibrium_iff_jointGrad_eq_zero hcvx 0).mpr
    (by ext i; fin_cases i <;> simp))).symm
  exact ⟨hcvx, hasSM_bilinearMinimaxGame hμ.le B 0 0, lmax_bilinearMinimaxGame hμ.le,
    h0 ▸ hqsm.1, h0 ▸ hqsm, h0 ▸ hsco⟩

end BilinearMinimax

section QuadraticNPlayer

/-! ### (E) Quadratic `n`-Player Game (`1_arxiv.tex:673-685, 1392-1427, 1538-1543`) -/

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic `n`-player game (`1_arxiv.tex:1403, 1408`):
`fᵢ(x) = (1 / 2) ⟨xⁱ, Aᵢ xⁱ⟩ + ⟨aᵢ, xⁱ⟩ + ∑_{j ≠ i} ⟨xⁱ, Bᵢⱼ xʲ⟩`. -/
@[expose] noncomputable def quadNPlayerGame (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) : MpFLGame (Fin n) (fun _ ↦ H) where
  f i x := (1 / 2 : ℝ) * ⟪x.ofLp i, A i (x.ofLp i)⟫_ℝ + ⟪a i, x.ofLp i⟫_ℝ +
    ∑ j ∈ Finset.univ.erase i, ⟪x.ofLp i, B i j (x.ofLp j)⟫_ℝ
  grad i x := A i (x.ofLp i) + a i + ∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j)

/-- Objective evaluation for `quadNPlayerGame`. -/
@[simp] theorem quadNPlayerGame_f_apply (A : Fin n → H →L[ℝ] H) (B : Fin n → Fin n → H →L[ℝ] H)
    (a : Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) :
    (quadNPlayerGame A B a).f i x = (1 / 2 : ℝ) * ⟪x.ofLp i, A i (x.ofLp i)⟫_ℝ +
      ⟪a i, x.ofLp i⟫_ℝ + ∑ j ∈ Finset.univ.erase i, ⟪x.ofLp i, B i j (x.ofLp j)⟫_ℝ := rfl

/-- Gradient evaluation for `quadNPlayerGame`. -/
@[simp] theorem quadNPlayerGame_grad_apply (A : Fin n → H →L[ℝ] H) (B : Fin n → Fin n → H →L[ℝ] H)
    (a : Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) :
    (quadNPlayerGame A B a).grad i x =
      A i (x.ofLp i) + a i + ∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j) := rfl

private lemma quadNPlayerGame_slice_sum (B : Fin n → Fin n → H →L[ℝ] H) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ H) (u : H) :
    ∑ j ∈ Finset.univ.erase i, B i j ((updatePlayer x i u).ofLp j) =
      ∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j) :=
  Finset.sum_congr rfl fun j hj ↦ by rw [updatePlayer_of_ne x (Finset.ne_of_mem_erase hj)]

private lemma quadNPlayerGame_slice_hasGradientAt [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) (hAsym : ∀ i, IsSelfAdjoint (A i))
    (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) (y : H) :
    HasGradientAt (fun z ↦ (quadNPlayerGame A B a).f i (updatePlayer x i z))
      ((quadNPlayerGame A B a).grad i (updatePlayer x i y)) y := by
  rw [show (quadNPlayerGame A B a).grad i (updatePlayer x i y) =
      A i y + a i + ∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j) by
    simp only [quadNPlayerGame_grad_apply, updatePlayer_self, quadNPlayerGame_slice_sum]]
  exact (hasGradientAt_add (hasGradientAt_add (hasGradientAt_half_quad_form (hAsym i) y)
      (hasGradientAt_inner_left (a i) y)) (hasGradientAt_inner_right
    (∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j)) y)).congr_of_eventuallyEq <| .of_forall
    fun z ↦ by simp only [quadNPlayerGame_f_apply, updatePlayer_self, ← inner_sum,
      quadNPlayerGame_slice_sum]

private lemma quadNPlayerGame_slice_grad_sub (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H)
    (y z : H) : (quadNPlayerGame A B a).grad i (updatePlayer x i y) -
      (quadNPlayerGame A B a).grad i (updatePlayer x i z) = A i (y - z) := by
  simp only [quadNPlayerGame_grad_apply, updatePlayer_self, quadNPlayerGame_slice_sum]
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, sub_self, add_zero, ← map_sub]

/-- `quadNPlayerGame` satisfies `(CVX)` when each `Aᵢ` is self-adjoint and `Aᵢ ⪰ μ I` (`0 ≤ μ`)
(`1_arxiv.tex:1395-1409`). -/
theorem hasCVX_quadNPlayerGame [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) {μ : ℝ} (hμ : 0 ≤ μ)
    (hAsym : ∀ i, IsSelfAdjoint (A i)) (hApos : ∀ (i : Fin n) (v : H), μ * ‖v‖ ^ 2 ≤ ⟪A i v, v⟫_ℝ) :
    HasCVX (quadNPlayerGame A B a) :=
  slice_cvx (quadNPlayerGame_slice_hasGradientAt A B a hAsym) fun i x y z ↦ by
    rw [quadNPlayerGame_slice_grad_sub]; exact (mul_nonneg hμ (sq_nonneg ‖z - y‖)).trans (hApos i _)

/-- `quadNPlayerGame` satisfies `(SM)` with `Lᵢ = ‖Aᵢ‖` (`1_arxiv.tex:1408, 1543`). -/
theorem hasSM_quadNPlayerGame [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) (hAsym : ∀ i, IsSelfAdjoint (A i)) :
    HasSM (quadNPlayerGame A B a) (fun i ↦ ‖A i‖) :=
  slice_sm (fun _ ↦ norm_nonneg _) (quadNPlayerGame_slice_hasGradientAt A B a hAsym)
    fun i x y z ↦ by rw [quadNPlayerGame_slice_grad_sub]; exact (A i).le_opNorm (y - z)

/-- Uniform smoothness `(SM)` and `Lmax ≤ L_A` for `quadNPlayerGame` when `‖Aᵢ‖ ≤ L_A`
(`1_arxiv.tex:1395, 1543`). -/
theorem hasSM_quadNPlayerGame_of_le [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) {L_A : ℝ} (hLA : 0 ≤ L_A)
    (hAsym : ∀ i, IsSelfAdjoint (A i)) (hAnorm : ∀ i, ‖A i‖ ≤ L_A) :
    HasSM (quadNPlayerGame A B a) (fun _ ↦ L_A) ∧ Lmax (fun i ↦ ‖A i‖) ≤ L_A :=
  ⟨fun i ↦ ⟨hLA, fun x ↦ ((hasSM_quadNPlayerGame A B a hAsym i).2 x).mono (hAnorm i)⟩,
   (lmax_le_iff hLA).mpr hAnorm⟩

/-- Under `Aᵢ ⪰ μ I` and skew-adjoint couplings `Bⱼᵢ = -Bᵢⱼ†` (`i ≠ j`), the joint gradient of
`quadNPlayerGame` is `μ`-strongly monotone (`1_arxiv.tex:1416-1427`). -/
theorem isStronglyMonotoneOperator_quadNPlayerGame [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) (μ : ℝ)
    (hApos : ∀ (i : Fin n) (v : H), μ * ‖v‖ ^ 2 ≤ ⟪A i v, v⟫_ℝ)
    (hBskew : ∀ i j : Fin n, i ≠ j → B j i = -(B i j).adjoint) :
    IsStronglyMonotoneOperator μ (jointGrad (quadNPlayerGame A B a)) := by
  intro x y; rw [piLp_inner_eq_sum, piLp_norm_sq_eq_sum, Finset.mul_sum]
  set d : Fin n → H := fun i ↦ x.ofLp i - y.ofLp i
  have hdiff (i : Fin n) : (jointGrad (quadNPlayerGame A B a) x -
      jointGrad (quadNPlayerGame A B a) y).ofLp i =
      A i (d i) + ∑ j ∈ Finset.univ.erase i, B i j (d j) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply, quadNPlayerGame_grad_apply, d]
    rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← map_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (map_sub (B i j) _ _).symm
  have hcancel : ∑ i : Fin n, ⟪∑ j ∈ Finset.univ.erase i, B i j (d j), d i⟫_ℝ = 0 := by
    let g (i j : Fin n) : ℝ := if i = j then 0 else ⟪B i j (d j), d i⟫_ℝ
    have h1 : ∑ i : Fin n, ⟪∑ j ∈ Finset.univ.erase i, B i j (d j), d i⟫_ℝ = ∑ i, ∑ j, g i j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_inner, ← Finset.sum_erase_add Finset.univ (g i) (Finset.mem_univ i),
          show g i i = 0 by simp [g], add_zero]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [g, (Finset.ne_of_mem_erase hj).symm]
    have h2 : ∑ i, ∑ j, g i j = -∑ i, ∑ j, g i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : j = i
      · simp [g, hij]
      · simp only [g, hij, Ne.symm hij, ↓reduceIte, hBskew j i hij, neg_apply, inner_neg_left,
          (B j i).adjoint_inner_left]; rw [real_inner_comm]
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ hApos i (d i)).trans_eq <| by
    simpa [d] using (show ∑ i : Fin n, ⟪(jointGrad (quadNPlayerGame A B a) x -
      jointGrad (quadNPlayerGame A B a) y).ofLp i, d i⟫_ℝ = ∑ i, ⟪A i (d i), d i⟫_ℝ by
      simp_rw [hdiff, inner_add_left, Finset.sum_add_distrib, hcancel, add_zero]).symm

private noncomputable def quadNPlayerLin (A : Fin n → H →L[ℝ] H) (B : Fin n → Fin n → H →L[ℝ] H) :
    (PiLp 2 fun _ : Fin n ↦ H) →L[ℝ] (PiLp 2 fun _ : Fin n ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦ A i (x.ofLp i) + ∑ j ∈ Finset.univ.erase i, B i j (x.ofLp j)
  map_add' x y := by ext i; simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]; abel
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, map_smul, smul_add, Finset.smul_sum]; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((A i).continuous.comp (PiLp.continuous_apply 2 _ i)).add
      (continuous_sum _ _ fun j _ ↦ (B i j).continuous.comp (PiLp.continuous_apply 2 _ j)))

/-- Under `0 < μ`, `Aᵢ` self-adjoint with `Aᵢ ⪰ μ I`, and skew-adjoint couplings
`Bⱼᵢ = -Bᵢⱼ†` (`i ≠ j`), `quadNPlayerGame A B a` has a unique equilibrium `xStar` satisfying
`(CVX)`, `(SM)`, `(QSM)`, and `(SCO)` (`1_arxiv.tex:1392-1427, 1538-1543`). -/
theorem existsUnique_equilibrium_quadNPlayerGame [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) (a : Fin n → H) {μ : ℝ} (hμ : 0 < μ)
    (hAsym : ∀ i, IsSelfAdjoint (A i))
    (hApos : ∀ (i : Fin n) (v : H), μ * ‖v‖ ^ 2 ≤ ⟪A i v, v⟫_ℝ)
    (hBskew : ∀ i j : Fin n, i ≠ j → B j i = -(B i j).adjoint) :
    ∃! xStar : PiLp 2 fun _ : Fin n ↦ H,
      IsEquilibrium (quadNPlayerGame A B a).f xStar ∧
      jointGrad (quadNPlayerGame A B a) xStar = 0 ∧
      HasQSM (quadNPlayerGame A B a) xStar μ ∧
      ∃ ℓ : ℝ, 0 < ℓ ∧ HasSCO (quadNPlayerGame A B a) xStar ℓ :=
  existsUnique_equilibrium_of_affine (E := fun _ : Fin n ↦ H) (quadNPlayerLin A B) (WithLp.toLp 2 a)
    (fun x ↦ by ext i; simp [quadNPlayerLin]; abel)
    (hasCVX_quadNPlayerGame A B a hμ.le hAsym hApos) hμ
    (isStronglyMonotoneOperator_quadNPlayerGame A B a μ hApos hBskew)

/-- Concrete equilibrium witness at `xStar = 0` for homogeneous `quadNPlayerGame A B 0`
(`1_arxiv.tex:1425`). -/
theorem quadNPlayerGame_zero_witness [CompleteSpace H] (A : Fin n → H →L[ℝ] H)
    (B : Fin n → Fin n → H →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) (hAsym : ∀ i, IsSelfAdjoint (A i))
    (hApos : ∀ (i : Fin n) (v : H), μ * ‖v‖ ^ 2 ≤ ⟪A i v, v⟫_ℝ)
    (hBskew : ∀ i j : Fin n, i ≠ j → B j i = -(B i j).adjoint) :
    HasCVX (quadNPlayerGame A B 0) ∧ HasSM (quadNPlayerGame A B 0) (fun i ↦ ‖A i‖) ∧
    IsUniqueEquilibrium (quadNPlayerGame A B 0).f 0 ∧ HasQSM (quadNPlayerGame A B 0) 0 μ ∧
    ∃ ℓ : ℝ, 0 < ℓ ∧ HasSCO (quadNPlayerGame A B 0) 0 ℓ := by
  obtain ⟨xStar, ⟨_, _, hqsm, ℓ, hℓ, hsco⟩, _⟩ :=
    existsUnique_equilibrium_quadNPlayerGame A B 0 hμ hAsym hApos hBskew
  have hcvx := hasCVX_quadNPlayerGame A B 0 hμ.le hAsym hApos
  have h0 : xStar = 0 :=
    (hqsm.1.2 0 ((isEquilibrium_iff_jointGrad_eq_zero hcvx 0).mpr (by ext i; simp))).symm
  exact ⟨hcvx, hasSM_quadNPlayerGame A B 0 hAsym, h0 ▸ hqsm.1, h0 ▸ hqsm, ℓ, hℓ, h0 ▸ hsco⟩

end QuadraticNPlayer

section MobileRobotControl

/-! ### (F) Distributed Mobile Robot Control (`1_arxiv.tex:740-746, 1428-1445`) -/

section GeneralRobot

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Distributed mobile robot control game (`1_arxiv.tex:742`): robot `i` minimizes
`fᵢ(x) = (aᵢ / 2) ‖xⁱ - xⁱ_anc‖² + (bᵢ / 2) ∑ⱼ ‖xⁱ - xʲ - hᵢⱼ‖²`. -/
@[expose] noncomputable def robotControlGame (a b : Fin n → ℝ) (xAnc : Fin n → H)
    (h : Fin n → Fin n → H) : MpFLGame (Fin n) (fun _ ↦ H) where
  f i x := (a i / 2) * ‖x.ofLp i - xAnc i‖ ^ 2 +
    (b i / 2) * ∑ j : Fin n, ‖x.ofLp i - x.ofLp j - h i j‖ ^ 2
  grad i x := a i • (x.ofLp i - xAnc i) +
    b i • ∑ j ∈ Finset.univ.erase i, (x.ofLp i - x.ofLp j - h i j)

/-- Objective evaluation for `robotControlGame`. -/
@[simp] theorem robotControlGame_f_apply (a b : Fin n → ℝ) (xAnc : Fin n → H)
    (h : Fin n → Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) :
    (robotControlGame a b xAnc h).f i x = (a i / 2) * ‖x.ofLp i - xAnc i‖ ^ 2 +
      (b i / 2) * ∑ j : Fin n, ‖x.ofLp i - x.ofLp j - h i j‖ ^ 2 := rfl

/-- Gradient evaluation for `robotControlGame`. -/
@[simp] theorem robotControlGame_grad_apply (a b : Fin n → ℝ) (xAnc : Fin n → H)
    (h : Fin n → Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) :
    (robotControlGame a b xAnc h).grad i x = a i • (x.ofLp i - xAnc i) +
      b i • ∑ j ∈ Finset.univ.erase i, (x.ofLp i - x.ofLp j - h i j) := rfl

private lemma robotControlGame_slice_hasGradientAt [CompleteSpace H] (a b : Fin n → ℝ)
    (xAnc : Fin n → H) (h : Fin n → Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H)
    (y : H) : HasGradientAt (fun z ↦ (robotControlGame a b xAnc h).f i (updatePlayer x i z))
      ((robotControlGame a b xAnc h).grad i (updatePlayer x i y)) y := by
  have hsub (u : H) {j} (hj : j ∈ Finset.univ.erase i) :=
    updatePlayer_of_ne x (Finset.ne_of_mem_erase hj) u
  rw [show (robotControlGame a b xAnc h).grad i (updatePlayer x i y) =
      a i • (y - xAnc i) + 0 + ∑ j ∈ Finset.univ.erase i, b i • (y - (x.ofLp j + h i j)) by
    simp only [robotControlGame_grad_apply, updatePlayer_self, add_zero, ← Finset.smul_sum]
    congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [hsub y hj, sub_add_eq_sub_sub]]
  refine (hasGradientAt_add (hasGradientAt_add (hasGradientAt_half_norm_sq_sub (a i) (xAnc i) y)
      (hasGradientAt_const y ((b i / 2) * ‖-h i i‖ ^ 2))) (hasGradientAt_sum (Finset.univ.erase i)
      (fun j z ↦ (b i / 2) * ‖z - (x.ofLp j + h i j)‖ ^ 2)
      (fun j ↦ b i • (y - (x.ofLp j + h i j))) y fun j _ ↦
        hasGradientAt_half_norm_sq_sub (b i) (x.ofLp j + h i j) y)).congr_of_eventuallyEq <|
    .of_forall fun z ↦ by
      simp only [robotControlGame_f_apply, updatePlayer_self, sub_self, zero_sub, add_assoc,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, ← Finset.mul_sum]
      congr 3; exact Finset.sum_congr rfl fun j hj ↦ by rw [hsub z hj, sub_add_eq_sub_sub]

private lemma robotControlGame_slice_grad_sub (a b : Fin n → ℝ) (xAnc : Fin n → H)
    (h : Fin n → Fin n → H) (i : Fin n) (x : PiLp 2 fun _ : Fin n ↦ H) (y z : H) :
    (robotControlGame a b xAnc h).grad i (updatePlayer x i y) -
      (robotControlGame a b xAnc h).grad i (updatePlayer x i z) =
      (a i + ((n : ℝ) - 1) * b i) • (y - z) := by
  have hs : (∑ j ∈ Finset.univ.erase i, (y - (updatePlayer x i y).ofLp j - h i j)) -
      (∑ j ∈ Finset.univ.erase i, (z - (updatePlayer x i z).ofLp j - h i j)) =
      ((n : ℝ) - 1) • (y - z) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j hj ↦ show (y -
        (updatePlayer x i y).ofLp j - h i j) - (z - (updatePlayer x i z).ofLp j - h i j) = y - z
      by simp only [updatePlayer_of_ne x (Finset.ne_of_mem_erase hj)]; abel, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ (n - 1), Nat.cast_sub i.pos, Nat.cast_one]
  simp only [robotControlGame_grad_apply, updatePlayer_self]
  rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, hs, smul_smul,
    mul_comm (b i), ← add_smul]

private lemma robotControlGame_cvx_sm [CompleteSpace H] {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (xAnc : Fin n → H) (h : Fin n → Fin n → H) :
    HasCVX (robotControlGame a b xAnc h) ∧
      HasSM (robotControlGame a b xAnc h) (fun i ↦ a i + ((n : ℝ) - 1) * b i) :=
  slice_smul_cvx_sm (fun i ↦ add_nonneg (ha i) (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast i.pos : (1 : ℝ) ≤ (n : ℝ))) (hb i)))
    (robotControlGame_slice_hasGradientAt a b xAnc h) (robotControlGame_slice_grad_sub a b xAnc h)

/-- `robotControlGame` satisfies `(CVX)` whenever `aᵢ ≥ 0` and `bᵢ ≥ 0` (`1_arxiv.tex:742`). -/
theorem hasCVX_robotControlGame [CompleteSpace H] {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (xAnc : Fin n → H) (h : Fin n → Fin n → H) :
    HasCVX (robotControlGame a b xAnc h) := (robotControlGame_cvx_sm ha hb xAnc h).1

/-- `robotControlGame` satisfies `(SM)` with `Lᵢ = aᵢ + (n - 1) bᵢ` when `aᵢ ≥ 0, bᵢ ≥ 0`. -/
theorem hasSM_robotControlGame [CompleteSpace H] {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (xAnc : Fin n → H) (h : Fin n → Fin n → H) :
    HasSM (robotControlGame a b xAnc h) (fun i ↦ a i + ((n : ℝ) - 1) * b i) :=
  (robotControlGame_cvx_sm ha hb xAnc h).2

/-- Under diagonal dominance `μ ≤ aᵢ + ((n - 1) bᵢ - ∑_{j ≠ i} bⱼ) / 2` with `bᵢ ≥ 0`,
`jointGrad (robotControlGame a b xAnc h)` is `μ`-strongly monotone. -/
theorem isStronglyMonotoneOperator_robotControlGame (a b : Fin n → ℝ) (xAnc : Fin n → H)
    (h : Fin n → Fin n → H) {μ : ℝ} (hb : ∀ i, 0 ≤ b i)
    (hdom : ∀ i : Fin n, μ ≤ a i + (((n : ℝ) - 1) * b i - ∑ j ∈ Finset.univ.erase i, b j) / 2) :
    IsStronglyMonotoneOperator μ (jointGrad (robotControlGame a b xAnc h)) := by
  intro x y; rw [piLp_inner_eq_sum, piLp_norm_sq_eq_sum, Finset.mul_sum]
  set d : Fin n → H := fun i ↦ x.ofLp i - y.ofLp i
  have hdiff (i : Fin n) : (jointGrad (robotControlGame a b xAnc h) x -
      jointGrad (robotControlGame a b xAnc h) y).ofLp i =
      a i • d i + b i • ∑ j ∈ Finset.univ.erase i, (d i - d j) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply, robotControlGame_grad_apply, d]
    rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_cancel_right, ← smul_sub,
      ← Finset.sum_sub_distrib]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by abel
  have hterm_ge (i : Fin n) : a i * ‖d i‖ ^ 2 + b i * ∑ j ∈ Finset.univ.erase i,
      (‖d i‖ ^ 2 - ‖d j‖ ^ 2) / 2 ≤ ⟪(jointGrad (robotControlGame a b xAnc h) x -
        jointGrad (robotControlGame a b xAnc h) y).ofLp i, d i⟫_ℝ := by
    rw [hdiff i, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sum_inner]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (hb i)) _
    have hsq := norm_sub_sq_real (d i) (d j)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (d i) (d j)]
    linarith [sq_nonneg ‖d i - d j‖]
  have h1 (i : Fin n) : ∑ j ∈ Finset.univ.erase i, (‖d i‖ ^ 2 - ‖d j‖ ^ 2) / 2 =
      (n : ℝ) / 2 * ‖d i‖ ^ 2 - (∑ j : Fin n, ‖d j‖ ^ 2) / 2 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self, zero_div, sub_zero]
    simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]; ring
  have hlhs : ∑ i : Fin n, (a i + (((n : ℝ) - 1) * b i - ∑ j ∈ Finset.univ.erase i, b j) / 2) *
      ‖d i‖ ^ 2 = ∑ i : Fin n, (a i * ‖d i‖ ^ 2 + b i * ((n : ℝ) / 2 * ‖d i‖ ^ 2) -
        (∑ j : Fin n, b j) / 2 * ‖d i‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; ring
  have hsum_eq : ∑ i : Fin n, (a i + (((n : ℝ) - 1) * b i - ∑ j ∈ Finset.univ.erase i, b j) / 2) *
      ‖d i‖ ^ 2 = ∑ i : Fin n, (a i * ‖d i‖ ^ 2 +
        b i * ∑ j ∈ Finset.univ.erase i, (‖d i‖ ^ 2 - ‖d j‖ ^ 2) / 2) := by
    rw [hlhs]; simp_rw [h1, mul_sub]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)).trans
    (hsum_eq ▸ Finset.sum_le_sum fun i _ ↦ hterm_ge i)

private noncomputable def robotControlLin (a b : Fin n → ℝ) :
    (PiLp 2 fun _ : Fin n ↦ H) →L[ℝ] (PiLp 2 fun _ : Fin n ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦
    a i • x.ofLp i + b i • ∑ j ∈ Finset.univ.erase i, (x.ofLp i - x.ofLp j)
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, smul_add, add_sub_add_comm, Finset.sum_add_distrib]; abel
  map_smul' c x := by ext i; simp [smul_add, Finset.smul_sum, smul_sub, smul_comm c]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_const.smul
    (PiLp.continuous_apply 2 _ i)).add (continuous_const.smul (continuous_sum _ _ fun j _ ↦
      (PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ j))))

/-- Under `0 < μ` and diagonal dominance, `robotControlGame` admits a unique equilibrium `xStar`
satisfying `(CVX)`, `(SM)`, `(QSM)`, and `(SCO)` (`1_arxiv.tex:740-746, 1428-1445`). -/
theorem existsUnique_equilibrium_robotControlGame [CompleteSpace H] (a b : Fin n → ℝ)
    (xAnc : Fin n → H) (h : Fin n → Fin n → H) {μ : ℝ} (hμ : 0 < μ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i)
    (hdom : ∀ i : Fin n, μ ≤ a i + (((n : ℝ) - 1) * b i - ∑ j ∈ Finset.univ.erase i, b j) / 2) :
    ∃! xStar : PiLp 2 fun _ : Fin n ↦ H,
      IsEquilibrium (robotControlGame a b xAnc h).f xStar ∧
      jointGrad (robotControlGame a b xAnc h) xStar = 0 ∧
      HasQSM (robotControlGame a b xAnc h) xStar μ ∧
      ∃ ℓ : ℝ, 0 < ℓ ∧ HasSCO (robotControlGame a b xAnc h) xStar ℓ :=
  existsUnique_equilibrium_of_affine (E := fun _ : Fin n ↦ H) (robotControlLin a b)
    (WithLp.toLp 2 fun i ↦ -(a i • xAnc i + b i • ∑ j ∈ Finset.univ.erase i, h i j)) (fun x ↦ by
      ext i; dsimp only [jointGrad_apply, robotControlGame_grad_apply, PiLp.add_apply,
        WithLp.ofLp_toLp, robotControlLin]
      rw [Finset.sum_sub_distrib, smul_sub, smul_sub, sub_add_sub_comm, sub_eq_add_neg]; rfl)
    (hasCVX_robotControlGame ha hb xAnc h) hμ
    (isStronglyMonotoneOperator_robotControlGame a b xAnc h hb hdom)

end GeneralRobot

/-- Anchor weight `aᵢ = 10 + (i + 1) / 6` for the 5-robot control instance (`1_arxiv.tex:1430`). -/
@[expose] noncomputable def robot5A (i : Fin 5) : ℝ := 10 + ((i.1 : ℝ) + 1) / 6

/-- Coupling weight `bᵢ = (i + 1) / 6` for the 5-robot control instance (`1_arxiv.tex:1430`). -/
@[expose] noncomputable def robot5B (i : Fin 5) : ℝ := ((i.1 : ℝ) + 1) / 6

/-- Anchor positions `(1, -4, 8, -9, 13)` (`1_arxiv.tex:1432`). -/
@[expose] def robot5XAnc : Fin 5 → ℝ := ![1, -4, 8, -9, 13]

/-- Desired relative displacements `(hᵢⱼ)` (`1_arxiv.tex:1436-1442`). -/
@[expose] def robot5H (i j : Fin 5) : ℝ :=
  match i.1, j.1 with
  | 0, 1 => 5  | 0, 2 => -7 | 0, 3 => 9  | 0, 4 => -8 | 1, 0 => -5 | 1, 2 => -6 | 1, 3 => 2
  | 1, 4 => -9 | 2, 0 => 7  | 2, 1 => 6  | 2, 3 => 7  | 2, 4 => -4 | 3, 0 => -9 | 3, 1 => -2
  | 3, 2 => -7 | 3, 4 => -2 | 4, 0 => 8  | 4, 1 => 9  | 4, 2 => 4  | 4, 3 => 2  | _, _ => 0

/-- Diagonal entries of `robot5H` vanish. -/
@[simp] theorem robot5H_diag (i : Fin 5) : robot5H i i = 0 := by fin_cases i <;> rfl

/-- Concrete 5-robot distributed control game (`1_arxiv.tex:1430-1445`). -/
@[expose] noncomputable def robotControl5Game : MpFLGame (Fin 5) (fun _ ↦ ℝ) :=
  robotControlGame robot5A robot5B robot5XAnc robot5H

/-- The concrete 5-robot game satisfies `(CVX)`, `(SM)`, `(28 / 3)`-strong monotonicity, and has
a unique equilibrium satisfying `(QSM)` and `(SCO)` (`1_arxiv.tex:1445`). -/
theorem robotControl5Game_assumptions :
    HasCVX robotControl5Game ∧ HasSM robotControl5Game (fun i ↦ robot5A i + 4 * robot5B i) ∧
    IsStronglyMonotoneOperator (28 / 3) (jointGrad robotControl5Game) ∧
    ∃! xStar : PiLp 2 fun _ : Fin 5 ↦ ℝ,
      IsEquilibrium robotControl5Game.f xStar ∧ HasQSM robotControl5Game xStar (28 / 3) ∧
      ∃ ℓ : ℝ, 0 < ℓ ∧ HasSCO robotControl5Game xStar ℓ := by
  have ha : ∀ i : Fin 5, 0 ≤ robot5A i := fun i ↦ by fin_cases i <;> norm_num [robot5A]
  have hb : ∀ i : Fin 5, 0 ≤ robot5B i := fun i ↦ by fin_cases i <;> norm_num [robot5B]
  have hdom : ∀ i : Fin 5, (28 / 3 : ℝ) ≤ robot5A i +
      (((5 : ℝ) - 1) * robot5B i - ∑ j ∈ Finset.univ.erase i, robot5B j) / 2 := fun i ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_five]
    fin_cases i <;> norm_num [robot5A, robot5B]
  have hcvx := hasCVX_robotControlGame ha hb robot5XAnc robot5H
  obtain ⟨xStar, ⟨heq, _, hqsm, ℓ, hℓ, hsco⟩, huniq⟩ := existsUnique_equilibrium_robotControlGame
    robot5A robot5B robot5XAnc robot5H (by norm_num) ha hb hdom
  exact ⟨hcvx, (funext fun i ↦ by ring : (fun i : Fin 5 ↦ robot5A i + ((5 : ℝ) - 1) * robot5B i) =
      fun i ↦ robot5A i + 4 * robot5B i) ▸ hasSM_robotControlGame ha hb robot5XAnc robot5H,
    isStronglyMonotoneOperator_robotControlGame robot5A robot5B robot5XAnc robot5H hb hdom,
    xStar, ⟨heq, hqsm, ℓ, hℓ, hsco⟩,
    fun y hy ↦ huniq y ⟨hy.1, (isEquilibrium_iff_jointGrad_eq_zero hcvx y).mp hy.1, hy.2.1, hy.2.2⟩⟩

end MobileRobotControl

end Papers.arxiv_2501_08263

end
