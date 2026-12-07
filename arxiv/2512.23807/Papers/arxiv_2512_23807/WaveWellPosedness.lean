module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveH1WellPosedness

/-!
# Norm Equivalence, Inf-Sup Theorem, and Solution Isomorphisms on $H^1_{0;0,}(Q;\square)$

This module formalizes the main functional-analytic theorems of Marco Zank (`arXiv:2512.23807v2`,
Section 1, line 97, and Section 3, lines 141–215):

1. **Norm equivalence on $H^1_{0;0,}(Q;\square)$ (`zank.tex`, Lemma at lines 141–154)**: proves
   $\|\square v\|_{L^2(Q)} \le \|v\|_{H^1_{0;0,}(Q;\square)} \le \sqrt{T^2 / 2 + 1}
   \|\square v\|_{L^2(Q)}$ (`norm_squareOp_le_norm_h1BoxSpace` and
   `norm_h1BoxSpace_le_mul_norm_squareOp`).
2. **Babuška–Brezzi inf-sup conditions (`zank.tex`, Theorem at lines 170–211)**: proves the sharp
   inf-sup identity $\sup_{0 \neq w \in L^2(Q)} |a(v, w)| / \|w\|_{L^2(Q)} = \|\square v\|_{L^2(Q)}$
   (`infSup_aWave_eq`) and the nondegeneracy condition $\forall w \in L^2(Q) \setminus \{0\},\;
   \exists v \in H^1_{0;0,}(Q;\square),\; a(v, w) \neq 0$ (`exists_aWave_ne_zero`).
3. **Unique solvability, exact stability, and solution operator isomorphisms (`zank:VF:VF_0`,
   lines 97 and 186–189)**: proves `existsUnique_waveBoxVariational` and
   `norm_squareOp_eq_of_waveBoxVariational` ($\|\square u\|_{L^2(Q)} = \|f\|_{L^2(Q)}$), and
   constructs both the isometric linear isomorphism
   `waveBoxSolutionEquiv : L2Cylinder Omega T ≃ₗᵢ[ℝ] H1BoxWaveNormSpace Omega T` and the
   continuous linear isomorphism
   `waveBoxGraphSolutionEquiv : L2Cylinder Omega T ≃L[ℝ] H1BoxSpace Omega T`.
4. **Superposition for inhomogeneous data (`zank.tex`, Remark at lines 213–215)**: proves
   `existsUnique_inhomogeneous_waveBoxVariational` and `waveBoxSuperposition_variational_eq`.

## Main declarations

* `Papers.«arxiv-2512.23807».norm_squareOp_le_norm_h1BoxSpace`,
  `Papers.«arxiv-2512.23807».norm_h1BoxSpace_le_mul_norm_squareOp`: norm equivalence on
  $H^1_{0;0,}(Q;\square)$ (`zank.tex`, lines 141–154).
* `Papers.«arxiv-2512.23807».infSup_aWave_eq`, `Papers.«arxiv-2512.23807».exists_aWave_ne_zero`,
  `Papers.«arxiv-2512.23807».existsUnique_waveBoxVariational`,
  `Papers.«arxiv-2512.23807».norm_squareOp_eq_of_waveBoxVariational`: inf-sup conditions,
  unique solvability, and exact stability (`zank:VF:VF_0`, lines 170–211).
* `Papers.«arxiv-2512.23807».waveBoxSolutionEquiv`,
  `Papers.«arxiv-2512.23807».waveBoxGraphSolutionEquiv`: solution operator isomorphisms
  $\mathcal{L}_{H^1_{0;0,}(Q;\square)}$.
* `Papers.«arxiv-2512.23807».existsUnique_inhomogeneous_waveBoxVariational`,
  `Papers.«arxiv-2512.23807».waveBoxSuperposition_variational_eq`: superposition for
  inhomogeneous boundary and initial conditions (`zank.tex`, lines 213–215).

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1, solution operator isomorphism $\mathcal{L}_{H^1_{0;0,}(Q;\square)}$ (line 97)
* Section 3, norm equivalence on $H^1_{0;0,}(Q;\square)$ (lines 141–154)
* Section 3, inf-sup conditions, unique solvability, and stability (lines 170–211)
* Section 3, inhomogeneous boundary and initial conditions by superposition (lines 213–215)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section NormEquivalenceAndInfSup

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma aWave_eq (v : H1BoxWaveNormSpace Omega T) (w : L2Cylinder Omega T) :
    aWave v w = ⟪squareOp v.toH1Box, w⟫_ℝ :=
  aWave_def v w

/-- **Norm equivalence, lower bound (`zank.tex`, lines 141–147).** Every
$v \in H^1_{0;0,}(Q;\square)$ satisfies
$\|\square v\|_{L^2(Q)} \le \|v\|_{H^1_{0;0,}(Q;\square)}$. -/
theorem norm_squareOp_le_norm_h1BoxSpace (v : H1BoxSpace Omega T) :
    ‖squareOp v‖ ≤ ‖v‖ := by
  have hsq : ‖squareOp v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_h1BoxSpace_eq]
    linarith [sq_nonneg ‖cylDt v.toH1‖, sq_nonneg ‖cylGradX v.toH1‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **Norm equivalence, upper bound (`zank.tex`, lines 141–154).** Every
$v \in H^1_{0;0,}(Q;\square)$ satisfies
$\|v\|_{H^1_{0;0,}(Q;\square)} \le \sqrt{T^2 / 2 + 1}\,\|\square v\|_{L^2(Q)}$. -/
theorem norm_h1BoxSpace_le_mul_norm_squareOp [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (v : H1BoxSpace Omega T) :
    ‖v‖ ≤ Real.sqrt (T ^ 2 / 2 + 1) * ‖squareOp v‖ := by
  have hsol := isWaveH1Solution_of_h1BoxSpace hOmega_bdd hOmega_ne hT v
  have hstab := isWaveH1Solution_stability hOmega_bdd hOmega_ne hT hsol
  have hsq_init : ‖cylDt v.toH1‖ ^ 2 + ‖cylGradX v.toH1‖ ^ 2 ≤
      (T ^ 2 / 2) * ‖squareOp v‖ ^ 2 := by
    have h1 : ‖v.toH11InitZero‖ ^ 2 = ‖cylDt v.toH1‖ ^ 2 + ‖cylGradX v.toH1‖ ^ 2 := by
      have h := norm_sq_h11InitZero_eq v.toH11InitZero
      rwa [H1BoxSpace.toH11InitZero_toH1] at h
    have hT0 : 0 ≤ T := hT.le
    have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * T * ‖squareOp v‖ := by positivity
    have h2 := (sq_le_sq₀ (norm_nonneg _) hrhs_nn).2 hstab
    rw [h1, mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h2
    linarith
  have hsq_box : ‖v‖ ^ 2 ≤ (Real.sqrt (T ^ 2 / 2 + 1) * ‖squareOp v‖) ^ 2 := by
    rw [norm_sq_h1BoxSpace_eq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).1 hsq_box

/-- **Second inf-sup condition (`zank.tex`, lines 177–180, 194–198).** For every
$v \in H^1_{0;0,}(Q;\square)$,
$\sup_{0 \neq w \in L^2(Q)} \frac{|a(v, w)|}{\|w\|_{L^2(Q)}} = \|\square v\|_{L^2(Q)}$. -/
theorem infSup_aWave_eq (v : H1BoxWaveNormSpace Omega T) :
    sSup {r : ℝ | ∃ w : L2Cylinder Omega T, w ≠ 0 ∧ r = |aWave v w| / ‖w‖} =
      ‖squareOp v.toH1Box‖ := by
  let S : Set ℝ := {r : ℝ | ∃ w : L2Cylinder Omega T, w ≠ 0 ∧ r = |aWave v w| / ‖w‖}
  have hbdd : ∀ r ∈ S, r ≤ ‖squareOp v.toH1Box‖ := by
    rintro r ⟨w, hw, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.2 hw), ← norm_h1BoxWaveNormSpace_eq]
    exact abs_aWave_le v w
  by_cases h0 : squareOp v.toH1Box = 0
  · rw [h0, norm_zero] at hbdd ⊢
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [S] at hS
      simp [hS]
    · refine le_antisymm (csSup_le hS hbdd) ?_
      obtain ⟨r, hr⟩ := hS
      have hr0 : 0 ≤ r := by
        rcases hr with ⟨w, _, rfl⟩
        exact div_nonneg (abs_nonneg _) (norm_nonneg _)
      exact hr0.trans (le_csSup ⟨0, hbdd⟩ hr)
  · let w₀ := squareOp v.toH1Box
    have hr₀_eq : |aWave v w₀| / ‖w₀‖ = ‖w₀‖ := by
      rw [aWave_eq, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h0)]
    have hr₀_mem : ‖w₀‖ ∈ S := ⟨w₀, h0, hr₀_eq.symm⟩
    exact le_antisymm (csSup_le ⟨‖w₀‖, hr₀_mem⟩ hbdd) (le_csSup ⟨‖w₀‖, hbdd⟩ hr₀_mem)

/-- **Third inf-sup condition (`zank.tex`, lines 181–184, 200–204).** For every
nonzero $w \in L^2(Q) \setminus \{0\}$, there exists $v \in H^1_{0;0,}(Q;\square)$ such that
$a(v, w) \neq 0$. -/
theorem exists_aWave_ne_zero [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {w : L2Cylinder Omega T} (hw : w ≠ 0) :
    ∃ v : H1BoxWaveNormSpace Omega T, aWave v w ≠ 0 := by
  obtain ⟨v_box, hsq, _, _⟩ := exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT w
  refine ⟨⟨v_box⟩, ?_⟩
  rw [aWave_eq, hsq, real_inner_self_eq_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hw)

/-- **Unique solvability (`zank:VF:VF_0`, lines 186–189, 206–210).** For every source
term $f \in L^2(Q)$, there exists a unique $u \in H^1_{0;0,}(Q;\square)$ such that
$\forall w \in L^2(Q),\; a(u, w) = \langle f, w \rangle_{L^2(Q)}$. -/
theorem existsUnique_waveBoxVariational [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    ∃! u : H1BoxWaveNormSpace Omega T, ∀ w : L2Cylinder Omega T, aWave u w = ⟪f, w⟫_ℝ := by
  obtain ⟨u_box, hsq, _, _⟩ := exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT f
  refine ⟨⟨u_box⟩, fun w ↦ by rw [aWave_eq, hsq], fun u hu ↦ ?_⟩
  have horth : ∀ w : L2Cylinder Omega T, ⟪squareOp u.toH1Box - f, w⟫_ℝ = 0 := fun w ↦ by
    rw [inner_sub_left, ← aWave_eq, hu w, sub_self]
  have hsq_u : squareOp u.toH1Box = f := by
    have h0 := horth (squareOp u.toH1Box - f)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hdiff : u - ⟨u_box⟩ = 0 := by
    rw [← norm_eq_zero, norm_h1BoxWaveNormSpace_eq, H1BoxWaveNormSpace.toH1Box_sub,
      squareOp_sub, hsq_u, hsq, sub_self, norm_zero]
  exact sub_eq_zero.1 hdiff

/-- **Exact stability (`zank.tex`, lines 186–189, 207–210).** Every solution
$u \in H^1_{0;0,}(Q;\square)$ of `zank:VF:VF_0` with source term $f \in L^2(Q)$ satisfies
$\|\square u\|_{L^2(Q)} = \|f\|_{L^2(Q)}$. -/
theorem norm_squareOp_eq_of_waveBoxVariational
    {f : L2Cylinder Omega T} {u : H1BoxWaveNormSpace Omega T}
    (hu : ∀ w : L2Cylinder Omega T, aWave u w = ⟪f, w⟫_ℝ) :
    ‖squareOp u.toH1Box‖ = ‖f‖ := by
  have horth : ∀ w : L2Cylinder Omega T, ⟪squareOp u.toH1Box - f, w⟫_ℝ = 0 := fun w ↦ by
    rw [inner_sub_left, ← aWave_eq, hu w, sub_self]
  have hsq_u : squareOp u.toH1Box = f := by
    have h0 := horth (squareOp u.toH1Box - f)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  rw [hsq_u]

/-- **Isometric solution operator isomorphism (`zank.tex`, lines 97, 186–189).**
The solution operator $\mathcal{L}_{H^1_{0;0,}(Q;\square)} : L^2(Q) \to H^1_{0;0,}(Q;\square)$ is
an isometric linear isomorphism when $H^1_{0;0,}(Q;\square)$ carries the wave-operator norm
$\|\square(\cdot)\|_{L^2(Q)}$. -/
def waveBoxSolutionEquiv [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    L2Cylinder Omega T ≃ₗᵢ[ℝ] H1BoxWaveNormSpace Omega T where
  toFun f := Classical.choose (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)
  invFun u := squareOp u.toH1Box
  left_inv f := by
    have hspec :=
      (Classical.choose_spec (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)).1
    have horth : ∀ w : L2Cylinder Omega T,
        ⟪squareOp (Classical.choose
          (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)).toH1Box - f, w⟫_ℝ = 0 :=
      fun w ↦ by rw [inner_sub_left, ← aWave_eq, hspec w, sub_self]
    have h0 := horth (squareOp (Classical.choose
      (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)).toH1Box - f)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  right_inv u :=
    (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (squareOp u.toH1Box)).unique
      (Classical.choose_spec
        (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (squareOp u.toH1Box))).1
      fun w ↦ aWave_eq u w
  map_add' f₁ f₂ := by
    refine (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (f₁ + f₂)).unique
      (Classical.choose_spec
        (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (f₁ + f₂))).1 fun w ↦ ?_
    rw [aWave_eq, H1BoxWaveNormSpace.toH1Box_add, squareOp_add, inner_add_left,
      ← aWave_eq, ← aWave_eq,
      (Classical.choose_spec (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f₁)).1 w,
      (Classical.choose_spec (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f₂)).1 w,
      inner_add_left]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    refine (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (c • f)).unique
      (Classical.choose_spec
        (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT (c • f))).1 fun w ↦ ?_
    rw [aWave_eq, H1BoxWaveNormSpace.toH1Box_smul, squareOp_smul, real_inner_smul_left,
      ← aWave_eq,
      (Classical.choose_spec (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)).1 w,
      real_inner_smul_left]
  norm_map' f := by
    rw [norm_h1BoxWaveNormSpace_eq]
    exact norm_squareOp_eq_of_waveBoxVariational
      (Classical.choose_spec (existsUnique_waveBoxVariational hOmega_bdd hOmega_ne hT f)).1

/-- **Left inverse identity for `waveBoxSolutionEquiv` (`zank.tex`, lines 97 and 186–189).**
Applying the wave operator $\square$ to $\mathcal{L}_{H^1_{0;0,}(Q;\square)} f$ recovers $f$. -/
theorem squareOp_waveBoxSolutionEquiv [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (f : L2Cylinder Omega T) :
    squareOp (waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT f).toH1Box = f :=
  (waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT).left_inv f

/-- **Continuous solution operator isomorphism in the graph norm (`zank.tex`, line 97 and
lines 141–154, 170–211).** The solution operator
$\mathcal{L}_{H^1_{0;0,}(Q;\square)} : L^2(Q) \to H^1_{0;0,}(Q;\square)$ is a continuous linear
isomorphism when $H^1_{0;0,}(Q;\square)$ carries its graph norm $\|v\|_{H^1_{0;0,}(Q;\square)}$. -/
def waveBoxGraphSolutionEquiv [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    L2Cylinder Omega T ≃L[ℝ] H1BoxSpace Omega T :=
  let lin : L2Cylinder Omega T ≃ₗ[ℝ] H1BoxSpace Omega T :=
    { toFun := fun f ↦ (waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT f).toH1Box
      invFun := fun u ↦ squareOp u
      left_inv := fun f ↦ (waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT).left_inv f
      right_inv := fun u ↦
        congrArg H1BoxWaveNormSpace.toH1Box
          ((waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT).right_inv ⟨u⟩)
      map_add' := fun f₁ f₂ ↦ by rw [map_add, H1BoxWaveNormSpace.toH1Box_add]
      map_smul' := fun c f ↦ by rw [map_smul, RingHom.id_apply, H1BoxWaveNormSpace.toH1Box_smul] }
  { lin with
    continuous_toFun := by
      refine (LinearMap.mkContinuous lin.toLinearMap (Real.sqrt (T ^ 2 / 2 + 1)) fun f ↦ ?_)
        |>.continuous
      change ‖(waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT f).toH1Box‖ ≤
        Real.sqrt (T ^ 2 / 2 + 1) * ‖f‖
      calc ‖(waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT f).toH1Box‖
          ≤ Real.sqrt (T ^ 2 / 2 + 1) *
              ‖squareOp (waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT f).toH1Box‖ :=
            norm_h1BoxSpace_le_mul_norm_squareOp hOmega_bdd hOmega_ne hT _
        _ = Real.sqrt (T ^ 2 / 2 + 1) * ‖f‖ := by
            rw [squareOp_waveBoxSolutionEquiv hOmega_bdd hOmega_ne hT]
    continuous_invFun := by
      refine (LinearMap.mkContinuous lin.symm.toLinearMap 1 fun u ↦ ?_).continuous
      change ‖squareOp u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact norm_squareOp_le_norm_h1BoxSpace u }

private lemma hasDistributionalWaveOp_sub {u₁ u₂ : H1Cylinder Omega T} {f₁ f₂ : L2Cylinder Omega T}
    (h₁ : HasDistributionalWaveOp u₁ f₁) (h₂ : HasDistributionalWaveOp u₂ f₂) :
    HasDistributionalWaveOp (u₁ - u₂) (f₁ - f₂) := by
  have h := h₁.add (h₂.smul (-1 : ℝ))
  have hu_eq : u₁ + (-1 : ℝ) • u₂ = u₁ - u₂ := by
    rw [neg_one_smul ℝ u₂]
    exact (sub_eq_add_neg u₁ u₂).symm
  have hf_eq : f₁ + (-1 : ℝ) • f₂ = f₁ - f₂ := by
    rw [neg_one_smul ℝ f₂]
    exact (sub_eq_add_neg f₁ f₂).symm
  rw [← hu_eq, ← hf_eq]
  exact h

/-- **Superposition for inhomogeneous data (`zank.tex`, Remark at lines 213–215).** Given a
lifting $u_0 \in H^1(Q)$ with $\square u_0 = f_0 \in L^2(Q)$ encoding inhomogeneous initial and
boundary conditions and a source term $f \in L^2(Q)$, there exists a unique $u \in H^1(Q)$ such that
$u - u_0 \in H^1_{0;0,}(Q;\square)$ and $\square u = f$. -/
theorem existsUnique_inhomogeneous_waveBoxVariational [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {u₀ : H1Cylinder Omega T} {f₀ : L2Cylinder Omega T}
    (hu₀ : HasDistributionalWaveOp u₀ f₀) (f : L2Cylinder Omega T) :
    ∃! u : H1Cylinder Omega T,
      u - u₀ ∈ h1BoxSubmodule Omega T ∧ HasDistributionalWaveOp u f := by
  obtain ⟨v_box, hsq, _, _⟩ :=
    exists_waveBox_solution_with_stability hOmega_bdd hOmega_ne hT (f - f₀)
  refine ⟨u₀ + v_box.toH1,
    ⟨by simpa only [add_sub_cancel_left] using v_box.mem_box, ?_⟩, ?_⟩
  · have h1 := hu₀.add (hasDistributionalWaveOp_squareOp v_box)
    have hf_eq : f₀ + squareOp v_box = f := by
      rw [hsq]
      exact add_sub_cancel f₀ f
    rw [← hf_eq]
    exact h1
  · rintro u ⟨hmem, hu⟩
    let diff_box : H1BoxSpace Omega T := ⟨u - u₀, hmem⟩
    have hwave_diff : HasDistributionalWaveOp (u - u₀) (f - f₀) :=
      hasDistributionalWaveOp_sub hu hu₀
    have hsq_diff : squareOp diff_box = f - f₀ :=
      squareOp_eq_of_hasDistributionalWaveOp hwave_diff
    let w_box : H1BoxSpace Omega T := diff_box - v_box
    have hsq_w : squareOp w_box = 0 := by
      change squareOp (diff_box - v_box) = 0
      rw [squareOp_sub, hsq_diff, hsq, sub_self]
    have hvel0 : HasZeroInitVelocity w_box.toH1 0 := by
      have h1 := hasZeroInitVelocity_squareOp w_box
      rwa [hsq_w] at h1
    have hw0 : w_box.toH1 = 0 :=
      eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero
        w_box.hasZeroLateralTrace w_box.hasZeroInitTrace hvel0
    have hsub0 : (u - u₀) - v_box.toH1 = 0 := by
      simpa only [w_box, H1BoxSpace.toH1_sub, diff_box] using hw0
    have huv : u - u₀ = v_box.toH1 := sub_eq_zero.1 hsub0
    calc u = u₀ + (u - u₀) := (add_sub_cancel u₀ u).symm
      _ = u₀ + v_box.toH1 := by rw [huv]

/-- **Remark 4, variational equation for the homogeneous correction (`zank.tex`, lines 213–215).**
Whenever $u \in H^1(Q)$ satisfies $u - u_0 \in H^1_{0;0,}(Q;\square)$ and $\square u = f$, the
homogeneous correction $v = u - u_0 \in H^1_{0;0,}(Q;\square)$ satisfies
$a(v, w) = \langle f - f_0, w \rangle_{L^2(Q)}$ for all $w \in L^2(Q)$. -/
theorem waveBoxSuperposition_variational_eq
    {u₀ u : H1Cylinder Omega T} {f₀ f : L2Cylinder Omega T}
    (hu₀ : HasDistributionalWaveOp u₀ f₀) (hu : HasDistributionalWaveOp u f)
    (hmem : u - u₀ ∈ h1BoxSubmodule Omega T) (w : L2Cylinder Omega T) :
    aWave (⟨⟨u - u₀, hmem⟩⟩ : H1BoxWaveNormSpace Omega T) w = ⟪f - f₀, w⟫_ℝ := by
  have hwave_diff : HasDistributionalWaveOp (u - u₀) (f - f₀) :=
    hasDistributionalWaveOp_sub hu hu₀
  have hsq : squareOp (⟨u - u₀, hmem⟩ : H1BoxSpace Omega T) = f - f₀ :=
    squareOp_eq_of_hasDistributionalWaveOp hwave_diff
  rw [aWave_eq, hsq]

end NormEquivalenceAndInfSup

end Papers.arxiv_2512_23807

end
