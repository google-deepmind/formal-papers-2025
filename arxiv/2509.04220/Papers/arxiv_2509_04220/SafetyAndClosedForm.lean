module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04220.LipschitzController

/-!
# Closed-Loop Safety and Closed-Form Multi-ECBF QP Solution (Theorems 2 and 3)

Formalizes Section 3.2 (lines 342–450) of Cohen, Lavretsky, and Ames
(`arXiv:2509.04220v1`):

1. **Closed-loop safety (Theorem 2, Eq. (25))**:
   `multiECBF_safeSet_isForwardInvariantOn` proves that the optimal multi-ECBF QP controller
   $u^* : E_{\mathrm{set}} \to \mathbb{R}^m$ renders the combined safe intersection
   $\mathcal{S} = \left(\bigcap_{i=1}^m \underline{\mathcal{S}}_i\right) \cap
   \left(\bigcap_{i=1}^m \overline{\mathcal{S}}_i\right)$ forward invariant on $E_{\mathrm{set}}$,
   and `multiECBF_output_box_invariant` deduces $\underline{y} \le y(x(t)) \le \overline{y}$ for
   all $t \ge 0$.
2. **Closed-form solution under the decoupling-matrix Gram weight (Theorem 3, Eq. (27))**:
   when $G(x) = B(x)^\top B(x)$ (`gramDecouplingMatrix`), the
   Gram matrix is symmetric positive definite (`gramDecouplingMatrix_posDef`), its inverse
   orthonormalizes the decoupling rows (`decouplingRow_gramInv_decouplingRow`), and the explicit
   primal-dual pair `(multiECBFClosedFormController, multiECBFDualVec)` satisfies the KKT
   conditions (`multiECBFClosedForm_isQPKKT`) and equals `multiECBFQPController` on
   $E_{\mathrm{set}}$ (`multiECBFQPController_eq_closedForm`).

## Source correspondence

- `main.tex` (Section 3.2, lines 342–450):
  - Theorem 2 (Eq. (25), lines 344–361):
    `multiECBF_safeSet_isForwardInvariantOn`, `multiECBF_output_box_invariant`.
  - Theorem 3 (Eq. (27), Eqs. (28)–(33), lines 365–449):
    `gramDecouplingMatrix`, `gramDecouplingMatrix_posDef`,
    `decouplingRow_gramInv_decouplingRow`, `multiECBFSlackLower`, `multiECBFSlackUpper`,
    `multiECBFDualLower`, `multiECBFDualUpper`, `multiECBFDualVec`,
    `multiECBFClosedFormController`, `multiECBFClosedForm_isQPKKT`,
    `multiECBFQPController_eq_closedForm`.

## Formalization Notes

None.
-/

public section

open Dynamics Filter Matrix ODE Optimization Set Topology
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2509_04220

/-! ### 1. Closed-Loop Forward Invariance and Output Safety (Theorem 2) -/

section SafetyTheorem

variable {n m : ℕ}

/-- Local-horizon form of **Theorem 2**: along any local forward ODE
solution `x` on `[0, T]` staying in `E_set` and starting in $\mathcal{S}$ (`multiECBFSafeSet`),
$x(t)$ remains in $\mathcal{S}$ for all $t \in [0, T]$. -/
theorem multiECBF_safeSet_mem_of_isLocalForwardODESol (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLocalForwardODESol
      (sys.closedLoopField (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd))
      E_set x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ multiECBFSafeSet sys y r ν yMin yMax := by
  let uStar := multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd
  have hfeas : ∀ z ∈ E_set, ∀ i : Fin m,
      (-(∑ k : Fin (r i),
          α i k * ecbfRegressors sys.f (r i) (lowerOutputBarrier y yMin i) z k) ≤
        iteratedLieDeriv sys.f (r i) (lowerOutputBarrier y yMin i) z +
          ∑ l : Fin m, (uStar z).ofLp l *
            lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (lowerOutputBarrier y yMin i)) z) ∧
      (-(∑ k : Fin (r i),
          α i k * ecbfRegressors sys.f (r i) (upperOutputBarrier y yMax i) z k) ≤
        iteratedLieDeriv sys.f (r i) (upperOutputBarrier y yMax i) z +
          ∑ l : Fin m, (uStar z).ofLp l *
            lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (upperOutputBarrier y yMax i)) z) := by
    intro z hz
    exact (multiECBF_qp1_iff_qp2 sys y r hr α yMin yMax z (uStar z)).mpr
      (multiECBFQPController_spec sys y r hr hrel α hα1 yMin yMax hy hG kd hz).1
  rw [mem_multiECBFSafeSet_iff] at hx₀ ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hh_low : ContDiffOn ℝ (r i + 1) (lowerOutputBarrier y yMin i) E_set :=
      (hy_smooth i).sub contDiffOn_const
    have hrel_low : ∀ j < r i - 1, ∀ l : Fin m, ∀ z ∈ E_set,
        lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f j (lowerOutputBarrier y yMin i)) z = 0 := by
      intro j hj l z hz
      cases j with
      | zero =>
        simp only [iteratedLieDeriv_zero, lieDeriv_def]
        have hfderiv : fderiv ℝ (lowerOutputBarrier y yMin i) z =
            fderiv ℝ (fun w ↦ (y w).ofLp i) z := by
          have hsub : lowerOutputBarrier y yMin i = (fun w ↦ (y w).ofLp i + (-yMin i)) := by
            ext w; simp [sub_eq_add_neg]
          rw [hsub, fderiv_add_const]
        rw [hfderiv]
        simpa [iteratedLieDeriv_zero, lieDeriv_def] using hrel.lieDeriv_g_eq_zero i l hj hz
      | succ j =>
        rw [lowerOutputBarrier_eq, iteratedLieDeriv_sub_const sys.f (fun w ↦ (y w).ofLp i) (yMin i)
          (j + 1) (Nat.succ_pos j)]
        exact hrel.lieDeriv_g_eq_zero i l hj hz
    exact mem_ecbfSafeSet_of_isLocalForwardODESol sys (hr i) hE (hpoly i) (hf i) hh_low hrel_low
      (fun z hz ↦ (hfeas z hz i).1) (hx₀.1 i) hx ht
  · have hh_up : ContDiffOn ℝ (r i + 1) (upperOutputBarrier y yMax i) E_set :=
      contDiffOn_const.sub (hy_smooth i)
    have hrel_up : ∀ j < r i - 1, ∀ l : Fin m, ∀ z ∈ E_set,
        lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f j (upperOutputBarrier y yMax i)) z = 0 := by
      intro j hj l z hz
      cases j with
      | zero =>
        simp only [iteratedLieDeriv_zero, lieDeriv_def]
        have hfderiv : fderiv ℝ (upperOutputBarrier y yMax i) z =
            -fderiv ℝ (fun w ↦ (y w).ofLp i) z := by
          have hsub : upperOutputBarrier y yMax i = (fun w ↦ -(y w).ofLp i + yMax i) := by
            ext w; simp [sub_eq_add_neg, add_comm]
          rw [hsub, fderiv_add_const, fderiv_fun_neg]
        rw [hfderiv, neg_apply, neg_eq_zero]
        simpa [iteratedLieDeriv_zero, lieDeriv_def] using hrel.lieDeriv_g_eq_zero i l hj hz
      | succ j =>
        rw [upperOutputBarrier_eq, iteratedLieDeriv_const_sub sys.f (fun w ↦ (y w).ofLp i) (yMax i)
          (j + 1) (Nat.succ_pos j)]
        simp only [lieDeriv_def, fderiv_neg, neg_apply, neg_eq_zero]
        exact hrel.lieDeriv_g_eq_zero i l hj hz
    exact mem_ecbfSafeSet_of_isLocalForwardODESol sys (hr i) hE (hpoly i) (hf i) hh_up hrel_up
      (fun z hz ↦ (hfeas z hz i).2) (hx₀.2 i) hx ht

/-- **Theorem 2**:
Under the conditions of Lemma 2 on an open set $E_{\mathrm{set}}$, where each gain polynomial
`ecbfGainPoly (r i) (α i)` splits with real roots $\nu^i$, the optimal multi-ECBF QP controller
$u^*$ renders the multi-ECBF safe set $\mathcal{S}$ (`multiECBFSafeSet`) forward invariant on
$E_{\mathrm{set}}$. -/
theorem multiECBF_safeSet_isForwardInvariantOn (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set) :
    IsForwardInvariantOn
      (sys.closedLoopField (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd))
      E_set (multiECBFSafeSet sys y r ν yMin yMax) :=
  fun _ hx₀ _ hx _ ht ↦
    multiECBF_safeSet_mem_of_isLocalForwardODESol sys y r hr hE hrel α ν hpoly hα1 yMin yMax hy
      hG kd hf hy_smooth hx₀ (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- **Global closed-loop existence, uniqueness, and safety under compact safe set
(Theorem 2 + Lemma 3)**: when the multi-ECBF safe set $\mathcal{S}$ is compact inside the open
domain $E_{\mathrm{set}}$, Lemma 3 ensures the closed-loop vector field is locally Lipschitz on
$E_{\mathrm{set}}$, and the Compact-Exit Theorem yields a **unique** global forward trajectory
$x : [0, \infty) \to \mathcal{S} \subseteq \mathcal{C}$ for every
$x_0 \in \mathcal{S}$. -/
theorem multiECBF_existsUnique_globalSafeTraj_of_isCompact (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (hG_lip : LocallyLipschitzOn E_set G)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_lip : LocallyLipschitzOn E_set kd)
    (hf1 : ContDiffOn ℝ 1 sys.f E_set)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    (hS_compact : IsCompact (multiECBFSafeSet sys y r ν yMin yMax))
    (hS_sub : multiECBFSafeSet sys y r ν yMin yMax ⊆ E_set)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax) :
    let v := sys.closedLoopField
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd)
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsGlobalForwardODESol v E_set x₀ x ∧
        (∀ t ∈ Ici 0, x t ∈ multiECBFSafeSet sys y r ν yMin yMax) ∧
        (∀ t ∈ Ici 0, x t ∈ outputBoxSet y yMin yMax) ∧
        ∀ z : ℝ → EuclideanSpace ℝ (Fin n),
          IsGlobalForwardODESol v E_set x₀ z → EqOn z x (Ici 0) := by
  intro v
  have hv_lip : LocallyLipschitzOn E_set v :=
    locallyLipschitzOn_multiECBF_closedLoopField sys y r hr hE hrel α hα1 yMin yMax hy
      hG hG_lip hkd_lip hf1 hf hg hy_smooth
  obtain ⟨x, hx, hxS, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap hE hv_lip
    hS_compact hS_sub hx₀ fun _ _ z hz _ ht ↦
      multiECBF_safeSet_mem_of_isLocalForwardODESol sys y r hr hE hrel α ν hpoly hα1 yMin yMax hy
        hG kd hf hy_smooth hx₀ hz ht
  exact ⟨x, hx, hxS, fun t ht ↦ multiECBFSafeSet_subset_outputBoxSet hr ν yMin yMax (hxS t ht),
    huniq⟩

/-- **Output box safety (Eq. (25), Theorem 2)**:
For any initial state $x_0 \in \mathcal{S}$, every forward closed-loop trajectory satisfies
$\underline{y}_i \le y_i(x(t)) \le \overline{y}_i$ for all $t \ge 0$ and all
$i \in \{1,\dots,m\}$. -/
theorem multiECBF_output_box_invariant (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsGlobalForwardODESol
      (sys.closedLoopField (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd))
      E_set x₀ x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    yMin i ≤ (y (x t)).ofLp i ∧ (y (x t)).ofLp i ≤ yMax i := by
  have hinv := multiECBF_safeSet_isForwardInvariantOn sys y r hr hE hrel α ν hpoly hα1
    yMin yMax hy hG kd hf hy_smooth x₀ hx₀ x hx t ht
  exact multiECBFSafeSet_subset_outputBoxSet hr ν yMin yMax hinv i

end SafetyTheorem

/-! ### 2. Closed-Form Primal-Dual Solution under $G(x) = B(x)^\top B(x)$ (Theorem 3) -/

section ClosedFormTheorem

variable {n m : ℕ}

/-- Decoupling-matrix Gram quadratic cost weight $G(x) = B(x)^\top B(x)$. -/
@[expose] noncomputable def gramDecouplingMatrix (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  (decouplingMatrix sys y r x)ᵀ * decouplingMatrix sys y r x

theorem gramDecouplingMatrix_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gramDecouplingMatrix sys y r x =
      (decouplingMatrix sys y r x)ᵀ * decouplingMatrix sys y r x := rfl

/-- Whenever the decoupling matrix $B(x)$ is invertible, its Gram matrix $G(x) = B(x)^\top B(x)$
is symmetric positive definite. -/
theorem gramDecouplingMatrix_posDef (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hB : IsUnit (decouplingMatrix sys y r x).det) :
    (gramDecouplingMatrix sys y r x).PosDef := by
  let B := decouplingMatrix sys y r x
  refine ⟨?_, fun w hw ↦ ?_⟩
  · ext i j
    simp [gramDecouplingMatrix, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  · have hquad : (w.sum fun i xi ↦ w.sum fun j xj ↦
        star xi * (gramDecouplingMatrix sys y r x) i j * xj) =
        ∑ k : Fin m, ((B *ᵥ ⇑w) k) ^ 2 := by
      rw [Finsupp.sum_fintype w _ (fun _ ↦ by simp)]
      have hinner_sum : ∀ i : Fin m, (w.sum fun j xj ↦
          star (w i) * (gramDecouplingMatrix sys y r x) i j * xj) =
          ∑ j : Fin m, star (w i) * (gramDecouplingMatrix sys y r x) i j * w j :=
        fun i ↦ Finsupp.sum_fintype w _ (fun _ ↦ by simp)
      simp_rw [hinner_sum]
      simp only [star_trivial, gramDecouplingMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, sq]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hswap1 : ∀ i : Fin m,
          (∑ j : Fin m, ∑ k : Fin m,
            w i * (decouplingMatrix sys y r x k i * decouplingMatrix sys y r x k j) * w j) =
          ∑ k : Fin m, ∑ j : Fin m,
            w i * (decouplingMatrix sys y r x k i * decouplingMatrix sys y r x k j) * w j :=
        fun _ ↦ Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      simp_rw [hswap1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun i ↦
        Fintype.sum_congr _ _ fun j ↦ ?_
      dsimp only [B]
      ring
    rw [hquad]
    have hBw_ne : B *ᵥ ⇑w ≠ 0 := by
      intro hBw
      apply hw
      ext i
      have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hB.ne_zero hBw
      exact congrFun hw0 i
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hBw_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

/-- Gram-inverse inner product identity $b_i(x)^\top G(x)^{-1} b_k(x) = \delta_{ik}$
(`main.tex:408-414`). -/
theorem decouplingRow_gramInv_decouplingRow (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hB : IsUnit (decouplingMatrix sys y r x).det) (i k : Fin m) :
    ⟪decouplingRow sys y r x i,
        WithLp.toLp 2 ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ (decouplingRow sys y r x k).ofLp)⟫ =
      if i = k then 1 else 0 := by
  let B := decouplingMatrix sys y r x
  let G := gramDecouplingMatrix sys y r x
  have hBT : IsUnit Bᵀ.det := by simpa [Matrix.det_transpose] using hB
  have hGinv : G⁻¹ = B⁻¹ * (Bᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc G * (B⁻¹ * (Bᵀ)⁻¹)
        = Bᵀ * (B * B⁻¹) * (Bᵀ)⁻¹ := by
            simp only [G, B, gramDecouplingMatrix, Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one, Matrix.mul_nonsing_inv Bᵀ hBT]
  have hBGB : B * G⁻¹ * Bᵀ = 1 := by
    calc B * G⁻¹ * Bᵀ
        = (B * B⁻¹) * ((Bᵀ)⁻¹ * Bᵀ) := by rw [hGinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv B hB, Matrix.nonsing_inv_mul Bᵀ hBT, Matrix.one_mul]
  have entry := congr_fun (congr_fun hBGB i) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at entry
  have hinner : ⟪decouplingRow sys y r x i,
      WithLp.toLp 2 (G⁻¹ *ᵥ (decouplingRow sys y r x k).ofLp)⟫ =
      ∑ l : Fin m, (∑ a : Fin m, B i a * G⁻¹ a l) * B k l := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, decouplingRow_apply,
      decouplingMatrix_apply, Matrix.mulVec, dotProduct, B, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Fintype.sum_congr _ _ fun l ↦ Fintype.sum_congr _ _ fun a ↦ by ring
  rw [hinner]
  exact entry

/-- Lower nominal slack $\underline{\omega}_i(x) := a_i(x) + \alpha_1^i (y_i(x) - \underline{y}_i) +
b_i(x)^\top k_{\mathrm{d}}(x)$ (Eq. (27)). -/
@[expose] noncomputable def multiECBFSlackLower (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  multiECBFDriftCoeff sys y r α x i + α i ⟨0, hr i⟩ * ((y x).ofLp i - yMin i) +
    ⟪decouplingRow sys y r x i, kd x⟫

theorem multiECBFSlackLower_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFSlackLower sys y r hr α yMin kd x i =
      multiECBFDriftCoeff sys y r α x i + α i ⟨0, hr i⟩ * ((y x).ofLp i - yMin i) +
        ⟪decouplingRow sys y r x i, kd x⟫ := rfl

/-- Upper nominal slack $\overline{\omega}_i(x) := -a_i(x) - \alpha_1^i (y_i(x) - \overline{y}_i) -
b_i(x)^\top k_{\mathrm{d}}(x)$ (Eq. (27)). -/
@[expose] noncomputable def multiECBFSlackUpper (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  -multiECBFDriftCoeff sys y r α x i - α i ⟨0, hr i⟩ * ((y x).ofLp i - yMax i) -
    ⟪decouplingRow sys y r x i, kd x⟫

theorem multiECBFSlackUpper_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFSlackUpper sys y r hr α yMax kd x i =
      -multiECBFDriftCoeff sys y r α x i - α i ⟨0, hr i⟩ * ((y x).ofLp i - yMax i) -
        ⟪decouplingRow sys y r x i, kd x⟫ := rfl

/-- Closed-form lower Lagrange multiplier $\underline{\lambda}^*_i(x) =
\max\{0, -\underline{\omega}_i(x)\}$ (Eq. (27)). -/
@[expose] noncomputable def multiECBFDualLower (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  max 0 (-multiECBFSlackLower sys y r hr α yMin kd x i)

theorem multiECBFDualLower_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFDualLower sys y r hr α yMin kd x i =
      max 0 (-multiECBFSlackLower sys y r hr α yMin kd x i) := rfl

/-- Closed-form upper Lagrange multiplier $\overline{\lambda}^*_i(x) =
\max\{0, -\overline{\omega}_i(x)\}$ (Eq. (27)). -/
@[expose] noncomputable def multiECBFDualUpper (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  max 0 (-multiECBFSlackUpper sys y r hr α yMax kd x i)

theorem multiECBFDualUpper_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFDualUpper sys y r hr α yMax kd x i =
      max 0 (-multiECBFSlackUpper sys y r hr α yMax kd x i) := rfl

/-- Stacked closed-form dual multiplier vector $\bm{\lambda}^*(x) \in \mathbb{R}^{m \oplus m}$. -/
@[expose] noncomputable def multiECBFDualVec (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim (multiECBFDualLower sys y r hr α yMin kd x)
    (multiECBFDualUpper sys y r hr α yMax kd x)

/-- Closed-form multi-ECBF QP feedback controller
$u^*(x) = k_{\mathrm{d}}(x) + \sum_{i=1}^m (\underline{\lambda}^*_i(x) - \overline{\lambda}^*_i(x))
G(x)^{-1} b_i(x)$ (Eq. (27)). -/
@[expose] noncomputable def multiECBFClosedFormController (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  kd x + ∑ i : Fin m,
    (multiECBFDualLower sys y r hr α yMin kd x i -
        multiECBFDualUpper sys y r hr α yMax kd x i) •
      WithLp.toLp 2
        ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ (decouplingRow sys y r x i).ofLp)

/-- Primal-dual KKT verification for the closed-form solution `(u^*(x), λ^*(x))` under
$G(x) = B(x)^\top B(x)$ (Eqs. (29)–(32)). -/
theorem multiECBFClosedForm_isQPKKT (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (decouplingMatrix sys y r x).det) :
    IsQPKKT (gramDecouplingMatrix sys y r x)
      (-(gramDecouplingMatrix sys y r x *ᵥ (kd x).ofLp))
      (-multiECBFConstraintMatrix sys y r x)
      (multiECBFConstraintVec sys y r hr α yMin yMax x)
      (multiECBFClosedFormController sys y r hr α yMin yMax kd x).ofLp
      (multiECBFDualVec sys y r hr α yMin yMax kd x) := by
  let G := gramDecouplingMatrix sys y r x
  let J := multiECBFConstraintMatrix sys y r x
  let c := multiECBFConstraintVec sys y r hr α yMin yMax x
  let uStar := multiECBFClosedFormController sys y r hr α yMin yMax kd x
  let lamStar := multiECBFDualVec sys y r hr α yMin yMax kd x
  have hG_det : IsUnit G.det := IsUnit.mk0 _ (gramDecouplingMatrix_posDef sys y r hB).det_pos.ne'
  have hGram_row : ∀ i k : Fin m,
      ⟪decouplingRow sys y r x i,
          WithLp.toLp 2 (G⁻¹ *ᵥ (decouplingRow sys y r x k).ofLp)⟫ =
        if i = k then 1 else 0 :=
    fun i k ↦ decouplingRow_gramInv_decouplingRow sys y r hB i k
  have hslack_low : ∀ i : Fin m,
      c (Sum.inl i) + ⟪multiECBFConstraintDir sys y r x (Sum.inl i), uStar⟫ =
        multiECBFSlackLower sys y r hr α yMin kd x i +
          (multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) := by
    intro i
    simp only [uStar, G, multiECBFClosedFormController, multiECBFConstraintDir_inl, inner_add_right,
      inner_sum, inner_smul_right, hGram_row i, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c, multiECBFConstraintVec_inl,
      multiECBFSlackLower]
    ring
  have hslack_up : ∀ i : Fin m,
      c (Sum.inr i) + ⟪multiECBFConstraintDir sys y r x (Sum.inr i), uStar⟫ =
        multiECBFSlackUpper sys y r hr α yMax kd x i -
          (multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) := by
    intro i
    simp only [uStar, G, multiECBFClosedFormController, multiECBFConstraintDir_inr, inner_neg_left,
      inner_add_right, inner_sum, inner_smul_right, hGram_row i, c, multiECBFConstraintVec_inr,
      multiECBFSlackUpper]
    have hsum_ite : ∑ x_1 : Fin m,
        (multiECBFDualLower sys y r hr α yMin kd x x_1 -
          multiECBFDualUpper sys y r hr α yMax kd x x_1) *
          -(if i = x_1 then (1 : ℝ) else 0) =
        ∑ x_1 : Fin m,
          if i = x_1 then
            -multiECBFDualLower sys y r hr α yMin kd x x_1 +
              multiECBFDualUpper sys y r hr α yMax kd x x_1
          else 0 :=
      Fintype.sum_congr _ _ fun x_1 ↦ by split_ifs <;> ring
    simp only [hsum_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_slacks : ∀ i : Fin m,
      multiECBFSlackLower sys y r hr α yMin kd x i +
        multiECBFSlackUpper sys y r hr α yMax kd x i > 0 := by
    intro i
    simp only [multiECBFSlackLower, multiECBFSlackUpper]
    have hpos : 0 < α i ⟨0, hr i⟩ * (yMax i - yMin i) :=
      mul_pos (hα1 i) (sub_pos.mpr (hy i))
    linarith
  have hprimal_low : ∀ i : Fin m,
      0 ≤ multiECBFSlackLower sys y r hr α yMin kd x i +
        (multiECBFDualLower sys y r hr α yMin kd x i -
          multiECBFDualUpper sys y r hr α yMax kd x i) := by
    intro i
    have hsum := hsum_slacks i
    dsimp only [multiECBFDualLower, multiECBFDualUpper]
    rcases le_total 0 (multiECBFSlackLower sys y r hr α yMin kd x i) with h1 | h1 <;>
      rcases le_total 0 (multiECBFSlackUpper sys y r hr α yMax kd x i) with h2 | h2
    · rw [max_eq_left (neg_nonpos.mpr h1), max_eq_left (neg_nonpos.mpr h2)]; linarith
    · rw [max_eq_left (neg_nonpos.mpr h1), max_eq_right (neg_nonneg.mpr h2)]; linarith
    · rw [max_eq_right (neg_nonneg.mpr h1), max_eq_left (neg_nonpos.mpr h2)]; linarith
    · linarith
  have hprimal_up : ∀ i : Fin m,
      0 ≤ multiECBFSlackUpper sys y r hr α yMax kd x i -
        (multiECBFDualLower sys y r hr α yMin kd x i -
          multiECBFDualUpper sys y r hr α yMax kd x i) := by
    intro i
    have hsum := hsum_slacks i
    dsimp only [multiECBFDualLower, multiECBFDualUpper]
    rcases le_total 0 (multiECBFSlackLower sys y r hr α yMin kd x i) with h1 | h1 <;>
      rcases le_total 0 (multiECBFSlackUpper sys y r hr α yMax kd x i) with h2 | h2
    · rw [max_eq_left (neg_nonpos.mpr h1), max_eq_left (neg_nonpos.mpr h2)]; linarith
    · rw [max_eq_left (neg_nonpos.mpr h1), max_eq_right (neg_nonneg.mpr h2)]; linarith
    · rw [max_eq_right (neg_nonneg.mpr h1), max_eq_left (neg_nonpos.mpr h2)]; linarith
    · linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isQPFeasible_neg_iff]
    intro j
    have hdot : (J *ᵥ uStar.ofLp) j = ⟪multiECBFConstraintDir sys y r x j, uStar⟫ := by
      simp [J, multiECBFConstraintMatrix_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm]
    rw [hdot]
    rcases j with i | i
    · rw [hslack_low i]; exact hprimal_low i
    · rw [hslack_up i]; exact hprimal_up i
  · intro j
    rcases j with i | i
    · exact le_max_left 0 _
    · exact le_max_left 0 _
  · intro j
    have hdiff : ((-J) *ᵥ uStar.ofLp) j - c j =
        -(c j + ⟪multiECBFConstraintDir sys y r x j, uStar⟫) := by
      simp [J, multiECBFConstraintMatrix_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm]
      ring
    rw [hdiff, mul_neg, neg_eq_zero]
    rcases j with i | i
    · have hsum := hsum_slacks i
      rw [hslack_low i]
      dsimp only [lamStar, multiECBFDualVec, Sum.elim_inl, multiECBFDualLower, multiECBFDualUpper]
      rcases le_total 0 (multiECBFSlackLower sys y r hr α yMin kd x i) with h1 | h1
      · rw [max_eq_left (neg_nonpos.mpr h1), zero_mul]
      · have h2 : 0 ≤ multiECBFSlackUpper sys y r hr α yMax kd x i := by linarith
        rw [max_eq_right (neg_nonneg.mpr h1), max_eq_left (neg_nonpos.mpr h2)]
        ring
    · have hsum := hsum_slacks i
      rw [hslack_up i]
      dsimp only [lamStar, multiECBFDualVec, Sum.elim_inr, multiECBFDualLower, multiECBFDualUpper]
      rcases le_total 0 (multiECBFSlackUpper sys y r hr α yMax kd x i) with h2 | h2
      · rw [max_eq_left (neg_nonpos.mpr h2), zero_mul]
      · have h1 : 0 ≤ multiECBFSlackLower sys y r hr α yMin kd x i := by linarith
        rw [max_eq_right (neg_nonneg.mpr h2), max_eq_left (neg_nonpos.mpr h1)]
        ring
  · ext l
    have hGu : (G *ᵥ uStar.ofLp) l = (G *ᵥ (kd x).ofLp) l +
        ∑ i : Fin m,
          (multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) *
            (decouplingRow sys y r x i).ofLp l := by
      simp only [uStar, multiECBFClosedFormController, WithLp.ofLp_add, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Matrix.mulVec_add, Pi.add_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      have hcancel : (G *ᵥ ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ
          (decouplingRow sys y r x i).ofLp)) l = (decouplingRow sys y r x i).ofLp l := by
        change (G *ᵥ (G⁻¹ *ᵥ (decouplingRow sys y r x i).ofLp)) l = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mulVec]
      have hterm : ∑ a : Fin m, ∑ b : Fin m, G l a *
          ((multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) *
            ((gramDecouplingMatrix sys y r x)⁻¹ a b * (decouplingRow sys y r x i).ofLp b)) =
          (multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) *
            (G *ᵥ ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ (decouplingRow sys y r x i).ofLp)) l := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun b ↦ by ring
      rw [hterm, hcancel]
    have hJT : ((-J)ᵀ *ᵥ lamStar) l =
        -∑ i : Fin m,
          (multiECBFDualLower sys y r hr α yMin kd x i -
            multiECBFDualUpper sys y r hr α yMax kd x i) *
            (decouplingRow sys y r x i).ofLp l := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply, J,
        multiECBFConstraintMatrix_apply, lamStar, multiECBFDualVec,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, multiECBFConstraintDir_inl,
        multiECBFConstraintDir_inr, WithLp.ofLp_neg, Pi.neg_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Fintype.sum_congr _ _ fun i ↦ by ring
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    rw [hGu, hJT]
    ring

/-- **Theorem 3 (Eq. (27))**:
When $G(x) = B(x)^\top B(x)$, the optimal multi-ECBF QP controller `multiECBFQPController`
coincides at every $x \in E_{\mathrm{set}}$ with the explicit closed-form controller
`multiECBFClosedFormController`. -/
theorem multiECBFQPController_eq_closedForm (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy
        (gramDecouplingMatrix sys y r)
        (fun _ hz ↦
          gramDecouplingMatrix_posDef sys y r (det_decouplingMatrix_isUnit hrel hz)) kd x =
      multiECBFClosedFormController sys y r hr α yMin yMax kd x := by
  have hB := det_decouplingMatrix_isUnit hrel hx
  have hGpd := gramDecouplingMatrix_posDef sys y r hB
  have hGsymm : (gramDecouplingMatrix sys y r x).IsSymm := isSymm_of_posDef hGpd
  have hkkt := multiECBFClosedForm_isQPKKT sys y r hr α hα1 yMin yMax hy kd hB
  have hqpOpt := isQPPrimalOpt_of_isQPKKT hGpd.posSemidef hkkt
  have hmin : IsMultiECBFQPMinimizer sys y r hr α yMin yMax
      (gramDecouplingMatrix sys y r) kd x
      (multiECBFClosedFormController sys y r hr α yMin yMax kd x) :=
    (isMultiECBFQPMinimizer_iff_isQPPrimalOpt sys y r hr α yMin yMax hGsymm kd _).mpr hqpOpt
  exact (eq_multiECBFQPController_of_isMinimizer sys y r hr hrel α hα1 yMin yMax hy
    (fun _ hz ↦ gramDecouplingMatrix_posDef sys y r (det_decouplingMatrix_isUnit hrel hz))
    kd hx hmin).symm

/-- **Uniqueness of the closed-form primal-dual KKT pair**:
under $G(x) = B(x)^\top B(x)$ and nonsingularity of $B(x)$, `(u^*(x), λ^*(x))` is the **unique**
primal-dual KKT solution of the multi-ECBF QP at `x`. -/
theorem multiECBFClosedForm_isQPKKT_unique (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (decouplingMatrix sys y r x).det)
    {u : Fin m → ℝ} {lam : Fin m ⊕ Fin m → ℝ}
    (hkkt : IsQPKKT (gramDecouplingMatrix sys y r x)
      (-(gramDecouplingMatrix sys y r x *ᵥ (kd x).ofLp))
      (-multiECBFConstraintMatrix sys y r x)
      (multiECBFConstraintVec sys y r hr α yMin yMax x) u lam) :
    u = (multiECBFClosedFormController sys y r hr α yMin yMax kd x).ofLp ∧
      lam = multiECBFDualVec sys y r hr α yMin yMax kd x := by
  let G := gramDecouplingMatrix sys y r x
  let J := multiECBFConstraintMatrix sys y r x
  let c := multiECBFConstraintVec sys y r hr α yMin yMax x
  let uStar := multiECBFClosedFormController sys y r hr α yMin yMax kd x
  let lamStar := multiECBFDualVec sys y r hr α yMin yMax kd x
  have hGpd : G.PosDef := gramDecouplingMatrix_posDef sys y r hB
  have hkktStar := multiECBFClosedForm_isQPKKT sys y r hr α hα1 yMin yMax hy kd hB
  have hu_opt := isQPPrimalOpt_of_isQPKKT hGpd.posSemidef hkkt
  have huStar_opt := isQPPrimalOpt_of_isQPKKT hGpd.posSemidef hkktStar
  have hu_eq : u = uStar.ofLp := by
    have huniq := existsUnique_isQPPrimalOpt_of_posDef hGpd
      (-(G *ᵥ (kd x).ofLp)) (-J) c ⟨u, hkkt.1⟩
    obtain ⟨w, _, hw⟩ := huniq
    exact (hw u hu_opt).trans (hw uStar.ofLp huStar_opt).symm
  refine ⟨hu_eq, ?_⟩
  have hstat_diff : (-J)ᵀ *ᵥ (lam - lamStar) = 0 := by
    have h1 := hkkt.2.2.2
    have h2 := hkktStar.2.2.2
    rw [hu_eq] at h1
    rw [Matrix.mulVec_sub]
    ext l
    have hl1 := congrFun h1 l
    have hl2 := congrFun h2 l
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply] at hl1 hl2 ⊢
    linarith
  have hdiff_eq : ∀ i : Fin m,
      lam (Sum.inl i) - lam (Sum.inr i) = lamStar (Sum.inl i) - lamStar (Sum.inr i) := by
    let δ : Fin m → ℝ := fun i ↦
      (lam (Sum.inl i) - lam (Sum.inr i)) - (lamStar (Sum.inl i) - lamStar (Sum.inr i))
    have hBδ : (decouplingMatrix sys y r x)ᵀ *ᵥ δ = 0 := by
      ext l
      have hl := congrFun hstat_diff l
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply,
        Pi.sub_apply, Pi.zero_apply, J, multiECBFConstraintMatrix_apply, Fintype.sum_sum_type,
        multiECBFConstraintDir_inl, multiECBFConstraintDir_inr, WithLp.ofLp_neg, Pi.neg_apply,
        decouplingRow_apply, decouplingMatrix_apply] at hl ⊢
      have heq : ∑ i : Fin m,
          lieDeriv (sys.controlCol l)
            (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x * δ i =
          -(∑ i : Fin m,
              -(lieDeriv (sys.controlCol l)
                (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x) *
                (lam (Sum.inl i) - lamStar (Sum.inl i)) +
            ∑ i : Fin m,
              -(-(lieDeriv (sys.controlCol l)
                (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x)) *
                (lam (Sum.inr i) - lamStar (Sum.inr i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [δ]
        ring
      rw [heq, hl, neg_zero]
    have hdetT : IsUnit (decouplingMatrix sys y r x)ᵀ.det := by
      simpa [Matrix.det_transpose] using hB
    have hδ0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT.ne_zero hBδ
    intro i
    exact sub_eq_zero.mp (congrFun hδ0 i)
  have hnot_both : ∀ (μ : Fin m ⊕ Fin m → ℝ),
      (∀ j, μ j * (((-J) *ᵥ uStar.ofLp) j - c j) = 0) →
      ∀ i : Fin m, μ (Sum.inl i) = 0 ∨ μ (Sum.inr i) = 0 := by
    intro μ hcs i
    have hcs1 := hcs (Sum.inl i)
    have hcs2 := hcs (Sum.inr i)
    have hsum_slack : -(((-J) *ᵥ uStar.ofLp) (Sum.inl i) - c (Sum.inl i)) +
        -(((-J) *ᵥ uStar.ofLp) (Sum.inr i) - c (Sum.inr i)) =
        α i ⟨0, hr i⟩ * (yMax i - yMin i) := by
      simp only [J, c, Matrix.mulVec, dotProduct, Matrix.neg_apply,
        multiECBFConstraintMatrix_apply, multiECBFConstraintDir_inl, multiECBFConstraintDir_inr,
        WithLp.ofLp_neg, Pi.neg_apply, multiECBFConstraintVec_inl, multiECBFConstraintVec_inr]
      have hneg_sum : ∑ l : Fin m, -(-(decouplingRow sys y r x i).ofLp l) * uStar.ofLp l =
          ∑ l : Fin m, (decouplingRow sys y r x i).ofLp l * uStar.ofLp l :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      have hneg_sum' : ∑ l : Fin m, -((decouplingRow sys y r x i).ofLp l) * uStar.ofLp l =
          -(∑ l : Fin m, (decouplingRow sys y r x i).ofLp l * uStar.ofLp l) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hneg_sum, hneg_sum']
      ring
    have hpos : 0 < α i ⟨0, hr i⟩ * (yMax i - yMin i) :=
      mul_pos (hα1 i) (sub_pos.mpr (hy i))
    rcases mul_eq_zero.mp hcs1 with h1 | h1
    · exact Or.inl h1
    · rcases mul_eq_zero.mp hcs2 with h2 | h2
      · exact Or.inr h2
      · linarith
  have hnb_lam := hnot_both lam (by intro j; have h := hkkt.2.2.1 j; rwa [hu_eq] at h)
  have hnb_star := hnot_both lamStar hkktStar.2.2.1
  ext j
  rcases j with i | i
  · have h1 := hkkt.2.1 (Sum.inl i)
    have h2 := hkkt.2.1 (Sum.inr i)
    have hs1 := hkktStar.2.1 (Sum.inl i)
    have hs2 := hkktStar.2.1 (Sum.inr i)
    have hdiff := hdiff_eq i
    rcases hnb_lam i with hl | hr' <;> rcases hnb_star i with hsl | hsr <;> linarith
  · have h1 := hkkt.2.1 (Sum.inl i)
    have h2 := hkkt.2.1 (Sum.inr i)
    have hs1 := hkktStar.2.1 (Sum.inl i)
    have hs2 := hkktStar.2.1 (Sum.inr i)
    have hdiff := hdiff_eq i
    rcases hnb_lam i with hl | hr' <;> rcases hnb_star i with hsl | hsr <;> linarith

end ClosedFormTheorem

end Papers.arxiv_2509_04220
