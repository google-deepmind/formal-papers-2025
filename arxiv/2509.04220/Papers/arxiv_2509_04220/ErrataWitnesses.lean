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

public import Papers.arxiv_2509_04220.ExamplesAndWitnesses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples Documenting Formalization Notes in `arXiv:2509.04220v1`

Formalizes compiling Lean 4 counterexamples corresponding to the source discrepancies documented
in `README.md` (`## Formalization Notes`):

1. `errata_ecbf_Cr_not_invariant` (`main.tex:95–108`): shows that including the
   top index $i = r$ in $\mathcal{S} = \bigcap_{i=0}^r \mathcal{C}_i$ fails forward invariance
   even for a linear scalar system $\dot{x} = -2x + u$ with $h(x) = x$ ($r = 1$) and an affine
   controller $k(x) = x + 1$ satisfying Eq. (9) globally.
2. `errata_thmECBF_requires_relDeg` (`main.tex:103–109`): shows that Theorem 1 cannot hold
without the relative-degree hypothesis $L_g L_f^j h(x) = 0$
   for $j < r - 1$, via an explicit $r = 2$ scalar counterexample $\dot{x} = -3x + u$, $h(x) = x$.
3. `errata_tracking_global_sup_unbounded` (`main.tex:513`): disproves the claim
   in the proof of Proposition 1 that compact $\mathcal{S}$, continuous $k_{\mathrm{cbf}}$, and
   bounded $y_{\mathrm{d}}$ with bounded derivatives imply $\sup_{t \ge 0} \|k_{\mathrm{cbf}}(
   x(t), t)\| < \infty$, via a time-varying nominal tracking gain $k_{\mathrm{d}}(x, t) =
   -(3 + t) x$ on $\mathcal{S} = [1, 2]$.
4. `errata_flatness_atan2_sign` (`main.tex:600`): shows that the unnegated angle
   formula $\theta_{\mathrm{d}} = \mathrm{atan2}(k_{\mathbf{z},1}, k_{\mathbf{z},2})$ fails to
   align positive thrust $F [-\sin\theta_{\mathrm{d}}, \cos\theta_{\mathrm{d}}]^\top$ with
   $k_{\mathbf{z}} = (1, 0)$, whereas $\mathrm{atan2}(-k_{\mathbf{z},1}, k_{\mathbf{z},2})$
   succeeds.
-/

public section

open Dynamics Filter Matrix ODE Polynomial Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_04220

section ErrataCounterexamples

private lemma lieDeriv_fin1_coord (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv V (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) z = (V z).ofLp 0 := by
  have hproj : (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) =
      ⇑(EuclideanSpace.proj (0 : Fin 1)) := rfl
  rw [lieDeriv_def, hproj, ContinuousLinearMap.fderiv]
  rfl

private lemma lieDeriv_const_mul_fin1_coord
    (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (c : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv V (fun w : EuclideanSpace ℝ (Fin 1) ↦ c * w.ofLp 0) z = c * (V z).ofLp 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := c • EuclideanSpace.proj (0 : Fin 1)
  have hL : (fun w : EuclideanSpace ℝ (Fin 1) ↦ c * w.ofLp 0) = ⇑L := rfl
  rw [lieDeriv_def, hL, ContinuousLinearMap.fderiv]
  rfl

private lemma hasDerivAt_fin1_toLp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![f s] : EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 ![f']) t := by
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![1])
  have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![f s] : EuclideanSpace ℝ (Fin 1))) = emb ∘ f := by
    ext s i
    fin_cases i
    simp [emb]
  have hval : emb f' = WithLp.toLp 2 ![f'] := by
    ext i
    fin_cases i
    simp [emb]
  rw [heq, ← hval]
  exact emb.hasFDerivAt.comp_hasDerivAt t hf

private lemma locallyLipschitzOn_univ_affine_fin1 (a b : ℝ) :
    LocallyLipschitzOn univ
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 ![a * z.ofLp 0 + b] : EuclideanSpace ℝ (Fin 1))) := by
  have hlip : LipschitzWith (Real.toNNReal |a|)
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 ![a * z.ofLp 0 + b] : EuclideanSpace ℝ (Fin 1))) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.cons_val_zero, Real.dist_eq,
      Real.sqrt_sq_eq_abs, abs_abs, Real.coe_toNNReal _ (abs_nonneg a)]
    have hsub : a * z₁.ofLp 0 + b - (a * z₂.ofLp 0 + b) = a * (z₁.ofLp 0 - z₂.ofLp 0) := by ring
    rw [hsub, abs_mul]
  exact hlip.locallyLipschitz.locallyLipschitzOn

/-- **Counterexample Witness 1a (`main.tex:95–108`)**:
For the scalar system $\dot{x} = -2x + u$, smooth barrier $h(x) = x$ ($r = 1$, $\alpha_1 = 1$,
$\nu_1 = -1$), and globally Lipschitz affine feedback $k(x) = x + 1$, all hypotheses of Theorem 1
hold (`IsECBF`, negative real root $\nu_1 < 0$, locally Lipschitz $k$, ECBF inequality on
$\mathbb{R}$, and $x_0 = 0 \in \mathrm{ecbfSafeSet} \cap \{x : \psi_1^{\mathrm{drift}}(x) \ge
0\}$), yet the unique global closed-loop trajectory $x(t) = 1 - e^{-t}$ exits
$\{x : \psi_1^{\mathrm{drift}}(x) \ge 0\}$ for every $t > 0$. -/
theorem errata_ecbf_Cr_not_invariant :
    let sys : ControlAffineSystem 1 1 :=
      { f := fun z ↦ (-2 : ℝ) • z
        g := fun _ ↦ !![1] }
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0
    let α : Fin 1 → ℝ := ![1]
    let ν : Fin 1 → ℝ := ![-1]
    let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z.ofLp 0 + 1]
    let psi1Drift : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z ↦ lieDeriv sys.f h z - ν 0 * h z
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![1 - Real.exp (-t)]
    IsECBF sys 1 h ∧
      ecbfGainPoly 1 α = ∏ i : Fin 1, (Polynomial.X - Polynomial.C (ν i)) ∧
      (∀ i : Fin 1, ν i < 0) ∧
      LocallyLipschitzOn univ k ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        -(α 0 * h z) ≤
          iteratedLieDeriv sys.f 1 h z +
            (k z).ofLp 0 * lieDeriv (sys.controlCol 0) (iteratedLieDeriv sys.f 0 h) z) ∧
      x₀ ∈ ecbfSafeSet sys.f 1 ν h ∧
      (0 ≤ h x₀ ∧ 0 ≤ psi1Drift x₀) ∧
      IsGlobalForwardODESol (sys.closedLoopField k) univ x₀ x ∧
      ∀ t : ℝ, 0 < t → 0 ≤ h (x t) ∧ psi1Drift (x t) < 0 := by
  intro sys h α ν k psi1Drift x₀ x
  have hLf : ∀ z : EuclideanSpace ℝ (Fin 1), lieDeriv sys.f h z = -2 * z.ofLp 0 := by
    intro z
    change lieDeriv sys.f (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) z = _
    rw [lieDeriv_fin1_coord]
    simp [sys]
  have hLg : ∀ z : EuclideanSpace ℝ (Fin 1), lieDeriv (sys.controlCol 0) h z = 1 := by
    intro z
    change lieDeriv (sys.controlCol 0) (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) z = _
    rw [lieDeriv_fin1_coord]
    simp [ControlAffineSystem.controlCol_apply, sys]
  have hpoly : ecbfGainPoly 1 α = ∏ i : Fin 1, (Polynomial.X - Polynomial.C (ν i)) := by
    change Polynomial.X ^ 1 + ∑ i : Fin 1, Polynomial.C (α i) * Polynomial.X ^ i.1 =
      ∏ i : Fin 1, (Polynomial.X - Polynomial.C (ν i))
    simp [α, ν, sub_eq_add_neg, add_comm]
  have hν_neg : ∀ i : Fin 1, ν i < 0 := fun i ↦ by
    fin_cases i; norm_num [ν]
  have hk_ecbf : ∀ z : EuclideanSpace ℝ (Fin 1),
      -(α 0 * h z) ≤
        iteratedLieDeriv sys.f 1 h z +
          (k z).ofLp 0 * lieDeriv (sys.controlCol 0) (iteratedLieDeriv sys.f 0 h) z := by
    intro z
    simp only [iteratedLieDeriv_one, iteratedLieDeriv_zero, hLf, hLg, α, h, k,
      Matrix.cons_val_zero]
    linarith
  have hisECBF : IsECBF sys 1 h := by
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    refine ⟨Nat.zero_lt_one, proj0.contDiff.of_le le_top,
      (contDiff_id.const_smul (-2 : ℝ)).of_le le_top, α, ⟨ν, hν_neg, hpoly⟩, fun z ↦ ⟨k z, ?_⟩⟩
    simpa [Finset.univ_unique, Fin.default_eq_zero, ecbfRegressors_apply,
      iteratedLieDeriv_zero] using hk_ecbf z
  have hk_lip : LocallyLipschitzOn univ k := by
    have hk_eq : k = fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 ![(1 : ℝ) * z.ofLp 0 + 1] : EuclideanSpace ℝ (Fin 1)) := by
      ext z i; fin_cases i; simp [k]
    rw [hk_eq]
    exact locallyLipschitzOn_univ_affine_fin1 1 1
  have hx₀_safe : x₀ ∈ ecbfSafeSet sys.f 1 ν h := by
    rw [mem_ecbfSafeSet_iff]
    intro i; fin_cases i
    simp [ecbfPsi_zero, h, x₀]
  refine ⟨hisECBF, hpoly, hν_neg, hk_lip, hk_ecbf, hx₀_safe,
    ⟨by simp [h, x₀], by simp [psi1Drift, hLf, h, x₀, ν]⟩, ?_, fun t ht ↦ ?_⟩
  · refine ⟨by ext i; fin_cases i; simp [x, x₀], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hd_real : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_sub (1 : ℝ)
    have hd_vec := (hasDerivAt_fin1_toLp hd_real).hasDerivWithinAt (s := Ici (0 : ℝ))
    have hvf : sys.closedLoopField k (x t) = WithLp.toLp 2 ![Real.exp (-t)] := by
      ext i
      fin_cases i
      simp [ControlAffineSystem.closedLoopField_def, ControlAffineSystem.vectorField_def,
        sys, k, x]
      ring
    rwa [hvf]
  · have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨?_, ?_⟩
    · simp only [h, x, Matrix.cons_val_zero]
      linarith
    · simp only [psi1Drift, hLf, h, x, ν, Matrix.cons_val_zero]
      linarith

/-- **Counterexample Witness 1b (`main.tex:103–109`)**:
Theorem 1 omits the relative-degree hypothesis $L_g L_f^j h(x) = 0$ for
$j < r - 1$. For $r = 2$, $\dot{x} = -3x + u$, $h(x) = x$ (which has relative degree $1$, not $2$),
$\alpha = (1, 2)$, $\nu = (-1, -1)$, and globally Lipschitz $k(x) = \frac{4}{3} x - 1$, every
hypothesis explicitly stated in Theorem 1 holds (`IsECBF`, gain polynomial $(X + 1)^2$ with
negative real roots $\nu_i < 0$, locally Lipschitz $k$, ECBF inequality on $\mathbb{R}$, and
$x_0 = 0 \in \mathrm{ecbfSafeSet}$), yet the global closed-loop trajectory
$x(t) = -\frac{3}{5}(1 - e^{-(5/3)t})$ violates $h(x(t)) \ge 0$ for all $t > 0$. -/
theorem errata_thmECBF_requires_relDeg :
    let sys : ControlAffineSystem 1 1 :=
      { f := fun z ↦ (-3 : ℝ) • z
        g := fun _ ↦ !![1] }
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0
    let α : Fin 2 → ℝ := ![1, 2]
    let ν : Fin 2 → ℝ := ![-1, -1]
    let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![(4 / 3 : ℝ) * z.ofLp 0 - 1]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 ![-(3 / 5 : ℝ) * (1 - Real.exp (-(5 / 3 : ℝ) * t))]
    IsECBF sys 2 h ∧
      ecbfGainPoly 2 α = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (ν i)) ∧
      (∀ i : Fin 2, ν i < 0) ∧
      LocallyLipschitzOn univ k ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        -(∑ i : Fin 2, α i * ecbfRegressors sys.f 2 h z i) ≤
          iteratedLieDeriv sys.f 2 h z +
            ∑ j : Fin 1, (k z).ofLp j *
              lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f 1 h) z) ∧
      x₀ ∈ ecbfSafeSet sys.f 2 ν h ∧
      IsGlobalForwardODESol (sys.closedLoopField k) univ x₀ x ∧
      ∀ t : ℝ, 0 < t → h (x t) < 0 := by
  intro sys h α ν k x₀ x
  have hLf1 : ∀ z : EuclideanSpace ℝ (Fin 1),
      iteratedLieDeriv sys.f 1 h z = -3 * z.ofLp 0 := by
    intro z
    simp only [iteratedLieDeriv_one]
    change lieDeriv sys.f (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) z = _
    rw [lieDeriv_fin1_coord]
    simp [sys]
  have hLf2 : ∀ z : EuclideanSpace ℝ (Fin 1),
      iteratedLieDeriv sys.f 2 h z = 9 * z.ofLp 0 := by
    intro z
    rw [iteratedLieDeriv_succ]
    have hfun : iteratedLieDeriv sys.f 1 h = fun w : EuclideanSpace ℝ (Fin 1) ↦ -3 * w.ofLp 0 :=
      funext hLf1
    rw [hfun, lieDeriv_const_mul_fin1_coord]
    simp [sys]
    ring
  have hLgLf : ∀ z : EuclideanSpace ℝ (Fin 1),
      lieDeriv (sys.controlCol 0) (iteratedLieDeriv sys.f 1 h) z = -3 := by
    intro z
    have hfun : iteratedLieDeriv sys.f 1 h = fun w : EuclideanSpace ℝ (Fin 1) ↦ -3 * w.ofLp 0 :=
      funext hLf1
    rw [hfun, lieDeriv_const_mul_fin1_coord]
    simp [ControlAffineSystem.controlCol_apply, sys]
  have hpoly : ecbfGainPoly 2 α = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (ν i)) := by
    change Polynomial.X ^ 2 + ∑ i : Fin 2, Polynomial.C (α i) * Polynomial.X ^ i.1 =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (ν i))
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
      α, ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.C_neg, Polynomial.C_ofNat, map_one]
    ring
  have hν_neg : ∀ i : Fin 2, ν i < 0 := fun i ↦ by
    fin_cases i <;> norm_num [ν]
  have hk_ecbf : ∀ z : EuclideanSpace ℝ (Fin 1),
      -(∑ i : Fin 2, α i * ecbfRegressors sys.f 2 h z i) ≤
        iteratedLieDeriv sys.f 2 h z +
          ∑ j : Fin 1, (k z).ofLp j *
            lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f 1 h) z := by
    intro z
    simp only [Fin.sum_univ_two, Fin.isValue, ecbfRegressors_apply, Fin.val_zero, Fin.val_one,
      iteratedLieDeriv_zero, hLf1, hLf2, hLgLf, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp only [α, h, k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hisECBF : IsECBF sys 2 h := by
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    exact ⟨by norm_num, proj0.contDiff.of_le le_top,
      (contDiff_id.const_smul (-3 : ℝ)).of_le le_top, α, ⟨ν, hν_neg, hpoly⟩,
      fun z ↦ ⟨k z, hk_ecbf z⟩⟩
  have hk_lip : LocallyLipschitzOn univ k := by
    have hk_eq : k = fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 ![(4 / 3 : ℝ) * z.ofLp 0 + (-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by
      ext z i; fin_cases i; simp [k, sub_eq_add_neg]
    rw [hk_eq]
    exact locallyLipschitzOn_univ_affine_fin1 (4 / 3) (-1)
  refine ⟨hisECBF, hpoly, hν_neg, hk_lip, hk_ecbf, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [mem_ecbfSafeSet_iff]
    intro i
    fin_cases i
    · simp [ecbfPsi_zero, h, x₀]
    · change 0 ≤ ecbfPsi sys.f 2 ν h (0 + 1) x₀
      rw [ecbfPsi_succ_of_lt _ 2 _ _ Nat.zero_lt_two]
      have hld : lieDeriv sys.f h x₀ = 0 := by
        simpa [iteratedLieDeriv_one, x₀] using hLf1 x₀
      simp [ecbfPsi_zero, hld, h, x₀]
  · refine ⟨by ext i; fin_cases i; simp [x, x₀], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(5 / 3 : ℝ) * s))
        (Real.exp (-(5 / 3 : ℝ) * t) * -(5 / 3 : ℝ)) t := by
      simpa using (((hasDerivAt_id t).const_mul (-(5 / 3 : ℝ))).exp)
    have hd_real : HasDerivAt
        (fun s : ℝ ↦ -(3 / 5 : ℝ) * (1 - Real.exp (-(5 / 3 : ℝ) * s)))
        (-Real.exp (-(5 / 3 : ℝ) * t)) t := by
      convert (hd_exp.const_sub (1 : ℝ)).const_mul (-(3 / 5 : ℝ)) using 1
      ring
    have hd_vec := (hasDerivAt_fin1_toLp hd_real).hasDerivWithinAt (s := Ici (0 : ℝ))
    have hvf : sys.closedLoopField k (x t) =
        WithLp.toLp 2 ![-Real.exp (-(5 / 3 : ℝ) * t)] := by
      ext i
      fin_cases i
      simp [ControlAffineSystem.closedLoopField_def, ControlAffineSystem.vectorField_def,
        sys, k, x]
      ring
    rwa [hvf]
  · have hexp_lt : Real.exp (-(5 / 3 : ℝ) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    simp only [h, x, Matrix.cons_val_zero]
    nlinarith

/-- **Counterexample Witness 2 (`main.tex:513`)**:
In the proof of Proposition 1 (`main.tex:513`), the paper asserts that compactness of $\mathcal{S}$,
continuity of $k_{\mathrm{cbf}}$, and boundedness of $y_{\mathrm{d}}$ and its derivatives imply
$\sup_{t \ge 0} \|k_{\mathrm{cbf}}(x(t), t)\| < \infty$. On $\dot{x} = u$ with vector relative
degree $r = (1)$, Hurwitz ECBF gains $\alpha = (1)$, $\nu = (-1)$, compact safe set
$\mathcal{S} = [1, 2]$, $y_{\mathrm{d}}(t) \equiv 0$, $C^1$ Lyapunov function $V(x, t) = \|x\|^2$,
and smooth locally Lipschitz ISS tracking controller $k_{\mathrm{d}}(x, t) = -(3 + t) x$, the
trajectory $x(t) \equiv 1 \in \mathcal{S}$ satisfies every hypothesis of Proposition 1 yet
$\|k_{\mathrm{cbf}}(x(t), t)\| = 3 + t$, which is unbounded on $[0, \infty)$. -/
theorem errata_tracking_global_sup_unbounded :
    let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ Nat.zero_lt_one
    let α : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ _ ↦ 1
    let ν : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ _ ↦ -1
    let yMin : Fin 1 → ℝ := ![1]
    let yMax : Fin 1 → ℝ := ![2]
    let kd : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun z s ↦ (-(3 + s)) • z
    let yd : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let V : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ ‖p.1‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    HasVectorRelativeDegreeOn scalarTrackingSys y r univ ∧
      (∀ i : Fin 1,
        ecbfGainPoly (r i) (α i) =
          ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j))) ∧
      (∀ i : Fin 1, ∀ j : Fin (r i), ν i j < 0) ∧
      (∀ i : Fin 1, 0 < α i ⟨0, hr i⟩) ∧
      (∀ i : Fin 1, yMin i < yMax i) ∧
      IsCompact (multiECBFSafeSet scalarTrackingSys y r ν yMin yMax) ∧
      ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2) (univ ×ˢ Ici (0 : ℝ)) ∧
      LocallyLipschitzOn (univ ×ˢ Ici (0 : ℝ))
        (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2) ∧
      (∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv k yd t‖ ≤ 0) ∧
      (ContDiff ℝ 1 V ∧ ∀ p, 0 ≤ V p) ∧
      (∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
        1 * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s)) ∧
      (∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
        fderiv ℝ V (z, s) (scalarTrackingSys.vectorField z (kd z s), 1) ≤
          -1 * V (z, s) - (1 / 4) * ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2) ∧
      x₀ ∈ multiECBFSafeSet scalarTrackingSys y r ν yMin yMax ∧
      IsTimeVaryingClosedLoopSol scalarTrackingSys y r hr
        α yMin yMax kd univ x₀ (fun _ ↦ x₀) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖multiECBFFilterTermTV scalarTrackingSys y r hr
          α yMin yMax kd x₀ t‖ = 3 + t) ∧
      ¬ BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
        ‖multiECBFFilterTermTV scalarTrackingSys y r hr
          α yMin yMax kd x₀ s.1‖) := by
  intro y r hr α ν yMin yMax kd yd V x₀
  have hB_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      decouplingMatrix scalarTrackingSys y r z = !![1] := by
    intro z
    ext i j
    fin_cases i; fin_cases j
    change lieDeriv (scalarTrackingSys.controlCol 0)
      (iteratedLieDeriv scalarTrackingSys.f 0 (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)) z = 1
    simp only [iteratedLieDeriv_zero]
    rw [lieDeriv_fin1_coord]
    simp [ControlAffineSystem.controlCol_apply, scalarTrackingSys_g_apply]
  have hrel : HasVectorRelativeDegreeOn scalarTrackingSys y r univ := by
    rw [hasVectorRelativeDegreeOn_iff]
    refine ⟨hr, fun i j hj _ _ _ ↦ ?_, fun z _ ↦ ?_⟩
    · fin_cases i; simp [r] at hj
    · rw [hB_eq, Matrix.det_fin_one]
      simp
  have hpoly : ∀ i : Fin 1,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)) := by
    intro i; fin_cases i
    change Polynomial.X ^ 1 + ∑ j : Fin 1, Polynomial.C (α 0 j) * Polynomial.X ^ j.1 =
      ∏ j : Fin 1, (Polynomial.X - Polynomial.C (ν 0 j))
    simp [α, ν, sub_eq_add_neg, add_comm]
  have hν_neg : ∀ i : Fin 1, ∀ j : Fin (r i), ν i j < 0 := fun i j ↦ by
    fin_cases i; norm_num [ν]
  have hα_pos : ∀ i : Fin 1, 0 < α i ⟨0, hr i⟩ := fun _ ↦ zero_lt_one
  have hy_lt : ∀ i : Fin 1, yMin i < yMax i := fun i ↦ by
    fin_cases i; norm_num [yMin, yMax]
  have hsafe_eq : multiECBFSafeSet scalarTrackingSys y r ν yMin yMax =
      {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Icc (1 : ℝ) 2} := by
    ext z
    rw [mem_multiECBFSafeSet_iff]
    dsimp only [r]
    simp [mem_ecbfSafeSet_iff, ecbfPsi_zero, lowerOutputBarrier_apply,
      upperOutputBarrier_apply, y, yMin, yMax]
  have hx₀_safe : x₀ ∈ multiECBFSafeSet scalarTrackingSys y r ν yMin yMax := by
    rw [hsafe_eq]
    simp [x₀]
  have hS_comp : IsCompact (multiECBFSafeSet scalarTrackingSys y r ν yMin yMax) := by
    rw [hsafe_eq]
    have hmap : {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Icc (1 : ℝ) 2} =
        (fun a : ℝ ↦ WithLp.toLp 2 ![a]) '' Icc (1 : ℝ) 2 := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_image]
      constructor
      · intro hz
        refine ⟨z.ofLp 0, hz, ?_⟩
        ext i; fin_cases i; simp
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
    rw [hmap]
    have hcont_emb : Continuous (fun a : ℝ ↦ WithLp.toLp 2 ![a]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
    exact isCompact_Icc.image hcont_emb
  have hkd_smooth : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2) :=
    ((contDiff_const.add contDiff_snd).neg).smul contDiff_fst
  have hkd_contDiffOn :
      ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2)
        (univ ×ˢ Ici (0 : ℝ)) :=
    hkd_smooth.contDiffOn
  have hkd_lip :
      LocallyLipschitzOn (univ ×ˢ Ici (0 : ℝ))
        (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ kd p.1 p.2) :=
    hkd_smooth.locallyLipschitz.locallyLipschitzOn
  have hyd_bdd : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv k yd t‖ ≤ 0 := by
    intro k t _
    have h0 : yd = 0 := rfl
    rw [h0, iteratedDeriv_const_zero, norm_zero]
  let L0 : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  have hV_eq : V = fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ L0 p ^ 2 := by
    ext p
    simp [V, L0, EuclideanSpace.norm_sq_eq]
  have hV_smooth : ContDiff ℝ 1 V := by
    rw [hV_eq]
    exact (L0.contDiff.pow 2).of_le le_top
  have hV_nonneg : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ, 0 ≤ V p := fun p ↦ sq_nonneg _
  have hV_lower : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      1 * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s) := by
    intro z _ s _
    simp [trackingError_def, y, yd, V]
  have hV_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ s : ℝ,
      fderiv ℝ V (z, s) = (2 * z.ofLp 0) • L0 := by
    intro z s
    have hV_mul : V = fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ L0 p * L0 p := by
      ext p
      rw [hV_eq]
      exact sq (L0 p)
    have hd : HasFDerivAt V (L0 (z, s) • L0 + L0 (z, s) • L0) (z, s) := by
      rw [hV_mul]
      exact L0.hasFDerivAt.mul L0.hasFDerivAt
    have hcoeff : L0 (z, s) • L0 + L0 (z, s) • L0 = (2 * z.ofLp 0) • L0 := by
      rw [← add_smul]
      congr 1
      change z.ofLp 0 + z.ofLp 0 = 2 * z.ofLp 0
      ring
    rw [← hcoeff]
    exact hd.fderiv
  have hV_diss : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (scalarTrackingSys.vectorField z (kd z s), 1) ≤
        -1 * V (z, s) - (1 / 4) * ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2 := by
    intro z _ s hs
    have hfd := hV_fderiv z s
    have hgrad_norm : ‖lyapunovControlGrad scalarTrackingSys V z s‖ ≤ 2 * |z.ofLp 0| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hval : lyapunovControlGrad scalarTrackingSys V z s v =
          2 * z.ofLp 0 * v.ofLp 0 := by
        rw [lyapunovControlGrad_apply, hfd]
        simp [L0, scalarTrackingSys_g_apply, dotProduct]
      have hv_abs : |v.ofLp 0| ≤ ‖v‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    have hnorm_sq : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hgrad_sq : ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2 ≤ 4 * z.ofLp 0 ^ 2 := by
      calc ‖lyapunovControlGrad scalarTrackingSys V z s‖ ^ 2
          ≤ (2 * |z.ofLp 0|) ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
        _ = 4 * z.ofLp 0 ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hlhs : fderiv ℝ V (z, s) (scalarTrackingSys.vectorField z (kd z s), 1) =
        -2 * (3 + s) * z.ofLp 0 ^ 2 := by
      rw [hfd]
      simp [L0, ControlAffineSystem.vectorField_def, scalarTrackingSys_f_apply,
        scalarTrackingSys_g_apply, kd, dotProduct]
      ring
    rw [hlhs]
    dsimp only [V]
    rw [hnorm_sq]
    have hnonneg : 0 ≤ z.ofLp 0 ^ 2 := sq_nonneg _
    nlinarith
  have hfilter_vec : ∀ t : ℝ, 0 ≤ t →
      multiECBFFilterTermTV scalarTrackingSys y r hr
        α yMin yMax kd x₀ t = WithLp.toLp 2 ![3 + t] := by
    intro t ht
    ext i; fin_cases i
    simp only [multiECBFFilterTermTV_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, multiECBFDualLower_def, multiECBFDualUpper_def,
      multiECBFSlackLower_def, multiECBFSlackUpper_def, multiECBFDriftCoeff_def,
      gramDecouplingMatrix_def, decouplingRow_apply, hB_eq, r, α, yMin, yMax, y, kd, x₀,
      id_eq, Matrix.cons_val_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, sub_self,
      mul_zero, Nat.sub_self, iteratedLieDeriv_zero]
    have hL : iteratedLieDeriv scalarTrackingSys.f 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (WithLp.toLp 2 ![1]) = 0 := by
      rw [iteratedLieDeriv_one, lieDeriv_fin1_coord]
      rfl
    have hL0 : lieDeriv (scalarTrackingSys.controlCol 0)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![1]) = 1 := by
      rw [lieDeriv_fin1_coord]
      simp [ControlAffineSystem.controlCol_apply, scalarTrackingSys_g_apply]
    have hinv : (!![(1 : ℝ)]ᵀ * !![(1 : ℝ)])⁻¹ = !![(1 : ℝ)] := by
      have h1 : (!![(1 : ℝ)]ᵀ * !![(1 : ℝ)]) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
      rw [h1, inv_one]
      ext a b; fin_cases a; fin_cases b; simp
    rw [hL, hL0, hinv]
    simp only [Nat.add_one_sub_one, Finset.univ_eq_empty, Fin.isValue, iteratedLieDeriv_succ,
      one_mul, Finset.sum_empty, add_zero, neg_add_rev, mul_one, Matrix.cons_val_fin_one,
      zero_add, neg_neg, neg_zero, zero_sub, neg_sub, Fin.zero_eta, Matrix.cons_mulVec,
      Matrix.cons_dotProduct, dotProduct_of_isEmpty, Matrix.empty_mulVec]
    have h1 : ∀ a : ℝ, 0 ≤ a → max 0 a = a := fun a ha ↦ max_eq_right ha
    have h2 : ∀ a : ℝ, a ≤ 0 → max 0 a = 0 := fun a ha ↦ max_eq_left ha
    rw [h1 _ (by linarith), h2 _ (by linarith)]
    simp only [Matrix.vecHead, decouplingRow_apply, Nat.sub_self, iteratedLieDeriv_zero,
      id_eq, hL0]
    ring
  have hfilter_norm : ∀ t : ℝ, 0 ≤ t →
      ‖multiECBFFilterTermTV scalarTrackingSys y r hr
        α yMin yMax kd x₀ t‖ = 3 + t := by
    intro t ht
    rw [hfilter_vec t ht, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq (by linarith : 0 ≤ 3 + t)]
  have hx_sol : IsTimeVaryingClosedLoopSol scalarTrackingSys y r hr
      α yMin yMax kd univ x₀ (fun _ ↦ x₀) := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hu_zero : multiECBFClosedFormControllerTV scalarTrackingSys y r
        hr α yMin yMax kd x₀ s = 0 := by
      rw [multiECBFClosedFormControllerTV_eq_add, hfilter_vec s hs]
      ext i; fin_cases i
      simp [kd, x₀]
    have hv_zero : scalarTrackingSys.vectorField x₀
        (multiECBFClosedFormControllerTV scalarTrackingSys y r
          hr α yMin yMax kd x₀ s) = 0 := by
      rw [hu_zero]
      ext i; fin_cases i
      simp [ControlAffineSystem.vectorField_def, scalarTrackingSys_f_apply,
        scalarTrackingSys_g_apply]
    rw [hv_zero]
    exact hasDerivWithinAt_const s (Ici (0 : ℝ)) x₀
  refine ⟨hrel, hpoly, hν_neg, hα_pos, hy_lt, hS_comp, hkd_contDiffOn, hkd_lip, hyd_bdd,
    ⟨hV_smooth, hV_nonneg⟩, hV_lower, hV_diss, hx₀_safe, hx_sol, hfilter_norm, ?_⟩
  rintro ⟨B, hB⟩
  let s₀ : ℝ := max 0 (|B| + 1)
  have hs₀_nn : 0 ≤ s₀ := le_max_left 0 _
  have hle := hB ⟨⟨s₀, hs₀_nn⟩, rfl⟩
  dsimp only at hle
  rw [hfilter_norm s₀ hs₀_nn] at hle
  have h1 : |B| + 1 ≤ s₀ := le_max_right 0 _
  have h2 : B ≤ |B| := le_abs_self B
  linarith

/-- **Counterexample Witness 3 (`main.tex:600`)**:
In `main.tex:600`, the desired drone pitch angle is written without negating the first component:
$\theta_{\mathrm{d}} = \mathrm{atan2}(k_{\mathbf{z},1}, k_{\mathbf{z},2})$. At
$k_{\mathbf{z}} = (1, 0) \ne 0$, the unnegated formula yields $\theta_{\mathrm{raw}} = \pi/2$ and
positive-thrust vector $\|k_{\mathbf{z}}\| [-\sin\theta_{\mathrm{raw}},
\cos\theta_{\mathrm{raw}}]^\top = (-1, 0) \ne (1, 0)$, whereas `flatnessDesiredAngle`
($\mathrm{atan2}(-k_{\mathbf{z},1}, k_{\mathbf{z},2}) = -\pi/2$) recovers $(1, 0)$ exactly. -/
theorem errata_flatness_atan2_sign :
    let kz : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θRaw : ℝ := Complex.arg ((kz.ofLp 1 : ℂ) + (kz.ofLp 0 : ℂ) * Complex.I)
    kz ≠ 0 ∧
      ‖kz‖ • droneThrustUnit θRaw ≠ kz ∧
      ‖kz‖ • droneThrustUnit (flatnessDesiredAngle kz) = kz := by
  intro kz θRaw
  have hkz_ne : kz ≠ 0 := by
    intro h0
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
    simp [kz] at h
  have hnorm : ‖kz‖ = 1 := by
    have hsq : ‖kz‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [kz, Fin.sum_univ_two]
    nlinarith [norm_nonneg kz]
  have hθ_eq : θRaw = Real.pi / 2 := by
    change Complex.arg ((0 : ℂ) + (1 : ℂ) * Complex.I) = Real.pi / 2
    simp [Complex.arg_I]
  obtain ⟨hF, hrec⟩ := flatness_exact_acceleration_recovery hkz_ne
  refine ⟨hkz_ne, ?_, by rw [← hF]; exact hrec⟩
  intro heq
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) heq
  simp only [hnorm, one_smul, droneThrustUnit_def, hθ_eq, Real.sin_pi_div_two,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, kz] at h0
  norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_2509_04220
