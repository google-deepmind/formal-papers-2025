module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03347.ClassicalInstances
public import Papers.arxiv_2501_03347.Defs
public import Papers.arxiv_2501_03347.RotundityLEmbedded
public import Papers.arxiv_2501_03347.SmoothnessRotundity

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Counterexamples for Theorem 3.3, Proposition 3.4, and Theorem 3.6 (`arXiv:2501.03347v1`)

This module formalizes concrete counterexamples on genuine carriers under standard Lean axioms
accompanying [`README.md#formalization-notes`](../../README.md#formalization-notes):

1. `exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual`: even on the Fréchet smooth
   reflexive Banach space $X = \mathbb{R}$ and $V = X^*$, there exist a monotone smooth norm
   $\gamma : \mathbb{R}^2 \to \mathbb{R}$ (obtained as the dual norm $\gamma_0^\circ$ of the
   monotone strictly convex norm $\gamma_0(y_0, y_1) = \sqrt{y_0^2 + y_1^2} + 2\max(|y_0|, |y_1|)$),
   a two-point subset $F \subseteq X^*$, and a bijection $e : \mathrm{Fin}\,2 \simeq F$ such that
   $\mathrm{Cent}_{X^*}^\gamma(F)$ is not a singleton.
2. `exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual` and its
   unconditional $c_0(\mathbb{N}, \mathbb{R})$ instantiation
   `exists_norm_closed_convex_not_chebyshev_zeroAtInfty`: in a non-reflexive real Banach space
   $X$, a norm-one bidual functional $\Phi \in S_{X^{**}} \setminus \iota_X(X)$ failing to attain
   its norm on $B_{X^*}$ defines a nonempty, norm-closed (not weak-$*$ closed), convex hyperplane
   $V = \{f \in X^* \mid \Phi(f) = 1\}$ with $\mathrm{dist}(0, V) = 1$ yet $P_V(0) = \emptyset$.
3. `exists_not_normAttainingDuals_coord_of_nonSmooth_c0`: unconditional
   $c_0(\mathbb{N}, \mathbb{R})$ witness showing that Proposition 3.4 fails for non-smooth monotone
   $\gamma$ (using `ZeroAtInftyContinuousMap.evalCLM ℝ 0` and `NormedSpace.dyadicFunctional`).
4. `exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent` and its
   unconditional `VeselyRenormedC0` instantiation
   `exists_proximinal_not_hasRestrictedFCenterProp_scmn_veselyRenormedC0`: when a normed space $X$
   admits a nonempty finite set $F$ and strictly convex monotone norm $\gamma$ with
   $\mathrm{Cent}_X^\gamma(F) = \emptyset$ (as in `VeselyRenormedC0`), $V = X$ is proximinal
   closed convex yet fails $\mathscr{F}_{scmn}$-rcp.

## Source correspondence

- Section 3 (`arXiv:2501.03347v1`, Theorem 3.3, Proposition 3.4, and Theorem 3.6): counterexamples
  motivating the dual-norm, smoothness/nonvanishing-coordinate, and reflexivity hypotheses.
-/

public section

open Bornology Filter Metric Set Topology
open scoped BigOperators ENNReal ZeroAtInfty

namespace Papers.arxiv_2501_03347

section CounterexampleOne

private noncomputable def n2Fn (y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2)

private def nInfFn (y : Fin 2 → ℝ) : ℝ :=
  max |y 0| |y 1|

private noncomputable def gamma0 (y : Fin 2 → ℝ) : ℝ :=
  n2Fn y + 2 * nInfFn y

private lemma n2Fn_nonneg (y : Fin 2 → ℝ) : 0 ≤ n2Fn y :=
  Real.sqrt_nonneg _

private lemma n2Fn_sq (y : Fin 2 → ℝ) : (n2Fn y) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma n2Fn_eq_zero_iff (y : Fin 2 → ℝ) : n2Fn y = 0 ↔ y = 0 := by
  rw [n2Fn, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rintro rfl; simp

private lemma n2Fn_smul (c : ℝ) (y : Fin 2 → ℝ) : n2Fn (c • y) = |c| * n2Fn y := by
  dsimp [n2Fn]
  rw [show (c * y 0) ^ 2 + (c * y 1) ^ 2 = c ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma inner_le_n2Fn_mul (u v : Fin 2 → ℝ) :
    u 0 * v 0 + u 1 * v 1 ≤ n2Fn u * n2Fn v := by
  rcases le_or_gt (u 0 * v 0 + u 1 * v 1) 0 with hle | hgt
  · exact hle.trans (mul_nonneg (n2Fn_nonneg u) (n2Fn_nonneg v))
  · have hsq : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (n2Fn u * n2Fn v) ^ 2 := by
      rw [mul_pow, n2Fn_sq, n2Fn_sq]; nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
    nlinarith [n2Fn_nonneg u, n2Fn_nonneg v, mul_nonneg (n2Fn_nonneg u) (n2Fn_nonneg v)]

private lemma n2Fn_add_le (u v : Fin 2 → ℝ) : n2Fn (u + v) ≤ n2Fn u + n2Fn v := by
  have hsq : (n2Fn (u + v)) ^ 2 ≤ (n2Fn u + n2Fn v) ^ 2 := by
    rw [n2Fn_sq]; simp only [Pi.add_apply]
    have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; have h3 := inner_le_n2Fn_mul u v
    nlinarith
  nlinarith [n2Fn_nonneg (u + v), n2Fn_nonneg u, n2Fn_nonneg v]

private lemma gamma0_isRnNorm : IsRnNorm gamma0 := by
  refine ⟨fun u ↦ ?_, fun c u ↦ ?_, fun u v ↦ ?_⟩
  · constructor
    · intro h0
      have hn : n2Fn u = 0 := by
        have h1 : 0 ≤ nInfFn u := le_max_of_le_left (abs_nonneg _)
        dsimp [gamma0] at h0; linarith [n2Fn_nonneg u]
      exact (n2Fn_eq_zero_iff u).mp hn
    · rintro rfl; simp [gamma0, n2Fn, nInfFn]
  · simp only [gamma0, n2Fn_smul, nInfFn, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg c)]; ring
  · dsimp [gamma0, nInfFn]
    have h2 := n2Fn_add_le u v
    have hinf : max |(u + v) 0| |(u + v) 1| ≤ max |u 0| |u 1| + max |v 0| |v 1| :=
      max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    simp only [Pi.add_apply] at hinf; linarith

private lemma gamma0_isMonotoneNorm : IsMonotoneNorm gamma0 := by
  intro u v hle; dsimp [gamma0, n2Fn, nInfFn]
  have h0 : (u 0) ^ 2 ≤ (v 0) ^ 2 := by
    nlinarith [hle 0, abs_nonneg (u 0), sq_abs (u 0), sq_abs (v 0)]
  have h1 : (u 1) ^ 2 ≤ (v 1) ^ 2 := by
    nlinarith [hle 1, abs_nonneg (u 1), sq_abs (u 1), sq_abs (v 1)]
  exact add_le_add (Real.sqrt_le_sqrt (by linarith))
    (mul_le_mul_of_nonneg_left (max_le_max (hle 0) (hle 1)) (by norm_num))

private instance instIsMonotoneRnNormGamma0 : IsMonotoneRnNorm gamma0 where
  isRnNorm := gamma0_isRnNorm
  isMonotoneNorm := gamma0_isMonotoneNorm

private lemma gamma0_isStrictConvexRnNorm : IsStrictConvexRnNorm gamma0 := by
  intro u v hu hv huv
  have hu0 : u ≠ 0 := fun h ↦ by simp [h, gamma0_isRnNorm.zero] at hu
  have hv0 : v ≠ 0 := fun h ↦ by simp [h, gamma0_isRnNorm.zero] at hv
  have ha : 0 < n2Fn u := lt_of_le_of_ne (n2Fn_nonneg u) (Ne.symm (mt (n2Fn_eq_zero_iff u).mp hu0))
  have hb : 0 < n2Fn v := lt_of_le_of_ne (n2Fn_nonneg v) (Ne.symm (mt (n2Fn_eq_zero_iff v).mp hv0))
  have hn2_lt : n2Fn (u + v) < n2Fn u + n2Fn v := by
    by_contra! hge
    have hsq1 : (n2Fn u + n2Fn v) ^ 2 ≤ (n2Fn (u + v)) ^ 2 := by nlinarith
    rw [n2Fn_sq] at hsq1; simp only [Pi.add_apply] at hsq1
    have hinner_ge : n2Fn u * n2Fn v ≤ u 0 * v 0 + u 1 * v 1 := by
      have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; linarith
    have hinner_eq : u 0 * v 0 + u 1 * v 1 = n2Fn u * n2Fn v :=
      le_antisymm (inner_le_n2Fn_mul u v) hinner_ge
    have hcol : (n2Fn v * u 0 - n2Fn u * v 0) ^ 2 + (n2Fn v * u 1 - n2Fn u * v 1) ^ 2 = 0 := by
      have h1 := n2Fn_sq u; have h2 := n2Fn_sq v; nlinarith
    have hsmul : n2Fn v • u = n2Fn u • v := by
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (n2Fn v * u 0 - n2Fn u * v 0),
        sq_nonneg (n2Fn v * u 1 - n2Fn u * v 1)]
    have hnorm_eq : n2Fn v = n2Fn u := by
      have h := congrArg gamma0 hsmul
      rw [gamma0_isRnNorm.smul, gamma0_isRnNorm.smul, abs_of_pos hb, abs_of_pos ha, hu, hv] at h
      linarith
    rw [hnorm_eq] at hsmul
    exact huv (smul_right_injective (Fin 2 → ℝ) ha.ne' hsmul)
  have hmid_n2 : n2Fn ((2 : ℝ)⁻¹ • (u + v)) < (2 : ℝ)⁻¹ * (n2Fn u + n2Fn v) := by
    rw [n2Fn_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith
  have hmid_inf : nInfFn ((2 : ℝ)⁻¹ • (u + v)) ≤ (2 : ℝ)⁻¹ * (nInfFn u + nInfFn v) := by
    dsimp [nInfFn]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  dsimp [gamma0] at hu hv ⊢; linarith

private lemma exists_dual_attain_gamma0 (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ u : Fin 2 → ℝ, dualRnNorm gamma0 u ≤ 1 ∧ ∑ i : Fin 2, u i * v i = gamma0 v := by
  have hpos : 0 < n2Fn v := lt_of_le_of_ne (n2Fn_nonneg v) (Ne.symm (mt (n2Fn_eq_zero_iff v).mp hv))
  let u1 : Fin 2 → ℝ := fun i ↦ (n2Fn v)⁻¹ * v i
  have hu1_norm : n2Fn u1 = 1 := by
    have heq : u1 = (n2Fn v)⁻¹ • v := rfl
    rw [heq, n2Fn_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hu1_pair : ∑ i : Fin 2, u1 i * v i = n2Fn v := by
    rw [Fin.sum_univ_two]; dsimp [u1]
    have hsq := n2Fn_sq v
    calc (n2Fn v)⁻¹ * v 0 * v 0 + (n2Fn v)⁻¹ * v 1 * v 1
        = (n2Fn v)⁻¹ * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = (n2Fn v)⁻¹ * (n2Fn v) ^ 2 := by rw [hsq]
      _ = n2Fn v := by field_simp [hpos.ne']
  let u2 : Fin 2 → ℝ :=
    if |v 1| ≤ |v 0| then ![if 0 ≤ v 0 then 1 else -1, 0]
    else ![0, if 0 ≤ v 1 then 1 else -1]
  have hu2_abs : |u2 0| + |u2 1| = 1 := by
    dsimp [u2]; split_ifs <;> simp
  have hu2_pair : ∑ i : Fin 2, u2 i * v i = nInfFn v := by
    rw [Fin.sum_univ_two]; dsimp [u2, nInfFn]; split_ifs with h01 h0 h1
    · rw [max_eq_left h01, abs_of_nonneg h0]; simp
    · push Not at h0; rw [max_eq_left h01, abs_of_neg h0]; simp
    · push Not at h01; rw [max_eq_right h01.le, abs_of_nonneg h1]; simp
    · push Not at h01 h1; rw [max_eq_right h01.le, abs_of_neg h1]; simp
  refine ⟨u1 + (2 : ℝ) • u2, ?_, ?_⟩
  · refine csSup_le ⟨0, ⟨0, by simp [gamma0_isRnNorm.zero], by simp⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hp1 : ∑ i : Fin 2, u1 i * w i ≤ n2Fn w := by
      rw [Fin.sum_univ_two]; simpa [hu1_norm] using inner_le_n2Fn_mul u1 w
    have hp2 : ∑ i : Fin 2, u2 i * w i ≤ nInfFn w := by
      rw [Fin.sum_univ_two]; dsimp [nInfFn]
      have h0 : u2 0 * w 0 ≤ |u2 0| * max |w 0| |w 1| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)))
      have h1 : u2 1 * w 1 ≤ |u2 1| * max |w 0| |w 1| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
      calc u2 0 * w 0 + u2 1 * w 1
          ≤ |u2 0| * max |w 0| |w 1| + |u2 1| * max |w 0| |w 1| := add_le_add h0 h1
        _ = (|u2 0| + |u2 1|) * max |w 0| |w 1| := by ring
        _ = max |w 0| |w 1| := by rw [hu2_abs, one_mul]
    have hsplit : ∑ i : Fin 2, (u1 + (2 : ℝ) • u2) i * w i =
        (∑ i : Fin 2, u1 i * w i) + 2 * ∑ i : Fin 2, u2 i * w i := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit]; dsimp [gamma0] at hw; linarith
  · have hsplit : ∑ i : Fin 2, (u1 + (2 : ℝ) • u2) i * v i =
        (∑ i : Fin 2, u1 i * v i) + 2 * ∑ i : Fin 2, u2 i * v i := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, hu1_pair, hu2_pair]; rfl

private lemma tendsto_of_subseq_conv' {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {b : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot; have hstep (m : ℕ) : ∃ n ≥ m, ε ≤ dist (u n) b := hfreq m
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep _).choose_spec.1
  have hφ_ge (k : ℕ) : ε ≤ dist (u (φ k)) b := by cases k <;> exact (hstep _).choose_spec.2
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := h φ hφ_mono; obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_iff_dist_tendsto_zero.mp hψ_lim).eventually (Iio_mem_nhds hε))
  have h1 := hφ_ge (ψ M); have h2 : dist (u (φ (ψ M))) b < ε := hM M le_rfl; linarith

private lemma dualRnNorm_gamma0_isSmooth : IsSmoothRnNorm (dualRnNorm gamma0) := by
  let E := GammaLp 2 (dualRnNorm gamma0) ℝ
  have hE : IsFrechetSmooth E := by
    refine isFrechetSmooth_of_smulian fun x hx ↦ ?_
    have hx_dual : dualRnNorm gamma0 x.toFun = 1 := by
      rw [GammaLp.norm_def] at hx
      have habs : (fun i : Fin 2 ↦ ‖x.toFun i‖) = fun i ↦ |x.toFun i| := by
        ext i; exact Real.norm_eq_abs _
      rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs] at hx
    obtain ⟨z, hz_le, hz_pair⟩ := exists_dualRnNorm_eq (γ := gamma0) x.toFun
    rw [hx_dual] at hz_pair
    have hz_eq : gamma0 z = 1 := by
      refine le_antisymm hz_le ?_
      have h1 := holder_sum_le (γ := gamma0) x.toFun z
      rw [hx_dual, one_mul, hz_pair] at h1
      linarith
    let f : StrongDual ℝ E := LinearMap.mkContinuous
      { toFun := fun w ↦ ∑ i : Fin 2, w.toFun i * z i
        map_add' := fun w₁ w₂ ↦ by
          simp only [Fin.sum_univ_two]
          change (w₁.toFun 0 + w₂.toFun 0) * z 0 + (w₁.toFun 1 + w₂.toFun 1) * z 1 = _
          ring
        map_smul' := fun c w ↦ by
          simp only [Fin.sum_univ_two, RingHom.id_apply]
          change (c * w.toFun 0) * z 0 + (c * w.toFun 1) * z 1 = _
          ring } 1 (fun w ↦ by
        rw [one_mul, Real.norm_eq_abs]
        have h1 : |∑ i : Fin 2, w.toFun i * z i| ≤ ∑ i : Fin 2, |w.toFun i * z i| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ i : Fin 2, |w.toFun i * z i| ≤ dualRnNorm gamma0 w.toFun * gamma0 z :=
          holder_abs_sum_le w.toFun z
        have hw : ‖w‖ = dualRnNorm gamma0 w.toFun := by
          rw [GammaLp.norm_def]
          have habs : (fun i : Fin 2 ↦ ‖w.toFun i‖) = fun i ↦ |w.toFun i| := by
            ext i; exact Real.norm_eq_abs _
          rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
        rw [hz_eq, mul_one, ← hw] at h2; exact h1.trans h2)
    have hfx : f x = 1 := hz_pair
    have hf_norm : ‖f‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (by simpa [hfx, hx] using f.le_opNorm x)
    refine ⟨f, hf_norm, hfx, fun fn hfn_norm hfn_x ↦ ?_⟩
    refine tendsto_of_subseq_conv' fun φ hφ_mono ↦ ?_
    let zn : ℕ → Fin 2 → ℝ := fun n i ↦ fn n (GammaLp.singleCoord (dualRnNorm gamma0) i 1)
    have hfn_eval (n : ℕ) (w : E) : fn n w = ∑ i : Fin 2, w.toFun i * zn n i := by
      have hw : w = ∑ i : Fin 2, w.toFun i • GammaLp.singleCoord (dualRnNorm gamma0) i 1 := by
        calc w = ∑ i : Fin 2, GammaLp.singleCoord (dualRnNorm gamma0) i
                (GammaLp.coordProj (dualRnNorm gamma0) i w) :=
              (GammaLp.sum_singleCoord_coordProj (dualRnNorm gamma0) w).symm
          _ = ∑ i : Fin 2, w.toFun i • GammaLp.singleCoord (dualRnNorm gamma0) i 1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← map_smul]; congr 1; exact (mul_one (w.toFun i)).symm
      conv_lhs => rw [hw, map_sum]
      simp [zn, map_smul, smul_eq_mul]
    have hzn_ball (n : ℕ) : zn n ∈ {y : Fin 2 → ℝ | gamma0 y ≤ 1} := by
      change gamma0 (zn n) ≤ 1
      by_cases hzn0 : zn n = 0
      · simp [hzn0, gamma0_isRnNorm.zero]
      · obtain ⟨u, hu_le, hu_pair⟩ := exists_dual_attain_gamma0 (zn n) hzn0
        rw [← hu_pair, ← hfn_eval n ⟨u⟩]
        have hu_norm : ‖(⟨u⟩ : E)‖ ≤ 1 := by
          rw [GammaLp.norm_def]
          have habs : (fun i : Fin 2 ↦ ‖u i‖) = fun i ↦ |u i| := by
            ext i; exact Real.norm_eq_abs _
          rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs]
        exact ((le_abs_self _).trans ((fn n).le_opNorm _)).trans
          (by rw [hfn_norm n, one_mul]; exact hu_norm)
    obtain ⟨z', hz'_mem, ψ, hψ_mono, hψ_lim⟩ :=
      (IsMonotoneRnNorm.isCompact_unitBall (γ := gamma0)).tendsto_subseq fun k ↦ hzn_ball (φ k)
    have hz'_pair : ∑ i : Fin 2, x.toFun i * z' i = 1 := by
      have hlim1 : Tendsto (fun k ↦ ∑ i : Fin 2, x.toFun i * zn (φ (ψ k)) i) atTop
          (𝓝 (∑ i : Fin 2, x.toFun i * z' i)) := by
        simp only [Fin.sum_univ_two]
        exact (tendsto_const_nhds.mul (((continuous_apply 0).tendsto z').comp hψ_lim)).add
          (tendsto_const_nhds.mul (((continuous_apply 1).tendsto z').comp hψ_lim))
      have hlim2 : Tendsto (fun k ↦ ∑ i : Fin 2, x.toFun i * zn (φ (ψ k)) i) atTop (𝓝 1) := by
        have hsub := hfn_x.comp (hφ_mono.comp hψ_mono).tendsto_atTop
        exact hsub.congr fun k ↦ hfn_eval (φ (ψ k)) x
      exact tendsto_nhds_unique hlim1 hlim2
    have hz'_eq : z' = z := by
      by_contra hne
      have hz'_norm : gamma0 z' = 1 := by
        refine le_antisymm hz'_mem ?_
        have h1 := holder_sum_le (γ := gamma0) x.toFun z'
        rw [hx_dual, one_mul, hz'_pair] at h1
        linarith
      have hmid_lt := gamma0_isStrictConvexRnNorm z' z hz'_norm hz_eq hne
      have hmid_pair : ∑ i : Fin 2, x.toFun i * ((2 : ℝ)⁻¹ • (z' + z)) i = 1 := by
        simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [Fin.sum_univ_two] at hz'_pair hz_pair; linarith
      have h1 := holder_sum_le (γ := gamma0) x.toFun ((2 : ℝ)⁻¹ • (z' + z))
      rw [hx_dual, one_mul, hmid_pair] at h1
      linarith
    subst z'
    refine ⟨ψ, hψ_mono, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hbound (k : ℕ) : ‖fn (φ (ψ k)) - f‖ ≤ gamma0 (zn (φ (ψ k)) - z) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (gamma0_isRnNorm.nonneg _) fun w ↦ ?_
      have hdiff : (fn (φ (ψ k)) - f) w = ∑ i : Fin 2, w.toFun i * (zn (φ (ψ k)) - z) i := by
        simp only [sub_apply, hfn_eval, f, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, Real.norm_eq_abs]
      have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
        (holder_abs_sum_le (γ := gamma0) w.toFun (zn (φ (ψ k)) - z))
      have hw : ‖w‖ = dualRnNorm gamma0 w.toFun := by
        rw [GammaLp.norm_def]
        have habs : (fun i : Fin 2 ↦ ‖w.toFun i‖) = fun i ↦ |w.toFun i| := by
          ext i; exact Real.norm_eq_abs _
        rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
      rwa [← hw, mul_comm] at h1
    have hlim0 : Tendsto (fun k ↦ gamma0 (zn (φ (ψ k)) - z)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ zn (φ (ψ k)) - z) atTop (𝓝 0) := by
        simpa using hψ_lim.sub (tendsto_const_nhds (x := z))
      have hcont := (gamma0_isRnNorm.continuous.tendsto 0).comp hsub
      rwa [gamma0_isRnNorm.zero] at hcont
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
  intro u hu
  let emb : (Fin 2 → ℝ) →L[ℝ] E := LinearMap.mkContinuous
    { toFun := GammaLp.ofFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (dualRnNorm gamma0 (fun _ ↦ 1)) (fun v ↦ by
      rw [GammaLp.norm_def]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc dualRnNorm gamma0 (fun i ↦ |v i|)
          ≤ dualRnNorm gamma0 (‖v‖ • (fun _ : Fin 2 ↦ (1 : ℝ))) :=
            dualRnNorm_isMonotoneNorm _ _ fun i ↦ by
              rw [abs_abs, Pi.smul_apply, smul_eq_mul, mul_one,
                abs_of_nonneg (norm_nonneg v), ← Real.norm_eq_abs]
              exact norm_le_pi_norm v i
        _ = dualRnNorm gamma0 (fun _ ↦ 1) * ‖v‖ := by
            rw [dualRnNorm_isRnNorm.smul, abs_norm, mul_comm])
  have heq : dualRnNorm gamma0 = norm ∘ emb := by
    ext v; dsimp [emb]; rw [GammaLp.norm_def]
    have habs : (fun i : Fin 2 ↦ ‖v i‖) = fun i ↦ |v i| := by ext i; exact Real.norm_eq_abs _
    rw [habs, dualRnNorm_isMonotoneNorm.norm_abs]
  rw [heq]
  have humb : ‖emb u‖ = 1 := by
    dsimp [emb]; rw [GammaLp.norm_def]
    have habs : (fun i : Fin 2 ↦ ‖u i‖) = fun i ↦ |u i| := by ext i; exact Real.norm_eq_abs _
    rwa [habs, dualRnNorm_isMonotoneNorm.norm_abs]
  exact (hE (emb u) humb).comp u emb.differentiableAt

private noncomputable def cConst : ℝ := 2 + Real.sqrt 2

private lemma cConst_pos : 0 < cConst := by
  dsimp [cConst]; positivity

private lemma cConst_inv_eq : cConst⁻¹ = (2 - Real.sqrt 2) / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : cConst * ((2 - Real.sqrt 2) / 2) = 1 := by
    dsimp [cConst]; linear_combination -1 / 2 * hsq
  exact inv_eq_of_mul_eq_one_right hprod

private lemma gamma0_yStar : gamma0 ![cConst⁻¹, cConst⁻¹] = 1 := by
  have hc : 0 < cConst⁻¹ := inv_pos.mpr cConst_pos
  have hsq2 : Real.sqrt (2 * (cConst⁻¹) ^ 2) = Real.sqrt 2 * cConst⁻¹ := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]
  dsimp [gamma0, n2Fn, nInfFn]
  simp only [abs_of_pos hc, max_self]
  rw [show (cConst⁻¹) ^ 2 + (cConst⁻¹) ^ 2 = 2 * (cConst⁻¹) ^ 2 by ring, hsq2]
  have hmul : (Real.sqrt 2 + 2) * cConst⁻¹ = 1 := by
    rw [show Real.sqrt 2 + 2 = cConst by dsimp [cConst]; ring, mul_inv_cancel₀ cConst_pos.ne']
  linarith

private lemma dualRnNorm_gamma0_ge (u : Fin 2 → ℝ) :
    cConst⁻¹ * (u 0 + u 1) ≤ dualRnNorm gamma0 u := by
  have hle := sum_le_dualRnNorm_of_le_one (γ := gamma0) u ![cConst⁻¹, cConst⁻¹] gamma0_yStar.le
  rw [Fin.sum_univ_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

private lemma two_mul_add_le_three_cConst_inv {a0 a1 : ℝ} (ha1 : 0 ≤ a1) (ha10 : a1 ≤ a0)
    (hball : Real.sqrt (a0 ^ 2 + a1 ^ 2) + 2 * a0 ≤ 1) :
    2 * a0 + a1 ≤ 3 * cConst⁻¹ := by
  rcases le_or_gt a0 cConst⁻¹ with hle | hgt
  · linarith
  · have h2a0 : 2 * a0 ≤ 1 := by linarith [Real.sqrt_nonneg (a0 ^ 2 + a1 ^ 2)]
    have hsq_ball : a0 ^ 2 + a1 ^ 2 ≤ (1 - 2 * a0) ^ 2 := by
      have h1 : Real.sqrt (a0 ^ 2 + a1 ^ 2) ≤ 1 - 2 * a0 := by linarith
      have h2 := Real.sq_sqrt (by positivity : 0 ≤ a0 ^ 2 + a1 ^ 2)
      nlinarith [Real.sqrt_nonneg (a0 ^ 2 + a1 ^ 2)]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hquad : 4 * cConst⁻¹ - 2 * cConst⁻¹ ^ 2 - 1 = 0 := by
      rw [cConst_inv_eq]; linear_combination -1 / 2 * hsq2
    have h11 : 11 * cConst⁻¹ < 4 := by
      rw [cConst_inv_eq]; nlinarith [Real.sqrt_nonneg 2]
    have hpos_prod : 0 < (a0 - cConst⁻¹) * (a0 + 4 - 11 * cConst⁻¹) :=
      mul_pos (by linarith) (by linarith)
    have hquad_id : a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) =
        (a0 - cConst⁻¹) * (a0 + 4 - 11 * cConst⁻¹) + (4 * cConst⁻¹ - 2 * cConst⁻¹ ^ 2 - 1) := by
      ring
    have hpoly_pos : 0 < a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) := by
      rw [hquad_id, hquad, add_zero]; exact hpos_prod
    have ha1_sq : a1 ^ 2 ≤ (3 * cConst⁻¹ - 2 * a0) ^ 2 := by
      have hdiff : (3 * cConst⁻¹ - 2 * a0) ^ 2 - (1 - 4 * a0 + 3 * a0 ^ 2) =
          a0 ^ 2 + (4 - 12 * cConst⁻¹) * a0 + (9 * cConst⁻¹ ^ 2 - 1) := by ring
      linarith
    have hrhs_nonneg : 0 ≤ 3 * cConst⁻¹ - 2 * a0 := by
      have h3a0 : 3 * a0 ≤ 1 := by
        have h_a0_le : a0 ≤ Real.sqrt (a0 ^ 2 + a1 ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ a0)]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a1))
        linarith
      have h23 : 2 / 3 ≤ 3 * cConst⁻¹ := by
        rw [cConst_inv_eq]; nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hsq_diff : 0 ≤ (3 * cConst⁻¹ - 2 * a0 - a1) * (3 * cConst⁻¹ - 2 * a0 + a1) := by
      have hid : (3 * cConst⁻¹ - 2 * a0 - a1) * (3 * cConst⁻¹ - 2 * a0 + a1) =
          (3 * cConst⁻¹ - 2 * a0) ^ 2 - a1 ^ 2 := by ring
      linarith
    rcases eq_or_lt_of_le (add_nonneg hrhs_nonneg ha1) with hzero | hpos
    · linarith
    · have hsub_nonneg : 0 ≤ 3 * cConst⁻¹ - 2 * a0 - a1 :=
        nonneg_of_mul_nonneg_left hsq_diff hpos
      linarith

private lemma dualRnNorm_gamma0_eq_of_balanced {u : Fin 2 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (h01 : u 0 ≤ 2 * u 1) (h10 : u 1 ≤ 2 * u 0) :
    dualRnNorm gamma0 u = cConst⁻¹ * (u 0 + u 1) := by
  refine le_antisymm ?_ (dualRnNorm_gamma0_ge u)
  refine csSup_le ⟨0, ⟨0, by simp [gamma0_isRnNorm.zero], by simp⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Fin.sum_univ_two]
  let a0 : ℝ := max |z 0| |z 1|
  let a1 : ℝ := min |z 0| |z 1|
  have ha1 : 0 ≤ a1 := le_min (abs_nonneg _) (abs_nonneg _)
  have ha10 : a1 ≤ a0 := min_le_max
  have hball : Real.sqrt (a0 ^ 2 + a1 ^ 2) + 2 * a0 ≤ 1 := by
    have hsum : a0 ^ 2 + a1 ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      dsimp [a0, a1]; rcases le_total |z 0| |z 1| with h | h
      · rw [max_eq_right h, min_eq_left h, sq_abs, sq_abs]; ring
      · rw [max_eq_left h, min_eq_right h, sq_abs, sq_abs]
    dsimp [gamma0, n2Fn, nInfFn] at hz; rw [hsum]; dsimp [a0]; linarith
  have hbound := two_mul_add_le_three_cConst_inv ha1 ha10 hball
  let M : ℝ := max (u 0) (u 1)
  let m : ℝ := min (u 0) (u 1)
  have hMm : M ≤ 2 * m := by
    dsimp [M, m]; rcases le_total (u 0) (u 1) with h | h
    · rw [max_eq_right h, min_eq_left h]; exact h10
    · rw [max_eq_left h, min_eq_right h]; exact h01
  have hrearrange : u 0 * z 0 + u 1 * z 1 ≤ M * a0 + m * a1 := by
    have habs : u 0 * z 0 + u 1 * z 1 ≤ u 0 * |z 0| + u 1 * |z 1| :=
      add_le_add ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg hu0]))
        ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg hu1]))
    dsimp [M, m, a0, a1]
    rcases le_total (u 0) (u 1) with hu | hu <;> rcases le_total |z 0| |z 1| with hz' | hz'
    · rw [max_eq_right hu, min_eq_left hu, max_eq_right hz', min_eq_left hz']; linarith
    · rw [max_eq_right hu, min_eq_left hu, max_eq_left hz', min_eq_right hz']; nlinarith
    · rw [max_eq_left hu, min_eq_right hu, max_eq_right hz', min_eq_left hz']; nlinarith
    · rw [max_eq_left hu, min_eq_right hu, max_eq_left hz', min_eq_right hz']; linarith
  have hsum_Mm : M + m = u 0 + u 1 := by dsimp [M, m]; exact max_add_min (u 0) (u 1)
  have hcomb : 3 * (M * a0 + m * a1) =
      (2 * m - M) * (a0 + 2 * a1) + (2 * M - m) * (2 * a0 + a1) := by ring
  have hmM : m ≤ M := by dsimp [M, m]; exact min_le_max
  nlinarith

/-- Concrete counterexample showing that Theorem 3.3(b) fails if primal monotone smooth norms
$\gamma$ are used in place of dual norms $\gamma^\circ$: even for the Fréchet smooth reflexive
Banach space $X = \mathbb{R}$ and $V = X^*$, there exist a monotone smooth norm
$\gamma : \mathbb{R}^2 \to \mathbb{R}$, a two-point set $F \in \mathcal{F}(X^*)$, and a bijection
$e : \mathrm{Fin}\,2 \simeq F$ such that $\mathrm{Cent}_{X^*}^\gamma(F)$ contains two distinct
functionals. -/
theorem exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual :
    IsFrechetSmooth ℝ ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      IsClosed (StrongDual.toWeakDual '' (Set.univ : Set (StrongDual ℝ ℝ))) ∧
      Convex ℝ (Set.univ : Set (StrongDual ℝ ℝ)) ∧
      (Set.univ : Set (StrongDual ℝ ℝ)).Nonempty ∧
      ∃ (γ : (Fin 2 → ℝ) → ℝ) (F : Set (StrongDual ℝ ℝ)) (hF : IsBounded F)
        (e : Fin 2 ≃ F),
        IsMonotoneSmoothRnNorm γ ∧
        F ∈ NonemptyFiniteSets (StrongDual ℝ ℝ) ∧
        ¬ (restrictedCent (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF).Subsingleton := by
  classical
  refine ⟨?_, ?_, ?_, convex_univ, Set.univ_nonempty, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine ⟨-ContinuousLinearMap.id ℝ ℝ,
        hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
      filter_upwards [Iio_mem_nhds hneg] with t ht
      simp [Real.norm_eq_abs, abs_of_neg ht, abs_of_neg hneg, sub_eq_add_neg, add_comm]
    · refine ⟨ContinuousLinearMap.id ℝ ℝ,
        hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      simp [Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hpos]
  · intro Φ
    refine ⟨Φ (ContinuousLinearMap.id ℝ ℝ), DFunLike.ext _ _ fun f ↦ ?_⟩
    change f (Φ (ContinuousLinearMap.id ℝ ℝ)) = Φ f
    have hf : f = f 1 • ContinuousLinearMap.id ℝ ℝ := DFunLike.ext _ _ fun t ↦ by
      change f t = f 1 * t
      have ht : t = t • (1 : ℝ) := by simp
      conv_lhs => rw [ht, map_smul, smul_eq_mul, mul_comm]
    conv_rhs => rw [hf, map_smul, smul_eq_mul]
    have harg : Φ (ContinuousLinearMap.id ℝ ℝ) = Φ (ContinuousLinearMap.id ℝ ℝ) • (1 : ℝ) := by simp
    conv_lhs => rw [harg, map_smul, smul_eq_mul, mul_comm]
  · have himg : StrongDual.toWeakDual '' (Set.univ : Set (StrongDual ℝ ℝ)) = Set.univ := by
      ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨WeakDual.toStrongDual w, trivial, rfl⟩⟩
    rw [himg]; exact isClosed_univ
  let γ := dualRnNorm gamma0
  have hγ : IsMonotoneSmoothRnNorm γ :=
    ⟨dualRnNorm_isRnNorm, dualRnNorm_isMonotoneNorm, dualRnNorm_gamma0_isSmooth⟩
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hidR_norm : ‖idR‖ = 1 := ContinuousLinearMap.norm_id
  let f0 : StrongDual ℝ ℝ := 0
  let f1 : StrongDual ℝ ℝ := cConst • idR
  have hf01 : f0 ≠ f1 := by
    intro h; have h1 := DFunLike.congr_fun h 1
    simp [f0, f1, idR] at h1; linarith [cConst_pos]
  let F : Set (StrongDual ℝ ℝ) := {f0, f1}
  have hF_fin : F.Finite := (Set.finite_singleton f1).insert f0
  have hF_bdd : IsBounded F := hF_fin.isBounded
  let e : Fin 2 ≃ F :=
    { toFun := ![⟨f0, Or.inl rfl⟩, ⟨f1, Or.inr rfl⟩]
      invFun := fun f ↦ if f.1 = f0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hf01.symm]
      right_inv := fun ⟨f, hf⟩ ↦ by
        rcases hf with rfl | rfl
        · simp
        · simp [hf01.symm] }
  refine ⟨γ, F, hF_bdd, e, hγ, ⟨⟨f0, Or.inl rfl⟩, hF_fin⟩, ?_⟩
  have hgen (g : StrongDual ℝ ℝ) :
      genRadius (gammaFn γ e) g hF_bdd = γ ![‖g - f0‖, ‖g - f1‖] := by
    rw [genRadius_gammaFn_eq_norm, GammaLp.norm_def]
    congr 1; ext i; fin_cases i <;> simp [e]
  have hrad_ge : 1 ≤ restrictedRad (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF_bdd := by
    refine le_csInf (Set.univ_nonempty.image _) ?_
    rintro _ ⟨g, _, rfl⟩
    dsimp only; rw [hgen]
    have h1 := dualRnNorm_gamma0_ge ![‖g - f0‖, ‖g - f1‖]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have htri : cConst ≤ ‖g - f0‖ + ‖g - f1‖ := by
      have hnorm : ‖f1 - f0‖ = cConst := by
        simp [f0, f1, norm_smul, hidR_norm, abs_of_pos cConst_pos]
      calc cConst = ‖f1 - f0‖ := hnorm.symm
        _ = ‖(g - f0) - (g - f1)‖ := by congr 1; abel
        _ ≤ ‖g - f0‖ + ‖g - f1‖ := norm_sub_le _ _
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr cConst_pos.le)
    rw [inv_mul_cancel₀ cConst_pos.ne'] at hmul
    exact hmul.trans h1
  let g0 : StrongDual ℝ ℝ := ((2 / 5 : ℝ) * cConst) • idR
  let g1 : StrongDual ℝ ℝ := ((3 / 5 : ℝ) * cConst) • idR
  have hg01 : g0 ≠ g1 := by
    intro h; have h1 := DFunLike.congr_fun h 1
    simp [g0, g1, idR] at h1; linarith [cConst_pos]
  have hg0_gen : genRadius (gammaFn γ e) g0 hF_bdd = 1 := by
    rw [hgen]
    have hn0 : ‖g0 - f0‖ = (2 / 5 : ℝ) * cConst := by
      simp [g0, f0, norm_smul, hidR_norm, abs_of_pos cConst_pos]
    have hn1 : ‖g0 - f1‖ = (3 / 5 : ℝ) * cConst := by
      have hsub : g0 - f1 = (-((3 / 5 : ℝ) * cConst)) • idR := by
        dsimp [g0, f1]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, hidR_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 5) cConst_pos)]
    dsimp only [γ]; rw [hn0, hn1]
    have h0 : (0 : ℝ) ≤ ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 := by
      simp; linarith [cConst_pos]
    have h1 : (0 : ℝ) ≤ ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 := by
      simp; linarith [cConst_pos]
    have h01 : ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 ≤
        2 * ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 := by simp; linarith [cConst_pos]
    have h10 : ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 1 ≤
        2 * ![(2 / 5 : ℝ) * cConst, (3 / 5 : ℝ) * cConst] 0 := by simp; linarith [cConst_pos]
    rw [dualRnNorm_gamma0_eq_of_balanced h0 h1 h01 h10]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : (2 / 5 : ℝ) * cConst + (3 / 5 : ℝ) * cConst = cConst := by ring
    rw [hsum, inv_mul_cancel₀ cConst_pos.ne']
  have hg1_gen : genRadius (gammaFn γ e) g1 hF_bdd = 1 := by
    rw [hgen]
    have hn0 : ‖g1 - f0‖ = (3 / 5 : ℝ) * cConst := by
      simp [g1, f0, norm_smul, hidR_norm, abs_of_pos cConst_pos]
    have hn1 : ‖g1 - f1‖ = (2 / 5 : ℝ) * cConst := by
      have hsub : g1 - f1 = (-((2 / 5 : ℝ) * cConst)) • idR := by
        dsimp [g1, f1]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, hidR_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2 / 5) cConst_pos)]
    dsimp only [γ]; rw [hn0, hn1]
    have h0 : (0 : ℝ) ≤ ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 := by
      simp; linarith [cConst_pos]
    have h1 : (0 : ℝ) ≤ ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 := by
      simp; linarith [cConst_pos]
    have h01 : ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 ≤
        2 * ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 := by simp; linarith [cConst_pos]
    have h10 : ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 1 ≤
        2 * ![(3 / 5 : ℝ) * cConst, (2 / 5 : ℝ) * cConst] 0 := by simp; linarith [cConst_pos]
    rw [dualRnNorm_gamma0_eq_of_balanced h0 h1 h01 h10]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : (3 / 5 : ℝ) * cConst + (2 / 5 : ℝ) * cConst = cConst := by ring
    rw [hsum, inv_mul_cancel₀ cConst_pos.ne']
  have hrad_eq : restrictedRad (Set.univ : Set (StrongDual ℝ ℝ)) (gammaFn γ e) hF_bdd = 1 :=
    le_antisymm ((restrictedRad_le_genRadius (gammaFn_mem_familyCm e).1 hF_bdd trivial).trans_eq
      hg0_gen) hrad_ge
  intro hsub
  exact hg01 (hsub ⟨trivial, hg0_gen.trans hrad_eq.symm⟩ ⟨trivial, hg1_gen.trans hrad_eq.symm⟩)

end CounterexampleOne

section CounterexampleTwo

/-- In any non-reflexive real Banach space `X`, if `Φ : StrongDual ℝ (StrongDual ℝ X)` has
`‖Φ‖ = 1` and does not attain its norm on the closed unit ball of `StrongDual ℝ X` (as provided by
James's theorem), then `V = {f : StrongDual ℝ X | Φ f = 1}` is nonempty, norm-closed, and convex
in `StrongDual ℝ X` with `infDist 0 V = 1`, yet `NormedSpace.metricProjSet V 0 = ∅` and
`¬ NormedSpace.IsChebyshev V`. -/
theorem exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (Φ : StrongDual ℝ (StrongDual ℝ X)) (hΦ_norm : ‖Φ‖ = 1)
    (hΦ_not_att : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, |Φ f| < 1) :
    let V : Set (StrongDual ℝ X) := {f : StrongDual ℝ X | Φ f = 1}
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      Metric.infDist (0 : StrongDual ℝ X) V = 1 ∧
      NormedSpace.metricProjSet V (0 : StrongDual ℝ X) = ∅ ∧
      ¬ NormedSpace.IsChebyshev V := by
  intro V
  have hΦ_not_range : Φ ∉ Set.range (NormedSpace.inclusionInDoubleDual ℝ X) := by
    rintro ⟨x, rfl⟩
    have hx_norm : ‖x‖ = 1 := by
      have h1 : ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x
      linarith
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x (by rw [hx_norm]; exact one_ne_zero)
    have hlt : |f x| < 1 := hΦ_not_att f (by simp [hf_norm])
    simp [hfx, hx_norm] at hlt
  have hV_ne : V.Nonempty := by
    have hΦ_ne : Φ ≠ 0 := fun h0 ↦ hrefl fun _ ↦ by
      have : Subsingleton (StrongDual ℝ (StrongDual ℝ X)) := by
        refine ⟨fun a b ↦ ?_⟩
        by_contra _
        have hpos : 0 < ‖Φ‖ := by rw [hΦ_norm]; exact zero_lt_one
        simp [h0] at hpos
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨f₀, hf₀⟩ := ContinuousLinearMap.exists_ne_zero hΦ_ne
    refine ⟨(Φ f₀)⁻¹ • f₀, ?_⟩
    change Φ ((Φ f₀)⁻¹ • f₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]
  have hV_closed : IsClosed V := isClosed_singleton.preimage Φ.continuous
  have hV_conv : Convex ℝ V := fun f hf g hg a b _ _ hab ↦ by
    change Φ (a • f + b • g) = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show Φ f = 1 from hf, show Φ g = 1 from hg]
    linarith
  have hdist_gt (f : StrongDual ℝ X) (hfV : f ∈ V) : 1 < ‖f‖ := by
    have hge : 1 ≤ ‖f‖ := by
      have h1 : (1 : ℝ) ≤ ‖Φ‖ * ‖f‖ :=
        (show (1 : ℝ) = Φ f from hfV.symm) ▸ (le_abs_self (Φ f)).trans (Φ.le_opNorm f)
      rwa [hΦ_norm, one_mul] at h1
    refine lt_of_le_of_ne hge fun h1 ↦ ?_
    have hlt := hΦ_not_att f (by simp [h1.symm])
    rw [show Φ f = 1 from hfV, abs_one] at hlt
    exact lt_irrefl 1 hlt
  have hinf : Metric.infDist (0 : StrongDual ℝ X) V = 1 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : 1 / (1 + ε) < ‖Φ‖ := by
        rw [hΦ_norm, div_lt_one (by linarith)]; linarith
      have hex : ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ 1 / (1 + ε) < ‖Φ f‖ := by
        by_contra! hall
        have hop : ‖Φ‖ ≤ 1 / (1 + ε) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
          rcases eq_or_ne f 0 with rfl | hf
          · simp
          · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
            have hunit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
                inv_mul_cancel₀ hf_pos.ne']
            have h1 := hall (‖f‖⁻¹ • f) hunit
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
              inv_mul_le_iff₀ hf_pos, mul_comm] at h1
            exact h1
        linarith
      obtain ⟨f, hf_norm, hΦf⟩ := hex
      have hΦ_ne : Φ f ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hΦf
        linarith [(show (0 : ℝ) < 1 / (1 + ε) by positivity)]
      let g : StrongDual ℝ X := (Φ f)⁻¹ • f
      have hgV : g ∈ V := by
        change Φ ((Φ f)⁻¹ • f) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hΦ_ne]
      have hg_norm : ‖g‖ ≤ 1 + ε := by
        dsimp [g]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have h_inv : (|Φ f|)⁻¹ ≤ 1 + ε := by
          rw [inv_le_comm₀ (abs_pos.mpr hΦ_ne) (by linarith)]
          simpa [Real.norm_eq_abs] using hΦf.le
        calc (|Φ f|)⁻¹ * ‖f‖ ≤ (1 + ε) * 1 :=
              mul_le_mul h_inv hf_norm (norm_nonneg f) (by linarith)
          _ = 1 + ε := mul_one _
      exact (Metric.infDist_le_dist_of_mem (x := (0 : StrongDual ℝ X)) hgV).trans
        (by rwa [dist_zero_left])
    · rw [Metric.le_infDist hV_ne]
      intro f hfV; rw [dist_zero_left]; exact (hdist_gt f hfV).le
  have hproj_empty : NormedSpace.metricProjSet V (0 : StrongDual ℝ X) = ∅ := by
    ext f; simp only [NormedSpace.mem_metricProjSet_iff, dist_zero_left, hinf, mem_empty_iff_false,
      iff_false, not_and]
    intro hfV hnorm1; exact (hdist_gt f hfV).ne' hnorm1
  refine ⟨hV_ne, hV_closed, hV_conv, hinf, hproj_empty, fun hcheb ↦ ?_⟩
  have hmem := NormedSpace.chebyshevProj_mem_metricProjSet hcheb (0 : StrongDual ℝ X)
  rw [hproj_empty] at hmem
  exact hmem

/-- Unconditional concrete non-reflexive witness to the separation-step obstruction in
Theorem 3.3 `(a) ⇒ (c)` on $X = c_0(\mathbb{N}, \mathbb{R})$: the norm-one bidual functional
$\Phi(f) = \sum_{k=0}^\infty (1 - 2^{-(k+1)}) f(e_k) \in S_{c_0^{**}}$ (under $c_0^* \cong \ell^1$)
does not attain its norm on $B_{c_0^*}$, so $\{f \in c_0^* \mid \Phi(f) = 1\}$ is nonempty,
norm-closed (not $w^*$-closed), and convex at distance $1$ from $0$, yet not Chebyshev. -/
theorem exists_norm_closed_convex_not_chebyshev_zeroAtInfty :
    ∃ (Φ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ))),
      ‖Φ‖ = 1 ∧
      let V : Set (StrongDual ℝ C₀(ℕ, ℝ)) := {f : StrongDual ℝ C₀(ℕ, ℝ) | Φ f = 1}
      V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
        Metric.infDist (0 : StrongDual ℝ C₀(ℕ, ℝ)) V = 1 ∧
        NormedSpace.metricProjSet V (0 : StrongDual ℝ C₀(ℕ, ℝ)) = ∅ ∧
        ¬ NormedSpace.IsChebyshev V := by
  let c : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ)⁻¹ ^ (k + 1)
  have hc_pos (k : ℕ) : 0 < c k := by
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 1 k)
    dsimp [c]; linarith
  have hc_lt (k : ℕ) : c k < 1 := by
    dsimp [c]; linarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) (k + 1)]
  have hsumm (a : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ c k * a k) := by
    refine (lp.hasSum_norm_one a).summable.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc_lt k).le
  have hsumm_abs (a : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ c k * |a k|) :=
    (hsumm a).norm.congr fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k)]
  let ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' k : ℕ, c k * a k
      map_add' := fun a b ↦ by
        simpa [mul_add] using (hsumm a).tsum_add (hsumm b)
      map_smul' := fun r a ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (fun k : ℕ ↦ c k * (r * a k)) = fun k ↦ r * (c k * a k) :=
          funext fun k ↦ mul_left_comm _ _ _
        rw [heq, tsum_mul_left] }
    1 fun a ↦ by
      rw [one_mul]
      calc ‖∑' k : ℕ, c k * a k‖
          ≤ ∑' k : ℕ, ‖c k * a k‖ := norm_tsum_le_tsum_norm (hsumm a).norm
        _ = ∑' k : ℕ, c k * |a k| := by
          congr 1; ext k; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k)]
        _ ≤ ∑' k : ℕ, ‖a k‖ := (hsumm_abs a).tsum_le_tsum
          (fun k ↦ mul_le_of_le_one_left (abs_nonneg _) (hc_lt k).le)
          (lp.hasSum_norm_one a).summable
        _ = ‖a‖ := (lp.hasSum_norm_one a).tsum_eq
  let D := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  let Φ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) :=
    ψ.comp D.symm.toLinearIsometry.toContinuousLinearMap
  have hΦ_le : ‖Φ‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      D.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hΦ_ge : 1 ≤ ‖Φ‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hε))
    let s : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 k (1 : ℝ)
    have hs_norm : ‖s‖ = 1 := by
      rw [← (lp.hasSum_norm_one s).tsum_eq]
      have heq : (fun j : ℕ ↦ ‖s j‖) = fun j ↦ if j = k then (1 : ℝ) else 0 := by
        ext j; dsimp [s]; rw [Pi.single_apply]; split_ifs <;> simp
      rw [heq, tsum_ite_eq]
    have hΦ_eval : Φ (D s) = c k := by
      change ψ (D.symm (D s)) = c k
      rw [D.symm_apply_apply]
      change ∑' j : ℕ, c j * s j = c k
      have heq : (fun j : ℕ ↦ c j * s j) = fun j ↦ if j = k then c k else 0 := by
        ext j; dsimp [s]; rw [Pi.single_apply]; split_ifs with h <;> simp [h]
      rw [heq, tsum_ite_eq]
    have hck_le : c k ≤ ‖Φ‖ := by
      calc c k ≤ |Φ (D s)| := hΦ_eval ▸ le_abs_self _
        _ ≤ ‖Φ‖ * ‖D s‖ := Φ.le_opNorm _
        _ = ‖Φ‖ := by rw [D.norm_map, hs_norm, mul_one]
    dsimp [c] at hck_le
    linarith [hk k le_rfl]
  have hΦ_norm : ‖Φ‖ = 1 := le_antisymm hΦ_le hΦ_ge
  have hΦ_not_att : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ C₀(ℕ, ℝ)) 1, |Φ f| < 1 := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    let a : lp (fun _ : ℕ ↦ ℝ) 1 := D.symm f
    have ha_norm : ‖a‖ ≤ 1 := by simpa [a, D.symm.norm_map] using hf
    by_cases ha0 : a = 0
    · have h0 : Φ f = 0 := by change ψ a = 0; rw [ha0, map_zero]
      rw [h0, abs_zero]; exact zero_lt_one
    · have hex : ∃ k₀ : ℕ, a k₀ ≠ 0 := by
        by_contra! hall; exact ha0 (lp.ext (funext fun k ↦ hall k))
      obtain ⟨k₀, hk₀⟩ := hex
      have hlt : ∑' k : ℕ, c k * |a k| < ∑' k : ℕ, ‖a k‖ :=
        (hsumm_abs a).tsum_lt_tsum
          (fun k ↦ mul_le_of_le_one_left (abs_nonneg _) (hc_lt k).le)
          (mul_lt_of_lt_one_left (abs_pos.mpr hk₀) (hc_lt k₀))
          (lp.hasSum_norm_one a).summable
      have h1 : |Φ f| ≤ ∑' k : ℕ, c k * |a k| := by
        change |ψ a| ≤ _
        change |∑' k : ℕ, c k * a k| ≤ _
        calc |∑' k : ℕ, c k * a k|
            = ‖∑' k : ℕ, c k * a k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖c k * a k‖ := norm_tsum_le_tsum_norm (hsumm a).norm
          _ = ∑' k : ℕ, c k * |a k| := by
            congr 1; ext k; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k)]
      exact h1.trans_lt (hlt.trans_le ((lp.hasSum_norm_one a).tsum_eq.trans_le ha_norm))
  exact ⟨Φ, hΦ_norm, exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual
    C₀(ℕ, ℝ) not_surjective_inclusionInDoubleDual_zeroAtInfty_nat Φ hΦ_norm hΦ_not_att⟩

end CounterexampleTwo

section CounterexampleThree

/-- Counterexample for Theorem 3.6 without reflexivity: if a normed space `X` admits a nonempty
finite set `F`, a strictly convex monotone norm `γ` on `ℝ^N`, and a bijection `e : Fin N ≃ F` such
that `restrictedCent univ (gammaFn γ e) hF = ∅` (as provided in any non-reflexive Banach space by
Veselý 1997, Theorem 2.4), then `V = univ` is nonempty, closed, convex, and proximinal in `X`, yet
`(X, univ, NonemptyFiniteSets X)` does not have $\mathscr{F}_{scmn}$-rcp. -/
theorem exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {N : ℕ} (hN : 0 < N) {γ : (Fin N → ℝ) → ℝ} (hγ : IsMonotoneStrictConvexRnNorm γ)
    (e : Fin N ≃ F) (hempty : restrictedCent (Set.univ : Set X) (gammaFn γ e) hF = ∅) :
    (Set.univ : Set X) ∈ NonemptyClosedConvexSets X ∧
      NormedSpace.IsProximinal (Set.univ : Set X) ∧
      ¬ HasRestrictedFCenterProp (Set.univ : Set X) (NonemptyFiniteSets X) familyScmn := by
  refine ⟨⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩, fun x ↦ ?_, fun hrcp ↦ ?_⟩
  · refine ⟨x, Set.mem_univ x, ?_⟩
    have hinf : Metric.infDist x (Set.univ : Set X) = 0 := by
      rw [Metric.infDist_zero_of_mem (Set.mem_univ x)]
    simp [hinf]
  · have hf_mem : gammaFn γ e ∈ familyScmn F := ⟨N, γ, e, hN, e.surjective, hγ, rfl⟩
    obtain ⟨v, hv⟩ := hrcp F ⟨hF_ne, hF_fin⟩ hF (gammaFn γ e) hf_mem
    rw [hempty] at hv
    exact hv

private noncomputable def euclid3Norm (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)

private lemma euclid3Norm_sq (u : Fin 3 → ℝ) :
    (euclid3Norm u) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma euclid3Norm_isMonotoneStrictConvexRnNorm :
    IsMonotoneStrictConvexRnNorm euclid3Norm := by
  refine ⟨⟨fun u ↦ ?_, fun c u ↦ ?_, fun u v ↦ ?_⟩, fun u v hle ↦ ?_, fun u v hu hv huv ↦ ?_⟩
  · constructor
    · intro h
      have hsq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 0 := by
        have := congrArg (· ^ 2) h; rw [euclid3Norm_sq, zero_pow two_ne_zero] at this; exact this
      have h0 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)])
      have h1 : u 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)])
      have h2 : u 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
      ext i; fin_cases i <;> assumption
    · rintro rfl; simp [euclid3Norm]
  · dsimp [euclid3Norm]
    rw [show (c * u 0) ^ 2 + (c * u 1) ^ 2 + (c * u 2) ^ 2 =
        c ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  · have hcs : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 ≤
        (euclid3Norm u) ^ 2 * (euclid3Norm v) ^ 2 := by
      rw [euclid3Norm_sq, euclid3Norm_sq]
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
        sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have hdot : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ euclid3Norm u * euclid3Norm v := by
      by_cases hnonneg : 0 ≤ u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      · have hu0 : 0 ≤ euclid3Norm u := Real.sqrt_nonneg _
        have hv0 : 0 ≤ euclid3Norm v := Real.sqrt_nonneg _
        refine (Real.sqrt_sq hnonneg).symm.trans_le ((Real.sqrt_le_sqrt hcs).trans_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu0, Real.sqrt_sq hv0]
      · exact (le_of_not_ge hnonneg).trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq_le : (euclid3Norm (u + v)) ^ 2 ≤ (euclid3Norm u + euclid3Norm v) ^ 2 := by
      rw [euclid3Norm_sq]; simp only [Pi.add_apply]
      nlinarith [euclid3Norm_sq u, euclid3Norm_sq v]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))))
  · refine Real.sqrt_le_sqrt (add_le_add (add_le_add ?_ ?_) ?_) <;>
      exact sq_le_sq.mpr (hle _)
  · have hu2 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu; rwa [euclid3Norm_sq, one_pow] at this
    have hv2 : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv; rwa [euclid3Norm_sq, one_pow] at this
    have hdiff_pos : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun heq ↦ huv ?_
      have h0 : u 0 = v 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]))
      have h1 : u 1 = v 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 2 - v 2)]))
      have h2 : u 2 = v 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]))
      ext i; fin_cases i <;> assumption
    have hmid_sq : (euclid3Norm ((2 : ℝ)⁻¹ • (u + v))) ^ 2 < 1 := by
      rw [euclid3Norm_sq]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_lt
      ((Real.sqrt_lt_sqrt (sq_nonneg _) hmid_sq).trans_eq Real.sqrt_one)

/-- Unconditional concrete counterexample for Theorem 3.6 without reflexivity on
$X = \mathrm{VeselyRenormedC0}$: `V = univ` is nonempty, closed, convex, and proximinal in `X`,
yet `(X, univ, NonemptyFiniteSets X)` fails $\mathscr{F}_{scmn}$-rcp (using the strictly convex
monotone Euclidean norm on `ℝ^3` and `veselyThreePointSet`). -/
theorem exists_proximinal_not_hasRestrictedFCenterProp_scmn_veselyRenormedC0 :
    (Set.univ : Set VeselyRenormedC0) ∈ NonemptyClosedConvexSets VeselyRenormedC0 ∧
      NormedSpace.IsProximinal (Set.univ : Set VeselyRenormedC0) ∧
      ¬ HasRestrictedFCenterProp (Set.univ : Set VeselyRenormedC0)
        (NonemptyFiniteSets VeselyRenormedC0) familyScmn := by
  classical
  let veselyThreePointEquiv : Fin 3 ≃ veselyThreePointSet :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨veselyPt0, mem_veselyThreePointSet_iff.mpr (Or.inl rfl)⟩
        | 1 => ⟨veselyPt1, mem_veselyThreePointSet_iff.mpr (Or.inr (Or.inl rfl))⟩
        | 2 => ⟨veselyPt2, mem_veselyThreePointSet_iff.mpr (Or.inr (Or.inr rfl))⟩
      invFun := fun p ↦
        if p.1 = veselyPt0 then 0 else if p.1 = veselyPt1 then 1 else 2
      left_inv := fun i ↦ by
        obtain ⟨h01, h02, h12⟩ := veselyPt_pairwise_ne
        fin_cases i
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm]
      right_inv := fun p ↦ by
        obtain ⟨h01, h02, h12⟩ := veselyPt_pairwise_ne
        rcases p with ⟨x, hx⟩
        rw [mem_veselyThreePointSet_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm] }
  have hempty : restrictedCent (Set.univ : Set VeselyRenormedC0)
      (gammaFn euclid3Norm veselyThreePointEquiv) finite_veselyThreePointSet.isBounded = ∅ := by
    have hgt_sqrt3 (v : VeselyRenormedC0) :
        Real.sqrt 3 < genRadius (gammaFn euclid3Norm veselyThreePointEquiv) v
          finite_veselyThreePointSet.isBounded := by
      change Real.sqrt 3 < euclid3Norm (fun i : Fin 3 ↦ ‖v - (veselyThreePointEquiv i : _)‖)
      have hsum : 3 < ‖v - veselyPt0‖ + ‖v - veselyPt1‖ + ‖v - veselyPt2‖ :=
        three_lt_sum_veselyPt v
      have hcs : (‖v - veselyPt0‖ + ‖v - veselyPt1‖ + ‖v - veselyPt2‖) ^ 2 ≤
          3 * (‖v - veselyPt0‖ ^ 2 + ‖v - veselyPt1‖ ^ 2 + ‖v - veselyPt2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v - veselyPt0‖ - ‖v - veselyPt1‖),
          sq_nonneg (‖v - veselyPt1‖ - ‖v - veselyPt2‖),
          sq_nonneg (‖v - veselyPt2‖ - ‖v - veselyPt0‖)]
      have h9 : (9 : ℝ) < (‖v - veselyPt0‖ + ‖v - veselyPt1‖ + ‖v - veselyPt2‖) ^ 2 := by
        nlinarith
      exact Real.sqrt_lt_sqrt (by norm_num) (by
        change 3 < ‖v - veselyPt0‖ ^ 2 + ‖v - veselyPt1‖ ^ 2 + ‖v - veselyPt2‖ ^ 2
        linarith)
    have hrad_le : restrictedRad (Set.univ : Set VeselyRenormedC0)
        (gammaFn euclid3Norm veselyThreePointEquiv) finite_veselyThreePointSet.isBounded ≤
        Real.sqrt 3 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hε : 0 < δ / 2 := by positivity
      obtain ⟨v, hv0, hv1, hv2⟩ := exists_veselyThreePointSet_dist_lt hε
      have hrad_v : restrictedRad (Set.univ : Set VeselyRenormedC0)
          (gammaFn euclid3Norm veselyThreePointEquiv) finite_veselyThreePointSet.isBounded ≤
          genRadius (gammaFn euclid3Norm veselyThreePointEquiv) v
            finite_veselyThreePointSet.isBounded :=
        restrictedRad_le_genRadius (fun _ ↦ Real.sqrt_nonneg _)
          finite_veselyThreePointSet.isBounded (Set.mem_univ v)
      have hgen_le : genRadius (gammaFn euclid3Norm veselyThreePointEquiv) v
          finite_veselyThreePointSet.isBounded ≤ Real.sqrt 3 * (1 + δ / 2) := by
        change euclid3Norm (fun i : Fin 3 ↦ ‖v - (veselyThreePointEquiv i : _)‖) ≤
          Real.sqrt 3 * (1 + δ / 2)
        have hsq_le : ‖v - veselyPt0‖ ^ 2 + ‖v - veselyPt1‖ ^ 2 + ‖v - veselyPt2‖ ^ 2 ≤
            3 * (1 + δ / 2) ^ 2 := by
          have h0_le : ‖v - veselyPt0‖ ^ 2 ≤ (1 + δ / 2) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hv0.le)
          have h1_le : ‖v - veselyPt1‖ ^ 2 ≤ (1 + δ / 2) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hv1.le)
          have h2_le : ‖v - veselyPt2‖ ^ 2 ≤ (1 + δ / 2) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hv2.le)
          linarith
        dsimp [euclid3Norm]
        calc Real.sqrt (‖v - veselyPt0‖ ^ 2 + ‖v - veselyPt1‖ ^ 2 + ‖v - veselyPt2‖ ^ 2)
            ≤ Real.sqrt (3 * (1 + δ / 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = Real.sqrt 3 * (1 + δ / 2) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hsqrt3_lt2 : Real.sqrt 3 < 2 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hsqrt3_lt2.le (by positivity : 0 ≤ δ / 2)]
    ext v
    simp only [mem_restrictedCent_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
    intro heq
    linarith [hgt_sqrt3 v]
  exact exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent
    nonempty_veselyThreePointSet finite_veselyThreePointSet finite_veselyThreePointSet.isBounded
    (by decide : 0 < 3) euclid3Norm_isMonotoneStrictConvexRnNorm veselyThreePointEquiv hempty

end CounterexampleThree

section CounterexampleFour

/-- Unconditional concrete counterexample to the literal Proposition 3.4 on $X = c_0(\mathbb{N})$
using `ZeroAtInftyContinuousMap.evalCLM ℝ 0 ∈ NA(c₀)` and `NormedSpace.dyadicFunctional`. -/
theorem exists_not_normAttainingDuals_coord_of_nonSmooth_c0 :
    ∃ (γ : (Fin 2 → ℝ) → ℝ) (_ : IsMonotoneRnNorm γ)
      (f : GammaLp 2 (dualRnNorm γ) (StrongDual ℝ C₀(ℕ, ℝ))),
      GammaLp.gammaDualPair γ f ∈ normAttainingDuals (X := GammaLp 2 γ C₀(ℕ, ℝ)) ∧
      f.toFun 1 ≠ 0 ∧ ‖f.toFun 1‖⁻¹ • f.toFun 1 ∉ normAttainingDuals (X := C₀(ℕ, ℝ)) := by
  let f₀ : StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.evalCLM ℝ (0 : ℕ)
  let e₀ : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun n ↦ ?_) ?_
    · dsimp [e₀]; rw [ZeroAtInftyContinuousMap.single_apply]; split_ifs <;> simp
    · calc (1 : ℝ) = |e₀ 0| := by simp [e₀, ZeroAtInftyContinuousMap.single_apply]
        _ ≤ ‖e₀‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm e₀ 0
  have hf₀_norm : ‖f₀‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]
      simpa [f₀, ZeroAtInftyContinuousMap.evalCLM_apply] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm u 0)
    (by
      calc (1 : ℝ) = |f₀ e₀| := by
            simp [f₀, e₀, ZeroAtInftyContinuousMap.evalCLM_apply,
              ZeroAtInftyContinuousMap.single_apply]
        _ = ‖f₀ e₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f₀‖ * ‖e₀‖ := f₀.le_opNorm e₀
        _ = ‖f₀‖ := by rw [he₀_norm, mul_one])
  have hf₀_att : f₀ ∈ normAttainingDuals (X := C₀(ℕ, ℝ)) :=
    mem_normAttainingDuals_iff.mpr ⟨hf₀_norm, e₀, he₀_norm, by
      simp [f₀, e₀, ZeroAtInftyContinuousMap.evalCLM_apply,
        ZeroAtInftyContinuousMap.single_apply]⟩
  have hf₁_not : NormedSpace.dyadicFunctional ∉ normAttainingDuals (X := C₀(ℕ, ℝ)) := by
    rw [mem_normAttainingDuals_iff]; rintro ⟨_, u, hu, hfu⟩
    have hlt := NormedSpace.abs_dyadicFunctional_lt_one hu.le
    rw [hfu, abs_one] at hlt; exact lt_irrefl 1 hlt
  exact not_normAttainingDuals_coord_of_nonSmooth hf₀_att NormedSpace.norm_dyadicFunctional hf₁_not

end CounterexampleFour

end Papers.arxiv_2501_03347
