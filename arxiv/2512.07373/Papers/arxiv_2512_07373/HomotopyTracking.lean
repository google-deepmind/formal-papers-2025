module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.HomotopyTrackingBase

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Parameter Homotopy and Single-Path Tracking (Theorem 4.6)

Formalization of Theorem 4.6 (`main.tex:2136-2143`) from Feliu,
Ferrer, and Telek (`arXiv:2512.07373v3`, `main.tex`), proved
completely under standard Lean axioms.

## Main declarations

- `existsUnique_smooth_homotopy_path_signomial`: **Theorem 4.6** (weighted signomial form),
  existence and uniqueness of a smooth ($C^\infty$) nonsingular homotopy path
  $\gamma \colon [0, 1] \to \mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ with $\gamma(0) =
  (1, \mathbbm{1})$, $\gamma(s) \to \gamma(1) = (t_*, x_*)$ as $s \to 1^-$, and $S = \{t_*\}$.
- `thm_tracking_1_path_signomial`: **Theorem 4.6** (signomial form with interior
  hypothesis).
- `thm_tracking_1_path_of_weights`, `thm_tracking_1_path`: **Theorem 4.6** (integer-exponent
  specializations for Laurent polynomials).

## Source correspondence

Source: E. Feliu, J. Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Theorem 4.6 (`main.tex:2136-2143`):
  `existsUnique_smooth_homotopy_path_signomial`, `thm_tracking_1_path_signomial`,
  `thm_tracking_1_path_of_weights`, `thm_tracking_1_path`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix ContDiff

namespace Papers.arxiv_2512_07373

/-! ### 1. Smoothness, implicit function nondegeneracy, and Theorem 4.6 -/

section HomotopyTracking

private lemma paramHomotopy_contDiffAt {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    {s₀ : ℝ} {y₀ : Fin (n + 1) → ℝ} (hy_pos : 0 < y₀ 0)
    (hy_tail : Fin.tail y₀ ∈ Signomial.posOrthant n) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ paramHomotopy Apos Aneg c c_hat h p.1 p.2)
      (s₀, y₀) := by
  let tailL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let tailProj : (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    tailL.comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))
  let U : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    {p | 0 < p.2 0} ∩ tailProj ⁻¹' Signomial.posOrthant n
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)).inter
      ((Signomial.isOpen_posOrthant n).preimage tailProj.continuous)
  have hy₀U : (s₀, y₀) ∈ U := ⟨hy_pos, hy_tail⟩
  have hmon_cd (a : ↑(Apos ∪ Aneg)) :
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        Signomial.monomialRpow a.1 (Fin.tail p.2)) U :=
    ((Signomial.contDiffOn_monomialRpow a.1 (k := ∞)).comp_continuousLinearMap tailProj).mono
      Set.inter_subset_right
  have hcoeff_cd (a : ↑(Apos ∪ Aneg)) :
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        p.1 * c a + (1 - p.1) * c_hat a) U :=
    ((contDiff_fst.mul contDiff_const).add
      ((contDiff_const.sub contDiff_fst).mul contDiff_const)).contDiffOn
  have hrpow_cd (a : ↑(Apos ∪ Aneg)) :
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ (p.2 0) ^ (h a)) U :=
    (((ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).contDiffOn).rpow_const_of_ne fun p hp ↦ hp.1.ne'
  have hcd_on : ContDiffOn ℝ ∞
      (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ paramHomotopy Apos Aneg c c_hat h p.1 p.2) U := by
    refine contDiffOn_pi' fun k ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · have heq : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          paramHomotopy Apos Aneg c c_hat h p.1 p.2 0) =
          fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ∑ a : ↑(Apos ∪ Aneg),
            signVec Apos Aneg a * (p.1 * c a + (1 - p.1) * c_hat a) *
              ((p.2 0) ^ (h a) * Signomial.monomialRpow a.1 (Fin.tail p.2)) := by
        ext p
        simp only [paramHomotopy_def, viroCritMapSignomial_def, critSystem_zero,
          signomialOfNonsigned_def, evalSignomial_finset_sum, evalSignomial_single,
          viroCoeff_apply, homotopyCoeff_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [heq]
      refine ContDiffOn.sum fun a _ ↦ ?_
      exact (contDiffOn_const.mul (hcoeff_cd a)).mul ((hrpow_cd a).mul (hmon_cd a))
    · have heq : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          paramHomotopy Apos Aneg c c_hat h p.1 p.2 i.succ) =
          fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ∑ a : ↑(Apos ∪ Aneg),
            (signVec Apos Aneg a * a.1 i) * (p.1 * c a + (1 - p.1) * c_hat a) *
              ((p.2 0) ^ (h a) * Signomial.monomialRpow a.1 (Fin.tail p.2)) := by
        ext p
        simp only [paramHomotopy_def, viroCritMapSignomial_def, critSystem_succ,
          signomialOfNonsigned_def, toricGrad_finset_sum, toricGrad_single,
          viroCoeff_apply, homotopyCoeff_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [heq]
      refine ContDiffOn.sum fun a _ ↦ ?_
      exact (contDiffOn_const.mul (hcoeff_cd a)).mul ((hrpow_cd a).mul (hmon_cd a))
  exact hcd_on.contDiffAt (hU_open.mem_nhds hy₀U)

private lemma isInvertible_fderiv_inr_of_det_jacobian_ne_zero {n : ℕ}
    {Φ : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {s₀ : ℝ} {y₀ : Fin (n + 1) → ℝ}
    (hcd : ContDiffAt ℝ ∞ Φ (s₀, y₀))
    (hdet : (jacobianMatrix (fun y ↦ Φ (s₀, y)) y₀).det ≠ 0) :
    (fderiv ℝ Φ (s₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ)).IsInvertible := by
  let L := fderiv ℝ Φ (s₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ)
  have hdiffΦ : DifferentiableAt ℝ Φ (s₀, y₀) := hcd.differentiableAt (by simp)
  have hinr : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ (s₀, y))
      (ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ)) y₀ := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
    refine h.congr_fderiv ?_
    ext v <;> simp
  have hLy : fderiv ℝ (fun y ↦ Φ (s₀, y)) y₀ = L :=
    (hdiffΦ.hasFDerivAt.comp y₀ hinr).fderiv
  have hdiff_y : DifferentiableAt ℝ (fun y ↦ Φ (s₀, y)) y₀ :=
    hdiffΦ.comp y₀ hinr.differentiableAt
  let J := jacobianMatrix (fun y ↦ Φ (s₀, y)) y₀
  have hL_eq : L = LinearMap.toContinuousLinearMap J.mulVecLin := by
    ext v i
    have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hL_col (j : Fin (n + 1)) : L (Pi.single j 1) i = J i j := by
      have hfdi : fderiv ℝ (fun y ↦ Φ (s₀, y) i) y₀ =
          (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) ∘L
            fderiv ℝ (fun y ↦ Φ (s₀, y)) y₀ :=
        ((ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y₀
          hdiff_y.hasFDerivAt).fderiv
      dsimp only [J]
      rw [jacobianMatrix_apply, hfdi, hLy]
      rfl
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL_col]
    change ∑ j : Fin (n + 1), v j * J i j = (J *ᵥ v) i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  let Linv : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap J⁻¹.mulVecLin
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := Linv) ?_ ?_
  · ext v
    change L (Linv v) _ = _
    rw [hL_eq, ContinuousLinearMap.id_apply]
    change (J *ᵥ (J⁻¹ *ᵥ v)) _ = v _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hunit, Matrix.one_mulVec]
  · ext v
    change Linv (L v) _ = _
    rw [hL_eq, ContinuousLinearMap.id_apply]
    change (J⁻¹ *ᵥ (J *ᵥ v)) _ = v _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hunit, Matrix.one_mulVec]

/-- **Theorem 4.6 (parameter homotopy single-path tracking, weighted signomial form)**
(`main.tex:2136-2143`): for full-dimensional nonseparable
$(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathcal{A}_- \neq \varnothing$ and
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, any $b_1 \in
\mathcal{A}_-$, any positive convex weights $\lambda$ for $b_1$ in $\mathcal{A}_+$, positive
coefficients $c \in \mathbb{R}^{\mathcal{A}}_{>0}$, and real lifting height $h \colon \mathcal{A}
\to \mathbb{R}$ lifting $\mathcal{A}_-$, there exists a unique path $\gamma \colon \mathbb{R} \to
\mathbb{R} \times \mathbb{R}^n$ on $[0, 1]$ satisfying:
1. $\gamma(s) \in \mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ and $H(s, \gamma(s)) = 0$ with
   nonsingular Jacobian for all $s \in [0, 1]$,
2. $\gamma(0) = (1, \mathbbm{1})$,
3. $\gamma$ is $C^\infty$ on $[0, 1]$ and converges to $\gamma(1) = (t_*, x_*)$ as
   $s \to 1^-$,
4. `interiorCritParamSet Apos Aneg c h = {t_*}`,
proved under standard Lean axioms. -/
theorem existsUnique_smooth_homotopy_path_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    (b₁ : ↥Aneg) {lam : ↥Apos → ℝ} (hlam_pos : ∀ a : ↥Apos, 0 < lam a)
    (hlam_sum : ∑ a : ↥Apos, lam a = 1) (hlam_comb : ∑ a : ↥Apos, lam a • a.1 = b₁.1)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    let c_hat := startingCoeff Apos Aneg b₁ lam
    ∃ γ : ℝ → ℝ × (Fin n → ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant n ∧
        paramHomotopy Apos Aneg c c_hat h s (Fin.cons (γ s).1 (γ s).2) = 0 ∧
        (∀ y : ℝ × (Fin n → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant n →
          paramHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
        (jacobianMatrix (paramHomotopy Apos Aneg c c_hat h s)
          (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
      γ 0 = (1, 1) ∧
      ContDiffOn ℝ ∞
        (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin (n + 1) → ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (γ 1)) ∧
      interiorCritParamSet Apos Aneg c h = {(γ 1).1} := by
  classical
  intro c_hat
  have hdisj : Disjoint Apos Aneg := (isNonseparable_iff.mp hns).1
  have hb₁_not : b₁.1 ∉ Apos := Finset.disjoint_right.mp hdisj b₁.2
  have hb₁_int : b₁.1 ∈ intrinsicInterior ℝ (supportHull Apos) := hrelint b₁.2
  have hb₁_relint : (({b₁.1} : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull Apos) := by
    simpa using hb₁_int
  have hdisj_sub : Disjoint Apos ({b₁.1} : Finset (Fin n → ℝ)) :=
    Finset.disjoint_singleton_right.mpr hb₁_not
  have hns_sub : IsNonseparable Apos ({b₁.1} : Finset (Fin n → ℝ)) :=
    isNonseparable_of_singleton_mem_intrinsicInterior hb₁_not hb₁_int
  have hfull_sub : IsFullDim (Apos ∪ ({b₁.1} : Finset (Fin n → ℝ))) := by
    have hf1 := hfull
    rw [isFullDim_iff, supportDim_union_eq_left (hrelint.trans intrinsicInterior_subset)] at hf1
    rw [isFullDim_iff, supportDim_union_eq_left
      (by simpa using (intrinsicInterior_subset hb₁_int : b₁.1 ∈ supportHull Apos))]
    exact hf1
  let c_sub : ↑(Apos ∪ ({b₁.1} : Finset (Fin n → ℝ))) → ℝ := fun a ↦
    if ha : a.1 ∈ Apos then lam ⟨a.1, ha⟩ else 1
  have hc_sub : c_sub ∈ posCoeffOrthant ↑(Apos ∪ ({b₁.1} : Finset (Fin n → ℝ))) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by
      dsimp [c_sub]; split_ifs with ha
      · exact hlam_pos ⟨a.1, ha⟩
      · exact zero_lt_one
  let h_sub : ↑(Apos ∪ ({b₁.1} : Finset (Fin n → ℝ))) → ℝ := fun a ↦
    if ha : a.1 ∈ Apos then 0 else h ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩
  have hh_sub : IsLiftingHeight
      {a : ↑(Apos ∪ ({b₁.1} : Finset (Fin n → ℝ))) | a.1 ∈ ({b₁.1} : Finset (Fin n → ℝ))}
      h_sub := by
    rw [isLiftingHeight_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have ha1 : a.1 = b₁.1 := Finset.mem_singleton.mp ha
      have ha_not : a.1 ∉ Apos := by rw [ha1]; exact hb₁_not
      dsimp [h_sub]; simp only [ha_not]
      exact (isLiftingHeight_iff.mp hh).1 ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ b₁.2
    · have ha_pos : a.1 ∈ Apos := by
        rcases Finset.mem_union.mp a.2 with h1 | h2
        · exact h1
        · exact absurd h2 ha
      dsimp [h_sub]; simp [ha_pos]
  have h0_eq : ∀ tx : Fin (n + 1) → ℝ,
      paramHomotopy Apos Aneg c c_hat h 0 tx =
        viroCritMapSignomial Apos ({b₁.1} : Finset (Fin n → ℝ)) c_sub h_sub tx := by
    intro tx
    have hcoeff_eq : ∀ _a : ↑(Apos ∪ Aneg),
        signomialOfNonsigned Apos Aneg (viroCoeff c_hat h (tx 0)) =
          signomialOfNonsigned Apos ({b₁.1} : Finset (Fin n → ℝ))
            (viroCoeff c_sub h_sub (tx 0)) := by
      intro _
      ext u
      by_cases huA : u ∈ Apos
      · have hu1 : u ∈ Apos ∪ Aneg := Finset.mem_union_left _ huA
        have hu2 : u ∈ Apos ∪ ({b₁.1} : Finset (Fin n → ℝ)) := Finset.mem_union_left _ huA
        have hu_notB : u ∉ Aneg := Finset.disjoint_left.mp hdisj huA
        have hh1 : h ⟨u, hu1⟩ = 0 := (isLiftingHeight_iff.mp hh).2 _ hu_notB
        have hh2 : h_sub ⟨u, hu2⟩ = 0 := by dsimp [h_sub]; simp [huA]
        rw [signomialOfNonsigned_apply_of_mem_left _ huA,
          signomialOfNonsigned_apply_of_mem_left _ huA, viroCoeff_apply, viroCoeff_apply,
          hh1, hh2, Real.rpow_zero, mul_one, mul_one]
        dsimp [c_hat, c_sub]
        rw [startingCoeff_apply_left b₁ lam ⟨u, huA⟩]
        simp [huA]
      · by_cases hub : u = b₁.1
        · subst hub
          rw [signomialOfNonsigned_apply_of_mem_right hdisj _ b₁.2,
            signomialOfNonsigned_apply_of_mem_right hdisj_sub _ (Finset.mem_singleton_self _),
            viroCoeff_apply, viroCoeff_apply]
          have hc1 : c_hat ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ = 1 :=
            startingCoeff_apply_self hdisj b₁ lam
          have hc2 : c_sub ⟨b₁.1, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ = 1 := by
            dsimp [c_sub]; simp [hb₁_not]
          have hh2 : h_sub ⟨b₁.1, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ =
              h ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ := by
            dsimp [h_sub]; simp [hb₁_not]
          rw [hc1, hc2, hh2]
        · have hu2 : u ∉ Apos ∪ ({b₁.1} : Finset (Fin n → ℝ)) := by
            simp [huA, hub]
          rw [signomialOfNonsigned_apply_of_notMem _ hu2]
          by_cases huB : u ∈ Aneg
          · rw [signomialOfNonsigned_apply_of_mem_right hdisj _ huB, viroCoeff_apply]
            have hc0 : c_hat ⟨u, Finset.mem_union_right _ huB⟩ = 0 :=
              startingCoeff_apply_right_ne hdisj b₁ lam (b := ⟨u, huB⟩) hub
            rw [hc0, zero_mul, neg_zero]
          · rw [signomialOfNonsigned_apply_of_notMem _ (Finset.notMem_union.mpr ⟨huA, huB⟩)]
    have ha0 : (Apos ∪ Aneg).Nonempty := Finset.Nonempty.mono Finset.subset_union_left
      hns.apos_nonempty
    obtain ⟨u₀, hu₀⟩ := ha0
    have hsig := hcoeff_eq ⟨u₀, hu₀⟩
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [paramHomotopy_def, viroCritMapSignomial_def, critSystem_zero,
        homotopyCoeff_zero, hsig]
    · simp only [paramHomotopy_def, viroCritMapSignomial_def, critSystem_succ,
        homotopyCoeff_zero, hsig]
  have h0_one_sol : paramHomotopy Apos Aneg c c_hat h 0 (Fin.cons 1 1) = 0 := by
    rw [h0_eq]
    ext k
    have hcrit1 := (startingCoeff_solves_eq_starting_system hdisj b₁ hlam_sum hlam_comb).2
    have hsig : signomialOfNonsigned Apos ({b₁.1} : Finset (Fin n → ℝ))
        (viroCoeff c_sub h_sub 1) = signomialOfNonsigned Apos Aneg c_hat := by
      ext u
      by_cases huA : u ∈ Apos
      · rw [signomialOfNonsigned_apply_of_mem_left _ huA,
          signomialOfNonsigned_apply_of_mem_left _ huA, viroCoeff_one]
        dsimp [c_hat, c_sub]
        rw [startingCoeff_apply_left b₁ lam ⟨u, huA⟩]
        simp [huA]
      · by_cases hub : u = b₁.1
        · subst hub
          rw [signomialOfNonsigned_apply_of_mem_right hdisj_sub _ (Finset.mem_singleton_self _),
            signomialOfNonsigned_apply_of_mem_right hdisj _ b₁.2, viroCoeff_one]
          dsimp [c_hat, c_sub]
          rw [startingCoeff_apply_self hdisj b₁ lam]
          simp [hb₁_not]
        · rw [signomialOfNonsigned_apply_of_notMem _ (by simp [huA, hub])]
          by_cases huB : u ∈ Aneg
          · rw [signomialOfNonsigned_apply_of_mem_right hdisj _ huB]
            dsimp [c_hat]
            rw [startingCoeff_apply_right_ne hdisj b₁ lam (b := ⟨u, huB⟩) hub, neg_zero]
          · rw [signomialOfNonsigned_apply_of_notMem _ (Finset.notMem_union.mpr ⟨huA, huB⟩)]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [viroCritMapSignomial_def, critSystem_zero, Fin.cons_zero, Fin.tail_cons, hsig,
        Pi.zero_apply]
      have h0c := congrFun hcrit1 0
      rwa [critSystem_zero, Pi.zero_apply] at h0c
    · simp only [viroCritMapSignomial_def, critSystem_succ, Fin.cons_zero, Fin.tail_cons, hsig,
        Pi.zero_apply]
      have hic := congrFun hcrit1 i.succ
      rwa [critSystem_succ, Pi.zero_apply] at hic
  have hex_unique_all : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃! y : ℝ × (Fin n → ℝ), 0 < y.1 ∧ y.2 ∈ Signomial.posOrthant n ∧
        paramHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · refine ⟨(1, 1), ⟨zero_lt_one, Signomial.one_mem_posOrthant n, h0_one_sol⟩, ?_⟩
      rintro ⟨t', x'⟩ ⟨ht', hx', hcrit'⟩
      rw [h0_eq] at hcrit'
      have hcrit'' : critSystem Apos ({b₁.1} : Finset (Fin n → ℝ))
          (viroCoeff c_sub h_sub t') x' = 0 := by
        simpa [viroCritMapSignomial_def] using hcrit'
      have hcrit_one : critSystem Apos ({b₁.1} : Finset (Fin n → ℝ))
          (viroCoeff c_sub h_sub 1) 1 = 0 := by
        have hz := h0_one_sol
        rw [h0_eq] at hz
        simpa [viroCritMapSignomial_def] using hz
      obtain ⟨_, _, hu⟩ := existsUnique_viroCritSol_of_isNonseparable_signomial
        hns_sub hfull_sub (Finset.singleton_nonempty _) hb₁_relint hc_sub hh_sub
      exact (hu (t', x') ⟨ht', hx', hcrit''⟩).trans
        (hu (1, 1) ⟨zero_lt_one, Signomial.one_mem_posOrthant n, hcrit_one⟩).symm
    · have hcs_pos : homotopyCoeff c c_hat s ∈ posCoeffOrthant ↑(Apos ∪ Aneg) :=
        homotopyCoeff_mem_posCoeffOrthant hc (startingCoeff_nonneg b₁ hlam_pos) ⟨hs_pos, hs.2⟩
      obtain ⟨⟨t_s, x_s⟩, ⟨ht_s, hx_s, hcrit_s⟩, hu_s⟩ :=
        existsUnique_viroCritSol_of_isNonseparable_signomial hns hfull hneg hrelint hcs_pos hh
      refine ⟨(t_s, x_s), ⟨ht_s, hx_s, ?_⟩, fun y hy ↦ hu_s y ?_⟩
      · simpa [paramHomotopy_def, viroCritMapSignomial_def] using hcrit_s
      · simpa [paramHomotopy_def, viroCritMapSignomial_def] using hy
  choose γ hγ_spec using fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦
    (hex_unique_all s hs).exists
  have hγ_uniq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1) (y : ℝ × (Fin n → ℝ)),
      0 < y.1 → y.2 ∈ Signomial.posOrthant n →
        paramHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 → y = γ s hs :=
    fun s hs y h1 h2 h3 ↦ (hex_unique_all s hs).unique ⟨h1, h2, h3⟩ (hγ_spec s hs)
  let γ_ext : ℝ → ℝ × (Fin n → ℝ) := fun s ↦
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then γ s hs else (1, 1)
  have hγ_ext_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), γ_ext s = γ s hs := fun s hs ↦
    dite_eq_left hs
  have hγ_0 : γ_ext 0 = (1, 1) := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [hγ_ext_eq 0 h0mem]
    exact (hγ_uniq 0 h0mem (1, 1) zero_lt_one (Signomial.one_mem_posOrthant n) h0_one_sol).symm
  have hdet_ne : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (jacobianMatrix (fun tx ↦ paramHomotopy Apos Aneg c c_hat h s tx)
        (Fin.cons (γ_ext s).1 (γ_ext s).2)).det ≠ 0 := by
    intro s hs
    have hspec := hγ_spec s hs
    rw [← hγ_ext_eq s hs] at hspec
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have heq_map : (fun tx ↦ paramHomotopy Apos Aneg c c_hat h 0 tx) =
          viroCritMapSignomial Apos ({b₁.1} : Finset (Fin n → ℝ)) c_sub h_sub :=
        funext h0_eq
      rw [heq_map]
      have hcrit' : critSystem Apos ({b₁.1} : Finset (Fin n → ℝ))
          (viroCoeff c_sub h_sub (γ_ext 0).1) (γ_ext 0).2 = 0 := by
        have hp := hspec.2.2
        rw [h0_eq] at hp
        simpa [viroCritMapSignomial_def] using hp
      rw [← viroCritJacobianSignomial_def]
      exact det_viroCritJacobianSignomial_ne_zero hns_sub hfull_sub
        (Finset.singleton_nonempty _) hb₁_relint hc_sub hh_sub hspec.1 hspec.2.1 hcrit'
    · have hcs_pos : homotopyCoeff c c_hat s ∈ posCoeffOrthant ↑(Apos ∪ Aneg) :=
        homotopyCoeff_mem_posCoeffOrthant hc (startingCoeff_nonneg b₁ hlam_pos) ⟨hs_pos, hs.2⟩
      have hcrit' : critSystem Apos Aneg (viroCoeff (homotopyCoeff c c_hat s) h (γ_ext s).1)
          (γ_ext s).2 = 0 := by
        simpa [paramHomotopy_def, viroCritMapSignomial_def] using hspec.2.2
      rw [show (fun tx ↦ paramHomotopy Apos Aneg c c_hat h s tx) =
        viroCritMapSignomial Apos Aneg (homotopyCoeff c c_hat s) h from
          funext (paramHomotopy_def Apos Aneg c c_hat h s),
        ← viroCritJacobianSignomial_def]
      exact det_viroCritJacobianSignomial_ne_zero hns hfull hneg hrelint hcs_pos hh
        hspec.1 hspec.2.1 hcrit'
  let Γ : ℝ → Fin (n + 1) → ℝ := fun s ↦ Fin.cons (γ_ext s).1 (γ_ext s).2
  have hcd_Γ : ContDiffOn ℝ ∞ Γ (Set.Icc (0 : ℝ) 1) := by
    intro s₀ hs₀
    let Φ : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun p ↦ paramHomotopy Apos Aneg c c_hat h p.1 p.2
    have hspec₀ := hγ_spec s₀ hs₀
    rw [← hγ_ext_eq s₀ hs₀] at hspec₀
    have hy_pos₀ : 0 < (Γ s₀) 0 := by simpa [Γ] using hspec₀.1
    have htail₀ : Fin.tail (Γ s₀) ∈ Signomial.posOrthant n := by
      simpa [Γ] using hspec₀.2.1
    have hcdΦ : ContDiffAt ℝ ∞ Φ (s₀, Γ s₀) :=
      paramHomotopy_contDiffAt Apos Aneg c c_hat h hy_pos₀ htail₀
    have hinv : (fderiv ℝ Φ (s₀, Γ s₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ)).IsInvertible :=
      isInvertible_fderiv_inr_of_det_jacobian_ne_zero hcdΦ (hdet_ne s₀ hs₀)
    let ψ : ℝ → Fin (n + 1) → ℝ := hcdΦ.implicitFunction (by simp) hinv
    have hψ_cd : ContDiffWithinAt ℝ ∞ ψ (Set.Icc (0 : ℝ) 1) s₀ :=
      (hcdΦ.contDiffAt_implicitFunction (by simp) hinv).contDiffWithinAt
    have hψ_cont : ContinuousAt ψ s₀ :=
      (hcdΦ.contDiffAt_implicitFunction (by simp) hinv).continuousAt
    have hψ_self : ψ s₀ = Γ s₀ := hcdΦ.implicitFunction_apply_self (by simp) hinv
    have hψ_eq0 : ∀ᶠ s in 𝓝 s₀, Φ (s, ψ s) = Φ (s₀, Γ s₀) :=
      hcdΦ.eventually_apply_implicitFunction (by simp) hinv
    let tailL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := Fin.tail
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let PosDomain : Set (Fin (n + 1) → ℝ) :=
      {y | 0 < y 0 ∧ Fin.tail y ∈ Signomial.posOrthant n}
    have hPos_open : IsOpen PosDomain :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((Signomial.isOpen_posOrthant n).preimage tailL.continuous)
    have hΓ₀_pos : Γ s₀ ∈ PosDomain := ⟨by simpa [Γ] using hspec₀.1, htail₀⟩
    have hψ_pos : ∀ᶠ s in 𝓝 s₀, ψ s ∈ PosDomain :=
      hψ_cont.eventually (hPos_open.mem_nhds (by rwa [hψ_self]))
    have hev_eq : Γ =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] s₀] ψ := by
      have hev_nhds : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] s₀,
          Φ (s, ψ s) = Φ (s₀, Γ s₀) ∧ ψ s ∈ PosDomain :=
        nhdsWithin_le_nhds (hψ_eq0.and hψ_pos)
      filter_upwards [self_mem_nhdsWithin, hev_nhds] with s hs ⟨hΦs, hpos_s⟩
      have hΦ₀ : Φ (s₀, Γ s₀) = 0 := hspec₀.2.2
      rw [hΦ₀] at hΦs
      have hy_pair : (ψ s 0, Fin.tail (ψ s)) = γ s hs :=
        hγ_uniq s hs (ψ s 0, Fin.tail (ψ s)) hpos_s.1 hpos_s.2 (by simpa [Φ] using hΦs)
      have hcon : Fin.cons (ψ s 0) (Fin.tail (ψ s)) = ψ s := by
        ext k
        refine Fin.cases rfl (fun _ ↦ rfl) k
      dsimp [Γ]
      rw [hγ_ext_eq s hs, ← hy_pair]
      exact hcon
    exact hψ_cd.congr_of_eventuallyEq hev_eq (hev_eq.eq_of_nhdsWithin hs₀)
  have hcont_γ : ContinuousOn γ_ext (Set.Icc (0 : ℝ) 1) := by
    have hcd0 : ContinuousOn Γ (Set.Icc (0 : ℝ) 1) := hcd_Γ.continuousOn
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuous_apply 0).comp_continuousOn hcd0
    · refine continuousOn_pi.mpr fun i ↦ ?_
      exact (continuous_apply i.succ).comp_continuousOn hcd0
  have htend_1 : Tendsto γ_ext (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (γ_ext 1)) :=
    hcont_γ.continuousWithinAt ⟨zero_le_one, le_rfl⟩
  have hS_eq : interiorCritParamSet Apos Aneg c h = {(γ_ext 1).1} := by
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hspec1 := hγ_spec 1 h1mem
    rw [← hγ_ext_eq 1 h1mem, paramHomotopy_one, viroCritMapSignomial_def] at hspec1
    have ht1_mem : (γ_ext 1).1 ∈ interiorCritParamSet Apos Aneg c h := by
      rw [interiorCritParamSet_def]
      exact ⟨hspec1.1, (γ_ext 1).2, hspec1.2.1, hspec1.2.2⟩
    ext t'
    constructor
    · rw [interiorCritParamSet_def]
      rintro ⟨ht'_pos, x', hx'_orth, hcrit'⟩
      have hpair := hγ_uniq 1 h1mem (t', x') ht'_pos hx'_orth (by
        simpa [paramHomotopy_def, viroCritMapSignomial_def] using hcrit')
      rw [← hγ_ext_eq 1 h1mem] at hpair
      exact Set.mem_singleton_iff.mpr (congrArg Prod.fst hpair)
    · intro ht'; rw [Set.mem_singleton_iff.mp ht']; exact ht1_mem
  refine ⟨γ_ext, fun s hs ↦ ?_, hγ_0, hcd_Γ, htend_1, hS_eq⟩
  have hspec := hγ_spec s hs
  rw [← hγ_ext_eq s hs] at hspec
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun y hy1 hy2 hcrit ↦ ?_, hdet_ne s hs⟩
  rw [hγ_ext_eq s hs]
  exact hγ_uniq s hs y hy1 hy2 hcrit

/-- **Theorem 4.6 (parameter homotopy single-path tracking, signomial form)**
(`main.tex:2136-2143`): for disjoint nonempty finite supports
$(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with
$\mathcal{A}_- \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$, full-dimensional and
nonseparable, positive coefficients $c \in \mathbb{R}^{\mathcal{A}}_{>0}$, and real lifting
height $h \colon \mathcal{A} \to \mathbb{R}$ lifting $\mathcal{A}_-$, there exists a starting
vector $\hat{c}$ solving Eq. (4.2) and a unique $C^\infty$ solution path $\gamma \colon [0, 1]
\to \mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ of Eq. (4.3) starting at $(1, \mathbbm{1})$ and
converging to $(t_*, x_*)$ as $s \to 1^-$, with $T = \{t_*\}$, proved under standard Lean
axioms. -/
theorem thm_tracking_1_path_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃ (b₁ : ↥Aneg) (lam : ↥Apos → ℝ),
      (∀ a : ↥Apos, 0 < lam a) ∧ (∑ a : ↥Apos, lam a = 1) ∧
      (∑ a : ↥Apos, lam a • a.1 = b₁.1) ∧
      let c_hat := startingCoeff Apos Aneg b₁ lam
      ∃ γ : ℝ → ℝ × (Fin n → ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant n ∧
          paramHomotopy Apos Aneg c c_hat h s (Fin.cons (γ s).1 (γ s).2) = 0 ∧
          (∀ y : ℝ × (Fin n → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant n →
            paramHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
          (jacobianMatrix (paramHomotopy Apos Aneg c c_hat h s)
            (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
        γ 0 = (1, 1) ∧
        ContDiffOn ℝ ∞
          (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin (n + 1) → ℝ)) (Set.Icc (0 : ℝ) 1) ∧
        Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (γ 1)) ∧
        interiorCritParamSet Apos Aneg c h = {(γ 1).1} := by
  obtain ⟨b, hb⟩ := hneg
  have hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos) :=
    hint.trans interior_subset_intrinsicInterior
  obtain ⟨lam, hlam_pos, hlam_sum, hlam_comb⟩ :=
    exists_pos_convex_weights_of_mem_intrinsicInterior_supportHull hns.apos_nonempty (hrelint hb)
  exact ⟨⟨b, hb⟩, lam, hlam_pos, hlam_sum, hlam_comb,
    existsUnique_smooth_homotopy_path_signomial hns hfull ⟨b, hb⟩ hrelint ⟨b, hb⟩
      hlam_pos hlam_sum hlam_comb hc hh⟩

private lemma sum_castSupport_eq {n : ℕ} {E : Type*} [AddCommMonoid E]
    (A : Finset (Fin n → ℤ)) (f : ↥(castSupport A) → E) :
    ∑ y : ↥(castSupport A), f y =
      ∑ a : ↥A, f ⟨castExp a.1, mem_castSupport_castExp_iff.mpr a.2⟩ := by
  classical
  refine (Finset.sum_bij (s := (Finset.univ : Finset ↥A))
    (t := (Finset.univ : Finset ↥(castSupport A)))
    (fun a _ ↦ ⟨castExp a.1, mem_castSupport_castExp_iff.mpr a.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ hab ↦ Subtype.ext (castExp_injective n (Subtype.ext_iff.mp hab)))
    (fun y _ ↦ by
      obtain ⟨a, ha, heq⟩ := mem_castSupport_iff.mp y.2
      exact ⟨⟨a, ha⟩, Finset.mem_univ _, Subtype.ext heq⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Theorem 4.6 (parameter homotopy single-path tracking, integer exponents with given weights)**
(`main.tex:2136-2143`), proved under standard Lean axioms. -/
theorem thm_tracking_1_path_of_weights {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    (b₁ : ↥Aneg) {lam : ↥Apos → ℝ} (hlam_pos : ∀ a : ↥Apos, 0 < lam a)
    (hlam_sum : ∑ a : ↥Apos, lam a = 1)
    (hlam_comb : ∑ a : ↥Apos, lam a • castExp a.1 = castExp b₁.1)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    let c_hat := laurentStartingCoeff Apos Aneg b₁ lam
    ∃ γ : ℝ → ℝ × (Fin n → ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant n ∧
        laurentParamHomotopy Apos Aneg c c_hat h s (Fin.cons (γ s).1 (γ s).2) = 0 ∧
        (∀ y : ℝ × (Fin n → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant n →
          laurentParamHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
        (jacobianMatrix (fun tx ↦ laurentParamHomotopy Apos Aneg c c_hat h s tx)
          (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
      γ 0 = (1, 1) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin (n + 1) → ℝ))
        (Set.Icc (0 : ℝ) 1) ∧
      Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (γ 1)) ∧
      laurentInteriorCritParamSet Apos Aneg c h = {(γ 1).1} := by
  classical
  intro c_hat
  have hunion : castSupport Apos ∪ castSupport Aneg = castSupport (Apos ∪ Aneg) := by
    convert (castSupport_union Apos Aneg).symm
  have hneg' : (castSupport Aneg).Nonempty := by
    obtain ⟨b, hb⟩ := hneg; exact ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  let b₁' : ↥(castSupport Aneg) := ⟨castExp b₁.1, mem_castSupport_castExp_iff.mpr b₁.2⟩
  let lam' : ↥(castSupport Apos) → ℝ := fun a ↦
    let ha := mem_castSupport_iff.mp a.2; lam ⟨ha.choose, ha.choose_spec.1⟩
  have hlam'_cast : ∀ a : ↥Apos,
      lam' ⟨castExp a.1, mem_castSupport_castExp_iff.mpr a.2⟩ = lam a := fun a ↦ by
    dsimp [lam']; congr 1; apply Subtype.ext
    exact castExp_injective n (mem_castSupport_iff.mp
      (mem_castSupport_castExp_iff.mpr a.2)).choose_spec.2
  have hlam'_pos : ∀ a : ↥(castSupport Apos), 0 < lam' a := fun a ↦ by
    dsimp [lam']; exact hlam_pos _
  have hlam'_sum : ∑ a : ↥(castSupport Apos), lam' a = 1 := by
    rw [sum_castSupport_eq Apos lam']
    simpa only [hlam'_cast] using hlam_sum
  have hlam'_comb : ∑ a : ↥(castSupport Apos), lam' a • a.1 = b₁'.1 := by
    rw [sum_castSupport_eq Apos (fun a ↦ lam' a • a.1)]
    dsimp only [b₁']
    simpa only [hlam'_cast] using hlam_comb
  have hc' : castSignedFun Apos Aneg c ∈ posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by
      have ha2 : a.1 ∈ castSupport (Apos ∪ Aneg) := hunion ▸ a.2
      obtain ⟨u, hu, heq⟩ := mem_castSupport_iff.mp ha2
      have ha_eq : a = ⟨castExp u, by rw [heq]; exact a.2⟩ := Subtype.ext heq.symm
      rw [ha_eq, castSignedFun_castExp Apos Aneg c u hu]
      exact mem_posCoeffOrthant_iff.mp hc _
  have hh' := isLiftingHeight_castSignedFun hh
  have hdisj_cast : Disjoint (castSupport Apos) (castSupport Aneg) :=
    disjoint_castSupport_iff.mpr hdisj
  have hcast_chat : castSignedFun Apos Aneg c_hat =
      startingCoeff (castSupport Apos) (castSupport Aneg) b₁' lam' := by
    ext a
    have ha2 : a.1 ∈ castSupport (Apos ∪ Aneg) := hunion ▸ a.2
    obtain ⟨u, hu, heq⟩ := mem_castSupport_iff.mp ha2
    have ha_eq : a = ⟨castExp u, by rw [heq]; exact a.2⟩ := Subtype.ext heq.symm
    rw [show castSignedFun Apos Aneg c_hat a = c_hat ⟨u, hu⟩ by
      rw [ha_eq, castSignedFun_castExp Apos Aneg c_hat u hu]]
    by_cases hub : u = b₁.1
    · subst hub
      have ha_r : a = ⟨b₁'.1, Finset.mem_union_right _ b₁'.2⟩ := Subtype.ext heq.symm
      dsimp only [c_hat]
      rw [show (⟨b₁.1, hu⟩ : ↑(Apos ∪ Aneg)) = ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ from rfl,
        laurentStartingCoeff_apply_self hdisj b₁ lam, ha_r,
        startingCoeff_apply_self hdisj_cast b₁' lam']
    · by_cases huA : u ∈ Apos
      · let a' : ↥(castSupport Apos) := ⟨castExp u, mem_castSupport_castExp_iff.mpr huA⟩
        have ha_l : a = ⟨a'.1, Finset.mem_union_left _ a'.2⟩ := Subtype.ext heq.symm
        dsimp only [c_hat]
        rw [show (⟨u, hu⟩ : ↑(Apos ∪ Aneg)) = ⟨u, Finset.mem_union_left _ huA⟩ from rfl,
          laurentStartingCoeff_apply_left b₁ lam ⟨u, huA⟩, ha_l,
          startingCoeff_apply_left b₁' lam' a']
        exact (hlam'_cast ⟨u, huA⟩).symm
      · have huB : u ∈ Aneg := (Finset.mem_union.mp hu).resolve_left huA
        let b' : ↥(castSupport Aneg) := ⟨castExp u, mem_castSupport_castExp_iff.mpr huB⟩
        have ha_r : a = ⟨b'.1, Finset.mem_union_right _ b'.2⟩ := Subtype.ext heq.symm
        have hne' : b'.1 ≠ b₁'.1 := fun heq' ↦ hub (castExp_injective n heq')
        dsimp only [c_hat]
        rw [show (⟨u, hu⟩ : ↑(Apos ∪ Aneg)) = ⟨u, Finset.mem_union_right _ huB⟩ from rfl,
          laurentStartingCoeff_apply_right_ne hdisj b₁ lam (b := ⟨u, huB⟩) hub, ha_r,
          startingCoeff_apply_right_ne hdisj_cast b₁' lam' hne']
  have hhom_eq : ∀ s tx,
      laurentParamHomotopy Apos Aneg c c_hat h s tx =
        paramHomotopy (castSupport Apos) (castSupport Aneg)
          (castSignedFun Apos Aneg c)
          (startingCoeff (castSupport Apos) (castSupport Aneg) b₁' lam')
          (castSignedFun Apos Aneg h) s tx := by
    intro s tx
    have hcoeff : castSignedFun Apos Aneg (homotopyCoeff c c_hat s) =
        homotopyCoeff (castSignedFun Apos Aneg c)
          (startingCoeff (castSupport Apos) (castSupport Aneg) b₁' lam') s := by
      ext a
      have ha2 : a.1 ∈ castSupport (Apos ∪ Aneg) := hunion ▸ a.2
      obtain ⟨u, hu, heq⟩ := mem_castSupport_iff.mp ha2
      have ha_eq : a = ⟨castExp u, by rw [heq]; exact a.2⟩ := Subtype.ext heq.symm
      rw [ha_eq, castSignedFun_castExp Apos Aneg _ u hu, homotopyCoeff_apply, homotopyCoeff_apply,
        castSignedFun_castExp Apos Aneg c u hu, ← hcast_chat,
        castSignedFun_castExp Apos Aneg c_hat u hu]
    rw [laurentParamHomotopy_def, viroCritMap_def, paramHomotopy_def, hcoeff]
  obtain ⟨γ, hpath, h0, hcd, htend, hS⟩ := existsUnique_smooth_homotopy_path_signomial
    hns (by rwa [hunion]) hneg' hrelint b₁' hlam'_pos hlam'_sum hlam'_comb hc' hh'
  have hS_laurent : laurentInteriorCritParamSet Apos Aneg c h = {(γ 1).1} := by
    rw [← hS]
    ext t'
    rw [mem_laurentInteriorCritParamSet_iff_posSingSet, laurentToSignomial_viroLaurent,
      mem_interiorCritParamSet_iff_posSingSet]
  refine ⟨γ, fun s hs ↦ ?_, h0, hcd, htend, hS_laurent⟩
  obtain ⟨ht_s, hx_s, hcrit_s, huniq_s, hjac_s⟩ := hpath s hs
  refine ⟨ht_s, hx_s, ?_, fun y hy1 hy2 hycrit ↦ huniq_s y hy1 hy2 ?_, ?_⟩
  · rwa [hhom_eq]
  · rwa [← hhom_eq]
  · simpa only [hhom_eq] using hjac_s

/-- **Theorem 4.6 (parameter homotopy single-path tracking, integer exponents)**
(`main.tex:2136-2143`): for disjoint nonempty finite integer
supports $(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{Z}^n \times \mathbb{Z}^n$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, full-dimensional and
nonseparable, positive nonsigned coefficients $c \in \mathbb{R}^{\mathcal{A}}_{>0}$, and real
lifting height $h \colon \mathcal{A} \to \mathbb{R}$ lifting $\mathcal{A}_-$, there exists a
starting vector $\hat{c}$ solving Eq. (4.2) and a unique $C^\infty$ solution path $\gamma \colon
[0, 1] \to \mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ of the parameter homotopy $H$ (Eq. (4.3))
starting at $(1, \mathbbm{1})$ and converging to $(t_*, x_*)$ as $s \to 1^-$, with $S = \{t_*\}$,
proved under standard Lean axioms. -/
theorem thm_tracking_1_path {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃ (b₁ : ↥Aneg) (lam : ↥Apos → ℝ),
      (∀ a : ↥Apos, 0 < lam a) ∧ (∑ a : ↥Apos, lam a = 1) ∧
      (∑ a : ↥Apos, lam a • castExp a.1 = castExp b₁.1) ∧
      let c_hat := laurentStartingCoeff Apos Aneg b₁ lam
      ∃ γ : ℝ → ℝ × (Fin n → ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant n ∧
          laurentParamHomotopy Apos Aneg c c_hat h s (Fin.cons (γ s).1 (γ s).2) = 0 ∧
          (∀ y : ℝ × (Fin n → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant n →
            laurentParamHomotopy Apos Aneg c c_hat h s (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
          (jacobianMatrix (fun tx ↦ laurentParamHomotopy Apos Aneg c c_hat h s tx)
            (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
        γ 0 = (1, 1) ∧
        ContDiffOn ℝ ∞ (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin (n + 1) → ℝ))
          (Set.Icc (0 : ℝ) 1) ∧
        Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (γ 1)) ∧
        laurentInteriorCritParamSet Apos Aneg c h = {(γ 1).1} := by
  classical
  have hApos_ne : Apos.Nonempty := by
    obtain ⟨a, ha⟩ := hns.apos_nonempty
    obtain ⟨u, hu, _⟩ := mem_castSupport_iff.mp ha
    exact ⟨u, hu⟩
  have hneg_orig : Aneg.Nonempty := hneg
  obtain ⟨b, hb⟩ := hneg
  have hb_int : castExp b ∈ intrinsicInterior ℝ (supportHull (castSupport Apos)) :=
    hrelint (mem_castSupport_castExp_iff.mpr hb)
  have hcastApos_ne : (castSupport Apos).Nonempty := by
    obtain ⟨a, ha⟩ := hApos_ne; exact ⟨castExp a, mem_castSupport_castExp_iff.mpr ha⟩
  obtain ⟨lam', hlam'_pos, hlam'_sum, hlam'_comb⟩ :=
    exists_pos_convex_weights_of_mem_intrinsicInterior_supportHull hcastApos_ne hb_int
  let lam : ↥Apos → ℝ := fun a ↦ lam' ⟨castExp a.1, mem_castSupport_castExp_iff.mpr a.2⟩
  have hlam_pos : ∀ a : ↥Apos, 0 < lam a := fun a ↦ hlam'_pos _
  have hlam_sum : ∑ a : ↥Apos, lam a = 1 := by
    rw [← hlam'_sum, sum_castSupport_eq Apos lam']
  have hlam_comb : ∑ a : ↥Apos, lam a • castExp a.1 = castExp b := by
    rw [← hlam'_comb, sum_castSupport_eq Apos (fun a ↦ lam' a • a.1)]
  exact ⟨⟨b, hb⟩, lam, hlam_pos, hlam_sum, hlam_comb,
    thm_tracking_1_path_of_weights hdisj hfull hneg_orig hns hrelint ⟨b, hb⟩
      hlam_pos hlam_sum hlam_comb hc hh⟩

end HomotopyTracking

end Papers.arxiv_2512_07373
