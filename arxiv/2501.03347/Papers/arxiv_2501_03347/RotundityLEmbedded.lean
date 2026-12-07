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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import Papers.arxiv_2501_03347.Defs
public import Papers.arxiv_2501_03347.SmoothnessRotundity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Rotundity, $L$-Embedded Subspaces, and Approximative Compactness

This module formalizes Section 3 (Proposition 3.4 through Theorem 3.10) of Das and Paul
(`arXiv:2501.03347v1`), connecting $\tau$-ALUR and $\tau$-CLUR rotundity, $L$-embedded Banach
subspaces, and diameter vanishing of $\delta$-restricted centers to $\tau$-$\mathscr{F}$-SACP
and weighted $\tau$-SACP. All results are proved under standard Lean axioms.

## Main declarations

- `normAttainingDuals_coord_of_gammaDualPair_attained`,
  `normAttainingDuals_coord_of_gammaDualPair_of_isSmoothRnNorm`,
  `not_normAttainingDuals_coord_of_nonSmooth`: Proposition 3.4.
- `isTauALUR_gammaLp`: Theorem 3.5 ($\tau$-ALUR stability of $\ell_\gamma^N(X)$).
- `familyScmn`, `BandyopadhyayLiLinNarayanaThm211`, `bandyopadhyayLiLinNarayanaThm211`,
  `isTauALUR_imp_hasTauFSACP_scmn`, `isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_scmn`,
  `isTauALUR_tfae_of_reflexive`: Theorem 3.6 ($\tau$-ALUR via $\tau$-$\mathscr{F}_{scmn}$-SACP).
- `hasWeightedTauSACP_of_isTauCLUR`: Theorem 3.7 (weighted $\tau$-SACP in $\tau$-CLUR spaces).
- `HarmandWernerWernerThmIV12`, `harmandWernerWernerThmIV12`, `IsLEmbedded.of_norm_le_one_proj`,
  `hasTauFSACP_weak_of_isLEmbedded`, `hasTauFSACP_weak_lpMeas_one`: Theorem 3.8
  and Corollary 3.9 (weak-$\mathscr{F}_{cwmc}$-SACP for $L$-embedded subspaces and
  $L^1(\Sigma', X)$).
- `tendsto_of_tendsto_genRadius_iff_forall_diam_lt`: Theorem 3.10 (diameter of $\delta$-centers).
-/
public section
open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal
universe u
namespace Papers.arxiv_2501_03347
section InternalHelpers
private lemma tendsto_of_subseq_conv {α : Type*} [TopologicalSpace α] {u : ℕ → α} {b : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  by_contra hnot; rw [_root_.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨U, hU_open, hbU, hfreq⟩ := hnot; have hstep (m : ℕ) : ∃ n ≥ m, u n ∉ U := by
    by_contra! hall; exact hfreq (eventually_atTop.mpr ⟨m, hall⟩)
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  obtain ⟨ψ, _, hlim⟩ := h φ
    (strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep _).choose_spec.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (hU_open.mem_nhds hbU))
  exact (by cases h : ψ N with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep _).choose_spec.2 : u (φ (ψ N)) ∉ U) (hN N le_rfl)
private lemma exists_norm_le_of_tendsto_genRadius_of_isCoerciveFn
    {X : Type*} [NormedAddCommGroup X] {F : Set X} (hF_ne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf_coer : IsCoerciveFn f) {v : ℕ → X} {c : ℝ}
    (hlim : Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖v n‖ ≤ C := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hlim)
  obtain ⟨R, hR⟩ := hf_coer (max M 0 + 1); obtain ⟨t₀, ht₀⟩ := hF_ne
  refine ⟨max R 0 + ‖t₀‖, by positivity, fun n ↦ ?_⟩
  have hsup_lt : (distProfile (v n) hF).supNorm < R := by
    by_contra! hge; have h1 := hR (distProfile (v n) hF) hge
    have h2 : f (distProfile (v n) hF) ≤ M :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM _ (mem_range_self n)))
    linarith [le_max_left M 0]
  have hdist_le : ‖v n - t₀‖ ≤ max R 0 :=
    ((distProfile (v n) hF).apply_le_supNorm ⟨t₀, ht₀⟩).trans (hsup_lt.le.trans (le_max_left _ _))
  linarith [show ‖v n‖ ≤ ‖v n - t₀‖ + ‖t₀‖ by
    simpa [sub_add_cancel] using norm_add_le (v n - t₀) t₀]
private lemma completeSpace_gammaLp {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ] :
    CompleteSpace (GammaLp N γ X) := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  obtain ⟨C, hC0, hC⟩ := IsMonotoneRnNorm.exists_coord_bound (γ := γ)
  choose x hx using fun i : Fin N ↦
    cauchySeq_tendsto_of_complete (u := fun k ↦ (u k).toFun i) <|
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC0)
      refine ⟨M, fun m hm n hn ↦ ?_⟩; have hmn := hM m hm n hn; rw [dist_eq_norm] at hmn ⊢
      have hcoord_le : ‖(u m).toFun i - (u n).toFun i‖ ≤ C * ‖u m - u n‖ := by
        simpa [GammaLp.norm_def] using hC (fun j ↦ ‖(u m).toFun j - (u n).toFun j‖) i
      exact hcoord_le.trans_lt
        ((mul_lt_mul_of_pos_left hmn hC0).trans_eq (mul_div_cancel₀ _ hC0.ne'))
  refine ⟨GammaLp.ofFun x, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa [Function.comp_def, GammaLp.norm_def, hγ.isRnNorm.zero] using
    (hγ.isRnNorm.continuous.tendsto 0).comp (tendsto_pi_nhds.mpr fun i : Fin N ↦ by
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hx i))
private lemma tendsto_finset_sum' {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma isClosed_diagSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ]
    {V : Set X} (hV : IsClosed V) : IsClosed (GammaLp.diagSet N γ V) := by
  rw [show GammaLp.diagSet N γ V = {z : GammaLp N γ X | z.toFun 0 ∈ V} ∩
      ⋂ i : Fin N, {z : GammaLp N γ X | z.toFun i = z.toFun 0} by
    ext z; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨by rintro ⟨v, hvV, rfl⟩; exact ⟨hvV, fun _ ↦ rfl⟩, fun ⟨hz0, hzi⟩ ↦ ?_⟩
    rw [show z = GammaLp.diagElem γ (z.toFun 0) from GammaLp.ext hzi,
      GammaLp.diagElem_mem_diagSet_iff]; exact hz0]
  exact (hV.preimage (GammaLp.coordProj γ 0).continuous).inter
    (isClosed_iInter fun i ↦ isClosed_eq (GammaLp.coordProj γ i).continuous
      (GammaLp.coordProj γ 0).continuous)
private lemma convex_diagSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} {γ : (Fin N → ℝ) → ℝ} {V : Set X} (hV : Convex ℝ V) :
    Convex ℝ (GammaLp.diagSet N γ V) := by
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
  exact ⟨a • v₁ + b • v₂, hV hv₁ hv₂ ha hb hab, GammaLp.ext fun _ ↦ rfl⟩
private lemma tendstoTau_add_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mode : TopologyMode) {u : ℕ → E} {x : E} (K : ℕ) :
    TendstoTau mode (fun n ↦ u (n + K)) x ↔ TendstoTau mode u x := by
  cases mode
  · rw [tendstoTau_norm_iff, tendstoTau_norm_iff]; exact tendsto_add_atTop_iff_nat K
  · rw [tendstoTau_weak_iff, tendstoTau_weak_iff]; exact tendsto_add_atTop_iff_nat K
private lemma tendstoTau_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mode : TopologyMode) {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a))
    {u : ℕ → E} {x : E} (hu : TendstoTau mode u x) :
    TendstoTau mode (fun n ↦ c n • u n) (a • x) := by
  cases mode
  · rw [tendstoTau_norm_iff] at hu ⊢; exact hc.smul hu
  · rw [tendstoTau_weak_iff] at hu ⊢; simpa only [map_smul] using hc.smul hu

end InternalHelpers

/-! ### Proposition 3.4: Coordinate norm attainment -/

section Proposition3_4

private lemma sum_coord_eq_mul_of_gammaDualPair_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ]
    {f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)} {x : GammaLp N γ X}
    (hf_norm : ‖f‖ = 1) (hx_norm : ‖x‖ = 1) (hfx : GammaLp.gammaDualPair γ f x = 1) :
    (∑ i : Fin N, ‖f.toFun i‖ * ‖x.toFun i‖ = 1) ∧
      ∀ i : Fin N, f.toFun i (x.toFun i) = ‖f.toFun i‖ * ‖x.toFun i‖ := by
  have hle_i (i : Fin N) : f.toFun i (x.toFun i) ≤ ‖f.toFun i‖ * ‖x.toFun i‖ :=
    (le_abs_self _).trans ((f.toFun i).le_opNorm (x.toFun i))
  have hsum_le2 : ∑ i : Fin N, ‖f.toFun i‖ * ‖x.toFun i‖ ≤ 1 := by
    have h1 : ∑ i : Fin N, ‖f.toFun i‖ * ‖x.toFun i‖ ≤ ‖f‖ * ‖x‖ := holder_sum_le _ _
    rwa [hf_norm, hx_norm, mul_one] at h1
  rw [GammaLp.gammaDualPair_apply] at hfx
  have hsum_eq : ∑ i : Fin N, ‖f.toFun i‖ * ‖x.toFun i‖ = 1 := by
    linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle_i i]
  refine ⟨hsum_eq, fun i ↦ ?_⟩
  have hdiff_zero : ∑ j : Fin N, (‖f.toFun j‖ * ‖x.toFun j‖ - f.toFun j (x.toFun j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, hfx, sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle_i j)).mp
    hdiff_zero i (Finset.mem_univ i)]

/-- **Proposition 3.4**: If `f ∈ \ell_{\gamma^\circ}^N(X^*)` attains its unit norm
at `x ∈ S_{\ell_\gamma^N(X)}`, then for every coordinate `i : Fin N` with `f_i ≠ 0` and
`x_i ≠ 0`, `‖f_i‖⁻¹ • f_i` attains its norm on `S_X` (at `‖x_i‖⁻¹ • x_i`). -/
theorem normAttainingDuals_coord_of_gammaDualPair_attained
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ]
    {f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)} {x : GammaLp N γ X}
    (hf_norm : ‖GammaLp.gammaDualPair γ f‖ = 1) (hx_norm : ‖x‖ = 1)
    (hfx : GammaLp.gammaDualPair γ f x = 1)
    {i : Fin N} (hfi : f.toFun i ≠ 0) (hxi : x.toFun i ≠ 0) :
    ‖f.toFun i‖⁻¹ • f.toFun i ∈ normAttainingDuals (X := X) := by
  have hcoord := (sum_coord_eq_mul_of_gammaDualPair_eq_one (by simpa using hf_norm) hx_norm hfx).2 i
  have hfi_pos : 0 < ‖f.toFun i‖ := norm_pos_iff.mpr hfi
  have hxi_pos : 0 < ‖x.toFun i‖ := norm_pos_iff.mpr hxi
  rw [mem_normAttainingDuals_iff]; refine ⟨?_, ‖x.toFun i‖⁻¹ • x.toFun i, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le), inv_mul_cancel₀ hfi_pos.ne']
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxi_pos.le), inv_mul_cancel₀ hxi_pos.ne']
  · simp only [smul_apply, map_smul, smul_eq_mul, hcoord]
    rw [show ‖x.toFun i‖⁻¹ * (‖f.toFun i‖⁻¹ * (‖f.toFun i‖ * ‖x.toFun i‖)) =
        (‖x.toFun i‖⁻¹ * ‖x.toFun i‖) * (‖f.toFun i‖⁻¹ * ‖f.toFun i‖) by ring,
      inv_mul_cancel₀ hxi_pos.ne', inv_mul_cancel₀ hfi_pos.ne', mul_one]

/-- **Proposition 3.4** (smooth-norm case): When the monotone norm $\gamma$ on
$\mathbb{R}^N$ is additionally Fréchet smooth, every nonzero coordinate $f_i$ of a norm-attaining
functional $(f_0, \dots, f_{N-1}) \in NA(\ell_\gamma^N(X))$ satisfies
$\|f_i\|^{-1} f_i \in NA(X)$. -/
theorem normAttainingDuals_coord_of_gammaDualPair_of_isSmoothRnNorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ]
    (hsm : IsSmoothRnNorm γ) {f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)}
    (hf : GammaLp.gammaDualPair γ f ∈ normAttainingDuals (X := GammaLp N γ X))
    {i : Fin N} (hfi : f.toFun i ≠ 0) :
    ‖f.toFun i‖⁻¹ • f.toFun i ∈ normAttainingDuals (X := X) := by
  rw [mem_normAttainingDuals_iff] at hf; obtain ⟨hf_norm, x, hx_norm, hfx⟩ := hf
  have hf_norm' : ‖f‖ = 1 := by simpa using hf_norm
  have hsum := (sum_coord_eq_mul_of_gammaDualPair_eq_one hf_norm' hx_norm hfx).1
  refine normAttainingDuals_coord_of_gammaDualPair_attained hf_norm hx_norm hfx hfi fun hxi ↦ ?_
  let y₁ : Fin N → ℝ := fun j ↦ ‖f.toFun j‖; let y₂ : Fin N → ℝ := Function.update y₁ i 0
  have heq := unique_support_of_isSmoothRnNorm hsm hx_norm (le_of_eq hf_norm') hsum
    ((dualRnNorm_isMonotoneNorm y₂ y₁ fun j ↦ by
      by_cases hji : j = i <;> simp [y₂, y₁, hji, Function.update_of_ne]).trans_eq hf_norm')
    (by rw [← hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [y₂, hxi]
        · simp [y₂, y₁, Function.update_of_ne hji])
  exact hfi (norm_eq_zero.mp (by simpa [y₁, y₂] using congr_fun heq i))

/-- Counterexample showing that for a non-smooth monotone norm such as $\gamma(u) = |u_0| + |u_1|$
on $\mathbb{R}^2$, $(f_0, f_1) \in NA(\ell_\gamma^2(X))$ with $f_1 \neq 0$ does not imply
$\|f_1\|^{-1} f_1 \in NA(X)$ when the attaining vector has $x_1 = 0$. -/
theorem not_normAttainingDuals_coord_of_nonSmooth
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f₀ f₁ : StrongDual ℝ X} (hf₀ : f₀ ∈ normAttainingDuals (X := X))
    (hf₁_norm : ‖f₁‖ = 1) (hf₁_not : f₁ ∉ normAttainingDuals (X := X)) :
    ∃ (γ : (Fin 2 → ℝ) → ℝ) (_ : IsMonotoneRnNorm γ)
      (f : GammaLp 2 (dualRnNorm γ) (StrongDual ℝ X)),
      GammaLp.gammaDualPair γ f ∈ normAttainingDuals (X := GammaLp 2 γ X) ∧
      f.toFun 1 ≠ 0 ∧ ‖f.toFun 1‖⁻¹ • f.toFun 1 ∉ normAttainingDuals (X := X) := by
  let γ : (Fin 2 → ℝ) → ℝ := fun u ↦ |u 0| + |u 1|
  have hγ : IsMonotoneRnNorm γ := ⟨⟨fun u ↦ ⟨fun h ↦ by
      have h0 : |u 0| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
      have h1 : |u 1| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
      ext i; fin_cases i <;> simp_all, fun h ↦ by simp [γ, h]⟩,
    fun c u ↦ by simp only [γ, Pi.smul_apply, smul_eq_mul, abs_mul]; ring,
    fun u v ↦ by
      simp only [γ, Pi.add_apply]; linarith [abs_add_le (u 0) (v 0), abs_add_le (u 1) (v 1)]⟩,
    fun u v hle ↦ add_le_add (hle 0) (hle 1)⟩
  let f : GammaLp 2 (dualRnNorm γ) (StrongDual ℝ X) := ⟨![f₀, f₁]⟩
  rw [mem_normAttainingDuals_iff] at hf₀; obtain ⟨hf₀_norm, x₀, hx₀_norm, hf₀x₀⟩ := hf₀
  let x : GammaLp 2 γ X := ⟨![x₀, 0]⟩
  have hx_norm : ‖x‖ = 1 := by rw [GammaLp.norm_def]; simp [γ, x, hx₀_norm]
  have hfx : GammaLp.gammaDualPair γ f x = 1 := by
    rw [GammaLp.gammaDualPair_apply, Fin.sum_univ_two]; simp [f, x, hf₀x₀]
  have hf_norm : ‖GammaLp.gammaDualPair γ f‖ = 1 := by
    refine le_antisymm ?_ (hfx ▸ (le_abs_self _).trans
      (((GammaLp.gammaDualPair γ f).le_opNorm x).trans (by rw [hx_norm, mul_one])))
    rw [(GammaLp.gammaDualPair γ).norm_map f]; refine csSup_le ⟨0, ⟨0, by simp [γ], by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; rw [Fin.sum_univ_two]; have hγz : |z 0| + |z 1| ≤ 1 := hz
    have h0 : ‖f.toFun 0‖ * z 0 ≤ |z 0| := by
      rw [show ‖f.toFun 0‖ = 1 from hf₀_norm, one_mul]; exact le_abs_self _
    have h1 : ‖f.toFun 1‖ * z 1 ≤ |z 1| := by
      rw [show ‖f.toFun 1‖ = 1 from hf₁_norm, one_mul]; exact le_abs_self _
    linarith
  refine ⟨γ, hγ, f, mem_normAttainingDuals_iff.mpr ⟨hf_norm, x, hx_norm, hfx⟩,
    fun h0 ↦ by have : ‖f₁‖ = 0 := (by simpa [f] using congrArg norm h0); linarith, ?_⟩
  have h1 : f.toFun 1 = f₁ := rfl; rw [h1, hf₁_norm, inv_one, one_smul]; exact hf₁_not
end Proposition3_4
/-! ### Theorem 3.5: $\tau$-ALUR stability of $\ell_\gamma^N(X)$ -/
section Theorem3_5
private lemma rnNorm_eq_of_unit_pair
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ]
    (hγ_sc : IsStrictConvexRnNorm γ) {a w w₀ : Fin N → ℝ}
    (ha : dualRnNorm γ a = 1) (hw : γ w = 1) (hw₀ : γ w₀ = 1)
    (hsum_w : ∑ j : Fin N, a j * w j = 1) (hsum_w₀ : ∑ j : Fin N, a j * w₀ j = 1) :
    w = w₀ := by
  have hmid : γ ((2 : ℝ)⁻¹ • (w + w₀)) = 1 := le_antisymm
    ((hγ.isRnNorm.smul (2 : ℝ)⁻¹ (w + w₀)).trans_le
      ((mul_le_mul_of_nonneg_left (hγ.isRnNorm.add_le w w₀) (by norm_num)).trans_eq
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hw, hw₀]; norm_num)))
    (by
      have hsum_mid : ∑ j : Fin N, a j * ((2 : ℝ)⁻¹ • (w + w₀)) j = 1 := by
        rw [show ∑ j : Fin N, a j * ((2 : ℝ)⁻¹ • (w + w₀)) j =
            (2 : ℝ)⁻¹ * ((∑ j : Fin N, a j * w j) + ∑ j : Fin N, a j * w₀ j) by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring, hsum_w, hsum_w₀]; norm_num
      have h1 : 1 ≤ dualRnNorm γ a * γ ((2 : ℝ)⁻¹ • (w + w₀)) :=
        hsum_mid ▸ holder_sum_le a ((2 : ℝ)⁻¹ • (w + w₀))
      rwa [ha, one_mul] at h1)
  by_contra hne; exact lt_irrefl (1 : ℝ) (hmid ▸ hγ_sc w w₀ hw hw₀ hne)
private lemma tendsto_coord_norm_of_gammaDualPair_tendsto_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ]
    (hγ_sc : IsStrictConvexRnNorm γ)
    {f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)} {z : GammaLp N γ X}
    (hf_norm : ‖f‖ = 1) (hx_norm : ‖z‖ = 1) (hfz : GammaLp.gammaDualPair γ f z = 1)
    {u : ℕ → GammaLp N γ X} (hu_ball : ∀ n, ‖u n‖ ≤ 1)
    (hfu : Tendsto (fun n ↦ GammaLp.gammaDualPair γ f (u n)) atTop (𝓝 1)) (i : Fin N) :
    Tendsto (fun n ↦ ‖(u n).toFun i‖) atTop (𝓝 ‖z.toFun i‖) := by
  have hsum_z := (sum_coord_eq_mul_of_gammaDualPair_eq_one hf_norm hx_norm hfz).1
  refine tendsto_of_subseq_conv fun φ hφ_mono ↦ ?_; obtain ⟨w, hwK, ψ, hψ_mono, hw_lim⟩ :=
    (IsMonotoneRnNorm.isCompact_unitBall (γ := γ)).tendsto_subseq
      (x := fun k j ↦ ‖(u (φ k)).toFun j‖) (fun k ↦ hu_ball (φ k))
  let σ : ℕ → ℕ := φ ∘ ψ
  have hcoord_lim (j : Fin N) : Tendsto (fun k ↦ ‖(u (σ k)).toFun j‖) atTop (𝓝 (w j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hw_lim
  have hsum_w : ∑ j : Fin N, ‖f.toFun j‖ * w j = 1 := by
    have hlow : 1 ≤ ∑ j : Fin N, ‖f.toFun j‖ * w j := by
      refine le_of_tendsto_of_tendsto (hfu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
        (tendsto_finset_sum' Finset.univ fun j _ ↦
          (tendsto_const_nhds (x := ‖f.toFun j‖)).mul (hcoord_lim j))
        (Eventually.of_forall fun k ↦ ?_)
      change GammaLp.gammaDualPair γ f (u (σ k)) ≤ ∑ j : Fin N, ‖f.toFun j‖ * ‖(u (σ k)).toFun j‖
      rw [GammaLp.gammaDualPair_apply]
      exact Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ((f.toFun j).le_opNorm _)
    have hhigh : ∑ j : Fin N, ‖f.toFun j‖ * w j ≤ 1 :=
      (holder_sum_le (fun j ↦ ‖f.toFun j‖) w : ∑ j : Fin N, ‖f.toFun j‖ * w j ≤ ‖f‖ * γ w).trans
        ((mul_le_mul (le_of_eq hf_norm) hwK (hγ.isRnNorm.nonneg w) zero_le_one).trans_eq
          (mul_one 1))
    linarith
  have hw_one : γ w = 1 := le_antisymm hwK <| by
    have h1 : 1 ≤ dualRnNorm γ (fun j ↦ ‖f.toFun j‖) * γ w :=
      hsum_w ▸ holder_sum_le (fun j ↦ ‖f.toFun j‖) w
    rwa [show dualRnNorm γ (fun j ↦ ‖f.toFun j‖) = 1 from hf_norm, one_mul] at h1
  refine ⟨ψ, hψ_mono, ?_⟩; have hlim_i := hcoord_lim i
  rwa [rnNorm_eq_of_unit_pair hγ_sc hf_norm hw_one hx_norm hsum_w hsum_z] at hlim_i
private lemma tendstoTau_gammaLp_of_coord
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ]
    {mode : TopologyMode} {u : ℕ → GammaLp N γ X} {x : GammaLp N γ X}
    (hcoord : ∀ i : Fin N, TendstoTau mode (fun n ↦ (u n).toFun i) (x.toFun i)) :
    TendstoTau mode u x := by
  cases mode
  · rw [tendstoTau_norm_iff, tendsto_iff_norm_sub_tendsto_zero]
    simpa [GammaLp.norm_def, Function.comp_def, hγ.isRnNorm.zero] using
      (hγ.isRnNorm.continuous.tendsto 0).comp (tendsto_pi_nhds.mpr fun i : Fin N ↦ by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hcoord i))
  · rw [tendstoTau_weak_iff]; have hexp (y : GammaLp N γ X) : toWeakSpace ℝ (GammaLp N γ X) y =
        ∑ i : Fin N, WeakSpace.map (GammaLp.singleCoord γ i) (toWeakSpace ℝ X (y.toFun i)) := by
      conv_lhs => rw [(GammaLp.sum_singleCoord_coordProj γ y).symm]; rw [map_sum]
      rfl
    rw [show (fun n ↦ toWeakSpace ℝ (GammaLp N γ X) (u n)) = fun n ↦ ∑ i : Fin N,
        WeakSpace.map (GammaLp.singleCoord γ i) (toWeakSpace ℝ X ((u n).toFun i)) from
      funext fun n ↦ hexp (u n), hexp x]
    exact tendsto_finset_sum' Finset.univ fun i _ ↦
      ((WeakSpace.map (GammaLp.singleCoord γ i)).continuous.tendsto
        (toWeakSpace ℝ X (x.toFun i))).comp (hcoord i)

/-- **Theorem 3.5**: If $X$ is $\tau$-ALUR, then for every $N \ge 1$ and every
strictly convex monotone norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$, the product space
$\ell_\gamma^N(X)$ is $\tau$-ALUR. -/
theorem isTauALUR_gammaLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mode : TopologyMode} (hX : IsTauALUR X mode) {N : ℕ} (hN : 0 < N)
    {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ] (hγ_sc : IsStrictConvexRnNorm γ) :
    IsTauALUR (GammaLp N γ X) mode := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; intro Φ hΦ u hu_ball hΦu
  let e := GammaLp.gammaDualPair (X := X) γ
  let f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X) := e.symm Φ
  have hef : e f = Φ := e.apply_symm_apply Φ
  rw [mem_normAttainingDuals_iff] at hΦ; obtain ⟨hΦ_norm, z, hz_norm, _⟩ := hΦ
  have hf_norm : ‖f‖ = 1 := ((e.norm_map f).symm.trans (by rw [hef])).trans hΦ_norm
  have hfz : GammaLp.gammaDualPair γ f z = 1 := by change e f z = 1; rwa [hef]
  have hfu : Tendsto (fun n ↦ GammaLp.gammaDualPair γ f (u n)) atTop (𝓝 1) := by
    change Tendsto (fun n ↦ e f (u n)) atTop (𝓝 1); simpa only [hef] using hΦu
  have hsum_z := (sum_coord_eq_mul_of_gammaDualPair_eq_one hf_norm hz_norm hfz).1
  have hnorm_coord (i : Fin N) : Tendsto (fun n ↦ ‖(u n).toFun i‖) atTop (𝓝 ‖z.toFun i‖) :=
    tendsto_coord_norm_of_gammaDualPair_tendsto_one hγ_sc hf_norm hz_norm hfz hu_ball hfu i
  have hex_coord (i : Fin N) : ∃ x_i : X, TendstoTau mode (fun n ↦ (u n).toFun i) x_i := by
    by_cases hzi : z.toFun i = 0
    · refine ⟨0, tendstoTau_of_tendsto_norm mode ?_⟩
      rw [tendsto_zero_iff_norm_tendsto_zero]; simpa [hzi] using hnorm_coord i
    · have hzi_pos : 0 < ‖z.toFun i‖ := norm_pos_iff.mpr hzi
      have hfi : f.toFun i ≠ 0 := fun hfi0 ↦ by
        let w₀ : Fin N → ℝ := fun j ↦ ‖z.toFun j‖; let w₀' : Fin N → ℝ := Function.update w₀ i 0
        have hw₀'_le : γ w₀' ≤ 1 := (hγ.isMonotoneNorm _ _ fun j ↦ by
          dsimp [w₀', w₀]; by_cases hji : j = i <;> simp [hji, Function.update_of_ne]).trans_eq
            hz_norm
        have hsum_w₀' : ∑ j : Fin N, ‖f.toFun j‖ * w₀' j = 1 := by
          rw [← hsum_z]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [w₀', hfi0]
          · simp [w₀', w₀, Function.update_of_ne hji]
        have hw₀'_one : γ w₀' = 1 := le_antisymm hw₀'_le <| by
          have h1 : 1 ≤ dualRnNorm γ (fun j ↦ ‖f.toFun j‖) * γ w₀' :=
            hsum_w₀' ▸ holder_sum_le (fun j ↦ ‖f.toFun j‖) w₀'
          rwa [show dualRnNorm γ (fun j ↦ ‖f.toFun j‖) = 1 from hf_norm, one_mul] at h1
        have h0z : 0 = ‖z.toFun i‖ := by
          simpa [w₀', w₀] using congr_fun
            (rnNorm_eq_of_unit_pair hγ_sc hf_norm hw₀'_one hz_norm hsum_w₀' hsum_z) i
        exact hzi (norm_eq_zero.mp h0z.symm)
      have hfi_pos : 0 < ‖f.toFun i‖ := norm_pos_iff.mpr hfi; let r : ℝ := ‖z.toFun i‖
      have hval_lim : Tendsto (fun n ↦ f.toFun i ((u n).toFun i)) atTop (𝓝 (‖f.toFun i‖ * r)) := by
        let s : Finset (Fin N) := Finset.univ.erase i
        have hsum_er : ∑ j ∈ s, ‖f.toFun j‖ * ‖z.toFun j‖ = 1 - ‖f.toFun i‖ * r := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun j : Fin N ↦ ‖f.toFun j‖ * ‖z.toFun j‖) (Finset.mem_univ i)
          rw [hsum_z] at h1; dsimp [s, r]; linarith
        have hlow : Tendsto (fun n ↦ GammaLp.gammaDualPair γ f (u n) -
            ∑ j ∈ s, ‖f.toFun j‖ * ‖(u n).toFun j‖) atTop (𝓝 (‖f.toFun i‖ * r)) := by
          have hsub_lim := hfu.sub (tendsto_finset_sum' s fun j _ ↦
            (tendsto_const_nhds (x := ‖f.toFun j‖)).mul (hnorm_coord j))
          rwa [hsum_er, sub_sub_cancel] at hsub_lim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow
          ((tendsto_const_nhds (x := ‖f.toFun i‖)).mul (hnorm_coord i))
          (fun n ↦ by
            rw [show f.toFun i ((u n).toFun i) =
                GammaLp.gammaDualPair γ f (u n) - ∑ j ∈ s, f.toFun j ((u n).toFun j) by
              rw [GammaLp.gammaDualPair_apply, ← Finset.add_sum_erase Finset.univ
                (fun j ↦ f.toFun j ((u n).toFun j)) (Finset.mem_univ i)]; ring]
            gcongr with j _; exact (le_abs_self _).trans ((f.toFun j).le_opNorm _))
          (fun n ↦ (le_abs_self _).trans ((f.toFun i).le_opNorm _))
      let c : ℕ → ℝ := fun n ↦ max ‖(u n).toFun i‖ r
      have hc_pos (n : ℕ) : 0 < c n := lt_of_lt_of_le hzi_pos (le_max_right _ _)
      have hc_lim : Tendsto c atTop (𝓝 r) := by
        simpa [c, r, max_self] using (hnorm_coord i).max (tendsto_const_nhds (x := r))
      let v : ℕ → X := fun n ↦ (c n)⁻¹ • (u n).toFun i; have hv_ball (n : ℕ) : ‖v n‖ ≤ 1 := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc_pos n).le),
          inv_mul_le_iff₀ (hc_pos n), mul_one]; exact le_max_left _ _
      have hgv_lim : Tendsto (fun n ↦ (‖f.toFun i‖⁻¹ • f.toFun i) (v n)) atTop (𝓝 1) := by
        have hprod := (hc_lim.inv₀ hzi_pos.ne').mul
          ((tendsto_const_nhds (x := ‖f.toFun i‖⁻¹)).mul hval_lim)
        rw [show r⁻¹ * (‖f.toFun i‖⁻¹ * (‖f.toFun i‖ * r)) = 1 by
          field_simp [hzi_pos.ne', hfi_pos.ne']; exact div_self hzi_pos.ne'] at hprod
        simpa [v, smul_apply, map_smul, smul_eq_mul] using hprod
      obtain ⟨y_i, hy_i⟩ := hX (‖f.toFun i‖⁻¹ • f.toFun i)
        (normAttainingDuals_coord_of_gammaDualPair_attained
          (by change ‖e f‖ = 1; rwa [hef]) hz_norm hfz hfi hzi) v hv_ball hgv_lim
      refine ⟨r • y_i, ?_⟩
      rw [show (fun n ↦ (u n).toFun i) = fun n ↦ c n • v n from funext fun n ↦ by
        dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (hc_pos n).ne', one_smul]]
      exact tendstoTau_smul mode hc_lim hy_i
  choose x hx using hex_coord; exact ⟨GammaLp.ofFun x, tendstoTau_gammaLp_of_coord hx⟩
end Theorem3_5
/-! ### Theorem 3.6: Characterization of $\tau$-ALUR via $\tau$-$\mathscr{F}_{scmn}$-SACP -/
section Theorem3_6

/-- Section 3 Notation(3): the function family $\mathscr{F}_{scmn}$ induced by strictly convex
monotone norms on $\mathbb{R}^N$ ($N \ge 1$). -/
@[expose] def familyScmn {X : Type*} : FunctionFamily X :=
  gammaFamily fun _ γ ↦ IsMonotoneStrictConvexRnNorm γ

/-- Bandyopadhyay–Li–Lin–Narayana (2008, Theorem 2.11): a Banach space $E$ is $\tau$-ALUR if and
only if every proximinal nonempty closed convex subset of $E$ is approximatively $\tau$-compact
and Chebyshev. -/
@[expose] def BandyopadhyayLiLinNarayanaThm211 (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (mode : TopologyMode) : Prop :=
  IsTauALUR E mode ↔ ∀ V ∈ NonemptyClosedConvexSets E, NormedSpace.IsProximinal V →
      IsApproxTauCompact mode V ∧ NormedSpace.IsChebyshev V

private def singletonFin1Equiv {α : Type*} (x₀ : α) : Fin 1 ≃ ({x₀} : Set α) where
  toFun _ := ⟨x₀, mem_singleton x₀⟩; invFun _ := 0
  left_inv i := Subsingleton.elim 0 i
  right_inv y := by ext; exact (Set.mem_singleton_iff.mp y.2).symm
private def absFin1Norm : (Fin 1 → ℝ) → ℝ := fun u ↦ |u 0|
private lemma isMonotoneStrictConvexRnNorm_absFin1Norm :
    IsMonotoneStrictConvexRnNorm absFin1Norm := by
  refine ⟨⟨fun u ↦ ?_, fun _ _ ↦ by simp [absFin1Norm, abs_mul], fun u v ↦ abs_add_le _ _⟩,
    fun _ _ hle ↦ by simpa [absFin1Norm] using hle 0, fun u v hu hv huv ↦ ?_⟩
  · simp only [absFin1Norm, abs_eq_zero]
    exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ by simp [h]⟩
  · simp only [absFin1Norm] at hu hv ⊢
    have hne0 : u 0 ≠ v 0 := fun h0 ↦ huv (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
    rcases abs_eq zero_le_one |>.mp hu with hu1 | hum1 <;>
      rcases abs_eq zero_le_one |>.mp hv with hv1 | hvm1
    · exact absurd (hu1.trans hv1.symm) hne0
    · simp [Pi.smul_apply, Pi.add_apply, hu1, hvm1]
    · simp [Pi.smul_apply, Pi.add_apply, hum1, hv1]
    · exact absurd (hum1.trans hvm1.symm) hne0
private lemma tendstoTau_unique_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mode : TopologyMode} {u : ℕ → E} {x y : E}
    (hx : TendstoTau mode u x) (hy : TendstoTau mode u y) : x = y := by
  cases mode
  · exact tendsto_nhds_unique hx hy
  · exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hx hy)

private lemma tendstoTau_eq_of_isTauALUR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mode : TopologyMode} (hALUR : IsTauALUR E mode) {g : StrongDual ℝ E} {x₀ : E}
    (hg1 : ‖g‖ = 1) (hx₀1 : ‖x₀‖ = 1) (hgx₀ : g x₀ = 1)
    {u : ℕ → E} (hu_ball : ∀ n, ‖u n‖ ≤ 1) (hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 1)) :
    TendstoTau mode u x₀ := by
  let alt : ℕ → E := fun n ↦ if Even n then u (n / 2) else x₀
  obtain ⟨w', hw'⟩ := hALUR g (mem_normAttainingDuals_iff.mpr ⟨hg1, x₀, hx₀1, hgx₀⟩) alt
    (fun n ↦ by dsimp [alt]; split_ifs; exacts [hu_ball (n / 2), hx₀1.le])
    (Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgu ε hε
      refine ⟨2 * N, fun n hn ↦ ?_⟩; dsimp [alt]; split_ifs
      · exact hN (n / 2) (by omega)
      · simpa [hgx₀] using hε)
  have hsub (step : ℕ → ℕ) (hmono : StrictMono step) (y : E) (hval : ∀ k, alt (step k) = y) :
      TendstoTau mode (fun _ ↦ y) w' := by
    have h1 : TendstoTau mode (fun k ↦ alt (step k)) w' := by
      cases mode <;> exact hw'.comp hmono.tendsto_atTop
    rwa [show (fun k ↦ alt (step k)) = fun _ ↦ y from funext hval] at h1
  have heven : TendstoTau mode u w' := by
    have h1 : TendstoTau mode (fun k ↦ alt (2 * k)) w' := by
      have h2mono : StrictMono (fun k ↦ 2 * k) :=
        fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by norm_num : 0 < 2)
      cases mode <;> exact hw'.comp h2mono.tendsto_atTop
    rwa [show (fun k ↦ alt (2 * k)) = u from funext fun k ↦ by simp [alt]] at h1
  have hodd := hsub (fun k ↦ 2 * k + 1)
    (fun _ _ h ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by norm_num : 0 < 2)) 1)
    x₀ (fun k ↦ by simp [alt])
  exact tendstoTau_unique_limit hodd (tendstoTau_of_tendsto_norm mode tendsto_const_nhds) ▸ heven

/-- **Bandyopadhyay–Li–Lin–Narayana (2008, Theorem 2.11)**: a Banach space $E$ is $\tau$-ALUR if
and only if every proximinal nonempty closed convex subset of $E$ is approximatively
$\tau$-compact and Chebyshev. -/
theorem bandyopadhyayLiLinNarayanaThm211 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (mode : TopologyMode) : BandyopadhyayLiLinNarayanaThm211 E mode := by
  constructor
  · intro hALUR V hV hprox
    have hconv_seq (x : E) {p : E} (hp : p ∈ NormedSpace.metricProjSet V x)
        {v : ℕ → E} (hvV : ∀ n, v n ∈ V)
        (hlim : Tendsto (fun n ↦ ‖x - v n‖) atTop (𝓝 (infDist x V))) : TendstoTau mode v p := by
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := V)) with hd0 | hd_pos
      · have hxp_norm : ‖x - p‖ = 0 := by simpa [← hd0, dist_eq_norm] using hp.2
        have hxp : p = x := (sub_eq_zero.mp (norm_eq_zero.mp hxp_norm)).symm
        have hlim0 : Tendsto (fun n ↦ ‖x - v n‖) atTop (𝓝 0) := hlim.trans (by rw [← hd0])
        obtain ⟨p₀, hp₀_lim⟩ := cauchySeq_tendsto_of_complete (u := v) <|
          Metric.cauchySeq_iff.mpr fun ε hε ↦ by
            obtain ⟨N, hN⟩ := eventually_atTop.mp
              (((tendsto_iff_dist_tendsto_zero (f := fun n ↦ ‖x - v n‖)).mp hlim0).eventually
                (Iio_mem_nhds (half_pos hε)))
            refine ⟨N, fun m hm n hn ↦ ?_⟩
            have hm' : ‖x - v m‖ < ε / 2 := by simpa [Real.dist_eq] using hN m hm
            have hn' : ‖x - v n‖ < ε / 2 := by simpa [Real.dist_eq] using hN n hn
            rw [dist_eq_norm (a := v m) (b := v n)]
            calc ‖v m - v n‖ = ‖(x - v n) - (x - v m)‖ := by congr 1; abel
              _ ≤ ‖x - v n‖ + ‖x - v m‖ := norm_sub_le _ _
              _ < ε := by linarith
        have hp₀_eq : p₀ = x := (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique
          (((continuous_const.sub continuous_id).norm.tendsto p₀).comp hp₀_lim) hlim0))).symm
        exact (hp₀_eq.trans hxp.symm) ▸ tendstoTau_of_tendsto_norm mode hp₀_lim
      · set d : ℝ := infDist x V
        obtain ⟨f, c, hf_ball, hf_V⟩ := geometric_hahn_banach_open (convex_ball x d)
          Metric.isOpen_ball hV.2.2 (Set.disjoint_left.mpr fun u hu huV ↦ by
            rw [Metric.mem_ball, dist_comm] at hu
            have hle := Metric.infDist_le_dist_of_mem (x := x) huV
            dsimp [d] at hu; linarith)
        have hf_cball : ∀ z ∈ Metric.closedBall x d, f z ≤ c := fun z hz ↦
          le_of_forall_pos_le_add fun ε hε ↦ by
            let δ : ℝ := min (1 / 2) (ε / (|f z - f x| + 1))
            have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
            have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
            let u : E := (1 - (1 - δ)) • x + (1 - δ) • z
            have hfu : f u < c := hf_ball u <| by
              rw [Metric.mem_ball, dist_eq_norm,
                show u - x = (1 - δ) • (z - x) by dsimp [u]; module,
                norm_smul_of_nonneg (by linarith)]
              exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz)
                (by linarith)).trans_lt
                ((mul_lt_mul_of_pos_right (by linarith) hd_pos).trans_eq (one_mul d))
            have hfu_eq : f u = f z - δ * (f z - f x) := by
              dsimp [u]; simp only [map_add, map_smul, smul_eq_mul]; ring
            have hgap : δ * (f z - f x) ≤ ε := (mul_le_mul_of_nonneg_left (le_abs_self _)
              hδ_pos.le).trans ((mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _)
                (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))
            linarith
        have hpx_norm : ‖p - x‖ = d := by rw [norm_sub_rev, ← dist_eq_norm]; exact hp.2
        have hfp : f p = c :=
          le_antisymm (hf_cball p (mem_closedBall_iff_norm.mpr hpx_norm.le)) (hf_V p hp.1)
        have hfx_lt : f x < c := hf_ball x (Metric.mem_ball_self hd_pos)
        let u₀ : E := d⁻¹ • (p - x)
        have hu₀1 : ‖u₀‖ = 1 := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr hd_pos.le), hpx_norm, inv_mul_cancel₀ hd_pos.ne']
        have hf_norm : ‖f‖ = (c - f x) / d := by
          refine le_antisymm (f.opNorm_le_bound (by positivity) fun w ↦ ?_) ?_
          · by_cases hw0 : w = 0
            · simp [hw0]
            · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
              have hside (s : ℝ) (hs : |s| = 1) : s * f w ≤ (c - f x) / d * ‖w‖ := by
                have hfz := hf_cball (x + (s * (d / ‖w‖)) • w) <| by
                  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                    abs_mul, hs, one_mul, abs_of_pos (by positivity), div_mul_cancel₀ _ hw_pos.ne']
                simp only [map_add, map_smul, smul_eq_mul] at hfz
                have h1 : d * (s * f w) ≤ (c - f x) * ‖w‖ :=
                  (by field_simp [hw_pos.ne'] : d * (s * f w) = ((s * (d / ‖w‖)) * f w) * ‖w‖)
                    ▸ mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
                rw [show s * f w = (d * (s * f w)) / d by field_simp [hd_pos.ne'],
                  div_eq_inv_mul, div_eq_inv_mul]
                linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_pos.le)]
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨by have := hside (-1) (by norm_num); linarith, by simpa using hside 1 abs_one⟩
          · exact (show f u₀ = (c - f x) / d by
              simp [u₀, map_smul, map_sub, hfp, div_eq_inv_mul]) ▸
              (le_abs_self _).trans ((f.le_opNorm u₀).trans (by rw [hu₀1, mul_one]))
        have hf_pos : 0 < ‖f‖ := by rw [hf_norm]; positivity
        let g : StrongDual ℝ E := ‖f‖⁻¹ • f
        have hg1 : ‖g‖ = 1 := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
        have hgu₀ : g u₀ = 1 := by
          rw [show g u₀ = ‖f‖⁻¹ * (d⁻¹ * (f p - f x)) by
            dsimp [g, u₀]; simp [map_sub, smul_eq_mul]; ring, hfp, hf_norm]
          field_simp [hd_pos.ne', (sub_pos.mpr hfx_lt).ne']
        let r : ℕ → ℝ := fun n ↦ max ‖v n - x‖ d; let u : ℕ → E := fun n ↦ (r n)⁻¹ • (v n - x)
        have hr_pos (n : ℕ) : 0 < r n := lt_of_lt_of_le hd_pos (le_max_right _ _)
        have hu_ball (n : ℕ) : ‖u n‖ ≤ 1 := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr (hr_pos n).le), inv_mul_le_iff₀ (hr_pos n),
            mul_one]; exact le_max_left _ _
        have hr_lim : Tendsto r atTop (𝓝 d) := by
          simpa [r, max_self] using
            (hlim.congr fun n ↦ norm_sub_rev x (v n)).max (tendsto_const_nhds (x := d))
        have hgu_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 1) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ (r n)⁻¹ * d)
            (h := fun _ ↦ 1) (by simpa [inv_mul_cancel₀ hd_pos.ne'] using
              (hr_lim.inv₀ hd_pos.ne').mul (tendsto_const_nhds (x := d)))
            tendsto_const_nhds (fun n ↦ ?_) fun n ↦ (le_abs_self _).trans
              ((g.le_opNorm (u n)).trans (by rw [hg1, one_mul]; exact hu_ball n))
          have hfv : c ≤ f (v n) := hf_V (v n) (hvV n)
          have hgv : d ≤ g (v n - x) := by
            rw [show g (v n - x) = ‖f‖⁻¹ * (f (v n) - f x) by
              dsimp [g]; simp [map_sub, smul_eq_mul]; ring,
              hf_norm, inv_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hfx_lt)]
            nlinarith
          simp only [u, map_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hgv (inv_nonneg.mpr (hr_pos n).le)
        have hu_tau := tendstoTau_smul mode hr_lim
          (tendstoTau_eq_of_isTauALUR hALUR hg1 hu₀1 hgu₀ hu_ball hgu_lim)
        rw [show v = fun n ↦ x + r n • u n from funext fun n ↦ by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (hr_pos n).ne', one_smul, add_sub_cancel],
          show p = x + d • u₀ by
            dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]]
        cases mode
        · rw [tendstoTau_norm_iff] at hu_tau ⊢; exact tendsto_const_nhds.add hu_tau
        · rw [tendstoTau_weak_iff] at hu_tau ⊢; simp only [map_add]
          exact tendsto_const_nhds.add hu_tau
    refine ⟨fun x v hvV hlim ↦ ?_, NormedSpace.isChebyshev_iff_isProximinal_and_subsingleton.mpr
      ⟨hprox, fun x p' hp' q hq ↦ ?_⟩⟩
    · obtain ⟨p, hp⟩ := hprox x; exact ⟨p, hp.1, id, strictMono_id, hconv_seq x hp hvV hlim⟩
    · exact tendstoTau_unique_limit
        (hconv_seq x hp' (fun _ ↦ hq.1) (by simpa [dist_eq_norm] using hq.2))
        (tendstoTau_of_tendsto_norm mode tendsto_const_nhds)
  · intro h f hf u hu_ball hfu
    rw [mem_normAttainingDuals_iff] at hf; obtain ⟨hf1, x₀, hx₀1, hfx₀⟩ := hf
    let V : Set E := {y : E | f y = 1}; have hx₀V : x₀ ∈ V := hfx₀
    have hV_cc : V ∈ NonemptyClosedConvexSets E :=
      ⟨⟨x₀, hx₀V⟩, isClosed_singleton.preimage f.continuous, fun y₁ hy₁ y₂ hy₂ a b _ _ hab ↦ by
        simp only [V, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hy₁ hy₂ ⊢
        rw [hy₁, hy₂]; linear_combination hab⟩
    have hinf0 : infDist 0 V = 1 := le_antisymm
      ((Metric.infDist_le_dist_of_mem hx₀V).trans_eq (by simp [dist_eq_norm, hx₀1]))
      ((Metric.le_infDist ⟨x₀, hx₀V⟩).mpr fun y hy ↦ by
        rw [dist_zero_left]; exact (show (1 : ℝ) = f y from hy.symm) ▸
          (le_abs_self _).trans ((f.le_opNorm y).trans (by rw [hf1, one_mul])))
    have hx₀_proj : x₀ ∈ NormedSpace.metricProjSet V 0 :=
      ⟨hx₀V, by simp [dist_eq_norm, hx₀1, hinf0]⟩
    have hV_prox : NormedSpace.IsProximinal V := fun z ↦
      ⟨z + (1 - f z) • x₀, (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨x₀, hx₀V⟩).mpr
        ⟨by simp [V, map_add, map_smul, hfx₀], fun y hy ↦ by
          rw [dist_eq_norm, dist_eq_norm, show z - (z + (1 - f z) • x₀) = -(1 - f z) • x₀ by module,
            norm_smul, Real.norm_eq_abs, abs_neg, hx₀1, mul_one,
            show 1 - f z = f (y - z) by simp [map_sub, show f y = 1 from hy]]
          exact (f.le_opNorm (y - z)).trans (by rw [hf1, one_mul, norm_sub_rev])⟩⟩
    obtain ⟨hcompact, hcheb⟩ := h V hV_cc hV_prox; obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hfu.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let v : ℕ → E := fun n ↦ (f (u (n + N)))⁻¹ • u (n + N)
    have hpos (n : ℕ) : 0 < f (u (n + N)) :=
      lt_trans (by norm_num) (hN (n + N) (Nat.le_add_left N n))
    have hvV (n : ℕ) : v n ∈ V := by simp [V, v, map_smul, inv_mul_cancel₀ (hpos n).ne']
    have hv_lim_dist : Tendsto (fun n ↦ ‖(0 : E) - v n‖) atTop (𝓝 (infDist 0 V)) := by
      rw [hinf0]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hfu.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero)
        (fun n ↦ ?_) fun n ↦ ?_
      · rw [zero_sub, norm_neg]; exact (show (1 : ℝ) = f (v n) from (hvV n).symm) ▸
          (le_abs_self _).trans ((f.le_opNorm (v n)).trans (by rw [hf1, one_mul]))
      · rw [zero_sub, norm_neg, norm_smul_of_nonneg (inv_nonneg.mpr (hpos n).le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (hpos n).le) (hu_ball (n + N))
    have hv_x₀ : TendstoTau mode v x₀ := by
      have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoTau mode (v ∘ φ ∘ ψ) x₀ := fun φ hφ ↦ by
        obtain ⟨y₀, hy₀V, ψ, hψ, hlim_y₀⟩ := hcompact 0 (v ∘ φ) (fun k ↦ hvV (φ k))
          (hv_lim_dist.comp hφ.tendsto_atTop)
        have hy₀_norm : ‖y₀‖ ≤ 1 := le_of_forall_pos_le_add fun ε hε ↦ by
          have hlim1 : Tendsto (fun k ↦ ‖v (φ (ψ k))‖) atTop (𝓝 1) := by
            simpa [hinf0, Function.comp_def] using hv_lim_dist.comp (hφ.comp hψ).tendsto_atTop
          obtain ⟨K, hK⟩ := eventually_atTop.mp
            (hlim1.eventually (Iio_mem_nhds (lt_add_of_pos_right (1 : ℝ) hε)))
          simpa using mem_of_isClosedTau_of_tendstoTau (isClosedTau_of_isClosed_of_convex mode
              (Metric.isClosed_closedBall (x := (0 : E)) (ε := 1 + ε))
              (convex_closedBall (0 : E) (1 + ε)))
            (fun k ↦ Metric.mem_closedBall.mpr
              (by rw [dist_zero_right]; exact (hK (k + K) (Nat.le_add_left K k)).le))
            ((tendstoTau_add_nat mode K).mpr hlim_y₀)
        exact ⟨ψ, hψ, (hcheb 0).unique ⟨hy₀V, le_antisymm
          (by simpa [dist_zero_left, hinf0] using hy₀_norm) (Metric.infDist_le_dist_of_mem hy₀V)⟩
          hx₀_proj ▸ hlim_y₀⟩
      cases mode <;> exact tendsto_of_subseq_conv hsub
    refine ⟨x₀, (tendstoTau_add_nat mode N).mp ?_⟩
    rw [show (fun n ↦ u (n + N)) = fun n ↦ f (u (n + N)) • v n from funext fun n ↦ by
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (hpos n).ne', one_smul]]
    simpa using tendstoTau_smul mode (hfu.comp (tendsto_add_atTop_nat N)) hv_x₀

private lemma isProximinal_diagSet_of_hasRestrictedFCenterProp
    {X : Type*} [NormedAddCommGroup X]
    {V : Set X} (hrcp : HasRestrictedFCenterProp V (NonemptyFiniteSets X) familyScmn)
    {N : ℕ} (hN : 0 < N) {γ : (Fin N → ℝ) → ℝ} (hγ : IsMonotoneStrictConvexRnNorm γ) :
    @NormedSpace.IsProximinal (GammaLp N γ X)
      (by have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩; infer_instance)
      (GammaLp.diagSet N γ V) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
  intro x; let F : Set X := Set.range x.toFun; have hF_fin : F.Finite := Set.finite_range x.toFun
  let s : Fin N → F := fun i ↦ ⟨x.toFun i, ⟨i, rfl⟩⟩
  obtain ⟨v, hv⟩ := hrcp F ⟨⟨x.toFun 0, ⟨0, rfl⟩⟩, hF_fin⟩ hF_fin.isBounded (gammaFn γ s)
    ⟨N, γ, s, hN, fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩, hγ, rfl⟩
  refine ⟨GammaLp.diagElem γ v, ?_⟩
  have hm := (mem_restrictedCent_gammaFn_iff hF_fin.isBounded s V v).mp hv
  rwa [show GammaLp.ofFun (fun i ↦ (s i : X)) = x from GammaLp.ext fun _ ↦ rfl] at hm

/-- Forward implication `(a) → (b)` of **Theorem 3.6**: if a Banach space $X$ is $\tau$-ALUR,
then for every $V \in \mathcal{CC}(X)$ such that $(X, V, \mathcal{F}(X))$ has
$\mathscr{F}_{scmn}$-rcp, $(X, V, \mathcal{F}(X))$ has $\tau$-$\mathscr{F}_{scmn}$-SACP and
$\mathrm{Cent}_V^\gamma(F)$ is a singleton for every $F \in \mathcal{F}(X)$ of size $N$
and every strictly convex monotone norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$. -/
theorem isTauALUR_imp_hasTauFSACP_scmn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {mode : TopologyMode} (hALUR : IsTauALUR X mode)
    {V : Set X} (hV : V ∈ NonemptyClosedConvexSets X)
    (hrcp : HasRestrictedFCenterProp V (NonemptyFiniteSets X) familyScmn) :
    HasTauFSACP mode V (NonemptyFiniteSets X) familyScmn ∧
      ∀ (F : Set X) (hF : IsBounded F) (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (e : Fin N ≃ F),
        0 < N → IsMonotoneStrictConvexRnNorm γ →
          ∃! v : X, v ∈ restrictedCent V (gammaFn γ e) hF := by
  have hT2 := hasTauFSACP_gammaFamily_iff (X := X) (V := V) mode
    (fun _ γ ↦ IsMonotoneStrictConvexRnNorm γ) (fun _ _ h ↦ ⟨h.1, h.2.1⟩)
  have hdiag (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (hN : 0 < N) (hγ : IsMonotoneStrictConvexRnNorm γ) :
      let _ : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
      IsApproxTauCompact mode (GammaLp.diagSet N γ V) ∧
        NormedSpace.IsChebyshev (GammaLp.diagSet N γ V) := by
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
    have : CompleteSpace (GammaLp N γ X) := completeSpace_gammaLp; obtain ⟨v₀, hv₀V⟩ := hV.1
    exact ((bandyopadhyayLiLinNarayanaThm211 (GammaLp N γ X) mode).mp
      (isTauALUR_gammaLp hALUR hN hγ.2.2)) (GammaLp.diagSet N γ V)
      ⟨⟨GammaLp.diagElem γ v₀, v₀, hv₀V, rfl⟩, isClosed_diagSet hV.2.1, convex_diagSet hV.2.2⟩
      (isProximinal_diagSet_of_hasRestrictedFCenterProp hrcp hN hγ)
  refine ⟨hT2.1.mpr fun N γ _ hN hγ ↦ (hdiag N γ hN hγ).1, fun F hF N γ e hN hγ ↦ ?_⟩
  have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
  exact (hT2.2 F hF N γ e hN hγ).mpr ((hdiag N γ hN hγ).2 _)

/-- Reverse implication `(b) → (c)` of **Theorem 3.6** on any nonempty closed convex set `V`
satisfying $\mathscr{F}_{scmn}$-rcp. -/
theorem isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_scmn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mode : TopologyMode} {V : Set X} (hVne : V.Nonempty)
    (hsacp : HasTauFSACP mode V (NonemptyFiniteSets X) familyScmn)
    (hcent : ∀ (F : Set X) (hF : IsBounded F) (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (e : Fin N ≃ F),
      0 < N → IsMonotoneStrictConvexRnNorm γ →
        ∃! v : X, v ∈ restrictedCent V (gammaFn γ e) hF) :
    IsApproxTauCompact mode V ∧ NormedSpace.IsChebyshev V := by
  have hγ₁ := isMonotoneStrictConvexRnNorm_absFin1Norm
  have : IsMonotoneRnNorm absFin1Norm := ⟨hγ₁.1, hγ₁.2.1⟩
  let φ₁ (x₀ : X) := gammaFn absFin1Norm (singletonFin1Equiv x₀)
  have hgen (x₀ v : X) : genRadius (φ₁ x₀) v isBounded_singleton = dist x₀ v := by
    dsimp only [φ₁]; rw [genRadius_gammaFn_eq_norm, GammaLp.norm_def, dist_eq_norm, norm_sub_rev]
    simp [absFin1Norm, singletonFin1Equiv, abs_norm]
  have hrad (x₀ : X) : restrictedRad V (φ₁ x₀) isBounded_singleton = infDist x₀ V := by
    have : Nonempty V := hVne.to_subtype
    rw [restrictedRad_def, Metric.infDist_eq_iInf,
      show ((fun v : X ↦ genRadius (φ₁ x₀) v isBounded_singleton) '' V) =
        Set.range (fun v : V ↦ dist x₀ (v : X)) from by ext r; simp [hgen], sInf_range]
  refine ⟨fun x₀ v hvV hlim ↦ hsacp {x₀} ⟨⟨x₀, rfl⟩, Set.finite_singleton x₀⟩
    isBounded_singleton (φ₁ x₀) ⟨1, absFin1Norm, singletonFin1Equiv x₀, zero_lt_one,
      (singletonFin1Equiv x₀).surjective, hγ₁, rfl⟩ v hvV
    (hrad x₀ ▸ hlim.congr fun n ↦ by rw [hgen, dist_eq_norm]), fun x₀ ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀_uniq⟩ := hcent {x₀} isBounded_singleton 1 absFin1Norm
    (singletonFin1Equiv x₀) zero_lt_one hγ₁
  exact ⟨v₀, by dsimp only; rw [NormedSpace.mem_metricProjSet_iff, ← hgen, ← hrad]; exact hv₀,
    fun v hv ↦ hv₀_uniq v (by dsimp only; rw [mem_restrictedCent_iff, hgen, hrad]; exact hv)⟩

/-- **Theorem 3.6** (full 3-way equivalence in reflexive Banach spaces): for a reflexive Banach
space $X$, $\tau$-ALUR is equivalent to $\tau$-$\mathscr{F}_{scmn}$-SACP with singleton
restricted centers on closed convex sets, and to approximative $\tau$-compactness plus the
Chebyshev property for proximinal closed convex subsets. Here `(a) → (b)` and `(a) ↔ (c)` hold
for all Banach spaces, while reflexivity supplies $\mathscr{F}_{scmn}$-rcp in `(b) → (c)`. -/
theorem isTauALUR_tfae_of_reflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (mode : TopologyMode) :
    List.TFAE
      [ IsTauALUR X mode,
        ∀ V ∈ NonemptyClosedConvexSets X,
          HasRestrictedFCenterProp V (NonemptyFiniteSets X) familyScmn →
            HasTauFSACP mode V (NonemptyFiniteSets X) familyScmn ∧
            ∀ (F : Set X) (hF : IsBounded F) (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (e : Fin N ≃ F),
              0 < N → IsMonotoneStrictConvexRnNorm γ →
                ∃! v : X, v ∈ restrictedCent V (gammaFn γ e) hF,
        ∀ V ∈ NonemptyClosedConvexSets X, NormedSpace.IsProximinal V →
          IsApproxTauCompact mode V ∧ NormedSpace.IsChebyshev V ] := by
  tfae_have 1 ↔ 3 := bandyopadhyayLiLinNarayanaThm211 X mode
  tfae_have 1 → 2 := fun hALUR V hV hrcp ↦ isTauALUR_imp_hasTauFSACP_scmn hALUR hV hrcp
  tfae_have 2 → 3 := fun h2 V hV _ ↦ by
    have hrcp : HasRestrictedFCenterProp V (NonemptyFiniteSets X) familyScmn := by
      intro F _ hF f hf; obtain ⟨N, γ, s, hN, _, hγ, rfl⟩ := hf
      have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
      have : CompleteSpace (GammaLp N γ X) := completeSpace_gammaLp
      let pair := GammaLp.gammaDualPair (X := X) γ
      let Ψ (i : Fin N) (Λ : StrongDual ℝ (StrongDual ℝ (GammaLp N γ X))) :
          StrongDual ℝ (StrongDual ℝ X) :=
        Λ.comp (pair.toLinearIsometry.toContinuousLinearMap.comp
          (GammaLp.singleCoord (dualRnNorm γ) i))
      obtain ⟨v₀, hv₀V⟩ := hV.1
      have hD_prox := NormedSpace.isProximinal_of_surjective_inclusionInDoubleDual
        (s := GammaLp.diagSet N γ V) (fun Λ ↦ by
          choose x hx using fun i ↦ hrefl (Ψ i Λ)
          refine ⟨GammaLp.ofFun x, ContinuousLinearMap.ext fun Φ ↦ ?_⟩
          let g := pair.symm Φ; have hg : pair g = Φ := pair.apply_symm_apply Φ
          let pairLin : GammaLp N (dualRnNorm γ) (StrongDual ℝ X) →ₗ[ℝ]
              StrongDual ℝ (GammaLp N γ X) := pair.toLinearEquiv.toLinearMap
          calc NormedSpace.inclusionInDoubleDual ℝ (GammaLp N γ X) (GammaLp.ofFun x) Φ =
                pair g (GammaLp.ofFun x) := by rw [hg]; rfl
            _ = ∑ i : Fin N, Ψ i Λ (g.toFun i) := (GammaLp.gammaDualPair_apply γ g _).trans
                (Finset.sum_congr rfl fun i _ ↦ by rw [← hx i]; rfl)
            _ = Λ (pairLin (∑ i : Fin N, GammaLp.singleCoord (dualRnNorm γ) i (g.toFun i))) := by
                rw [map_sum pairLin, map_sum Λ]; rfl
            _ = Λ Φ := by
                have hsum_g : ∑ i : Fin N, GammaLp.singleCoord (dualRnNorm γ) i
                    (GammaLp.coordProj (dualRnNorm γ) i g) = g :=
                  GammaLp.sum_singleCoord_coordProj (dualRnNorm γ) g
                change Λ (pairLin (∑ i : Fin N, GammaLp.singleCoord (dualRnNorm γ) i
                  (GammaLp.coordProj (dualRnNorm γ) i g))) = Λ Φ
                rw [hsum_g]; exact congrArg Λ hg)
        ⟨GammaLp.diagElem γ v₀, v₀, hv₀V, rfl⟩ (isClosed_diagSet hV.2.1) (convex_diagSet hV.2.2)
      obtain ⟨_, ⟨v, hvV, rfl⟩, hv_dist⟩ := hD_prox (GammaLp.ofFun (fun i ↦ (s i : X)))
      refine ⟨v, (mem_restrictedCent_gammaFn_iff hF s V v).mpr ?_⟩
      rw [NormedSpace.mem_metricProjSet_iff]; exact ⟨⟨v, hvV, rfl⟩, hv_dist⟩
    obtain ⟨hsacp, hcent⟩ := h2 V hV hrcp
    exact isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_scmn hV.1 hsacp hcent
  tfae_finish
end Theorem3_6
/-! ### Theorem 3.7: Weighted $\tau$-SACP in $\tau$-CLUR spaces -/
section Theorem3_7

private lemma weightedFn_nonneg {α : Type*} {F : Set α} (hF : F.Nonempty)
    (ρ φ : BoundedNonnegFn F) : 0 ≤ weightedFn ρ φ := by
  obtain ⟨t₀, ht₀⟩ := hF; obtain ⟨Mρ, hMρ⟩ := ρ.bddAbove; obtain ⟨Mφ, hMφ⟩ := φ.bddAbove
  have hbdd : BddAbove (range fun t : F ↦ ρ t * φ t) := ⟨max Mρ 0 * max Mφ 0, by
    rintro _ ⟨t, rfl⟩; exact mul_le_mul ((hMρ (mem_range_self t)).trans (le_max_left _ _))
      ((hMφ (mem_range_self t)).trans (le_max_left _ _)) (φ.nonneg t) (le_max_right Mρ 0)⟩
  exact le_csSup_of_le hbdd (mem_range_self (⟨t₀, ht₀⟩ : F)) (mul_nonneg (ρ.nonneg _) (φ.nonneg _))
private lemma weightedRadius_le_of_mem {X : Type*} [NormedAddCommGroup X] {F : Set X}
    (hF_fin : F.Finite) (hF : IsBounded F) (ρ : BoundedNonnegFn F) (x : X) (t : F) :
    ρ t * ‖x - (t : X)‖ ≤ weightedRadius ρ x hF := by
  have : Finite F := hF_fin.to_subtype; exact le_csSup (finite_range _).bddAbove (mem_range_self t)
private lemma exists_weightedRadius_eq {X : Type*} [NormedAddCommGroup X] {F : Set X}
    (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F) (ρ : BoundedNonnegFn F) (x : X) :
    ∃ t : F, weightedRadius ρ x hF = ρ t * ‖x - (t : X)‖ := by
  have : Finite F := hF_fin.to_subtype; have : Nonempty F := hF_ne.to_subtype
  obtain ⟨_, ⟨t, rfl⟩, hmax⟩ :=
    (finite_range fun t : F ↦ ρ t * ‖x - (t : X)‖).isCompact.exists_isMaxOn
      (range_nonempty _) continuousOn_id
  exact ⟨t, le_antisymm (csSup_le (range_nonempty _) <| by rintro _ ⟨s, rfl⟩; exact hmax ⟨s, rfl⟩)
    (weightedRadius_le_of_mem hF_fin hF ρ x t)⟩
private lemma exists_infinite_pigeonhole {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ (c : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, f (φ k) = c := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have hc' : (f ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  have hstep (m : ℕ) : ∃ n ≥ m, f n = c := by
    by_contra! hall; refine hc' ((Set.finite_lt_nat m).subset fun n hn ↦ ?_)
    change n < m; by_contra! hge; exact hall n hge hn
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  exact ⟨c, φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep _).choose_spec.1,
    fun k ↦ by cases k <;> exact (hstep _).choose_spec.2⟩

/-- **Theorem 3.7**: Let $X$ be a $\tau$-CLUR Banach space, $V \in \mathcal{CC}(X)$, and
$\mathcal{G} = \{F \in \mathcal{F}(X) \mid \forall \rho \in \ell_\infty^+(F),
\mathrm{Cent}_V^\rho(F) \neq \emptyset\}$.
Then $(X, V, \mathcal{G})$ has weighted $\tau$-SACP (`HasWeightedTauSACP`, i.e., for every
nontrivial weight $\rho \in \ell_\infty^+(F)$ satisfying `∃ t : F, 0 < ρ t`). -/
theorem hasWeightedTauSACP_of_isTauCLUR {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mode : TopologyMode} (hCLUR : IsTauCLUR X mode) {V : Set X}
    (hV : V ∈ NonemptyClosedConvexSets X) :
    HasWeightedTauSACP mode V {F ∈ NonemptyFiniteSets X |
      ∀ (hF : IsBounded F) (ρ : BoundedNonnegFn F), (restrictedWeightedCent V ρ hF).Nonempty} := by
  rintro F ⟨⟨hF_ne, hF_fin⟩, hcent_all⟩ hF ρ ⟨s₀, hs₀⟩ v hvV hlim
  obtain ⟨v₀, hv₀V, hv₀_rad⟩ := hcent_all hF ρ; set R : ℝ := restrictedWeightedRad V ρ hF
  have hv₀_rad' : weightedRadius ρ v₀ hF = R := hv₀_rad
  have hV_tau_cl : IsClosedTau mode V := isClosedTau_of_isClosed_of_convex mode hV.2.1 hV.2.2
  rcases eq_or_lt_of_le (hv₀_rad' ▸ weightedFn_nonneg hF_ne ρ (distProfile v₀ hF) : 0 ≤ R) with
    hR0 | hR_pos
  · have hmul_zero : Tendsto (fun n ↦ ρ s₀ * ‖v n - (s₀ : X)‖) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ mul_nonneg (ρ.nonneg s₀) (norm_nonneg _))
        (fun n ↦ weightedRadius_le_of_mem hF_fin hF ρ (v n) s₀) (by rwa [← hR0] at hlim)
    have hv_tau : TendstoTau mode v (s₀ : X) := tendstoTau_of_tendsto_norm mode
      (tendsto_iff_norm_sub_tendsto_zero.mpr
        (by simpa [hs₀.ne'] using hmul_zero.const_mul (ρ s₀)⁻¹))
    exact ⟨(s₀ : X), mem_of_isClosedTau_of_tendstoTau hV_tau_cl hvV hv_tau,
      id, strictMono_id, hv_tau⟩
  · let w : ℕ → X := fun n ↦ (2 : ℝ)⁻¹ • (v n + v₀)
    have hR_le_w (n : ℕ) : R ≤ weightedRadius ρ (w n) hF :=
      restrictedRad_le_genRadius (weightedFn_nonneg hF_ne ρ) hF <| by
        simpa [w, smul_add] using hV.2.2 (hvV n) hv₀V (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
    choose t ht using fun n ↦ exists_weightedRadius_eq hF_ne hF_fin hF ρ (w n)
    have : Finite F := hF_fin.to_subtype
    obtain ⟨t₀, φ, hφ_mono, hφ_t⟩ := exists_infinite_pigeonhole t
    have hw_eq (k : ℕ) : weightedRadius ρ (w (φ k)) hF = ρ t₀ * ‖w (φ k) - (t₀ : X)‖ := by
      rw [ht (φ k), hφ_t k]
    have hρt₀_pos : 0 < ρ t₀ := by
      by_contra! hle; have h1 := hR_le_w (φ 0)
      rw [hw_eq 0, le_antisymm hle (ρ.nonneg t₀), zero_mul] at h1; linarith
    let u₀ : X := (ρ t₀ / R) • (v₀ - (t₀ : X))
    let u : ℕ → X := fun k ↦ (ρ t₀ / R) • (v (φ k) - (t₀ : X))
    have hu₀_le : ‖u₀‖ ≤ 1 := by
      dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_one hR_pos, ← hv₀_rad']; exact weightedRadius_le_of_mem hF_fin hF ρ v₀ t₀
    have hu_le (k : ℕ) : ‖u k‖ ≤ R⁻¹ * weightedRadius ρ (v (φ k)) hF :=
      (by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring :
        ‖u k‖ = R⁻¹ * (ρ t₀ * ‖v (φ k) - (t₀ : X)‖)).trans_le (mul_le_mul_of_nonneg_left
          (weightedRadius_le_of_mem hF_fin hF ρ (v (φ k)) t₀) (inv_nonneg.mpr hR_pos.le))
    have hmid_ge (k : ℕ) : 1 ≤ ‖(2 : ℝ)⁻¹ • (u k + u₀)‖ := by
      rw [show (2 : ℝ)⁻¹ • (u k + u₀) = (ρ t₀ / R) • (w (φ k) - (t₀ : X)) by
          dsimp [u, u₀, w]; module,
        norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_le_div hR_pos,
        ← hw_eq k]; exact hR_le_w (φ k)
    have hmid_le (k : ℕ) :
        ‖(2 : ℝ)⁻¹ • (u k + u₀)‖ ≤ (2 : ℝ)⁻¹ * (R⁻¹ * weightedRadius ρ (v (φ k)) hF + ‖u₀‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hu_le k) le_rfl))
        (by positivity)
    have hlim_sub : Tendsto (fun k ↦ R⁻¹ * weightedRadius ρ (v (φ k)) hF) atTop (𝓝 1) := by
      simpa [R, inv_mul_cancel₀ hR_pos.ne'] using (hlim.comp hφ_mono.tendsto_atTop).const_mul R⁻¹
    have hu₀_norm : ‖u₀‖ = 1 := le_antisymm hu₀_le <| by
      linarith [ge_of_tendsto' (tendsto_const_nhds.mul (hlim_sub.add tendsto_const_nhds))
        fun k ↦ (hmid_ge k).trans (hmid_le k)]
    have hmid_lim : Tendsto (fun k ↦ ‖(2 : ℝ)⁻¹ • (u k + u₀)‖) atTop (𝓝 1) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul
        (hlim_sub.add (tendsto_const_nhds (x := ‖u₀‖)))
      rw [show (2 : ℝ)⁻¹ * (1 + ‖u₀‖) = 1 by rw [hu₀_norm]; norm_num] at hmul
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul hmid_ge hmid_le
    let c : ℕ → ℝ := fun k ↦ max ‖u k‖ 1; have hc_ge (k : ℕ) : 1 ≤ c k := le_max_right _ _
    have hc_pos (k : ℕ) : 0 < c k := lt_of_lt_of_le zero_lt_one (hc_ge k)
    have hc_lim : Tendsto c atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa [max_self] using hlim_sub.max (tendsto_const_nhds (x := (1 : ℝ))))
      hc_ge fun k ↦ max_le_max (hu_le k) le_rfl
    let u' : ℕ → X := fun k ↦ (c k)⁻¹ • u k; have hu'_ball (k : ℕ) : ‖u' k‖ ≤ 1 := by
      dsimp [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc_pos k).le),
        inv_mul_le_iff₀ (hc_pos k), mul_one]; exact le_max_left _ _
    have hmid'_lim : Tendsto (fun k ↦ ‖(2 : ℝ)⁻¹ • (u' k + u₀)‖) atTop (𝓝 1) := by
      have hdiff_zero : Tendsto (fun k ↦ ‖(2 : ℝ)⁻¹ • (u' k + u₀) - (2 : ℝ)⁻¹ • (u k + u₀)‖)
          atTop (𝓝 0) :=
        squeeze_zero (g := fun k ↦ c k - 1) (fun _ ↦ norm_nonneg _) (fun k ↦ by
          have hid : (2 : ℝ)⁻¹ • (u' k + u₀) - (2 : ℝ)⁻¹ • (u k + u₀) =
              ((2 : ℝ)⁻¹ * ((c k)⁻¹ - 1)) • u k := by dsimp [u']; module
          have h1 : (1 - (c k)⁻¹) * ‖u k‖ ≤ c k - 1 :=
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr
              (inv_le_one_of_one_le₀ (hc_ge k)))).trans_eq
              (by rw [sub_mul, one_mul, inv_mul_cancel₀ (hc_pos k).ne'])
          rw [hid, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
            abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ (hc_ge k))), neg_sub, mul_assoc]
          exact (mul_le_mul (by norm_num) h1
            (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hc_ge k))) (norm_nonneg _))
            zero_le_one).trans_eq (one_mul _))
          (by simpa using hc_lim.sub (tendsto_const_nhds (x := (1 : ℝ))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun k ↦ ‖(2 : ℝ)⁻¹ • (u k + u₀)‖ - ‖(2 : ℝ)⁻¹ • (u' k + u₀) - (2 : ℝ)⁻¹ • (u k + u₀)‖)
        (h := fun k ↦ ‖(2 : ℝ)⁻¹ • (u k + u₀)‖ + ‖(2 : ℝ)⁻¹ • (u' k + u₀) - (2 : ℝ)⁻¹ • (u k + u₀)‖)
        (by simpa using hmid_lim.sub hdiff_zero) (by simpa using hmid_lim.add hdiff_zero)
        (fun k ↦ by have h := norm_sub_norm_le ((2 : ℝ)⁻¹ • (u k + u₀)) ((2 : ℝ)⁻¹ • (u' k + u₀))
                    rw [norm_sub_rev] at h; linarith)
        (fun k ↦ by linarith [norm_sub_norm_le ((2 : ℝ)⁻¹ • (u' k + u₀)) ((2 : ℝ)⁻¹ • (u k + u₀))])
    obtain ⟨w_lim, _, ψ, hψ_mono, hψ_lim⟩ := hCLUR u₀ hu₀_norm u' hu'_ball hmid'_lim
    let v_lim : X := (R / ρ t₀) • w_lim + (t₀ : X)
    have hsmul := tendstoTau_smul mode
      ((tendsto_const_nhds (x := R / ρ t₀)).mul (hc_lim.comp hψ_mono.tendsto_atTop)) hψ_lim
    have hv_sub_lim : TendstoTau mode (v ∘ (φ ∘ ψ)) v_lim := by
      rw [show (v ∘ (φ ∘ ψ)) = fun k ↦ ((R / ρ t₀) * c (ψ k)) • u' (ψ k) + (t₀ : X) from
        funext fun k ↦ by
          dsimp only [Function.comp_def, u']
          rw [mul_smul (R / ρ t₀) (c (ψ k)), smul_smul (c (ψ k)),
            mul_inv_cancel₀ (hc_pos (ψ k)).ne', one_smul]
          dsimp only [u]
          rw [smul_smul, show (R / ρ t₀) * (ρ t₀ / R) = 1 by field_simp [hR_pos.ne', hρt₀_pos.ne'],
            one_smul, sub_add_cancel]]
      cases mode
      · rw [tendstoTau_norm_iff] at hsmul ⊢; simpa [v_lim] using hsmul.add tendsto_const_nhds
      · rw [tendstoTau_weak_iff] at hsmul ⊢
        simpa [v_lim, map_add] using hsmul.add tendsto_const_nhds
    exact ⟨v_lim, mem_of_isClosedTau_of_tendstoTau hV_tau_cl (fun k ↦ hvV (φ (ψ k))) hv_sub_lim,
      φ ∘ ψ, hφ_mono.comp hψ_mono, hv_sub_lim⟩
end Theorem3_7
/-! ### Theorem 3.8 and Corollary 3.9: $L$-embedded subspaces -/
section Theorem3_8_Corollary3_9

/-- Harmand–Werner–Werner (1993, Theorem IV.1.2): for an $L$-embedded subspace $Y$ of an
$L$-embedded Banach space $X$, the $L$-projection $P : X^{**} \to X^{**}$ onto $\iota_X(X)$ maps
the weak-$*$ closure of $\iota_X(Y)$ into $\iota_X(Y)$. -/
@[expose] def HarmandWernerWernerThmIV12 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X))
    (Y : Submodule ℝ X) : Prop :=
  ∀ Λ ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ X '' (toWeakSpace ℝ X '' (Y : Set X))),
    P (WeakDual.toStrongDual Λ) ∈
      LinearMap.range ((NormedSpace.inclusionInDoubleDual ℝ X).comp (Y.subtypeL)).toLinearMap

private lemma isLProjection_incl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ E)}
    (hP_proj : NormedSpace.IsLProjection (StrongDual ℝ (StrongDual ℝ E)) P)
    (hP_range : LinearMap.range P.toLinearMap =
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap) (x : E) :
    P (NormedSpace.inclusionInDoubleDual ℝ E x) = NormedSpace.inclusionInDoubleDual ℝ E x := by
  obtain ⟨Ξ, hΞ⟩ : NormedSpace.inclusionInDoubleDual ℝ E x ∈ LinearMap.range P.toLinearMap :=
    hP_range ▸ ⟨x, rfl⟩
  rw [← hΞ]; exact DFunLike.congr_fun hP_proj.mul_self Ξ
private lemma isLProjection_norm_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ E)}
    (hR_proj : NormedSpace.IsLProjection (StrongDual ℝ (StrongDual ℝ E)) R)
    (hR_range : LinearMap.range R.toLinearMap =
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap)
    (z : E) (Ξ : StrongDual ℝ (StrongDual ℝ E)) :
    ‖NormedSpace.inclusionInDoubleDual ℝ E z + (1 - R) Ξ‖ = ‖z‖ + ‖(1 - R) Ξ‖ := by
  set ιE := NormedSpace.inclusionInDoubleDual ℝ E; have hRz := isLProjection_incl hR_proj hR_range z
  have h1Rz : (1 - R) (ιE z) = 0 := by change ιE z - R _ = 0; rw [hRz, sub_self]
  have hRΞ : R ((1 - R) Ξ) = 0 := DFunLike.congr_fun hR_proj.isIdempotentElem.mul_one_sub_self Ξ
  have h1RΞ : (1 - R) ((1 - R) Ξ) = (1 - R) Ξ :=
    DFunLike.congr_fun hR_proj.isIdempotentElem.one_sub.eq Ξ
  have h := hR_proj.norm_eq (ιE z + (1 - R) Ξ)
  change _ = ‖R (ιE z + (1 - R) Ξ)‖ + ‖(1 - R) (ιE z + (1 - R) Ξ)‖ at h
  rwa [map_add R, map_add (1 - R), hRz, hRΞ, add_zero, h1Rz, h1RΞ, zero_add,
    show ‖ιE z‖ = ‖z‖ from (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map z] at h
private noncomputable def doubleDualDistProfile
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Set X} (hF_fin : F.Finite)
    (Λ : StrongDual ℝ (StrongDual ℝ X)) : BoundedNonnegFn F where
  toFun t := ‖Λ - NormedSpace.inclusionInDoubleDual ℝ X (t : X)‖
  nonneg' _ := norm_nonneg _
  bddAbove' := by have : Finite F := hF_fin.to_subtype; exact (finite_range _).bddAbove
private lemma isClosed_wstar_genRadiusDoubleDual_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCm F) (c : ℝ) :
    IsClosed {wΛ : WeakDual ℝ (StrongDual ℝ X) |
      genRadiusDoubleDual f (WeakDual.toStrongDual wΛ) hF ≤ c} := by
  have : Finite F := hF_fin.to_subtype; rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro wΛ₀ hwΛ₀; change ¬ genRadiusDoubleDual f (WeakDual.toStrongDual wΛ₀) hF ≤ c at hwΛ₀
  push Not at hwΛ₀; set Λ₀ := WeakDual.toStrongDual wΛ₀; set φ₀ := doubleDualDistProfile hF_fin Λ₀
  have hφ₀_val : c < f φ₀ := hwΛ₀; set R : ℝ := φ₀.supNorm + 1
  have hR : 0 ≤ R := by
    have := le_trans (φ₀.nonneg ⟨hF_ne.some, hF_ne.some_mem⟩)
      (φ₀.apply_le_supNorm ⟨hF_ne.some, hF_ne.some_mem⟩)
    dsimp [R]; linarith
  obtain ⟨L, _, hLip⟩ := lipschitzOn_bounded_of_mem_familyCm hF_ne hf hR
  have hL_nonneg : 0 ≤ L := by
    by_contra! hL
    have h0 : BoundedNonnegFn.supDist φ₀ φ₀ = 0 := le_antisymm
      ((BoundedNonnegFn.supDist_le_iff hF_ne _ _).mpr fun _ ↦ by simp)
      (BoundedNonnegFn.supDist_nonneg hF_ne _ _)
    have h1' := hLip (by dsimp [R]; linarith : φ₀.supNorm ≤ R) (by dsimp [R]; linarith)
    rw [h0, mul_zero] at h1'; linarith
  set δ : ℝ := min 1 ((f φ₀ - c) / (2 * (L + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  set ιX := NormedSpace.inclusionInDoubleDual ℝ X
  have happrox_t (t : F) : ∃ φ_t : StrongDual ℝ X, ‖φ_t‖ ≤ 1 ∧
      φ₀ t - δ / 2 < (Λ₀ - ιX (t : X)) φ_t := by
    by_cases h0 : Λ₀ - ιX (t : X) = 0
    · exact ⟨0, by simp, by simp [show φ₀ t = 0 by simp [φ₀, doubleDualDistProfile, ιX, h0], hδ]⟩
    · have hpos : 0 < φ₀ t := norm_pos_iff.mpr h0; by_contra! hall
      have hle : φ₀ t ≤ max (φ₀ t - δ / 2) 0 :=
        ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun φ ↦ by
          by_cases hφ : φ = 0
          · simp [hφ]
          · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ; let ψ := ‖φ‖⁻¹ • φ
            have hψ1 : ‖ψ‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le),
                inv_mul_cancel₀ hφ_pos.ne']
            have h1 := hall ψ hψ1; have h2 := hall (-ψ) (by simpa using hψ1)
            simp only [map_neg] at h2
            have habs : |(Λ₀ - ιX (t : X)) ψ| ≤ max (φ₀ t - δ / 2) 0 :=
              abs_le.mpr ⟨by linarith [le_max_left (φ₀ t - δ / 2) 0], h1.trans (le_max_left _ _)⟩
            calc ‖(Λ₀ - ιX (t : X)) φ‖ = ‖(Λ₀ - ιX (t : X)) (‖φ‖ • ψ)‖ := by
                  rw [show ‖φ‖ • ψ = φ by
                    dsimp [ψ]; rw [smul_smul, mul_inv_cancel₀ hφ_pos.ne', one_smul]]
              _ = ‖φ‖ * |(Λ₀ - ιX (t : X)) ψ| := by
                  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_pos.le]
              _ ≤ max (φ₀ t - δ / 2) 0 * ‖φ‖ :=
                  (mul_le_mul_of_nonneg_left habs (norm_nonneg φ)).trans_eq (mul_comm _ _)
      rcases le_max_iff.mp hle with hle1 | hle2 <;> linarith
  choose φ_t hφ_t_norm hφ_t_gt using happrox_t
  let U : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    ⋂ t : F, {wΛ | φ₀ t - δ / 2 < (WeakDual.toStrongDual wΛ - ιX (t : X)) (φ_t t)}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun t ↦ by
    have heq : {wΛ : WeakDual ℝ (StrongDual ℝ X) |
        φ₀ t - δ / 2 < (WeakDual.toStrongDual wΛ - ιX (t : X)) (φ_t t)} =
        (fun wΛ : WeakDual ℝ (StrongDual ℝ X) ↦ wΛ (φ_t t)) ⁻¹'
          Set.Ioi (φ₀ t - δ / 2 + ιX (t : X) (φ_t t)) := by
      ext wΛ; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
      change φ₀ t - δ / 2 < wΛ (φ_t t) - ιX (t : X) (φ_t t) ↔ _
      constructor <;> intro h <;> linarith
    rw [heq]; exact isOpen_Ioi.preimage (WeakDual.eval_continuous (φ_t t))
  refine Filter.mem_of_superset (hU_open.mem_nhds (mem_iInter.mpr hφ_t_gt)) fun wΛ hwΛU ↦ ?_
  rw [mem_iInter] at hwΛU; let ψ : BoundedNonnegFn F :=
    { toFun := fun t ↦ max (φ₀ t - δ / 2) 0, nonneg' := fun _ ↦ le_max_right _ _,
      bddAbove' := (finite_range _).bddAbove }
  have hψ_le_φ₀ : ψ ≤ φ₀ := fun t ↦ max_le (by linarith) (φ₀.nonneg t)
  have hψ_sup : ψ.supNorm ≤ R := (BoundedNonnegFn.supNorm_le_iff hF_ne ψ).mpr fun t ↦
    (hψ_le_φ₀ t).trans ((φ₀.apply_le_supNorm t).trans (by dsimp [R]; linarith))
  have hdist_le : BoundedNonnegFn.supDist ψ φ₀ ≤ δ / 2 :=
    (BoundedNonnegFn.supDist_le_iff hF_ne ψ φ₀).mpr fun t ↦ abs_le.mpr
      ⟨by have : φ₀ t - δ / 2 ≤ ψ t := le_max_left _ _; linarith, by linarith [hψ_le_φ₀ t]⟩
  have hfψ_gt : c < f ψ := by
    have h2 : f φ₀ - f ψ ≤ L * (δ / 2) := ((le_abs_self _).trans (abs_sub_comm (f ψ) (f φ₀) ▸
      hLip hψ_sup (by dsimp [R]; linarith : φ₀.supNorm ≤ R))).trans
      (mul_le_mul_of_nonneg_left hdist_le hL_nonneg)
    have hL_bound : L * (δ / 2) < f φ₀ - c := by
      have h3 : L * (δ / 2) ≤ (L + 1) * (((f φ₀ - c) / (2 * (L + 1))) / 2) := mul_le_mul
        (by linarith) (by linarith [min_le_right (1 : ℝ) ((f φ₀ - c) / (2 * (L + 1)))])
        (by positivity) (by positivity)
      rw [show (L + 1) * (((f φ₀ - c) / (2 * (L + 1))) / 2) = (f φ₀ - c) / 4 by
        field_simp; ring] at h3; linarith
    linarith
  have hψ_le_gen : ψ ≤ doubleDualDistProfile hF_fin (WeakDual.toStrongDual wΛ) := fun t ↦
    max_le ((le_of_lt (hwΛU t)).trans (((le_abs_self _).trans ((WeakDual.toStrongDual wΛ -
      ιX (t : X)).le_opNorm _)).trans (mul_le_of_le_one_right (norm_nonneg _) (hφ_t_norm t))))
      (norm_nonneg _)
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]; exact hfψ_gt.trans_le (hf.2.2 hψ_le_gen)

private lemma wstar_closure_seq_mem_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X}
    {P : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X)}
    (hP_proj : NormedSpace.IsLProjection (StrongDual ℝ (StrongDual ℝ X)) P)
    (hP_range : LinearMap.range P.toLinearMap =
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)
    (hHWW_P : HarmandWernerWernerThmIV12 P Y)
    {F : Set X} (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCwmc F)
    {y : ℕ → X} (hyY : ∀ n, y n ∈ Y)
    (hlim : Tendsto (fun n ↦ genRadius f (y n) hF) atTop (𝓝 (restrictedRad (Y : Set X) f hF))) :
    closure (NormedSpace.inclusionInDoubleDualWeak ℝ X '' (toWeakSpace ℝ X '' Set.range y)) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ X) := by
  intro wΛ hwΛ; set ιX := NormedSpace.inclusionInDoubleDual ℝ X; set Λ := WeakDual.toStrongDual wΛ
  obtain ⟨y₀, hy₀⟩ := hHWW_P wΛ
    (closure_mono (image_mono (image_mono (by rintro _ ⟨n, rfl⟩; exact hyY n))) hwΛ)
  have hΛ_eq : Λ = P Λ := by
    by_cases hwΛS : wΛ ∈ NormedSpace.inclusionInDoubleDualWeak ℝ X ''
        (toWeakSpace ℝ X '' Set.range y)
    · obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩ := hwΛS
      exact (isLProjection_incl hP_proj hP_range (y n)).symm
    · have hgen_le : genRadiusDoubleDual f Λ hF ≤ restrictedRad (Y : Set X) f hF :=
        le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
            (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))
          let F_init : Set (WeakDual ℝ (StrongDual ℝ X)) :=
            (fun n : Fin N₀ ↦ NormedSpace.inclusionInDoubleDualWeak ℝ X
              (toWeakSpace ℝ X (y n))) '' Set.univ
          have hwΛ_not_init : wΛ ∉ F_init := by
            rintro ⟨n, _, rfl⟩; exact hwΛS ⟨toWeakSpace ℝ X (y n), ⟨y n, ⟨n, rfl⟩, rfl⟩, rfl⟩
          let S_tail : Set (WeakDual ℝ (StrongDual ℝ X)) :=
            (fun n : ℕ ↦ NormedSpace.inclusionInDoubleDualWeak ℝ X
              (toWeakSpace ℝ X (y n))) '' {n | N₀ ≤ n}
          refine ((isClosed_wstar_genRadiusDoubleDual_le hF_ne hF_fin hF
            (familyCmc_subset_familyCm (familyCwmc_subset_familyCmc hf))
            (restrictedRad (Y : Set X) f hF + ε)).closure_subset_iff (s := S_tail)).mpr
            (by rintro _ ⟨n, hn, rfl⟩; change genRadiusDoubleDual f (ιX (y n)) hF ≤ _
                rw [genRadiusDoubleDual_apply_inclusion]; exact (hN₀ n hn).le)
            (by rw [_root_.mem_closure_iff] at hwΛ ⊢; intro U hU hwΛU
                obtain ⟨z, hzU, hzS⟩ := hwΛ (U \ F_init)
                  (hU.sdiff (Set.toFinite F_init).isClosed) ⟨hwΛU, hwΛ_not_init⟩
                rcases hzS with ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
                refine ⟨_, hzU.1, ⟨n, ?_, rfl⟩⟩; by_contra hlt
                exact hzU.2 ⟨⟨n, Nat.lt_of_not_ge hlt⟩, mem_univ _, rfl⟩)
      by_contra hne; have hpos : 0 < ‖Λ - P Λ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hy₀' : P Λ = ιX (y₀ : X) := hy₀.symm
      have hstrict : genRadius f (y₀ : X) hF < genRadiusDoubleDual f Λ hF :=
        hf.2.2.1.2 (φ₁ := distProfile (y₀ : X) hF) fun t ↦ by
          have hP_diff : P (Λ - ιX (t : X)) = ιX ((y₀ : X) - (t : X)) := by
            rw [map_sub, isLProjection_incl hP_proj hP_range (t : X), hy₀', map_sub]
          have h1P_diff : (1 - P) (Λ - ιX (t : X)) = Λ - P Λ := by
            change (Λ - ιX (t : X)) - P (Λ - ιX (t : X)) = _
            rw [map_sub, isLProjection_incl hP_proj hP_range (t : X)]; abel
          have hnorm_split := hP_proj.norm_eq (Λ - ιX (t : X))
          change ‖Λ - ιX (t : X)‖ = ‖P (Λ - ιX (t : X))‖ + ‖(1 - P) (Λ - ιX (t : X))‖ at hnorm_split
          rw [hP_diff, h1P_diff, show ‖ιX ((y₀ : X) - (t : X))‖ = ‖(y₀ : X) - (t : X)‖ from
            (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _] at hnorm_split
          change ‖(y₀ : X) - (t : X)‖ < ‖Λ - ιX (t : X)‖; linarith only [hnorm_split, hpos]
      linarith only [hgen_le, hstrict, restrictedRad_le_genRadius hf.1 hF y₀.2]
  exact ⟨toWeakSpace ℝ X (y₀ : X), WeakDual.toStrongDual.injective (hΛ_eq.trans hy₀.symm).symm⟩
private lemma IsLEmbedded.completeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : IsLEmbedded E) : CompleteSpace E := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  let ι := NormedSpace.inclusionInDoubleDualLi ℝ (E := E)
  let rng := LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap
  obtain ⟨Λ, ⟨y₀, hy₀⟩, hΛ⟩ := hE.isClosed.isComplete _ (hu.map ι.isometry.uniformContinuous)
    (Filter.le_principal_iff.mpr ((Filter.eventually_map (m := ⇑ι ∘ u) (P := (· ∈ rng))).mpr
      (Filter.Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)))
  refine ⟨y₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩; rw [← hy₀] at hΛ
  rw [show (fun k ↦ ‖u k - y₀‖) = fun k ↦ ‖ι (u k) - ι y₀‖ from
    funext fun k ↦ by rw [← map_sub]; exact (ι.norm_map _).symm]
  exact tendsto_iff_norm_sub_tendsto_zero.mp hΛ
private noncomputable def bidualMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
  ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ L)
private lemma opNorm_bidualMap_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) : ‖bidualMap L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun Φ ↦
    (Φ.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun f ↦
        (f.opNorm_comp_le L).trans_eq (mul_comm _ _)) (norm_nonneg Φ)).trans_eq (mul_comm _ _))
private lemma bidualMap_submodule_norm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (Φ : StrongDual ℝ (StrongDual ℝ Y)) : ‖bidualMap Y.subtypeL Φ‖ = ‖Φ‖ := by
  refine le_antisymm (((bidualMap Y.subtypeL).le_opNorm Φ).trans
    (mul_le_of_le_one_left (norm_nonneg Φ) ((opNorm_bidualMap_le _).trans Y.norm_subtypeL_le)))
    (Φ.opNorm_le_bound (norm_nonneg _) fun f ↦ ?_)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq Y f
  exact (show ‖Φ f‖ = ‖bidualMap Y.subtypeL Φ g‖ by
    simp [bidualMap, show g.comp Y.subtypeL = f from ContinuousLinearMap.ext hg_ext]).trans_le
    (((bidualMap Y.subtypeL Φ).le_opNorm g).trans_eq (by rw [hg_norm]))

/-- **Harmand–Werner–Werner (1993, Theorem IV.1.2)**: for an $L$-embedded subspace $Y$ of an
$L$-embedded Banach space $X$, the $L$-projection $P : X^{**} \to X^{**}$ onto $\iota_X(X)$ maps
the weak-$*$ closure of $\iota_X(Y)$ into $\iota_X(Y)$. -/
theorem harmandWernerWernerThmIV12 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX_L : IsLEmbedded X) (Y : Submodule ℝ X) (hY_L : IsLEmbedded Y)
    {P : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X)}
    (hP_proj : NormedSpace.IsLProjection (StrongDual ℝ (StrongDual ℝ X)) P)
    (hP_range : LinearMap.range P.toLinearMap =
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap) :
    HarmandWernerWernerThmIV12 P Y := by
  have _ := hX_L; intro wΛ hwΛ; set Λ := WeakDual.toStrongDual wΛ
  set ιX := NormedSpace.inclusionInDoubleDual ℝ X; set ιY := NormedSpace.inclusionInDoubleDual ℝ Y
  have hann : ∀ g : StrongDual ℝ X, (∀ y : Y, g y = 0) → Λ g = 0 := fun g hg ↦
    isClosed_singleton.closure_subset_iff.mpr
      (by rintro _ ⟨_, ⟨_, ⟨y, hyY, rfl⟩, rfl⟩, rfl⟩; exact hg ⟨y, hyY⟩)
      (image_closure_subset_closure_image (WeakDual.eval_continuous g) (mem_image_of_mem _ hwΛ))
  let extF (f : StrongDual ℝ Y) : StrongDual ℝ X := (exists_extension_norm_eq Y f).choose
  have hextF_eq (f : StrongDual ℝ Y) (y : Y) : extF f y = f y :=
    (exists_extension_norm_eq Y f).choose_spec.1 y
  let Ψ : StrongDual ℝ (StrongDual ℝ Y) := LinearMap.mkContinuous
    { toFun := fun f ↦ Λ (extF f)
      map_add' := fun f₁ f₂ ↦ sub_eq_zero.mp <| by
        rw [← map_add, ← map_sub]; exact hann _ fun y : Y ↦ by simp [hextF_eq]
      map_smul' := fun c f ↦ sub_eq_zero.mp <| by
        simp only [RingHom.id_apply]; rw [← map_smul, ← map_sub]
        exact hann _ fun y : Y ↦ by simp [hextF_eq] }
    ‖Λ‖ fun f ↦ (Λ.le_opNorm _).trans_eq
      (congrArg (‖Λ‖ * ·) (exists_extension_norm_eq Y f).choose_spec.2)
  have hjY_Ψ : bidualMap Y.subtypeL Ψ = Λ := ContinuousLinearMap.ext fun g ↦ sub_eq_zero.mp <| by
    change Λ (extF (g.comp Y.subtypeL)) - Λ g = 0
    rw [← map_sub]; exact hann _ fun y : Y ↦ by simp [hextF_eq]
  obtain ⟨Q, ⟨hQ_proj, hQ_range⟩, _⟩ := hY_L.existsUnique
  obtain ⟨y₀, hy₀⟩ : Q Ψ ∈ LinearMap.range ιY.toLinearMap := hQ_range ▸ ⟨Ψ, rfl⟩
  have hy₀' : ιY y₀ = Q Ψ := hy₀; let Ψ_s : StrongDual ℝ (StrongDual ℝ Y) := (1 - Q) Ψ
  let Φ_s : StrongDual ℝ (StrongDual ℝ X) := bidualMap Y.subtypeL Ψ_s
  have hΛ_split : Λ = ιX (y₀ : X) + Φ_s := by
    have hΨ_split : Ψ = ιY y₀ + Ψ_s := by change Ψ = ιY y₀ + (Ψ - Q Ψ); rw [hy₀']; abel
    rw [← hjY_Ψ, hΨ_split, map_add]; rfl
  have hadd_Φs (y : Y) : ‖ιX (y : X) + Φ_s‖ = ‖y‖ + ‖Φ_s‖ := by
    rw [show ιX (y : X) + Φ_s = bidualMap Y.subtypeL (ιY y + Ψ_s) by rw [map_add]; rfl,
      bidualMap_submodule_norm_eq Y, isLProjection_norm_add hQ_proj hQ_range y Ψ,
      bidualMap_submodule_norm_eq Y Ψ_s]
  obtain ⟨e, he⟩ : P Φ_s ∈ LinearMap.range ιX.toLinearMap := hP_range ▸ ⟨Φ_s, rfl⟩
  have he' : ιX e = P Φ_s := he; let e_s : StrongDual ℝ (StrongDual ℝ X) := (1 - P) Φ_s
  have hΦs_decomp : Φ_s = ιX e + e_s := by change Φ_s = ιX e + (Φ_s - P Φ_s); rw [he']; abel
  have hΦs_norm_split : ‖Φ_s‖ = ‖e‖ + ‖e_s‖ := by
    simpa [Φ_s, e_s] using isLProjection_norm_add hP_proj hP_range e Φ_s ▸ congrArg norm hΦs_decomp
  have hadd_e (y : Y) : ‖(y : X) + e‖ = ‖y‖ + ‖e‖ := by
    have h1 := hadd_Φs y
    rw [show ιX (y : X) + Φ_s = ιX ((y : X) + e) + e_s by rw [hΦs_decomp, map_add]; abel,
      isLProjection_norm_add hP_proj hP_range ((y : X) + e) Φ_s, hΦs_norm_split] at h1
    linarith
  have heY : e ∈ Y := by
    by_contra he_not
    have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr fun h0 ↦ he_not (h0 ▸ Y.zero_mem)
    let W : Submodule ℝ X := Submodule.span ℝ (insert e (Y : Set X))
    have hex_decomp (w : W) : ∃ (t : ℝ) (y : Y), (w : X) = t • e + (y : X) := by
      rcases Submodule.mem_span_insert.mp w.2 with ⟨t, z, hzY, htw⟩
      rw [Submodule.span_eq] at hzY; exact ⟨t, ⟨z, hzY⟩, htw⟩
    have huniq {t₁ t₂ : ℝ} {y₁ y₂ : Y}
        (heq : t₁ • e + (y₁ : X) = t₂ • e + (y₂ : X)) : t₁ = t₂ ∧ y₁ = y₂ := by
      have hsub : (t₁ - t₂) • e = ((y₂ - y₁ : Y) : X) := by
        calc (t₁ - t₂) • e = t₁ • e - t₂ • e := sub_smul t₁ t₂ e
          _ = (y₂ : X) - (y₁ : X) := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
      have ht : t₁ = t₂ := by
        by_contra hne; have hne' : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
        exact he_not ((show e = ((t₁ - t₂)⁻¹ • (y₂ - y₁ : Y) : Y).1 by
          simp [← hsub, smul_smul, inv_mul_cancel₀ hne']) ▸ ((t₁ - t₂)⁻¹ • (y₂ - y₁)).2)
      refine ⟨ht, Subtype.ext ?_⟩; subst ht; exact add_left_cancel heq
    have hnorm_decomp (t : ℝ) (y : Y) : ‖t • e + (y : X)‖ = |t| * ‖e‖ + ‖y‖ := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [show t • e + (y : X) = t • (((t⁻¹ • y : Y) : X) + e) by
          simp [smul_add, smul_smul, mul_inv_cancel₀ ht, add_comm],
          norm_smul, Real.norm_eq_abs, hadd_e (t⁻¹ • y), norm_smul, Real.norm_eq_abs,
          abs_inv, mul_add, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ht), one_mul, add_comm]
    choose t_of y_of hdecomp_of using hex_decomp
    let π : W →L[ℝ] Y := LinearMap.mkContinuous
      { toFun := y_of
        map_add' := fun w₁ w₂ ↦ (huniq (t₁ := t_of (w₁ + w₂)) (t₂ := t_of w₁ + t_of w₂) <| by
          rw [← hdecomp_of (w₁ + w₂)]; change (w₁ : X) + (w₂ : X) = _
          rw [hdecomp_of w₁, hdecomp_of w₂]; simp only [Submodule.coe_add]; module).2
        map_smul' := fun c w ↦ (huniq (t₁ := t_of (c • w)) (t₂ := c * t_of w) <| by
          rw [← hdecomp_of (c • w)]; change c • (w : X) = _
          rw [hdecomp_of w]; simp only [RingHom.id_apply, Submodule.coe_smul]; module).2 }
      1 fun w ↦ by
        rw [one_mul]; change ‖y_of w‖ ≤ ‖(w : X)‖; rw [hdecomp_of w, hnorm_decomp]
        linarith [mul_nonneg (abs_nonneg (t_of w)) (norm_nonneg e)]
    let jYW : Y →L[ℝ] W := (Submodule.inclusion fun y hy ↦
      Submodule.subset_span (Set.mem_insert_of_mem e hy)).mkContinuous 1 fun y ↦ (one_mul _).symm.le
    let eW : W := ⟨e, Submodule.subset_span (Set.mem_insert e (Y : Set X))⟩
    have hπ_jYW : π.comp jYW = ContinuousLinearMap.id ℝ Y := ContinuousLinearMap.ext fun y ↦
      (huniq (t₁ := t_of (jYW y)) (t₂ := 0) <| by
        change t_of (jYW y) • e + ↑(y_of (jYW y)) = _
        rw [← hdecomp_of (jYW y), zero_smul, zero_add]; rfl).2
    have hπ_eW : π eW = 0 := (huniq (t₁ := t_of eW) (t₂ := 1) <| by
      change t_of eW • e + ↑(y_of eW) = _; rw [← hdecomp_of eW]; simp [eW]).2
    let e_sW : StrongDual ℝ (StrongDual ℝ W) :=
      bidualMap jYW Ψ_s - NormedSpace.inclusionInDoubleDual ℝ W eW
    have hjWX_esW : bidualMap W.subtypeL e_sW = e_s := by
      change Φ_s - ιX e = e_s; rw [hΦs_decomp]; abel
    have hπ_esW : bidualMap π e_sW = Ψ_s := by
      rw [map_sub, show bidualMap π (bidualMap jYW Ψ_s) = Ψ_s from
          ContinuousLinearMap.ext fun f ↦ by
            change Ψ_s ((f.comp π).comp jYW) = Ψ_s f
            rw [ContinuousLinearMap.comp_assoc, hπ_jYW, ContinuousLinearMap.comp_id],
        show bidualMap π (NormedSpace.inclusionInDoubleDual ℝ W eW) = 0 from
          ContinuousLinearMap.ext fun f ↦ by simp [bidualMap, hπ_eW], sub_zero]
    have hcontr : ‖e‖ + ‖e_s‖ ≤ ‖e_s‖ :=
      (hΦs_norm_split.symm.trans (bidualMap_submodule_norm_eq Y Ψ_s)).trans_le <| by
        rw [← hπ_esW, ← hjWX_esW, bidualMap_submodule_norm_eq W e_sW]
        exact ((bidualMap π).le_opNorm e_sW).trans (mul_le_of_le_one_left (norm_nonneg _)
          ((opNorm_bidualMap_le π).trans (LinearMap.mkContinuous_norm_le _ zero_le_one _)))
    linarith
  have hPΛ : P Λ = ιX ((y₀ : X) + e) := by
    rw [hΛ_split, map_add, isLProjection_incl hP_proj hP_range (y₀ : X), ← he', ← map_add]
  rw [hPΛ]; exact ⟨⟨(y₀ : X) + e, Y.add_mem y₀.2 heY⟩, rfl⟩

/-- **Harmand–Werner–Werner (1993, Theorem IV.1.5)**: the range of a norm-one bounded linear
projection on an $L$-embedded Banach space is $L$-embedded. -/
theorem IsLEmbedded.of_norm_le_one_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : IsLEmbedded E) (Q : E →L[ℝ] E) (hQ_idem : Q * Q = Q) (hQ_norm : ‖Q‖ ≤ 1) :
    IsLEmbedded (LinearMap.range Q.toLinearMap) := by
  let Y : Submodule ℝ E := LinearMap.range Q.toLinearMap; let j : Y →L[ℝ] E := Y.subtypeL
  let R : E →L[ℝ] Y := Q.codRestrict Y fun x ↦ ⟨x, rfl⟩
  set ιE := NormedSpace.inclusionInDoubleDual ℝ E; set ιY := NormedSpace.inclusionInDoubleDual ℝ Y
  have hR_norm : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]; exact (Q.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hQ_norm)
  have hRj : R.comp j = ContinuousLinearMap.id ℝ Y := ContinuousLinearMap.ext fun y ↦ by
    rcases y.2 with ⟨x, hx⟩; ext; change Q y.1 = y.1; rw [← hx]; exact DFunLike.congr_fun hQ_idem x
  obtain ⟨P, ⟨hP_proj, hP_range⟩, _⟩ := hE.existsUnique
  let P_Y : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    (bidualMap R).comp (P.comp (bidualMap j))
  have hR_j_dd : (bidualMap R).comp (bidualMap j) =
      ContinuousLinearMap.id ℝ (StrongDual ℝ (StrongDual ℝ Y)) :=
    ContinuousLinearMap.ext fun Ψ ↦ ContinuousLinearMap.ext fun f ↦ by
      change Ψ ((f.comp R).comp j) = Ψ f
      rw [ContinuousLinearMap.comp_assoc, hRj, ContinuousLinearMap.comp_id]
  have hPY_incl (y : Y) : P_Y (ιY y) = ιY y := by
    change bidualMap R (P (ιE (j y))) = _; rw [isLProjection_incl hP_proj hP_range (j y)]
    change ιY (R (j y)) = _; rw [show R (j y) = y from DFunLike.congr_fun hRj y]
  have hPY_range : LinearMap.range P_Y.toLinearMap = LinearMap.range ιY.toLinearMap := by
    ext Ψ; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨ιY y, hy ▸ hPY_incl y⟩⟩
    obtain ⟨z, hz⟩ : P (bidualMap j Φ) ∈ LinearMap.range ιE.toLinearMap :=
      hP_range ▸ ⟨bidualMap j Φ, rfl⟩
    have hz' : ιE z = P (bidualMap j Φ) := hz
    refine ⟨R z, ?_⟩; rw [← hΦ]; change ιY (R z) = bidualMap R (P (bidualMap j Φ)); rw [← hz']; rfl
  refine Submodule.isLSummand_iff.mpr ⟨P_Y, NormedSpace.isLProjection_iff.mpr
    ⟨ContinuousLinearMap.ext fun Ψ ↦ ?_, fun Ψ ↦ le_antisymm
      (by calc ‖Ψ‖ = ‖P_Y Ψ + (Ψ - P_Y Ψ)‖ := by abel_nf
        _ ≤ ‖P_Y Ψ‖ + ‖(1 - P_Y) Ψ‖ := norm_add_le _ _) ?_⟩, hPY_range⟩
  · obtain ⟨y, hy⟩ : P_Y Ψ ∈ LinearMap.range ιY.toLinearMap := hPY_range ▸ ⟨Ψ, rfl⟩
    have hy' : ιY y = P_Y Ψ := hy; change P_Y (P_Y Ψ) = P_Y Ψ; rw [← hy', hPY_incl y]
  · have hbnd (Φ : StrongDual ℝ (StrongDual ℝ E)) : ‖bidualMap R Φ‖ ≤ ‖Φ‖ :=
      ((bidualMap R).le_opNorm Φ).trans
        (mul_le_of_le_one_left (norm_nonneg Φ) ((opNorm_bidualMap_le R).trans hR_norm))
    calc ‖P_Y Ψ‖ + ‖(1 - P_Y) Ψ‖ =
          ‖bidualMap R (P (bidualMap j Ψ))‖ + ‖bidualMap R ((1 - P) (bidualMap j Ψ))‖ :=
        congrArg (‖bidualMap R (P (bidualMap j Ψ))‖ + ‖·‖) (by
          change Ψ - bidualMap R (P (bidualMap j Ψ)) =
            bidualMap R (bidualMap j Ψ - P (bidualMap j Ψ))
          rw [map_sub, show bidualMap R (bidualMap j Ψ) = Ψ from DFunLike.congr_fun hR_j_dd Ψ])
      _ ≤ ‖P (bidualMap j Ψ)‖ + ‖(1 - P) (bidualMap j Ψ)‖ := add_le_add (hbnd _) (hbnd _)
      _ = ‖bidualMap j Ψ‖ := (hP_proj.norm_eq (bidualMap j Ψ)).symm
      _ ≤ ‖Ψ‖ := ((bidualMap j).le_opNorm Ψ).trans
        (mul_le_of_le_one_left (norm_nonneg Ψ) ((opNorm_bidualMap_le j).trans Y.norm_subtypeL_le))

/-- **Theorem 3.8**: Let $X$ be an $L$-embedded Banach space and $Y \subseteq X$ be
an $L$-embedded subspace. Then $(X, Y, \mathcal{F}(X))$ has weak-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_weak_of_isLEmbedded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX_L : IsLEmbedded X) (Y : Submodule ℝ X) (hY_L : IsLEmbedded Y) :
    HasTauFSACP .weak (Y : Set X) (NonemptyFiniteSets X) familyCwmc := by
  obtain ⟨P, ⟨hP_proj, hP_range⟩, _⟩ := hX_L.existsUnique
  have hHWW_P := harmandWernerWernerThmIV12 hX_L Y hY_L hP_proj hP_range
  intro F ⟨hF_ne, hF_fin⟩ hF f hf y hyY hlim
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_tendsto_genRadius_of_isCoerciveFn hF_ne hF hf.2.2.2 hlim
  have hbdd : IsBounded ((toWeakSpace ℝ X) ⁻¹' (toWeakSpace ℝ X '' Set.range y)) := by
    rw [(toWeakSpace ℝ X).injective.preimage_image]
    exact isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  obtain ⟨y_lim, φ, hφ_mono, hφ_lim⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff (𝕜 := ℝ) (E := X)).mp
      (NormedSpace.isCompact_closure_of_isBounded ℝ X _ hbdd
        (wstar_closure_seq_mem_range hP_proj hP_range hHWW_P hF_ne hF_fin hF hf hyY hlim))
      y (fun n ↦ mem_range_self n)
  have hφ_lim' : TendstoTau .weak (fun k ↦ y (φ k)) y_lim := tendstoTau_weak_iff.mpr hφ_lim
  have : CompleteSpace Y := hY_L.completeSpace
  exact ⟨y_lim, mem_of_isClosedTau_of_tendstoTau (isClosedTau_of_isClosed_of_convex .weak
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace Y›).isClosed Y.convex)
    (fun k ↦ hyY (φ k)) hφ_lim', φ, hφ_mono, hφ_lim'⟩

/-- **Corollary 3.9**: Let $L^1(\Sigma, X)$ be an $L$-embedded Bochner space and
$\Sigma' \subseteq \Sigma$ a sub-$\sigma$-algebra with $\sigma$-finite restriction. Then
$(L^1(\Sigma, X), L^1(\Sigma', X), \mathcal{F}(L^1(\Sigma, X)))$ has
weak-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_weak_lpMeas_one {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    (μ : Measure Ω) (hm : m₀ ≤ m) [SigmaFinite (μ.trim hm)]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hL1_L : IsLEmbedded (MeasureTheory.Lp X 1 μ)) :
    HasTauFSACP .weak (MeasureTheory.lpMeas X ℝ m₀ 1 μ : Set (MeasureTheory.Lp X 1 μ))
      (NonemptyFiniteSets (MeasureTheory.Lp X 1 μ)) familyCwmc := by
  have : CompleteSpace (MeasureTheory.Lp X 1 μ) := hL1_L.completeSpace
  refine hasTauFSACP_weak_of_isLEmbedded hL1_L _ ?_
  by_cases hnt : Nontrivial (MeasureTheory.Lp X 1 μ)
  · have : CompleteSpace X := MeasureTheory.completeSpace_of_completeSpace_Lp X 1 μ
    let Q := MeasureTheory.condExpL1CLM X hm μ
    have hQ_range : LinearMap.range Q.toLinearMap = MeasureTheory.lpMeas X ℝ m₀ 1 μ := by
      ext f; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ MeasureTheory.aestronglyMeasurable_condExpL1CLM g,
        fun hf ↦ ⟨f, MeasureTheory.condExpL1CLM_lpMeas ⟨f, hf⟩⟩⟩
    rw [← hQ_range]; exact hL1_L.of_norm_le_one_proj Q
      (ContinuousLinearMap.ext fun f ↦ MeasureTheory.condExpL1CLM_of_aestronglyMeasurable'
        (Q f) (MeasureTheory.aestronglyMeasurable_condExpL1CLM f))
      (MeasureTheory.L1.norm_setToL1_le
        (MeasureTheory.dominatedFinMeasAdditive_condExpInd X hm μ) zero_le_one)
  · have hsub : Subsingleton (MeasureTheory.Lp X 1 μ) := not_nontrivial_iff_subsingleton.mp hnt
    exact Submodule.isLSummand_iff.mpr ⟨0, NormedSpace.isLProjection_zero,
      by ext Ψ; simp [Subsingleton.eq_zero Ψ]⟩

end Theorem3_8_Corollary3_9

/-! ### Theorem 3.10: Convergence of minimizing sequences and diameter of $\delta$-centers -/

section Theorem3_10

/-- **Theorem 3.10**: Let $V$ be a nonempty closed subset of a Banach space $X$,
$F \in \mathcal{F}(X)$, and $f \in \mathscr{F}_{cm}(F)$. Then every sequence $(v_n) \subseteq V$
with $r_f(v_n, F) \to \mathrm{rad}_V^f(F)$ converges in norm if and only if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $\delta\text{-}\mathrm{Cent}_V^f(F)$ is
bounded with $\mathrm{diam}(\delta\text{-}\mathrm{Cent}_V^f(F)) < \varepsilon$. -/
theorem tendsto_of_tendsto_genRadius_iff_forall_diam_lt
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {V : Set X} (hV_ne : V.Nonempty) (hV_cl : IsClosed V)
    {F : Set X} (hne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCm F) :
    (∀ v : ℕ → X, (∀ n, v n ∈ V) →
      Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 (restrictedRad V f hF)) →
      ∃ v₀ : X, Tendsto v atTop (𝓝 v₀)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ IsBounded (approxRestrictedCent δ V f hF) ∧
      Metric.diam (approxRestrictedCent δ V f hF) < ε := by
  refine ⟨fun hconv ↦ ?_, fun hdiam v hvV hlim ↦ ?_⟩
  · have hrad_of {u : ℕ → X} (huV : ∀ n, u n ∈ V)
        (hu_le : ∀ n, genRadius f (u n) hF ≤ restrictedRad V f hF + 1 / ((n : ℝ) + 1)) :
        Tendsto (fun n ↦ genRadius f (u n) hF) atTop (𝓝 (restrictedRad V f hF)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ restrictedRad_le_genRadius hf.1 hF (huV n)) hu_le
    let C (n : ℕ) := approxRestrictedCent (1 / ((n : ℝ) + 1)) V f hF
    choose w hwV hw_le using fun n : ℕ ↦ approxRestrictedCent_nonempty (V := V) (f := f) hV_ne
        hf.1 hF (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    obtain ⟨v₀, hv₀_lim⟩ := hconv w hwV (hrad_of hwV hw_le)
    have hv₀_rad : genRadius f v₀ hF = restrictedRad V f hF := tendsto_nhds_unique
      (((continuous_genRadius hne hf hF).tendsto v₀).comp hv₀_lim) (hrad_of hwV hw_le)
    intro ε hε; by_contra! hall
    have hex_far (n : ℕ) : ∃ v ∈ C n, ε / 4 < dist v v₀ := by
      by_contra! hnear
      have hdist_xy {x y : X} (hx : x ∈ C n) (hy : y ∈ C n) : dist x y ≤ ε / 2 :=
        (dist_triangle x v₀ y).trans (by rw [dist_comm v₀ y]; linarith [hnear x hx, hnear y hy])
      linarith [hall (1 / ((n : ℝ) + 1)) (by positivity)
          (Metric.isBounded_iff.mpr ⟨ε / 2, fun _ hx _ hy ↦ hdist_xy hx hy⟩),
        Metric.diam_le_of_forall_dist_le (by positivity)
          (fun _ hx _ hy ↦ hdist_xy hx hy : ∀ x ∈ C n, ∀ y ∈ C n, dist x y ≤ ε / 2)]
    choose v hv_mem hv_far using hex_far; have hvV (n : ℕ) : v n ∈ V := (hv_mem n).1
    obtain ⟨v₁, hv₁_lim⟩ := hconv v hvV (hrad_of hvV fun n ↦ (hv_mem n).2)
    have hv₁_rad : genRadius f v₁ hF = restrictedRad V f hF := tendsto_nhds_unique
      (((continuous_genRadius hne hf hF).tendsto v₁).comp hv₁_lim)
      (hrad_of hvV fun n ↦ (hv_mem n).2)
    have hv₁_eq : v₁ = v₀ := by
      let alt : ℕ → X := fun n ↦ if Even n then v₀ else v₁; have haltV (n : ℕ) : alt n ∈ V := by
        dsimp [alt]; split_ifs
        · exact hV_cl.mem_of_tendsto hv₀_lim (Eventually.of_forall hwV)
        · exact hV_cl.mem_of_tendsto hv₁_lim (Eventually.of_forall hvV)
      obtain ⟨v₂, hv₂_lim⟩ := hconv alt haltV (by
        rw [show (fun n ↦ genRadius f (alt n) hF) = fun _ ↦ restrictedRad V f hF from
          funext fun n ↦ by dsimp [alt]; split_ifs <;> simp [hv₀_rad, hv₁_rad]]
        exact tendsto_const_nhds)
      have hsub (step : ℕ → ℕ) (hm : StrictMono step) (y : X) (hv : ∀ k, alt (step k) = y) :
          y = v₂ := tendsto_nhds_unique
        (tendsto_const_nhds (x := y)) ((hv₂_lim.comp hm.tendsto_atTop).congr hv)
      exact (hsub _ (fun _ _ h ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h
          (by norm_num : 0 < 2)) 1) v₁ (fun k ↦ by simp [alt])).trans
        (hsub _ (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by norm_num : 0 < 2)) v₀
          (fun k ↦ by simp [alt])).symm
    subst hv₁_eq; linarith [ge_of_tendsto' (tendsto_iff_dist_tendsto_zero.mp hv₁_lim)
      fun n ↦ (hv_far n).le]
  · refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hbdd, hdiam_lt⟩ := hdiam ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ)))
    exact ⟨N, fun m hm n hn ↦ (Metric.dist_le_diam_of_mem hbdd ⟨hvV m, (hN m hm).le⟩
      ⟨hvV n, (hN n hn).le⟩).trans_lt hdiam_lt⟩

end Theorem3_10
end Papers.arxiv_2501_03347
