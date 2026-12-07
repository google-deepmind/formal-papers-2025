module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2507_23707.InterferenceDefs

import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Nonlinear Spectral Radius, Collatz–Wielandt Bounds, and the Spectral Gauge

Nonlinear Perron–Frobenius spectral radius theory and the spectral gauge for Section II.A–II.B and
the Supplemental Material (`def.nl_radius`, `fact.achieved`, `fact.ineq_spec`, `fact.continuity`,
`proposition.qnorm`, `prop.norm`) of Cavalcante, Piotrowski, and Stanczak, `arXiv:2507.23707v6`.

## Main declarations

* `Papers.«arxiv-2507.23707».nlSpectralRadius`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.exists_eigenvector_nlSpectralRadius`:
  nonlinear spectral radius $\rho(G)$ and eigenvector attainment (`def.nl_radius`, `fact.achieved`).
* `Papers.«arxiv-2507.23707».IsGeneralInterference.nlSpectralRadius_le_of_mul_le`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.nlSpectralRadius_eq_of_eq_smul`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.le_nlSpectralRadius_of_smul_le`:
  nonlinear Collatz–Wielandt inequalities (`fact.ineq_spec` (i)–(iii)).
* `Papers.«arxiv-2507.23707».tendsto_nlSpectralRadius_of_uniform_seminormSphere`,
  `Papers.«arxiv-2507.23707».tendsto_nlSpectralRadius_of_uniform_unitSphere`:
  continuity of $\rho(G)$ under uniform convergence on the unit sphere slice of an arbitrary norm
  on $\mathbb{R}^N$ (`fact.continuity`) and its specialization to `MonotoneNorm N`.
* `Papers.«arxiv-2507.23707».nlSpectralRadius_mulVec_eq_perronRoot`:
  consistency of `nlSpectralRadius (fun x ↦ M *ᵥ x)` with `Matrix.perronRoot M` for nonnegative
  matrices.
* `Papers.«arxiv-2507.23707».spectralGauge`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.spectralGauge_smul`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.spectralGauge_mono`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.continuousOn_spectralGauge`,
  `Papers.«arxiv-2507.23707».IsGeneralInterference.convexOn_orthant_spectralGauge_of_posOrthant`:
  spectral gauge $g_G(x) = \rho(\mathrm{diag}(x) G)$ and its gauge, continuity, and convexity API.
-/

public section

namespace Papers.arxiv_2507_23707

open Filter
open scoped Matrix Topology

section PrivateBridges

variable {N : ℕ}

private lemma ort_at {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i
private lemma mk_ort {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N := mem_orthant_iff.mpr h
private lemma zero_ort : (0 : Fin N → ℝ) ∈ orthant N := mk_ort fun _ ↦ le_rfl
private lemma smul_ort {c : ℝ} (hc : 0 ≤ c) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    c • x ∈ orthant N := mk_ort fun i ↦ mul_nonneg hc (ort_at hx i)
private lemma pos_at {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i
private lemma mk_pos {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h
private lemma ones_pos (N : ℕ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ posOrthant N :=
  mk_pos fun _ ↦ zero_lt_one
private lemma pos_ne_zero [NeZero N] {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : x ≠ 0 := fun h0 ↦ by
  have h1 := pos_at hx ⟨0, NeZero.pos N⟩
  have h2 : x ⟨0, NeZero.pos N⟩ = 0 := by simpa using congrFun h0 ⟨0, NeZero.pos N⟩
  linarith

private lemma unitConeSlice_nonempty [NeZero N] (ν : MonotoneNorm N) :
    (unitConeSlice ν).Nonempty := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have hne : 0 < ν e := ν.pos_of_ne_zero (pos_ne_zero (ones_pos N))
  refine ⟨(ν e)⁻¹ • e, mem_unitConeSlice_iff.mpr ⟨smul_ort (inv_pos.mpr hne).le
    (posOrthant_subset_orthant N (ones_pos N)), ?_⟩⟩
  rw [ν.smul, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']

end PrivateBridges

section SpectralRadius

variable {N : ℕ}

/-- The **nonlinear spectral radius** $\rho(G)$ of a mapping `G : (Fin N → ℝ) → (Fin N → ℝ)`
(`def.nl_radius`, `eq.nl_radius`):
`sSup {λ : ℝ | 0 ≤ λ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = λ • x}`. -/
noncomputable def nlSpectralRadius (G : (Fin N → ℝ) → (Fin N → ℝ)) : ℝ :=
  sSup {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = μ • x}

/-- Definitional expansion of `nlSpectralRadius`. -/
theorem nlSpectralRadius_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    nlSpectralRadius G = sSup {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = μ • x} := by rfl

private lemma IsGeneralInterference.eigenvalueSet_bddAbove {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) :
    BddAbove {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = μ • x} := by
  let ν : MonotoneNorm N := weightedL1Norm (ones_pos N)
  have hcomp : IsCompact (unitConeSlice ν) := isCompact_unitConeSlice ν
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, x, _, hx, _⟩
    exact absurd (Subsingleton.elim x 0) hx
  · have : NeZero N := ⟨hNpos.ne'⟩
    have hne : (unitConeSlice ν).Nonempty := unitConeSlice_nonempty ν
    have hcont : ContinuousOn (fun x ↦ ν (G x)) (unitConeSlice ν) :=
      ν.continuous.continuousOn.comp
        (hG.continuousOn.mono fun _ hx ↦ (mem_unitConeSlice_iff.mp hx).1) (Set.mapsTo_univ _ _)
    obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn hne hcont
    refine ⟨ν (G y₀), ?_⟩
    rintro l ⟨hl, x, hx, hx0, hGx⟩
    have hnx : 0 < ν x := ν.pos_of_ne_zero hx0
    let y : Fin N → ℝ := (ν x)⁻¹ • x
    have hy_mem : y ∈ unitConeSlice ν := by
      rw [mem_unitConeSlice_iff]
      refine ⟨smul_ort (inv_pos.mpr hnx).le hx, ?_⟩
      simp [y, ν.smul, abs_of_nonneg (inv_pos.mpr hnx).le, inv_mul_cancel₀ hnx.ne']
    have hGy : G y = l • y := by
      rw [hG.map_smul hx (inv_pos.mpr hnx), hGx, smul_comm]
    have hny : ν (G y) = l := by
      rw [hGy, ν.smul, abs_of_nonneg hl, (mem_unitConeSlice_iff.mp hy_mem).2, mul_one]
    exact hny ▸ hy₀ hy_mem

/-- `nlSpectralRadius G` is always nonnegative. -/
theorem nlSpectralRadius_nonneg (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    0 ≤ nlSpectralRadius G :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- `nlSpectralRadius` is zero in dimension `N = 0`. -/
theorem nlSpectralRadius_zero (G : (Fin 0 → ℝ) → (Fin 0 → ℝ)) :
    nlSpectralRadius G = 0 := by
  have hempty : {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant 0, x ≠ 0 ∧ G x = μ • x} = ∅ := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ x _ hx
    exact False.elim (hx (Subsingleton.elim x 0))
  rw [nlSpectralRadius_def, hempty, Real.sSup_empty]

/-- For a positive scalar `c > 0`, `nlSpectralRadius (fun x ↦ c • G x) = c * nlSpectralRadius G`. -/
theorem IsGeneralInterference.nlSpectralRadius_smul {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {c : ℝ} (hc : 0 < c) :
    nlSpectralRadius (fun x ↦ c • G x) = c * nlSpectralRadius G := by
  have hset : {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ c • G x = μ • x} =
      (c * ·) '' {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = μ • x} := by
    ext l
    constructor
    · rintro ⟨hl, x, hx, hx0, hcx⟩
      refine ⟨c⁻¹ * l, ⟨mul_nonneg (inv_pos.mpr hc).le hl, x, hx, hx0, ?_⟩, ?_⟩
      · have h1 := congrArg (c⁻¹ • ·) hcx
        simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h1
      · change c * (c⁻¹ * l) = l
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    · rintro ⟨μ, ⟨hμ, x, hx, hx0, hGx⟩, rfl⟩
      exact ⟨mul_nonneg hc.le hμ, x, hx, hx0, by rw [hGx, smul_smul]⟩
  rw [nlSpectralRadius_def, hset]
  by_cases hne : {μ : ℝ | 0 ≤ μ ∧ ∃ x ∈ orthant N, x ≠ 0 ∧ G x = μ • x}.Nonempty
  · exact IsLUB.csSup_eq (IsLUB.mul_left hc.le
      (isLUB_csSup hne hG.eigenvalueSet_bddAbove)) (hne.image _)
  · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
    rw [nlSpectralRadius_def, hemp, Set.image_empty, Real.sSup_empty, mul_zero]

/-- Lower bound for `nlSpectralRadius G` at any nonnegative eigenvector. -/
theorem IsGeneralInterference.le_nlSpectralRadius_of_eigenvector {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ orthant N) (hx0 : x ≠ 0)
    {l : ℝ} (hl : 0 ≤ l) (hGx : G x = l • x) :
    l ≤ nlSpectralRadius G :=
  le_csSup hG.eigenvalueSet_bddAbove ⟨hl, x, hx, hx0, hGx⟩

/-- Helper for Collatz–Wielandt upper bound (`fact.ineq_spec` (i)): any nonnegative eigenvector
has eigenvalue bounded above by a strict positive super-eigenvector quotient `l`. -/
theorem IsGeneralInterference.le_of_mul_le_of_eigenvector {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) {l : ℝ}
    (hGx : G x ≤ l • x) {y : Fin N → ℝ} (hy : y ∈ orthant N) (hy0 : y ≠ 0) {μ : ℝ}
    (hGy : G y = μ • y) : μ ≤ l := by
  have hs_ne : (Finset.univ.filter fun i : Fin N ↦ 0 < y i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_le_of_ne (ort_at hy i) (Ne.symm hi)⟩⟩
  have hu : (Finset.univ : Finset (Fin N)).Nonempty := ⟨hs_ne.choose, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.sup' hu fun i ↦ y i / x i
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hlt : 0 < y i₀ / x i₀ := div_pos (Finset.mem_filter.mp hi₀).2 (pos_at hx i₀)
    exact lt_of_lt_of_le hlt (Finset.le_sup' (fun i ↦ y i / x i) (Finset.mem_univ i₀))
  have hle : y ≤ c₀ • x := fun i ↦ by
    have hsup : y i / x i ≤ c₀ := Finset.le_sup' (fun j ↦ y j / x j) (Finset.mem_univ i)
    have h := (div_le_iff₀ (pos_at hx i)).mp hsup
    simpa [Pi.smul_apply, smul_eq_mul] using h
  obtain ⟨i₀, _, hi₀_sym⟩ := Finset.exists_mem_eq_sup' hu (fun i ↦ y i / x i)
  have hi₀ : y i₀ / x i₀ = c₀ := hi₀_sym.symm
  have hyi₀ : 0 < y i₀ := by
    have := (div_eq_iff (pos_at hx i₀).ne').mp hi₀
    rw [this]; exact mul_pos hc₀_pos (pos_at hx i₀)
  have key : μ * y i₀ ≤ l * y i₀ := by
    calc μ * y i₀ = (μ • y) i₀ := rfl
      _ = G y i₀ := by rw [← hGy]
      _ ≤ G (c₀ • x) i₀ :=
          hG.mono hy (smul_ort hc₀_pos.le (posOrthant_subset_orthant N hx)) hle i₀
      _ = c₀ * G x i₀ := by rw [hG.map_smul (posOrthant_subset_orthant N hx) hc₀_pos]; rfl
      _ ≤ c₀ * (l * x i₀) := mul_le_mul_of_nonneg_left (hGx i₀) hc₀_pos.le
      _ = l * (c₀ * x i₀) := by ring
      _ = l * y i₀ := by rw [← (div_eq_iff (pos_at hx i₀).ne').mp hi₀]
  exact le_of_mul_le_mul_right key hyi₀

/-- **Collatz–Wielandt upper bound (`fact.ineq_spec` (i))**:
if `x ∈ posOrthant N`, `0 ≤ λ`, and `G x ≤ λ • x`, then `nlSpectralRadius G ≤ λ`. -/
theorem IsGeneralInterference.nlSpectralRadius_le_of_mul_le {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) {l : ℝ}
    (hl : 0 ≤ l) (hGx : G x ≤ l • x) : nlSpectralRadius G ≤ l := by
  by_cases hne : {μ : ℝ | 0 ≤ μ ∧ ∃ y ∈ orthant N, y ≠ 0 ∧ G y = μ • y}.Nonempty
  · exact csSup_le hne fun μ ⟨_, y, hy, hy0, hGy⟩ ↦
      hG.le_of_mul_le_of_eigenvector hx hGx hy hy0 hGy
  · rw [nlSpectralRadius_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hl

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {f : Fin N → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun a ↦ ∑ i : Fin N, f i a) := by
  classical
  have : ∀ s : Finset (Fin N), Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j).add ih
  exact this Finset.univ

private lemma tendsto_sum_univ {f : Fin N → ℕ → ℝ} {g : Fin N → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i : Fin N, f i k) atTop (𝓝 (∑ i : Fin N, g i)) := by
  classical
  have : ∀ s : Finset (Fin N),
      Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simpa [Finset.sum_insert hj] using (hf j).add ih
  exact this Finset.univ

private lemma IsGeneralInterference.exists_perturbed_simplex_eigenseq [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    ∃ (x : ℕ → Fin N → ℝ) (r : ℕ → ℝ) (xStar : Fin N → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ xStar ∈ orthant N ∧ (∑ i : Fin N, xStar i = 1) ∧
      (∀ m, x m ∈ posOrthant N ∧ G (x m) ≤ r m • x m) ∧
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ r (φ k)) atTop (𝓝 (nlSpectralRadius G)) ∧
      G xStar = nlSpectralRadius G • xStar := by
  classical
  let Δ : Set (Fin N → ℝ) := {x ∈ orthant N | ∑ i : Fin N, x i = 1}
  have hΔ_closed : IsClosed Δ :=
    (isClosed_orthant N).inter
      (isClosed_singleton.preimage (continuous_sum_univ fun i ↦ continuous_apply i))
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hxi : 0 ≤ x i := ort_at hx.1 i
    have hle : x i ≤ ∑ j : Fin N, x j :=
      Finset.single_le_sum (fun j _ ↦ ort_at hx.1 j) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg hxi]
    linarith [hx.2]
  have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  have hΔ_convex : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_orthant N hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one, hab]
  have hNpos : 0 < N := NeZero.pos N
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨fun _ ↦ (N : ℝ)⁻¹, mk_ort fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N), ?_⟩
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne' : (N : ℝ) ≠ 0)]
  let pert : ℕ → (Fin N → ℝ) → (Fin N → ℝ) := fun m x i ↦ G x i + ((m : ℝ) + 1)⁻¹
  have hpert_pos : ∀ m (x : Fin N → ℝ), x ∈ Δ → ∀ i, 0 < pert m x i := fun m x hx i ↦ by
    have hGnn : 0 ≤ G x i := ort_at (hG.mem_orthant hx.1) i
    have hε : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    exact add_pos_of_nonneg_of_pos hGnn hε
  have hpert_sum_pos : ∀ m (x : Δ), 0 < ∑ i : Fin N, pert m x.1 i := fun m x ↦
    Finset.sum_pos (fun i _ ↦ hpert_pos m x.1 x.2 i) ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  let step : ∀ m : ℕ, C(Δ, Δ) := fun m ↦
    { toFun := fun x ↦
        ⟨(∑ i : Fin N, pert m x.1 i)⁻¹ • pert m x.1,
          mk_ort fun i ↦ mul_nonneg (inv_pos.mpr (hpert_sum_pos m x)).le
            (hpert_pos m x.1 x.2 i).le,
          by
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            exact inv_mul_cancel₀ (hpert_sum_pos m x).ne'⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcontG : Continuous (fun x : Δ ↦ G x.1) :=
          continuousOn_iff_continuous_domRestrict.mp (hG.continuousOn.mono fun x hx ↦ hx.1)
        have hcontP : Continuous (fun x : Δ ↦ pert m x.1) :=
          continuous_pi fun i ↦ ((continuous_apply i).comp hcontG).add continuous_const
        have hcontS : Continuous (fun x : Δ ↦ (∑ i : Fin N, pert m x.1 i)⁻¹) :=
          Continuous.inv₀
            (continuous_sum_univ fun i ↦ (continuous_apply i).comp hcontP)
            fun x ↦ (hpert_sum_pos m x).ne'
        exact hcontS.smul hcontP }
  have hex_m : ∀ m : ℕ, ∃ x : Fin N → ℝ, x ∈ Δ ∧ (∀ i, 0 < x i) ∧
      pert m x = (∑ i : Fin N, pert m x i) • x := by
    intro m
    obtain ⟨x, hx⟩ := TauCeti.schauderFixedPoint_compactConvex hΔ_compact hΔ_convex hΔ_ne (step m)
    have hfix : (∑ i : Fin N, pert m x.1 i)⁻¹ • pert m x.1 = x.1 := congrArg Subtype.val hx
    have hsm : pert m x.1 = (∑ i : Fin N, pert m x.1 i) • x.1 := by
      have := congrArg ((∑ i : Fin N, pert m x.1 i) • ·) hfix
      simpa [smul_smul, mul_inv_cancel₀ (hpert_sum_pos m x).ne'] using this
    refine ⟨x.1, x.2, fun i ↦ ?_, hsm⟩
    have h1 := congrFun hsm i
    have hPpos := hpert_pos m x.1 x.2 i
    have hSpos := hpert_sum_pos m x
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    nlinarith
  choose x hxΔ hxpos hxeig using hex_m
  let r : ℕ → ℝ := fun m ↦ ∑ i : Fin N, pert m (x m) i
  have hGx_le : ∀ m : ℕ, G (x m) ≤ r m • x m := fun m i ↦ by
    have h1 := congrFun (hxeig m) i
    simp only [pert, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hε : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hr_ge : ∀ m : ℕ, nlSpectralRadius G ≤ r m := fun m ↦
    hG.nlSpectralRadius_le_of_mul_le (mk_pos (hxpos m))
      (Finset.sum_pos (fun i _ ↦ hpert_pos m (x m) (hxΔ m) i)
        ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩).le (hGx_le m)
  obtain ⟨xStar, hxStarΔ, φ, hφ, hxlim⟩ := hΔ_compact.tendsto_subseq hxΔ
  have hGx : Tendsto (fun k ↦ G (x (φ k))) atTop (𝓝 (G xStar)) :=
    (hG.continuousOn.continuousWithinAt hxStarΔ.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall fun k ↦ (hxΔ (φ k)).1⟩)
  have hεlim : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1.comp hφ.tendsto_atTop
  have hP_lim : Tendsto (fun k ↦ pert (φ k) (x (φ k))) atTop (𝓝 (G xStar)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa [pert] using ((tendsto_pi_nhds.mp hGx) i).add hεlim
  have hr_lim : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 (∑ i : Fin N, G xStar i)) :=
    tendsto_sum_univ fun i ↦ (tendsto_pi_nhds.mp hP_lim) i
  have hEig_eq : G xStar = (∑ i : Fin N, G xStar i) • xStar :=
    tendsto_nhds_unique hP_lim
      ((hr_lim.smul hxlim).congr fun k ↦ (hxeig (φ k)).symm)
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have hsum0 := hxStarΔ.2
    simp [h0] at hsum0
  have hrStar_nn : 0 ≤ ∑ i : Fin N, G xStar i :=
    Finset.sum_nonneg fun i _ ↦ ort_at (hG.mem_orthant hxStarΔ.1) i
  have hr_le : ∑ i : Fin N, G xStar i ≤ nlSpectralRadius G :=
    hG.le_nlSpectralRadius_of_eigenvector hxStarΔ.1 hxStar_ne hrStar_nn hEig_eq
  have hr_ge_Star : nlSpectralRadius G ≤ ∑ i : Fin N, G xStar i :=
    ge_of_tendsto hr_lim (Eventually.of_forall fun k ↦ hr_ge (φ k))
  have hr_eq : ∑ i : Fin N, G xStar i = nlSpectralRadius G := le_antisymm hr_le hr_ge_Star
  refine ⟨x, r, xStar, φ, hφ, hxStarΔ.1, hxStarΔ.2, fun m ↦ ⟨mk_pos (hxpos m), hGx_le m⟩,
    hxlim, hr_eq ▸ hr_lim, hr_eq ▸ hEig_eq⟩

/-- **Existence of an eigenvector achieving `nlSpectralRadius G` (`fact.achieved`)**:
via Schauder's fixed-point theorem on the standard simplex of perturbations
`G_m x = G x + (m + 1)⁻¹ • 1`. -/
theorem IsGeneralInterference.exists_eigenvector_nlSpectralRadius [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    ∃ x ∈ orthant N, x ≠ 0 ∧ G x = nlSpectralRadius G • x := by
  obtain ⟨_, _, xStar, _, _, hxStar, hxSum, _, _, _, hEig⟩ := hG.exists_perturbed_simplex_eigenseq
  refine ⟨xStar, hxStar, fun h0 ↦ ?_, hEig⟩
  simp [h0] at hxSum

/-- **Collatz–Wielandt lower bound (`fact.ineq_spec` (iii))**:
if `x ∈ orthant N \ {0}` and `λ • x ≤ G x`, then `λ ≤ nlSpectralRadius G`. -/
theorem IsGeneralInterference.le_nlSpectralRadius_of_smul_le
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) (hx0 : x ≠ 0) {l : ℝ}
    (hGx : l • x ≤ G x) : l ≤ nlSpectralRadius G := by
  classical
  have hNne : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx0 (Subsingleton.elim x 0)
  let _ : NeZero N := ⟨(Fin.pos (Classical.arbitrary (Fin N))).ne'⟩
  obtain ⟨xm, r, _, φ, _, _, _, hxm, _, hrlim, _⟩ := hG.exists_perturbed_simplex_eigenseq
  have hs_ne : (Finset.univ.filter fun i : Fin N ↦ 0 < x i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_le_of_ne (ort_at hx i) (Ne.symm hi)⟩⟩
  have hu : (Finset.univ : Finset (Fin N)).Nonempty := ⟨hs_ne.choose, Finset.mem_univ _⟩
  have hl_le : ∀ m : ℕ, l ≤ r m := fun m ↦ by
    obtain ⟨hxm_pos, hGxm_le⟩ := hxm m
    let c₀ : ℝ := Finset.univ.sup' hu fun i ↦ x i / xm m i
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨i₀, hi₀⟩ := hs_ne
      have hlt : 0 < x i₀ / xm m i₀ := div_pos (Finset.mem_filter.mp hi₀).2 (pos_at hxm_pos i₀)
      exact lt_of_lt_of_le hlt (Finset.le_sup' (fun i ↦ x i / xm m i) (Finset.mem_univ i₀))
    have hle : x ≤ c₀ • xm m := fun i ↦ by
      have hsup : x i / xm m i ≤ c₀ := Finset.le_sup' (fun j ↦ x j / xm m j) (Finset.mem_univ i)
      simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (pos_at hxm_pos i)).mp hsup
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hu (fun i ↦ x i / xm m i)
    have hxi₀ : 0 < x i₀ := by
      have := (div_eq_iff (pos_at hxm_pos i₀).ne').mp hi₀.symm
      rw [this]; exact mul_pos hc₀_pos (pos_at hxm_pos i₀)
    have key : l * x i₀ ≤ r m * x i₀ := by
      calc l * x i₀ = (l • x) i₀ := rfl
        _ ≤ G x i₀ := hGx i₀
        _ ≤ G (c₀ • xm m) i₀ :=
            hG.mono hx (smul_ort hc₀_pos.le (posOrthant_subset_orthant N hxm_pos)) hle i₀
        _ = c₀ * G (xm m) i₀ := by
            rw [hG.map_smul (posOrthant_subset_orthant N hxm_pos) hc₀_pos]; rfl
        _ ≤ c₀ * (r m * xm m i₀) := mul_le_mul_of_nonneg_left (hGxm_le i₀) hc₀_pos.le
        _ = r m * (c₀ * xm m i₀) := by ring
        _ = r m * x i₀ := by rw [← (div_eq_iff (pos_at hxm_pos i₀).ne').mp hi₀.symm]
    exact le_of_mul_le_mul_right key hxi₀
  exact ge_of_tendsto hrlim (Eventually.of_forall fun k : ℕ ↦ hl_le (φ k))

/-- Monotonicity of `nlSpectralRadius` under pointwise ordering on `orthant N`. -/
theorem nlSpectralRadius_le_of_le {G₁ G₂ : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG₁ : IsGeneralInterference G₁) (hG₂ : IsGeneralInterference G₂)
    (hle : ∀ x ∈ orthant N, G₁ x ≤ G₂ x) :
    nlSpectralRadius G₁ ≤ nlSpectralRadius G₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [nlSpectralRadius_zero]
  · have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨x, hx, hx0, hGx⟩ := hG₁.exists_eigenvector_nlSpectralRadius
    refine hG₂.le_nlSpectralRadius_of_smul_le hx hx0 ?_
    rw [← hGx]
    exact hle x hx

/-- **Collatz–Wielandt equality (`fact.ineq_spec` (ii))**:
if `N ≥ 1`, `x ∈ posOrthant N`, `0 ≤ λ`, and `G x = λ • x`, then `nlSpectralRadius G = λ`. -/
theorem IsGeneralInterference.nlSpectralRadius_eq_of_eq_smul [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) {l : ℝ} (hl : 0 ≤ l) (hGx : G x = l • x) :
    nlSpectralRadius G = l :=
  le_antisymm (hG.nlSpectralRadius_le_of_mul_le hx hl hGx.le)
    (hG.le_nlSpectralRadius_of_eigenvector (posOrthant_subset_orthant N hx)
      (pos_ne_zero hx) hl hGx)

/-- **Continuity of nonlinear spectral radius under uniform convergence on the unit sphere slice of
an arbitrary norm (`fact.continuity`, `scheduling.tex:886–888`)**: let `p` be any definite
`Seminorm ℝ (Fin N → ℝ)` (i.e. an arbitrary norm on `Fin N → ℝ`), and let `Gseq` be general
interference mappings converging uniformly to a general interference mapping `G` on
`seminormUnitConeSlice p = {x ∈ orthant N | p x = 1}`. Then
`Tendsto (fun n ↦ nlSpectralRadius (Gseq n)) atTop (𝓝 (nlSpectralRadius G))`. -/
theorem tendsto_nlSpectralRadius_of_uniform_seminormSphere [NeZero N]
    (p : Seminorm ℝ (Fin N → ℝ)) (hp : ∀ x : Fin N → ℝ, p x = 0 → x = 0)
    {Gseq : ℕ → (Fin N → ℝ) → (Fin N → ℝ)} {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hGseq : ∀ n, IsGeneralInterference (Gseq n)) (hG : IsGeneralInterference G)
    (hunif : Tendsto (fun n ↦ sSup ((fun x ↦ p (Gseq n x - G x)) '' seminormUnitConeSlice p))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ nlSpectralRadius (Gseq n)) atTop (𝓝 (nlSpectralRadius G)) := by
  classical
  have hp_pos : ∀ {x : Fin N → ℝ}, x ≠ 0 → 0 < p x := fun {x} hx ↦
    (apply_nonneg p x).lt_of_ne' fun h ↦ hx (hp x h)
  have hp_cont : Continuous (p : (Fin N → ℝ) → ℝ) := seminorm_continuous p
  have hcomp : IsCompact (seminormUnitConeSlice p) := isCompact_seminormUnitConeSlice p hp
  have hcontDiff : ∀ n, ContinuousOn (fun x ↦ p (Gseq n x - G x)) (seminormUnitConeSlice p) :=
    fun n ↦ hp_cont.continuousOn.comp
      (((hGseq n).continuousOn.sub hG.continuousOn).mono
        fun _ hx ↦ (mem_seminormUnitConeSlice_iff.mp hx).1)
      (Set.mapsTo_univ _ _)
  have hBdd : ∀ n, BddAbove ((fun x ↦ p (Gseq n x - G x)) '' seminormUnitConeSlice p) := fun n ↦
    (hcomp.image_of_continuousOn (hcontDiff n)).bddAbove
  have herr_le : ∀ n (y : Fin N → ℝ), y ∈ seminormUnitConeSlice p →
      p (Gseq n y - G y) ≤ sSup ((fun x ↦ p (Gseq n x - G x)) '' seminormUnitConeSlice p) :=
    fun n y hy ↦ le_csSup (hBdd n) ⟨y, hy, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨xStar, hxStar_ort, hxStar0, hGxStar⟩ := hG.exists_eigenvector_nlSpectralRadius
  have hxStar_pos : 0 < p xStar := hp_pos hxStar0
  let yStar : Fin N → ℝ := (p xStar)⁻¹ • xStar
  have hyStar_mem : yStar ∈ seminormUnitConeSlice p := by
    rw [mem_seminormUnitConeSlice_iff]
    refine ⟨smul_ort (inv_pos.mpr hxStar_pos).le hxStar_ort, ?_⟩
    simp [yStar, map_smul_eq_mul, Real.norm_eq_abs, inv_mul_cancel₀ hxStar_pos.ne']
  have hyStar_ort : yStar ∈ orthant N := (mem_seminormUnitConeSlice_iff.mp hyStar_mem).1
  have hyStar_p : p yStar = 1 := (mem_seminormUnitConeSlice_iff.mp hyStar_mem).2
  have hGyStar : G yStar = nlSpectralRadius G • yStar := by
    rw [hG.map_smul hxStar_ort (inv_pos.mpr hxStar_pos), hGxStar, smul_comm]
  have hyStar_ne : yStar ≠ 0 := fun h0 ↦ by simp [h0] at hyStar_p
  let S_pos : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < yStar i)
  have hsPos : S_pos.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyStar_ne
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_le_of_ne (ort_at hyStar_ort i) (Ne.symm hi)⟩⟩
  obtain ⟨c_norm, _, hc_pos, _, hnorm_eq⟩ := seminorm_exists_norm_equiv p hp
  have hlower : ∃ N₁ : ℕ, ∀ n ≥ N₁, nlSpectralRadius G - ε < nlSpectralRadius (Gseq n) := by
    let δ₀ : ℝ := S_pos.inf' hsPos (fun i ↦ yStar i)
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hthresh_pos : 0 < (ε / 2) * δ₀ * c_norm := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hunif) ((ε / 2) * δ₀ * c_norm) hthresh_pos
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hunif_lt :
        sSup ((fun x ↦ p (Gseq n x - G x)) '' seminormUnitConeSlice p) <
          (ε / 2) * δ₀ * c_norm := by
      have h := hN₁ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
      · exact h
      · exact le_trans (apply_nonneg p _) (herr_le n yStar hyStar_mem)
    have hdiff_lt : p (Gseq n yStar - G yStar) < (ε / 2) * δ₀ * c_norm :=
      (herr_le n yStar hyStar_mem).trans_lt hunif_lt
    have hcoord : ∀ i ∈ S_pos, |Gseq n yStar i - G yStar i| < (ε / 2) * δ₀ := fun i _ ↦ by
      have h1 : c_norm * ‖Gseq n yStar - G yStar‖ ≤ p (Gseq n yStar - G yStar) :=
        (hnorm_eq _).1
      have h2 : |Gseq n yStar i - G yStar i| ≤ ‖Gseq n yStar - G yStar‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (Gseq n yStar - G yStar) i
      nlinarith
    have h_tight : (nlSpectralRadius G - ε / 2) • yStar ≤ Gseq n yStar := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : 0 < yStar i
      · have hiS : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hic := hcoord i hiS
        have hGi : G yStar i = nlSpectralRadius G * yStar i := congrFun hGyStar i
        have hsub : G yStar i - Gseq n yStar i < (ε / 2) * δ₀ := by
          linarith [neg_abs_le (Gseq n yStar i - G yStar i),
            abs_sub_comm (Gseq n yStar i) (G yStar i)]
        have hδ_le : δ₀ ≤ yStar i := Finset.inf'_le (fun j ↦ yStar j) hiS
        have hed : (ε / 2) * δ₀ ≤ (ε / 2) * yStar i :=
          mul_le_mul_of_nonneg_left hδ_le (half_pos hε).le
        linarith [show (nlSpectralRadius G - ε / 2) * yStar i =
          nlSpectralRadius G * yStar i - (ε / 2) * yStar i by ring]
      · have hyi0 : yStar i = 0 := le_antisymm (le_of_not_gt hi) (ort_at hyStar_ort i)
        rw [hyi0, mul_zero]
        exact ort_at ((hGseq n).mem_orthant hyStar_ort) i
    have hle := (hGseq n).le_nlSpectralRadius_of_smul_le hyStar_ort hyStar_ne h_tight
    linarith
  have hupper : ∃ N₂ : ℕ, ∀ n ≥ N₂, nlSpectralRadius (Gseq n) < nlSpectralRadius G + ε := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ n ≥ k, nlSpectralRadius G + ε ≤ nlSpectralRadius (Gseq n) := fun k ↦
      hnot k
    choose nseq hn_ge hρ_ge using hex
    have hex_ev : ∀ k : ℕ, ∃ x ∈ seminormUnitConeSlice p,
        Gseq (nseq k) x = nlSpectralRadius (Gseq (nseq k)) • x := fun k ↦ by
      obtain ⟨z, hz, hz0, hGz⟩ := (hGseq (nseq k)).exists_eigenvector_nlSpectralRadius
      have hnz : 0 < p z := hp_pos hz0
      refine ⟨(p z)⁻¹ • z, mem_seminormUnitConeSlice_iff.mpr
        ⟨smul_ort (inv_pos.mpr hnz).le hz, ?_⟩, ?_⟩
      · simp [map_smul_eq_mul, Real.norm_eq_abs, inv_mul_cancel₀ hnz.ne']
      · rw [(hGseq (nseq k)).map_smul hz (inv_pos.mpr hnz), hGz, smul_comm]
    choose yseq hy_mem hy_eig using hex_ev
    obtain ⟨yLim, hyLim_mem, φ, hφ, hylim⟩ := hcomp.tendsto_subseq hy_mem
    have hyLim_ort : yLim ∈ orthant N := (mem_seminormUnitConeSlice_iff.mp hyLim_mem).1
    have hyLim_p : p yLim = 1 := (mem_seminormUnitConeSlice_iff.mp hyLim_mem).2
    have hGyLim : Tendsto (fun k ↦ G (yseq (φ k))) atTop (𝓝 (G yLim)) :=
      (hG.continuousOn.continuousWithinAt hyLim_ort).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hylim,
          Eventually.of_forall fun k ↦ (mem_seminormUnitConeSlice_iff.mp (hy_mem (φ k))).1⟩)
    have hn_atTop : Tendsto (fun k ↦ nseq (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ hn_ge (φ k)) hφ.tendsto_atTop
    have herr_lim :
        Tendsto (fun k ↦ p (Gseq (nseq (φ k)) (yseq (φ k)) - G (yseq (φ k)))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif.comp hn_atTop)
        (fun k ↦ apply_nonneg p _) (fun k ↦ herr_le (nseq (φ k)) (yseq (φ k)) (hy_mem (φ k)))
    have hdiff_zero :
        Tendsto (fun k ↦ Gseq (nseq (φ k)) (yseq (φ k)) - G (yseq (φ k))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp herr_lim) (c_norm * δ) (mul_pos hc_pos hδ)
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)] at h1
      have h2 := (hnorm_eq (Gseq (nseq (φ k)) (yseq (φ k)) - G (yseq (φ k)))).1
      rw [dist_zero_right]
      exact lt_of_mul_lt_mul_left (h2.trans_lt h1) hc_pos.le
    have hGseq_lim : Tendsto (fun k ↦ Gseq (nseq (φ k)) (yseq (φ k))) atTop (𝓝 (G yLim)) := by
      have hsum := hdiff_zero.add hGyLim
      simpa using hsum
    have hnorm_lim :
        Tendsto (fun k ↦ p (Gseq (nseq (φ k)) (yseq (φ k)))) atTop (𝓝 (p (G yLim))) :=
      (hp_cont.tendsto _).comp hGseq_lim
    have hnorm_eq_ρ :
        ∀ k, p (Gseq (nseq (φ k)) (yseq (φ k))) = nlSpectralRadius (Gseq (nseq (φ k))) :=
      fun k ↦ by
        rw [hy_eig (φ k), map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_nonneg (nlSpectralRadius_nonneg _),
          (mem_seminormUnitConeSlice_iff.mp (hy_mem (φ k))).2, mul_one]
    have hρ_lim :
        Tendsto (fun k ↦ nlSpectralRadius (Gseq (nseq (φ k)))) atTop (𝓝 (p (G yLim))) :=
      hnorm_lim.congr hnorm_eq_ρ
    have hEig_lim : G yLim = p (G yLim) • yLim :=
      tendsto_nhds_unique hGseq_lim ((hρ_lim.smul hylim).congr fun k ↦ (hy_eig (φ k)).symm)
    have hyLim_ne : yLim ≠ 0 := fun h0 ↦ by simp [h0] at hyLim_p
    have hle_rad : p (G yLim) ≤ nlSpectralRadius G :=
      hG.le_nlSpectralRadius_of_eigenvector hyLim_ort hyLim_ne (apply_nonneg p _) hEig_lim
    have hge_rad : nlSpectralRadius G + ε ≤ p (G yLim) :=
      ge_of_tendsto hρ_lim (Eventually.of_forall fun k ↦ hρ_ge (φ k))
    linarith
  obtain ⟨N₁, hN₁⟩ := hlower
  obtain ⟨N₂, hN₂⟩ := hupper
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₁ n (le_trans (le_max_left _ _) hn)],
    by linarith [hN₂ n (le_trans (le_max_right _ _) hn)]⟩

/-- Specialization of `tendsto_nlSpectralRadius_of_uniform_seminormSphere` (`fact.continuity`) to a
`MonotoneNorm N`. -/
theorem tendsto_nlSpectralRadius_of_uniform_unitSphere [NeZero N] (ν : MonotoneNorm N)
    {Gseq : ℕ → (Fin N → ℝ) → (Fin N → ℝ)} {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hGseq : ∀ n, IsGeneralInterference (Gseq n)) (hG : IsGeneralInterference G)
    (hunif : Tendsto (fun n ↦ sSup ((fun x ↦ ν (Gseq n x - G x)) '' unitConeSlice ν))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ nlSpectralRadius (Gseq n)) atTop (𝓝 (nlSpectralRadius G)) := by
  refine tendsto_nlSpectralRadius_of_uniform_seminormSphere ν.toSeminorm
    (fun x hx ↦ ν.eq_zero_iff.mp (by simpa using hx)) hGseq hG ?_
  simpa [unitConeSlice_eq_seminormUnitConeSlice] using hunif

end SpectralRadius

section LinearAndSpectralGauge

variable {N : ℕ}

/-- The nonlinear spectral radius of the identically zero mapping is `0`. -/
theorem nlSpectralRadius_const_zero (N : ℕ) :
    nlSpectralRadius (fun _ : Fin N → ℝ ↦ (0 : Fin N → ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact nlSpectralRadius_zero _
  · have hG : IsGeneralInterference (fun _ : Fin N → ℝ ↦ (0 : Fin N → ℝ)) :=
      (isGeneralInterference_def _).mpr
        ⟨continuousOn_const, fun _ _ ↦ zero_ort, fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩
    exact le_antisymm
      (hG.nlSpectralRadius_le_of_mul_le (ones_pos N) le_rfl fun _ ↦ by simp)
      (nlSpectralRadius_nonneg _)

/-- For an entrywise nonnegative matrix `M`, `nlSpectralRadius (fun x ↦ M *ᵥ x)` coincides with
`Matrix.perronRoot M` (`scheduling.tex`, discussion following `def.nl_radius`). -/
theorem nlSpectralRadius_mulVec_eq_perronRoot {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    nlSpectralRadius (fun x ↦ M *ᵥ x) = Matrix.perronRoot M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [nlSpectralRadius_zero, Matrix.perronRoot_eq_zero_of_isEmpty]
  · have : NeZero N := ⟨hN.ne'⟩
    have hG : IsGeneralInterference (fun x ↦ M *ᵥ x) := isGeneralInterference_mulVec hM
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set γ : ℝ := Matrix.perronRoot M + ε
      have hlt : Matrix.perronRoot M < γ := lt_add_of_pos_right _ hε
      have hw : Matrix.perronWeight M γ ∈ posOrthant N :=
        mk_pos fun i ↦ Matrix.perronWeight_pos (fun a b ↦ hM a b) hlt i
      exact hG.nlSpectralRadius_le_of_mul_le hw ((Matrix.perronRoot_nonneg M).trans hlt.le)
        fun i ↦ (Matrix.mulVec_perronWeight_lt hlt i).le
    · obtain ⟨r, hr0, hspec, v, hv0, hvne, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
      have hr_eq : Matrix.perronRoot M = r := by
        rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      exact hr_eq ▸ hG.le_nlSpectralRadius_of_eigenvector (mk_ort hv0) hvne hr0 hMv

/-- Left-multiplying a general interference mapping `G` by `Matrix.diagonal x` for `x ∈ orthant N`
preserves `IsGeneralInterference`. -/
theorem IsGeneralInterference.diagonal_mul {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    IsGeneralInterference (fun y ↦ Matrix.diagonal x *ᵥ G y) := by
  rw [isGeneralInterference_iff_coords]
  intro i
  have hcoord : (fun y ↦ (Matrix.diagonal x *ᵥ G y) i) = fun y ↦ x i * G y i := by
    ext y; simp [Matrix.mulVec_diagonal]
  rw [hcoord, isGeneralInterferenceFn_def]
  refine ⟨continuousOn_const.mul
      ((continuous_apply i).continuousOn.comp hG.continuousOn (Set.mapsTo_univ _ _)),
    fun y hy ↦ mul_nonneg (ort_at hx i) (ort_at (hG.mem_orthant hy) i),
    fun y₁ y₂ hy₁ hy₂ hle ↦ mul_le_mul_of_nonneg_left (hG.mono hy₁ hy₂ hle i) (ort_at hx i),
    fun y hy α hα ↦ ?_⟩
  have hsm := congrFun (hG.map_smul hy hα) i
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [hsm]; ring

/-- Left-multiplying a standard interference mapping `T` by `Matrix.diagonal s` for
`s ∈ posOrthant N` preserves `IsStandardInterference`. -/
theorem IsStandardInterference.diagonal_mul {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    IsStandardInterference (fun y ↦ Matrix.diagonal s *ᵥ T y) := by
  rw [isStandardInterference_iff_coords]
  intro i
  have hcoord : (fun y ↦ (Matrix.diagonal s *ᵥ T y) i) = fun y ↦ s i * T y i := by
    ext y; simp [Matrix.mulVec_diagonal]
  rw [hcoord, isStandardInterferenceFn_def]
  refine ⟨continuousOn_const.mul
      ((continuous_apply i).continuousOn.comp hT.continuousOn (Set.mapsTo_univ _ _)),
    fun y hy ↦ mul_pos (pos_at hs i) (pos_at (hT.mem_posOrthant hy) i),
    fun y₁ y₂ hy₁ hy₂ hle ↦ mul_le_mul_of_nonneg_left (hT.mono hy₁ hy₂ hle i) (pos_at hs i).le,
    fun y hy α hα ↦ ?_⟩
  calc s i * T (α • y) i < s i * (α * T y i) :=
        mul_lt_mul_of_pos_left (hT.scalable hy hα i) (pos_at hs i)
    _ = α * (s i * T y i) := by ring

/-- The **spectral gauge** $g_G(x) := \rho(\mathrm{diag}(x) G)$ (`proposition.qnorm`). -/
noncomputable def spectralGauge (G : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) : ℝ :=
  nlSpectralRadius (fun y ↦ Matrix.diagonal x *ᵥ G y)

/-- Definitional expansion of `spectralGauge`. -/
theorem spectralGauge_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    spectralGauge G = fun x ↦ nlSpectralRadius (fun y ↦ Matrix.diagonal x *ᵥ G y) := by rfl

/-- Evaluation of `spectralGauge`. -/
@[simp]
theorem spectralGauge_apply (G : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    spectralGauge G x = nlSpectralRadius (fun y ↦ Matrix.diagonal x *ᵥ G y) := by rfl

/-- `spectralGauge G x` is always nonnegative. -/
theorem spectralGauge_nonneg (G : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    0 ≤ spectralGauge G x := nlSpectralRadius_nonneg _

/-- `spectralGauge G 0 = 0`. -/
theorem spectralGauge_zero (G : (Fin N → ℝ) → (Fin N → ℝ)) : spectralGauge G 0 = 0 := by
  have hzero : (fun y ↦ Matrix.diagonal (0 : Fin N → ℝ) *ᵥ G y) = fun _ ↦ 0 := by ext y i; simp
  rw [spectralGauge_apply, hzero, nlSpectralRadius_const_zero]

/-- For an entrywise nonnegative matrix `M` and `x ∈ orthant N`, `spectralGauge (fun y ↦ M *ᵥ y) x`
equals `Matrix.perronRoot (Matrix.diagonal x * M)`. -/
theorem spectralGauge_mulVec {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    spectralGauge (fun y ↦ M *ᵥ y) x = Matrix.perronRoot (Matrix.diagonal x * M) := by
  have hcomp : (fun y ↦ Matrix.diagonal x *ᵥ (M *ᵥ y)) =
      fun y ↦ (Matrix.diagonal x * M) *ᵥ y := by ext y i; rw [Matrix.mulVec_mulVec]
  rw [spectralGauge_apply, hcomp]
  exact nlSpectralRadius_mulVec_eq_perronRoot fun i j ↦ by
    rw [Matrix.diagonal_mul]; exact mul_nonneg (ort_at hx i) (hM i j)

/-- Positive homogeneity of `spectralGauge G` on `orthant N` (`proposition.qnorm` (i)). -/
theorem IsGeneralInterference.spectralGauge_smul {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {α : ℝ} (hα : 0 < α) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    spectralGauge G (α • x) = α * spectralGauge G x := by
  have hsm : (fun y ↦ Matrix.diagonal (α • x) *ᵥ G y) =
      fun y ↦ α • (Matrix.diagonal x *ᵥ G y) := by
    ext y i; simp [Matrix.diagonal_smul, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  rw [spectralGauge_apply, spectralGauge_apply, hsm]
  exact (hG.diagonal_mul hx).nlSpectralRadius_smul hα

/-- Monotonicity of `spectralGauge G` on `orthant N` (`proposition.qnorm` (iii)). -/
theorem IsGeneralInterference.spectralGauge_mono {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N)
    (hxy : x ≤ y) : spectralGauge G x ≤ spectralGauge G y :=
  nlSpectralRadius_le_of_le (hG.diagonal_mul hx) (hG.diagonal_mul hy) fun u hu i ↦ by
    simp only [Matrix.mulVec_diagonal]
    exact mul_le_mul_of_nonneg_right (hxy i) (ort_at (hG.mem_orthant hu) i)

/-- Continuity of `spectralGauge G` on `orthant N` (`proposition.qnorm` (iv),
`scheduling.tex:342–352`). -/
theorem IsGeneralInterference.continuousOn_spectralGauge [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    ContinuousOn (spectralGauge G) (orthant N) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hu
  have hu_val : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x.1) :=
    (continuous_subtype_val.tendsto x).comp hu
  let ν : MonotoneNorm N := weightedL1Norm (ones_pos N)
  have hne : (unitConeSlice ν).Nonempty := unitConeSlice_nonempty ν
  have hcont_normG : ContinuousOn (fun y ↦ ν (G y)) (unitConeSlice ν) :=
    ν.continuous.continuousOn.comp
      (hG.continuousOn.mono fun _ hy ↦ (mem_unitConeSlice_iff.mp hy).1) (Set.mapsTo_univ _ _)
  obtain ⟨y₀, _, hmax⟩ := (isCompact_unitConeSlice ν).exists_isMaxOn hne hcont_normG
  set B : ℝ := ν (G y₀)
  let Gseq : ℕ → (Fin N → ℝ) → (Fin N → ℝ) := fun n y ↦ Matrix.diagonal (u n).1 *ᵥ G y
  let Gx : (Fin N → ℝ) → (Fin N → ℝ) := fun y ↦ Matrix.diagonal x.1 *ᵥ G y
  have hGseq : ∀ n, IsGeneralInterference (Gseq n) := fun n ↦ hG.diagonal_mul (u n).2
  have hGx : IsGeneralInterference Gx := hG.diagonal_mul x.2
  have hbound : ∀ n, sSup ((fun y ↦ ν (Gseq n y - Gx y)) '' unitConeSlice ν) ≤
      ‖(u n).1 - x.1‖ * B := fun n ↦ by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hpoint : ν (Gseq n y - Gx y) ≤ ‖(u n).1 - x.1‖ * ν (G y) := by
      simp only [ν, weightedL1Norm_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Gseq, Gx, Pi.sub_apply, Matrix.mulVec_diagonal, one_mul]
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((u n).1 - x.1) i) (abs_nonneg (G y i))
    exact hpoint.trans (mul_le_mul_of_nonneg_left (hmax hy) (norm_nonneg _))
  have hsSup_nn : ∀ n, 0 ≤ sSup ((fun y ↦ ν (Gseq n y - Gx y)) '' unitConeSlice ν) := fun n ↦
    Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact ν.nonneg _)
  have hunif : Tendsto (fun n ↦ sSup ((fun y ↦ ν (Gseq n y - Gx y)) '' unitConeSlice ν))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_val).mul_const B) hsSup_nn hbound
  simpa [Function.comp_def] using
    tendsto_nlSpectralRadius_of_uniform_unitSphere ν hGseq hGx hunif

/-- Extension of convexity of `spectralGauge G` from `posOrthant N` to `orthant N` via
`continuousOn_spectralGauge` (`prop.norm`, `scheduling.tex:367`). -/
theorem IsGeneralInterference.convexOn_orthant_spectralGauge_of_posOrthant [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge G)) :
    ConvexOn ℝ (orthant N) (spectralGauge G) := by
  refine ⟨convex_orthant N, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let e : Fin N → ℝ := fun _ ↦ 1
  let xSeq : ℕ → Fin N → ℝ := fun k ↦ x + ((k : ℝ) + 1)⁻¹ • e
  let ySeq : ℕ → Fin N → ℝ := fun k ↦ y + ((k : ℝ) + 1)⁻¹ • e
  have hxSeq_pos : ∀ k, xSeq k ∈ posOrthant N := fun k ↦
    mk_pos fun i ↦ add_pos_of_nonneg_of_pos (ort_at hx i) (mul_pos (by positivity) zero_lt_one)
  have hySeq_pos : ∀ k, ySeq k ∈ posOrthant N := fun k ↦
    mk_pos fun i ↦ add_pos_of_nonneg_of_pos (ort_at hy i) (mul_pos (by positivity) zero_lt_one)
  have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hx_lim : Tendsto xSeq atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa [xSeq, e] using tendsto_const_nhds.add hinv0
  have hy_lim : Tendsto ySeq atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa [ySeq, e] using tendsto_const_nhds.add hinv0
  have hcont := hG.continuousOn_spectralGauge
  have hgx_lim : Tendsto (fun k ↦ spectralGauge G (xSeq k)) atTop (𝓝 (spectralGauge G x)) :=
    (hcont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_lim,
        Eventually.of_forall fun k ↦ posOrthant_subset_orthant N (hxSeq_pos k)⟩)
  have hgy_lim : Tendsto (fun k ↦ spectralGauge G (ySeq k)) atTop (𝓝 (spectralGauge G y)) :=
    (hcont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy_lim,
        Eventually.of_forall fun k ↦ posOrthant_subset_orthant N (hySeq_pos k)⟩)
  have hgc_lim : Tendsto (fun k ↦ spectralGauge G (a • xSeq k + b • ySeq k)) atTop
      (𝓝 (spectralGauge G (a • x + b • y))) :=
    (hcont.continuousWithinAt (convex_orthant N hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(hx_lim.const_smul a).add (hy_lim.const_smul b),
        Eventually.of_forall fun k ↦
          posOrthant_subset_orthant N (convex_posOrthant N (hxSeq_pos k) (hySeq_pos k) ha hb hab)⟩)
  exact le_of_tendsto_of_tendsto hgc_lim ((hgx_lim.const_mul a).add (hgy_lim.const_mul b))
    (Eventually.of_forall fun k ↦ hconv.2 (hxSeq_pos k) (hySeq_pos k) ha hb hab)

end LinearAndSpectralGauge

attribute [nolint defsWithUnderscore] nlSpectralRadius spectralGauge

end Papers.arxiv_2507_23707
