/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.OperatorDilation.PolydiscModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shared Paper Definitions, 1D Julia--Carathéodory, Bidisc Ando, and Realizations

Formalizes Sections 1 (`intro.tex`) and 2 (`singularitiesSAd.tex:1-116`) of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`):
* `\label{card2}` (Theorem 1.2): `bidisc_schur_model_agler_tfae`, `bidisc_ando_general_bound`,
  `card2_literal_counterexample`.
* `\label{caratheodedorytheorem}` (Theorem 1.5): `caratheodory_1d_tfae`.
* `\label{JuliaQuotientOnDd}`, `\label{B-point-phi}` (Defs. 1.4, 2.1--2.7): `polydiscBoundary`,
  `juliaQuotient`, `juliaLiminf`, `IsNTApproach`, `IsNTSeq`, `HasNTLimit`, `IsCarapoint`,
  `IsBPoint`, `isCarapoint_iff_isBPoint`, `HasAngularGradient`, `IsCPointOfFun`.
* `\label{genmodel}`, `\label{Clustersetattau}` (Defs. 1.7--1.11,
  2.9--2.10): `GeneralizedModel`, `GeneralizedRealization`, `GeneralizedUnitaryRealization`,
  `IsCPointOfModel`, `IsBPointOfModel`, `modelClusterSet`, `IsOpCarapoint`,
  `IsDesingularizedModel`, `ExtendsAnalyticallyAt`, `posHalfSpace`, `HasDirDeriv`,
  `IsDirectionallyDifferentiableAt`.
* `\label{realizationtheoremschuragler}` (Thm. 2.11) & `\label{mu=la}` (Rem. 2.12):
  `schurAgler_iff_exists_unitaryRealization`, `model_diag_identity`.

Compiled-source discrepancy (`intro.tex:13-24`, `arXiv:2508.13742v2`): item (3)
literally prints RHS `sup_{λ ∈ 𝔻²} |φ(λ)|` instead of `1`, which holds for `φ ≡ 2`
(`card2_literal_counterexample`). Replacing the bound by `≤ 1` restores the equivalence
(`bidisc_schur_model_agler_tfae`), while the general bound `≤ M` is `bidisc_ando_general_bound`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u v

/-! ### Section 1: Polydisc Boundary and Julia Quotient -/

section BoundaryAndJulia
variable {d : ℕ}

/-- The topological boundary `∂𝔻^d = frontier (polydisc d)` of the open unit polydisc. -/
def polydiscBoundary (d : ℕ) : Set (Fin d → ℂ) := frontier (polydisc d)

/-- Membership characterization of `polydiscBoundary`. -/
theorem mem_polydiscBoundary {τ : Fin d → ℂ} :
    τ ∈ polydiscBoundary d ↔ (∀ j, ‖τ j‖ ≤ 1) ∧ ∃ j, ‖τ j‖ = 1 := by
  have hpol : polydisc d = Set.univ.pi fun _ : Fin d ↦ ball (0 : ℂ) 1 := by
    ext z; simp [mem_polydisc]
  have hcl : closure (polydisc d) = Set.univ.pi fun _ : Fin d ↦ closedBall (0 : ℂ) 1 := by
    rw [hpol, closure_pi_set]; exact Set.pi_congr rfl fun _ _ ↦ closure_ball (0 : ℂ) one_ne_zero
  rw [polydiscBoundary, frontier, (isOpen_polydisc d).interior_eq, Set.mem_sdiff, hcl]
  simp only [mem_univ_pi, mem_closedBall_zero_iff, mem_polydisc, not_forall, not_lt]
  exact ⟨fun ⟨hle, j, hj⟩ ↦ ⟨hle, j, le_antisymm (hle j) hj⟩, fun ⟨hle, j, hj⟩ ↦ ⟨hle, j, hj.ge⟩⟩

/-- Every point on `polydiscBoundary d` has `ℓ^∞` norm equal to `1`. -/
theorem norm_eq_one_of_mem_polydiscBoundary {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    ‖τ‖ = 1 := by
  obtain ⟨hle, j, hj⟩ := mem_polydiscBoundary.mp hτ
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hle) (hj ▸ norm_le_pi_norm τ j)

/-- For `0 < d`, the distinguished boundary torus `𝕋^d` is contained in `∂𝔻^d`. -/
theorem distinguishedTorus_subset_polydiscBoundary (hd : 0 < d) :
    distinguishedTorus d ⊆ polydiscBoundary d := fun _ hτ ↦
  mem_polydiscBoundary.mpr
    ⟨fun j ↦ (mem_distinguishedTorus.mp hτ j).le, ⟨0, hd⟩, mem_distinguishedTorus.mp hτ ⟨0, hd⟩⟩

/-- Every point `z ∈ polydisc d` has `ℓ^∞` norm strictly less than `1`. -/
theorem norm_lt_one_of_mem_polydisc {z : Fin d → ℂ} (hz : z ∈ polydisc d) : ‖z‖ < 1 :=
  (pi_norm_lt_iff zero_lt_one).mpr (mem_polydisc.mp hz)

/-- Scaling a boundary point `τ ∈ ∂𝔻^d` by `r ∈ [0, 1)` produces a point in `polydisc d`. -/
theorem smul_mem_polydisc_of_mem_polydiscBoundary {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : (r : ℂ) • τ ∈ polydisc d :=
  mem_polydisc.mpr fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 ((mem_polydiscBoundary.mp hτ).1 j)).trans_lt hr1

/-- The **Julia quotient** `J_φ(z) = (1 - |φ(z)|) / (1 - ‖z‖_∞)` on `ℂ^d`. -/
def juliaQuotient {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℝ := (1 - ‖φ z‖) / (1 - ‖z‖)

/-- Simplification of `juliaQuotient φ z`. -/
theorem juliaQuotient_apply (φ : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    juliaQuotient φ z = (1 - ‖φ z‖) / (1 - ‖z‖) := by unfold juliaQuotient; rfl

/-- The Julia quotient of a Schur function is nonnegative at every point of `polydisc d`. -/
theorem juliaQuotient_nonneg {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurOn (polydisc d) φ)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) : 0 ≤ juliaQuotient φ z :=
  div_nonneg (sub_nonneg.mpr (hφ.norm_le_one hz)) (sub_pos.mpr (norm_lt_one_of_mem_polydisc hz)).le

/-- The lower limit `liminf_{z → τ, z ∈ 𝔻^d} J_φ(z)` in `EReal`. -/
@[expose] def juliaLiminf {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) : EReal :=
  Filter.liminf (fun z ↦ (juliaQuotient φ z : EReal)) (𝓝[polydisc d] τ)

/-- For a Schur function on `polydisc d`, `juliaLiminf φ τ` is nonnegative. -/
theorem juliaLiminf_nonneg {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurOn (polydisc d) φ)
    {τ : Fin d → ℂ} : (0 : EReal) ≤ juliaLiminf φ τ := by
  dsimp only [juliaLiminf]; refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz; exact_mod_cast juliaQuotient_nonneg hφ hz

/-- If `a < juliaLiminf φ τ`, then `a < (juliaQuotient φ z : EReal)` holds eventually along
`𝓝[polydisc d] τ`. -/
theorem eventually_lt_of_lt_juliaLiminf {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} {a : EReal}
    (h : a < juliaLiminf φ τ) : ∀ᶠ z in 𝓝[polydisc d] τ, a < (juliaQuotient φ z : EReal) := by
  dsimp only [juliaLiminf] at h
  exact eventually_lt_of_lt_liminf h (by isBoundedDefault)

/-- Pulling back `juliaLiminf` along a filter map tending to `𝓝[polydisc d] τ` gives a lower bound
on the pulled-back `liminf`. -/
theorem juliaLiminf_le_liminf_comp {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ}
    {α : Type*} {l : Filter α} {g : α → Fin d → ℂ}
    (hg : Tendsto g l (𝓝[polydisc d] τ)) :
    juliaLiminf φ τ ≤ Filter.liminf (fun x ↦ (juliaQuotient φ (g x) : EReal)) l := by
  dsimp only [juliaLiminf]; exact liminf_le_liminf_of_le hg

end BoundaryAndJulia

/-! ### Section 2: Non-Tangential Approach, Carapoints, B-Points, and C-Points -/

section NTAndPoints
variable {d : ℕ}

/-- A set `S ⊆ 𝔻^d` **approaches `τ` non-tangentially**. -/
def IsNTApproach {d : ℕ} (S : Set (Fin d → ℂ)) (τ : Fin d → ℂ) : Prop :=
  S ⊆ polydisc d ∧ τ ∈ closure S ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)

/-- Characterization of `IsNTApproach`. -/
theorem isNTApproach_iff {S : Set (Fin d → ℂ)} {τ : Fin d → ℂ} : IsNTApproach S τ ↔
    S ⊆ polydisc d ∧ τ ∈ closure S ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖) := Iff.rfl

/-- A sequence `z : ℕ → 𝔻^d` **approaches `τ` non-tangentially**. -/
def IsNTSeq {d : ℕ} (z : ℕ → Fin d → ℂ) (τ : Fin d → ℂ) : Prop :=
  (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ n, ‖z n - τ‖ ≤ c * (1 - ‖z n‖)

/-- Characterization of `IsNTSeq`. -/
theorem isNTSeq_iff {z : ℕ → Fin d → ℂ} {τ : Fin d → ℂ} : IsNTSeq z τ ↔
    (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n, ‖z n - τ‖ ≤ c * (1 - ‖z n‖) := Iff.rfl

/-- A map `f : (Fin d → ℂ) → E` has **non-tangential limit** `L` at `τ`. -/
def HasNTLimit {d : ℕ} {E : Type*} [TopologicalSpace E] (f : (Fin d → ℂ) → E)
    (τ : Fin d → ℂ) (L : E) : Prop :=
  ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → Tendsto f (𝓝[S] τ) (𝓝 L)

/-- Characterization of `HasNTLimit`. -/
theorem hasNTLimit_iff {E : Type*} [TopologicalSpace E] {f : (Fin d → ℂ) → E}
    {τ : Fin d → ℂ} {L : E} :
    HasNTLimit f τ L ↔ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → Tendsto f (𝓝[S] τ) (𝓝 L) := Iff.rfl

/-- Every non-tangential approach set `S` at `τ` has a nontrivial neighborhood filter `𝓝[S] τ`. -/
theorem IsNTApproach.nhdsWithin_neBot {S : Set (Fin d → ℂ)} {τ : Fin d → ℂ}
    (hS : IsNTApproach S τ) : (𝓝[S] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hS.2.1

/-- The union of two non-tangential approach sets at `τ` approaches `τ` non-tangentially. -/
theorem IsNTApproach.union {S₁ S₂ : Set (Fin d → ℂ)} {τ : Fin d → ℂ}
    (h₁ : IsNTApproach S₁ τ) (h₂ : IsNTApproach S₂ τ) : IsNTApproach (S₁ ∪ S₂) τ := by
  obtain ⟨hsub₁, hcl₁, c₁, hc₁, hbd₁⟩ := h₁; obtain ⟨hsub₂, _, c₂, _, hbd₂⟩ := h₂
  refine ⟨union_subset hsub₁ hsub₂, closure_mono subset_union_left hcl₁, max c₁ c₂,
    lt_of_lt_of_le hc₁ (le_max_left _ _), fun z hz ↦ ?_⟩
  have h1z : 0 ≤ 1 - ‖z‖ :=
    (sub_pos.mpr (norm_lt_one_of_mem_polydisc (union_subset hsub₁ hsub₂ hz))).le
  rcases hz with hz | hz
  · exact (hbd₁ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1z)
  · exact (hbd₂ z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1z)

private lemma radialSeq_spec :
    (∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith [one_div_pos.mpr hpos]⟩
  · have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Function.comp_apply, add_assoc]; norm_num
    simpa using tendsto_const_nhds.sub hzero

private lemma norm_smul_sub_self_of_mem_boundary {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ‖(r : ℂ) • τ‖ = r ∧ ‖(r : ℂ) • τ - τ‖ = 1 - r := by
  have hτ1 : ‖τ‖ = 1 := norm_eq_one_of_mem_polydiscBoundary hτ
  refine ⟨by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hτ1, mul_one], ?_⟩
  rw [show (r : ℂ) • τ - τ = -(((1 - r : ℝ) : ℂ) • τ) by push_cast; module, norm_neg,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1), hτ1, mul_one]

/-- The open radial segment `{r • τ | r ∈ (0, 1)}` approaches `τ ∈ ∂𝔻^d` non-tangentially. -/
theorem isNTApproach_radial {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    IsNTApproach ((fun r : ℝ ↦ (r : ℂ) • τ) '' Set.Ioo (0 : ℝ) 1) τ := by
  refine ⟨fun _ ⟨r, ⟨hr0, hr1⟩, hr⟩ ↦ hr ▸ smul_mem_polydisc_of_mem_polydiscBoundary hτ hr0.le hr1,
    Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, 1, one_pos, fun _ ⟨r, ⟨hr0, hr1⟩, hr⟩ ↦ ?_⟩
  · let r : ℝ := max (1 / 2) (1 - ε / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨(r : ℂ) • τ, ⟨r, ⟨hr0, hr1⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, (norm_smul_sub_self_of_mem_boundary hτ hr0.le hr1.le).2]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  · obtain ⟨h1, h2⟩ := norm_smul_sub_self_of_mem_boundary hτ hr0.le hr1.le
    rw [← hr, h1, h2, one_mul]

/-- The radial sequence `n ↦ (1 - 1 / (n + 2)) • τ` approaches `τ ∈ ∂𝔻^d` non-tangentially. -/
theorem isNTSeq_radial {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    IsNTSeq (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ) τ := by
  obtain ⟨hr, hlim⟩ := radialSeq_spec
  refine ⟨fun n ↦ smul_mem_polydisc_of_mem_polydiscBoundary hτ (hr n).1.le (hr n).2,
    by simpa using ((Complex.continuous_ofReal.tendsto 1).comp hlim).smul_const τ,
    1, one_pos, fun n ↦ ?_⟩
  obtain ⟨h1, h2⟩ := norm_smul_sub_self_of_mem_boundary hτ (hr n).1.le (hr n).2.le
  rw [h1, h2, one_mul]

/-- The range of a non-tangential sequence at `τ` is a non-tangential approach set at `τ`. -/
theorem IsNTSeq.isNTApproach_range {z : ℕ → Fin d → ℂ} {τ : Fin d → ℂ} (hz : IsNTSeq z τ) :
    IsNTApproach (Set.range z) τ := by
  obtain ⟨hmem, hlim, c, hc, hbd⟩ := hz
  exact ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hmem n,
    mem_closure_of_tendsto hlim (Eventually.of_forall Set.mem_range_self),
    c, hc, fun _ ⟨n, hn⟩ ↦ hn ▸ hbd n⟩

/-- A function with non-tangential limit `L` at `τ` converges along every NT sequence. -/
theorem HasNTLimit.tendsto_of_isNTSeq {E : Type*} [TopologicalSpace E] {f : (Fin d → ℂ) → E}
    {τ : Fin d → ℂ} {L : E} (hf : HasNTLimit f τ L) {z : ℕ → Fin d → ℂ} (hz : IsNTSeq z τ) :
    Tendsto (fun n ↦ f (z n)) atTop (𝓝 L) :=
  (hf (Set.range z) hz.isNTApproach_range).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hz.2.1, Eventually.of_forall Set.mem_range_self⟩)

/-- Sequential characterization of `HasNTLimit`. -/
theorem hasNTLimit_iff_forall_isNTSeq {E : Type*} [TopologicalSpace E] {f : (Fin d → ℂ) → E}
    {τ : Fin d → ℂ} {L : E} :
    HasNTLimit f τ L ↔ ∀ z, IsNTSeq z τ → Tendsto (fun n ↦ f (z n)) atTop (𝓝 L) := by
  refine ⟨fun hf _ hz ↦ hf.tendsto_of_isNTSeq hz, fun hseq S hS ↦ ?_⟩
  by_contra hnt; rw [Filter.tendsto_def] at hnt; push Not at hnt; obtain ⟨U, hU, hnot⟩ := hnt
  have hpick : ∀ n : ℕ, ∃ w ∈ S, dist w τ < 1 / ((n : ℝ) + 1) ∧ f w ∉ U := fun n ↦ by
    by_contra hnone; push Not at hnone
    exact hnot <| Filter.mem_of_superset
      (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds τ (by positivity : (0 : ℝ) < 1 / (n + 1))))
        self_mem_nhdsWithin) fun w ⟨hb, hS⟩ ↦ hnone w hS (mem_ball.mp hb)
  choose z hzS hzdist hzU using hpick
  have hzlim : Tendsto z atTop (𝓝 τ) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hzdist n).trans <| (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN⟩
  obtain ⟨c, hc, hbd⟩ := hS.2.2
  have hfz := hseq z ⟨fun n ↦ hS.1 (hzS n), hzlim, c, hc, fun n ↦ hbd (z n) (hzS n)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfz.eventually hU); exact hzU N (hN N le_rfl)

/-- Non-tangential limits at `τ ∈ ∂𝔻^d` into a `T2Space` are unique. -/
theorem HasNTLimit.unique {E : Type*} [TopologicalSpace E] [T2Space E] {f : (Fin d → ℂ) → E}
    {τ : Fin d → ℂ} {L₁ L₂ : E} (hτ : τ ∈ polydiscBoundary d)
    (h₁ : HasNTLimit f τ L₁) (h₂ : HasNTLimit f τ L₂) : L₁ = L₂ :=
  let hR := isNTApproach_radial hτ
  let _ : (𝓝[(fun r : ℝ ↦ (r : ℂ) • τ) '' Set.Ioo (0 : ℝ) 1] τ).NeBot := hR.nhdsWithin_neBot
  tendsto_nhds_unique (h₁ _ hR) (h₂ _ hR)

/-- A boundary point `τ ∈ ∂𝔻^d` is a **carapoint** for `φ` if `juliaLiminf φ τ < ⊤`. -/
def IsCarapoint {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) : Prop :=
  IsSchurOn (polydisc d) φ ∧ τ ∈ polydiscBoundary d ∧ juliaLiminf φ τ < ⊤

/-- Characterization of `IsCarapoint`. -/
theorem isCarapoint_iff {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} : IsCarapoint φ τ ↔
    IsSchurOn (polydisc d) φ ∧ τ ∈ polydiscBoundary d ∧ juliaLiminf φ τ < ⊤ := Iff.rfl

/-- A boundary point `τ ∈ ∂𝔻^d` is a **`B`-point** for `φ`. -/
def IsBPoint {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) : Prop :=
  IsSchurOn (polydisc d) φ ∧ τ ∈ polydiscBoundary d ∧ ∃ (z : ℕ → Fin d → ℂ) (M : ℝ),
    (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧ ∀ n, juliaQuotient φ (z n) ≤ M

/-- Characterization of `IsBPoint`. -/
theorem isBPoint_iff {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} : IsBPoint φ τ ↔
    IsSchurOn (polydisc d) φ ∧ τ ∈ polydiscBoundary d ∧ ∃ (z : ℕ → Fin d → ℂ) (M : ℝ),
      (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧ ∀ n, juliaQuotient φ (z n) ≤ M := Iff.rfl

/-- At a carapoint `τ` for `φ`, `juliaLiminf φ τ` is a nonnegative real `α` attained along a
sequence `z n ∈ 𝔻^d` converging to `τ`. -/
theorem IsCarapoint.exists_seq_tendsto_juliaLiminf {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ}
    (h : IsCarapoint φ τ) :
    ∃ (α : ℝ) (z : ℕ → Fin d → ℂ),
      0 ≤ α ∧ juliaLiminf φ τ = (α : EReal) ∧ (∀ n, z n ∈ polydisc d) ∧
      Tendsto z atTop (𝓝 τ) ∧ Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α) := by
  have hnn : (0 : EReal) ≤ juliaLiminf φ τ := juliaLiminf_nonneg h.1
  let α : ℝ := (juliaLiminf φ τ).toReal
  have hα_eq : juliaLiminf φ τ = (α : EReal) :=
    (EReal.coe_toReal h.2.2.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hnn))).symm
  have hα0 : 0 ≤ α := by exact_mod_cast (hα_eq ▸ hnn : ((0 : ℝ) : EReal) ≤ (α : EReal))
  have _ : (𝓝[polydisc d] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h.2.1.1
  have hex : ∀ n : ℕ, ∃ w ∈ polydisc d,
      dist w τ < 1 / ((n : ℝ) + 1) ∧ juliaQuotient φ w < α + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : juliaLiminf φ τ < ((α + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hα_eq]; exact_mod_cast (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)] :
        α < α + 1 / ((n : ℝ) + 1))
    have hmem : ball τ (1 / ((n : ℝ) + 1)) ∩ polydisc d ∈ 𝓝[polydisc d] τ :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds τ (by positivity))) self_mem_nhdsWithin
    obtain ⟨w, hw_lt, hw_ball, hw_pol⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault)
      hlt).and_eventually (eventually_of_mem hmem fun _ h ↦ h)).exists
    exact ⟨w, hw_pol, mem_ball.mp hw_ball, by exact_mod_cast hw_lt⟩
  choose z hz_pol hz_dist hz_up using hex
  have hz_lim : Tendsto z atTop (𝓝 τ) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hz_dist n).trans <| (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN⟩
  refine ⟨α, z, hα0, hα_eq, hz_pol, hz_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hlt_lo : ((α - ε : ℝ) : EReal) < juliaLiminf φ τ := by
    rw [hα_eq]; exact_mod_cast (by linarith : α - ε < α)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    ((tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_pol⟩).eventually
      (eventually_lt_of_lt_liminf hlt_lo (by isBoundedDefault))).mono
      fun _ hn ↦ (by exact_mod_cast hn : α - ε < juliaQuotient φ _)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := (one_div_le_one_div_of_le (by positivity) (show (N₂ : ℝ) + 1 ≤ (n : ℝ) + 1 by
    exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right _ _) hn) 1)).trans_lt hN₂
  exact ⟨by linarith, by linarith [hz_up n]⟩

/-- Carapoints and `B`-points of `φ` on `polydisc d` coincide (Definitions 2.3 and 2.5). -/
theorem isCarapoint_iff_isBPoint {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} :
    IsCarapoint φ τ ↔ IsBPoint φ τ := by
  refine ⟨fun h ↦ ?_, fun ⟨hschur, hτ, z, M, hz_pol, hz_lim, hM⟩ ↦ ?_⟩
  · obtain ⟨_, z, _, _, hz_pol, hz_lim, hJ_lim⟩ := h.exists_seq_tendsto_juliaLiminf
    obtain ⟨M, hM⟩ := hJ_lim.bddAbove_range
    exact ⟨h.1, h.2.1, z, M, hz_pol, hz_lim, fun n ↦ hM ⟨n, rfl⟩⟩
  · rw [isCarapoint_iff]; dsimp only [juliaLiminf]
    exact ⟨hschur, hτ, ((liminf_le_liminf_of_le
        (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_pol⟩)).trans
      (liminf_le_of_frequently_le' (Filter.frequently_map.mpr <|
        Frequently.of_forall fun n ↦ by exact_mod_cast hM n))).trans_lt
      (EReal.coe_lt_top M)⟩

/-- `φ` has **angular gradient** `η` at `τ` with unimodular limit value `ω` (Definition 2.4). -/
def HasAngularGradient {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) (ω : ℂ)
    (η : Fin d → ℂ) : Prop :=
  ‖ω‖ = 1 ∧ HasNTLimit (fun z ↦ (φ z - ω - ∑ j : Fin d, η j * (z j - τ j)) / (‖z - τ‖ : ℂ)) τ 0

/-- Characterization of `HasAngularGradient`. -/
theorem hasAngularGradient_iff {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} {ω : ℂ}
    {η : Fin d → ℂ} : HasAngularGradient φ τ ω η ↔ ‖ω‖ = 1 ∧
      HasNTLimit (fun z ↦ (φ z - ω - ∑ j : Fin d, η j * (z j - τ j)) / (‖z - τ‖ : ℂ)) τ 0 := Iff.rfl

/-- `τ` is a **`C`-point of `φ`** (Definition 2.7). -/
def IsCPointOfFun {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) : Prop :=
  IsCarapoint φ τ ∧ ∃ (ω : ℂ) (η : Fin d → ℂ), HasNTLimit φ τ ω ∧ HasAngularGradient φ τ ω η

/-- Characterization of `IsCPointOfFun`. -/
theorem isCPointOfFun_iff {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} : IsCPointOfFun φ τ ↔
    IsCarapoint φ τ ∧ ∃ (ω : ℂ) (η : Fin d → ℂ), HasNTLimit φ τ ω ∧ HasAngularGradient φ τ ω η :=
  Iff.rfl

end NTAndPoints

/-! ### Section 3: Generalized Models, Realizations, Cluster Sets, and Directional Derivatives -/

/-- A **generalized model** `(M, u, I)` of `φ` on `polydisc d` (Definition 1.7). -/
@[ext] structure GeneralizedModel {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (M : Type u)
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M] where
  /-- Separability of the model Hilbert space `M`. -/
  separable : SeparableSpace M
  /-- Holomorphic model vector map `u : 𝔻^d → M`. -/
  u : (Fin d → ℂ) → M
  /-- Holomorphic strict-contraction operator map `I : 𝔻^d → B(M)`. -/
  I : (Fin d → ℂ) → (M →L[ℂ] M)
  /-- Complex differentiability of `u` on `polydisc d`. -/
  differentiableOn_u : DifferentiableOn ℂ u (polydisc d)
  /-- Complex differentiability of `I` on `polydisc d`. -/
  differentiableOn_I : DifferentiableOn ℂ I (polydisc d)
  /-- Strict contractivity `‖I z‖ < 1` on `polydisc d`. -/
  norm_I_lt_one : ∀ z ∈ polydisc d, ‖I z‖ < 1
  /-- Two-point generalized model equation on `polydisc d × polydisc d`. -/
  model_eq : ∀ μ ∈ polydisc d, ∀ z ∈ polydisc d,
    1 - star (φ μ) * φ z = ⟪u μ, (1 - (I μ)† ∘L I z) (u z)⟫_ℂ

section GeneralizedModels
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M L : Type u}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A generalized model `(M, u, I)` is **inner** if `I` is operator-inner on `polydisc d`. -/
def GeneralizedModel.IsInner (gm : GeneralizedModel φ M) : Prop := IsOperatorInner gm.I

/-- Characterization of `GeneralizedModel.IsInner`. -/
@[simp] theorem GeneralizedModel.isInner_iff {gm : GeneralizedModel φ M} :
    gm.IsInner ↔ IsOperatorInner gm.I := Iff.rfl

/-- Diagonal norm identity `1 - ‖φ z‖^2 = ‖u z‖^2 - ‖I z (u z)‖^2` for a `GeneralizedModel`. -/
theorem GeneralizedModel.diag_eq (gm : GeneralizedModel φ M) {z : Fin d → ℂ}
    (hz : z ∈ polydisc d) : 1 - ‖φ z‖ ^ 2 = ‖gm.u z‖ ^ 2 - ‖gm.I z (gm.u z)‖ ^ 2 := by
  have h := congrArg Complex.re (gm.model_eq z hz z hz)
  have hphi : (1 - star (φ z) * φ z).re = 1 - ‖φ z‖ ^ 2 := by
    have hc : star (φ z) * φ z = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
    rw [hc, sub_re, one_re, ofReal_re]
  rw [hphi] at h
  change 1 - ‖φ z‖ ^ 2 = (⟪gm.u z, gm.u z - ((gm.I z)†) (gm.I z (gm.u z))⟫_ℂ).re at h
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, sub_re] at h
  rw [h, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gm.u z),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gm.I z (gm.u z))]; rfl

/-- Every separable Agler model `PolydiscAglerDecomp φ L` induces a `GeneralizedModel φ L`. -/
def PolydiscAglerDecomp.toGeneralizedModel [SeparableSpace L] (m : PolydiscAglerDecomp φ L) :
    GeneralizedModel φ L where
  separable := inferInstance; u := m.v; I := aglerTupleOp m.decomp.P
  differentiableOn_u := m.differentiableOn_v
  differentiableOn_I := (isOperatorInner_aglerTupleOp m.decomp).1
  norm_I_lt_one := fun _ hz ↦ m.decomp.norm_aglerTupleOp_lt_one hz; model_eq := m.model_eq

/-- The vector map of `PolydiscAglerDecomp.toGeneralizedModel m` is `m.v`. -/
@[simp] theorem PolydiscAglerDecomp.toGeneralizedModel_u [SeparableSpace L]
    (m : PolydiscAglerDecomp φ L) : (PolydiscAglerDecomp.toGeneralizedModel m).u = m.v := by
  unfold PolydiscAglerDecomp.toGeneralizedModel; rfl

/-- The operator map of `PolydiscAglerDecomp.toGeneralizedModel m` is `aglerTupleOp m.decomp.P`. -/
@[simp] theorem PolydiscAglerDecomp.toGeneralizedModel_I [SeparableSpace L]
    (m : PolydiscAglerDecomp φ L) :
    (PolydiscAglerDecomp.toGeneralizedModel m).I = aglerTupleOp m.decomp.P := by
  unfold PolydiscAglerDecomp.toGeneralizedModel; rfl

/-- The generalized model induced by a `PolydiscAglerDecomp` is always inner. -/
theorem PolydiscAglerDecomp.toGeneralizedModel_isInner [SeparableSpace L]
    (m : PolydiscAglerDecomp φ L) : (PolydiscAglerDecomp.toGeneralizedModel m).IsInner :=
  isOperatorInner_aglerTupleOp m.decomp

/-- A **contractive realization** `(a, β, γ, D)` of a generalized model `gm`. -/
@[ext] structure GeneralizedRealization (gm : GeneralizedModel φ M) where
  /-- Feedthrough scalar `a ∈ ℂ`. -/
  a : ℂ
  /-- Output vector `β ∈ M`. -/
  β : M
  /-- Input vector `γ ∈ M`. -/
  γ : M
  /-- State operator `D : M →L[ℂ] M`. -/
  D : M →L[ℂ] M
  /-- Contractivity of the block colligation `colligationCLM a β γ D`. -/
  norm_colligationCLM_le_one : ‖colligationCLM a β γ D‖ ≤ 1
  /-- Colligation equation `L (1, I(z) u(z)) = (φ(z), u(z))` on `polydisc d`. -/
  apply_model : ∀ z ∈ polydisc d,
    colligationCLM a β γ D (WithLp.toLp 2 (1, gm.I z (gm.u z))) = WithLp.toLp 2 (φ z, gm.u z)

/-- A **unitary realization** `(a, β, γ, D)` of a generalized model `gm`. -/
@[ext] structure GeneralizedUnitaryRealization (gm : GeneralizedModel φ M) where
  /-- Feedthrough scalar `a ∈ ℂ`. -/
  a : ℂ
  /-- Output vector `β ∈ M`. -/
  β : M
  /-- Input vector `γ ∈ M`. -/
  γ : M
  /-- State operator `D : M →L[ℂ] M`. -/
  D : M →L[ℂ] M
  /-- Isometricity of the block colligation `colligationCLM a β γ D`. -/
  isometry_colligationCLM : Isometry (colligationCLM a β γ D)
  /-- Surjectivity of the block colligation `colligationCLM a β γ D`. -/
  surjective_colligationCLM : Function.Surjective (colligationCLM a β γ D)
  /-- Colligation equation `L (1, I(z) u(z)) = (φ(z), u(z))` on `polydisc d`. -/
  apply_model : ∀ z ∈ polydisc d,
    colligationCLM a β γ D (WithLp.toLp 2 (1, gm.I z (gm.u z))) = WithLp.toLp 2 (φ z, gm.u z)

private lemma withLp_fst_norm_le' {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.fst‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.snd‖]

private lemma withLp_snd_norm_le' {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.snd‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.fst‖]

private lemma withLp_toLp_norm_le_add' {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
    change ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 at h
    rw [h, add_sq]; linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

section RealizationAPI
variable {gm : GeneralizedModel φ M}

/-- Bundled unitary `LinearIsometryEquiv` associated with a `GeneralizedUnitaryRealization`. -/
def GeneralizedUnitaryRealization.toLinearIsometryEquiv (u : GeneralizedUnitaryRealization gm) :
    WithLp 2 (ℂ × M) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × M) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (colligationCLM u.a u.β u.γ u.D).toLinearMap
      norm_map' := u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _) }
    u.surjective_colligationCLM

/-- Evaluation of `GeneralizedUnitaryRealization.toLinearIsometryEquiv`. -/
@[simp] theorem GeneralizedUnitaryRealization.toLinearIsometryEquiv_apply
    (u : GeneralizedUnitaryRealization gm) (p : WithLp 2 (ℂ × M)) :
    u.toLinearIsometryEquiv p = colligationCLM u.a u.β u.γ u.D p := by
  unfold GeneralizedUnitaryRealization.toLinearIsometryEquiv; rfl

/-- Every `GeneralizedUnitaryRealization` defines a contractive `GeneralizedRealization`. -/
def GeneralizedUnitaryRealization.toGeneralizedRealization (u : GeneralizedUnitaryRealization gm) :
    GeneralizedRealization gm where
  a := u.a; β := u.β; γ := u.γ; D := u.D; apply_model := u.apply_model
  norm_colligationCLM_le_one := opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul, u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _) p]

/-- Feedthrough projection of `toGeneralizedRealization`. -/
@[simp] theorem GeneralizedUnitaryRealization.toGeneralizedRealization_a
    (u : GeneralizedUnitaryRealization gm) : u.toGeneralizedRealization.a = u.a := by
  unfold GeneralizedUnitaryRealization.toGeneralizedRealization; rfl

/-- Output-vector projection of `toGeneralizedRealization`. -/
@[simp] theorem GeneralizedUnitaryRealization.toGeneralizedRealization_β
    (u : GeneralizedUnitaryRealization gm) : u.toGeneralizedRealization.β = u.β := by
  unfold GeneralizedUnitaryRealization.toGeneralizedRealization; rfl

/-- Input-vector projection of `toGeneralizedRealization`. -/
@[simp] theorem GeneralizedUnitaryRealization.toGeneralizedRealization_γ
    (u : GeneralizedUnitaryRealization gm) : u.toGeneralizedRealization.γ = u.γ := by
  unfold GeneralizedUnitaryRealization.toGeneralizedRealization; rfl

/-- State-operator projection of `toGeneralizedRealization`. -/
@[simp] theorem GeneralizedUnitaryRealization.toGeneralizedRealization_D
    (u : GeneralizedUnitaryRealization gm) : u.toGeneralizedRealization.D = u.D := by
  unfold GeneralizedUnitaryRealization.toGeneralizedRealization; rfl

/-- The feedback operator `r.D` in any `GeneralizedRealization` is a contraction (`‖r.D‖ ≤ 1`). -/
theorem GeneralizedRealization.norm_D_le_one (r : GeneralizedRealization gm) : ‖r.D‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; let p : WithLp 2 (ℂ × M) := WithLp.toLp 2 (0, x)
    have hp : ‖p‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h := WithLp.prod_norm_sq_eq_of_L2 p
      change ‖p‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖x‖ ^ 2 at h; simpa using h
    have hsnd : (colligationCLM r.a r.β r.γ r.D p).snd = r.D x := by simp [p]
    exact hsnd ▸ (withLp_snd_norm_le' _).trans ((le_opNorm _ p).trans
      ((mul_le_of_le_one_left (norm_nonneg p) r.norm_colligationCLM_le_one).trans_eq hp))

/-- For `z ∈ polydisc d`, `r.D ∘L gm.I z` is a strict contraction. -/
theorem GeneralizedRealization.norm_D_comp_I_lt_one (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) : ‖r.D ∘L gm.I z‖ < 1 :=
  (opNorm_comp_le _ _).trans_lt <|
    (mul_le_of_le_one_left (norm_nonneg _) r.norm_D_le_one).trans_lt (gm.norm_I_lt_one z hz)

/-- For `z ∈ polydisc d`, `1 - r.D ∘L gm.I z` is invertible in `M →L[ℂ] M`. -/
theorem GeneralizedRealization.isUnit_one_sub (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) : IsUnit ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) :=
  (Units.oneSub _ (r.norm_D_comp_I_lt_one hz)).isUnit

/-- State equation `(1 - D ∘L I(z)) (u z) = γ` on `polydisc d`. -/
theorem GeneralizedRealization.one_sub_apply_u (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) : ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) (gm.u z) = r.γ := by
  have hsnd := congrArg Prod.snd (congrArg WithLp.ofLp (r.apply_model z hz))
  change (1 : ℂ) • r.γ + r.D (gm.I z (gm.u z)) = gm.u z at hsnd
  rw [one_smul] at hsnd; exact sub_eq_of_eq_add hsnd.symm

/-- Resolvent formula `gm.u z = Ring.inverse (1 - D ∘L I(z)) γ` on `polydisc d`. -/
theorem GeneralizedRealization.u_eq_inverse_apply (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    gm.u z = Ring.inverse ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) r.γ :=
  (congrArg (· (gm.u z)) (Ring.inverse_mul_cancel _ (r.isUnit_one_sub hz))).symm.trans
    (congrArg (Ring.inverse ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) ·) (r.one_sub_apply_u hz))

/-- Output identity `φ z = a + ⟪β, I(z) (u z)⟫_ℂ` on `polydisc d`. -/
theorem GeneralizedRealization.phi_eq_inner (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) : φ z = r.a + ⟪r.β, gm.I z (gm.u z)⟫_ℂ := by
  have hfst := congrArg Prod.fst (congrArg WithLp.ofLp (r.apply_model z hz))
  change r.a * 1 + ⟪r.β, gm.I z (gm.u z)⟫_ℂ = φ z at hfst; rw [mul_one] at hfst; exact hfst.symm

/-- Generalized transfer-function formula `φ z = a + ⟪β, I(z) ((1 - D ∘L I(z))⁻¹ γ)⟫_ℂ`. -/
theorem GeneralizedRealization.transfer_eq (r : GeneralizedRealization gm)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    φ z = r.a + ⟪r.β, gm.I z (Ring.inverse ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) r.γ)⟫_ℂ := by
  rw [r.phi_eq_inner hz, r.u_eq_inverse_apply hz]

end RealizationAPI

/-- `τ ∈ ∂𝔻^d` is a **`C`-point of the generalized model** `gm` (Definition 1.8). -/
def IsCPointOfModel (gm : GeneralizedModel φ M) (τ : Fin d → ℂ) : Prop :=
  τ ∈ polydiscBoundary d ∧ ∃ uτ : M, HasNTLimit gm.u τ uτ

/-- Characterization of `IsCPointOfModel`. -/
theorem isCPointOfModel_iff {gm : GeneralizedModel φ M} {τ : Fin d → ℂ} :
    IsCPointOfModel gm τ ↔ τ ∈ polydiscBoundary d ∧ ∃ uτ : M, HasNTLimit gm.u τ uτ := Iff.rfl

/-- `τ` is a `C`-point of `gm` iff `τ ∈ ∂𝔻^d` and `gm.u` extends continuously to `insert τ S`
for every non-tangential approach set `S` at `τ`. -/
theorem isCPointOfModel_iff_continuousOn_insert {gm : GeneralizedModel φ M} {τ : Fin d → ℂ} :
    IsCPointOfModel gm τ ↔ τ ∈ polydiscBoundary d ∧ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ →
      ∃ uS : M, ContinuousOn (Function.update gm.u τ uS) (insert τ S) := by
  have hnot : τ ∈ polydiscBoundary d → τ ∉ polydisc d := fun hτ ↦ by
    rw [polydiscBoundary, frontier, (isOpen_polydisc d).interior_eq] at hτ; exact hτ.2
  have hupd_eq : ∀ (S : Set (Fin d → ℂ)) (uS : M), S ⊆ polydisc d → τ ∉ polydisc d →
      Function.update gm.u τ uS =ᶠ[𝓝[S] τ] gm.u := fun S uS hsub hτn ↦ by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne (fun h : z = τ ↦ hτn (h ▸ hsub hz)) uS gm.u
  refine ⟨fun ⟨hτ, uτ, huτ⟩ ↦ ⟨hτ, fun S hS ↦ ⟨uτ, fun x hx ↦ ?_⟩⟩, fun ⟨hτ, hcont⟩ ↦ ?_⟩
  · rcases mem_insert_iff.mp hx with rfl | hxS
    · rw [ContinuousWithinAt, Function.update_self, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_left.mpr fun s hs ↦ by
          rw [Function.update_self]; exact mem_of_mem_nhds hs,
        (huτ S hS).congr' (hupd_eq S uτ hS.1 (hnot hτ)).symm⟩
    · have hcont : ContinuousAt gm.u x :=
        gm.differentiableOn_u.continuousOn.continuousAt ((isOpen_polydisc d).mem_nhds (hS.1 hxS))
      have heq : Function.update gm.u τ uτ =ᶠ[𝓝 x] gm.u := by
        filter_upwards [(isOpen_polydisc d).mem_nhds (hS.1 hxS)] with z hz
        exact Function.update_of_ne (fun h : z = τ ↦ hnot hτ (h ▸ hz)) uτ gm.u
      exact (hcont.congr heq.symm).continuousWithinAt
  · let S₀ : Set (Fin d → ℂ) := (fun r : ℝ ↦ (r : ℂ) • τ) '' Set.Ioo (0 : ℝ) 1
    have hS₀ : IsNTApproach S₀ τ := isNTApproach_radial hτ
    have _ : (𝓝[S₀] τ).NeBot := hS₀.nhdsWithin_neBot
    obtain ⟨uτ, huτ⟩ := hcont S₀ hS₀
    have hlim₀ : Tendsto gm.u (𝓝[S₀] τ) (𝓝 uτ) := by
      have ht := (huτ τ (mem_insert τ S₀)).tendsto.mono_left
        (nhdsWithin_mono τ (subset_insert τ S₀))
      rw [Function.update_self] at ht; exact ht.congr' (hupd_eq S₀ uτ hS₀.1 (hnot hτ))
    refine ⟨hτ, uτ, fun S hS ↦ ?_⟩
    obtain ⟨uU, huU⟩ := hcont (S ∪ S₀) (hS.union hS₀)
    have htU : Tendsto (Function.update gm.u τ uU) (𝓝[S ∪ S₀] τ) (𝓝 uU) := by
      have ht := (huU τ (mem_insert τ (S ∪ S₀))).tendsto.mono_left
        (nhdsWithin_mono τ (subset_insert τ (S ∪ S₀)))
      rwa [Function.update_self] at ht
    have heqU : uU = uτ := tendsto_nhds_unique
      ((htU.mono_left (nhdsWithin_mono τ subset_union_right)).congr'
        (hupd_eq S₀ uU hS₀.1 (hnot hτ))) hlim₀
    subst heqU
    exact (htU.mono_left (nhdsWithin_mono τ subset_union_left)).congr' (hupd_eq S uU hS.1 (hnot hτ))

/-- `τ ∈ ∂𝔻^d` is a **`B`-point of an Agler model** `m` (Definition 1.9). -/
def IsBPointOfModel (m : PolydiscAglerDecomp φ L) (τ : Fin d → ℂ) : Prop :=
  τ ∈ polydiscBoundary d ∧ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → Bornology.IsBounded (m.v '' S)

/-- Characterization of `IsBPointOfModel`. -/
theorem isBPointOfModel_iff {m : PolydiscAglerDecomp φ L} {τ : Fin d → ℂ} :
    IsBPointOfModel m τ ↔ τ ∈ polydiscBoundary d ∧
      ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → Bornology.IsBounded (m.v '' S) := Iff.rfl

/-- The **cluster set** `Y_τ` of an Agler model `m` at `τ` (Definition 2.10). -/
def modelClusterSet (m : PolydiscAglerDecomp φ L) (τ : Fin d → ℂ) : Set L :=
  {x : L | ∃ (z : ℕ → Fin d → ℂ) (C : ℝ), (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧
    (∀ n, juliaQuotient φ (z n) ≤ C) ∧
    ∀ y : L, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ)}

/-- Membership characterization of `modelClusterSet`. -/
theorem mem_modelClusterSet {m : PolydiscAglerDecomp φ L} {τ : Fin d → ℂ} {x : L} :
    x ∈ modelClusterSet m τ ↔ ∃ (z : ℕ → Fin d → ℂ) (C : ℝ), (∀ n, z n ∈ polydisc d) ∧
      Tendsto z atTop (𝓝 τ) ∧ (∀ n, juliaQuotient φ (z n) ≤ C) ∧
      ∀ y : L, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) := Iff.rfl

end GeneralizedModels

section OpCarapointAndDirDeriv
variable {d : ℕ} {M : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- `τ ∈ 𝕋^d` is an **operator carapoint** for `I : 𝔻^d → B(M)` (Definition 1.10). -/
def IsOpCarapoint (I : (Fin d → ℂ) → (M →L[ℂ] M)) (τ : Fin d → ℂ) : Prop :=
  DifferentiableOn ℂ I (polydisc d) ∧ (∀ z ∈ polydisc d, ‖I z‖ ≤ 1) ∧ τ ∈ distinguishedTorus d ∧
    Filter.liminf (fun z ↦ (((1 - ‖I z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[polydisc d] τ) < ⊤

/-- Characterization of `IsOpCarapoint`. -/
theorem isOpCarapoint_iff {I : (Fin d → ℂ) → (M →L[ℂ] M)} {τ : Fin d → ℂ} :
    IsOpCarapoint I τ ↔ DifferentiableOn ℂ I (polydisc d) ∧ (∀ z ∈ polydisc d, ‖I z‖ ≤ 1) ∧
      τ ∈ distinguishedTorus d ∧
      Filter.liminf (fun z ↦ (((1 - ‖I z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[polydisc d] τ) < ⊤ :=
  Iff.rfl

/-- An operator-valued map `I` on `polydisc d` **extends analytically at `z₀`**. -/
def ExtendsAnalyticallyAt (I : (Fin d → ℂ) → (M →L[ℂ] M)) (z₀ : Fin d → ℂ) : Prop :=
  ∃ (U : Set (Fin d → ℂ)) (F : (Fin d → ℂ) → (M →L[ℂ] M)),
    IsOpen U ∧ z₀ ∈ U ∧ DifferentiableOn ℂ F U ∧ Set.EqOn I F (U ∩ polydisc d)

/-- Characterization of `ExtendsAnalyticallyAt`. -/
theorem extendsAnalyticallyAt_iff {I : (Fin d → ℂ) → (M →L[ℂ] M)} {z₀ : Fin d → ℂ} :
    ExtendsAnalyticallyAt I z₀ ↔ ∃ (U : Set (Fin d → ℂ)) (F : (Fin d → ℂ) → (M →L[ℂ] M)),
      IsOpen U ∧ z₀ ∈ U ∧ DifferentiableOn ℂ F U ∧ Set.EqOn I F (U ∩ polydisc d) := Iff.rfl

end OpCarapointAndDirDeriv

section DesingularizedModelDefs
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type u}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- A generalized model `gm` is a **desingularized model relative to `τ`** (Definition 1.11). -/
def IsDesingularizedModel (gm : GeneralizedModel φ M) (τ : Fin d → ℂ) : Prop :=
  IsCPointOfModel gm τ ∧ IsOpCarapoint gm.I τ ∧ HasNTLimit gm.I τ 1 ∧ gm.IsInner

/-- Characterization of `IsDesingularizedModel`. -/
theorem isDesingularizedModel_iff {gm : GeneralizedModel φ M} {τ : Fin d → ℂ} :
    IsDesingularizedModel gm τ ↔
      IsCPointOfModel gm τ ∧ IsOpCarapoint gm.I τ ∧ HasNTLimit gm.I τ 1 ∧ gm.IsInner := Iff.rfl

end DesingularizedModelDefs

section HalfSpaceAndDirDeriv
variable {d : ℕ}

/-- The rotated **positive half-space** `ℂ_+^d(τ) = {z ∈ ℂ^d | ∀ j, Re(z_j * conj(τ_j)) > 0}`. -/
def posHalfSpace {d : ℕ} (τ : Fin d → ℂ) : Set (Fin d → ℂ) := {z | ∀ j, 0 < (z j * star (τ j)).re}

/-- Membership characterization of `posHalfSpace`. -/
theorem mem_posHalfSpace {τ z : Fin d → ℂ} :
    z ∈ posHalfSpace τ ↔ ∀ j, 0 < (z j * star (τ j)).re := Iff.rfl

/-- `posHalfSpace τ` is an open subset of `Fin d → ℂ`. -/
theorem isOpen_posHalfSpace (τ : Fin d → ℂ) : IsOpen (posHalfSpace τ) := by
  rw [show posHalfSpace τ = ⋂ j : Fin d, {z : Fin d → ℂ | 0 < (z j * star (τ j)).re} by
    ext z; simp only [mem_posHalfSpace, Set.mem_iInter, Set.mem_ofPred_eq]]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const <|
    Complex.continuous_re.comp ((continuous_apply j).mul continuous_const)

/-- Every point `τ ∈ distinguishedTorus d` belongs to `posHalfSpace τ`. -/
theorem self_mem_posHalfSpace {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    τ ∈ posHalfSpace τ := fun j ↦ by
  have h1 : τ j * star (τ j) = ((‖τ j‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, Complex.mul_conj']
  rw [h1, mem_distinguishedTorus.mp hτ j, one_pow, Complex.ofReal_one, one_re]; exact zero_lt_one

/-- Complex conjugation preserves `posHalfSpace`. -/
theorem star_mem_posHalfSpace_star {τ z : Fin d → ℂ} :
    star z ∈ posHalfSpace (star τ) ↔ z ∈ posHalfSpace τ :=
  forall_congr' fun j ↦ by
    have hre : (star (z j) * star (star (τ j))).re = (z j * star (τ j)).re := by
      rw [star_star, show star (z j) * τ j = star (z j * star (τ j)) by simp [mul_comm]]
      exact Complex.conj_re _
    simp only [Pi.star_apply, hre]

private lemma norm_sq_add_ofReal_mul {τ δ : ℂ} (hτ : ‖τ‖ = 1) (t : ℝ) :
    ‖τ + (t : ℂ) * δ‖ ^ 2 = 1 + t * (2 * (δ * star τ).re + t * ‖δ‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, hτ, one_pow,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
  have hre : (τ * starRingEnd ℂ ((t : ℂ) * δ)).re = t * (δ * star τ).re := by
    rw [map_mul, Complex.conj_ofReal,
      show τ * ((t : ℂ) * starRingEnd ℂ δ) = (t : ℂ) * starRingEnd ℂ (δ * star τ) by
        simp [RCLike.star_def]; ring,
      Complex.re_ofReal_mul, Complex.conj_re]
  rw [hre]; ring

/-- A direction `δ ∈ ℂ^d` points into `polydisc d` from `τ ∈ 𝕋^d` if and only if
`-δ ∈ posHalfSpace τ` (`intro.tex:170-171`). -/
theorem direction_into_polydisc_iff {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (δ : Fin d → ℂ) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, τ + (t : ℂ) • δ ∈ polydisc d) ↔ -δ ∈ posHalfSpace τ := by
  have hcoord : ∀ j (t : ℝ), 0 < t →
      (‖τ j + (t : ℂ) * δ j‖ < 1 ↔ 2 * (δ j * star (τ j)).re + t * ‖δ j‖ ^ 2 < 0) :=
    fun j t ht ↦ by
      rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        norm_sq_add_ofReal_mul (mem_distinguishedTorus.mp hτ j) t]
      exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  refine ⟨fun hev j ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨t, ht0, hlt⟩ := ((eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (hev.mono fun _ ht ↦ mem_polydisc.mp ht j)).exists
    have hneg := (hcoord j t ht0).mp hlt
    rw [Pi.neg_apply, neg_mul, neg_re]; nlinarith [mul_nonneg ht0.le (sq_nonneg ‖δ j‖)]
  · have hall : ∀ j : Fin d, ∀ᶠ t : ℝ in 𝓝[>] 0, ‖τ j + (t : ℂ) * δ j‖ < 1 := fun j ↦ by
      have hre : (δ j * star (τ j)).re < 0 := by
        have hj := mem_posHalfSpace.mp hneg j; rw [Pi.neg_apply, neg_mul, neg_re] at hj; linarith
      have htend : Tendsto (fun t : ℝ ↦ 2 * (δ j * star (τ j)).re + t * ‖δ j‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (2 * (δ j * star (τ j)).re)) := by
        simpa using (tendsto_const_nhds (x := 2 * (δ j * star (τ j)).re)).add
          ((tendsto_id (x := 𝓝 (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const (‖δ j‖ ^ 2))
      filter_upwards [self_mem_nhdsWithin,
          htend.eventually (Iio_mem_nhds (by linarith : 2 * (δ j * star (τ j)).re < 0))]
        with t ht0 hlt
      exact (hcoord j t ht0).mpr hlt
    filter_upwards [eventually_all.mpr hall] with t ht; exact mem_polydisc.mpr ht

/-- `φ` has **directional derivative** `L` at `τ` in direction `δ` with boundary value `ω`
(`intro.tex:175`). -/
def HasDirDeriv {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ δ : Fin d → ℂ) (ω L : ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ (φ (τ + (t : ℂ) • δ) - ω) / (t : ℂ)) (𝓝[>] 0) (𝓝 L)

/-- Characterization of `HasDirDeriv`. -/
@[simp] theorem hasDirDeriv_iff {φ : (Fin d → ℂ) → ℂ} {τ δ : Fin d → ℂ} {ω L : ℂ} :
    HasDirDeriv φ τ δ ω L ↔
      Tendsto (fun t : ℝ ↦ (φ (τ + (t : ℂ) • δ) - ω) / (t : ℂ)) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- `φ` is **directionally differentiable** at `τ` with boundary value `ω` (`intro.tex:172-178`). -/
def IsDirectionallyDifferentiableAt {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (τ : Fin d → ℂ) (ω : ℂ) : Prop :=
  ∀ δ : Fin d → ℂ, -δ ∈ posHalfSpace τ → ∃ L : ℂ, HasDirDeriv φ τ δ ω L

/-- Characterization of `IsDirectionallyDifferentiableAt`. -/
theorem isDirectionallyDifferentiableAt_iff {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ} {ω : ℂ} :
    IsDirectionallyDifferentiableAt φ τ ω ↔
      ∀ δ : Fin d → ℂ, -δ ∈ posHalfSpace τ → ∃ L : ℂ, HasDirDeriv φ τ δ ω L := Iff.rfl

end HalfSpaceAndDirDeriv

/-! ### Section 4: Section 1 and Section 2 Theorems -/

section Theorems

/-- **Theorem 1.2 (`\label{card2}`, repaired Ando equivalence on the bidisc).** -/
theorem bidisc_schur_model_agler_tfae {φ : (Fin 2 → ℂ) → ℂ} :
    List.TFAE [
      IsSchurOn (polydisc 2) φ,
      ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L),
        SeparableSpace L ∧ Nonempty (PolydiscAglerDecomp φ L),
      IsSchurAgler.{u} φ
    ] := by
  tfae_have 1 ↔ 3 := isSchurAgler_two_iff_isSchurOn.symm
  tfae_have 3 ↔ 2 := isSchurAgler_iff_exists_separable_polydiscAglerDecomp.{u, 0} Nat.two_pos
  tfae_finish

/-- **General Ando inequality on the bidisc (`intro.tex:18-22`).** -/
theorem bidisc_ando_general_bound {φ : (Fin 2 → ℂ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : DifferentiableOn ℂ φ (polydisc 2)) (hbound : ∀ z ∈ polydisc 2, ‖φ z‖ ≤ M)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin 2 → (H →L[ℂ] H)) (hT : ∀ j, ‖T j‖ ≤ 1)
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ M :=
  norm_polydiscCalc_le_of_norm_le_two hM hφ hbound T hT hcomm hr

/-- **Literal counterexample for Theorem 1.2 (`\label{card2}`, `intro.tex:13-24`).** -/
theorem card2_literal_counterexample :
    let φ : (Fin 2 → ℂ) → ℂ := fun _ ↦ 2
    DifferentiableOn ℂ φ (polydisc 2) ∧
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : Fin 2 → (H →L[ℂ] H)), (∀ j, ‖T j‖ ≤ 1) → (∀ i j, T i ∘L T j = T j ∘L T i) →
      ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ 2) ∧
    ¬ IsSchurOn (polydisc 2) φ ∧
    ¬ ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L),
        Nonempty (PolydiscAglerDecomp φ L) := by
  have ⟨hando, hnotSA⟩ := witness_const_two_ando_not_schurAgler.{u}
  refine ⟨differentiableOn_const 2, hando, fun hschur ↦ hnotSA hschur.isSchurAgler_two, ?_⟩
  rintro ⟨_, _, _, _, ⟨m⟩⟩; exact hnotSA m.isSchurAgler

private lemma ntLimit1D_iff_hasNontangentialLimit {f : ℂ → ℂ} {τ L : ℂ} (hτ : ‖τ‖ = 1) :
    (∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
      (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) → Tendsto f (𝓝[S] τ) (𝓝 L)) ↔
    Complex.HasNontangentialLimit f τ L := by
  rw [Complex.hasNontangentialLimit_iff]
  refine ⟨fun h M hM ↦ h (Complex.stolzRegion τ M) (Complex.stolzRegion_subset_ball τ M)
      (mem_closure_iff_nhdsWithin_neBot.mpr (Complex.stolzRegion_nhdsWithin_neBot hτ hM))
      ⟨M, zero_lt_one.trans hM, fun z hz ↦ by
        rw [norm_sub_rev]; exact (Complex.mem_stolzRegion_iff.mp hz).2.le⟩,
    fun h S hSsub _ ⟨c, _, hbd⟩ ↦ ?_⟩
  let M : ℝ := max 2 (c + 1)
  have hsub : S ⊆ Complex.stolzRegion τ M := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hSsub hz)
    refine Complex.mem_stolzRegion_iff.mpr ⟨hSsub hz, ?_⟩; rw [norm_sub_rev]
    calc ‖z - τ‖ ≤ c * (1 - ‖z‖) := hbd z hz
      _ < (c + 1) * (1 - ‖z‖) := by nlinarith
      _ ≤ M * (1 - ‖z‖) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  exact (h M (lt_of_lt_of_le one_lt_two (le_max_left _ _))).mono_left (nhdsWithin_mono τ hsub)

private lemma norm_angDiff_eq_norm_div_sub {φ : ℂ → ℂ} {τ ω η z : ℂ} (hne : z ≠ τ) :
    ‖(φ z - ω - η * (z - τ)) / (‖z - τ‖ : ℂ)‖ = ‖(ω - φ z) / (τ - z) - η‖ := by
  have hne' : z - τ ≠ 0 := sub_ne_zero.mpr hne
  have hne'' : τ - z ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_pos_iff.mpr hne').le,
    show (ω - φ z) / (τ - z) - η = -(φ z - ω - η * (z - τ)) / (τ - z) by
      field_simp [hne'']; ring,
    norm_div, norm_neg, norm_sub_rev τ z]

private lemma angDiff1D_iff_hasAngularDerivAt {φ : ℂ → ℂ} {τ ω η : ℂ} (hτ : ‖τ‖ = 1) :
    (‖ω‖ = 1 ∧ ∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
      (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
      Tendsto (fun z ↦ (φ z - ω - η * (z - τ)) / (‖z - τ‖ : ℂ)) (𝓝[S] τ) (𝓝 0)) ↔
    Complex.HasAngularDerivAt φ τ ω η := by
  rw [Complex.hasAngularDerivAt_iff, ← ntLimit1D_iff_hasNontangentialLimit hτ]
  refine ⟨fun ⟨hω, h⟩ ↦ ⟨hτ, hω, fun S hSsub hcl hc ↦ ?_⟩,
    fun ⟨_, hω, h⟩ ↦ ⟨hω, fun S hSsub hcl hc ↦ ?_⟩⟩
  · have hsub : Tendsto (fun z ↦ (ω - φ z) / (τ - z) - η) (𝓝[S] τ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (tendsto_zero_iff_norm_tendsto_zero.mp (h S hSsub hcl hc)).congr' <| by
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_angDiff_eq_norm_div_sub fun heq ↦
            (mem_ball_zero_iff.mp (hSsub hz)).ne (by rw [heq, hτ])
    simpa using hsub.add (tendsto_const_nhds (x := η))
  · have hsub : Tendsto (fun z ↦ (ω - φ z) / (τ - z) - η) (𝓝[S] τ) (𝓝 0) := by
      simpa using (h S hSsub hcl hc).sub (tendsto_const_nhds (x := η))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_zero_iff_norm_tendsto_zero.mp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (norm_angDiff_eq_norm_div_sub fun heq ↦
      (mem_ball_zero_iff.mp (hSsub hz)).ne (by rw [heq, hτ])).symm

private lemma lowerDilationLim_lt_top_of_seq {φ : ℂ → ℂ} {τ : ℂ} {z : ℕ → ℂ} {M : ℝ}
    (hball : ∀ n, z n ∈ ball (0 : ℂ) 1) (hlim : Tendsto z atTop (𝓝 τ))
    (hM : ∀ n, (1 - ‖φ (z n)‖) / (1 - ‖z n‖) ≤ M) : Complex.lowerDilationLim φ τ < ⊤ := by
  rw [Complex.lowerDilationLim_def]
  exact ((liminf_le_liminf_of_le (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall hball⟩)).trans
    (liminf_le_of_frequently_le' (Filter.frequently_map.mpr <|
      Frequently.of_forall fun n ↦ by exact_mod_cast hM n))).trans_lt
    (EReal.coe_lt_top M)

/-- **Theorem 1.5 (`\label{caratheodedorytheorem}`, Classical 1D Julia--Carathéodory Theorem).** -/
theorem caratheodory_1d_tfae {φ : ℂ → ℂ} (hdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    List.TFAE [
      Complex.lowerDilationLim φ τ < ⊤,
      ∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
        (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
        ∃ M : ℝ, ∀ z ∈ S, (1 - ‖φ z‖) / (1 - ‖z‖) ≤ M,
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ δ : ℂ,
        (∀ᶠ t : ℝ in 𝓝[>] 0, τ + (t : ℂ) * δ ∈ ball (0 : ℂ) 1) →
        ∃ L : ℂ, Tendsto (fun t : ℝ ↦ (φ (τ + (t : ℂ) * δ) - ω) / (t : ℂ)) (𝓝[>] 0) (𝓝 L),
      ∃ ω η : ℂ, ‖ω‖ = 1 ∧ ∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
        (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
        Tendsto (fun z ↦ (φ z - ω - η * (z - τ)) / (‖z - τ‖ : ℂ)) (𝓝[S] τ) (𝓝 0),
      ∃ ω η : ℂ, ‖ω‖ = 1 ∧
        (∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
          (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
          Tendsto (fun z ↦ (φ z - ω - η * (z - τ)) / (‖z - τ‖ : ℂ)) (𝓝[S] τ) (𝓝 0)) ∧
        (∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
          (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
          Tendsto (deriv φ) (𝓝[S] τ) (𝓝 η))
    ] := by
  by_cases hconst : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖φ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hφz₀⟩ := hconst
    have heqOn : Set.EqOn φ (Function.const ℂ (φ z₀)) (ball 0 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hdiff hz₀ fun z hz ↦ (hbd z hz).trans_eq hφz₀.symm
    have h4 : ∀ S : Set ℂ, S ⊆ ball 0 1 → τ ∈ closure S →
        (∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖)) →
        Tendsto (fun z ↦ (φ z - φ z₀ - 0 * (z - τ)) / (‖z - τ‖ : ℂ)) (𝓝[S] τ) (𝓝 0) :=
      fun S hSsub _ _ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [heqOn (hSsub hz), Function.const_apply, sub_self, zero_mul, sub_zero, zero_div])
    tfae_have 1 → 2 := fun _ S hSsub _ _ ↦
      ⟨0, fun z hz ↦ by rw [heqOn (hSsub hz), Function.const_apply, hφz₀, sub_self, zero_div]⟩
    tfae_have 2 → 3 := fun _ ↦ ⟨φ z₀, hφz₀, fun δ hδ ↦ ⟨0, tendsto_const_nhds.congr' (by
      filter_upwards [hδ] with t ht
      rw [heqOn ht, Function.const_apply, sub_self, zero_div])⟩⟩
    tfae_have 3 → 4 := fun _ ↦ ⟨φ z₀, 0, hφz₀, h4⟩
    tfae_have 4 → 5 := fun _ ↦ ⟨φ z₀, 0, hφz₀, h4, fun S hSsub _ _ ↦ tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hev : φ =ᶠ[𝓝 z] Function.const ℂ (φ z₀) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (hSsub hz)) fun _ hw ↦ heqOn hw
      exact (hev.deriv_eq.trans (deriv_const z (φ z₀))).symm)⟩
    tfae_have 5 → 1 := fun _ ↦ by
      have _ : (𝓝[ball (0 : ℂ) 1] τ).NeBot := (Complex.stolzRegion_nhdsWithin_neBot hτ
        one_lt_two).mono (nhdsWithin_mono τ (Complex.stolzRegion_subset_ball τ 2))
      rw [Complex.lowerDilationLim_def]
      refine (liminf_le_of_frequently_le' (Eventually.frequently ?_)).trans_lt (EReal.coe_lt_top 0)
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [heqOn hz, Function.const_apply, hφz₀, sub_self, zero_div]
    tfae_finish
  · push Not at hconst
    have hmaps : MapsTo φ (ball 0 1) (ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr ((hbd z hz).lt_of_ne (hconst z hz))
    have htfae := Complex.julia_caratheodory_tfae hdiff hmaps hτ
    tfae_have 1 → 5 := fun hlt ↦ by
      obtain ⟨ω, η, hang⟩ := (htfae.out 1 3).mp hlt
      obtain ⟨_, _, _, hderiv⟩ := hang.eq_mul_lowerDilationLim hdiff hmaps
      obtain ⟨hω, h4⟩ := (angDiff1D_iff_hasAngularDerivAt hτ).mpr hang
      exact ⟨ω, η, hω, h4, (ntLimit1D_iff_hasNontangentialLimit hτ).mpr hderiv⟩
    tfae_have 5 → 4 := fun ⟨ω, η, hω, h4, _⟩ ↦ ⟨ω, η, hω, h4⟩
    tfae_have 4 → 3 := fun ⟨ω, η, hω, h4⟩ ↦ ⟨ω, hω, fun δ hδ ↦ by
      have hre : 0 < (-δ * star τ).re := by
        obtain ⟨t, ht0, hlt⟩ := ((eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and hδ).exists
        have htpos : 0 < t := ht0
        have hlt' : ‖τ + (t : ℂ) * δ‖ ^ 2 < 1 := by
          have := mem_ball_zero_iff.mp hlt; nlinarith [norm_nonneg (τ + (t : ℂ) * δ)]
        rw [norm_sq_add_ofReal_mul hτ t] at hlt'
        have hneg : 2 * (δ * star τ).re + t * ‖δ‖ ^ 2 < 0 := by nlinarith
        rw [neg_mul, neg_re]; nlinarith [mul_nonneg htpos.le (sq_nonneg ‖δ‖)]
      let r : ℝ := (-δ * star τ).re
      have hrpos : 0 < r := hre
      have hδpos : 0 < ‖δ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
      let ε : ℝ := r / (‖δ‖ ^ 2 + 1); have hε : 0 < ε := div_pos hre (by positivity)
      let γ : ℝ → ℂ := fun t ↦ τ + (t : ℂ) * δ; let S : Set ℂ := γ '' Set.Ioo 0 ε
      have hγ_ball : ∀ t ∈ Set.Ioo 0 ε,
          γ t ∈ ball (0 : ℂ) 1 ∧ (r / 2) * t ≤ 1 - ‖γ t‖ := fun t ⟨ht0, htε⟩ ↦ by
        have hsq : 1 - ‖γ t‖ ^ 2 ≥ t * r := by
          dsimp only [γ]; rw [norm_sq_add_ofReal_mul hτ t]
          have hr_eq : (δ * star τ).re = -r := by
            have : (-δ * star τ).re = -(δ * star τ).re := by rw [neg_mul, neg_re]
            linarith
          have ht_mul : t * ‖δ‖ ^ 2 < r :=
            (show t * ‖δ‖ ^ 2 ≤ t * (‖δ‖ ^ 2 + 1) by nlinarith).trans_lt <|
              (mul_lt_mul_of_pos_right htε (by positivity)).trans_eq
                (div_mul_cancel₀ r (by positivity))
          nlinarith
        have hnorm1 : ‖γ t‖ < 1 := by nlinarith [norm_nonneg (γ t), mul_pos ht0 hre]
        have hfac : 1 - ‖γ t‖ ^ 2 = (1 - ‖γ t‖) * (1 + ‖γ t‖) := by ring
        exact ⟨mem_ball_zero_iff.mpr hnorm1, by nlinarith [norm_nonneg (γ t)]⟩
      have hγ0 : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
        simpa [γ] using tendsto_const_nhds.add
          (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const δ)
      have hS_nt : ∃ c > 0, ∀ z ∈ S, ‖z - τ‖ ≤ c * (1 - ‖z‖) :=
        ⟨2 * ‖δ‖ / r, by positivity, fun _ ⟨t, ht, h⟩ ↦ by
          rw [← h, show ‖γ t - τ‖ = t * ‖δ‖ by
            simp [γ, Complex.norm_real, Real.norm_of_nonneg ht.1.le]]
          have heq : t * ‖δ‖ = (2 * ‖δ‖ / r) * ((r / 2) * t) := by field_simp [hrpos.ne']
          exact heq.le.trans (mul_le_mul_of_nonneg_left (hγ_ball t ht).2 (by positivity))⟩
      have hγS : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S := by
        filter_upwards [Ioo_mem_nhdsGT hε] with t ht; exact ⟨t, ht, rfl⟩
      have hcomp := ((h4 S (fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγ_ball t ht).1)
        (mem_closure_of_tendsto hγ0 hγS) hS_nt).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγ0, hγS⟩)).mul_const (‖δ‖ : ℂ)
      rw [zero_mul] at hcomp
      have hadd : Tendsto (fun t : ℝ ↦ (φ (γ t) - ω - η * (γ t - τ)) / (‖γ t - τ‖ : ℂ) *
          (‖δ‖ : ℂ) + η * δ) (𝓝[>] (0 : ℝ)) (𝓝 (η * δ)) := by
        simpa using hcomp.add (tendsto_const_nhds (x := η * δ))
      refine ⟨η * δ, hadd.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hδ_ne : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδpos.ne'
      rw [show ‖γ t - τ‖ = t * ‖δ‖ by simp [γ, Complex.norm_real, Real.norm_of_nonneg ht.le],
        show γ t - τ = (t : ℂ) * δ by simp [γ]]
      push_cast; field_simp [ht_ne, hδ_ne]; ring⟩
    tfae_have 3 → 1 := fun ⟨ω, hω, hdir⟩ ↦ by
      have hrad : ∀ᶠ t : ℝ in 𝓝[>] 0, τ + (t : ℂ) * (-τ) ∈ ball (0 : ℂ) 1 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        rw [mem_ball_zero_iff, show τ + (t : ℂ) * (-τ) = ((1 - t : ℝ) : ℂ) * τ by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hτ,
          mul_one]; linarith
      obtain ⟨L, hL⟩ := hdir (-τ) hrad; obtain ⟨hrIoo, hrl⟩ := radialSeq_spec
      let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have hseq_gt : Tendsto seq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hrl,
          Eventually.of_forall fun n ↦ show (0 : ℝ) < seq n by positivity⟩
      let z : ℕ → ℂ := fun n ↦ τ + (seq n : ℂ) * (-τ)
      have hz_norm : ∀ n, ‖z n‖ = 1 - seq n := fun n ↦ by
        rw [show z n = ((1 - seq n : ℝ) : ℂ) * τ by dsimp [z]; push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hrIoo n).1.le, hτ, mul_one]
      obtain ⟨M, hM⟩ := (hL.comp hseq_gt).norm.bddAbove_range
      exact lowerDilationLim_lt_top_of_seq (M := M)
        (fun n ↦ by rw [mem_ball_zero_iff, hz_norm]; exact (hrIoo n).2)
        (by simpa [z] using tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto 0).comp
          (hseq_gt.mono_right nhdsWithin_le_nhds)).mul_const (-τ)))
        (fun n ↦ by
          have hpos : 0 < seq n := by positivity
          have h1 : (1 - ‖φ (z n)‖) / (1 - ‖z n‖) ≤ ‖(φ (z n) - ω) / (seq n : ℂ)‖ := by
            rw [hz_norm, sub_sub_cancel, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
            refine div_le_div_of_nonneg_right ?_ hpos.le
            have := norm_sub_norm_le ω (φ (z n)); rw [hω, norm_sub_rev] at this; exact this
          exact h1.trans (hM ⟨n, rfl⟩))
    tfae_have 1 → 2 := fun hlt ↦ by
      have hpos := Complex.pos_lowerDilationLim_of_mapsTo_ball hdiff hmaps hτ
      let δ : ℝ := (Complex.lowerDilationLim φ τ).toReal
      have hδ : Complex.lowerDilationLim φ τ = (δ : EReal) :=
        (EReal.coe_toReal hlt.ne (ne_of_gt (lt_trans (EReal.bot_lt_coe 0) hpos))).symm
      obtain ⟨hδpos, η, hη, hjulia⟩ := Complex.julia_lemma hdiff hmaps hτ hδ
      intro S hSsub _ ⟨c, hc, hbdS⟩
      refine ⟨2 * δ * c ^ 2, fun z hz ↦ ?_⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hSsub hz)
      have hφ1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps (hSsub hz))
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1; have h1φ : 0 < 1 - ‖φ z‖ := sub_pos.mpr hφ1
      have hLHS : (1 - ‖φ z‖) / 2 ≤ ‖η - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) := by
        rw [div_le_div_iff₀ two_pos (by nlinarith [norm_nonneg (φ z)])]
        have htri : 1 - ‖φ z‖ ≤ ‖η - φ z‖ := by have := norm_sub_norm_le η (φ z); rwa [hη] at this
        nlinarith [norm_nonneg (φ z), (sq_le_sq₀ h1φ.le (norm_nonneg _)).mpr htri]
      have hRHS : ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ c ^ 2 * (1 - ‖z‖) := by
        rw [div_le_iff₀ (by nlinarith [norm_nonneg z])]
        have hsq : ‖τ - z‖ ^ 2 ≤ c ^ 2 * (1 - ‖z‖) ^ 2 := by
          rw [norm_sub_rev, ← mul_pow]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le h1z.le)).mpr (hbdS z hz)
        nlinarith [norm_nonneg z, sq_nonneg c]
      have hcomb := hLHS.trans ((hjulia z (hSsub hz)).trans
        (mul_le_mul_of_nonneg_left hRHS hδpos.le))
      rw [div_le_iff₀ h1z]; linarith
    tfae_have 2 → 1 := fun h2 ↦ by
      let S : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * τ) '' Set.Ioo (0 : ℝ) 1
      have hSsub : S ⊆ ball 0 1 := fun _ ⟨r, ⟨hr0, hr1⟩, h⟩ ↦ by
        rw [← h, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ,
          mul_one]; exact hr1
      have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * τ) (𝓝[<] (1 : ℝ)) (𝓝 τ) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const τ
      have hScl : τ ∈ closure S := mem_closure_of_tendsto hrad
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact ⟨r, hr, rfl⟩)
      obtain ⟨M, hM⟩ := h2 S hSsub hScl ⟨1, one_pos, fun _ ⟨r, ⟨hr0, hr1⟩, h⟩ ↦ by
        rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ, mul_one,
          show (r : ℂ) * τ - τ = -(((1 - r : ℝ) : ℂ) * τ) by push_cast; ring, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith), hτ, mul_one, one_mul]⟩
      obtain ⟨hrIoo, hrl⟩ := radialSeq_spec
      exact lowerDilationLim_lt_top_of_seq (fun n ↦ hSsub ⟨1 - 1 / ((n : ℝ) + 2), hrIoo n, rfl⟩)
        (by simpa using ((Complex.continuous_ofReal.tendsto 1).comp hrl).mul_const τ)
        fun n ↦ hM _ ⟨1 - 1 / ((n : ℝ) + 2), hrIoo n, rfl⟩
    tfae_finish

/-- **Theorem 2.11 (`\label{realizationtheoremschuragler}`, Realization formula for the
Schur--Agler class).** -/
theorem schurAgler_iff_exists_unitaryRealization {d : ℕ} (hd : 0 < d) {φ : (Fin d → ℂ) → ℂ} :
    IsSchurAgler.{u} φ ↔
      ∃ (M : Type v) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
        (_ : CompleteSpace M) (m : PolydiscAglerDecomp φ M) (r : PolydiscUnitaryRealization m),
        ∀ z ∈ polydisc d,
          r.γ = ((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P z) (m.v z) ∧
          φ z = r.a + ⟪r.β, aglerTupleOp m.decomp.P z (m.v z)⟫_ℂ ∧
          φ z = r.a + ⟪r.β, aglerTupleOp m.decomp.P z
            (Ring.inverse ((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P z) r.γ)⟫_ℂ := by
  constructor
  · intro hφ
    obtain ⟨M, iN, iI, iC, m, ⟨r⟩⟩ :=
      (isSchurAgler_iff_exists_unitaryRealization.{u, v} hd).mp hφ
    refine ⟨M, iN, iI, iC, m, r, fun z hz ↦ ?_⟩
    let r' := r.toPolydiscRealization
    have hfst := congrArg Prod.fst (congrArg WithLp.ofLp (r.apply_model z hz))
    change r.a * 1 + ⟪r.β, aglerTupleOp m.decomp.P z (m.v z)⟫_ℂ = φ z at hfst
    rw [mul_one] at hfst
    exact ⟨(r'.one_sub_apply_v hz).symm, hfst.symm, r'.transfer_eq hz⟩
  · rintro ⟨_, _, _, _, m, _, _⟩; exact m.isSchurAgler

/-- **Remark 2.12.** Diagonal norm identity for any Agler model on `𝔻^d`. -/
theorem model_diag_identity {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    1 - ‖φ z‖ ^ 2 = ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ‖m.decomp.P j (m.v z)‖ ^ 2 :=
  m.diag_eq hz

end Theorems

end Papers.arxiv_2508_13742
