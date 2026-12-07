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

public import PaperLib.LinearAlgebra.Matrix.InverseZMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_23707.SpectralTheory

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unified Uplink Interference Networks and Unconstrained Utility Regions

Formalization of Section III.A (`sect.model`, Examples 6–7, Remark 3 on channel estimation)
and Section III.B (`sect.nopower`, Example 8, Remark 4, Proposition 4, and Corollary 1) of
Cavalcante, Piotrowski, and Stanczak, `arXiv:2507.23707v6`.

## Main declarations

* `UplinkNetwork`, `UplinkNetwork.uplinkSINR`, `UplinkNetwork.interferenceCoord`,
  `UplinkNetwork.interferenceMap`, `UplinkNetwork.associatedNormMap`: unified multi-user uplink
  interference framework (`eq.sinr`, `eq.fn`, `eq.G`), positivity and concavity of `interferenceMap`
  (`UplinkNetwork.isPositiveConcave_interferenceMap`,
  `UplinkNetwork.isStandardInterference_interferenceMap`), the exact SINR identity
  `UplinkNetwork.uplinkSINR_eq_div_interferenceCoord`, fixed-point equivalence
  `UplinkNetwork.uplinkSINR_eq_iff_diagonal_mul_interferenceMap` (`eq.matrix_form`), and
  norm-coupled pair verification `UplinkNetwork.isNormCoupledPair`.
* `powerConstraintSet`, `powerConstraintSet_scale`: monotone-norm power constraint set (`eq.C`) and
  invariance under positive power-budget scaling (`scheduling.tex:488–493`).
* `CellLessUatFNetwork`, `CellLessUatFNetwork.toUplinkNetwork`,
  `CellLessUatFNetwork.uplinkSINR_eq`, `CellLessUatFNetwork.uplinkSINR_congr_on_activeSet`:
  two-timescale cell-less networks with use-and-then-forget (UatF) SINR (`example.cell-less`,
  `eq.sinrcl`), imperfect-CSI beamformer independence (`scheduling.tex:471–473`), and non-vacuity
  on a random fading channel.
* `CellularSiteSelection`, `CellularSiteSelection.toUplinkNetwork`,
  `CellularSiteSelection.uplinkSINR_eq`: cellular networks with optimal cell-site selection
  (`example.cellular`).
* `AffineUplinkNetwork`, `AffineUplinkNetwork.toUplinkNetwork`,
  `AffineUplinkNetwork.interferenceMap_eq`, `AffineUplinkNetwork.associatedNormMap_eq`,
  `AffineUplinkNetwork.asymptoticMap_interferenceMap_eq`: affine singleton-beamformer uplink
  networks (`example.linear`, `eq.slinear`).
* `sinrRegionNoConstraint`, `rateRegionNoConstraint`, `expSubOneVec`, `logAddOneVec`,
  `asymptoticMap_diagonal_mul`, `sinrRegionNoConstraint_eq_spectralGauge_lt_one`,
  `IsGeneralInterference.convexOn_orthant_spectralGauge_comp_expSubOneVec`,
  `IsStandardInterference.convex_sinrRegionNoConstraint`,
  `IsStandardInterference.convex_rateRegionNoConstraint`,
  `AffineUplinkNetwork.convex_sinrRegionNoConstraint_of_isInverseZMatrix`,
  `AffineUplinkNetwork.convex_rateRegionNoConstraint_of_isInverseZMatrix`: unconstrained SINR and
  achievable-rate regions (`eq.s_no_constraints`, `eq.R`), Shannon bijection, Proposition 4
  (`proposition.Rconvexity`), Remark 4 (`remark.nopc`), and Corollary 1 (`cor.setr`).
-/

public section

namespace Papers.arxiv_2507_23707

open Filter MeasureTheory
open scoped Matrix Topology ENNReal

section RealInfSupHelpers

private lemma ort_at {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i

private lemma mk_ort {N : ℕ} {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N :=
  mem_orthant_iff.mpr h

private lemma pos_at {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i

private lemma mk_pos {N : ℕ} {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h

/-- Exact duality between `sSup` of reciprocals and reciprocal of `sInf` on sets bounded away from
zero: for `a ≥ 0` and any nonempty `S ⊆ [δ, ∞)` with `δ > 0`,
`sSup ((fun q ↦ a / q) '' S) = a / sInf S` without requiring attainment of the infimum. -/
theorem sSup_div_eq_div_sInf {S : Set ℝ} (hS : S.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hS_ge : ∀ q ∈ S, δ ≤ q) {a : ℝ} (ha : 0 ≤ a) :
    sSup ((fun q ↦ a / q) '' S) = a / sInf S := by
  have hbdd_below : BddBelow S := ⟨δ, hS_ge⟩
  have hInf_pos : 0 < sInf S := hδ.trans_le (le_csInf hS hS_ge)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨q₀, hq₀⟩ := hS
    have himg : ((fun q : ℝ ↦ (0 : ℝ) / q) '' S) = {0} := by
      ext r; simp only [zero_div, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨q₀, hq₀, hr.symm⟩⟩
    rw [himg, csSup_singleton, zero_div]
  · have hbdd_above : BddAbove ((fun q ↦ a / q) '' S) := ⟨a / sInf S, by
      rintro _ ⟨q, hq, rfl⟩
      exact div_le_div_of_nonneg_left ha_pos.le hInf_pos (csInf_le hbdd_below hq)⟩
    apply le_antisymm
    · refine csSup_le (hS.image _) fun _ ⟨q, hq, hr⟩ ↦
        hr ▸ div_le_div_of_nonneg_left ha_pos.le hInf_pos (csInf_le hbdd_below hq)
    · set M : ℝ := sSup ((fun q ↦ a / q) '' S)
      obtain ⟨q₀, hq₀⟩ := id hS
      have hM_pos : 0 < M :=
        (div_pos ha_pos (hδ.trans_le (hS_ge q₀ hq₀))).trans_le (le_csSup hbdd_above ⟨q₀, hq₀, rfl⟩)
      have haM_le : a / M ≤ sInf S := le_csInf hS fun q hq ↦
        (div_le_iff₀' hM_pos).mpr
          ((div_le_iff₀ (hδ.trans_le (hS_ge q hq))).mp (le_csSup hbdd_above ⟨q, hq, rfl⟩))
      exact (div_le_iff₀ hInf_pos).mpr ((div_le_iff₀' hM_pos).mp haM_le)

private lemma csInf_range_eq_finset_inf' {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    sInf (Set.range g) = Finset.univ.inf' Finset.univ_nonempty g := by
  have hlow : ∀ y : α, Finset.univ.inf' Finset.univ_nonempty g ≤ g y :=
    fun y ↦ Finset.inf'_le g (Finset.mem_univ y)
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty g) fun _ ⟨y, hy⟩ ↦ hy ▸ hlow y)
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  exact hy₀ ▸ csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty g, fun _ ⟨y, hy⟩ ↦ hy ▸ hlow y⟩
    ⟨y₀, rfl⟩

private lemma continuous_sInf_range_of_finite {α β : Type*} [TopologicalSpace β]
    [Finite α] [Nonempty α] {f : α → β → ℝ} (hf : ∀ y, Continuous (f y)) :
    Continuous (fun b ↦ sInf (Set.range fun y ↦ f y b)) := by
  classical
  let _ := Fintype.ofFinite α
  have hfin : ∀ (s : Finset α) (hs : s.Nonempty),
      Continuous (fun b ↦ s.inf' hs (fun y ↦ f y b)) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert j s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf j
      · exact (funext fun b ↦ (Finset.inf'_insert hs' (fun y ↦ f y b)).symm) ▸
          (hf j).min (ih hs')
  have heq : (fun b ↦ sInf (Set.range fun y ↦ f y b)) =
      fun b ↦ Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y b) :=
    funext fun b ↦ csInf_range_eq_finset_inf' (fun y ↦ f y b)
  exact heq ▸ hfin Finset.univ Finset.univ_nonempty

private lemma continuous_dotProduct_const {N : ℕ} (c : Fin N → ℝ) :
    Continuous (fun p : Fin N → ℝ ↦ c ⬝ᵥ p) := by
  classical
  have h : ∀ s : Finset (Fin N), Continuous (fun p : Fin N → ℝ ↦ ∑ k ∈ s, c k * p k) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (continuous_const.mul (continuous_apply k)).add ih
  simpa [dotProduct] using h Finset.univ

end RealInfSupHelpers

/-! ### Section III.A: Unified Uplink Interference Framework -/

section UplinkFramework

/-- Unified `N`-user wireless uplink interference network (`eq.sinr`, `eq.fn`,
`scheduling.tex:437–484`). Each user `n : Fin N` selects a receive parameter `y : BeamSet n`
with signal gain `gain n y > 0`, coupling vector `coupling n y ∈ ℝ_+^N`, and noise power
`noise n y > 0`, subject to a uniform positive floor `ratioFloor` on `noise n y / gain n y` and
continuity of each coordinate interference function on `orthant N`. -/
structure UplinkNetwork.{u} (N : ℕ) : Type (u + 1) where
  /-- Index type $\mathcal{Y}_n$ of available beamformers or serving sites for user `n`. -/
  BeamSet : Fin N → Type u
  /-- Every user has at least one available receive option. -/
  nonempty_beamSet : ∀ n, Nonempty (BeamSet n)
  /-- Useful signal gain $b_n(y) > 0$. -/
  gain : ∀ n, BeamSet n → ℝ
  /-- Strict positivity of useful signal gains. -/
  gain_pos : ∀ n y, 0 < gain n y
  /-- Interference coupling vector $\mathbf{c}_n(y) \in \mathbb{R}_+^N$. -/
  coupling : ∀ n, BeamSet n → Fin N → ℝ
  /-- Entrywise nonnegativity of coupling vectors. -/
  coupling_nonneg : ∀ n y k, 0 ≤ coupling n y k
  /-- Effective noise power $\sigma_n(y) > 0$. -/
  noise : ∀ n, BeamSet n → ℝ
  /-- Strict positivity of effective noise powers. -/
  noise_pos : ∀ n y, 0 < noise n y
  /-- Uniform positive lower bound $\delta > 0$ on $\sigma_n(y) / b_n(y)$ (`scheduling.tex:483`). -/
  ratioFloor : ℝ
  /-- Strict positivity of `ratioFloor`. -/
  ratioFloor_pos : 0 < ratioFloor
  /-- Uniform ratio lower bound $\delta \le \sigma_n(y) / b_n(y)$. -/
  ratioFloor_le : ∀ n y, ratioFloor ≤ noise n y / gain n y
  /-- Continuity of each coordinate interference function $t_n$ (`eq.fn`) on `orthant N`. -/
  continuousOn_interferenceCoord :
    ∀ n, ContinuousOn
      (fun p ↦ sInf (Set.range fun y ↦ (coupling n y ⬝ᵥ p + noise n y) / gain n y))
      (orthant N)

/-- Constructor for `UplinkNetwork N` when every `BeamSet n` is finite: both the uniform positive
noise-to-gain ratio floor and continuity of `interferenceCoord` hold automatically. -/
noncomputable def UplinkNetwork.ofFinite.{u} {N : ℕ}
    (BeamSet : Fin N → Type u) [∀ n, Finite (BeamSet n)]
    (nonempty_beamSet : ∀ n, Nonempty (BeamSet n))
    (gain : ∀ n, BeamSet n → ℝ) (gain_pos : ∀ n y, 0 < gain n y)
    (coupling : ∀ n, BeamSet n → Fin N → ℝ) (coupling_nonneg : ∀ n y k, 0 ≤ coupling n y k)
    (noise : ∀ n, BeamSet n → ℝ) (noise_pos : ∀ n y, 0 < noise n y) :
    UplinkNetwork.{u} N where
  BeamSet := BeamSet
  nonempty_beamSet := nonempty_beamSet
  gain := gain
  gain_pos := gain_pos
  coupling := coupling
  coupling_nonneg := coupling_nonneg
  noise := noise
  noise_pos := noise_pos
  ratioFloor :=
    let _ : ∀ n, Fintype (BeamSet n) := fun n ↦ Fintype.ofFinite (BeamSet n)
    let _ : ∀ n, Nonempty (BeamSet n) := nonempty_beamSet
    if hN : 0 < N then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun n ↦
        Finset.univ.inf' Finset.univ_nonempty (fun y : BeamSet n ↦ noise n y / gain n y)
    else 1
  ratioFloor_pos := by
    let _ : ∀ n, Fintype (BeamSet n) := fun n ↦ Fintype.ofFinite (BeamSet n)
    let _ : ∀ n, Nonempty (BeamSet n) := nonempty_beamSet
    dsimp only
    split_ifs with hN
    · exact (Finset.lt_inf'_iff _).mpr fun n _ ↦
        (Finset.lt_inf'_iff _).mpr fun y _ ↦ div_pos (noise_pos n y) (gain_pos n y)
    · exact zero_lt_one
  ratioFloor_le := fun n y ↦ by
    let _ : ∀ k, Fintype (BeamSet k) := fun k ↦ Fintype.ofFinite (BeamSet k)
    let _ : ∀ k, Nonempty (BeamSet k) := nonempty_beamSet
    dsimp only
    split_ifs with hN
    · exact (Finset.inf'_le _ (Finset.mem_univ n)).trans
        (Finset.inf'_le (fun y' : BeamSet n ↦ noise n y' / gain n y') (Finset.mem_univ y))
    · exact absurd n.pos hN
  continuousOn_interferenceCoord := fun n ↦ by
    have _ : Nonempty (BeamSet n) := nonempty_beamSet n
    exact (continuous_sInf_range_of_finite fun y ↦
      ((continuous_dotProduct_const (coupling n y)).add continuous_const).div_const
        (gain n y)).continuousOn

section UplinkAPI

variable {N : ℕ} (net : UplinkNetwork N)

/-- Uplink SINR of user `n` at transmit power vector `p` (`eq.sinr`, `scheduling.tex:440`). -/
noncomputable def UplinkNetwork.uplinkSINR (p : Fin N → ℝ) (n : Fin N) : ℝ :=
  sSup (Set.range fun y ↦ net.gain n y * p n / (net.coupling n y ⬝ᵥ p + net.noise n y))

/-- Definitional expansion of `UplinkNetwork.uplinkSINR`. -/
theorem UplinkNetwork.uplinkSINR_def (p : Fin N → ℝ) (n : Fin N) :
    net.uplinkSINR p n =
      sSup (Set.range fun y ↦ net.gain n y * p n / (net.coupling n y ⬝ᵥ p + net.noise n y)) := by
  rfl

/-- Coordinate interference function $t_n(\mathbf{p})$ (`eq.fn`, `scheduling.tex:481`). -/
noncomputable def UplinkNetwork.interferenceCoord (n : Fin N) (p : Fin N → ℝ) : ℝ :=
  sInf (Set.range fun y ↦ (net.coupling n y ⬝ᵥ p + net.noise n y) / net.gain n y)

/-- Definitional expansion of `UplinkNetwork.interferenceCoord`. -/
theorem UplinkNetwork.interferenceCoord_def (n : Fin N) (p : Fin N → ℝ) :
    net.interferenceCoord n p =
      sInf (Set.range fun y ↦ (net.coupling n y ⬝ᵥ p + net.noise n y) / net.gain n y) := by
  rfl

/-- Vector interference mapping $T(\mathbf{p}) = [t_1(\mathbf{p}), \dots, t_N(\mathbf{p})]^t$
(`eq.matrix_form`, `scheduling.tex:501`). -/
noncomputable def UplinkNetwork.interferenceMap (p : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ net.interferenceCoord n p

/-- Coordinate evaluation of `UplinkNetwork.interferenceMap`. -/
@[simp]
theorem UplinkNetwork.interferenceMap_apply (p : Fin N → ℝ) (n : Fin N) :
    net.interferenceMap p n = net.interferenceCoord n p := by rfl

private lemma UplinkNetwork.coupling_dotProduct_nonneg {p : Fin N → ℝ} (hp : p ∈ orthant N)
    (n : Fin N) (y : net.BeamSet n) : 0 ≤ net.coupling n y ⬝ᵥ p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (net.coupling_nonneg n y k) (ort_at hp k)

private lemma UplinkNetwork.coord_quotient_ge_ratioFloor {p : Fin N → ℝ} (hp : p ∈ orthant N)
    (n : Fin N) (y : net.BeamSet n) :
    net.ratioFloor ≤ (net.coupling n y ⬝ᵥ p + net.noise n y) / net.gain n y := by
  rw [add_div]
  have h1 : 0 ≤ (net.coupling n y ⬝ᵥ p) / net.gain n y :=
    div_nonneg (net.coupling_dotProduct_nonneg hp n y) (net.gain_pos n y).le
  linarith [net.ratioFloor_le n y]

/-- On `orthant N`, `net.interferenceCoord n p` is bounded below by `net.ratioFloor`. -/
theorem UplinkNetwork.ratioFloor_le_interferenceCoord {p : Fin N → ℝ} (hp : p ∈ orthant N)
    (n : Fin N) : net.ratioFloor ≤ net.interferenceCoord n p := by
  have _ : Nonempty (net.BeamSet n) := net.nonempty_beamSet n
  exact le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦
    hy ▸ net.coord_quotient_ge_ratioFloor hp n y

/-- On `orthant N`, `net.interferenceCoord n p` is strictly positive (`scheduling.tex:483`). -/
theorem UplinkNetwork.interferenceCoord_pos {p : Fin N → ℝ} (hp : p ∈ orthant N) (n : Fin N) :
    0 < net.interferenceCoord n p :=
  net.ratioFloor_pos.trans_le (net.ratioFloor_le_interferenceCoord hp n)

/-- `net.interferenceMap` is a continuous positive concave mapping on `orthant N`
(`scheduling.tex:483`). -/
theorem UplinkNetwork.isPositiveConcave_interferenceMap :
    IsPositiveConcave net.interferenceMap := by
  rw [isPositiveConcave_def]
  refine ⟨continuousOn_pi.mpr net.continuousOn_interferenceCoord,
    fun p hp ↦ mk_pos fun n ↦ net.interferenceCoord_pos hp n, ?_⟩
  intro x z hx hz α hα0 hα1 n
  have _ : Nonempty (net.BeamSet n) := net.nonempty_beamSet n
  have hbdd_x : BddBelow
      (Set.range fun y ↦ (net.coupling n y ⬝ᵥ x + net.noise n y) / net.gain n y) :=
    ⟨net.ratioFloor, fun _ ⟨y, hy⟩ ↦ hy ▸ net.coord_quotient_ge_ratioFloor hx n y⟩
  have hbdd_z : BddBelow
      (Set.range fun y ↦ (net.coupling n y ⬝ᵥ z + net.noise n y) / net.gain n y) :=
    ⟨net.ratioFloor, fun _ ⟨y, hy⟩ ↦ hy ▸ net.coord_quotient_ge_ratioFloor hz n y⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, UplinkNetwork.interferenceMap_apply]
  have haff : (net.coupling n y ⬝ᵥ (α • x + (1 - α) • z) + net.noise n y) / net.gain n y =
      α * ((net.coupling n y ⬝ᵥ x + net.noise n y) / net.gain n y) +
        (1 - α) * ((net.coupling n y ⬝ᵥ z + net.noise n y) / net.gain n y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  change _ ≤ (net.coupling n y ⬝ᵥ (α • x + (1 - α) • z) + net.noise n y) / net.gain n y
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (csInf_le hbdd_x ⟨y, rfl⟩) hα0.le)
    (mul_le_mul_of_nonneg_left (csInf_le hbdd_z ⟨y, rfl⟩) (sub_pos.mpr hα1).le)

/-- `net.interferenceMap` is a standard interference mapping (`scheduling.tex:483`). -/
theorem UplinkNetwork.isStandardInterference_interferenceMap :
    IsStandardInterference net.interferenceMap :=
  net.isPositiveConcave_interferenceMap.isStandardInterference

/-- Exact utility relation `s_n = p_n / t_n(p)` (`scheduling.tex:483`) for every `p ∈ orthant N`
and user `n : Fin N`. -/
theorem UplinkNetwork.uplinkSINR_eq_div_interferenceCoord {p : Fin N → ℝ} (hp : p ∈ orthant N)
    (n : Fin N) : net.uplinkSINR p n = p n / net.interferenceCoord n p := by
  have _ : Nonempty (net.BeamSet n) := net.nonempty_beamSet n
  let S : Set ℝ := Set.range fun y ↦ (net.coupling n y ⬝ᵥ p + net.noise n y) / net.gain n y
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_ge : ∀ q ∈ S, net.ratioFloor ≤ q :=
    fun _ ⟨y, hy⟩ ↦ hy ▸ net.coord_quotient_ge_ratioFloor hp n y
  have himg : (Set.range fun y ↦ net.gain n y * p n / (net.coupling n y ⬝ᵥ p + net.noise n y)) =
      (fun q ↦ p n / q) '' S := by
    ext r
    simp only [S, Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine exists_congr fun y ↦ ?_
    rw [div_div_eq_mul_div, mul_comm (p n) (net.gain n y)]
  rw [UplinkNetwork.uplinkSINR_def, UplinkNetwork.interferenceCoord_def, himg]
  exact sSup_div_eq_div_sInf hS_ne net.ratioFloor_pos hS_ge (ort_at hp n)

/-- On `posOrthant N`, every user's uplink SINR is strictly positive (`scheduling.tex:442`). -/
theorem UplinkNetwork.uplinkSINR_pos {p : Fin N → ℝ} (hp : p ∈ posOrthant N) (n : Fin N) :
    0 < net.uplinkSINR p n := by
  have hp_ort := posOrthant_subset_orthant N hp
  rw [net.uplinkSINR_eq_div_interferenceCoord hp_ort n]
  exact div_pos (pos_at hp n) (net.interferenceCoord_pos hp_ort n)

/-- Fixed-point reformulation `eq.matrix_form` (`scheduling.tex:496–501`): for `p ∈ orthant N`
and any target vector `s : Fin N → ℝ`, `(∀ n, net.uplinkSINR p n = s n)` holds if and only if
`Matrix.diagonal s *ᵥ net.interferenceMap p = p`. -/
theorem UplinkNetwork.uplinkSINR_eq_iff_diagonal_mul_interferenceMap {p : Fin N → ℝ}
    (hp : p ∈ orthant N) (s : Fin N → ℝ) :
    (∀ n, net.uplinkSINR p n = s n) ↔ Matrix.diagonal s *ᵥ net.interferenceMap p = p := by
  constructor
  · intro hsinr
    ext n
    have ht_pos : 0 < net.interferenceCoord n p := net.interferenceCoord_pos hp n
    have hn := (net.uplinkSINR_eq_div_interferenceCoord hp n).symm.trans (hsinr n)
    simp only [Matrix.mulVec_diagonal, UplinkNetwork.interferenceMap_apply]
    exact ((div_eq_iff ht_pos.ne').mp hn).symm
  · intro hfp n
    have ht_pos : 0 < net.interferenceCoord n p := net.interferenceCoord_pos hp n
    have hn : s n * net.interferenceCoord n p = p n := by
      simpa [Matrix.mulVec_diagonal] using congrFun hfp n
    rw [net.uplinkSINR_eq_div_interferenceCoord hp n, div_eq_iff ht_pos.ne', hn]

/-- Monotone-norm power constraint set $\mathcal{P} = \{\mathbf{p} \in \mathbb{R}_+^N \mid
\|\mathbf{p}\| \le 1\}$ (`eq.C`, `scheduling.tex:489–490`). -/
def powerConstraintSet (ν : MonotoneNorm N) : Set (Fin N → ℝ) :=
  {p ∈ orthant N | ν p ≤ 1}

/-- Definitional expansion of `powerConstraintSet`. -/
theorem powerConstraintSet_def (ν : MonotoneNorm N) :
    powerConstraintSet ν = {p ∈ orthant N | ν p ≤ 1} := by rfl

/-- Membership characterization for `powerConstraintSet`. -/
@[simp, grind =]
theorem mem_powerConstraintSet_iff {ν : MonotoneNorm N} {p : Fin N → ℝ} :
    p ∈ powerConstraintSet ν ↔ p ∈ orthant N ∧ ν p ≤ 1 := by rfl

/-- `0` belongs to `powerConstraintSet ν`. -/
theorem zero_mem_powerConstraintSet (ν : MonotoneNorm N) :
    (0 : Fin N → ℝ) ∈ powerConstraintSet ν :=
  ⟨mk_ort fun _ ↦ le_rfl, by simp [ν.map_zero]⟩

/-- `powerConstraintSet ν` is convex (`scheduling.tex:492`). -/
theorem convex_powerConstraintSet (ν : MonotoneNorm N) : Convex ℝ (powerConstraintSet ν) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_orthant N hx.1 hy.1 ha hb hab, ?_⟩
  calc ν (a • x + b • y) ≤ ν (a • x) + ν (b • y) := ν.add_le _ _
    _ = a * ν x + b * ν y := by rw [ν.smul, ν.smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

/-- `powerConstraintSet ν` is downward comprehensive in `orthant N` (`scheduling.tex:492`). -/
theorem isDownwardComprehensive_powerConstraintSet (ν : MonotoneNorm N) :
    IsDownwardComprehensive (powerConstraintSet ν) :=
  isDownwardComprehensive_iff.mpr fun _ _ hx hy hxy ↦ ⟨hy, (ν.mono hy hx.1 hxy).trans hx.2⟩

/-- Scaling equivalence (`scheduling.tex:492`): for any `p_max > 0`, `{p ∈ orthant N | ν p ≤ p_max}`
coincides with `powerConstraintSet` for the scaled monotone norm `p_max⁻¹ • ν`. -/
theorem powerConstraintSet_scale (ν : MonotoneNorm N) {p_max : ℝ} (hp_max : 0 < p_max) :
    {p ∈ orthant N | ν p ≤ p_max} = powerConstraintSet (ν.scale p_max⁻¹ (inv_pos.mpr hp_max)) := by
  ext p
  simp only [Set.mem_ofPred, mem_powerConstraintSet_iff, MonotoneNorm.scale_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [inv_mul_le_iff₀ hp_max, mul_one]

/-- Associated norm-coupled interference mapping $T_{\|\cdot\|}$ (`eq.G`,
`scheduling.tex:505–509`). -/
noncomputable def UplinkNetwork.associatedNormMap (ν : MonotoneNorm N)
    (p : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ sInf (Set.range fun y ↦
    (net.coupling n y ⬝ᵥ p) / net.gain n y + (net.noise n y / net.gain n y) * ν p)

/-- Coordinate evaluation of `UplinkNetwork.associatedNormMap`. -/
@[simp]
theorem UplinkNetwork.associatedNormMap_apply (ν : MonotoneNorm N) (p : Fin N → ℝ) (n : Fin N) :
    net.associatedNormMap ν p n = sInf (Set.range fun y ↦
      (net.coupling n y ⬝ᵥ p) / net.gain n y + (net.noise n y / net.gain n y) * ν p) := by rfl

/-- When every `net.BeamSet n` is finite, `net.associatedNormMap ν` is continuous on `orthant N`. -/
theorem UplinkNetwork.continuousOn_associatedNormMap_of_finite [∀ n, Finite (net.BeamSet n)]
    (ν : MonotoneNorm N) : ContinuousOn (net.associatedNormMap ν) (orthant N) := by
  refine continuousOn_pi.mpr fun n ↦ ?_
  have _ : Nonempty (net.BeamSet n) := net.nonempty_beamSet n
  exact (continuous_sInf_range_of_finite fun y ↦
    ((continuous_dotProduct_const (net.coupling n y)).div_const (net.gain n y)).add
      (continuous_const.mul ν.continuous)).continuousOn

/-- `(net.interferenceMap, net.associatedNormMap ν)` satisfies `IsNormCoupledPair`
(`def.compatible`, `scheduling.tex:510`) whenever `net.associatedNormMap ν` is continuous on
`orthant N`. -/
theorem UplinkNetwork.isNormCoupledPair (ν : MonotoneNorm N)
    (hcont : ContinuousOn (net.associatedNormMap ν) (orthant N)) :
    IsNormCoupledPair net.interferenceMap (net.associatedNormMap ν) ν := by
  refine IsNormCoupledPair.of_continuousOn
    (continuousOn_pi.mpr net.continuousOn_interferenceCoord) hcont net.nonempty_beamSet
    (h := fun n y p ↦ (net.coupling n y ⬝ᵥ p) / net.gain n y)
    (u := fun n y ↦ net.noise n y / net.gain n y)
    net.ratioFloor_pos ?_ net.ratioFloor_le ?_ (fun _ _ _ ↦ rfl)
  · intro n y
    rw [isGeneralInterferenceFn_def]
    refine ⟨((continuous_dotProduct_const (net.coupling n y)).div_const
        (net.gain n y)).continuousOn,
      fun x hx ↦ div_nonneg (net.coupling_dotProduct_nonneg hx n y) (net.gain_pos n y).le,
      fun x z _ _ hxz ↦ div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hxz k) (net.coupling_nonneg n y k))
        (net.gain_pos n y).le,
      fun x _ α _ ↦ ?_⟩
    rw [dotProduct_smul, smul_eq_mul, mul_div_assoc]
  · intro n x _
    rw [UplinkNetwork.interferenceMap_apply, UplinkNetwork.interferenceCoord_def]
    congr 1; ext r; simp [add_div]

end UplinkAPI

end UplinkFramework

/-! ### Example 6 & Remark: Two-Timescale Cell-Less Uplink Networks with UatF Bound -/

section CellLessUatF

/-- Hermitian inner product $\mathbf{h}^H \mathbf{v} = \sum_{d=1}^D \overline{h_d}\, v_d$ on
`Fin D → ℂ`. -/
def hermitianInner {D : ℕ} (h v : Fin D → ℂ) : ℂ :=
  ∑ d : Fin D, star (h d) * v d

/-- Squared Euclidean norm $\|\mathbf{v}\|_2^2 = \sum_{d=1}^D |v_d|^2$ on `Fin D → ℂ`. -/
def complexVecNormSq {D : ℕ} (v : Fin D → ℂ) : ℝ :=
  ∑ d : Fin D, Complex.normSq (v d)

/-- `complexVecNormSq v` is always nonnegative. -/
theorem complexVecNormSq_nonneg {D : ℕ} (v : Fin D → ℂ) : 0 ≤ complexVecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Two-timescale cell-less uplink network across `D = M * L` total access-point antennas
(`example.cell-less`, `eq.sinrcl`, `scheduling.tex:444–453`) with fixed receive beamformers
`beamformer` that may be designed from imperfect channel estimates (`scheduling.tex:471–473`). -/
structure CellLessUatFNetwork (N D : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Underlying probability measure governing random channels and beamformers. -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Random complex uplink channel vector $\mathbf{h}_n(\omega) \in \mathbb{C}^D$ of user `n`. -/
  channel : Fin N → Ω → Fin D → ℂ
  /-- Fixed receive beamformer $\mathbf{v}_n(\omega) \in \mathbb{C}^D$ of user `n`. -/
  beamformer : Fin N → Ω → Fin D → ℂ
  /-- Thermal noise variance $\sigma^2 > 0$. -/
  noiseVar : ℝ
  /-- Strict positivity of `noiseVar`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Integrability of effective scalar channels $\mathbf{h}_k^H \mathbf{v}_n$. -/
  integrable_inner :
    ∀ n k, Integrable (fun ω ↦ hermitianInner (channel k ω) (beamformer n ω)) μ
  /-- Square-integrability of effective scalar channels $|\mathbf{h}_k^H \mathbf{v}_n|^2$. -/
  integrable_normSq_inner :
    ∀ n k, Integrable (fun ω ↦ Complex.normSq (hermitianInner (channel k ω) (beamformer n ω))) μ
  /-- Integrability of receive beamformer power $\|\mathbf{v}_n\|_2^2$. -/
  integrable_beamformer_normSq :
    ∀ n, Integrable (fun ω ↦ complexVecNormSq (beamformer n ω)) μ
  /-- Nonzero coherent beamforming mean $\mathbb{E}[\mathbf{h}_n^H \mathbf{v}_n] \neq 0$. -/
  expectedInner_ne_zero :
    ∀ n, (∫ ω, hermitianInner (channel n ω) (beamformer n ω) ∂μ) ≠ 0
  /-- Positive expected receive beamformer energy $\mathbb{E}[\|\mathbf{v}_n\|_2^2] > 0$. -/
  expectedBeamformerNormSq_pos :
    ∀ n, 0 < ∫ ω, complexVecNormSq (beamformer n ω) ∂μ

section CellLessAPI

variable {N D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (net : CellLessUatFNetwork N D Ω)

/-- Expected effective channel $\mathbb{E}[\mathbf{h}_n^H \mathbf{v}_n]$ of user `n`. -/
noncomputable def CellLessUatFNetwork.expectedInner (n : Fin N) : ℂ :=
  ∫ ω, hermitianInner (net.channel n ω) (net.beamformer n ω) ∂net.μ

/-- Coherent beamforming signal gain $|\mathbb{E}[\mathbf{h}_n^H \mathbf{v}_n]|^2 > 0$. -/
noncomputable def CellLessUatFNetwork.coherentGain (n : Fin N) : ℝ :=
  Complex.normSq (net.expectedInner n)

/-- Strict positivity of `CellLessUatFNetwork.coherentGain`. -/
theorem CellLessUatFNetwork.coherentGain_pos (n : Fin N) : 0 < net.coherentGain n :=
  Complex.normSq_pos.mpr (net.expectedInner_ne_zero n)

/-- Self-interference / beamforming gain uncertainty
$\mathbb{V}(\mathbf{h}_n^H \mathbf{v}_n) =
  \mathbb{E}[|\mathbf{h}_n^H \mathbf{v}_n - \mathbb{E}[\mathbf{h}_n^H \mathbf{v}_n]|^2]$
(`scheduling.tex:450–452`). -/
noncomputable def CellLessUatFNetwork.gainVariance (n : Fin N) : ℝ :=
  ∫ ω, Complex.normSq
    (hermitianInner (net.channel n ω) (net.beamformer n ω) - net.expectedInner n) ∂net.μ

/-- Nonnegativity of `CellLessUatFNetwork.gainVariance`. -/
theorem CellLessUatFNetwork.gainVariance_nonneg (n : Fin N) : 0 ≤ net.gainVariance n :=
  integral_nonneg fun _ ↦ Complex.normSq_nonneg _

/-- Second-moment identity $\mathbb{V}(\mathbf{h}_n^H \mathbf{v}_n) =
\mathbb{E}[|\mathbf{h}_n^H \mathbf{v}_n|^2] - |\mathbb{E}[\mathbf{h}_n^H \mathbf{v}_n]|^2$. -/
theorem CellLessUatFNetwork.gainVariance_eq_secondMoment_sub (n : Fin N) :
    net.gainVariance n =
      (∫ ω, Complex.normSq (hermitianInner (net.channel n ω) (net.beamformer n ω)) ∂net.μ) -
        net.coherentGain n := by
  let _ : IsProbabilityMeasure net.μ := net.isProb
  let Z : Ω → ℂ := fun ω ↦ hermitianInner (net.channel n ω) (net.beamformer n ω)
  let m : ℂ := net.expectedInner n
  have hZ_int : Integrable Z net.μ := net.integrable_inner n n
  let f₁ : Ω → ℝ := fun ω ↦ Complex.normSq (Z ω)
  let f₂ : Ω → ℝ := fun ω ↦ 2 * m.re * (Z ω).re + 2 * m.im * (Z ω).im
  have hf₁_int : Integrable f₁ net.μ := net.integrable_normSq_inner n n
  have hre_int : Integrable (fun ω ↦ (Z ω).re) net.μ := Complex.reCLM.integrable_comp hZ_int
  have him_int : Integrable (fun ω ↦ (Z ω).im) net.μ := Complex.imCLM.integrable_comp hZ_int
  have hf₂_int : Integrable f₂ net.μ :=
    (hre_int.const_mul (2 * m.re)).add (him_int.const_mul (2 * m.im))
  have hm_re : ∫ ω, (Z ω).re ∂net.μ = m.re := integral_re hZ_int
  have hm_im : ∫ ω, (Z ω).im ∂net.μ = m.im := integral_im hZ_int
  have hf₂_eq : ∫ ω, f₂ ω ∂net.μ = 2 * Complex.normSq m := by
    change ∫ ω, (2 * m.re * (Z ω).re + 2 * m.im * (Z ω).im) ∂net.μ = 2 * Complex.normSq m
    rw [integral_add (hre_int.const_mul _) (him_int.const_mul _),
      integral_const_mul, integral_const_mul, hm_re, hm_im, Complex.normSq_apply]
    ring
  have hexpand : (fun ω ↦ Complex.normSq (Z ω - m)) =
      fun ω ↦ (f₁ - f₂) ω + Complex.normSq m := by
    ext ω; simp only [f₁, f₂, Pi.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  change (∫ ω, Complex.normSq (Z ω - m) ∂net.μ) = (∫ ω, f₁ ω ∂net.μ) - Complex.normSq m
  rw [hexpand, integral_add (hf₁_int.sub hf₂_int) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hf₁_int hf₂_int, hf₂_eq, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Mean-square cross-interference $\mathbb{E}[|\mathbf{h}_k^H \mathbf{v}_n|^2]$. -/
noncomputable def CellLessUatFNetwork.crossInterference (n k : Fin N) : ℝ :=
  ∫ ω, Complex.normSq (hermitianInner (net.channel k ω) (net.beamformer n ω)) ∂net.μ

/-- Expected receive beamformer power $\mathbb{E}[\|\mathbf{v}_n\|_2^2] > 0$. -/
noncomputable def CellLessUatFNetwork.beamformerPower (n : Fin N) : ℝ :=
  ∫ ω, complexVecNormSq (net.beamformer n ω) ∂net.μ

/-- Canonical embedding of a two-timescale cell-less UatF network into `UplinkNetwork N`
(`example.cell-less`, `scheduling.tex:452`). -/
noncomputable def CellLessUatFNetwork.toUplinkNetwork : UplinkNetwork.{0} N :=
  UplinkNetwork.ofFinite
    (fun _ ↦ Unit)
    (fun _ ↦ ⟨()⟩)
    (fun n _ ↦ net.coherentGain n)
    (fun n _ ↦ net.coherentGain_pos n)
    (fun n _ k ↦ if k = n then net.gainVariance n else net.crossInterference n k)
    (fun n _ k ↦ by
      by_cases h : k = n
      · simp [h, net.gainVariance_nonneg n]
      · simp only [h, ↓reduceIte]
        exact integral_nonneg fun _ ↦ Complex.normSq_nonneg _)
    (fun n _ ↦ net.noiseVar * net.beamformerPower n)
    (fun n _ ↦ mul_pos net.noiseVar_pos (net.expectedBeamformerNormSq_pos n))

/-- Every beamformer index set of `net.toUplinkNetwork` is finite. -/
instance CellLessUatFNetwork.instFiniteBeamSet (n : Fin N) :
    Finite (net.toUplinkNetwork.BeamSet n) := by
  dsimp [CellLessUatFNetwork.toUplinkNetwork, UplinkNetwork.ofFinite]
  infer_instance

/-- Continuity of `net.toUplinkNetwork.associatedNormMap ν` on `orthant N`. -/
theorem CellLessUatFNetwork.continuousOn_associatedNormMap (ν : MonotoneNorm N) :
    ContinuousOn (net.toUplinkNetwork.associatedNormMap ν) (orthant N) :=
  net.toUplinkNetwork.continuousOn_associatedNormMap_of_finite ν

/-- Every `CellLessUatFNetwork` forms a norm-coupled pair for any monotone norm `ν`. -/
theorem CellLessUatFNetwork.isNormCoupledPair (ν : MonotoneNorm N) :
    IsNormCoupledPair net.toUplinkNetwork.interferenceMap
      (net.toUplinkNetwork.associatedNormMap ν) ν :=
  net.toUplinkNetwork.isNormCoupledPair ν (net.continuousOn_associatedNormMap ν)

/-- **Example 6 (`eq.sinrcl`, `scheduling.tex:449–451`)**: `uplinkSINR` coincides with the
use-and-then-forget (UatF) ergodic SINR expression. -/
theorem CellLessUatFNetwork.uplinkSINR_eq (p : Fin N → ℝ) (n : Fin N) :
    net.toUplinkNetwork.uplinkSINR p n =
      net.coherentGain n * p n /
        (p n * net.gainVariance n +
          (∑ k ∈ Finset.univ.erase n, p k * net.crossInterference n k) +
          net.noiseVar * net.beamformerPower n) := by
  have hrng : (Set.range fun y : net.toUplinkNetwork.BeamSet n ↦
      net.toUplinkNetwork.gain n y * p n /
        (net.toUplinkNetwork.coupling n y ⬝ᵥ p + net.toUplinkNetwork.noise n y)) =
      {net.coherentGain n * p n /
        (p n * net.gainVariance n +
          (∑ k ∈ Finset.univ.erase n, p k * net.crossInterference n k) +
          net.noiseVar * net.beamformerPower n)} := by
    change (Set.range fun _ : Unit ↦ net.coherentGain n * p n /
      ((fun k ↦ if k = n then net.gainVariance n else net.crossInterference n k) ⬝ᵥ p +
        net.noiseVar * net.beamformerPower n)) = _
    rw [Set.range_const]
    congr 2
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [ite_true, mul_comm (net.gainVariance n) (p n)]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≠ n := Finset.ne_of_mem_erase hk
    simp [hkn, mul_comm]
  rw [UplinkNetwork.uplinkSINR_def, hrng, csSup_singleton]

/-- **Imperfect-CSI & User-Grouping Independence Remark (`scheduling.tex:471–473`)**: the UatF
parameters require no equality between `beamformer n` and `channel n`, and whenever two cell-less
networks share the same `(channel, beamformer)` processes on an active user subset `S` while
unserved users (`k ∉ S`) transmit at zero power, every active user `n ∈ S` achieves identical
`uplinkSINR`. -/
theorem CellLessUatFNetwork.uplinkSINR_congr_on_activeSet
    (net₁ net₂ : CellLessUatFNetwork N D Ω) (hμ : net₁.μ = net₂.μ)
    (hσ : net₁.noiseVar = net₂.noiseVar) {S : Set (Fin N)}
    (hchan : ∀ k ∈ S, net₁.channel k = net₂.channel k)
    (hbeam : ∀ n ∈ S, net₁.beamformer n = net₂.beamformer n)
    {p : Fin N → ℝ} (hp_supp : ∀ k, k ∉ S → p k = 0) {n : Fin N} (hn : n ∈ S) :
    net₁.toUplinkNetwork.uplinkSINR p n = net₂.toUplinkNetwork.uplinkSINR p n := by
  have hexp : net₁.expectedInner n = net₂.expectedInner n := by
    simp only [CellLessUatFNetwork.expectedInner, hμ, hchan n hn, hbeam n hn]
  have hgain : net₁.coherentGain n = net₂.coherentGain n := by
    simp only [CellLessUatFNetwork.coherentGain, hexp]
  have hvar : net₁.gainVariance n = net₂.gainVariance n := by
    simp only [CellLessUatFNetwork.gainVariance, hμ, hchan n hn, hbeam n hn, hexp]
  have hpow : net₁.beamformerPower n = net₂.beamformerPower n := by
    simp only [CellLessUatFNetwork.beamformerPower, hμ, hbeam n hn]
  have hsum : (∑ k ∈ Finset.univ.erase n, p k * net₁.crossInterference n k) =
      ∑ k ∈ Finset.univ.erase n, p k * net₂.crossInterference n k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ S
    · simp only [CellLessUatFNetwork.crossInterference, hμ, hchan k hk, hbeam n hn]
    · simp [hp_supp k hk]
  rw [net₁.uplinkSINR_eq, net₂.uplinkSINR_eq, hgain, hvar, hsum, hσ, hpow]

end CellLessAPI

/-- Concrete `2`-user, `2`-antenna cell-less UatF network over a two-state Bernoulli fading space
`Bool` with imperfect-CSI receive beamforming (`beamformer 0 ≠ channel 0`) and strictly positive
beamforming gain uncertainty (`0 < gainVariance 0`), establishing non-vacuity of
`CellLessUatFNetwork`. -/
theorem exists_cellLessUatFNetwork_imperfectCSI_pos_variance :
    ∃ net : CellLessUatFNetwork 2 2 Bool,
      net.beamformer 0 ≠ net.channel 0 ∧
      0 < net.gainVariance 0 ∧
      0 < net.toUplinkNetwork.uplinkSINR (fun _ ↦ 1) 0 := by
  let μt : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let μf : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have _ : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have _ : IsFiniteMeasure μf := ⟨by simp [μf]⟩
  let μ : Measure Bool := μt + μf
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, μt, μf, ENNReal.inv_two_add_inv_two]⟩
  have hint_eval_C : ∀ f : Bool → ℂ,
      ∫ ω, f ω ∂μ = (2⁻¹ : ℝ) • f true + (2⁻¹ : ℝ) • f false := fun f ↦ by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hint_eval_R : ∀ f : Bool → ℝ,
      ∫ ω, f ω ∂μ = (2⁻¹ : ℝ) * f true + (2⁻¹ : ℝ) * f false := fun f ↦ by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
  let chan : Fin 2 → Bool → Fin 2 → ℂ := fun n ω ↦
    if n = 0 then (if ω then ![1, 0] else ![3, 0]) else ![0, 2]
  let beam : Fin 2 → Bool → Fin 2 → ℂ := fun n _ ↦
    if n = 0 then ![1, 1] else ![0, 1]
  have hexp : ∀ n : Fin 2, (∫ ω, hermitianInner (chan n ω) (beam n ω) ∂μ) = 2 := fun n ↦ by
    rw [hint_eval_C, Complex.ext_iff]
    fin_cases n <;> simp [chan, beam, hermitianInner, Fin.sum_univ_two] <;> norm_num
  have hbp : ∀ n : Fin 2, 0 < ∫ ω, complexVecNormSq (beam n ω) ∂μ := fun n ↦ by
    rw [hint_eval_R]
    fin_cases n <;> simp [beam, complexVecNormSq, Fin.sum_univ_two]
  let net : CellLessUatFNetwork 2 2 Bool :=
    { μ := μ
      isProb := hprob
      channel := chan
      beamformer := beam
      noiseVar := 1
      noiseVar_pos := zero_lt_one
      integrable_inner := fun _ _ ↦ Integrable.of_finite
      integrable_normSq_inner := fun _ _ ↦ Integrable.of_finite
      integrable_beamformer_normSq := fun _ ↦ Integrable.of_finite
      expectedInner_ne_zero := fun n ↦ by rw [hexp n]; norm_num
      expectedBeamformerNormSq_pos := hbp }
  refine ⟨net, ?_, ?_, ?_⟩
  · intro heq
    have hval := congrFun (congrFun heq true) 1
    simp [net, chan, beam] at hval
  · have hvar : net.gainVariance 0 = 1 := by
      change (∫ ω, Complex.normSq (hermitianInner (chan 0 ω) (beam 0 ω) -
        (∫ ω', hermitianInner (chan 0 ω') (beam 0 ω') ∂μ)) ∂μ) = 1
      rw [hexp 0, hint_eval_R]
      simp [chan, beam, hermitianInner, Fin.sum_univ_two, Complex.normSq_apply]
      norm_num
    linarith
  · exact net.toUplinkNetwork.uplinkSINR_pos (mk_pos fun _ ↦ zero_lt_one) 0

end CellLessUatF

/-! ### Example 7: Cellular Networks with Optimal Cell-Site Selection -/

section CellularSiteSelection

/-- Multi-cell uplink network with optimal cell-site selection (`example.cellular`,
`scheduling.tex:456–466`): `N` users select among nonempty allowed base-station subsets
`allowedBS n ⊆ Fin Y` with link gains `pathGain n y > 0` and thermal noise `noisePower > 0`. -/
structure CellularSiteSelection (N Y : ℕ) where
  /-- Nonempty finite subset $\mathcal{Y}_n \subseteq \{1,\dots,Y\}$ of candidate base stations. -/
  allowedBS : Fin N → Finset (Fin Y)
  /-- Every user is allowed to connect to at least one base station. -/
  allowedBS_nonempty : ∀ n, (allowedBS n).Nonempty
  /-- Positive channel gain $b_n(y) > 0$ from user `n` to base station `y`. -/
  pathGain : Fin N → Fin Y → ℝ
  /-- Strict positivity of channel gains. -/
  pathGain_pos : ∀ n y, 0 < pathGain n y
  /-- Link noise power $\sigma > 0$. -/
  noisePower : ℝ
  /-- Strict positivity of link noise power. -/
  noisePower_pos : 0 < noisePower

section CellularAPI

variable {N Y : ℕ} (net : CellularSiteSelection N Y)

/-- Embedding of `CellularSiteSelection N Y` into `UplinkNetwork N` (`example.cellular`). -/
noncomputable def CellularSiteSelection.toUplinkNetwork : UplinkNetwork.{0} N :=
  UplinkNetwork.ofFinite
    (fun n ↦ {y : Fin Y // y ∈ net.allowedBS n})
    (fun n ↦ (net.allowedBS_nonempty n).to_subtype)
    (fun n y ↦ net.pathGain n y.1)
    (fun n y ↦ net.pathGain_pos n y.1)
    (fun n y k ↦ if k = n then 0 else net.pathGain k y.1)
    (fun n y k ↦ by
      by_cases h : k = n
      · simp [h]
      · simp [h, (net.pathGain_pos k y.1).le])
    (fun _ _ ↦ net.noisePower)
    (fun _ _ ↦ net.noisePower_pos)

/-- Every candidate base-station set `net.toUplinkNetwork.BeamSet n` is finite. -/
instance CellularSiteSelection.instFiniteBeamSet (n : Fin N) :
    Finite (net.toUplinkNetwork.BeamSet n) := by
  dsimp [CellularSiteSelection.toUplinkNetwork, UplinkNetwork.ofFinite]
  infer_instance

/-- Continuity of `net.toUplinkNetwork.associatedNormMap ν` on `orthant N`. -/
theorem CellularSiteSelection.continuousOn_associatedNormMap (ν : MonotoneNorm N) :
    ContinuousOn (net.toUplinkNetwork.associatedNormMap ν) (orthant N) :=
  net.toUplinkNetwork.continuousOn_associatedNormMap_of_finite ν

/-- Every `CellularSiteSelection` network forms a norm-coupled pair for any monotone norm `ν`. -/
theorem CellularSiteSelection.isNormCoupledPair (ν : MonotoneNorm N) :
    IsNormCoupledPair net.toUplinkNetwork.interferenceMap
      (net.toUplinkNetwork.associatedNormMap ν) ν :=
  net.toUplinkNetwork.isNormCoupledPair ν (net.continuousOn_associatedNormMap ν)

/-- **Example 7 (`example.cellular`, `scheduling.tex:462–465`)**: `uplinkSINR` equals the maximum
SINR across all candidate base stations `y ∈ net.allowedBS n`. -/
theorem CellularSiteSelection.uplinkSINR_eq (p : Fin N → ℝ) (n : Fin N) :
    net.toUplinkNetwork.uplinkSINR p n =
      (net.allowedBS n).sup' (net.allowedBS_nonempty n) fun y ↦
        net.pathGain n y * p n /
          ((∑ k ∈ Finset.univ.erase n, net.pathGain k y * p k) + net.noisePower) := by
  let g : Fin Y → ℝ := fun y ↦
    net.pathGain n y * p n /
      ((∑ k ∈ Finset.univ.erase n, net.pathGain k y * p k) + net.noisePower)
  have hdot : ∀ y : Fin Y,
      (fun k ↦ if k = n then 0 else net.pathGain k y) ⬝ᵥ p =
        ∑ k ∈ Finset.univ.erase n, net.pathGain k y * p k := fun y ↦ by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [ite_true, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  have hrng : (Set.range fun y : net.toUplinkNetwork.BeamSet n ↦
      net.toUplinkNetwork.gain n y * p n /
        (net.toUplinkNetwork.coupling n y ⬝ᵥ p + net.toUplinkNetwork.noise n y)) =
      g '' (net.allowedBS n : Set (Fin Y)) := by
    change (Set.range fun y : {y : Fin Y // y ∈ net.allowedBS n} ↦
      net.pathGain n y.1 * p n /
        ((fun k ↦ if k = n then 0 else net.pathGain k y.1) ⬝ᵥ p + net.noisePower)) = _
    ext r
    simp only [g, hdot, Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe, exists_prop]
  rw [UplinkNetwork.uplinkSINR_def, hrng, ← Finset.sup'_eq_csSup_image]

end CellularAPI

/-- Concrete `2`-user, `2`-cell site-selection network demonstrating non-vacuity and explicit site
selection (`uplinkSINR (1, 1) 0 = 2`). -/
theorem exists_cellularSiteSelection_two_cells :
    ∃ net : CellularSiteSelection 2 2,
      net.toUplinkNetwork.uplinkSINR ![1, 1] 0 = 2 := by
  let net : CellularSiteSelection 2 2 :=
    { allowedBS := fun _ ↦ Finset.univ
      allowedBS_nonempty := fun _ ↦ Finset.univ_nonempty
      pathGain := fun n y ↦ if n = y then 4 else 1
      pathGain_pos := fun n y ↦ by split_ifs <;> norm_num
      noisePower := 1
      noisePower_pos := zero_lt_one }
  refine ⟨net, ?_⟩
  rw [net.uplinkSINR_eq]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by ext k; fin_cases k <;> simp
  apply le_antisymm
  · refine (Finset.sup'_le_iff _ _).mpr fun y _ ↦ ?_
    rw [herase]; fin_cases y <;> simp [net] <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    rw [herase]; simp [net]; norm_num

end CellularSiteSelection

/-! ### Example 8: Affine Singleton-Beamformer Uplink Networks -/

section AffineUplink

/-- Affine `N`-user uplink network (`example.linear`, `scheduling.tex:539–548`) with singleton
receive sets, signal gain vector $\mathbf{b} \in \mathbb{R}_{++}^N$, nonnegative coupling matrix
$\mathbf{C} = (\mathbf{c}_1, \dots, \mathbf{c}_N) \in \mathbb{R}_+^{N \times N}$, and noise vector
$\boldsymbol{\sigma} \in \mathbb{R}_{++}^N$. -/
structure AffineUplinkNetwork (N : ℕ) where
  /-- Useful signal gains $\mathbf{b} = (b_1, \dots, b_N) \in \mathbb{R}_{++}^N$. -/
  signalGain : Fin N → ℝ
  /-- Strict positivity of `signalGain`. -/
  signalGain_mem_posOrthant : signalGain ∈ posOrthant N
  /-- Cross-coupling matrix $\mathbf{C} \in \mathbb{R}_+^{N \times N}$ whose `n`-th column is
  $\mathbf{c}_n$. -/
  crossCoupling : Matrix (Fin N) (Fin N) ℝ
  /-- Entrywise nonnegativity of `crossCoupling`. -/
  crossCoupling_nonneg : ∀ i j, 0 ≤ crossCoupling i j
  /-- Effective noise power vector $\boldsymbol{\sigma} \in \mathbb{R}_{++}^N$. -/
  noisePower : Fin N → ℝ
  /-- Strict positivity of `noisePower`. -/
  noisePower_mem_posOrthant : noisePower ∈ posOrthant N

section AffineAPI

variable {N : ℕ} (net : AffineUplinkNetwork N)

/-- Interference matrix $\mathbf{M} := \mathrm{diag}(\mathbf{b})^{-1} \mathbf{C}^t$
(`example.linear`, `scheduling.tex:542`). -/
noncomputable def AffineUplinkNetwork.interferenceMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal net.signalGain⁻¹ * net.crossCouplingᵀ

/-- Normalized noise vector $\mathbf{u} := \mathrm{diag}(\mathbf{b})^{-1} \boldsymbol{\sigma}$
(`example.linear`, `scheduling.tex:542`). -/
noncomputable def AffineUplinkNetwork.noiseVec : Fin N → ℝ :=
  Matrix.diagonal net.signalGain⁻¹ *ᵥ net.noisePower

/-- `net.interferenceMatrix` is entrywise nonnegative. -/
theorem AffineUplinkNetwork.interferenceMatrix_nonneg (i j : Fin N) :
    0 ≤ net.interferenceMatrix i j := by
  simp only [AffineUplinkNetwork.interferenceMatrix, Matrix.diagonal_mul, Pi.inv_apply,
    Matrix.transpose_apply]
  exact mul_nonneg (inv_pos.mpr (pos_at net.signalGain_mem_posOrthant i)).le
    (net.crossCoupling_nonneg j i)

/-- `net.interferenceMatrix` satisfies `Matrix.IsEntrywiseNonneg`. -/
theorem AffineUplinkNetwork.isEntrywiseNonneg_interferenceMatrix :
    net.interferenceMatrix.IsEntrywiseNonneg :=
  fun i j ↦ net.interferenceMatrix_nonneg i j

/-- `net.noiseVec` belongs to `posOrthant N`. -/
theorem AffineUplinkNetwork.noiseVec_mem_posOrthant : net.noiseVec ∈ posOrthant N :=
  mk_pos fun i ↦ by
    simp only [AffineUplinkNetwork.noiseVec, Matrix.mulVec_diagonal, Pi.inv_apply]
    exact mul_pos (inv_pos.mpr (pos_at net.signalGain_mem_posOrthant i))
      (pos_at net.noisePower_mem_posOrthant i)

/-- Embedding of `AffineUplinkNetwork N` into `UplinkNetwork N` (`example.linear`). -/
noncomputable def AffineUplinkNetwork.toUplinkNetwork : UplinkNetwork.{0} N :=
  UplinkNetwork.ofFinite
    (fun _ ↦ Unit)
    (fun _ ↦ ⟨()⟩)
    (fun n _ ↦ net.signalGain n)
    (fun n _ ↦ pos_at net.signalGain_mem_posOrthant n)
    (fun n _ k ↦ net.crossCoupling k n)
    (fun n _ k ↦ net.crossCoupling_nonneg k n)
    (fun n _ ↦ net.noisePower n)
    (fun n _ ↦ pos_at net.noisePower_mem_posOrthant n)

/-- Every beamformer index set of `net.toUplinkNetwork` is finite. -/
instance AffineUplinkNetwork.instFiniteBeamSet (n : Fin N) :
    Finite (net.toUplinkNetwork.BeamSet n) := by
  dsimp [AffineUplinkNetwork.toUplinkNetwork, UplinkNetwork.ofFinite]
  infer_instance

/-- For `AffineUplinkNetwork`, `interferenceMap p = net.interferenceMatrix *ᵥ p + net.noiseVec`
(`scheduling.tex:542`). -/
theorem AffineUplinkNetwork.interferenceMap_eq (p : Fin N → ℝ) :
    net.toUplinkNetwork.interferenceMap p = net.interferenceMatrix *ᵥ p + net.noiseVec := by
  ext n
  have hrng : (Set.range fun y : net.toUplinkNetwork.BeamSet n ↦
      (net.toUplinkNetwork.coupling n y ⬝ᵥ p + net.toUplinkNetwork.noise n y) /
        net.toUplinkNetwork.gain n y) =
      {((net.crossCouplingᵀ *ᵥ p) n + net.noisePower n) / net.signalGain n} := by
    change (Set.range fun _ : Unit ↦ ((fun k ↦ net.crossCoupling k n) ⬝ᵥ p + net.noisePower n) /
      net.signalGain n) = _
    rw [Set.range_const]; rfl
  rw [UplinkNetwork.interferenceMap_apply, UplinkNetwork.interferenceCoord_def, hrng,
    csInf_singleton]
  have hmul : net.interferenceMatrix *ᵥ p =
      Matrix.diagonal net.signalGain⁻¹ *ᵥ (net.crossCouplingᵀ *ᵥ p) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hmul, AffineUplinkNetwork.noiseVec, Pi.add_apply, Matrix.mulVec_diagonal,
    Pi.inv_apply]
  ring

/-- For `AffineUplinkNetwork`, `associatedNormMap ν p` simplifies to
`net.interferenceMatrix *ᵥ p + ν p • net.noiseVec`. -/
theorem AffineUplinkNetwork.associatedNormMap_eq (ν : MonotoneNorm N) (p : Fin N → ℝ) :
    net.toUplinkNetwork.associatedNormMap ν p =
      net.interferenceMatrix *ᵥ p + ν p • net.noiseVec := by
  ext n
  have hrng : (Set.range fun y : net.toUplinkNetwork.BeamSet n ↦
      (net.toUplinkNetwork.coupling n y ⬝ᵥ p) / net.toUplinkNetwork.gain n y +
        (net.toUplinkNetwork.noise n y / net.toUplinkNetwork.gain n y) * ν p) =
      {(net.crossCouplingᵀ *ᵥ p) n / net.signalGain n +
        (net.noisePower n / net.signalGain n) * ν p} := by
    change (Set.range fun _ : Unit ↦ ((fun k ↦ net.crossCoupling k n) ⬝ᵥ p) / net.signalGain n +
      (net.noisePower n / net.signalGain n) * ν p) = _
    rw [Set.range_const]; rfl
  rw [UplinkNetwork.associatedNormMap_apply, hrng, csInf_singleton]
  have hmul : net.interferenceMatrix *ᵥ p =
      Matrix.diagonal net.signalGain⁻¹ *ᵥ (net.crossCouplingᵀ *ᵥ p) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hmul, AffineUplinkNetwork.noiseVec, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal, Pi.inv_apply, smul_eq_mul]
  ring

/-- Continuity of `net.toUplinkNetwork.associatedNormMap ν` on `orthant N`. -/
theorem AffineUplinkNetwork.continuousOn_associatedNormMap (ν : MonotoneNorm N) :
    ContinuousOn (net.toUplinkNetwork.associatedNormMap ν) (orthant N) :=
  net.toUplinkNetwork.continuousOn_associatedNormMap_of_finite ν

/-- Every `AffineUplinkNetwork` forms a norm-coupled pair for any monotone norm `ν`. -/
theorem AffineUplinkNetwork.isNormCoupledPair (ν : MonotoneNorm N) :
    IsNormCoupledPair net.toUplinkNetwork.interferenceMap
      (net.toUplinkNetwork.associatedNormMap ν) ν :=
  net.toUplinkNetwork.isNormCoupledPair ν (net.continuousOn_associatedNormMap ν)

/-- On `orthant N`, the asymptotic mapping of `net.toUplinkNetwork.interferenceMap` is the linear
map `p ↦ net.interferenceMatrix *ᵥ p` (`example.linear`, `scheduling.tex:542`). -/
theorem AffineUplinkNetwork.asymptoticMap_interferenceMap_eq {p : Fin N → ℝ}
    (hp : p ∈ orthant N) :
    asymptoticMap net.toUplinkNetwork.interferenceMap p = net.interferenceMatrix *ᵥ p := by
  have hfun : net.toUplinkNetwork.interferenceMap =
      fun x ↦ net.interferenceMatrix *ᵥ x + net.noiseVec :=
    funext net.interferenceMap_eq
  rw [hfun]
  exact asymptoticMap_affine net.interferenceMatrix_nonneg net.noiseVec_mem_posOrthant hp

/-- Continuity of `asymptoticMap net.toUplinkNetwork.interferenceMap` on `orthant N`. -/
theorem AffineUplinkNetwork.continuousOn_asymptoticMap :
    ContinuousOn (asymptoticMap net.toUplinkNetwork.interferenceMap) (orthant N) :=
  (Matrix.mulVecLin net.interferenceMatrix).toContinuousLinearMap.continuous.continuousOn.congr
    fun _ hp ↦ net.asymptoticMap_interferenceMap_eq hp

/-- Closed-form SINR expression for `AffineUplinkNetwork`. -/
theorem AffineUplinkNetwork.uplinkSINR_eq (p : Fin N → ℝ) (n : Fin N) :
    net.toUplinkNetwork.uplinkSINR p n =
      net.signalGain n * p n / ((net.crossCouplingᵀ *ᵥ p) n + net.noisePower n) := by
  have hrng : (Set.range fun y : net.toUplinkNetwork.BeamSet n ↦
      net.toUplinkNetwork.gain n y * p n /
        (net.toUplinkNetwork.coupling n y ⬝ᵥ p + net.toUplinkNetwork.noise n y)) =
      {net.signalGain n * p n / ((net.crossCouplingᵀ *ᵥ p) n + net.noisePower n)} := by
    change (Set.range fun _ : Unit ↦ net.signalGain n * p n /
      ((fun k ↦ net.crossCoupling k n) ⬝ᵥ p + net.noisePower n)) = _
    rw [Set.range_const]; rfl
  rw [UplinkNetwork.uplinkSINR_def, hrng, csSup_singleton]

end AffineAPI

end AffineUplink

/-! ### Section III.B: Achievable SINR and Rate Regions Without Power Constraints -/

section UnconstrainedRegions

variable {N : ℕ}

private lemma spectralGauge_congr_orthant {G₁ G₂ : (Fin N → ℝ) → (Fin N → ℝ)}
    (heq : ∀ x ∈ orthant N, G₁ x = G₂ x) (s : Fin N → ℝ) :
    spectralGauge G₁ s = spectralGauge G₂ s := by
  simp only [spectralGauge_apply, nlSpectralRadius_def]
  congr 1; ext μ
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun hx ↦
    and_congr_right fun _ ↦ by rw [heq x hx]

/-- Set of positive achievable SINR vectors without power constraints (`scheduling.tex:522, 535`).
-/
def sinrRegionNoConstraint (T : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {s ∈ posOrthant N | ∃ p ∈ posOrthant N, Matrix.diagonal s *ᵥ T p = p}

/-- Definitional expansion of `sinrRegionNoConstraint`. -/
theorem sinrRegionNoConstraint_def (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    sinrRegionNoConstraint T =
      {s ∈ posOrthant N | ∃ p ∈ posOrthant N, Matrix.diagonal s *ᵥ T p = p} := by rfl

/-- Membership characterization for `sinrRegionNoConstraint`. -/
@[simp, grind =]
theorem mem_sinrRegionNoConstraint_iff {T : (Fin N → ℝ) → (Fin N → ℝ)} {s : Fin N → ℝ} :
    s ∈ sinrRegionNoConstraint T ↔
      s ∈ posOrthant N ∧ ∃ p ∈ posOrthant N, Matrix.diagonal s *ᵥ T p = p := by rfl

/-- Uniqueness of the achieving transmit power vector `p ∈ posOrthant N` for any achievable SINR
vector `s ∈ sinrRegionNoConstraint T` (`scheduling.tex:522`). -/
theorem IsStandardInterference.existsUnique_power_of_mem_sinrRegionNoConstraint
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) {s : Fin N → ℝ}
    (hs : s ∈ sinrRegionNoConstraint T) :
    ∃! p, p ∈ posOrthant N ∧ Matrix.diagonal s *ᵥ T p = p := by
  obtain ⟨hs_pos, p, hp_pos, hfp⟩ := mem_sinrRegionNoConstraint_iff.mp hs
  refine ⟨p, ⟨hp_pos, hfp⟩, fun q ⟨hq_pos, hfq⟩ ↦ ?_⟩
  exact (hT.diagonal_mul hs_pos).fixedPoint_unique
    (posOrthant_subset_orthant N hq_pos) (posOrthant_subset_orthant N hp_pos) hfq hfp

/-- Diagonal-scaling commutation with `asymptoticMap` (`scheduling.tex:528–535`): for
`s ∈ orthant N` and `p : Fin N → ℝ`,
`asymptoticMap (fun x ↦ Matrix.diagonal s *ᵥ T x) p = Matrix.diagonal s *ᵥ asymptoticMap T p`. -/
theorem asymptoticMap_diagonal_mul (T : (Fin N → ℝ) → (Fin N → ℝ)) {s : Fin N → ℝ}
    (hs : s ∈ orthant N) (p : Fin N → ℝ) :
    asymptoticMap (fun x ↦ Matrix.diagonal s *ᵥ T x) p =
      Matrix.diagonal s *ᵥ asymptoticMap T p := by
  ext i
  let S : Set ℝ := {r : ℝ | ∃ h : ℝ, 0 < h ∧ r = h⁻¹ * T (h • p) i}
  have hS_ne : S.Nonempty := ⟨1⁻¹ * T ((1 : ℝ) • p) i, 1, zero_lt_one, rfl⟩
  have hset : {r : ℝ | ∃ h : ℝ, 0 < h ∧ r = h⁻¹ * (Matrix.diagonal s *ᵥ T (h • p)) i} =
      (fun r ↦ s i * r) '' S := by
    ext r
    simp only [S, Matrix.mulVec_diagonal, Set.mem_ofPred, Set.mem_image]
    exact ⟨fun ⟨h, hh, hr⟩ ↦ ⟨h⁻¹ * T (h • p) i, ⟨h, hh, rfl⟩, by rw [hr]; ring⟩,
      fun ⟨_, ⟨h, hh, rfl⟩, hr⟩ ↦ ⟨h, hh, by rw [← hr]; ring⟩⟩
  rw [asymptoticMap_apply, Matrix.mulVec_diagonal, asymptoticMap_apply, hset]
  rcases eq_or_lt_of_le (ort_at hs i) with hsi0 | hsi_pos
  · obtain ⟨q, hq⟩ := hS_ne
    have hzero : ((fun r : ℝ ↦ s i * r) '' S) = {0} := by
      ext r; simp only [← hsi0, zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨q, hq, hr.symm⟩⟩
    rw [hzero, csInf_singleton, ← hsi0, zero_mul]
  · by_cases hbdd : BddBelow S
    · obtain ⟨B, hB⟩ := hbdd
      have hbdd' : BddBelow ((fun r ↦ s i * r) '' S) :=
        ⟨s i * B, fun _ ⟨q, hq, hr⟩ ↦ hr ▸ mul_le_mul_of_nonneg_left (hB hq) hsi_pos.le⟩
      refine le_antisymm ?_ (le_csInf (hS_ne.image _) fun _ ⟨q, hq, hr⟩ ↦
        hr ▸ mul_le_mul_of_nonneg_left (csInf_le ⟨B, hB⟩ hq) hsi_pos.le)
      rw [← inv_mul_le_iff₀ hsi_pos]
      refine le_csInf hS_ne fun q hq ↦ ?_
      rw [inv_mul_le_iff₀ hsi_pos]
      exact csInf_le hbdd' ⟨q, hq, rfl⟩
    · have hbdd' : ¬ BddBelow ((fun r ↦ s i * r) '' S) := fun ⟨B, hB⟩ ↦
        hbdd ⟨(s i)⁻¹ * B, fun q hq ↦ (inv_mul_le_iff₀ hsi_pos).mpr (hB ⟨q, hq, rfl⟩)⟩
      rw [Real.sInf_of_not_bddBelow hbdd', Real.sInf_of_not_bddBelow hbdd, mul_zero]

/-- **Spectral characterization of unconstrained achievable SINRs (`eq.s_no_constraints`,
`scheduling.tex:534–536`)**: for any standard interference mapping `T` (`N ≥ 1`),
`sinrRegionNoConstraint T = {s ∈ posOrthant N | spectralGauge (asymptoticMap T) s < 1}`. -/
theorem sinrRegionNoConstraint_eq_spectralGauge_lt_one [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) :
    sinrRegionNoConstraint T =
      {s ∈ posOrthant N | spectralGauge (asymptoticMap T) s < 1} := by
  ext s
  simp only [mem_sinrRegionNoConstraint_iff, Set.mem_ofPred]
  refine and_congr_right fun hs ↦ ?_
  have hs_ort := posOrthant_subset_orthant N hs
  have hTs : IsStandardInterference (fun x ↦ Matrix.diagonal s *ᵥ T x) := hT.diagonal_mul hs
  have hpos_iff : (∃ p ∈ posOrthant N, Matrix.diagonal s *ᵥ T p = p) ↔
      (∃ p ∈ orthant N, Matrix.diagonal s *ᵥ T p = p) :=
    ⟨fun ⟨p, hp, hfp⟩ ↦ ⟨p, posOrthant_subset_orthant N hp, hfp⟩,
      fun ⟨p, hp, hfp⟩ ↦ ⟨p, hfp ▸ hTs.mem_posOrthant hp, hfp⟩⟩
  have hrad_eq : nlSpectralRadius (asymptoticMap (fun y ↦ Matrix.diagonal s *ᵥ T y)) =
      spectralGauge (asymptoticMap T) s := by
    rw [spectralGauge_apply]
    simp only [nlSpectralRadius_def]
    congr 1; ext μ
    exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ by rw [asymptoticMap_diagonal_mul T hs_ort x]
  rw [hpos_iff, hTs.nonempty_fixedPoints_iff_nlSpectralRadius_lt_one, hrad_eq]

/-- **Example 8 (`eq.slinear`, `scheduling.tex:544–545`)**: for an `AffineUplinkNetwork`, the
unconstrained SINR region simplifies to
`{s ∈ posOrthant N | Matrix.perronRoot (Matrix.diagonal s * net.interferenceMatrix) < 1}`. -/
theorem AffineUplinkNetwork.sinrRegionNoConstraint_eq_perronRoot_lt_one [NeZero N]
    (net : AffineUplinkNetwork N) :
    sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap =
      {s ∈ posOrthant N | Matrix.perronRoot (Matrix.diagonal s * net.interferenceMatrix) < 1} := by
  rw [sinrRegionNoConstraint_eq_spectralGauge_lt_one
    net.toUplinkNetwork.isStandardInterference_interferenceMap]
  ext s
  simp only [Set.mem_ofPred]
  refine and_congr_right fun hs ↦ ?_
  rw [spectralGauge_congr_orthant (fun p hp ↦ net.asymptoticMap_interferenceMap_eq hp) s,
    spectralGauge_mulVec net.interferenceMatrix_nonneg (posOrthant_subset_orthant N hs)]

/-- Coordinatewise inverse-Shannon map `r ↦ (e^{r_1} - 1, ..., e^{r_N} - 1)` (`scheduling.tex:558`).
-/
noncomputable def expSubOneVec (r : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.exp (r i) - 1

/-- Definitional expansion of `expSubOneVec`. -/
theorem expSubOneVec_def (r : Fin N → ℝ) : expSubOneVec r = fun i ↦ Real.exp (r i) - 1 := by rfl

/-- Coordinate evaluation of `expSubOneVec`. -/
@[simp, grind =]
theorem expSubOneVec_apply (r : Fin N → ℝ) (i : Fin N) :
    expSubOneVec r i = Real.exp (r i) - 1 := by rfl

/-- `expSubOneVec 0 = 0`. -/
@[simp]
theorem expSubOneVec_zero : expSubOneVec (0 : Fin N → ℝ) = 0 := by ext i; simp

/-- Continuity of `expSubOneVec`. -/
theorem continuous_expSubOneVec : Continuous (expSubOneVec (N := N)) :=
  continuous_pi fun i ↦ (Real.continuous_exp.comp (continuous_apply i)).sub continuous_const

/-- Coordinatewise monotonicity of `expSubOneVec`. -/
theorem expSubOneVec_mono {r₁ r₂ : Fin N → ℝ} (hr : r₁ ≤ r₂) :
    expSubOneVec r₁ ≤ expSubOneVec r₂ :=
  fun i ↦ sub_le_sub_right (Real.exp_le_exp.mpr (hr i)) 1

/-- `expSubOneVec r ∈ orthant N` iff `r ∈ orthant N`. -/
theorem expSubOneVec_mem_orthant_iff {r : Fin N → ℝ} :
    expSubOneVec r ∈ orthant N ↔ r ∈ orthant N := by
  simp only [mem_orthant_iff, expSubOneVec_apply, sub_nonneg, Real.one_le_exp_iff]

/-- `expSubOneVec` maps `orthant N` into `orthant N`. -/
theorem expSubOneVec_mem_orthant {r : Fin N → ℝ} (hr : r ∈ orthant N) :
    expSubOneVec r ∈ orthant N :=
  expSubOneVec_mem_orthant_iff.mpr hr

/-- `expSubOneVec r ∈ posOrthant N` iff `r ∈ posOrthant N`. -/
theorem expSubOneVec_mem_posOrthant_iff {r : Fin N → ℝ} :
    expSubOneVec r ∈ posOrthant N ↔ r ∈ posOrthant N := by
  simp only [mem_posOrthant_iff, expSubOneVec_apply, sub_pos, Real.one_lt_exp_iff]

/-- `expSubOneVec` maps `posOrthant N` into `posOrthant N`. -/
theorem expSubOneVec_mem_posOrthant {r : Fin N → ℝ} (hr : r ∈ posOrthant N) :
    expSubOneVec r ∈ posOrthant N :=
  expSubOneVec_mem_posOrthant_iff.mpr hr

/-- Coordinatewise Shannon rate map `s ↦ (log(1 + s_1), ..., log(1 + s_N))` (`scheduling.tex:558`).
-/
noncomputable def logAddOneVec (s : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.log (1 + s i)

/-- Coordinate evaluation of `logAddOneVec`. -/
@[simp, grind =]
theorem logAddOneVec_apply (s : Fin N → ℝ) (i : Fin N) :
    logAddOneVec s i = Real.log (1 + s i) := by rfl

/-- Left inverse `logAddOneVec (expSubOneVec r) = r` for every `r : Fin N → ℝ`. -/
@[simp]
theorem logAddOneVec_expSubOneVec (r : Fin N → ℝ) :
    logAddOneVec (expSubOneVec r) = r := by
  ext i; simp [Real.log_exp]

/-- Right inverse `expSubOneVec (logAddOneVec s) = s` on `orthant N`. -/
theorem expSubOneVec_logAddOneVec {s : Fin N → ℝ} (hs : s ∈ orthant N) :
    expSubOneVec (logAddOneVec s) = s := by
  ext i
  have h1 : 0 < 1 + s i := by linarith [ort_at hs i]
  simp [Real.exp_log h1]

/-- `logAddOneVec` maps `posOrthant N` into `posOrthant N`. -/
theorem logAddOneVec_mem_posOrthant {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    logAddOneVec s ∈ posOrthant N :=
  mk_pos fun i ↦ Real.log_pos (by linarith [pos_at hs i])

/-- Set of achievable rates without power constraints (`eq.R`, `scheduling.tex:560–562`). -/
noncomputable def rateRegionNoConstraint (T : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {r ∈ orthant N | spectralGauge (asymptoticMap T) (expSubOneVec r) < 1}

/-- Definitional expansion of `rateRegionNoConstraint`. -/
theorem rateRegionNoConstraint_def (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    rateRegionNoConstraint T =
      {r ∈ orthant N | spectralGauge (asymptoticMap T) (expSubOneVec r) < 1} := by rfl

/-- Membership characterization for `rateRegionNoConstraint`. -/
@[simp, grind =]
theorem mem_rateRegionNoConstraint_iff {T : (Fin N → ℝ) → (Fin N → ℝ)} {r : Fin N → ℝ} :
    r ∈ rateRegionNoConstraint T ↔
      r ∈ orthant N ∧ spectralGauge (asymptoticMap T) (expSubOneVec r) < 1 := by rfl

/-- Shannon bijection (`scheduling.tex:558–562`) between `sinrRegionNoConstraint T` and
`rateRegionNoConstraint T ∩ posOrthant N`. -/
theorem bijOn_logAddOneVec_sinrRegionNoConstraint [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) :
    Set.BijOn logAddOneVec (sinrRegionNoConstraint T)
      (rateRegionNoConstraint T ∩ posOrthant N) := by
  rw [sinrRegionNoConstraint_eq_spectralGauge_lt_one hT]
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun r hr ↦ ?_⟩
  · have hs_ort := posOrthant_subset_orthant N hs.1
    have hlog_pos := logAddOneVec_mem_posOrthant hs.1
    refine ⟨mem_rateRegionNoConstraint_iff.mpr ⟨posOrthant_subset_orthant N hlog_pos, ?_⟩,
      hlog_pos⟩
    rw [expSubOneVec_logAddOneVec hs_ort]
    exact hs.2
  · rw [← expSubOneVec_logAddOneVec (posOrthant_subset_orthant N hs₁.1),
      ← expSubOneVec_logAddOneVec (posOrthant_subset_orthant N hs₂.1), heq]
  · refine ⟨expSubOneVec r, ⟨expSubOneVec_mem_posOrthant hr.2,
      (mem_rateRegionNoConstraint_iff.mp hr.1).2⟩, logAddOneVec_expSubOneVec r⟩

/-- Truncated spectral gauge extension $h(\mathbf{x}) := g_G([\mathbf{x}]_+)$ (`eq.chainineq`,
`scheduling.tex:573–580`): if `spectralGauge G` is convex on `orthant N`, then
`x ↦ spectralGauge G (posPartVec x)` is convex on `Set.univ`. -/
theorem IsGeneralInterference.convexOn_univ_spectralGauge_posPartVec
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G)
    (hconv : ConvexOn ℝ (orthant N) (spectralGauge G)) :
    ConvexOn ℝ Set.univ (fun x ↦ spectralGauge G (posPartVec x)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb_ort : a • posPartVec x₁ + b • posPartVec x₂ ∈ orthant N :=
    convex_orthant N (posPartVec_mem_orthant x₁) (posPartVec_mem_orthant x₂) ha hb hab
  have hpos_le : posPartVec (a • x₁ + b • x₂) ≤ a • posPartVec x₁ + b • posPartVec x₂ := fun i ↦ by
    have hnn := ort_at hcomb_ort i
    simp only [posPartVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnn ⊢
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left (x₁ i) 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left (x₂ i) 0) hb))
      hnn
  calc spectralGauge G (posPartVec (a • x₁ + b • x₂))
      ≤ spectralGauge G (a • posPartVec x₁ + b • posPartVec x₂) :=
        hG.spectralGauge_mono (posPartVec_mem_orthant _) hcomb_ort hpos_le
    _ ≤ a * spectralGauge G (posPartVec x₁) + b * spectralGauge G (posPartVec x₂) :=
        hconv.2 (posPartVec_mem_orthant x₁) (posPartVec_mem_orthant x₂) ha hb hab

/-- **Proposition 4 (`proposition.Rconvexity`, `scheduling.tex:565–582`)**: for any general
interference mapping `G` (in particular `G = asymptoticMap T`), if `spectralGauge G` is convex on
`orthant N`, then `r ↦ spectralGauge G (expSubOneVec r)` is convex on `orthant N`. -/
theorem IsGeneralInterference.convexOn_orthant_spectralGauge_comp_expSubOneVec
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G)
    (hconv : ConvexOn ℝ (orthant N) (spectralGauge G)) :
    ConvexOn ℝ (orthant N) (fun r ↦ spectralGauge G (expSubOneVec r)) := by
  have hh_conv := hG.convexOn_univ_spectralGauge_posPartVec hconv
  refine ⟨convex_orthant N, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  have hexp_le : expSubOneVec (a • r₁ + b • r₂) ≤ a • expSubOneVec r₁ + b • expSubOneVec r₂ := by
    intro i
    have hce := convexOn_exp.2 (Set.mem_univ (r₁ i)) (Set.mem_univ (r₂ i)) ha hb hab
    simp only [expSubOneVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hce ⊢
    linarith
  have hcomb_ort : a • r₁ + b • r₂ ∈ orthant N := convex_orthant N hr₁ hr₂ ha hb hab
  calc spectralGauge G (expSubOneVec (a • r₁ + b • r₂))
      = spectralGauge G (posPartVec (expSubOneVec (a • r₁ + b • r₂))) := by
        rw [posPartVec_eq_self (expSubOneVec_mem_orthant hcomb_ort)]
    _ ≤ spectralGauge G (posPartVec (a • expSubOneVec r₁ + b • expSubOneVec r₂)) :=
        hG.spectralGauge_mono (posPartVec_mem_orthant _) (posPartVec_mem_orthant _)
          (posPartVec_mono hexp_le)
    _ ≤ a * spectralGauge G (posPartVec (expSubOneVec r₁)) +
          b * spectralGauge G (posPartVec (expSubOneVec r₂)) :=
        hh_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = a * spectralGauge G (expSubOneVec r₁) + b * spectralGauge G (expSubOneVec r₂) := by
        rw [posPartVec_eq_self (expSubOneVec_mem_orthant hr₁),
          posPartVec_eq_self (expSubOneVec_mem_orthant hr₂)]

/-- Specialization of Proposition 4 (`proposition.Rconvexity`) to `asymptoticMap T`. -/
theorem IsStandardInterference.convexOn_orthant_spectralGauge_asymptoticMap_expSubOneVec
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    (hconv : ConvexOn ℝ (orthant N) (spectralGauge (asymptoticMap T))) :
    ConvexOn ℝ (orthant N) (fun r ↦ spectralGauge (asymptoticMap T) (expSubOneVec r)) :=
  hT.isGeneralInterference_asymptoticMap.convexOn_orthant_spectralGauge_comp_expSubOneVec hconv

/-- **Corollary 1 (SINR region, `cor.setr`, `scheduling.tex:586–589`)**: if `spectralGauge` of
`asymptoticMap T` is convex on `posOrthant N`, then `sinrRegionNoConstraint T` is convex. -/
theorem IsStandardInterference.convex_sinrRegionNoConstraint [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge (asymptoticMap T))) :
    Convex ℝ (sinrRegionNoConstraint T) := by
  rw [sinrRegionNoConstraint_eq_spectralGauge_lt_one hT]
  exact hconv.convex_lt 1

/-- **Corollary 1 (rate region, `cor.setr`, `scheduling.tex:586–589`)**: if `spectralGauge` of
`asymptoticMap T` is convex on `posOrthant N`, then `rateRegionNoConstraint T` is convex. -/
theorem IsStandardInterference.convex_rateRegionNoConstraint [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge (asymptoticMap T))) :
    Convex ℝ (rateRegionNoConstraint T) := by
  have hG := hT.isGeneralInterference_asymptoticMap
  have hconv_ort := hG.convexOn_orthant_spectralGauge_of_posOrthant hconv
  rw [rateRegionNoConstraint_def]
  exact (hG.convexOn_orthant_spectralGauge_comp_expSubOneVec hconv_ort).convex_lt 1

/-- **Corollary 1 (`cor.setr`, combined statement, `scheduling.tex:586–589`)**: convexity of
`spectralGauge (asymptoticMap T)` on `posOrthant N` implies convexity of both
`sinrRegionNoConstraint T` and `rateRegionNoConstraint T`. -/
theorem IsStandardInterference.convex_sinrAndRateRegionNoConstraint [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge (asymptoticMap T))) :
    Convex ℝ (sinrRegionNoConstraint T) ∧ Convex ℝ (rateRegionNoConstraint T) :=
  ⟨hT.convex_sinrRegionNoConstraint hconv, hT.convex_rateRegionNoConstraint hconv⟩

private lemma AffineUplinkNetwork.convexOn_posOrthant_spectralGauge_of_isInverseZMatrix
    (net : AffineUplinkNetwork N) (hInvZ : net.interferenceMatrix.IsInverseZMatrix) :
    ConvexOn ℝ (posOrthant N)
      (spectralGauge (asymptoticMap net.toUplinkNetwork.interferenceMap)) := by
  have hfriedland : ConvexOn ℝ (orthant N)
      (fun d ↦ Matrix.perronRoot (Matrix.diagonal d * net.interferenceMatrix)) := by
    rw [orthant_def]
    exact Matrix.perronRoot_diagonal_mul_convexOn net.isEntrywiseNonneg_interferenceMatrix hInvZ
  have hconv_ort : ConvexOn ℝ (orthant N)
      (spectralGauge (asymptoticMap net.toUplinkNetwork.interferenceMap)) := by
    refine hfriedland.congr fun d hd ↦ ?_
    rw [spectralGauge_congr_orthant (fun p hp ↦ net.asymptoticMap_interferenceMap_eq hp) d,
      spectralGauge_mulVec net.interferenceMatrix_nonneg hd]
  exact hconv_ort.subset (posOrthant_subset_orthant N) (convex_posOrthant N)

/-- **Remark 4 & Corollary 1 (`remark.nopc`, `cor.setr`, `scheduling.tex:554–557, 586–589`)**: for
an `AffineUplinkNetwork`, if `net.interferenceMatrix` is an inverse Z-matrix, then
`sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap` is convex. -/
theorem AffineUplinkNetwork.convex_sinrRegionNoConstraint_of_isInverseZMatrix [NeZero N]
    (net : AffineUplinkNetwork N) (hInvZ : net.interferenceMatrix.IsInverseZMatrix) :
    Convex ℝ (sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap) :=
  net.toUplinkNetwork.isStandardInterference_interferenceMap.convex_sinrRegionNoConstraint
    (net.convexOn_posOrthant_spectralGauge_of_isInverseZMatrix hInvZ)

/-- **Corollary 1 (`cor.setr`, `scheduling.tex:586–589`)**: for an `AffineUplinkNetwork`, if
`net.interferenceMatrix` is an inverse Z-matrix, then
`rateRegionNoConstraint net.toUplinkNetwork.interferenceMap` is convex. -/
theorem AffineUplinkNetwork.convex_rateRegionNoConstraint_of_isInverseZMatrix [NeZero N]
    (net : AffineUplinkNetwork N) (hInvZ : net.interferenceMatrix.IsInverseZMatrix) :
    Convex ℝ (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap) :=
  net.toUplinkNetwork.isStandardInterference_interferenceMap.convex_rateRegionNoConstraint
    (net.convexOn_posOrthant_spectralGauge_of_isInverseZMatrix hInvZ)

/-- Combined inverse Z-matrix convexity certificate (`remark.nopc`, `cor.setr`) for both
unconstrained utility regions of an `AffineUplinkNetwork`. -/
theorem AffineUplinkNetwork.convex_sinrAndRateRegionNoConstraint_of_isInverseZMatrix [NeZero N]
    (net : AffineUplinkNetwork N) (hInvZ : net.interferenceMatrix.IsInverseZMatrix) :
    Convex ℝ (sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap) ∧
      Convex ℝ (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap) :=
  ⟨net.convex_sinrRegionNoConstraint_of_isInverseZMatrix hInvZ,
    net.convex_rateRegionNoConstraint_of_isInverseZMatrix hInvZ⟩

/-- Concrete `2`-user `AffineUplinkNetwork` whose interference matrix `![![2, 1], ![1, 2]]` is an
inverse Z-matrix, witnessing joint non-vacuity of Corollary 1 (`cor.setr`) with nonempty convex
`sinrRegionNoConstraint` and `rateRegionNoConstraint`. -/
theorem exists_affineUplinkNetwork_isInverseZMatrix_nonempty_regions :
    ∃ net : AffineUplinkNetwork 2,
      net.interferenceMatrix.IsInverseZMatrix ∧
      (sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap).Nonempty ∧
      (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap ∩ posOrthant 2).Nonempty ∧
      Convex ℝ (sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap) ∧
      Convex ℝ (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
  let net : AffineUplinkNetwork 2 :=
    { signalGain := ![1, 1]
      signalGain_mem_posOrthant := mk_pos fun i ↦ by fin_cases i <;> norm_num
      crossCoupling := C
      crossCoupling_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C]
      noisePower := ![1, 1]
      noisePower_mem_posOrthant := mk_pos fun i ↦ by fin_cases i <;> norm_num }
  have hM_eq : net.interferenceMatrix = C := by
    ext i j
    rw [AffineUplinkNetwork.interferenceMatrix, Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [net, C]
  have hInvZ : net.interferenceMatrix.IsInverseZMatrix := by
    rw [Matrix.isInverseZMatrix_finTwo_iff_det_pos net.isEntrywiseNonneg_interferenceMatrix,
      hM_eq, Matrix.det_fin_two]
    norm_num [C]
  have hs_mem : ![(1 / 6 : ℝ), 1 / 6] ∈
      sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap := by
    rw [mem_sinrRegionNoConstraint_iff]
    refine ⟨mk_pos fun i ↦ by fin_cases i <;> norm_num, ![1 / 3, 1 / 3],
      mk_pos fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [net.interferenceMap_eq, hM_eq]
    ext i
    fin_cases i <;>
      simp [net, C, AffineUplinkNetwork.noiseVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hr_ne : (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap ∩
      posOrthant 2).Nonempty :=
    ⟨logAddOneVec ![(1 / 6 : ℝ), 1 / 6],
      (bijOn_logAddOneVec_sinrRegionNoConstraint
        net.toUplinkNetwork.isStandardInterference_interferenceMap).mapsTo hs_mem⟩
  exact ⟨net, hInvZ, ⟨_, hs_mem⟩, hr_ne,
    net.convex_sinrAndRateRegionNoConstraint_of_isInverseZMatrix hInvZ⟩

end UnconstrainedRegions

attribute [nolint defsWithUnderscore]
  UplinkNetwork.BeamSet UplinkNetwork.gain UplinkNetwork.coupling UplinkNetwork.noise
  UplinkNetwork.ratioFloor UplinkNetwork.ofFinite UplinkNetwork.uplinkSINR
  UplinkNetwork.interferenceCoord UplinkNetwork.interferenceMap powerConstraintSet
  UplinkNetwork.associatedNormMap hermitianInner complexVecNormSq CellLessUatFNetwork.μ
  CellLessUatFNetwork.channel CellLessUatFNetwork.beamformer CellLessUatFNetwork.noiseVar
  CellLessUatFNetwork.expectedInner CellLessUatFNetwork.coherentGain
  CellLessUatFNetwork.gainVariance CellLessUatFNetwork.crossInterference
  CellLessUatFNetwork.beamformerPower CellLessUatFNetwork.toUplinkNetwork
  CellularSiteSelection.allowedBS CellularSiteSelection.pathGain CellularSiteSelection.noisePower
  CellularSiteSelection.toUplinkNetwork AffineUplinkNetwork.signalGain
  AffineUplinkNetwork.crossCoupling AffineUplinkNetwork.noisePower
  AffineUplinkNetwork.interferenceMatrix AffineUplinkNetwork.noiseVec
  AffineUplinkNetwork.toUplinkNetwork sinrRegionNoConstraint expSubOneVec logAddOneVec
  rateRegionNoConstraint

end Papers.arxiv_2507_23707
