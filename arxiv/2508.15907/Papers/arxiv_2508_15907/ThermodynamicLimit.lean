module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15907.DecayOfCorrelations
public import Papers.arxiv_2508_15907.FiniteRangeDynamics
public import Papers.arxiv_2508_15907.LocalIndistinguishability

import PaperLib.Analysis.CStarAlgebra.KMSLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Thermodynamic Limit: Limit Gibbs State, LI, DoC, and KMS Property

Construction of the unique thermodynamic-limit Gibbs state `ω_{ℤ^D}^β` on the quasi-local spin
$C^*$-algebra `CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)` as the weak-* limit of
finite-volume Gibbs states along `Λ ↗ ℤ^D`, together with thermodynamic-limit local
indistinguishability (LI), decay of correlations (DoC), and the `(τ^{ℤ^D}, β)`-KMS property,
formalizing items (i)–(iv) of the thermodynamic-limit corollary of `arXiv:2508.15907v2`
(Section 2.2) under standard Lean axioms.

## Main declarations

* Constant unification and lattice-ball geometry: `docA_eq_liA`, `latticeBall_mono`,
  `isRConnected_latticeBall_of_pos`, `tendsto_latticeBall_zero_atTop`.
* Finite-volume Gibbs bridge and Cauchy net:
  `gibbsQuasiLocalState_embedLocalSpin_self_eq_gibbsExp`,
  `gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp`, `cauchy_gibbsQuasiLocalState_embedLocalSpin`.
* Thermodynamic-limit state and weak-* convergence (Corollary (ii)): `thermodynamicLimitState`,
  `thermodynamicLimitState_embedLocalSpin`, `thermodynamicLimitState_one`,
  `norm_thermodynamicLimitState`, `tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop`,
  `tendsto_gibbsQuasiLocalState_atTop`, `tendsto_gibbsQuasiLocalState_of_exhaustion`,
  `thermodynamicLimitState_unique`.
* Thermodynamic-limit LI and DoC (Corollary (ii)–(iii)): `thermodynamicLimitState_LI`,
  `thermodynamicLimitState_DoC`.
* KMS property and combined corollary (Corollary (i)–(iv)): `isKMSState_thermodynamicLimitState`,
  `cor_thermodynamic_limit_explicit`, `cor_thermodynamic_limit`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 2.2, Corollary (DoC and LI in the thermodynamic limit), items (i)–(iv).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Complex Filter Finset Matrix Topology TauCeti.QuantumSpin
open CStarAlgebra (QuasiLocalSpinAlgebra embedLocalSpin gibbsQuasiLocalState)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Constant Unification, Lattice-Ball Connectivity, and Exhaustions -/

section LatticeBallsAndConstants

variable {D q : ℕ}

/-- The explicit relative form-bound thresholds for decay of correlations and local
indistinguishability coincide identically. -/
theorem docA_eq_liA (D q R : ℕ) : docA D q R = liA D q R := by
  rw [docA_def, liA_def]

/-- Monotonicity of closed `ℓ¹` lattice balls in the radius. -/
theorem latticeBall_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (x : Lattice D) :
    latticeBall M₁ x ⊆ latticeBall M₂ x := fun _ hy ↦
  mem_latticeBall.mpr ((mem_latticeBall.mp hy).trans hM)

/-- Every closed `ℓ¹` ball in `ℤ^D` is `R`-connected whenever `1 ≤ R`. -/
theorem isRConnected_latticeBall_of_pos {D R M : ℕ} (hR : 1 ≤ R) (x : Lattice D) :
    IsRConnected R (latticeBall M x) := by
  rw [isRConnected_iff_simpleGraph_connected (latticeBall_nonempty M x)]
  have hreach : ∀ (n : ℕ) (y : Lattice D) (hy : y ∈ latticeBall M x), l1Dist x y = n →
      ((rConnGraph R).induce (latticeBall M x : Set (Lattice D))).Reachable
        ⟨y, hy⟩ ⟨x, self_mem_latticeBall M x⟩ := by
    intro n
    induction n with
    | zero =>
        intro y hy h0; obtain rfl : x = y := l1Dist_eq_zero.mp h0
        exact SimpleGraph.Reachable.refl _
    | succ k ih =>
        intro y hy hdist
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show ∑ i : Fin D, (x i - y i).natAbs ≠ 0 by rw [← l1Dist_def, hdist]; omega)
        let y' : Lattice D := Function.update y i (if y i < x i then y i + 1 else y i - 1)
        have hstep_coord : (x i - y' i).natAbs + 1 = (x i - y i).natAbs := by
          dsimp only [y']; rw [Function.update_self]; split_ifs <;> omega
        have hdist_y' : l1Dist x y' = k := by
          have hrest : ∑ j ∈ Finset.univ.erase i, (x j - y' j).natAbs =
              ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs :=
            Finset.sum_congr rfl fun j hj ↦ by simp [y', (Finset.mem_erase.mp hj).1]
          have hadd : l1Dist x y' + 1 = l1Dist x y := by
            rw [l1Dist_def, l1Dist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest]
            omega
          omega
        have hy' : y' ∈ latticeBall M x := by rw [mem_latticeBall] at hy ⊢; omega
        have hy_ne : y ≠ y' := fun heq ↦ by
          have := congrFun heq i
          dsimp only [y'] at this; rw [Function.update_self] at this; split_ifs at this <;> omega
        have hdist_step : l1Dist y y' = 1 := by
          rw [l1Dist_def, Finset.sum_eq_single i]
          · dsimp only [y']; rw [Function.update_self]; split_ifs <;> omega
          · intro j _ hji; simp [y', hji]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        have hadj : ((rConnGraph R).induce (latticeBall M x : Set (Lattice D))).Adj
            ⟨y, hy⟩ ⟨y', hy'⟩ := by
          simp only [SimpleGraph.induce_adj, rConnGraph_adj]
          exact ⟨hy_ne, by rw [hdist_step]; omega⟩
        exact hadj.reachable.trans (ih y' hy' hdist_y')
  have : Nonempty (latticeBall M x : Set (Lattice D)) := (latticeBall_nonempty M x).to_subtype
  exact ⟨fun a b ↦ (hreach (l1Dist x a.1) a.1 a.2 rfl).trans
    (hreach (l1Dist x b.1) b.1 b.2 rfl).symm⟩

/-- The sequence of `ℓ¹` balls `n ↦ B_n(0)` exhausts `ℤ^D` along `Filter.atTop`. -/
theorem tendsto_latticeBall_zero_atTop {D : ℕ} :
    Filter.Tendsto (fun n : ℕ ↦ latticeBall (D := D) n 0) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun Λ ↦
    ⟨Λ.sup (l1Dist 0), fun _ hn _ hx ↦
      mem_latticeBall.mpr ((Finset.le_sup (f := l1Dist 0) hx).trans hn)⟩

end LatticeBallsAndConstants

/-! ### 2. Finite-Volume Gibbs State Bridge and Cauchy Net on Local Observables -/

section GibbsBridgeAndCauchy

variable {D q : ℕ}

/-- On the finite volume `Λ` itself, the lifted quasi-local Gibbs state of
`toInteraction R h hh v hv` coincides with `gibbsExp R h v Λ`. -/
theorem gibbsQuasiLocalState_embedLocalSpin_self_eq_gibbsExp [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (β : ℝ) (A : LocalAlg Λ q) :
    gibbsQuasiLocalState (toInteraction R h hh v hv) Λ β (embedLocalSpin Λ A) =
      gibbsExp R h v Λ (isHermitian_H hh hv Λ) β A := by
  rw [CStarAlgebra.gibbsQuasiLocalState_embedLocalSpin, gibbsExp_eq_trace_exp_mul_div, Z_def,
    ((toInteraction R h hh v hv).isHermitian_localHamiltonian Λ).gibbsState_apply,
    localHamiltonian_toInteraction]

/-- On any subregion `X ⊆ Λ`, the lifted quasi-local Gibbs state of `toInteraction R h hh v hv`
agrees with `gibbsExp R h v Λ` evaluated on `inclusion hXΛ A`. -/
theorem gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {X Λ : Finset (Lattice D)} (hXΛ : X ⊆ Λ) (β : ℝ) (A : LocalAlg X q) :
    gibbsQuasiLocalState (toInteraction R h hh v hv) Λ β (embedLocalSpin X A) =
      gibbsExp R h v Λ (isHermitian_H hh hv Λ) β (inclusion hXΛ A) := by
  rw [← CStarAlgebra.embedLocalSpin_inclusion hXΛ A,
    gibbsQuasiLocalState_embedLocalSpin_self_eq_gibbsExp]

private lemma regionInterior_zero (Λ : Finset (Lattice D)) : regionInterior 0 Λ = Λ := by
  ext x
  have hball : latticeBall 0 x = {x} := by
    ext y; rw [mem_latticeBall, Nat.le_zero, l1Dist_eq_zero, Finset.mem_singleton, eq_comm]
  simp [mem_regionInterior, hball]

private lemma V_zero_eq_inclusion_add_sdiff
    (v : (x : Lattice D) → LocalAlg (latticeBall 0 x) q)
    {X Λ : Finset (Lattice D)} (hXΛ : X ⊆ Λ) :
    V 0 v Λ = inclusion hXΛ (V 0 v X) + inclusion Finset.sdiff_subset (V 0 v (Λ \ X)) := by
  rw [V_def, V_def, V_def, map_sum, map_sum]
  simp only [inclusion_inclusion]
  rw [← Finset.sum_filter_add_sum_filter_not (regionInterior 0 Λ).attach (fun x ↦ x.1 ∈ X)]
  congr 1
  · refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, by rw [regionInterior_zero]; exact (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, regionInterior_mono 0 hXΛ x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, regionInterior_subset 0 X x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, by
        rw [regionInterior_zero]
        exact Finset.mem_sdiff.mpr ⟨regionInterior_subset 0 Λ x.2, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x _ ↦ ⟨x.1, regionInterior_mono 0 Finset.sdiff_subset x.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp (regionInterior_subset 0 (Λ \ X) x.2)).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma gibbsExp_zero_range_eq [NeZero q]
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall 0 x) q) (hv : ∀ x, (v x).IsHermitian)
    {X Λ : Finset (Lattice D)} (hXΛ : X ⊆ Λ) (β : ℝ) (A : LocalAlg X q) :
    gibbsExp 0 h v Λ (isHermitian_H hh hv Λ) β (inclusion hXΛ A) =
      gibbsExp 0 h v X (isHermitian_H hh hv X) β A := by
  have hsplit : H 0 h v Λ =
      inclusion hXΛ (H 0 h v X) + inclusion Finset.sdiff_subset (H 0 h v (Λ \ X)) := by
    rw [H_def, H_def, H_def, map_add, map_add, H0_eq_inclusion_add_sdiff h hXΛ,
      V_zero_eq_inclusion_add_sdiff v hXΛ]
    abel
  have hrsmul : ∀ {A₁ B₁ : Finset (Lattice D)} (hs : A₁ ⊆ B₁) (M : LocalAlg A₁ q),
      -(β • inclusion hs M) = inclusion hs (-(β • M)) := fun hs M ↦ by
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_neg, map_smul]
  have hexp : NormedSpace.exp (-(β • H 0 h v Λ)) =
      inclusion hXΛ (NormedSpace.exp (-(β • H 0 h v X))) *
        inclusion Finset.sdiff_subset (NormedSpace.exp (-(β • H 0 h v (Λ \ X)))) := by
    rw [hsplit, smul_add, neg_add, hrsmul, hrsmul,
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        (commute_inclusion_inclusion hXΛ Finset.sdiff_subset Finset.disjoint_sdiff _ _)
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      exp_inclusion, exp_inclusion]
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, Z_def, Z_def, hexp, ← mul_assoc,
    ← map_mul,
    trace_inclusion_mul_inclusion_of_disjoint hXΛ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hXΛ),
    trace_inclusion_mul_inclusion_of_disjoint hXΛ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hXΛ),
    ← Z_def, mul_div_mul_right _ _ (Z_ne_zero hh hv (Λ \ X) β)]

private lemma norm_gibbsExp_sub_le_of_ball_subset [NeZero q] {R : ℕ} (hR : 1 ≤ R)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
    (β : ℝ) (hβ : 0 ≤ β) {M K : ℕ} {Λ₁ Λ : Finset (Lattice D)}
    (hBall : latticeBall (M + K) 0 ⊆ Λ₁) (hΛ₁Λ : Λ₁ ⊆ Λ)
    (A' : LocalAlg (latticeBall M 0) q) :
    let hY₁ : latticeBall M 0 ⊆ Λ₁ := (latticeBall_mono (Nat.le_add_right M K) 0).trans hBall
    ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (inclusion (hY₁.trans hΛ₁Λ) A') -
      gibbsExp R h v Λ₁ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ₁) β
        (inclusion hY₁ A')‖ ≤
      liC1 D q R * ‖A'‖ * Real.exp (liC2 D q R * (#(latticeBall M (0 : Lattice D)) : ℝ)) *
        Real.exp (-(K : ℝ) / liXi D q R) := by
  intro hY₁
  have hC1 : 0 < liC1 D q R := liC1_pos D q R
  have hXi : 0 < liXi D q R := liXi_pos D q R
  by_cases hne : (Λ \ Λ₁).Nonempty
  · have hLI := thm_LI_explicit D q R Λ Λ₁ hΛ₁Λ h v hh hfb β hβ
      (latticeBall M 0) hY₁ (isRConnected_latticeBall_of_pos hR 0) A'
    have hdist_ge : K ≤ setDist ((latticeBall M (0 : Lattice D)) : Set (Lattice D))
        ((Λ \ Λ₁ : Finset (Lattice D)) : Set (Lattice D)) := by
      obtain ⟨y, hy, u, hu, hdyu⟩ := exists_mem_l1Dist_eq_setDist
        (Finset.coe_nonempty.mpr (latticeBall_nonempty M 0)) (Finset.coe_nonempty.mpr hne)
      rw [← hdyu]
      have hyM : l1Dist 0 y ≤ M := mem_latticeBall.mp (Finset.mem_coe.mp hy)
      have huGt : M + K < l1Dist 0 u := by
        by_contra hle
        exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2
          (hBall (mem_latticeBall.mpr (Nat.not_lt.mp hle)))
      have htri : l1Dist 0 u ≤ l1Dist 0 y + l1Dist y u := l1Dist_triangle 0 y u
      omega
    have hexp_le :
        Real.exp (-(setDist ((latticeBall M (0 : Lattice D)) : Set (Lattice D))
            ((Λ \ Λ₁ : Finset (Lattice D)) : Set (Lattice D)) : ℝ) / liXi D q R) ≤
          Real.exp (-(K : ℝ) / liXi D q R) :=
      Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hdist_ge)) hXi.le)
    exact hLI.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  · obtain rfl : Λ₁ = Λ := Finset.Subset.antisymm hΛ₁Λ
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
    rw [sub_self, norm_zero]
    positivity

/-- **Cauchy property of finite-volume Gibbs expectations on local observables**: for every
`X : Finset (Lattice D)` and `A : LocalAlg X q`, the net `Λ ↦ ω_Λ^β(embedLocalSpin X A)` is
Cauchy along `Filter.atTop : Filter (Finset (Lattice D))`. -/
theorem cauchy_gibbsQuasiLocalState_embedLocalSpin [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
    (β : ℝ) (hβ : 0 ≤ β) (X : Finset (Lattice D)) (A : LocalAlg X q) :
    Cauchy (Filter.map
      (fun Λ ↦ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
        (embedLocalSpin X A))
      Filter.atTop) := by
  let hh' : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
  let hv : ∀ x, (v x).IsHermitian := hfb.isHermitian
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · refine Filter.Tendsto.cauchy_map (l := Filter.atTop)
      (a := gibbsExp 0 h v X (isHermitian_H hh' hv X) β A) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.mem_atTop X] with Λ hXΛ
    exact ((gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp 0 h hh' v hv hXΛ β A).trans
      (gibbsExp_zero_range_eq h hh' v hv hXΛ β A)).symm
  · rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    set M : ℕ := X.sup (l1Dist 0)
    have hXM : X ⊆ latticeBall M 0 := fun x hx ↦
      mem_latticeBall.mpr (Finset.le_sup (f := l1Dist 0) hx)
    set A' : LocalAlg (latticeBall M 0) q := inclusion hXM A
    set C₀ : ℝ := liC1 D q R * ‖A'‖ *
      Real.exp (liC2 D q R * (#(latticeBall M (0 : Lattice D)) : ℝ))
    have hXi : 0 < liXi D q R := liXi_pos D q R
    have hlin : Filter.Tendsto (fun K : ℕ ↦ -(K : ℝ) / liXi D q R) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun K : ℕ ↦ -(K : ℝ)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv] using h1.atBot_mul_const (inv_pos.mpr hXi)
    have htend0 : Filter.Tendsto (fun K : ℕ ↦ (2 * C₀) * Real.exp (-(K : ℝ) / liXi D q R))
        Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun K : ℕ ↦ Real.exp (-(K : ℝ) / liXi D q R))
          Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using h2.const_mul (2 * C₀)
    obtain ⟨K, hK⟩ := (htend0.eventually (gt_mem_nhds hε)).exists
    refine ⟨(fun Λ ↦ gibbsQuasiLocalState (toInteraction R h hh' v hv) Λ β
        (embedLocalSpin X A)) '' {Λ | latticeBall (M + K) 0 ⊆ Λ},
      Filter.image_mem_map (Filter.mem_atTop (latticeBall (M + K) 0)), ?_⟩
    rintro _ ⟨Λ₁, hΛ₁, rfl⟩ _ ⟨Λ₂, hΛ₂, rfl⟩
    set Λ : Finset (Lattice D) := Λ₁ ∪ Λ₂
    have hY₁ : latticeBall M 0 ⊆ Λ₁ := (latticeBall_mono (Nat.le_add_right M K) 0).trans hΛ₁
    have hY₂ : latticeBall M 0 ⊆ Λ₂ := (latticeBall_mono (Nat.le_add_right M K) 0).trans hΛ₂
    have heq₁ : gibbsQuasiLocalState (toInteraction R h hh' v hv) Λ₁ β (embedLocalSpin X A) =
        gibbsExp R h v Λ₁ (isHermitian_H hh' hv Λ₁) β (inclusion hY₁ A') := by
      rw [← CStarAlgebra.embedLocalSpin_inclusion hXM A,
        gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv hY₁ β A']
    have heq₂ : gibbsQuasiLocalState (toInteraction R h hh' v hv) Λ₂ β (embedLocalSpin X A) =
        gibbsExp R h v Λ₂ (isHermitian_H hh' hv Λ₂) β (inclusion hY₂ A') := by
      rw [← CStarAlgebra.embedLocalSpin_inclusion hXM A,
        gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv hY₂ β A']
    have hbd₁ := norm_gibbsExp_sub_le_of_ball_subset hR h v hh hfb β hβ hΛ₁
      (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) A'
    have hbd₂ := norm_gibbsExp_sub_le_of_ball_subset hR h v hh hfb β hβ hΛ₂
      (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) A'
    have hmid :
        gibbsExp R h v Λ (isHermitian_H hh' hv Λ) β
            (inclusion (hY₁.trans Finset.subset_union_left) A') =
          gibbsExp R h v Λ (isHermitian_H hh' hv Λ) β
            (inclusion (hY₂.trans Finset.subset_union_right) A') := rfl
    dsimp only
    rw [dist_eq_norm, heq₁, heq₂]
    set gΛ := gibbsExp R h v Λ (isHermitian_H hh' hv Λ) β
      (inclusion (hY₁.trans Finset.subset_union_left) A')
    set g₁ := gibbsExp R h v Λ₁ (isHermitian_H hh' hv Λ₁) β (inclusion hY₁ A')
    set g₂ := gibbsExp R h v Λ₂ (isHermitian_H hh' hv Λ₂) β (inclusion hY₂ A')
    calc ‖g₁ - g₂‖ = ‖(g₁ - gΛ) + (gΛ - g₂)‖ := by ring_nf
      _ ≤ ‖g₁ - gΛ‖ + ‖gΛ - g₂‖ := norm_add_le _ _
      _ = ‖gΛ - g₁‖ + ‖gΛ - g₂‖ := by rw [norm_sub_rev]
      _ ≤ C₀ * Real.exp (-(K : ℝ) / liXi D q R) + C₀ * Real.exp (-(K : ℝ) / liXi D q R) :=
          add_le_add hbd₁ (hmid ▸ hbd₂)
      _ = (2 * C₀) * Real.exp (-(K : ℝ) / liXi D q R) := by ring
      _ < ε := hK

end GibbsBridgeAndCauchy

/-! ### 3. Thermodynamic-Limit State and Weak-* Convergence (Corollary (ii)) -/

section LimitState

variable {D q : ℕ} [NeZero q] (R : ℕ)
  (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
  (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
  (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
  (β : ℝ)

private noncomputable def limitLocalFun (X : Finset (Lattice D)) (A : LocalAlg X q) : ℂ :=
  limUnder Filter.atTop fun Λ ↦
    gibbsQuasiLocalState (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
      (embedLocalSpin X A)

variable (hβ : 0 ≤ β)
include hβ

private lemma tendsto_limitLocalFun (X : Finset (Lattice D)) (A : LocalAlg X q) :
    Filter.Tendsto
      (fun Λ ↦ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
        (embedLocalSpin X A))
      Filter.atTop (nhds (limitLocalFun R h v hh hfb β X A)) :=
  tendsto_nhds_limUnder
    (CompleteSpace.complete (cauchy_gibbsQuasiLocalState_embedLocalSpin R h v hh hfb β hβ X A))

private noncomputable def limitLocalState (X : Finset (Lattice D)) : LocalAlg X q →P[ℂ] ℂ :=
  let φLin : LocalAlg X q →ₗ[ℂ] ℂ :=
    { toFun := limitLocalFun R h v hh hfb β X
      map_add' := fun A B ↦ tendsto_nhds_unique
        (tendsto_limitLocalFun R h v hh hfb β hβ X (A + B))
        (((tendsto_limitLocalFun R h v hh hfb β hβ X A).add
          (tendsto_limitLocalFun R h v hh hfb β hβ X B)).congr fun _ ↦ by simp only [map_add])
      map_smul' := fun c A ↦ tendsto_nhds_unique
        (tendsto_limitLocalFun R h v hh hfb β hβ X (c • A))
        (((tendsto_limitLocalFun R h v hh hfb β hβ X A).const_smul c).congr fun _ ↦ by
            simp only [map_smul]) }
  PositiveContinuousLinearMap.mk₀ (LinearMap.toContinuousLinearMap φLin) fun A hA ↦ by
    have htend := tendsto_limitLocalFun R h v hh hfb β hβ X A
    have hnonneg : ∀ Λ, (0 : ℂ) ≤ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
        (embedLocalSpin X A) := fun Λ ↦
      (gibbsQuasiLocalState _ Λ β).map_nonneg (CStarAlgebra.embedLocalSpin_nonneg_iff.mpr hA)
    exact Complex.le_def.mpr
      ⟨ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp htend)
          (.of_forall fun Λ ↦ (Complex.le_def.mp (hnonneg Λ)).1),
        (tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp htend)
          (tendsto_const_nhds.congr fun Λ ↦ (Complex.le_def.mp (hnonneg Λ)).2)).symm⟩

private lemma limitLocalState_one (X : Finset (Lattice D)) :
    limitLocalState R h v hh hfb β hβ X 1 = 1 :=
  tendsto_nhds_unique (tendsto_limitLocalFun R h v hh hfb β hβ X 1)
    (tendsto_const_nhds.congr fun _ ↦ by simp)

private lemma limitLocalState_compat {X Y : Finset (Lattice D)} (hXY : X ⊆ Y) (A : LocalAlg X q) :
    limitLocalState R h v hh hfb β hβ Y (inclusion hXY A) =
      limitLocalState R h v hh hfb β hβ X A := by
  change limitLocalFun R h v hh hfb β Y (inclusion hXY A) = limitLocalFun R h v hh hfb β X A
  simp only [limitLocalFun, CStarAlgebra.embedLocalSpin_inclusion]

/-- **Thermodynamic-limit Gibbs state `ω_{ℤ^D}^β`** (Corollary (ii), `arXiv:2508.15907v2`):
the unique state on `CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)` obtained by extending
the local limits `lim_{Λ ↗ ℤ^D} Tr[A ρ_Λ^β]` from `𝒜_loc` to the quasi-local $C^*$-algebra. -/
noncomputable def thermodynamicLimitState :
    QuasiLocalSpinAlgebra (Lattice D) (Fin q) →P[ℂ] ℂ :=
  CStarAlgebra.extendLocalState
    (limitLocalState R h v hh hfb β hβ)
    (limitLocalState_one R h v hh hfb β hβ)
    (limitLocalState_compat R h v hh hfb β hβ)

/-- Evaluation of `thermodynamicLimitState` on a localized observable `A ∈ LocalAlg X q`. -/
theorem thermodynamicLimitState_embedLocalSpin (X : Finset (Lattice D)) (A : LocalAlg X q) :
    thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A) =
      limUnder Filter.atTop (fun Λ ↦
        gibbsQuasiLocalState (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian)
          Λ β (embedLocalSpin X A)) :=
  CStarAlgebra.extendLocalState_embedLocalSpin _ _ _ X A

/-- The thermodynamic-limit state is normalized (`ω_{ℤ^D}^β(1) = 1`). -/
@[simp]
theorem thermodynamicLimitState_one : thermodynamicLimitState R h v hh hfb β hβ 1 = 1 :=
  CStarAlgebra.extendLocalState_one _ _ _

/-- The thermodynamic-limit state has operator norm `1`. -/
theorem norm_thermodynamicLimitState :
    ‖(thermodynamicLimitState R h v hh hfb β hβ :
      QuasiLocalSpinAlgebra (Lattice D) (Fin q) →L[ℂ] ℂ)‖ = 1 :=
  CStarAlgebra.norm_extendLocalState _ _ _

/-- Convergence of finite-volume Gibbs expectations to `thermodynamicLimitState` on strictly local
observables `A ∈ 𝒜_X ⊆ 𝒜_loc`. -/
theorem tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop (X : Finset (Lattice D))
    (A : LocalAlg X q) :
    Filter.Tendsto
      (fun Λ ↦ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
        (embedLocalSpin X A))
      Filter.atTop
      (nhds (thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A))) := by
  rw [thermodynamicLimitState_embedLocalSpin]
  exact tendsto_limitLocalFun R h v hh hfb β hβ X A

/-- **Weak-* convergence of finite-volume Gibbs states along `Filter.atTop`** (Corollary (ii)):
for every quasi-local observable `a ∈ 𝒜`, `ω_Λ^β(a) → ω_{ℤ^D}^β(a)` as `Λ ↗ ℤ^D`. -/
theorem tendsto_gibbsQuasiLocalState_atTop (a : QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :
    Filter.Tendsto
      (fun Λ ↦ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β a)
      Filter.atTop
      (nhds (thermodynamicLimitState R h v hh hfb β hβ a)) := by
  set Φ := toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian
  set ω₀ := thermodynamicLimitState R h v hh hfb β hβ
  have hlip : ∀ (φ : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →P[ℂ] ℂ),
      ‖(φ : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →L[ℂ] ℂ)‖ = 1 →
      ∀ x y, dist (φ x) (φ y) ≤ dist x y := fun φ hφ x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa [hφ] using (φ : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →L[ℂ] ℂ).le_opNorm (x - y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hab, hb⟩ := Metric.dense_iff.mp
    (CStarAlgebra.dense_iUnion_range_embedLocalSpin (L := Lattice D) (S := Fin q)) a
    (ε / 3) (by positivity)
  have hba : dist b a < ε / 3 := Metric.mem_ball.mp hab
  have hab' : dist a b < ε / 3 := by rwa [dist_comm]
  obtain ⟨X, B, rfl⟩ := Set.mem_iUnion.mp hb
  filter_upwards [Metric.tendsto_nhds.mp
    (tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ X B)
    (ε / 3) (by positivity)] with Λ hΛ
  have hd1 := (hlip (gibbsQuasiLocalState Φ Λ β)
    (CStarAlgebra.norm_gibbsQuasiLocalState Φ Λ β) a (embedLocalSpin X B)).trans_lt hab'
  have hd2 := (hlip ω₀ (norm_thermodynamicLimitState R h v hh hfb β hβ)
    (embedLocalSpin X B) a).trans_lt hba
  calc dist (gibbsQuasiLocalState Φ Λ β a) (ω₀ a)
      ≤ dist (gibbsQuasiLocalState Φ Λ β a) (gibbsQuasiLocalState Φ Λ β (embedLocalSpin X B)) +
        dist (gibbsQuasiLocalState Φ Λ β (embedLocalSpin X B)) (ω₀ (embedLocalSpin X B)) +
        dist (ω₀ (embedLocalSpin X B)) (ω₀ a) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Exhaustion independence** (Corollary (ii)): along any exhausting sequence
`Λ : ℕ → Finset (Lattice D)` with `Filter.Tendsto Λ Filter.atTop Filter.atTop`, the finite-volume
Gibbs states converge weak-* to the same `thermodynamicLimitState`. -/
theorem tendsto_gibbsQuasiLocalState_of_exhaustion {Λ : ℕ → Finset (Lattice D)}
    (hΛ : Filter.Tendsto Λ Filter.atTop Filter.atTop)
    (a : QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :
    Filter.Tendsto
      (fun n ↦ gibbsQuasiLocalState
        (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) (Λ n) β a)
      Filter.atTop
      (nhds (thermodynamicLimitState R h v hh hfb β hβ a)) :=
  (tendsto_gibbsQuasiLocalState_atTop R h v hh hfb β hβ a).comp hΛ

/-- Uniqueness of the thermodynamic-limit state: any positive continuous linear functional agreeing
with the local Gibbs limits on `𝒜_loc` equals `thermodynamicLimitState`. -/
theorem thermodynamicLimitState_unique
    (ω : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →P[ℂ] ℂ)
    (hω : ∀ (X : Finset (Lattice D)) (A : LocalAlg X q),
      Filter.Tendsto
        (fun Λ ↦ gibbsQuasiLocalState
          (toInteraction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian) Λ β
          (embedLocalSpin X A))
        Filter.atTop (nhds (ω (embedLocalSpin X A)))) :
    ω = thermodynamicLimitState R h v hh hfb β hβ := by
  have hclm : (ω : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →L[ℂ] ℂ) =
      (thermodynamicLimitState R h v hh hfb β hβ : _ →L[ℂ] ℂ) :=
    CStarAlgebra.quasiLocalSpin_clm_ext fun X A ↦
      tendsto_nhds_unique (hω X A)
        (tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ X A)
  ext a
  exact congrFun (congrArg DFunLike.coe hclm) a

end LimitState

/-! ### 4. Thermodynamic-Limit LI and DoC (Corollary (ii)–(iii)) -/

section LimitLIAndDoC

variable {D q : ℕ}

private lemma localAlg_empty_eq_smul_one (A : LocalAlg (D := D) ∅ q) :
    ∃ c : ℂ, A = c • (1 : LocalAlg (D := D) ∅ q) := by
  let σ₀ : (∅ : Finset (Lattice D)) → Fin q := fun x ↦ absurd x.2 (Finset.notMem_empty _)
  refine ⟨A σ₀ σ₀, ?_⟩
  ext σ τ
  obtain rfl : σ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  obtain rfl : τ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  simp

variable [NeZero q] (R : ℕ)
  (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
  (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
  (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
  (β : ℝ) (hβ : 0 ≤ β)

/-- **Thermodynamic-limit local indistinguishability** (Corollary (ii), `arXiv:2508.15907v2`):
for every finite volume `Λ' ⊂ ℤ^D`, every `R`-connected `Y ⊆ Λ'`, and every `B ∈ LocalAlg Y q`,
`|ω_{ℤ^D}^β(B) - Tr[B ρ_{Λ'}^β]| ≤ liC1 * ‖B‖ * exp(liC2 * |Y|) * exp(-d(Y, ℤ^D \ Λ') / liXi)`. -/
theorem thermodynamicLimitState_LI (Λ' Y : Finset (Lattice D)) (hY : Y ⊆ Λ')
    (hYconn : IsRConnected R Y) (B : LocalAlg Y q) :
    ‖thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin Y B) -
      gibbsExp R h v Λ' (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ') β
        (inclusion hY B)‖ ≤
      liC1 D q R * ‖B‖ * Real.exp (liC2 D q R * (#Y : ℝ)) *
        Real.exp (-(setDist (Y : Set (Lattice D))
          (Set.univ \ (Λ' : Set (Lattice D))) : ℝ) / liXi D q R) := by
  let hh' : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
  let hv : ∀ x, (v x).IsHermitian := hfb.isHermitian
  have hC1 : 0 < liC1 D q R := liC1_pos D q R
  by_cases hYne : Y.Nonempty
  · by_cases hcomp : (Set.univ \ (Λ' : Set (Lattice D))).Nonempty
    · obtain ⟨y₀, hy₀, u, hu, hdyu⟩ := exists_mem_l1Dist_eq_setDist
        (Finset.coe_nonempty.mpr hYne) hcomp
      refine le_of_tendsto
        (((tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ Y B).sub
          tendsto_const_nhds).norm) ?_
      filter_upwards [Filter.mem_atTop (insert u Λ')] with Λ hΛ
      have hΛ' : Λ' ⊆ Λ := (Finset.subset_insert u Λ').trans hΛ
      have huMem : u ∈ Λ \ Λ' := Finset.mem_sdiff.mpr ⟨hΛ (Finset.mem_insert_self u Λ'), hu.2⟩
      have hdist_eq :
          setDist (Y : Set (Lattice D)) ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) =
            setDist (Y : Set (Lattice D)) (Set.univ \ (Λ' : Set (Lattice D))) :=
        le_antisymm (by rw [← hdyu]; exact setDist_le_l1Dist hy₀ (Finset.mem_coe.mpr huMem))
          (setDist_mono_right ⟨u, Finset.mem_coe.mpr huMem⟩ fun z hz ↦
            ⟨Set.mem_univ z, (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).2⟩)
      rw [gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv (hY.trans hΛ') β B,
        ← hdist_eq]
      exact thm_LI_explicit D q R Λ Λ' hΛ' h v hh hfb β hβ Y hY hYconn B
    · have hall : ∀ x : Lattice D, x ∈ Λ' := fun x ↦ by
        by_contra hx; exact hcomp ⟨x, Set.mem_univ x, hx⟩
      have heq : thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin Y B) =
          gibbsExp R h v Λ' (isHermitian_H hh' hv Λ') β (inclusion hY B) :=
        tendsto_nhds_unique
          (tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ Y B)
          (tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨Λ', fun Λ hΛ ↦ by
            obtain rfl : Λ = Λ' := Finset.Subset.antisymm (fun x _ ↦ hall x) hΛ
            exact (gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv hY β B).symm⟩)
      rw [heq, sub_self, norm_zero]; positivity
  · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
    obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
    have h1 : thermodynamicLimitState R h v hh hfb β hβ
        (embedLocalSpin ∅ (c • (1 : LocalAlg ∅ q))) = c := by
      rw [map_smul, map_one, map_smul, thermodynamicLimitState_one, smul_eq_mul, mul_one]
    have h2 : gibbsExp R h v Λ' (isHermitian_H hh' hv Λ') β
        (inclusion hY (c • (1 : LocalAlg ∅ q))) = c := by
      rw [map_smul, map_one, gibbsExp_eq_trace_mul_div, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, ← Z_def, mul_div_cancel_right₀ c (Z_ne_zero hh' hv Λ' β)]
    rw [h1, h2, sub_self, norm_zero]; positivity

/-- **Thermodynamic-limit decay of correlations** (Corollary (iii), `arXiv:2508.15907v2`):
for all `R`-connected finite regions `X, Y ⊂ ℤ^D` and all `A ∈ LocalAlg X q`, `B ∈ LocalAlg Y q`,
`|ω_{ℤ^D}^β(A B) - ω_{ℤ^D}^β(A) ω_{ℤ^D}^β(B)| ≤
  docC1 * ‖A‖ * ‖B‖ * exp(docC2 * (|X| + |Y|)) * exp(-d(X, Y) / docXi)`. -/
theorem thermodynamicLimitState_DoC (X Y : Finset (Lattice D))
    (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ‖thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A * embedLocalSpin Y B) -
      thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin X A) *
        thermodynamicLimitState R h v hh hfb β hβ (embedLocalSpin Y B)‖ ≤
      docC1 D R * ‖A‖ * ‖B‖ * Real.exp (docC2 D R * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / docXi D R) := by
  let hh' : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
  let hv : ∀ x, (v x).IsHermitian := hfb.isHermitian
  refine le_of_tendsto
    (((tendsto_gibbsQuasiLocalState_atTop R h v hh hfb β hβ
        (embedLocalSpin X A * embedLocalSpin Y B)).sub
      ((tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ X A).mul
        (tendsto_gibbsQuasiLocalState_embedLocalSpin_atTop R h v hh hfb β hβ Y B))).norm) ?_
  filter_upwards [Filter.mem_atTop (X ∪ Y)] with Λ hΛ
  have hX : X ⊆ Λ := Finset.subset_union_left.trans hΛ
  have hY : Y ⊆ Λ := Finset.subset_union_right.trans hΛ
  have hmul : embedLocalSpin X A * embedLocalSpin Y B =
      embedLocalSpin Λ (inclusion hX A * inclusion hY B) := by
    rw [map_mul, CStarAlgebra.embedLocalSpin_inclusion, CStarAlgebra.embedLocalSpin_inclusion]
  rw [hmul, gibbsQuasiLocalState_embedLocalSpin_self_eq_gibbsExp R h hh' v hv Λ β,
    gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv hX β A,
    gibbsQuasiLocalState_embedLocalSpin_eq_gibbsExp R h hh' v hv hY β B]
  have hfb_doc : IsRelFormBounded R h v (docA D q R) := by rwa [docA_eq_liA]
  exact thm_DoC_explicit D q R Λ h v hh hfb_doc β hβ X Y hX hY hXconn hYconn A B

end LimitLIAndDoC

/-! ### 5. KMS Property and Combined Thermodynamic-Limit Corollary (Corollary (i)–(iv)) -/

section KMSAndCorollary

section FixedParams

variable {D q : ℕ} [NeZero q] (R : ℕ)
  (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
  (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
  (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v (liA D q R))
  {C_int : ℝ} (hCint : 0 < C_int)
  (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
  (β : ℝ) (hβ : 0 ≤ β)

/-- **KMS property of the thermodynamic-limit Gibbs state** (Corollary (iv),
`arXiv:2508.15907v2`): `thermodynamicLimitState` is a `(τ^{ℤ^D}, β)`-KMS state for the
thermodynamic-limit $C^*$-dynamics `infiniteVolumeAction`. -/
theorem isKMSState_thermodynamicLimitState :
    (infiniteVolumeAction R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian
      hCint hnorm_h hnorm_v).IsKMSState β (thermodynamicLimitState R h v hh hfb β hβ) := by
  let hh' : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
  let hv : ∀ x, (v x).IsHermitian := hfb.isHermitian
  exact CStarAlgebra.isKMSState_of_tendsto_action_of_unital
    (l := Filter.atTop)
    (α := fun n : ℕ ↦ finiteVolumeAction R h hh' v hv (latticeBall n 0))
    (β := fun _ : ℕ ↦ β)
    (ω := fun n : ℕ ↦ gibbsQuasiLocalState (toInteraction R h hh' v hv) (latticeBall n 0) β)
    (tendsto_finiteVolumeAction_of_exhaustion R h hh' v hv hCint hnorm_h hnorm_v
      tendsto_latticeBall_zero_atTop)
    tendsto_const_nhds
    (.of_forall fun n ↦ by
      rw [finiteVolumeAction_def]
      exact CStarAlgebra.isKMSState_gibbsQuasiLocalState (toInteraction R h hh' v hv)
        (latticeBall n 0) β)
    (tendsto_gibbsQuasiLocalState_of_exhaustion R h v hh hfb β hβ
      tendsto_latticeBall_zero_atTop)

/-- Explicit-constant form of the **Thermodynamic-Limit Corollary** (`arXiv:2508.15907v2`,
Section 2.2, items (i)–(iv)), bundling strong convergence of `τ_t^Λ` to `infiniteVolumeAction`,
weak-* convergence of finite-volume Gibbs states to `thermodynamicLimitState`, thermodynamic-limit
LI with `(liC1, liC2, liXi)`, thermodynamic-limit DoC with `(docC1, docC2, docXi)`, and the
`(τ^{ℤ^D}, β)`-KMS property. -/
theorem cor_thermodynamic_limit_explicit :
    let hh' : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
    let hv : ∀ x, (v x).IsHermitian := hfb.isHermitian
    let τ := infiniteVolumeAction R h hh' v hv hCint hnorm_h hnorm_v
    let ω := thermodynamicLimitState R h v hh hfb β hβ
    (∀ (t : ℝ) (a : QuasiLocalSpinAlgebra (Lattice D) (Fin q)),
      Filter.Tendsto (fun Λ ↦ finiteVolumeAction R h hh' v hv Λ (.ofAdd t) a)
        Filter.atTop (nhds (τ (.ofAdd t) a))) ∧
    ω 1 = 1 ∧
    (∀ a : QuasiLocalSpinAlgebra (Lattice D) (Fin q),
      Filter.Tendsto (fun Λ ↦ gibbsQuasiLocalState (toInteraction R h hh' v hv) Λ β a)
        Filter.atTop (nhds (ω a))) ∧
    (∀ (Λ' Y : Finset (Lattice D)) (hY : Y ⊆ Λ'), IsRConnected R Y →
      ∀ B : LocalAlg Y q,
        ‖ω (embedLocalSpin Y B) -
          gibbsExp R h v Λ' (isHermitian_H hh' hv Λ') β (inclusion hY B)‖ ≤
          liC1 D q R * ‖B‖ * Real.exp (liC2 D q R * (#Y : ℝ)) *
            Real.exp (-(setDist (Y : Set (Lattice D))
              (Set.univ \ (Λ' : Set (Lattice D))) : ℝ) / liXi D q R)) ∧
    (∀ (X Y : Finset (Lattice D)), IsRConnected R X → IsRConnected R Y →
      ∀ (A : LocalAlg X q) (B : LocalAlg Y q),
        ‖ω (embedLocalSpin X A * embedLocalSpin Y B) -
          ω (embedLocalSpin X A) * ω (embedLocalSpin Y B)‖ ≤
          docC1 D R * ‖A‖ * ‖B‖ * Real.exp (docC2 D R * ((#X + #Y : ℕ) : ℝ)) *
            Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / docXi D R)) ∧
    τ.IsKMSState β ω :=
  ⟨tendsto_finiteVolumeAction_atTop R h (fun x ↦ (hh x).isHermitian) v hfb.isHermitian
      hCint hnorm_h hnorm_v,
    thermodynamicLimitState_one R h v hh hfb β hβ,
    tendsto_gibbsQuasiLocalState_atTop R h v hh hfb β hβ,
    fun Λ' Y hY hYconn B ↦ thermodynamicLimitState_LI R h v hh hfb β hβ Λ' Y hY hYconn B,
    fun X Y hXconn hYconn A B ↦ thermodynamicLimitState_DoC R h v hh hfb β hβ X Y hXconn hYconn A B,
    isKMSState_thermodynamicLimitState R h v hh hfb hCint hnorm_h hnorm_v β hβ⟩

end FixedParams

/-- **Corollary (DoC and LI in the thermodynamic limit)** (`arXiv:2508.15907v2`, Section 2.2,
items (i)–(iv)): under the conditions of `thm:DoC` and `thm:LI`, the finite-volume dynamics
`τ_t^Λ` and finite-volume Gibbs states `ρ_Λ^β` converge along `Λ ↗ ℤ^D` (and hence along every
exhausting sequence independently of the exhaustion) to a strongly continuous one-parameter
automorphism group `τ^{ℤ^D}` and a normalized state `ω_{ℤ^D}^β` on the quasi-local $C^*$-algebra
satisfying LI, DoC, and the `(τ^{ℤ^D}, β)`-KMS condition. -/
theorem cor_thermodynamic_limit (D q R : ℕ) [NeZero q] :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      ∃ C₁_DoC > (0 : ℝ), ∃ C₂_DoC > (0 : ℝ), ∃ ξ_DoC > (0 : ℝ),
      ∃ C₁_LI > (0 : ℝ), ∃ C₂_LI > (0 : ℝ), ∃ ξ_LI > (0 : ℝ),
        ∀ (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
          (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
          (hh : ∀ x, IsGappedOnSite (h x)) (hfb : IsRelFormBounded R h v a)
          {C_int : ℝ}, 0 < C_int →
          (∀ x, ‖h x‖ ≤ C_int) → (∀ x, ‖v x‖ ≤ C_int) →
          ∃ τ : TauCeti.CStarAction (Multiplicative ℝ) (QuasiLocalSpinAlgebra (Lattice D) (Fin q)),
            (∀ (t : ℝ) (x : QuasiLocalSpinAlgebra (Lattice D) (Fin q)),
              Filter.Tendsto
                (fun Λ ↦ finiteVolumeAction R h (fun z ↦ (hh z).isHermitian) v
                  hfb.isHermitian Λ (.ofAdd t) x)
                Filter.atTop (nhds (τ (.ofAdd t) x))) ∧
            ∀ (β : ℝ), 0 ≤ β →
              ∃ ω : QuasiLocalSpinAlgebra (Lattice D) (Fin q) →P[ℂ] ℂ,
                ω 1 = 1 ∧
                (∀ x : QuasiLocalSpinAlgebra (Lattice D) (Fin q),
                  Filter.Tendsto
                    (fun Λ ↦ gibbsQuasiLocalState
                      (toInteraction R h (fun z ↦ (hh z).isHermitian) v hfb.isHermitian)
                      Λ β x)
                    Filter.atTop (nhds (ω x))) ∧
                (∀ (Λ' Y : Finset (Lattice D)) (hY : Y ⊆ Λ'), IsRConnected R Y →
                  ∀ B : LocalAlg Y q,
                    ‖ω (embedLocalSpin Y B) -
                      gibbsExp R h v Λ'
                        (isHermitian_H (fun z ↦ (hh z).isHermitian) hfb.isHermitian Λ') β
                        (inclusion hY B)‖ ≤
                      C₁_LI * ‖B‖ * Real.exp (C₂_LI * (#Y : ℝ)) *
                        Real.exp (-(setDist (Y : Set (Lattice D))
                          (Set.univ \ (Λ' : Set (Lattice D))) : ℝ) / ξ_LI)) ∧
                (∀ (X Y : Finset (Lattice D)), IsRConnected R X → IsRConnected R Y →
                  ∀ (A : LocalAlg X q) (B : LocalAlg Y q),
                    ‖ω (embedLocalSpin X A * embedLocalSpin Y B) -
                      ω (embedLocalSpin X A) * ω (embedLocalSpin Y B)‖ ≤
                      C₁_DoC * ‖A‖ * ‖B‖ * Real.exp (C₂_DoC * ((#X + #Y : ℕ) : ℝ)) *
                        Real.exp (-(setDist (X : Set (Lattice D))
                          (Y : Set (Lattice D)) : ℝ) / ξ_DoC)) ∧
                τ.IsKMSState β ω := by
  refine ⟨docA D q R, docA_mem_Ioo D q R,
    docC1 D R, docC1_pos D R, docC2 D R, docC2_pos D R, docXi D R, docXi_pos D R,
    liC1 D q R, liC1_pos D q R, liC2 D q R, liC2_pos D q R, liXi D q R, liXi_pos D q R, ?_⟩
  intro h v hh hfb C_int hCint hnorm_h hnorm_v
  have hfb' : IsRelFormBounded R h v (liA D q R) := by rwa [← docA_eq_liA]
  refine ⟨infiniteVolumeAction R h (fun z ↦ (hh z).isHermitian) v hfb.isHermitian
      hCint hnorm_h hnorm_v,
    tendsto_finiteVolumeAction_atTop R h (fun z ↦ (hh z).isHermitian) v hfb.isHermitian
      hCint hnorm_h hnorm_v,
    fun β hβ ↦ ⟨thermodynamicLimitState R h v hh hfb' β hβ, ?_⟩⟩
  have hcor := cor_thermodynamic_limit_explicit R h v hh hfb' hCint hnorm_h hnorm_v β hβ
  exact ⟨hcor.2.1, hcor.2.2.1, hcor.2.2.2.1, hcor.2.2.2.2.1, hcor.2.2.2.2.2⟩

end KMSAndCorollary

end Papers.arxiv_2508_15907

end
