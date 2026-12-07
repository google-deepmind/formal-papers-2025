module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María Fernanda Natale,
   José Abel Semitiel, Domingo Alberto Tarzia, "Relationship among solutions for three-phase
   change problems with Robin, Dirichlet, and Neumann boundary conditions", arXiv:2502.05545,
   https://arxiv.org/abs/2502.05545. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05545.Defs

/-!
# Transcendental Roots and Explicit Similarity Profiles for Three-Phase Stefan Problems

This module constructs the transcendental root maps and explicit candidate similarity solutions for
the one-dimensional three-phase melting Stefan problem under convective (Robin), Dirichlet, and
Neumann boundary conditions at $x = 0$.

## Main declarations

- `Papers.arxiv_2502_05545.xi2Of`: interface parameter map
  $z \mapsto \sqrt{\alpha_2/\alpha_1}\,\mathrm{erf}^{-1}(H(z))$.
- `Papers.arxiv_2502_05545.Tfun`, `Papers.arxiv_2502_05545.Ufun`,
  `Papers.arxiv_2502_05545.Vfun`, `Papers.arxiv_2502_05545.Vcomp`,
  `Papers.arxiv_2502_05545.Pfun`, `Papers.arxiv_2502_05545.Pcomp`: auxiliary strictly
  decreasing functions governing the convective, Dirichlet, and Neumann similarity equations.
- `Papers.arxiv_2502_05545.xi1Conv`, `Papers.arxiv_2502_05545.xi2Conv`,
  `Papers.arxiv_2502_05545.mu1Dir`, `Papers.arxiv_2502_05545.mu2Dir`,
  `Papers.arxiv_2502_05545.lam1Neu`, `Papers.arxiv_2502_05545.lam2Neu`: unique positive
  similarity roots exceeding $z_0$ and corresponding inner interface parameters.
- `Papers.arxiv_2502_05545.freeBoundary`, `Papers.arxiv_2502_05545.phase3SimTemp`,
  `Papers.arxiv_2502_05545.phase2SimTemp`, `Papers.arxiv_2502_05545.phase1SimTemp`:
  parameterized free boundaries and phase similarity temperature profiles.
- `Papers.arxiv_2502_05545.convectiveV3`, `Papers.arxiv_2502_05545.convectiveV2`,
  `Papers.arxiv_2502_05545.convectiveV1`, `Papers.arxiv_2502_05545.convectiveW2`,
  `Papers.arxiv_2502_05545.convectiveW1`: explicit convective (P1) temperature fields and
  free boundaries.
- `Papers.arxiv_2502_05545.dirichletU3`, `Papers.arxiv_2502_05545.dirichletU2`,
  `Papers.arxiv_2502_05545.dirichletU1`, `Papers.arxiv_2502_05545.dirichletR2`,
  `Papers.arxiv_2502_05545.dirichletR1`: explicit Dirichlet (P2) temperature fields and
  free boundaries.
- `Papers.arxiv_2502_05545.neumannTheta3`, `Papers.arxiv_2502_05545.neumannTheta2`,
  `Papers.arxiv_2502_05545.neumannTheta1`, `Papers.arxiv_2502_05545.neumannS2`,
  `Papers.arxiv_2502_05545.neumannS1`: explicit Neumann (P3) temperature fields and
  free boundaries.

## Source correspondence

`BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`), Section 2:
- Eqs. (2.19)–(2.23), (2.31)–(2.35): `xi2Of`, `Tfun`, `Ufun`, `xi1Conv`, `xi2Conv`,
  `convectiveV3`–`W1`.
- Eqs. (2.41)–(2.48): `Vfun`, `Vcomp`, `mu1Dir`, `mu2Dir`, `dirichletU3`–`R1`.
- Eqs. (2.50)–(2.57): `Pfun`, `Pcomp`, `lam1Neu`, `lam2Neu`, `neumannTheta3`–`S1`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, Eq. (2.31) prints $\sqrt{\alpha_1/\alpha_2}$
rather than $\sqrt{\alpha_2/\alpha_1}$, and Eq. (2.56) states domain $z \ge 0$ rather than
$z > z_0$. Formalized definitions use the mathematically sound factor $\sqrt{\alpha_2/\alpha_1}$
and domain $z > z_0$.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

/-! ### Interface map $\xi_2(z)$ and shared algebraic identities -/

/-- Interface parameter map $\xi_2(z) = \sqrt{\alpha_2 / \alpha_1}\,\mathrm{erf}^{-1}(H(z))$
(corrected factor $\sqrt{\alpha_2/\alpha_1}$ from Eq. (2.31); also Eqs. (2.46) and (2.55)). -/
def xi2Of (p : StefanParams) (z : ℝ) : ℝ :=
  Real.sqrt (p.alpha2 / p.alpha1) * Real.erfInv (Hfun p z)

theorem xi2Of_def (p : StefanParams) (z : ℝ) :
    xi2Of p z = Real.sqrt (p.alpha2 / p.alpha1) * Real.erfInv (Hfun p z) := by rfl

theorem xi2Of_z0 {p : StefanParams} (hp : IsThreePhaseParams p) : xi2Of p (z0 p) = 0 := by
  simp [xi2Of_def, Hfun_z0 hp]

theorem xi2Of_pos {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : z0 p < z) :
    0 < xi2Of p z := by
  rw [xi2Of_def]
  refine mul_pos (Real.sqrt_pos.mpr (div_pos hp.alpha2_pos hp.alpha1_pos)) ?_
  rw [Real.erfInv_pos_iff]
  have hz0 : 0 ≤ z := (z0_pos hp).le.trans hz.le
  exact ⟨(Hfun_pos_iff hp hz0).mpr hz, Hfun_lt_one hp hz0⟩

theorem xi2Of_nonneg {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : z0 p ≤ z) :
    0 ≤ xi2Of p z := by
  rcases eq_or_lt_of_le hz with rfl | hgt
  · simp [xi2Of_z0 hp]
  · exact (xi2Of_pos hp hgt).le

theorem erf_xi2Of {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : z0 p ≤ z) :
    erf (xi2Of p z * Real.sqrt (p.alpha1 / p.alpha2)) = Hfun p z := by
  rcases eq_or_lt_of_le hz with rfl | hgt
  · simp [xi2Of_z0 hp, Hfun_z0 hp]
  · have hmem : Hfun p z ∈ Ioo (-1) 1 := Hfun_mem_Ioo_of_gt_z0 hp hgt
    have hmul : xi2Of p z * Real.sqrt (p.alpha1 / p.alpha2) = Real.erfInv (Hfun p z) := by
      rw [xi2Of_def]
      have hrt : Real.sqrt (p.alpha2 / p.alpha1) * Real.sqrt (p.alpha1 / p.alpha2) = 1 := by
        rw [← Real.sqrt_mul (div_pos hp.alpha2_pos hp.alpha1_pos).le]
        rw [div_mul_div_cancel₀ hp.alpha1_pos.ne', div_self hp.alpha2_pos.ne', Real.sqrt_one]
      calc Real.sqrt (p.alpha2 / p.alpha1) * Real.erfInv (Hfun p z) *
            Real.sqrt (p.alpha1 / p.alpha2)
          = (Real.sqrt (p.alpha2 / p.alpha1) * Real.sqrt (p.alpha1 / p.alpha2)) *
              Real.erfInv (Hfun p z) := by ring
        _ = Real.erfInv (Hfun p z) := by rw [hrt, one_mul]
    rw [hmul, Real.erf_erfInv hmem]

theorem xi2Of_lt_self {p : StefanParams} (hp : IsThreePhaseParams p) {z : ℝ} (hz : z0 p < z) :
    xi2Of p z < z := by
  have hz0 : 0 ≤ z := (z0_pos hp).le.trans hz.le
  have hr : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  suffices h : xi2Of p z * Real.sqrt (p.alpha1 / p.alpha2) <
      z * Real.sqrt (p.alpha1 / p.alpha2) from
    lt_of_mul_lt_mul_right h hr.le
  rw [← strictMono_erf.lt_iff_lt, erf_xi2Of hp hz.le, Hfun_def]
  have hc : 0 < (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
      (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha2)) / phi p z) := by
    have hs2 := hp.ste2_pos; have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
      (mul_pos hp.k1_pos hp.c2_pos))
    have hphi := phi_pos_of_nonneg hp hz0
    positivity
  linarith

theorem strictMonoOn_xi2Of {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMonoOn (xi2Of p) (Ici (z0 p)) := by
  intro a ha b hb hab
  rw [xi2Of_def, xi2Of_def]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (div_pos hp.alpha2_pos hp.alpha1_pos))
  have ha0 : 0 ≤ a := (z0_pos hp).le.trans ha
  have hb0 : 0 ≤ b := (z0_pos hp).le.trans hb
  have hHa : Hfun p a ∈ Ioo (-1) 1 := by
    have hle : 0 ≤ Hfun p a := by
      rw [← Hfun_z0 hp]
      exact (strictMonoOn_Hfun hp).monotoneOn (z0_pos hp).le ha0 ha
    exact ⟨by linarith, Hfun_lt_one hp ha0⟩
  have hHb : Hfun p b ∈ Ioo (-1) 1 := by
    have hle : 0 ≤ Hfun p b := by
      rw [← Hfun_z0 hp]
      exact (strictMonoOn_Hfun hp).monotoneOn (z0_pos hp).le hb0 hb
    exact ⟨by linarith, Hfun_lt_one hp hb0⟩
  exact Real.strictMonoOn_erfInv hHa hHb (strictMonoOn_Hfun hp ha0 hb0 hab)

theorem continuousOn_xi2Of {p : StefanParams} (hp : IsThreePhaseParams p) :
    ContinuousOn (xi2Of p) (Ici (z0 p)) := by
  rw [show xi2Of p = fun z ↦ Real.sqrt (p.alpha2 / p.alpha1) * Real.erfInv (Hfun p z) from rfl]
  refine continuousOn_const.mul (Real.continuousOn_erfInv.comp
    ((continuousOn_Hfun hp).mono fun z hz ↦ (z0_pos hp).le.trans hz) fun z hz ↦ ?_)
  have hz0 : 0 ≤ z := (z0_pos hp).le.trans hz
  have hle : 0 ≤ Hfun p z := by
    rw [← Hfun_z0 hp]
    exact (strictMonoOn_Hfun hp).monotoneOn (z0_pos hp).le hz0 hz
  exact ⟨by linarith, Hfun_lt_one hp hz0⟩

theorem tendsto_xi2Of_nhdsGT_z0 {p : StefanParams} (hp : IsThreePhaseParams p) :
    Tendsto (xi2Of p) (𝓝[>] (z0 p)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousWithinAt (xi2Of p) (Ici (z0 p)) (z0 p) :=
      (continuousOn_xi2Of hp) (z0 p) le_rfl
    have h0 : Tendsto (xi2Of p) (𝓝[Ici (z0 p)] (z0 p)) (𝓝 0) := by
      simpa [xi2Of_z0 hp] using hc.tendsto
    exact h0.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact xi2Of_pos hp hz

theorem tendsto_xi2Of_atTop {p : StefanParams} (hp : IsThreePhaseParams p) :
    Tendsto (xi2Of p) atTop atTop := by
  have hH : Tendsto (Hfun p) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_Hfun_atTop hp, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact Hfun_lt_one hp hz
  have herf : Tendsto (fun z ↦ Real.erfInv (Hfun p z)) atTop atTop :=
    Real.tendsto_erfInv_nhdsLT_one.comp hH
  exact (herf.const_mul_atTop (Real.sqrt_pos.mpr (div_pos hp.alpha2_pos hp.alpha1_pos))).congr
    fun z ↦ (xi2Of_def p z).symm

/-! ### Auxiliary strictly decreasing functions $T, U, V, P$ -/

/-- Auxiliary function $T(z)$ for the convective boundary problem (Eq. (2.35)). -/
def Tfun (p : StefanParams) (h₀ Ainf z : ℝ) : ℝ :=
  (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
    Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
    (Real.exp (-z ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
      (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) + erf (z * Real.sqrt (p.alpha1 / p.alpha3)))) -
    z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2))

theorem Tfun_def (p : StefanParams) (h₀ Ainf z : ℝ) :
    Tfun p h₀ Ainf z =
      (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
        Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
        (Real.exp (-z ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
          (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
            erf (z * Real.sqrt (p.alpha1 / p.alpha3)))) -
        z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by rfl

/-- Auxiliary function $U(z) = T(\xi_2(z))$ for Eqs. (2.32) and (2.34). -/
def Ufun (p : StefanParams) (h₀ Ainf z : ℝ) : ℝ :=
  Tfun p h₀ Ainf (xi2Of p z)

theorem Ufun_def (p : StefanParams) (h₀ Ainf z : ℝ) :
    Ufun p h₀ Ainf z = Tfun p h₀ Ainf (xi2Of p z) := by rfl

/-- Auxiliary function $V(z)$ for the Dirichlet boundary problem (Eq. (2.48)). -/
def Vfun (p : StefanParams) (A z : ℝ) : ℝ :=
  (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
    (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
      erf (z * Real.sqrt (p.alpha1 / p.alpha3))) -
    z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2))

theorem Vfun_def (p : StefanParams) (A z : ℝ) :
    Vfun p A z =
      (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
        (Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
          erf (z * Real.sqrt (p.alpha1 / p.alpha3))) -
        z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by rfl

/-- Composition $V(\xi_2(z))$ appearing on the right-hand side of Eq. (2.47). -/
def Vcomp (p : StefanParams) (A z : ℝ) : ℝ :=
  Vfun p A (xi2Of p z)

theorem Vcomp_def (p : StefanParams) (A z : ℝ) :
    Vcomp p A z = Vfun p A (xi2Of p z) := by rfl

/-- Auxiliary function $P(z)$ for the Neumann boundary problem (Eq. (2.57)). -/
def Pfun (p : StefanParams) (q₀ z : ℝ) : ℝ :=
  Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
    (-z + q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
      Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3)))

theorem Pfun_def (p : StefanParams) (q₀ z : ℝ) :
    Pfun p q₀ z =
      Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
        (-z + q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
          Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3))) := by rfl

/-- Composition $P(\xi_2(z))$ appearing on the right-hand side of Eq. (2.56). -/
def Pcomp (p : StefanParams) (q₀ z : ℝ) : ℝ :=
  Pfun p q₀ (xi2Of p z)

theorem Pcomp_def (p : StefanParams) (q₀ z : ℝ) :
    Pcomp p q₀ z = Pfun p q₀ (xi2Of p z) := by rfl

private theorem strictMonoOn_id_mul_exp {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun z : ℝ ↦ z * Real.exp (z ^ 2 * r)) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp : Real.exp (a ^ 2 * r) < Real.exp (b ^ 2 * r) := by
    rw [Real.exp_lt_exp]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith [ha0, show 0 ≤ b from hb]
    exact mul_lt_mul_of_pos_right hsq hr
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · dsimp only
    rw [zero_mul]
    exact mul_pos hab (Real.exp_pos _)
  · calc a * Real.exp (a ^ 2 * r)
        < b * Real.exp (a ^ 2 * r) := mul_lt_mul_of_pos_right hab (Real.exp_pos _)
      _ < b * Real.exp (b ^ 2 * r) := mul_lt_mul_of_pos_left hexp (hapos.trans hab)

private theorem tendsto_id_mul_exp_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ z * Real.exp (z ^ 2 * r)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_) tendsto_id
  have hexp : 1 ≤ Real.exp (z ^ 2 * r) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg (sq_nonneg z) hr.le
  simpa using le_mul_of_one_le_right hz hexp

private theorem exp_neg_sq_antitoneOn {s : ℝ} (hs : 0 ≤ s) :
    AntitoneOn (fun z : ℝ ↦ Real.exp (-z ^ 2 * s)) (Ici 0) := by
  intro a ha b hb hab
  rw [Real.exp_le_exp]
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [show 0 ≤ a from ha, show 0 ≤ b from hb]
  nlinarith

private theorem tendsto_const_sub_id_mul_exp_atTop (K : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ K - z * Real.exp (z ^ 2 * r)) atTop atBot := by
  have hneg := tendsto_neg_atTop_atBot.comp (tendsto_id_mul_exp_atTop hr)
  simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

theorem strictAntiOn_Tfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hh : 0 < h₀) (hA : p.B < Ainf) :
    StrictAntiOn (Tfun p h₀ Ainf) (Ici 0) := by
  intro a ha b hb hab
  rw [Tfun_def, Tfun_def]
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hd : 0 ≤ 1 / p.alpha3 - 1 / p.alpha2 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp.alpha3_pos hp.alpha3_le_alpha2)
  have hs : 0 ≤ p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2) := mul_nonneg hp.alpha1_pos.le hd
  have hexp_le : Real.exp (-b ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) ≤
      Real.exp (-a ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) := by
    simpa [mul_assoc] using exp_neg_sq_antitoneOn hs ha hb hab.le
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  have hda : 0 < c0 + erf (a * Real.sqrt (p.alpha1 / p.alpha3)) :=
    add_pos_of_pos_of_nonneg hc0 (erf_nonneg (mul_nonneg ha0 (Real.sqrt_nonneg _)))
  have hdb : 0 < c0 + erf (b * Real.sqrt (p.alpha1 / p.alpha3)) :=
    add_pos_of_pos_of_nonneg hc0 (erf_nonneg (mul_nonneg hb0 (Real.sqrt_nonneg _)))
  have hd_lt : c0 + erf (a * Real.sqrt (p.alpha1 / p.alpha3)) <
      c0 + erf (b * Real.sqrt (p.alpha1 / p.alpha3)) := by
    refine add_lt_add_right ?_ c0
    exact strictMono_erf (mul_lt_mul_of_pos_right hab
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hquot : Real.exp (-b ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
        (c0 + erf (b * Real.sqrt (p.alpha1 / p.alpha3))) <
      Real.exp (-a ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
        (c0 + erf (a * Real.sqrt (p.alpha1 / p.alpha3))) := by
    rw [div_lt_div_iff₀ hdb hda]
    calc Real.exp (-b ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) *
          (c0 + erf (a * Real.sqrt (p.alpha1 / p.alpha3)))
        ≤ Real.exp (-a ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) *
          (c0 + erf (a * Real.sqrt (p.alpha1 / p.alpha3))) :=
          mul_le_mul_of_nonneg_right hexp_le hda.le
      _ < Real.exp (-a ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) *
          (c0 + erf (b * Real.sqrt (p.alpha1 / p.alpha3))) :=
          mul_lt_mul_of_pos_left hd_lt (Real.exp_pos _)
  have hcoeff : 0 < (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
      Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) := by
    have hs2 := hp.ste2_pos; have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hc2 := hp.c2_pos; have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
    have hBC : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.k3_pos hp.c1_pos) hp.c3_pos)
      hp.k1_pos)
    positivity
  have htail := strictMonoOn_id_mul_exp (div_pos hp.alpha1_pos hp.alpha2_pos) ha hb hab
  linarith [mul_lt_mul_of_pos_left hquot hcoeff]

theorem continuousOn_Tfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ : ℝ} (hh : 0 < h₀) (Ainf : ℝ) :
    ContinuousOn (Tfun p h₀ Ainf) (Ici 0) := by
  intro z hz
  have hz0 : 0 ≤ z := hz
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  have hden_ne : c0 + erf (z * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hc0 (erf_nonneg (mul_nonneg hz0 (Real.sqrt_nonneg _)))).ne'
  have hnum : ContinuousWithinAt
      (fun u ↦ Real.exp (-u ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2))) (Ici 0) z :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-u ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2))).continuousWithinAt
  have hden : ContinuousWithinAt
      (fun u ↦ c0 + erf (u * Real.sqrt (p.alpha1 / p.alpha3))) (Ici 0) z :=
    continuousWithinAt_const.add
      (continuous_erf.comp (continuous_id.mul continuous_const)).continuousWithinAt
  have htail : ContinuousWithinAt
      (fun u ↦ u * Real.exp (u ^ 2 * (p.alpha1 / p.alpha2))) (Ici 0) z :=
    (by fun_prop : Continuous fun u : ℝ ↦
      u * Real.exp (u ^ 2 * (p.alpha1 / p.alpha2))).continuousWithinAt
  exact (continuousWithinAt_const.mul (hnum.div hden hden_ne)).sub htail

theorem tendsto_Tfun_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hh : 0 < h₀) (hA : p.B < Ainf) :
    Tendsto (Tfun p h₀ Ainf) atTop atBot := by
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  set C := (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
    Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1)
  have hC : 0 ≤ C := by
    have hs2 := hp.ste2_pos; have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hc2 := hp.c2_pos; have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
    have hBC : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.k3_pos hp.c1_pos) hp.c3_pos)
      hp.k1_pos)
    positivity
  have hle : ∀ᶠ z in atTop,
      Tfun p h₀ Ainf z ≤ C / c0 - z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [Tfun_def]
    have hd : 0 ≤ 1 / p.alpha3 - 1 / p.alpha2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hp.alpha3_pos hp.alpha3_le_alpha2)
    have hexp : Real.exp (-z ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ z ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2) :=
        mul_nonneg (mul_nonneg (sq_nonneg z) hp.alpha1_pos.le) hd
      nlinarith
    have hden : c0 ≤ c0 + erf (z * Real.sqrt (p.alpha1 / p.alpha3)) :=
      le_add_of_nonneg_right (erf_nonneg (mul_nonneg hz (Real.sqrt_nonneg _)))
    have hq : Real.exp (-z ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
        (c0 + erf (z * Real.sqrt (p.alpha1 / p.alpha3))) ≤ 1 / c0 :=
      div_le_div₀ zero_le_one hexp hc0 hden
    have hmul := mul_le_mul_of_nonneg_left hq hC
    linarith [show C * (1 / c0) = C / c0 by ring]
  exact tendsto_atBot_mono' atTop hle
    (tendsto_const_sub_id_mul_exp_atTop (C / c0) (div_pos hp.alpha1_pos hp.alpha2_pos))

theorem Tfun_zero_eq {p : StefanParams} (hp : IsThreePhaseParams p) (h₀ Ainf : ℝ) :
    Tfun p h₀ Ainf 0 =
      (Ainf - p.B) * h₀ / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) := by
  rw [Tfun_def, zero_pow two_ne_zero, neg_zero, zero_mul, zero_mul, Real.exp_zero, zero_mul,
    erf_zero, add_zero, zero_mul, sub_zero, StefanParams.ste2_def]
  have hrt : Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) / p.k3 =
      Real.sqrt Real.pi * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) := by
    have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
    have h1 : Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) / p.k3 =
        Real.sqrt (Real.pi * (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by
      rw [← Real.sqrt_mul (div_pos (mul_pos (mul_pos hp.k3_pos hp.c1_pos) hp.c3_pos)
        hp.k1_pos).le]
      conv_lhs => rhs; rw [hk3]
      rw [← Real.sqrt_div (mul_nonneg (div_pos (mul_pos (mul_pos hp.k3_pos hp.c1_pos) hp.c3_pos)
        hp.k1_pos).le (mul_pos Real.pi_pos hp.alpha3_pos).le)]
      congr 1
      field_simp [hp.k1_pos.ne', hp.k3_pos.ne']
    rw [h1, Real.sqrt_mul Real.pi_pos.le]
  have hc2 : p.c2 ≠ 0 := hp.c2_pos.ne'
  have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
  have hBC : p.B - p.C ≠ 0 := (sub_pos.mpr hp.C_lt_B).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk3 : p.k3 ≠ 0 := hp.k3_pos.ne'
  calc p.c2 * (p.B - p.C) / p.l2 / (Real.sqrt Real.pi * p.c2) * ((Ainf - p.B) / (p.B - p.C)) *
        Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
        (1 / (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))))
      = ((Ainf - p.B) * h₀ / (p.l2 * Real.sqrt Real.pi)) *
          (Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) / p.k3) := by
        field_simp [hc2, hl2, hBC, hpi, hk3]
    _ = ((Ainf - p.B) * h₀ / (p.l2 * Real.sqrt Real.pi)) *
          (Real.sqrt Real.pi * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by rw [hrt]
    _ = (Ainf - p.B) * h₀ / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) := by
        field_simp [hl2, hpi]

theorem Qfun_z0_lt_Ufun_z0_iff {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) :
    Qfun p (z0 p) < Ufun p h₀ Ainf (z0 p) ↔ h2 p Ainf < h₀ := by
  rw [Ufun_def, xi2Of_z0 hp, Tfun_zero_eq hp, Qfun_z0_eq hp, h2_def]
  have hprod : Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
      Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) =
      Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) / Real.sqrt Real.pi := by
    have hk1 : p.k1 ≠ 0 := hp.k1_pos.ne'
    have hk3 : p.k3 ≠ 0 := hp.k3_pos.ne'
    have hc3 : p.c3 ≠ 0 := hp.c3_pos.ne'
    have ha3 : p.alpha3 ≠ 0 := hp.alpha3_pos.ne'
    have h1 : 0 ≤ p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3) := by
      have hk2 := hp.k2_pos; have hk3' := hp.k3_pos; have hc2 := hp.c2_pos
      have hpi := Real.pi_pos; have hc3' := hp.c3_pos; have ha3' := hp.alpha3_pos
      positivity
    have h2 : 0 ≤ p.k2 * p.c2 * p.c1 / p.k1 := by
      have hk2 := hp.k2_pos; have hc2 := hp.c2_pos; have hc1 := hp.c1_pos; have hk1' := hp.k1_pos
      positivity
    rw [← Real.sqrt_mul h1, ← Real.sqrt_div h2]
    congr 1
    field_simp [hk1, hk3, hc3, ha3, Real.pi_pos.ne']
  have hcoef : 0 < (Ainf - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) := by
    have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
    have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.alpha3_pos)
      (mul_pos hp.k1_pos hp.k3_pos))
    positivity
  have heq : (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) /
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) =
      ((p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) /
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) *
      ((Ainf - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by
    have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
    have hAB : Ainf - p.B ≠ 0 := (sub_pos.mpr hA).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have herf : erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) ≠ 0 :=
      (erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))).ne'
    calc (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) /
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))
        = (p.B - p.C) / (p.l2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) *
            (Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) / Real.sqrt Real.pi) := by
          field_simp [hl2, hpi, herf]
      _ = (p.B - p.C) / (p.l2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) *
            (Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
              Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by
          rw [hprod]
      _ = ((p.B - p.C) / (Ainf - p.B) *
            Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) /
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) *
          ((Ainf - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by
          field_simp [hl2, hAB, herf]
  have hrhs : (Ainf - p.B) * h₀ / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3)) =
      h₀ * ((Ainf - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.alpha3 / (p.k1 * p.k3))) := by ring
  rw [heq, hrhs]
  exact mul_lt_mul_iff_left₀ hcoef

theorem strictAntiOn_Ufun {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hh : 0 < h₀) (hA : p.B < Ainf) :
    StrictAntiOn (Ufun p h₀ Ainf) (Ici (z0 p)) := by
  intro a ha b hb hab
  exact strictAntiOn_Tfun hp hh hA (xi2Of_nonneg hp ha) (xi2Of_nonneg hp hb)
    (strictMonoOn_xi2Of hp ha hb hab)

theorem continuousOn_Ufun {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ : ℝ} (hh : 0 < h₀) (Ainf : ℝ) :
    ContinuousOn (Ufun p h₀ Ainf) (Ici (z0 p)) :=
  (continuousOn_Tfun hp hh Ainf).comp (continuousOn_xi2Of hp) fun _ hz ↦ xi2Of_nonneg hp hz

theorem tendsto_Ufun_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hh : 0 < h₀) (hA : p.B < Ainf) :
    Tendsto (Ufun p h₀ Ainf) atTop atBot :=
  (tendsto_Tfun_atTop hp hh hA).comp (tendsto_xi2Of_atTop hp)

theorem strictAntiOn_Vfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    StrictAntiOn (Vfun p A) (Ioi 0) := by
  intro a ha b hb hab
  rw [Vfun_def, Vfun_def]
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hs : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos hp.alpha3_le_alpha2
  have hexp_le : Real.exp (-b ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤
      Real.exp (-a ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) :=
    exp_neg_sq_antitoneOn hs ha0.le hb0.le hab.le
  have hda : 0 < erf (a * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos ha0 (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hdb : 0 < erf (b * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hb0 (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hd_lt : erf (a * Real.sqrt (p.alpha1 / p.alpha3)) <
      erf (b * Real.sqrt (p.alpha1 / p.alpha3)) :=
    strictMono_erf (mul_lt_mul_of_pos_right hab
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hquot : Real.exp (-b ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
        erf (b * Real.sqrt (p.alpha1 / p.alpha3)) <
      Real.exp (-a ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
        erf (a * Real.sqrt (p.alpha1 / p.alpha3)) := by
    rw [div_lt_div_iff₀ hdb hda]
    calc Real.exp (-b ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
          erf (a * Real.sqrt (p.alpha1 / p.alpha3))
        ≤ Real.exp (-a ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
          erf (a * Real.sqrt (p.alpha1 / p.alpha3)) :=
          mul_le_mul_of_nonneg_right hexp_le hda.le
      _ < Real.exp (-a ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
          erf (b * Real.sqrt (p.alpha1 / p.alpha3)) :=
          mul_lt_mul_of_pos_left hd_lt (Real.exp_pos _)
  have hcoeff : 0 < (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
    have hAB : 0 < A - p.B := sub_pos.mpr hA
    have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos)
      (mul_pos Real.pi_pos hp.k1_pos))
    positivity
  have htail := strictMonoOn_id_mul_exp (div_pos hp.alpha1_pos hp.alpha2_pos) ha0.le hb0.le hab
  linarith [mul_lt_mul_of_pos_left hquot hcoeff]

theorem continuousOn_Vfun {p : StefanParams} (hp : IsThreePhaseParams p) (A : ℝ) :
    ContinuousOn (Vfun p A) (Ioi 0) := by
  intro z hz
  have hz0 : 0 < z := hz
  have hden_ne : erf (z * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (erf_pos (mul_pos hz0 (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
  have hnum : ContinuousWithinAt
      (fun u ↦ Real.exp (-u ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2))) (Ioi 0) z :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-u ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2))).continuousWithinAt
  have hden : ContinuousWithinAt
      (fun u ↦ erf (u * Real.sqrt (p.alpha1 / p.alpha3))) (Ioi 0) z :=
    (continuous_erf.comp (continuous_id.mul continuous_const)).continuousWithinAt
  have htail : ContinuousWithinAt
      (fun u ↦ u * Real.exp (u ^ 2 * (p.alpha1 / p.alpha2))) (Ioi 0) z :=
    (by fun_prop : Continuous fun u : ℝ ↦
      u * Real.exp (u ^ 2 * (p.alpha1 / p.alpha2))).continuousWithinAt
  exact (continuousWithinAt_const.mul (hnum.div hden hden_ne)).sub htail

theorem tendsto_Vfun_nhdsGT_zero {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    Tendsto (Vfun p A) (𝓝[>] 0) atTop := by
  set C := (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1))
  have hC : 0 < C := by
    have hAB : 0 < A - p.B := sub_pos.mpr hA
    have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos)
      (mul_pos Real.pi_pos hp.k1_pos))
    positivity
  have hnum : Tendsto
      (fun z ↦ C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)))
      (𝓝[>] 0) (𝓝 (C * 1)) := by
    have hc : Continuous
        (fun z ↦ C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2))) := by
      fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h0
  have hden : Tendsto (fun z ↦ erf (z * Real.sqrt (p.alpha1 / p.alpha3))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun z ↦ erf (z * Real.sqrt (p.alpha1 / p.alpha3))) :=
        continuous_erf.comp (continuous_id.mul continuous_const)
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact erf_pos (mul_pos hz (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hq : Tendsto
      (fun z ↦ C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
        erf (z * Real.sqrt (p.alpha1 / p.alpha3))) (𝓝[>] 0) atTop := by
    have hnum' : Tendsto
        (fun z ↦ C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)))
        (𝓝[>] 0) (𝓝 C) := by simpa using hnum
    have hinv : Tendsto (fun z ↦ (erf (z * Real.sqrt (p.alpha1 / p.alpha3)))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hmul := hnum'.pos_mul_atTop hC hinv
    refine hmul.congr fun z ↦ ?_
    ring
  have htail : Tendsto (fun z ↦ z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2))) := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h0
  have hdiff := hq.atTop_add (htail.neg)
  refine hdiff.congr fun z ↦ ?_
  rw [Vfun_def]
  ring

theorem tendsto_Vfun_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    Tendsto (Vfun p A) atTop atBot := by
  set C := (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1))
  have hC : 0 ≤ C := by
    have hAB : 0 < A - p.B := sub_pos.mpr hA
    have hl2 := hp.l2_pos
    have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos)
      (mul_pos Real.pi_pos hp.k1_pos))
    positivity
  have hden0 : 0 < erf (1 * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos one_pos (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  set d0 := erf (1 * Real.sqrt (p.alpha1 / p.alpha3))
  have hle : ∀ᶠ z in atTop,
      Vfun p A z ≤ C / d0 - z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    rw [Vfun_def]
    have hs : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos hp.alpha3_le_alpha2
    have hexp : Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2) :=
        mul_nonneg (sq_nonneg z) hs
      nlinarith
    have hden : d0 ≤ erf (z * Real.sqrt (p.alpha1 / p.alpha3)) :=
      strictMono_erf.monotone (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))
    have hq : Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
        erf (z * Real.sqrt (p.alpha1 / p.alpha3)) ≤ 1 / d0 :=
      div_le_div₀ zero_le_one hexp hden0 hden
    have hmul := mul_le_mul_of_nonneg_left hq hC
    linarith [show C * (1 / d0) = C / d0 by ring]
  exact tendsto_atBot_mono' atTop hle
    (tendsto_const_sub_id_mul_exp_atTop (C / d0) (div_pos hp.alpha1_pos hp.alpha2_pos))

theorem strictAntiOn_Vcomp {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    StrictAntiOn (Vcomp p A) (Ioi (z0 p)) :=
  fun _ ha _ hb hab ↦ strictAntiOn_Vfun hp hA (xi2Of_pos hp ha) (xi2Of_pos hp hb)
    (strictMonoOn_xi2Of hp ha.le hb.le hab)

theorem continuousOn_Vcomp {p : StefanParams} (hp : IsThreePhaseParams p) (A : ℝ) :
    ContinuousOn (Vcomp p A) (Ioi (z0 p)) :=
  (continuousOn_Vfun hp A).comp ((continuousOn_xi2Of hp).mono Ioi_subset_Ici_self)
    fun _ hz ↦ xi2Of_pos hp hz

theorem tendsto_Vcomp_nhdsGT_z0 {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    Tendsto (Vcomp p A) (𝓝[>] (z0 p)) atTop :=
  (tendsto_Vfun_nhdsGT_zero hp hA).comp (tendsto_xi2Of_nhdsGT_z0 hp)

theorem tendsto_Vcomp_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    Tendsto (Vcomp p A) atTop atBot :=
  (tendsto_Vfun_atTop hp hA).comp (tendsto_xi2Of_atTop hp)

theorem strictAntiOn_Pfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : 0 < q₀) :
    StrictAntiOn (Pfun p q₀) (Ici 0) := by
  intro a ha b hb hab
  rw [Pfun_def, Pfun_def]
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hd : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos hp.alpha3_le_alpha2
  have hexp_lt : Real.exp (-b ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤
      Real.exp (-a ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) :=
    exp_neg_sq_antitoneOn hd ha0 hb0 hab.le
  have hrewrite : ∀ z : ℝ, Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
      (-z + q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
        Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3))) =
      q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
        Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) -
        z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
    intro z
    have hprod :
        Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
          (-z + q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
            Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3)))
        = q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
            (Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
              Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3))) -
            z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by ring
      _ = q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
            Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) -
            z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by rw [hprod]
  rw [hrewrite a, hrewrite b]
  have hcoef : 0 < q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) :=
    mul_pos (div_pos hq hp.l2_pos)
      (Real.sqrt_pos.mpr (div_pos hp.c1_pos (mul_pos hp.rho_pos hp.k1_pos)))
  have htail := strictMonoOn_id_mul_exp (div_pos hp.alpha1_pos hp.alpha2_pos) ha0 hb0 hab
  linarith [mul_le_mul_of_nonneg_left hexp_lt hcoef.le]

@[fun_prop]
theorem continuous_Pfun (p : StefanParams) (q₀ : ℝ) : Continuous (Pfun p q₀) := by
  rw [funext (Pfun_def p q₀)]
  fun_prop

theorem tendsto_Pfun_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : 0 < q₀) :
    Tendsto (Pfun p q₀) atTop atBot := by
  set C := q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1))
  have hC : 0 ≤ C :=
    (mul_pos (div_pos hq hp.l2_pos)
      (Real.sqrt_pos.mpr (div_pos hp.c1_pos (mul_pos hp.rho_pos hp.k1_pos)))).le
  have hle : ∀ᶠ z in atTop,
      Pfun p q₀ z ≤ C - z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z _
    rw [Pfun_def]
    have hd : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos hp.alpha3_le_alpha2
    have hprod : Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
        Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp : Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2) :=
        mul_nonneg (sq_nonneg z) hd
      nlinarith
    have hrew : Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
        (-z + C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3))) =
        C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) -
          z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by
      calc Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
            (-z + C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3)))
          = C * (Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) *
              Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3))) -
              z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by ring
        _ = C * Real.exp (-z ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) -
              z * Real.exp (z ^ 2 * (p.alpha1 / p.alpha2)) := by rw [hprod]
    rw [hrew]
    linarith [mul_le_of_le_one_right hC hexp]
  exact tendsto_atBot_mono' atTop hle
    (tendsto_const_sub_id_mul_exp_atTop C (div_pos hp.alpha1_pos hp.alpha2_pos))

theorem Pfun_zero_eq (p : StefanParams) (q₀ : ℝ) :
    Pfun p q₀ 0 = q₀ / (p.l2 * Real.sqrt (p.rho * p.k1 / p.c1)) := by
  rw [Pfun_def, zero_pow two_ne_zero, zero_mul, Real.exp_zero, one_mul, neg_zero, zero_add,
    zero_mul, Real.exp_zero, mul_one]
  have hrt : Real.sqrt (p.c1 / (p.rho * p.k1)) = 1 / Real.sqrt (p.rho * p.k1 / p.c1) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hrt]
  ring

theorem Qfun_z0_lt_Pcomp_z0_iff {p : StefanParams} (hp : IsThreePhaseParams p) (q₀ : ℝ) :
    Qfun p (z0 p) < Pcomp p q₀ (z0 p) ↔ q2 p < q₀ := by
  rw [Pcomp_def, xi2Of_z0 hp, Pfun_zero_eq p, q2_eq_Qfun_z0 hp]
  have hc : 0 < p.l2 * Real.sqrt (p.rho * p.k1 / p.c1) :=
    mul_pos hp.l2_pos (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos))
  rw [lt_div_iff₀ hc, mul_comm (Qfun p (z0 p))]

theorem strictAntiOn_Pcomp {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : 0 < q₀) :
    StrictAntiOn (Pcomp p q₀) (Ici (z0 p)) :=
  fun _ ha _ hb hab ↦ strictAntiOn_Pfun hp hq (xi2Of_nonneg hp ha) (xi2Of_nonneg hp hb)
    (strictMonoOn_xi2Of hp ha hb hab)

theorem continuousOn_Pcomp {p : StefanParams} (hp : IsThreePhaseParams p) (q₀ : ℝ) :
    ContinuousOn (Pcomp p q₀) (Ici (z0 p)) :=
  (continuous_Pfun p q₀).continuousOn.comp (continuousOn_xi2Of hp) (Set.mapsTo_univ _ _)

theorem tendsto_Pcomp_atTop {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : 0 < q₀) :
    Tendsto (Pcomp p q₀) atTop atBot :=
  (tendsto_Pfun_atTop hp hq).comp (tendsto_xi2Of_atTop hp)

/-! ### Unique similarity roots $\xi_1, \mu_1, \lambda_1$ and explicit solutions -/

private theorem existsUnique_root_Ici {Q R : ℝ → ℝ} {a : ℝ}
    (hQ_mono : StrictMonoOn Q (Ici a)) (hR_anti : StrictAntiOn R (Ici a))
    (hQ_cont : ContinuousOn Q (Ici a)) (hR_cont : ContinuousOn R (Ici a))
    (hQ_top : Tendsto Q atTop atTop) (hR_bot : Tendsto R atTop atBot)
    (hinit : Q a < R a) :
    ∃! z : ℝ, a < z ∧ Q z = R z := by
  set F := fun z ↦ Q z - R z
  have hF_mono : StrictMonoOn F (Ici a) := fun x hx y hy hxy ↦
    sub_lt_sub (hQ_mono hx hy hxy) (hR_anti hx hy hxy)
  have hF_cont : ContinuousOn F (Ici a) := hQ_cont.sub hR_cont
  have hFa : F a < 0 := sub_neg.mpr hinit
  have hF_top : Tendsto F atTop atTop := by
    have hneg : Tendsto (fun z ↦ -R z) atTop atTop := tendsto_neg_atBot_atTop.comp hR_bot
    exact (hQ_top.atTop_add_atTop hneg).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  obtain ⟨b, hb_pos, hb_ge⟩ :=
    ((hF_top.eventually (eventually_gt_atTop (0 : ℝ))).and (eventually_ge_atTop (a + 1))).exists
  have hmem : (0 : ℝ) ∈ Icc (F a) (F b) := ⟨hFa.le, hb_pos.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ :=
    intermediate_value_Icc (by linarith) (hF_cont.mono fun x hx ↦ hx.1) hmem
  have hz_lt : a < z := by
    rcases eq_or_lt_of_le hz_mem.1 with h | h
    · rw [← h] at hz_eq; linarith
    · exact h
  refine ⟨z, ⟨hz_lt, sub_eq_zero.mp hz_eq⟩, fun w hw ↦ ?_⟩
  have hFw : F w = 0 := sub_eq_zero.mpr hw.2
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have := hF_mono hw.1.le hz_lt.le hlt; linarith
  · rfl
  · have := hF_mono hz_lt.le hw.1.le hgt; linarith

private theorem existsUnique_root_Ioi {Q R : ℝ → ℝ} {a : ℝ}
    (hQ_mono : StrictMonoOn Q (Ioi a)) (hR_anti : StrictAntiOn R (Ioi a))
    (hQ_cont : ContinuousOn Q (Ioi a)) (hR_cont : ContinuousOn R (Ioi a))
    (hQ_bdd : ∃ M : ℝ, ∀ᶠ z in 𝓝[>] a, Q z ≤ M)
    (hR_top : Tendsto R (𝓝[>] a) atTop)
    (hQ_top : Tendsto Q atTop atTop) (hR_bot : Tendsto R atTop atBot) :
    ∃! z : ℝ, a < z ∧ Q z = R z := by
  set F := fun z ↦ Q z - R z
  have hF_mono : StrictMonoOn F (Ioi a) := fun x hx y hy hxy ↦
    sub_lt_sub (hQ_mono hx hy hxy) (hR_anti hx hy hxy)
  have hF_cont : ContinuousOn F (Ioi a) := hQ_cont.sub hR_cont
  obtain ⟨M, hM⟩ := hQ_bdd
  have hR_large : ∀ᶠ z in 𝓝[>] a, M + 1 < R z := hR_top.eventually (eventually_gt_atTop (M + 1))
  have hgt_a : ∀ᶠ z in 𝓝[>] a, a < z := eventually_mem_nhdsWithin
  obtain ⟨c, hca, hcQ, hcR⟩ := (hgt_a.and (hM.and hR_large)).exists
  have hFc : F c < 0 := by dsimp [F]; linarith
  have hF_top : Tendsto F atTop atTop := by
    have hneg : Tendsto (fun z ↦ -R z) atTop atTop := tendsto_neg_atBot_atTop.comp hR_bot
    exact (hQ_top.atTop_add_atTop hneg).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  obtain ⟨b, hb_pos, hb_ge⟩ :=
    ((hF_top.eventually (eventually_gt_atTop (0 : ℝ))).and (eventually_ge_atTop (c + 1))).exists
  have hmem : (0 : ℝ) ∈ Icc (F c) (F b) := ⟨hFc.le, hb_pos.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ :=
    intermediate_value_Icc (by linarith) (hF_cont.mono fun x hx ↦ lt_of_lt_of_le hca hx.1) hmem
  have hz_lt : a < z := lt_of_lt_of_le hca hz_mem.1
  refine ⟨z, ⟨hz_lt, sub_eq_zero.mp hz_eq⟩, fun w hw ↦ ?_⟩
  have hFw : F w = 0 := sub_eq_zero.mpr hw.2
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have := hF_mono hw.1 hz_lt hlt; linarith
  · rfl
  · have := hF_mono hz_lt hw.1 hgt; linarith

/-- Existence and uniqueness of the similarity root $\xi_1 > z_0$ solving Eq. (2.32)
$Q(\xi_1) = U(\xi_1)$ when $h_0 > h_2$. -/
theorem existsUnique_xi1Conv {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    ∃! z : ℝ, z0 p < z ∧ Qfun p z = Ufun p h₀ Ainf z :=
  existsUnique_root_Ici
    (strictMonoOn_Qfun hp |>.mono fun _ hz ↦ (z0_pos hp).le.trans hz)
    (strictAntiOn_Ufun hp ((h2_pos hp hA).trans hh) hA)
    ((continuous_Qfun p).continuousOn)
    (continuousOn_Ufun hp ((h2_pos hp hA).trans hh) Ainf)
    (tendsto_Qfun_atTop hp)
    (tendsto_Ufun_atTop hp ((h2_pos hp hA).trans hh) hA)
    ((Qfun_z0_lt_Ufun_z0_iff hp hA).mpr hh)

/-- Unique similarity parameter $\xi_1 > z_0$ for the convective problem (P1). -/
def xi1Conv (p : StefanParams) (h₀ Ainf : ℝ) : ℝ :=
  Classical.epsilon fun z ↦ z0 p < z ∧ Qfun p z = Ufun p h₀ Ainf z

/-- Interface parameter $\xi_2 = \sqrt{\alpha_2 / \alpha_1}\,\mathrm{erf}^{-1}(H(\xi_1))$
for the convective problem (P1). -/
def xi2Conv (p : StefanParams) (h₀ Ainf : ℝ) : ℝ :=
  xi2Of p (xi1Conv p h₀ Ainf)

theorem xi2Conv_def (p : StefanParams) (h₀ Ainf : ℝ) :
    xi2Conv p h₀ Ainf = xi2Of p (xi1Conv p h₀ Ainf) := by rfl

theorem z0_lt_xi1Conv {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    z0 p < xi1Conv p h₀ Ainf :=
  (Classical.epsilon_spec (existsUnique_xi1Conv hp hA hh).exists).1

theorem Qfun_xi1Conv_eq_Ufun {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    Qfun p (xi1Conv p h₀ Ainf) = Ufun p h₀ Ainf (xi1Conv p h₀ Ainf) :=
  (Classical.epsilon_spec (existsUnique_xi1Conv hp hA hh).exists).2

theorem xi1Conv_unique {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf z : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀)
    (hz : z0 p < z) (heq : Qfun p z = Ufun p h₀ Ainf z) :
    z = xi1Conv p h₀ Ainf :=
  (existsUnique_xi1Conv hp hA hh).unique ⟨hz, heq⟩
    ⟨z0_lt_xi1Conv hp hA hh, Qfun_xi1Conv_eq_Ufun hp hA hh⟩

theorem xi2Conv_pos {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    0 < xi2Conv p h₀ Ainf :=
  xi2Of_pos hp (z0_lt_xi1Conv hp hA hh)

theorem xi2Conv_lt_xi1Conv {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    xi2Conv p h₀ Ainf < xi1Conv p h₀ Ainf :=
  xi2Of_lt_self hp (z0_lt_xi1Conv hp hA hh)

/-- Existence and uniqueness of the similarity root $\mu_1 > z_0$ solving Eq. (2.47)
$Q(\mu_1) = V(\xi_2(\mu_1))$ when $A > B$. -/
theorem existsUnique_mu1Dir {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    ∃! z : ℝ, z0 p < z ∧ Qfun p z = Vcomp p A z := by
  refine existsUnique_root_Ioi
    (strictMonoOn_Qfun hp |>.mono fun _ hz ↦ (z0_pos hp).le.trans hz.le)
    (strictAntiOn_Vcomp hp hA)
    ((continuous_Qfun p).continuousOn)
    (continuousOn_Vcomp hp A)
    ⟨Qfun p (z0 p) + 1, ?_⟩
    (tendsto_Vcomp_nhdsGT_z0 hp hA)
    (tendsto_Qfun_atTop hp)
    (tendsto_Vcomp_atTop hp hA)
  have hQ_cont : ContinuousAt (Qfun p) (z0 p) := (continuous_Qfun p).continuousAt
  exact ((hQ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (Iio_mem_nhds (lt_add_one (Qfun p (z0 p))))).mono fun _ hx ↦ hx.le

/-- Unique similarity parameter $\mu_1 > z_0$ for the Dirichlet problem (P2). -/
def mu1Dir (p : StefanParams) (A : ℝ) : ℝ :=
  Classical.epsilon fun z ↦ z0 p < z ∧ Qfun p z = Vcomp p A z

/-- Interface parameter $\mu_2 = \sqrt{\alpha_2 / \alpha_1}\,\mathrm{erf}^{-1}(H(\mu_1))$
for the Dirichlet problem (P2). -/
def mu2Dir (p : StefanParams) (A : ℝ) : ℝ :=
  xi2Of p (mu1Dir p A)

theorem mu2Dir_def (p : StefanParams) (A : ℝ) :
    mu2Dir p A = xi2Of p (mu1Dir p A) := by rfl

theorem z0_lt_mu1Dir {p : StefanParams} (hp : IsThreePhaseParams p) {A : ℝ} (hA : p.B < A) :
    z0 p < mu1Dir p A :=
  (Classical.epsilon_spec (existsUnique_mu1Dir hp hA).exists).1

theorem Qfun_mu1Dir_eq_Vcomp {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    Qfun p (mu1Dir p A) = Vcomp p A (mu1Dir p A) :=
  (Classical.epsilon_spec (existsUnique_mu1Dir hp hA).exists).2

theorem mu1Dir_unique {p : StefanParams} (hp : IsThreePhaseParams p) {A z : ℝ} (hA : p.B < A)
    (hz : z0 p < z) (heq : Qfun p z = Vcomp p A z) :
    z = mu1Dir p A :=
  (existsUnique_mu1Dir hp hA).unique ⟨hz, heq⟩
    ⟨z0_lt_mu1Dir hp hA, Qfun_mu1Dir_eq_Vcomp hp hA⟩

theorem mu2Dir_pos {p : StefanParams} (hp : IsThreePhaseParams p) {A : ℝ} (hA : p.B < A) :
    0 < mu2Dir p A :=
  xi2Of_pos hp (z0_lt_mu1Dir hp hA)

theorem mu2Dir_lt_mu1Dir {p : StefanParams} (hp : IsThreePhaseParams p) {A : ℝ} (hA : p.B < A) :
    mu2Dir p A < mu1Dir p A :=
  xi2Of_lt_self hp (z0_lt_mu1Dir hp hA)

/-- Existence and uniqueness of the similarity root $\lambda_1 > z_0$ solving Eq. (2.56)
$Q(\lambda_1) = P(\xi_2(\lambda_1))$ when $q_0 > q_2$ (repaired domain $z > z_0$). -/
theorem existsUnique_lam1Neu {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    ∃! z : ℝ, z0 p < z ∧ Qfun p z = Pcomp p q₀ z :=
  existsUnique_root_Ici
    (strictMonoOn_Qfun hp |>.mono fun _ hz ↦ (z0_pos hp).le.trans hz)
    (strictAntiOn_Pcomp hp ((q2_pos hp).trans hq))
    ((continuous_Qfun p).continuousOn)
    (continuousOn_Pcomp hp q₀)
    (tendsto_Qfun_atTop hp)
    (tendsto_Pcomp_atTop hp ((q2_pos hp).trans hq))
    ((Qfun_z0_lt_Pcomp_z0_iff hp q₀).mpr hq)

/-- Unique similarity parameter $\lambda_1 > z_0$ for the Neumann problem (P3). -/
def lam1Neu (p : StefanParams) (q₀ : ℝ) : ℝ :=
  Classical.epsilon fun z ↦ z0 p < z ∧ Qfun p z = Pcomp p q₀ z

/-- Interface parameter $\lambda_2 = \sqrt{\alpha_2 / \alpha_1}\,\mathrm{erf}^{-1}(H(\lambda_1))$
for the Neumann problem (P3). -/
def lam2Neu (p : StefanParams) (q₀ : ℝ) : ℝ :=
  xi2Of p (lam1Neu p q₀)

theorem lam2Neu_def (p : StefanParams) (q₀ : ℝ) :
    lam2Neu p q₀ = xi2Of p (lam1Neu p q₀) := by rfl

theorem z0_lt_lam1Neu {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    z0 p < lam1Neu p q₀ :=
  (Classical.epsilon_spec (existsUnique_lam1Neu hp hq).exists).1

theorem Qfun_lam1Neu_eq_Pcomp {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    Qfun p (lam1Neu p q₀) = Pcomp p q₀ (lam1Neu p q₀) :=
  (Classical.epsilon_spec (existsUnique_lam1Neu hp hq).exists).2

theorem lam1Neu_unique {p : StefanParams} (hp : IsThreePhaseParams p) {q₀ z : ℝ} (hq : q2 p < q₀)
    (hz : z0 p < z) (heq : Qfun p z = Pcomp p q₀ z) :
    z = lam1Neu p q₀ :=
  (existsUnique_lam1Neu hp hq).unique ⟨hz, heq⟩
    ⟨z0_lt_lam1Neu hp hq, Qfun_lam1Neu_eq_Pcomp hp hq⟩

theorem lam2Neu_pos {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    0 < lam2Neu p q₀ :=
  xi2Of_pos hp (z0_lt_lam1Neu hp hq)

theorem lam2Neu_lt_lam1Neu {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    lam2Neu p q₀ < lam1Neu p q₀ :=
  xi2Of_lt_self hp (z0_lt_lam1Neu hp hq)

/-! ### Explicit temperature fields and moving boundaries for (P1), (P2), (P3) -/

/-- Free boundary formula $y(t) = 2 \xi \sqrt{\alpha_1 t}$ (`0` for $t \le 0$). -/
def freeBoundary (p : StefanParams) (ξ t : ℝ) : ℝ :=
  2 * ξ * Real.sqrt (p.alpha1 * t)

theorem freeBoundary_def (p : StefanParams) (ξ t : ℝ) :
    freeBoundary p ξ t = 2 * ξ * Real.sqrt (p.alpha1 * t) := by rfl

/-- Phase-3 similarity temperature parameterized by $(A_3, B_3)$:
$\Phi_3(x, t) = A_3 + B_3\,\mathrm{erf}(x / (2\sqrt{\alpha_3 t}))$. -/
def phase3SimTemp (p : StefanParams) (A₃ B₃ x t : ℝ) : ℝ :=
  A₃ + B₃ * erf (x / (2 * Real.sqrt (p.alpha3 * t)))

theorem phase3SimTemp_def (p : StefanParams) (A₃ B₃ x t : ℝ) :
    phase3SimTemp p A₃ B₃ x t = A₃ + B₃ * erf (x / (2 * Real.sqrt (p.alpha3 * t))) := by rfl

/-- Phase-2 similarity temperature parameterized by $(\xi_2, \xi_1)$ (Eq. (2.22) / (2.42) /
(2.51)):
$C + (B - C) \frac{\mathrm{erf}(\xi_1\sqrt{\alpha_1/\alpha_2}) -
  \mathrm{erf}(x/(2\sqrt{\alpha_2 t}))}
{\mathrm{erf}(\xi_1\sqrt{\alpha_1/\alpha_2}) - \mathrm{erf}(\xi_2\sqrt{\alpha_1/\alpha_2})}$. -/
def phase2SimTemp (p : StefanParams) (ξ₂ ξ₁ x t : ℝ) : ℝ :=
  p.C + (p.B - p.C) *
    (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) - erf (x / (2 * Real.sqrt (p.alpha2 * t)))) /
    (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) - erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))

theorem phase2SimTemp_def (p : StefanParams) (ξ₂ ξ₁ x t : ℝ) :
    phase2SimTemp p ξ₂ ξ₁ x t =
      p.C + (p.B - p.C) *
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) - erf (x / (2 * Real.sqrt (p.alpha2 * t)))) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) := by rfl

/-- Phase-1 similarity temperature parameterized by $\xi_1$ (Eq. (2.23) / (2.43) / (2.52)):
$D + (C - D) \frac{\mathrm{erfc}(x/(2\sqrt{\alpha_1 t}))}{\mathrm{erfc}(\xi_1)}$. -/
def phase1SimTemp (p : StefanParams) (ξ₁ x t : ℝ) : ℝ :=
  p.D + (p.C - p.D) * (erfc (x / (2 * Real.sqrt (p.alpha1 * t))) / erfc ξ₁)

theorem phase1SimTemp_def (p : StefanParams) (ξ₁ x t : ℝ) :
    phase1SimTemp p ξ₁ x t =
      p.D + (p.C - p.D) * (erfc (x / (2 * Real.sqrt (p.alpha1 * t))) / erfc ξ₁) := by rfl

/-- Convective phase-3 temperature $v_3$ (`BoNaSeTa`, Eq. (2.21)). -/
def convectiveV3 (p : StefanParams) (h₀ Ainf x t : ℝ) : ℝ :=
  let ξ₂ := xi2Conv p h₀ Ainf
  let d := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) + erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))
  (p.B * p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
    Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) -
    (Ainf - p.B) * erf (x / (2 * Real.sqrt (p.alpha3 * t)))) / d

theorem convectiveV3_def (p : StefanParams) (h₀ Ainf x t : ℝ) :
    convectiveV3 p h₀ Ainf x t =
      (p.B * p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        Ainf * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) -
        (Ainf - p.B) * erf (x / (2 * Real.sqrt (p.alpha3 * t)))) /
      (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

/-- Convective phase-2 temperature $v_2$ (`BoNaSeTa`, Eq. (2.22)). -/
def convectiveV2 (p : StefanParams) (h₀ Ainf x t : ℝ) : ℝ :=
  phase2SimTemp p (xi2Conv p h₀ Ainf) (xi1Conv p h₀ Ainf) x t

theorem convectiveV2_def (p : StefanParams) (h₀ Ainf x t : ℝ) :
    convectiveV2 p h₀ Ainf x t =
      phase2SimTemp p (xi2Conv p h₀ Ainf) (xi1Conv p h₀ Ainf) x t := by rfl

/-- Convective phase-1 temperature $v_1$ (`BoNaSeTa`, Eq. (2.23)). -/
def convectiveV1 (p : StefanParams) (h₀ Ainf x t : ℝ) : ℝ :=
  phase1SimTemp p (xi1Conv p h₀ Ainf) x t

theorem convectiveV1_def (p : StefanParams) (h₀ Ainf x t : ℝ) :
    convectiveV1 p h₀ Ainf x t = phase1SimTemp p (xi1Conv p h₀ Ainf) x t := by rfl

/-- Convective inner free boundary $w_2(t) = 2 \xi_2 \sqrt{\alpha_1 t}$ (Eq. (2.19)). -/
def convectiveW2 (p : StefanParams) (h₀ Ainf t : ℝ) : ℝ :=
  freeBoundary p (xi2Conv p h₀ Ainf) t

theorem convectiveW2_def (p : StefanParams) (h₀ Ainf t : ℝ) :
    convectiveW2 p h₀ Ainf t = freeBoundary p (xi2Conv p h₀ Ainf) t := by rfl

/-- Convective outer free boundary $w_1(t) = 2 \xi_1 \sqrt{\alpha_1 t}$ (Eq. (2.20)). -/
def convectiveW1 (p : StefanParams) (h₀ Ainf t : ℝ) : ℝ :=
  freeBoundary p (xi1Conv p h₀ Ainf) t

theorem convectiveW1_def (p : StefanParams) (h₀ Ainf t : ℝ) :
    convectiveW1 p h₀ Ainf t = freeBoundary p (xi1Conv p h₀ Ainf) t := by rfl

/-- Dirichlet phase-3 temperature $u_3$ (`BoNaSeTa`, Eq. (2.41)). -/
def dirichletU3 (p : StefanParams) (A x t : ℝ) : ℝ :=
  let ξ₂ := mu2Dir p A
  A * (erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) - erf (x / (2 * Real.sqrt (p.alpha3 * t)))) /
    erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) +
    p.B * (erf (x / (2 * Real.sqrt (p.alpha3 * t))) / erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)))

theorem dirichletU3_def (p : StefanParams) (A x t : ℝ) :
    dirichletU3 p A x t =
      A * (erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) -
        erf (x / (2 * Real.sqrt (p.alpha3 * t)))) /
        erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) +
        p.B * (erf (x / (2 * Real.sqrt (p.alpha3 * t))) /
          erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

/-- Dirichlet phase-2 temperature $u_2$ (`BoNaSeTa`, Eq. (2.42)). -/
def dirichletU2 (p : StefanParams) (A x t : ℝ) : ℝ :=
  phase2SimTemp p (mu2Dir p A) (mu1Dir p A) x t

theorem dirichletU2_def (p : StefanParams) (A x t : ℝ) :
    dirichletU2 p A x t = phase2SimTemp p (mu2Dir p A) (mu1Dir p A) x t := by rfl

/-- Dirichlet phase-1 temperature $u_1$ (`BoNaSeTa`, Eq. (2.43)). -/
def dirichletU1 (p : StefanParams) (A x t : ℝ) : ℝ :=
  phase1SimTemp p (mu1Dir p A) x t

theorem dirichletU1_def (p : StefanParams) (A x t : ℝ) :
    dirichletU1 p A x t = phase1SimTemp p (mu1Dir p A) x t := by rfl

/-- Dirichlet inner free boundary $r_2(t) = 2 \mu_2 \sqrt{\alpha_1 t}$. -/
def dirichletR2 (p : StefanParams) (A t : ℝ) : ℝ :=
  freeBoundary p (mu2Dir p A) t

theorem dirichletR2_def (p : StefanParams) (A t : ℝ) :
    dirichletR2 p A t = freeBoundary p (mu2Dir p A) t := by rfl

/-- Dirichlet outer free boundary $r_1(t) = 2 \mu_1 \sqrt{\alpha_1 t}$. -/
def dirichletR1 (p : StefanParams) (A t : ℝ) : ℝ :=
  freeBoundary p (mu1Dir p A) t

theorem dirichletR1_def (p : StefanParams) (A t : ℝ) :
    dirichletR1 p A t = freeBoundary p (mu1Dir p A) t := by rfl

/-- Neumann phase-3 temperature $\theta_3$ (`BoNaSeTa`, Eq. (2.50)). -/
def neumannTheta3 (p : StefanParams) (q₀ x t : ℝ) : ℝ :=
  p.B + q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
    (erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) -
      erf (x / (2 * Real.sqrt (p.alpha3 * t))))

theorem neumannTheta3_def (p : StefanParams) (q₀ x t : ℝ) :
    neumannTheta3 p q₀ x t =
      p.B + q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        (erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) -
          erf (x / (2 * Real.sqrt (p.alpha3 * t)))) := by rfl

/-- Neumann phase-2 temperature $\theta_2$ (`BoNaSeTa`, Eq. (2.51)). -/
def neumannTheta2 (p : StefanParams) (q₀ x t : ℝ) : ℝ :=
  phase2SimTemp p (lam2Neu p q₀) (lam1Neu p q₀) x t

theorem neumannTheta2_def (p : StefanParams) (q₀ x t : ℝ) :
    neumannTheta2 p q₀ x t = phase2SimTemp p (lam2Neu p q₀) (lam1Neu p q₀) x t := by rfl

/-- Neumann phase-1 temperature $\theta_1$ (`BoNaSeTa`, Eq. (2.52)). -/
def neumannTheta1 (p : StefanParams) (q₀ x t : ℝ) : ℝ :=
  phase1SimTemp p (lam1Neu p q₀) x t

theorem neumannTheta1_def (p : StefanParams) (q₀ x t : ℝ) :
    neumannTheta1 p q₀ x t = phase1SimTemp p (lam1Neu p q₀) x t := by rfl

/-- Neumann inner free boundary $s_2(t) = 2 \lambda_2 \sqrt{\alpha_1 t}$. -/
def neumannS2 (p : StefanParams) (q₀ t : ℝ) : ℝ :=
  freeBoundary p (lam2Neu p q₀) t

theorem neumannS2_def (p : StefanParams) (q₀ t : ℝ) :
    neumannS2 p q₀ t = freeBoundary p (lam2Neu p q₀) t := by rfl

/-- Neumann outer free boundary $s_1(t) = 2 \lambda_1 \sqrt{\alpha_1 t}$. -/
def neumannS1 (p : StefanParams) (q₀ t : ℝ) : ℝ :=
  freeBoundary p (lam1Neu p q₀) t

theorem neumannS1_def (p : StefanParams) (q₀ t : ℝ) :
    neumannS1 p q₀ t = freeBoundary p (lam1Neu p q₀) t := by rfl

end Papers.arxiv_2502_05545
