module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10027.WellPosednessEngine

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Density-Kernel Kinetic Equations and Global Well-Posedness

This module specializes the abstract positive mass-conserving bilinear kinetic engine from
`Papers.«arxiv-2512.10027».WellPosednessEngine` to absolutely continuous transition density
kernels $K_{hk}^i(x, y, u)$, establishing $L^1$ boundedness, bilinearity, Fubini mass
conservation, finite-horizon and global-in-time $C^1$ existence and uniqueness,
and an explicit non-vacuity witness on $[0, 1]$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.10027».kineticGainRaw`, `Papers.«arxiv-2512.10027».kineticGain`, and
  `Papers.«arxiv-2512.10027».kineticGainCLM`: the bilinear transition gain operator induced by
  transition density kernels $K_{hk}^i(x, y, u)$, together with its $L^1$ norm bound and
  positivity on non-negative states.
- `Papers.«arxiv-2512.10027».kineticRHS`, `Papers.«arxiv-2512.10027».totalMass_kineticGain`,
  `Papers.«arxiv-2512.10027».totalMass_kineticRHS_eq`, and
  `Papers.«arxiv-2512.10027».totalMass_kineticRHS_eq_zero`: the integro-differential kinetic
  right-hand side and exact inflow–outflow mass balance under the transition normalization
  condition $\sum_i \int_{D_i} K_{hk}^i(x, y, u)\,du = 1$.
- `Papers.«arxiv-2512.10027».existsUnique_kinetic_solution_Icc` and
  `Papers.«arxiv-2512.10027».existsUnique_kinetic_solution_Ici`: finite-horizon $[0, T]$ and
  global-in-time $[0, \infty)$ well-posedness, positivity preservation, and unit-mass
  conservation for multi-subsystem kinetic equations.
- `Papers.«arxiv-2512.10027».exists_two_subsystem_kinetic_witness`: explicit two-subsystem
  non-vacuity witness on $[0, 1]$ with state-dependent encounter rates and non-uniform transition
  kernels.

## Source correspondence

- `main.tex`, Sections 2.2–2.3 (Equations (1)–(2), Theorem 1) and Appendix A.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### Density-kernel transition gain operator, mass balance, and global well-posedness -/

/-- Pointwise representative of the transition inflow density
$\sum_{h, k} \int_{D_h} \int_{D_k} \eta_{hk}(x, y) K_{hk}^i(x, y, u) f_h(x) g_k(y)\,dy\,dx$
into subsystem $i$ at microstate $u$. -/
noncomputable def kineticGainRaw {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ)
    (f g : KineticSpace n D) (i : Fin n) (u : ℝ) : ℝ :=
  ∑ h : Fin n, ∑ k : Fin n,
    ∫ x in D h, ∫ y in D k, η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y

/-- Unfolding lemma for `kineticGainRaw`. -/
theorem kineticGainRaw_def {n : ℕ} (D : Fin n → Set ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) (f g : KineticSpace n D) (i : Fin n) (u : ℝ) :
    kineticGainRaw D η K f g i u = ∑ h : Fin n, ∑ k : Fin n,
      ∫ x in D h, ∫ y in D k, η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y := by
  rfl

/-- Bilinear transition inflow operator on `KineticSpace n D` induced by transition density
kernels $K_{hk}^i(x, y, u)$, projecting `kineticGainRaw` coordinatewise into $L^1(D_i)$. -/
noncomputable def kineticGain {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ)
    (f g : KineticSpace n D) : KineticSpace n D := by
  classical
  exact WithLp.toLp 1 fun i ↦
    if h : MemLp (kineticGainRaw D η K f g i) 1 (Measure.restrict volume (D i)) then
      h.toLp (kineticGainRaw D η K f g i)
    else 0

/-- Unfolding lemma for `kineticGain`. -/
theorem kineticGain_def {n : ℕ} (D : Fin n → Set ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) (f g : KineticSpace n D) :
    kineticGain D η K f g = by
      classical
      exact WithLp.toLp 1 fun i ↦
        if h : MemLp (kineticGainRaw D η K f g i) 1 (Measure.restrict volume (D i)) then
          h.toLp (kineticGainRaw D η K f g i)
        else 0 := by rfl

/-- Integro-differential right-hand side $\mathrm{kineticGain} - \mathrm{kineticLoss}$ of the
$n$-subsystem kinetic social dynamics equation. -/
noncomputable def kineticRHS {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ)
    (f : KineticSpace n D) : KineticSpace n D :=
  kineticGain D η K f f - kineticLoss D η f f

/-- Unfolding lemma for `kineticRHS`. -/
theorem kineticRHS_def {n : ℕ} (D : Fin n → Set ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) (f : KineticSpace n D) :
    kineticRHS D η K f = kineticGain D η K f f - kineticLoss D η f f := by rfl

private theorem integrable_gain_triple {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) (h k i : Fin n) :
    Integrable (fun p : (ℝ × ℝ) × ℝ ↦
      η h k p.1.1 p.1.2 * K h k i p.1.1 p.1.2 p.2 * (f h : ℝ → ℝ) p.1.1 * (g k : ℝ → ℝ) p.1.2)
      (((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))).prod
        (Measure.restrict volume (D i))) := by
  let μh := Measure.restrict volume (D h)
  let μk := Measure.restrict volume (D k)
  let μi := Measure.restrict volume (D i)
  have hf_int := L1.integrable_coeFn (f h)
  have hg_int := L1.integrable_coeFn (g k)
  have hfg_prod : Integrable (fun q : ℝ × ℝ ↦ (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
      (μh.prod μk) := hf_int.mul_prod hg_int
  have hη_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ η h k p.1.1 p.1.2) :=
    (hη_meas h k).comp measurable_fst
  have hK_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ K h k i p.1.1 p.1.2 p.2) :=
    (hK_meas h k i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have haesm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦
      η h k p.1.1 p.1.2 * K h k i p.1.1 p.1.2 p.2 * (f h : ℝ → ℝ) p.1.1 * (g k : ℝ → ℝ) p.1.2)
      ((μh.prod μk).prod μi) :=
    ((hη_m.mul hK_m).aestronglyMeasurable.mul
      hf_int.aestronglyMeasurable.comp_fst.comp_fst).mul
      hg_int.aestronglyMeasurable.comp_snd.comp_fst
  rw [integrable_prod_iff haesm]
  have hae_h : ∀ᵐ q : ℝ × ℝ ∂(μh.prod μk), q.1 ∈ D h :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem (hD h))
  have hae_k : ∀ᵐ q : ℝ × ℝ ∂(μh.prod μk), q.2 ∈ D k :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem (hD k))
  have hae_hk : ∀ᵐ q : ℝ × ℝ ∂(μh.prod μk), q.1 ∈ D h ∧ q.2 ∈ D k := hae_h.and hae_k
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_hk] with q hq
    have hc_eq : (fun u ↦ η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 *
        (g k : ℝ → ℝ) q.2) = fun u ↦ (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) *
        K h k i q.1 q.2 u := by ext u; ring
    rw [hc_eq]
    exact (hK_int h k i q.1 hq.1 q.2 hq.2).const_mul _
  · refine Integrable.mono' (hfg_prod.norm.const_mul Cη) haesm.norm.integral_prod_right' ?_
    filter_upwards [hae_hk] with q hq
    have hK_le_one : ∫ u in D i, K h k i q.1 q.2 u ≤ 1 := by
      rw [← hK_mass h k q.1 hq.1 q.2 hq.2]
      exact Finset.single_le_sum (fun j _ ↦ setIntegral_nonneg (hD j)
        (hK_nonneg h k j q.1 hq.1 q.2 hq.2)) (Finset.mem_univ i)
    have hint_norm_eq : (∫ u, ‖η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 *
        (g k : ℝ → ℝ) q.2‖ ∂μi) =
        (η h k q.1 q.2 * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖) *
          ∫ u in D i, K h k i q.1 q.2 u := by
      have hcongr : (fun u ↦ ‖η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 *
          (g k : ℝ → ℝ) q.2‖) =ᵐ[μi]
          fun u ↦ (η h k q.1 q.2 * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖) *
            K h k i q.1 q.2 u := by
        filter_upwards [ae_restrict_mem (hD i)] with u hu
        rw [mul_assoc (η h k q.1 q.2 * K h k i q.1 q.2 u), norm_mul, norm_mul,
          Real.norm_of_nonneg (hη_nonneg h k q.1 hq.1 q.2 hq.2),
          Real.norm_of_nonneg (hK_nonneg h k i q.1 hq.1 q.2 hq.2 u hu)]
        ring
      rw [integral_congr_ae hcongr, integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_norm_eq]
    calc
      (η h k q.1 q.2 * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖) * ∫ u in D i, K h k i q.1 q.2 u
        ≤ (η h k q.1 q.2 * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖) * 1 :=
          mul_le_mul_of_nonneg_left hK_le_one
            (mul_nonneg (hη_nonneg h k q.1 hq.1 q.2 hq.2) (norm_nonneg _))
      _ = η h k q.1 q.2 * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖ := mul_one _
      _ ≤ Cη * ‖(f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2‖ :=
          mul_le_mul_of_nonneg_right (hη_bdd h k q.1 hq.1 q.2 hq.2) (norm_nonneg _)

/-- Integrability in $L^1(D_i)$ of the pointwise transition gain representative. -/
theorem memLp_kineticGainRaw {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) (i : Fin n) :
    MemLp (kineticGainRaw D η K f g i) 1 (Measure.restrict volume (D i)) := by
  rw [memLp_one_iff_integrable]
  have hraw : kineticGainRaw D η K f g i = fun u ↦ ∑ h : Fin n, ∑ k : Fin n,
      ∫ x in D h, ∫ y in D k, η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y :=
    rfl
  rw [hraw]
  refine integrable_finsetSum Finset.univ fun h _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have htri := integrable_gain_triple hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g h k i
  have hright : Integrable (fun u ↦ ∫ q : ℝ × ℝ,
      η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2
        ∂((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))))
      (Measure.restrict volume (D i)) := htri.integral_prod_right
  refine hright.congr ?_
  filter_upwards [htri.prod_left_ae] with u hu_int
  exact integral_prod _ hu_int

/-- Almost-everywhere characterization of the coordinates of `kineticGain`. -/
theorem kineticGain_coeFn_ae {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) (i : Fin n) :
    (kineticGain D η K f g i : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      kineticGainRaw D η K f g i := by
  have hmem := memLp_kineticGainRaw hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g i
  have hi : kineticGain D η K f g i = hmem.toLp (kineticGainRaw D η K f g i) := by
    classical
    change (if h : MemLp (kineticGainRaw D η K f g i) 1 (Measure.restrict volume (D i)) then
      h.toLp (kineticGainRaw D η K f g i) else 0) = _
    split_ifs; rfl
  rw [hi]; exact hmem.coeFn_toLp

/-- Positivity of `kineticGain` on non-negative states. -/
theorem isNonnegState_kineticGain {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    {f g : KineticSpace n D} (hf : IsNonnegState f) (hg : IsNonnegState g) :
    IsNonnegState (kineticGain D η K f g) := by
  rw [isNonnegState_iff]; intro i
  filter_upwards [kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g i, ae_restrict_mem (hD i)] with u hu hui
  rw [Pi.zero_apply, hu, kineticGainRaw_def]
  refine Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_
  filter_upwards [isNonnegState_iff.mp hf h, ae_restrict_mem (hD h)] with x hfx hxh
  refine integral_nonneg_of_ae ?_
  filter_upwards [isNonnegState_iff.mp hg k, ae_restrict_mem (hD k)] with y hgy hyk
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (hη_nonneg h k x hxh y hyk) (hK_nonneg h k i x hxh y hyk u hui)) hfx) hgy

/-- Exact Fubini mass formula for `kineticGain`. -/
theorem totalMass_kineticGain_eq {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) :
    totalMass (kineticGain D η K f g) =
      ∑ h : Fin n, ∑ k : Fin n, ∫ x in D h, ∫ y in D k,
        η h k x y * (∑ i : Fin n, ∫ u in D i, K h k i x y u) *
          (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y := by
  have hcomp : ∀ i : Fin n, subsystemMass (kineticGain D η K f g) i =
      ∑ h : Fin n, ∑ k : Fin n, ∫ x in D h, ∫ y in D k,
        η h k x y * (∫ u in D i, K h k i x y u) * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y := by
    intro i
    rw [subsystemMass_def, integral_congr_ae (kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f g i)]
    have htri := fun h k ↦ integrable_gain_triple hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f g h k i
    have hterm_int : ∀ h k : Fin n, Integrable (fun u ↦ ∫ x in D h, ∫ y in D k,
        η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y)
        (Measure.restrict volume (D i)) := by
      intro h k
      refine (htri h k).integral_prod_right.congr ?_
      filter_upwards [(htri h k).prod_left_ae] with u hu_int
      exact integral_prod _ hu_int
    have hraw_eq : kineticGainRaw D η K f g i = fun u ↦ ∑ h : Fin n, ∑ k : Fin n,
        ∫ x in D h, ∫ y in D k, η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y :=
      rfl
    rw [hraw_eq, integral_finsetSum Finset.univ fun h _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int h k]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int h k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr_u : (fun u ↦ ∫ x in D h, ∫ y in D k,
        η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y)
        =ᵐ[Measure.restrict volume (D i)]
        fun u ↦ ∫ q : ℝ × ℝ, η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 *
          (g k : ℝ → ℝ) q.2
          ∂((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      filter_upwards [(htri h k).prod_left_ae] with u hu_int
      exact (integral_prod _ hu_int).symm
    rw [integral_congr_ae hcongr_u, ← integral_prod_symm _ (htri h k),
      integral_prod _ (htri h k), integral_prod _ (htri h k).integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hD h)] with x _
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hD k)] with y _
    have hpull : (fun u ↦ η h k x y * K h k i x y u * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y) =
        fun u ↦ (η h k x y * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y) * K h k i x y u := by
      ext u; ring
    rw [hpull, integral_const_mul]; ring
  rw [totalMass_def]
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod_ijk : ∀ i : Fin n, Integrable (fun q : ℝ × ℝ ↦
      η h k q.1 q.2 * (∫ u in D i, K h k i q.1 q.2 u) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
    intro i
    have htri := integrable_gain_triple hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f g h k i
    refine htri.integral_prod_left.congr ?_
    filter_upwards with q
    have hpull : (fun u ↦ η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 *
        (g k : ℝ → ℝ) q.2) = fun u ↦ (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) *
        K h k i q.1 q.2 u := by ext u; ring
    rw [hpull, integral_const_mul]; ring
  have hiter_eq : ∀ i : Fin n,
      (∫ x in D h, ∫ y in D k, η h k x y * (∫ u in D i, K h k i x y u) *
        (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y) =
      ∫ q : ℝ × ℝ, η h k q.1 q.2 * (∫ u in D i, K h k i q.1 q.2 u) *
        (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2
        ∂((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) :=
    fun i ↦ (integral_prod _ (hprod_ijk i)).symm
  simp_rw [hiter_eq]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hprod_ijk i]
  have hsum_prod : Integrable (fun q : ℝ × ℝ ↦ ∑ i : Fin n,
      η h k q.1 q.2 * (∫ u in D i, K h k i q.1 q.2 u) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hprod_ijk i
  have hsum_eq : (fun q : ℝ × ℝ ↦ ∑ i : Fin n,
      η h k q.1 q.2 * (∫ u in D i, K h k i q.1 q.2 u) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) =
      fun q : ℝ × ℝ ↦ η h k q.1 q.2 * (∑ i : Fin n, ∫ u in D i, K h k i q.1 q.2 u) *
        (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 := by
    ext q
    calc
      ∑ i : Fin n, η h k q.1 q.2 * (∫ u in D i, K h k i q.1 q.2 u) *
          (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2
        = ∑ i : Fin n, (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) *
            (∫ u in D i, K h k i q.1 q.2 u) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) *
            (∑ i : Fin n, ∫ u in D i, K h k i q.1 q.2 u) := (Finset.mul_sum _ _ _).symm
      _ = η h k q.1 q.2 * (∑ i : Fin n, ∫ u in D i, K h k i q.1 q.2 u) *
            (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 := by ring
  rw [integral_congr_ae (Eventually.of_forall (congr_fun hsum_eq)),
    integral_prod _ (hsum_eq ▸ hsum_prod)]

/-- Balance of inflow mass and outflow mass when transition rates integrate to $1$. -/
theorem totalMass_kineticGain {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) :
    totalMass (kineticGain D η K f g) = totalMass (kineticLoss D η f g) := by
  rw [totalMass_kineticGain_eq hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass,
    totalMass_kineticLoss hD hη_meas hη_nonneg hη_bdd]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hD h)] with x hxh
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hD k)] with y hyk
  rw [hK_mass h k x hxh y hyk, mul_one]

/-- Mass balance formula for `kineticRHS` in terms of the transition kernel integrals. -/
theorem totalMass_kineticRHS_eq {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f : KineticSpace n D) :
    totalMass (kineticRHS D η K f) =
      (∑ h : Fin n, ∑ k : Fin n, ∫ x in D h, ∫ y in D k,
        η h k x y * (∑ i : Fin n, ∫ u in D i, K h k i x y u) *
          (f h : ℝ → ℝ) x * (f k : ℝ → ℝ) y) -
      (∑ h : Fin n, ∑ k : Fin n, ∫ x in D h, ∫ y in D k,
        η h k x y * (f h : ℝ → ℝ) x * (f k : ℝ → ℝ) y) := by
  rw [kineticRHS_def, totalMass_sub,
    totalMass_kineticGain_eq hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass,
    totalMass_kineticLoss hD hη_meas hη_nonneg hη_bdd]

/-- Zero total mass rate of `kineticRHS` under the transition normalization condition. -/
theorem totalMass_kineticRHS_eq_zero {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f : KineticSpace n D) :
    totalMass (kineticRHS D η K f) = 0 := by
  rw [kineticRHS_def, totalMass_sub,
    totalMass_kineticGain hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass, sub_self]

private theorem ae_integrable_gain_slice {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) (i : Fin n) :
    ∀ᵐ u ∂(Measure.restrict volume (D i)), ∀ h k : Fin n,
      Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * K h k i q.1 q.2 u * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
  rw [eventually_all]; intro h; rw [eventually_all]; intro k
  exact (integrable_gain_triple hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g h k i).prod_left_ae

/-- Norm bound $\|G(f, g)\| \le C_\eta \|f\| \|g\|$ on the transition gain operator. -/
theorem norm_kineticGain_le {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) :
    ‖kineticGain D η K f g‖ ≤ Cη * ‖f‖ * ‖g‖ := by
  let absState : KineticSpace n D → KineticSpace n D := fun w ↦ WithLp.toLp 1 fun j ↦ |w j|
  have habs_nn : ∀ w, IsNonnegState (absState w) := by
    intro w; rw [isNonnegState_iff]; intro j
    filter_upwards [Lp.coeFn_abs (w j)] with u hu; rw [Pi.zero_apply, hu]; exact abs_nonneg _
  have habs_norm : ∀ w, ‖absState w‖ = ‖w‖ := by
    intro w; simp only [kineticSpace_norm_eq, absState]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs (w j)] with u hu; simp [hu]
  have hdom : ∀ i : Fin n, ‖kineticGain D η K f g i‖ ≤
      ‖kineticGain D η K (absState f) (absState g) i‖ := by
    intro i
    rw [L1.norm_eq_integral_norm,
      ← subsystemMass_eq_norm_of_isNonnegState (isNonnegState_kineticGain hD hη_meas hη_nonneg
        hη_bdd hK_meas hK_nonneg hK_int hK_mass (habs_nn f) (habs_nn g)) i,
      subsystemMass_def]
    have hae1 := kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f g i
    have hae2 := kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass (absState f) (absState g) i
    have hslice1 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f g i
    have hslice2 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass (absState f) (absState g) i
    refine integral_mono_ae (L1.integrable_coeFn _).norm (L1.integrable_coeFn _) ?_
    filter_upwards [hae1, hae2, ae_restrict_mem (hD i), hslice1, hslice2]
      with u hu1 hu2 hui hs1 hs2
    rw [hu1, hu2, kineticGainRaw_def, kineticGainRaw_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [← integral_prod _ (hs1 h k), ← integral_prod _ (hs2 h k)]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hs1 h k).norm (hs2 h k) ?_)
    have hq_fst := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_abs (f h))
    have hq_snd := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_abs (g k))
    have hmem_fst : ∀ᵐ q : ℝ × ℝ ∂((Measure.restrict volume (D h)).prod
        (Measure.restrict volume (D k))), q.1 ∈ D h :=
      (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))).tendsto_ae (ae_restrict_mem (hD h))
    have hmem_snd : ∀ᵐ q : ℝ × ℝ ∂((Measure.restrict volume (D h)).prod
        (Measure.restrict volume (D k))), q.2 ∈ D k :=
      (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))).tendsto_ae (ae_restrict_mem (hD k))
    filter_upwards [hmem_fst, hmem_snd, hq_fst, hq_snd] with q hqh hqk hfx hgy
    dsimp only [absState]
    have hfx' : (((|f h| : SubsystemL1 D h) : ℝ → ℝ)) q.1 = |(f h : ℝ → ℝ) q.1| := hfx
    have hgy' : (((|g k| : SubsystemL1 D k) : ℝ → ℝ)) q.2 = |(g k : ℝ → ℝ) q.2| := hgy
    rw [hfx', hgy', mul_assoc (η h k q.1 q.2 * K h k i q.1 q.2 u), norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (hη_nonneg h k q.1 hqh q.2 hqk),
      Real.norm_of_nonneg (hK_nonneg h k i q.1 hqh q.2 hqk u hui),
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  calc
    ‖kineticGain D η K f g‖ = ∑ i : Fin n, ‖kineticGain D η K f g i‖ := kineticSpace_norm_eq _
    _ ≤ ∑ i : Fin n, ‖kineticGain D η K (absState f) (absState g) i‖ :=
        Finset.sum_le_sum fun i _ ↦ hdom i
    _ = ‖kineticGain D η K (absState f) (absState g)‖ := (kineticSpace_norm_eq _).symm
    _ = totalMass (kineticGain D η K (absState f) (absState g)) :=
        (totalMass_eq_norm_of_isNonnegState (isNonnegState_kineticGain hD hη_meas hη_nonneg hη_bdd
          hK_meas hK_nonneg hK_int hK_mass (habs_nn f) (habs_nn g))).symm
    _ = totalMass (kineticLoss D η (absState f) (absState g)) :=
        totalMass_kineticGain hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass _ _
    _ = ‖kineticLoss D η (absState f) (absState g)‖ :=
        totalMass_eq_norm_of_isNonnegState
          (isNonnegState_kineticLoss hD hη_meas hη_nonneg hη_bdd (habs_nn f) (habs_nn g))
    _ ≤ Cη * ‖absState f‖ * ‖absState g‖ :=
        norm_kineticLoss_le hD hη_meas hη_nonneg hη_bdd _ _
    _ = Cη * ‖f‖ * ‖g‖ := by rw [habs_norm, habs_norm]

/-- Additivity of `kineticGain` in its first argument. -/
theorem kineticGain_add_left {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f₁ f₂ g : KineticSpace n D) :
    kineticGain D η K (f₁ + f₂) g = kineticGain D η K f₁ g + kineticGain D η K f₂ g := by
  ext i : 1; apply Lp.ext
  have hadd : (((kineticGain D η K f₁ g + kineticGain D η K f₂ g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)]
      (kineticGain D η K f₁ g i : ℝ → ℝ) + (kineticGain D η K f₂ g i : ℝ → ℝ) := Lp.coeFn_add _ _
  have hs1 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f₁ g i
  have hs2 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f₂ g i
  have hs12 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass (f₁ + f₂) g i
  filter_upwards [kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass (f₁ + f₂) g i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f₁ g i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f₂ g i,
    hadd, hs1, hs2, hs12] with u hu12 hu1 hu2 huadd h_i1 h_i2 h_i12
  rw [hu12, huadd, Pi.add_apply, hu1, hu2, kineticGainRaw_def, kineticGainRaw_def,
    kineticGainRaw_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_prod _ (h_i12 h k), ← integral_prod _ (h_i1 h k),
    ← integral_prod _ (h_i2 h k), ← integral_add (h_i1 h k) (h_i2 h k)]
  have hq_fst := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
      (ν := Measure.restrict volume (D k))) (Lp.coeFn_add (f₁ h) (f₂ h))
  refine integral_congr_ae ?_
  filter_upwards [hq_fst] with q hfq
  have hfq' : (((f₁ + f₂) h : SubsystemL1 D h) : ℝ → ℝ) q.1 =
      (f₁ h : ℝ → ℝ) q.1 + (f₂ h : ℝ → ℝ) q.1 := hfq
  rw [hfq']; ring

/-- Scalar linearity of `kineticGain` in its first argument. -/
theorem kineticGain_smul_left {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (c : ℝ) (f g : KineticSpace n D) :
    kineticGain D η K (c • f) g = c • kineticGain D η K f g := by
  ext i : 1; apply Lp.ext
  have hsmul : (((c • kineticGain D η K f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (kineticGain D η K f g i : ℝ → ℝ) := Lp.coeFn_smul c _
  have hs1 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g i
  have hsc := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass (c • f) g i
  filter_upwards [kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass (c • f) g i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f g i,
    hsmul, hs1, hsc] with u hucf huf husmul h_i1 h_ic
  rw [hucf, husmul, Pi.smul_apply, smul_eq_mul, huf, kineticGainRaw_def, kineticGainRaw_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_prod _ (h_ic h k), ← integral_prod _ (h_i1 h k), ← integral_const_mul]
  have hq_fst := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
      (ν := Measure.restrict volume (D k))) (Lp.coeFn_smul c (f h))
  refine integral_congr_ae ?_
  filter_upwards [hq_fst] with q hfq
  change _ = c * _
  have hfq' : (((c • f) h : SubsystemL1 D h) : ℝ → ℝ) q.1 = c * (f h : ℝ → ℝ) q.1 := hfq
  rw [hfq']; ring

/-- Additivity of `kineticGain` in its second argument. -/
theorem kineticGain_add_right {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g₁ g₂ : KineticSpace n D) :
    kineticGain D η K f (g₁ + g₂) = kineticGain D η K f g₁ + kineticGain D η K f g₂ := by
  ext i : 1; apply Lp.ext
  have hadd : (((kineticGain D η K f g₁ + kineticGain D η K f g₂) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)]
      (kineticGain D η K f g₁ i : ℝ → ℝ) + (kineticGain D η K f g₂ i : ℝ → ℝ) := Lp.coeFn_add _ _
  have hs1 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g₁ i
  have hs2 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g₂ i
  have hs12 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f (g₁ + g₂) i
  filter_upwards [kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f (g₁ + g₂) i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f g₁ i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f g₂ i,
    hadd, hs1, hs2, hs12] with u hu12 hu1 hu2 huadd h_i1 h_i2 h_i12
  rw [hu12, huadd, Pi.add_apply, hu1, hu2, kineticGainRaw_def, kineticGainRaw_def,
    kineticGainRaw_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_prod _ (h_i12 h k), ← integral_prod _ (h_i1 h k),
    ← integral_prod _ (h_i2 h k), ← integral_add (h_i1 h k) (h_i2 h k)]
  have hq_snd := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
      (ν := Measure.restrict volume (D k))) (Lp.coeFn_add (g₁ k) (g₂ k))
  refine integral_congr_ae ?_
  filter_upwards [hq_snd] with q hgq
  have hgq' : (((g₁ + g₂) k : SubsystemL1 D k) : ℝ → ℝ) q.2 =
      (g₁ k : ℝ → ℝ) q.2 + (g₂ k : ℝ → ℝ) q.2 := hgq
  rw [hgq']; ring

/-- Scalar linearity of `kineticGain` in its second argument. -/
theorem kineticGain_smul_right {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (c : ℝ) (f g : KineticSpace n D) :
    kineticGain D η K f (c • g) = c • kineticGain D η K f g := by
  ext i : 1; apply Lp.ext
  have hsmul : (((c • kineticGain D η K f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (kineticGain D η K f g i : ℝ → ℝ) := Lp.coeFn_smul c _
  have hs1 := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f g i
  have hsc := ae_integrable_gain_slice hD hη_meas hη_nonneg hη_bdd
    hK_meas hK_nonneg hK_int hK_mass f (c • g) i
  filter_upwards [kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd
      hK_meas hK_nonneg hK_int hK_mass f (c • g) i,
    kineticGain_coeFn_ae hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f g i,
    hsmul, hs1, hsc] with u hucg hug husmul h_i1 h_ic
  rw [hucg, husmul, Pi.smul_apply, smul_eq_mul, hug, kineticGainRaw_def, kineticGainRaw_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_prod _ (h_ic h k), ← integral_prod _ (h_i1 h k), ← integral_const_mul]
  have hq_snd := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
      (ν := Measure.restrict volume (D k))) (Lp.coeFn_smul c (g k))
  refine integral_congr_ae ?_
  filter_upwards [hq_snd] with q hgq
  change _ = c * _
  have hgq' : (((c • g) k : SubsystemL1 D k) : ℝ → ℝ) q.2 = c * (g k : ℝ → ℝ) q.2 := hgq
  rw [hgq']; ring

/-- Continuous bilinear map packaging `kineticGain` on `KineticSpace n D`. -/
noncomputable def kineticGainCLM {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) (Cη : ℝ)
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1) :
    KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (kineticGain D η K)
      (kineticGain_add_left hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      (kineticGain_smul_left hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      (kineticGain_add_right hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      (kineticGain_smul_right hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass))
    Cη (norm_kineticGain_le hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)

/-- Evaluation of `kineticGainCLM` agrees with `kineticGain`. -/
@[simp, grind =]
theorem kineticGainCLM_apply {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (f g : KineticSpace n D) :
    kineticGainCLM D η K Cη hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass f g =
      kineticGain D η K f g := by rfl

/-- Finite-horizon existence, uniqueness, positivity, and mass conservation for the density-kernel
kinetic social dynamics equation on $[0, T]$ ($T > 0$). -/
theorem existsUnique_kinetic_solution_Icc {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη T : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    (hT : 0 < T) {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (kineticRHS D η K (f t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Icc 0 T, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Icc 0 T) → g 0 = f₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (kineticRHS D η K (g t)) (Set.Icc 0 T) t) →
        EqOn g f (Set.Icc 0 T) := by
  simpa only [bilinearKineticField_def, kineticGainCLM_apply, kineticRHS_def] using
    existsUnique_bilinear_kinetic_solution_Icc
      (kineticGainCLM D η K Cη hD hη_meas hη_nonneg hη_bdd
        hK_meas hK_nonneg hK_int hK_mass)
      hD hη_meas hη_nonneg hCη hη_bdd
      (fun f g hf hg ↦ isNonnegState_kineticGain hD hη_meas hη_nonneg hη_bdd
        hK_meas hK_nonneg hK_int hK_mass hf hg)
      (norm_kineticGain_le hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      (totalMass_kineticGain hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      hT hf₀_nonneg hf₀_mass

/-- Global-in-time ($t \in [0, \infty)$) existence, uniqueness, positivity, and mass conservation
for the density-kernel kinetic social dynamics equation. -/
theorem existsUnique_kinetic_solution_Ici {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hK_meas : ∀ h k i, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2))
    (hK_nonneg : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u)
    (hK_int : ∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, IntegrableOn (fun u ↦ K h k i x y u) (D i) volume)
    (hK_mass : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin n, ∫ u in D i, K h k i x y u = 1)
    {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt f (kineticRHS D η K (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt g (kineticRHS D η K (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) := by
  simpa only [bilinearKineticField_def, kineticGainCLM_apply, kineticRHS_def] using
    existsUnique_bilinear_kinetic_solution_Ici
      (kineticGainCLM D η K Cη hD hη_meas hη_nonneg hη_bdd
        hK_meas hK_nonneg hK_int hK_mass)
      hD hη_meas hη_nonneg hCη hη_bdd
      (fun f g hf hg ↦ isNonnegState_kineticGain hD hη_meas hη_nonneg hη_bdd
        hK_meas hK_nonneg hK_int hK_mass hf hg)
      (norm_kineticGain_le hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      (totalMass_kineticGain hD hη_meas hη_nonneg hη_bdd hK_meas hK_nonneg hK_int hK_mass)
      hf₀_nonneg hf₀_mass

/-! ### Explicit two-subsystem non-vacuity witness on $[0, 1]$ -/

/-- Non-vacuity witness: a genuine two-subsystem kinetic social system on $D_0 = D_1 = [0, 1]$
with state-dependent encounter rates $\eta_{hk}(x, y) = \frac{1}{2}(1 + x y)$, non-uniform
transition kernels $K_{hk}^0(x, y, u) = u$ and $K_{hk}^1(x, y, u) = 1 - u$, and initial density
$f_0 = (\tfrac{1}{2}, \tfrac{1}{2})$ satisfies all standing hypotheses and admits a unique global
$C^1$ non-negative unit-mass solution. -/
theorem exists_two_subsystem_kinetic_witness :
    let D : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
    let η : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x y ↦ (1 + x * y) / 2
    let K : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℝ :=
      fun _ _ i _ _ u ↦ if i = 0 then u else 1 - u
    ∃ f₀ : KineticSpace 2 D, IsNonnegState f₀ ∧ totalMass f₀ = 1 ∧
      ∃ f : ℝ → KineticSpace 2 D,
        ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt f (kineticRHS D η K (f t)) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
        (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) := by
  intro D η K
  have hIcc_int : ∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
  have hIcc_u : ∫ u in Set.Icc (0 : ℝ) 1, u = (1 / 2 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hmem_half : MemLp (fun _ : ℝ ↦ (1 / 2 : ℝ)) 1 (Measure.restrict volume (Set.Icc 0 1)) := by
    rw [memLp_one_iff_integrable]
    exact integrableOn_const (by simp)
  let f₀ : KineticSpace 2 D := WithLp.toLp 1 fun _ ↦ hmem_half.toLp (fun _ ↦ (1 / 2 : ℝ))
  have hf₀_nn : IsNonnegState f₀ := by
    rw [isNonnegState_iff]; intro i
    filter_upwards [hmem_half.coeFn_toLp] with u hu
    change 0 ≤ (hmem_half.toLp _ : ℝ → ℝ) u
    rw [hu]; norm_num
  have hf₀_mass : totalMass f₀ = 1 := by
    rw [totalMass_def, Fin.sum_univ_two]
    have hcomp : ∀ i : Fin 2, subsystemMass f₀ i = 1 / 2 := by
      intro i; rw [subsystemMass_def]
      have hae : (f₀ i : ℝ → ℝ) =ᵐ[Measure.restrict volume (Set.Icc 0 1)]
          fun _ ↦ (1 / 2 : ℝ) := hmem_half.coeFn_toLp
      rw [integral_congr_ae hae]; simp
    rw [hcomp 0, hcomp 1]; norm_num
  refine ⟨f₀, hf₀_nn, hf₀_mass, ?_⟩
  have hD : ∀ i : Fin 2, MeasurableSet (D i) := fun _ ↦ measurableSet_Icc
  have hη_meas : ∀ h k : Fin 2, Measurable (Function.uncurry (η h k)) := fun _ _ ↦ by fun_prop
  have hη_nn : ∀ h k : Fin 2, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y := by
    intro _ _ x hx y hy; dsimp [η]; nlinarith [hx.1, hy.1]
  have hη_bdd : ∀ h k : Fin 2, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ 1 := by
    intro _ _ x hx y hy; dsimp [η]
    have hxy : x * y ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  have hK_meas : ∀ h k i : Fin 2, Measurable (fun p : ℝ × ℝ × ℝ ↦ K h k i p.1 p.2.1 p.2.2) := by
    intro _ _ i; dsimp [K]; split_ifs <;> fun_prop
  have hK_nn : ∀ h k i : Fin 2, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u := by
    intro _ _ i _ _ _ _ u hu; dsimp [K]; split_ifs <;> linarith [hu.1, hu.2]
  have hK_int : ∀ h k i : Fin 2, ∀ x ∈ D h, ∀ y ∈ D k,
      IntegrableOn (fun u ↦ K h k i x y u) (D i) volume := by
    intro _ _ i _ _ _ _; dsimp [K, D]
    split_ifs
    · exact continuous_id.continuousOn.integrableOn_Icc
    · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hK_mass : ∀ h k : Fin 2, ∀ x ∈ D h, ∀ y ∈ D k,
      ∑ i : Fin 2, ∫ u in D i, K h k i x y u = 1 := by
    intro _ _ _ _ _ _
    rw [Fin.sum_univ_two]
    dsimp [K, D]
    have hu1 : ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) = (1 / 2 : ℝ) := by
      have hsub : (∫ u in Set.Icc (0 : ℝ) 1, (1 - u)) =
          (∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ)) - ∫ u in Set.Icc (0 : ℝ) 1, u :=
        integral_sub (μ := Measure.restrict volume (Set.Icc (0 : ℝ) 1))
          (integrableOn_const (by simp)) continuous_id.continuousOn.integrableOn_Icc
      rw [hsub, hIcc_int, hIcc_u]; norm_num
    rw [hIcc_u, hu1]; norm_num
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5, _⟩ :=
    existsUnique_kinetic_solution_Ici hD hη_meas hη_nn zero_lt_one hη_bdd
      hK_meas hK_nn hK_int hK_mass hf₀_nn hf₀_mass
  exact ⟨f, hf1, hf2, hf3, hf4, hf5⟩

end Papers.arxiv_2512_10027
