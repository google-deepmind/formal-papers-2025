module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2502_00768.AnalyticRatio
public import Papers.arxiv_2502_00768.Examples

import TauCeti.RingTheory.Derivation.Basic

/-!
# Algebraic Independence of $E$- and $G$-Functions and Their Derivatives over $E_K$ and $E_p$

Formalization of Sections 1, 2, and 3 of `arXiv:2502.00768v3`:
- Differential-algebra embedding $E_K \hookrightarrow \mathcal{A}_K$, Christol's field property for
  $\mathcal{A}_K$ over finite extensions $K / \mathbb{Q}_p$, and integral formal power-series
  embeddings `psToAmiceK`, `psToAmiceKUnit`, and `psToAmicePUnit`.
- Ingleton Hahn-Banach descent of algebraic independence (`algebraicIndependent_ep_iff_ek`): a
  family in $\mathcal{A}_K$ is algebraically independent over $E_p$ if and only if it is
  algebraically independent over $E_K$.
- **Theorem 6** (`theo_Kolchin`): Kolchin's algebraic dependence theorem for exponential units in
  differential integral domains and its specialization to $(E_K, \mathcal{A}_K, \frac{d}{dz})$.
- **Theorem 3** (`theo_alg_ind`): multiplicative $E_{0, K}$-power-product criterion for algebraic
  dependence of $f_1, \ldots, f_m \in \mathcal{M}\mathcal{F}(K)$ over $E_K$.
- **Lemma 1** (`lemm_derivatives`) and **Theorem 4** (`theo_derivatives`): $f(z)/f^{(r)}(z)
  \in E_K \setminus \{0\}$ and equivalence (`List.TFAE`) of algebraic dependence for arbitrary
  orders of derivatives over $E_K$.
- **Theorem 1** (`theo_weak_analytic`) and **Theorem 2** (`theo_main`): the main $p$-adic
  analyticity and algebraic-independence criteria over $E_p$ for totally ramified extensions
  $K / \mathbb{Q}_p$, together with concrete instantiations for $\mathbb{Q}_p$ and Dwork's
  exponential $E$-function $\exp(\pi_p z) \in \mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$.

## Source correspondence

- `arXiv:2502.00768v3`, Theorem 1 (`theo_weak_analytic`: `memMF_weak_analytic_Ep`),
  Theorem 2 (`theo_main`: `not_algebraicIndependent_Ep_iff_of_memMF`,
  `not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF`, `memMF_main_Ep`),
  Theorem 3 (`theo_alg_ind`: `not_algebraicIndependent_EK_iff_of_memMF`,
  `algebraicIndependent_EK_iff_of_memMF`),
  Theorem 4 (`theo_derivatives`: `memMF_derivatives_tfae_EK`),
  Theorem 6 (`theo_Kolchin`: `kolchin_exponential_units`, `kolchin_amiceK_units`),
  Lemma 1 (`lemm_derivatives`: `exists_e0k_iterate_derivative_eq_mul`,
  `memMF_div_iterate_derivative_mem_EK`), and Section 2.4 (`dworkExpSeries` specialization:
  `not_algebraicIndependent_Ep_iterate_derivative_dworkExpSeries`).

## Formalization notes

None in Sections 1–3 (Theorem 1.2(ii) holds unconditionally even when an iterated derivative
vanishes, because a formal power series in characteristic $0$ with vanishing $k_0$-th derivative is
a polynomial and hence already lies in $E_{0, K} \subseteq E_p$).
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

/-! ### 1. Differential algebra $E_K \to \mathcal{A}_K$, units of $\mathcal{A}_K$, and power-series
embeddings -/

/-- Canonical `Algebra` structure on `AmiceRing L` over `AnalyticElement L` induced by the
isometric inclusion `AnalyticElement.toAmice`. -/
noncomputable scoped instance instAlgebraAnalyticElementAmiceRing
    {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] :
    Algebra (AnalyticElement L) (AmiceRing L) :=
  AnalyticElement.toAmice.toRingHom.toAlgebra

@[simp] theorem algebraMap_analyticElement_amiceRing_apply
    {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (g : AnalyticElement L) :
    algebraMap (AnalyticElement L) (AmiceRing L) g = AnalyticElement.toAmice g := by
  rfl

/-- Over a finite extension $K / \mathbb{Q}_p$, an element of $\mathcal{A}_K$ is a unit if and only
if it is nonzero (since $K$ has discrete valuation, every series attains its Gauss norm). -/
theorem isUnit_amiceK_iff_ne_zero (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    (f : AmiceK p K) :
    IsUnit f ↔ f ≠ 0 :=
  ⟨IsUnit.ne_zero, fun hf ↦
    (AmiceRing.isUnit_iff_exists_norm_coeff_eq_norm f).mpr
      ⟨hf, exists_norm_coeff_eq_norm_amiceK p K hf⟩⟩

/-- Over a finite extension $K / \mathbb{Q}_p$, proportional formal derivatives
$\partial x \cdot y = x \cdot \partial y$ ($y \ne 0$) in $\mathcal{A}_K$ force $x = b y$ for a
constant $b \in K \subseteq E_K$. -/
theorem amiceK_proportional_deriv_mem_EK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    (x y : AmiceK p K) (hy : y ≠ 0) (hxy : AmiceRing.deriv x * y = x * AmiceRing.deriv y) :
    ∃ b : EK p K, x = algebraMap (EK p K) (AmiceK p K) b * y := by
  obtain ⟨u, rfl⟩ := (isUnit_amiceK_iff_ne_zero p K y).mpr hy
  let q : AmiceK p K := x * ↑u⁻¹
  have hxq : x = q * (u : AmiceK p K) := by
    dsimp only [q]; rw [mul_assoc, Units.inv_mul, mul_one]
  have hd := congrArg AmiceRing.deriv hxq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have hz : (u : AmiceK p K) * ((u : AmiceK p K) * AmiceRing.deriv q) = 0 := by
    calc (u : AmiceK p K) * ((u : AmiceK p K) * AmiceRing.deriv q)
        = (q * AmiceRing.deriv (u : AmiceK p K) +
            (u : AmiceK p K) * AmiceRing.deriv q) * (u : AmiceK p K) -
          (q * (u : AmiceK p K)) * AmiceRing.deriv (u : AmiceK p K) := by
            rw [add_mul, mul_assoc q, mul_comm (AmiceRing.deriv _) (u : AmiceK p K),
              ← mul_assoc q, add_sub_cancel_left, mul_right_comm, mul_assoc]
      _ = AmiceRing.deriv x * (u : AmiceK p K) - x * AmiceRing.deriv (u : AmiceK p K) := by
            rw [← hd, ← hxq]
      _ = 0 := sub_eq_zero.mpr hxy
  have hdq : AmiceRing.deriv q = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy)).resolve_left hy
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  obtain ⟨c, hc⟩ := (AmiceRing.deriv_eq_zero_iff q).mp hdq
  refine ⟨algebraMap K (EK p K) c, ?_⟩
  rw [algebraMap_analyticElement_amiceRing_apply, AlgHom.commutes, hc, ← hxq]

/-- Iterated formal derivatives preserve $\mathcal{O}_K$-integrality of power-series
coefficients. -/
theorem norm_coeff_iterate_derivative_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) (r m : ℕ) :
    ‖PowerSeries.coeff m ((PowerSeries.derivative)^[r] f)‖ ≤ 1 := by
  induction r generalizing m with
  | zero => exact hf m
  | succ r ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative,
      show ((m : K) + 1) = ((m + 1 : ℕ) : K) by push_cast; rfl, norm_mul]
    exact (mul_le_mul (ih (m + 1)) (IsUltrametricDist.norm_natCast_le_one K (m + 1))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Canonical Amice series in $\mathcal{A}_K$ attached to an integral formal power series
$f \in \mathcal{O}_K⟦X⟧$. -/
noncomputable def psToAmiceK (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] (f : K⟦X⟧) (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) : AmiceK p K :=
  AmiceRing.ofBoundedPowerSeries
    ⟨f, PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨1, Set.forall_mem_range.mpr hf⟩⟩

@[simp] theorem coeff_psToAmiceK_natCast (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] (f : K⟦X⟧)
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) (m : ℕ) :
    (psToAmiceK p f hf).coeff m = f.coeff m :=
  AmiceRing.coeff_ofBoundedPowerSeries_natCast _ m

theorem coeff_psToAmiceK_of_neg (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] (f : K⟦X⟧) (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1)
    {n : ℤ} (hn : n < 0) :
    (psToAmiceK p f hf).coeff n = 0 :=
  AmiceRing.coeff_ofBoundedPowerSeries_of_neg _ hn

theorem psToAmiceK_injective (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {f g : K⟦X⟧} {hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1}
    {hg : ∀ m : ℕ, ‖PowerSeries.coeff m g‖ ≤ 1}
    (h : psToAmiceK p f hf = psToAmiceK p g hg) : f = g :=
  PowerSeries.ext fun m ↦ by
    simpa only [coeff_psToAmiceK_natCast] using congrArg (fun x : AmiceK p K ↦ x.coeff m) h

theorem psToAmiceK_one (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (h1 : ∀ m : ℕ, ‖PowerSeries.coeff m (1 : K⟦X⟧)‖ ≤ 1) :
    psToAmiceK p (1 : K⟦X⟧) h1 = 1 :=
  AmiceRing.ext fun n ↦ by
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn, coeff_psToAmiceK_natCast, PowerSeries.coeff_one,
        AmiceRing.coeff_one]
      rcases n.toNat with _ | k <;> rfl
    · rw [coeff_psToAmiceK_of_neg p _ h1 (not_le.mp hn), AmiceRing.coeff_one,
        ite_eq_right (by omega)]

theorem psToAmiceK_mul (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f g : K⟦X⟧} (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1)
    (hg : ∀ m : ℕ, ‖PowerSeries.coeff m g‖ ≤ 1)
    (hfg : ∀ m : ℕ, ‖PowerSeries.coeff m (f * g)‖ ≤ 1) :
    psToAmiceK p (f * g) hfg = psToAmiceK p f hf * psToAmiceK p g hg := by
  dsimp only [psToAmiceK]
  rw [← map_mul]; congr 1

theorem deriv_psToAmiceK (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] (f : K⟦X⟧) (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) :
    AmiceRing.deriv (psToAmiceK p f hf) =
      psToAmiceK p (PowerSeries.derivative f) (norm_coeff_iterate_derivative_le_one hf 1) := by
  dsimp only [psToAmiceK]
  obtain ⟨G, hG, hderiv⟩ := AmiceRing.deriv_ofBoundedPowerSeries
    ⟨f, PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨1, Set.forall_mem_range.mpr hf⟩⟩
  rw [hderiv]; congr 1; exact Subtype.ext hG

/-- Compatibility of `algebraMap K ℂ_[p]` with the $p$-adic norm. -/
theorem norm_algebraMap_padicComplex_eq (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (x : K) :
    ‖algebraMap K ℂ_[p] x‖ = ‖x‖ :=
  norm_coe_padicComplex p K x

/-- Compatibility of `psToAmiceK` and `psToAmiceP` under the canonical embedding
$\mathcal{A}_K \hookrightarrow \mathcal{A}_p$. -/
theorem map_psToAmiceK (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] (f : K⟦X⟧) (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) :
    AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
        (psToAmiceK p f hf) =
      psToAmiceP p f hf :=
  AmiceRing.ext fun n ↦ by
    rw [AmiceRing.coeff_map]
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn, coeff_psToAmiceK_natCast, coeff_psToAmiceP_natCast]; rfl
    · rw [coeff_psToAmiceK_of_neg p f hf (not_le.mp hn),
        coeff_psToAmiceP_of_neg p f hf (not_le.mp hn), map_zero]

theorem psToAmiceK_e0kToPS (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (g : E0K p K)
    (hg : ∀ m : ℕ, ‖PowerSeries.coeff m (e0kToPS p K g)‖ ≤ 1) :
    psToAmiceK p (e0kToPS p K g) hg = algebraMap (EK p K) (AmiceK p K) (g : EK p K) :=
  AmiceRing.ext fun n ↦ by
    rw [algebraMap_analyticElement_amiceRing_apply]
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn, coeff_psToAmiceK_natCast, coeff_e0kToPS,
        AnalyticElement.toAmice_apply]
    · rw [coeff_psToAmiceK_of_neg p _ hg (not_le.mp hn),
        (mem_E0K_iff p K g.1).mp g.2 n (not_le.mp hn)]

/-- Open-disc Mittag-Leffler criterion for integral formal power series:
$f \in \mathcal{O}_K⟦X⟧$ belongs to $E_{0, K}$ if and only if its canonical image in
$\mathcal{A}_K$ belongs to $E_K$. -/
theorem mem_range_e0kToPS_iff_psToAmiceK_mem_EK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {f : K⟦X⟧}
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) :
    f ∈ Set.range (e0kToPS p K) ↔
      psToAmiceK p f hf ∈ Set.range (algebraMap (EK p K) (AmiceK p K)) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(g : EK p K), ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · subst hg; exact (psToAmiceK_e0kToPS p K g hf).symm
  · have hg_E0 : g ∈ E0K p K := (mem_E0K_iff p K g).mpr fun n hn ↦ by
      rw [← algebraMap_analyticElement_amiceRing_apply, hg]
      exact coeff_psToAmiceK_of_neg p f hf hn
    refine ⟨⟨g, hg_E0⟩, PowerSeries.ext fun m ↦ ?_⟩
    rw [coeff_e0kToPS, ← AnalyticElement.toAmice_apply,
      ← algebraMap_analyticElement_amiceRing_apply, hg, coeff_psToAmiceK_natCast]

/-- Canonical unit in $K⟦X⟧^\times$ attached to a normalized integral series
$f \in 1 + z \mathcal{O}_K⟦z⟧$. -/
noncomputable def inOneAddZIntUnit {K : Type*} [NormedField K]
    {f : K⟦X⟧} (hf : InOneAddZInt K f) : K⟦X⟧ˣ where
  val := f
  inv := invOneAddZ hf.inOneAddZ
  val_inv := mul_invOneAddZ hf.inOneAddZ
  inv_val := invOneAddZ_mul hf.inOneAddZ

@[simp] theorem val_inOneAddZIntUnit {K : Type*} [NormedField K]
    {f : K⟦X⟧} (hf : InOneAddZInt K f) :
    (inOneAddZIntUnit hf : K⟦X⟧) = f := by rfl

@[simp] theorem val_inv_inOneAddZIntUnit {K : Type*} [NormedField K]
    {f : K⟦X⟧} (hf : InOneAddZInt K f) :
    (↑(inOneAddZIntUnit hf)⁻¹ : K⟦X⟧) = invOneAddZ hf.inOneAddZ := by rfl

private lemma inOneAddZInt_one (K : Type*) [NormedField K] :
    InOneAddZInt K (1 : K⟦X⟧) :=
  (inOneAddZInt_def K 1).mpr ⟨map_one _, fun m ↦ by
    by_cases hm : m = 0 <;> simp [PowerSeries.coeff_one, hm]⟩

/-- Canonical unit in $\mathcal{A}_K^\times$ attached to $f \in 1 + z \mathcal{O}_K⟦z⟧$. -/
noncomputable def psToAmiceKUnit (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) : (AmiceK p K)ˣ where
  val := psToAmiceK p f (((inOneAddZInt_def K f).mp hf).2)
  inv := psToAmiceK p (invOneAddZ hf.inOneAddZ)
    (((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ hf)).2)
  val_inv := by
    let h1 := ((inOneAddZInt_def K 1).mp (inOneAddZInt_one K)).2
    rw [← psToAmiceK_mul p _ _ (by rw [mul_invOneAddZ]; exact h1)]
    simpa only [mul_invOneAddZ] using psToAmiceK_one p K h1
  inv_val := by
    let h1 := ((inOneAddZInt_def K 1).mp (inOneAddZInt_one K)).2
    rw [← psToAmiceK_mul p _ _ (by rw [invOneAddZ_mul]; exact h1)]
    simpa only [invOneAddZ_mul] using psToAmiceK_one p K h1

@[simp] theorem val_psToAmiceKUnit (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) :
    (psToAmiceKUnit p hf : AmiceK p K) = psToAmiceK p f (((inOneAddZInt_def K f).mp hf).2) := by
  rfl

@[simp] theorem val_inv_psToAmiceKUnit (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) :
    (↑(psToAmiceKUnit p hf)⁻¹ : AmiceK p K) =
      psToAmiceK p (invOneAddZ hf.inOneAddZ)
        (((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ hf)).2) := by
  rfl

/-- Canonical unit in $\mathcal{A}_p^\times$ attached to $f \in 1 + z \mathcal{O}_K⟦z⟧$. -/
noncomputable def psToAmicePUnit (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) : (AmiceP p)ˣ :=
  Units.map (AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)).toMonoidHom
    (psToAmiceKUnit p hf)

@[simp] theorem val_psToAmicePUnit (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) :
    (psToAmicePUnit p hf : AmiceP p) = psToAmiceP p f (((inOneAddZInt_def K f).mp hf).2) :=
  map_psToAmiceK p f (((inOneAddZInt_def K f).mp hf).2)

private lemma inOneAddZInt_pow {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} (hf : InOneAddZInt K f) (k : ℕ) : InOneAddZInt K (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact inOneAddZInt_one K
  | succ k ih => rw [pow_succ]; exact ih.mul hf

/-- Integer-exponent products of series in $1 + z \mathcal{O}_K⟦z⟧$ remain in
$1 + z \mathcal{O}_K⟦z⟧$. -/
theorem inOneAddZInt_prod_zpow {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} (s : Finset ι) {f : ι → K⟦X⟧} (hf : ∀ i : ι, InOneAddZInt K (f i))
    (a : ι → ℤ) :
    InOneAddZInt K ((∏ i ∈ s, inOneAddZIntUnit (hf i) ^ a i : K⟦X⟧ˣ) : K⟦X⟧) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Units.val_one]; exact inOneAddZInt_one K
  | cons i t hit ih =>
    rw [Finset.prod_cons, Units.val_mul]
    refine InOneAddZInt.mul ?_ ih
    rcases Int.eq_nat_or_neg (a i) with ⟨k, hk | hk⟩
    · rw [hk, zpow_natCast, Units.val_pow_eq_pow_val, val_inOneAddZIntUnit]
      exact inOneAddZInt_pow (hf i) k
    · rw [hk, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        val_inv_inOneAddZIntUnit]
      exact inOneAddZInt_pow (inOneAddZInt_invOneAddZ (hf i)) k

private lemma psToAmiceK_pow (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {f : K⟦X⟧} (hf : InOneAddZInt K f) (k : ℕ) :
    psToAmiceK p (f ^ k) (((inOneAddZInt_def K _).mp (inOneAddZInt_pow hf k)).2) =
      (psToAmiceK p f (((inOneAddZInt_def K f).mp hf).2)) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact psToAmiceK_one p K (((inOneAddZInt_def K 1).mp (inOneAddZInt_one K)).2)
  | succ k ih =>
    simp only [pow_succ]
    rw [psToAmiceK_mul p (((inOneAddZInt_def K _).mp (inOneAddZInt_pow hf k)).2)
      (((inOneAddZInt_def K f).mp hf).2), ih]

/-- `psToAmiceK` sends formal-power-series integer-exponent products to Amice-unit products. -/
theorem psToAmiceK_prod_zpow (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {ι : Type*} (s : Finset ι) {f : ι → K⟦X⟧}
    (hf : ∀ i : ι, InOneAddZInt K (f i)) (a : ι → ℤ) :
    psToAmiceK p ((∏ i ∈ s, inOneAddZIntUnit (hf i) ^ a i : K⟦X⟧ˣ) : K⟦X⟧)
        (((inOneAddZInt_def K _).mp (inOneAddZInt_prod_zpow s hf a)).2) =
      ((∏ i ∈ s, psToAmiceKUnit p (hf i) ^ a i : (AmiceK p K)ˣ) : AmiceK p K) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Units.val_one]
    exact psToAmiceK_one p K (((inOneAddZInt_def K 1).mp (inOneAddZInt_one K)).2)
  | cons i t hit ih =>
    have hfactor : InOneAddZInt K ((inOneAddZIntUnit (hf i) ^ a i : K⟦X⟧ˣ) : K⟦X⟧) := by
      simpa only [Finset.prod_singleton] using inOneAddZInt_prod_zpow {i} hf a
    simp only [Finset.prod_cons, Units.val_mul]
    rw [psToAmiceK_mul p (((inOneAddZInt_def K _).mp hfactor).2)
      (((inOneAddZInt_def K _).mp (inOneAddZInt_prod_zpow t hf a)).2), ih]
    congr 1
    rcases Int.eq_nat_or_neg (a i) with ⟨k, hk | hk⟩
    · simp only [hk, zpow_natCast, Units.val_pow_eq_pow_val, val_inOneAddZIntUnit,
        val_psToAmiceKUnit]
      exact psToAmiceK_pow p (hf i) k
    · simp only [hk, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        val_inv_inOneAddZIntUnit, val_inv_psToAmiceKUnit]
      exact psToAmiceK_pow p (inOneAddZInt_invOneAddZ (hf i)) k

/-- `psToAmiceP` sends formal-power-series integer-exponent products to $\mathcal{A}_p^\times$
products. -/
theorem psToAmiceP_prod_zpow (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {ι : Type*} (s : Finset ι) {f : ι → K⟦X⟧}
    (hf : ∀ i : ι, InOneAddZInt K (f i)) (a : ι → ℤ) :
    psToAmiceP p ((∏ i ∈ s, inOneAddZIntUnit (hf i) ^ a i : K⟦X⟧ˣ) : K⟦X⟧)
        (((inOneAddZInt_def K _).mp (inOneAddZInt_prod_zpow s hf a)).2) =
      ((∏ i ∈ s, psToAmicePUnit p (hf i) ^ a i : (AmiceP p)ˣ) : AmiceP p) := by
  rw [← map_psToAmiceK, psToAmiceK_prod_zpow]
  simp only [psToAmicePUnit, ← map_zpow, ← map_prod, Units.coe_map]
  rfl

/-! ### 2. Ingleton Hahn-Banach descent of algebraic independence from $E_p$ to $E_K$ -/

private lemma map_aeval_ekToEp (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {ι : Type*} (x : ι → AmiceK p K) (P : MvPolynomial ι (EK p K)) :
    AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
        (MvPolynomial.aeval x P) =
      MvPolynomial.aeval
        (fun i ↦
          AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K) (x i))
        (MvPolynomial.map (ekToEp p K) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      algebraMap_analyticElement_amiceRing_apply, algebraMap_analyticElement_amiceRing_apply,
      toAmice_ekToEp]
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X q i hq => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hq]

private lemma finsupp_prod_map_amice (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {ι : Type*} (x : ι → AmiceK p K) (e : ι →₀ ℕ) :
    e.prod (fun i k ↦
        (AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K) (x i)) ^ k) =
      AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
        (e.prod fun i k ↦ x i ^ k) := by
  dsimp only [Finsupp.prod]
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ _ _).symm

private lemma amiceDescend_aeval_ep (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (φ : ℂ_[p] →L[K] K) {ι : Type*} (x : ι → AmiceK p K)
    (Q : MvPolynomial ι (Ep p)) :
    amiceDescend p K φ
        (MvPolynomial.aeval
          (fun i ↦
            AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K) (x i)) Q) =
      MvPolynomial.aeval x
        (∑ e ∈ Q.support, MvPolynomial.monomial e (analyticDescend p K φ (Q.coeff e))) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, finsupp_prod_map_amice p K x e,
    algebraMap_analyticElement_amiceRing_apply, algebraMap_analyticElement_amiceRing_apply,
    AnalyticElement.toAmice_apply, amiceDescend_mul_map p K φ (Q.coeff e).val _,
    toAmice_analyticDescend p K φ (Q.coeff e), AnalyticElement.toAmice_apply]

/-- **Descent of algebraic independence from $E_p$ to $E_K$**: over a finite extension
$K / \mathbb{Q}_p$ inside $\mathbb{C}_p$, a family in $\mathcal{A}_K$ is algebraically independent
over $E_p$ (after extension to $\mathcal{A}_p$) if and only if it is algebraically independent over
$E_K$. -/
theorem algebraicIndependent_ep_iff_ek (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    {ι : Type*} (x : ι → AmiceK p K) :
    AlgebraicIndependent (Ep p)
        (fun i ↦
          AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K) (x i)) ↔
      AlgebraicIndependent (EK p K) x := by
  classical
  constructor
  · intro hEp
    refine algebraicIndependent_iff.mpr fun P hP ↦ ?_
    have hmap0 : MvPolynomial.aeval
        (fun i ↦
          AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K) (x i))
        (MvPolynomial.map (ekToEp p K) P) = 0 := by
      rw [← map_aeval_ekToEp p K x P, hP, map_zero]
    have hP_map0 := algebraicIndependent_iff.mp hEp _ hmap0
    refine MvPolynomial.ext P 0 fun e ↦ ekToEp_injective p K ?_
    rw [← MvPolynomial.coeff_map, hP_map0]
    simp
  · intro hEK
    refine algebraicIndependent_iff.mpr fun Q hQ ↦ ?_
    by_contra hQ_ne
    obtain ⟨e₀, he₀_ne⟩ : ∃ e₀ : ι →₀ ℕ, Q.coeff e₀ ≠ 0 := by
      by_contra! hall
      exact hQ_ne (MvPolynomial.ext Q 0 fun e ↦ by simp [hall e])
    obtain ⟨n₀, hn₀_ne⟩ : ∃ n₀ : ℤ, (Q.coeff e₀).val.coeff n₀ ≠ 0 := by
      by_contra! hall; exact he₀_ne (AnalyticElement.ext (AmiceRing.ext hall))
    let c₀ : ℂ_[p] := (Q.coeff e₀).val.coeff n₀
    obtain ⟨φ, -, hφ_unit⟩ := exists_continuousLinearMap_isUnit_det_map p K
      (Matrix.of fun (_ _ : Fin 1) ↦ c₀)
      (by rw [Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr hn₀_ne)
    have hφ_ne : φ c₀ ≠ 0 := by
      rw [Matrix.det_fin_one, Matrix.map_apply, Matrix.of_apply] at hφ_unit
      exact hφ_unit.ne_zero
    let Q_K : MvPolynomial ι (EK p K) :=
      ∑ e ∈ Q.support, MvPolynomial.monomial e (analyticDescend p K φ (Q.coeff e))
    have hQK_ev : MvPolynomial.aeval x Q_K = 0 := by
      dsimp only [Q_K]
      rw [← amiceDescend_aeval_ep p K φ x Q, hQ, map_zero]
    have hQK_zero := algebraicIndependent_iff.mp hEK Q_K hQK_ev
    have hc_zero : Q_K.coeff e₀ = 0 := by simp [hQK_zero]
    have hc_eq : Q_K.coeff e₀ = analyticDescend p K φ (Q.coeff e₀) := by
      dsimp only [Q_K]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq', ite_eq_left (MvPolynomial.mem_support_iff.mpr he₀_ne)]
    rw [hc_eq] at hc_zero
    exact hφ_ne (by simpa only [coeff_val_analyticDescend, AnalyticElement.val_zero,
      AmiceRing.coeff_zero] using congrArg (fun g : EK p K ↦ g.val.coeff n₀) hc_zero)

/-! ### 3. Kolchin's theorem (`theo_Kolchin`) and Theorem 2.3 (`theo_alg_ind`) -/

private lemma kolchin_deriv_prod_pow {C B R ι : Type*} [CommSemiring C] [Field B] [CommRing R]
    [Algebra C R] [Algebra B R] [Fintype ι] (D_R : Derivation C R R)
    (f : ι → Rˣ) (a : ι → B) (ha : ∀ i : ι, D_R (f i : R) = algebraMap B R (a i) * (f i : R))
    (e : ι →₀ ℕ) :
    D_R (∏ i : ι, (f i : R) ^ e i) =
      algebraMap B R (∑ i : ι, (e i : B) * a i) * ∏ i : ι, (f i : R) ^ e i := by
  classical
  rw [D_R.leibniz_prod Finset.univ (fun i ↦ (f i : R) ^ e i)]
  have hterm : ∀ j ∈ Finset.univ,
      (∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) • D_R ((f j : R) ^ e j) =
        algebraMap B R ((e j : B) * a j) * ∏ i : ι, (f i : R) ^ e i := fun j hj ↦ by
    rw [smul_eq_mul, D_R.leibniz_pow]
    rcases Nat.eq_zero_or_pos (e j) with hej | hej
    · simp [hej]
    · have hpow : (f j : R) ^ (e j - 1) * (f j : R) = (f j : R) ^ e j := by
        rw [← pow_succ, Nat.sub_add_cancel hej]
      rw [ha j, smul_eq_mul, nsmul_eq_mul, ← _root_.map_natCast (algebraMap B R) (e j)]
      calc
        (∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) *
            (algebraMap B R (e j : B) *
              ((f j : R) ^ (e j - 1) * (algebraMap B R (a j) * (f j : R))))
            = algebraMap B R ((e j : B) * a j) *
                ((f j : R) ^ (e j - 1) * (f j : R) *
                  ∏ i ∈ Finset.univ.erase j, (f i : R) ^ e i) := by rw [map_mul]; ring
        _ = algebraMap B R ((e j : B) * a j) * ∏ i : ι, (f i : R) ^ e i := by
              rw [hpow, Finset.mul_prod_erase Finset.univ (fun i ↦ (f i : R) ^ e i) hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]

private lemma kolchin_aeval_monomial_units {B R ι : Type*} [Field B] [CommRing R] [Algebra B R]
    [Fintype ι] (f : ι → Rˣ) (e : ι →₀ ℕ) (b : B) :
    MvPolynomial.aeval (fun i : ι ↦ (f i : R)) (MvPolynomial.monomial e b) =
      algebraMap B R b * ∏ i : ι, (f i : R) ^ e i := by
  rw [MvPolynomial.aeval_monomial, e.prod_fintype _ fun _ ↦ pow_zero _]

private lemma kolchin_isUnit_prod_pow {R ι : Type*} [CommRing R] [Fintype ι]
    (f : ι → Rˣ) (e : ι →₀ ℕ) : IsUnit (∏ i : ι, (f i : R) ^ e i) := by
  have hcoe : ((∏ i : ι, f i ^ e i : Rˣ) : R) = ∏ i : ι, (f i : R) ^ e i := by
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  exact hcoe ▸ Units.isUnit _

private lemma kolchin_not_algebraicIndependent_of_prod_zpow {B R ι : Type*} [Field B] [CommRing R]
    [Algebra B R] [Fintype ι] (f : ι → Rˣ) {a : ι → ℤ} (ha : a ≠ 0)
    (hb : ((∏ i : ι, f i ^ a i : Rˣ) : R) ∈ Set.range (algebraMap B R)) :
    ¬ AlgebraicIndependent B (fun i : ι ↦ (f i : R)) := by
  classical
  obtain ⟨b, hb_eq⟩ := hb
  let pos : ι → ℕ := fun i ↦ (a i).toNat
  let neg : ι → ℕ := fun i ↦ (-a i).toNat
  have hsplit : ∀ i : ι, a i + (neg i : ℤ) = (pos i : ℤ) := fun i ↦ by dsimp only [pos, neg]; omega
  have hprod_units : (∏ i : ι, f i ^ a i) * (∏ i : ι, f i ^ neg i) = ∏ i : ι, f i ^ pos i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (f i) (neg i), ← zpow_natCast (f i) (pos i), ← zpow_add, hsplit i]
  have hprod_R : algebraMap B R b * ∏ i : ι, (f i : R) ^ neg i = ∏ i : ι, (f i : R) ^ pos i := by
    have hcoe := congrArg (fun u : Rˣ ↦ (u : R)) hprod_units
    simpa only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, hb_eq] using hcoe
  let epos : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm pos
  let eneg : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm neg
  have he_ne : epos ≠ eneg := by
    intro heq
    have hfun : pos = neg := Finsupp.equivFunOnFinite.symm.injective heq
    apply ha; funext i
    have hpi : pos i = neg i := congrFun hfun i
    have hs := hsplit i; simp only [Pi.zero_apply]; omega
  let P : MvPolynomial ι B := MvPolynomial.monomial epos 1 - MvPolynomial.monomial eneg b
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial ι B ↦ p.coeff epos) h0
    simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
      AddMonoidAlgebra.coeff_zero] at hc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm he_ne, sub_zero] at hc
    exact one_ne_zero hc
  have hP_aeval : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 := by
    simp only [P, map_sub, kolchin_aeval_monomial_units, map_one, one_mul]
    exact sub_eq_zero.mpr (by simpa [epos, eneg] using hprod_R.symm)
  intro hind
  exact hP_ne (hind.eq_zero_of_aeval_eq_zero P hP_aeval)

/-- **Theorem 6** (`theo_Kolchin`, `arXiv:2502.00768v3`, lines 469–475):
Kolchin's algebraic dependence theorem for exponential units in a differential integral domain
$(R, D_R)$ extending a differential field $(B, D_B)$. -/
theorem kolchin_exponential_units {C B R : Type*} [CommSemiring C] [Field B] [CommRing R]
    [IsDomain R] [Algebra C B] [Algebra C R] [Algebra B R]
    (D_B : Derivation C B B) (D_R : Derivation C R R)
    (hDB : ∀ b : B, D_R (algebraMap B R b) = algebraMap B R (D_B b))
    (hconst : ∀ x y : R, y ≠ 0 → D_R x * y = x * D_R y → ∃ b : B, x = algebraMap B R b * y)
    {ι : Type*} [Fintype ι] (f : ι → Rˣ)
    (hf_dlog : ∀ i : ι, ∃ b : B, D_R (f i : R) = algebraMap B R b * (f i : R)) :
    ¬ AlgebraicIndependent B (fun i : ι ↦ (f i : R)) ↔
      ∃ a : ι → ℤ, a ≠ 0 ∧ ((∏ i : ι, f i ^ a i : Rˣ) : R) ∈ Set.range (algebraMap B R) := by
  classical
  refine ⟨fun hdep ↦ ?_, fun ⟨a, ha, hb⟩ ↦
    kolchin_not_algebraicIndependent_of_prod_zpow f ha hb⟩
  have hnonzero_poly : ∃ P : MvPolynomial ι B,
      P ≠ 0 ∧ MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 := by
    by_contra! hall
    exact hdep (algebraicIndependent_iff.mpr fun P hP ↦ by_contra fun hne ↦ hall P hne hP)
  let S : ℕ → Prop := fun n ↦
    ∃ P : MvPolynomial ι B, P ≠ 0 ∧ MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P = 0 ∧
      P.support.card = n
  have hex : ∃ n : ℕ, S n := by
    obtain ⟨P₀, hP₀_ne, hP₀_ev⟩ := hnonzero_poly
    exact ⟨P₀.support.card, P₀, hP₀_ne, hP₀_ev, rfl⟩
  obtain ⟨P, hP_ne, hP_ev, hP_card⟩ := Nat.find_spec hex
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  have hc₀_ne : P.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
  let P₁ : MvPolynomial ι B := MvPolynomial.C (P.coeff e₀)⁻¹ * P
  have hP₁_coeff : ∀ e : ι →₀ ℕ, P₁.coeff e = (P.coeff e₀)⁻¹ * P.coeff e :=
    fun e ↦ MvPolynomial.coeff_C_mul e (P.coeff e₀)⁻¹ P
  have hP₁_coeff_e₀ : P₁.coeff e₀ = 1 := by rw [hP₁_coeff, inv_mul_cancel₀ hc₀_ne]
  have hP₁_supp : P₁.support = P.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, hP₁_coeff, ne_eq, mul_eq_zero,
      inv_eq_zero, hc₀_ne, false_or]
  have he₀₁ : e₀ ∈ P₁.support := hP₁_supp ▸ he₀
  have hP₁_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁ = 0 := by
    simp only [P₁, map_mul, hP_ev, mul_zero]
  have hex_e₁ : ∃ e₁ ∈ P₁.support, e₁ ≠ e₀ := by
    by_contra! hsingle
    have hsupp_eq : P₁.support = {e₀} := by
      ext e; refine ⟨fun he ↦ Finset.mem_singleton.mpr (hsingle e he), fun he ↦ ?_⟩
      rw [Finset.mem_singleton.mp he]; exact he₀₁
    have hP₁_eq : P₁ = MvPolynomial.monomial e₀ 1 := by
      calc
        P₁ = ∑ e ∈ P₁.support, MvPolynomial.monomial e (P₁.coeff e) := P₁.as_sum
        _ = MvPolynomial.monomial e₀ (P₁.coeff e₀) := by rw [hsupp_eq, Finset.sum_singleton]
        _ = MvPolynomial.monomial e₀ 1 := by rw [hP₁_coeff_e₀]
    have hev_unit : IsUnit (MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁) := by
      rw [hP₁_eq, kolchin_aeval_monomial_units, map_one, one_mul]
      exact kolchin_isUnit_prod_pow f e₀
    exact hev_unit.ne_zero hP₁_ev
  obtain ⟨e₁, he₁, he₁_ne⟩ := hex_e₁
  choose a ha using hf_dlog
  let L : (ι →₀ ℕ) → B := fun e ↦ ∑ i : ι, (e i : B) * a i
  let Q : MvPolynomial ι B :=
    ∑ e ∈ P₁.support, MvPolynomial.monomial e (D_B (P₁.coeff e) + P₁.coeff e * L e)
  have hQ_coeff : ∀ e : ι →₀ ℕ,
      Q.coeff e = if e ∈ P₁.support then D_B (P₁.coeff e) + P₁.coeff e * L e else 0 := fun e ↦ by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
  have hQ_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q = 0 := by
    have hsum : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁ =
        ∑ e ∈ P₁.support, algebraMap B R (P₁.coeff e) * ∏ i : ι, (f i : R) ^ e i := by
      conv_lhs => rw [P₁.as_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ kolchin_aeval_monomial_units f e (P₁.coeff e)
    have hD_sum : D_R (MvPolynomial.aeval (fun i : ι ↦ (f i : R)) P₁) =
        MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q := by
      rw [hsum, map_sum, show MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q =
          ∑ e ∈ P₁.support,
            algebraMap B R (D_B (P₁.coeff e) + P₁.coeff e * L e) * ∏ i : ι, (f i : R) ^ e i by
        simp only [Q, map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ kolchin_aeval_monomial_units f e _]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [D_R.leibniz, smul_eq_mul, smul_eq_mul, hDB (P₁.coeff e),
        kolchin_deriv_prod_pow D_R f a ha e, map_add, map_mul]
      ring
    rw [← hD_sum, hP₁_ev, map_zero]
  let Q' : MvPolynomial ι B := Q - MvPolynomial.C (L e₀) * P₁
  have hQ'_ev : MvPolynomial.aeval (fun i : ι ↦ (f i : R)) Q' = 0 := by
    simp only [Q', map_sub, map_mul, hQ_ev, hP₁_ev, mul_zero, sub_zero]
  have hQ'_coeff_e₀ : Q'.coeff e₀ = 0 := by
    simp only [Q', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hQ_coeff e₀, hP₁_coeff_e₀,
      D_B.map_one_eq_zero, zero_add, one_mul, mul_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he₀₁ h, sub_self]
  have hQ'_supp : Q'.support ⊆ P₁.support.erase e₀ := by
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    refine Finset.mem_erase.mpr ⟨fun heq ↦ he (heq ▸ hQ'_coeff_e₀), ?_⟩
    by_contra hnot
    have hP₁0 : P₁.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
    have hQ0 : Q.coeff e = 0 := by rw [hQ_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact he (by simp [Q', MvPolynomial.coeff_C_mul, hQ0, hP₁0])
  have hQ'_lt : Q'.support.card < P.support.card := by
    rw [← hP₁_supp]
    exact lt_of_le_of_lt (Finset.card_le_card hQ'_supp) (Finset.card_erase_lt_of_mem he₀₁)
  have hQ'_zero : Q' = 0 := by
    by_contra hQ'_ne
    exact absurd (hP_card ▸ hQ'_lt) (not_lt.mpr (Nat.find_min' hex ⟨Q', hQ'_ne, hQ'_ev, rfl⟩))
  let b : B := P₁.coeff e₁
  have hb_ne : b ≠ 0 := MvPolynomial.mem_support_iff.mp he₁
  have hb_rel : D_B b + b * L e₁ = L e₀ * b := by
    have hc₁ := congrArg (fun p : MvPolynomial ι B ↦ p.coeff e₁) hQ'_zero
    simp only [Q', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hQ_coeff e₁,
      AddMonoidAlgebra.coeff_zero] at hc₁
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he₁ h] at hc₁
    exact sub_eq_zero.mp hc₁
  let u : R := ∏ i : ι, (f i : R) ^ e₀ i
  let v : R := algebraMap B R b * ∏ i : ι, (f i : R) ^ e₁ i
  have hv_ne : v ≠ 0 :=
    (((IsUnit.mk0 b hb_ne).map (algebraMap B R)).mul (kolchin_isUnit_prod_pow f e₁)).ne_zero
  have hDu : D_R u = algebraMap B R (L e₀) * u := kolchin_deriv_prod_pow D_R f a ha e₀
  have hDv : D_R v = algebraMap B R (L e₀) * v := by
    dsimp only [v]
    rw [D_R.leibniz, smul_eq_mul, smul_eq_mul, hDB b, kolchin_deriv_prod_pow D_R f a ha e₁]
    calc
      algebraMap B R b * (algebraMap B R (L e₁) * ∏ i : ι, (f i : R) ^ e₁ i) +
          (∏ i : ι, (f i : R) ^ e₁ i) * algebraMap B R (D_B b)
          = algebraMap B R (D_B b + b * L e₁) * ∏ i : ι, (f i : R) ^ e₁ i := by
            rw [map_add, map_mul]; ring
      _ = algebraMap B R (L e₀ * b) * ∏ i : ι, (f i : R) ^ e₁ i := by rw [hb_rel]
      _ = algebraMap B R (L e₀) * (algebraMap B R b * ∏ i : ι, (f i : R) ^ e₁ i) := by
            rw [map_mul, mul_assoc]
  have hprop : D_R u * v = u * D_R v := by rw [hDu, hDv]; ring
  obtain ⟨c, hc⟩ := hconst u v hv_ne hprop
  let exp : ι → ℤ := fun i ↦ (e₀ i : ℤ) - (e₁ i : ℤ)
  have hexp_ne : exp ≠ 0 := by
    intro h0; apply he₁_ne; ext i
    have hi := congrFun h0 i; dsimp only [exp, Pi.zero_apply] at hi; omega
  refine ⟨exp, hexp_ne, ⟨c * b, ?_⟩⟩
  have hmul_prod : ((∏ i : ι, f i ^ exp i : Rˣ) : R) * (∏ i : ι, (f i : R) ^ e₁ i) =
      algebraMap B R (c * b) * ∏ i : ι, (f i : R) ^ e₁ i := by
    have hunit_mul : (∏ i : ι, f i ^ exp i) * (∏ i : ι, f i ^ e₁ i) = ∏ i : ι, f i ^ e₀ i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast (f i) (e₁ i), ← zpow_natCast (f i) (e₀ i), ← zpow_add]
      congr 1; dsimp only [exp]; omega
    have hcoe := congrArg (fun w : Rˣ ↦ (w : R)) hunit_mul
    rw [Units.val_mul, Units.coe_prod, Units.coe_prod] at hcoe
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val] at hcoe
    calc
      ((∏ i : ι, f i ^ exp i : Rˣ) : R) * ∏ i : ι, (f i : R) ^ e₁ i = u := by
        simpa only [Units.coe_prod] using hcoe
      _ = algebraMap B R c * v := hc
      _ = algebraMap B R (c * b) * ∏ i : ι, (f i : R) ^ e₁ i := by
            dsimp only [v]; rw [map_mul, mul_assoc]
  exact (mul_right_cancel₀ (kolchin_isUnit_prod_pow f e₁).ne_zero hmul_prod).symm

/-- Specialization of **Theorem 6** (`theo_Kolchin`) to $(E_K, \mathcal{A}_K, \frac{d}{dz})$ over
any finite extension $K / \mathbb{Q}_p$ (`arXiv:2502.00768v3`, line 476). -/
theorem kolchin_amiceK_units (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (u : ι → (AmiceK p K)ˣ)
    (hu_dlog : ∀ i : ι, ∃ b : EK p K,
      AmiceRing.deriv (u i : AmiceK p K) =
        algebraMap (EK p K) (AmiceK p K) b * (u i : AmiceK p K)) :
    ¬ AlgebraicIndependent (EK p K) (fun i : ι ↦ (u i : AmiceK p K)) ↔
      ∃ a : ι → ℤ, a ≠ 0 ∧
        ((∏ i : ι, u i ^ a i : (AmiceK p K)ˣ) : AmiceK p K) ∈
          Set.range (algebraMap (EK p K) (AmiceK p K)) :=
  kolchin_exponential_units
    (AnalyticElement.deriv (K := K)) (AmiceRing.deriv (K := K)) (fun _ ↦ rfl)
    (amiceK_proportional_deriv_mem_EK p K) u hu_dlog

/-- Characterization of `MemMF p K f` in terms of `HasStrongFrobeniusId`. -/
theorem memMF_iff_exists_hasStrongFrobeniusId (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : K⟦X⟧) :
    MemMF p K f ↔ InOneAddZ K f ∧
      ∃ (n : ℕ) (_ : NeZero n) (a : Fin n → E0K p K),
        IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
        HasStrongFrobeniusId p (fun j ↦ (a j : EK p K)) ∧
        (∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1) ∧
        eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0 := by
  rw [memMF_iff]
  refine and_congr_right fun _ ↦ exists_congr fun n ↦ exists_congr fun _ ↦ exists_congr fun a ↦ ?_
  rw [hasStrongFrobeniusId_iff]
  refine ⟨fun ⟨h, hh, hmom, hep, hbd, hev⟩ ↦ ⟨hmom, ⟨h, ?_⟩, hbd, hev⟩,
    fun ⟨hmom, ⟨h, hh⟩, hbd, hev⟩ ↦ ⟨h, (hasStrongFrobeniusIdPeriod_iff p h _).mp hh |>.1,
      hmom, (hasStrongFrobeniusIdPeriod_iff p h _).mp hh |>.2, hbd, hev⟩⟩
  exact (hasStrongFrobeniusIdPeriod_iff p h _).mpr ⟨hh, hep⟩

/-- Over a Frobenius field $K$, membership $f \in \mathcal{M}\mathcal{F}(K)$ (`MemMF`) is
equivalent to existence of a MOM operator in $E_{0, K}[\delta]$ of Gauss norm at most $1$
annihilating $f$ and satisfying `HasStrongFrobeniusWith p (RingHom.id K)`. -/
theorem memMF_iff_exists_hasStrongFrobeniusWith (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (hσ : IsFrobeniusEnd p (RingHom.id K)) (f : K⟦X⟧) :
    MemMF p K f ↔ InOneAddZ K f ∧
      ∃ (n : ℕ) (_ : NeZero n) (a : Fin n → E0K p K),
        IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
        HasStrongFrobeniusWith p (RingHom.id K) hσ (fun j ↦ (a j : EK p K)) ∧
        (∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1) ∧
        eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0 := by
  rw [memMF_iff_exists_hasStrongFrobeniusId]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  rw [hasStrongFrobeniusWith_id_iff hσ]

private lemma exists_dlog_EK_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {f : K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : MemMF p K f),
      ∃ b : EK p K,
        AmiceRing.deriv (psToAmiceKUnit p (inOneAddZInt_of_memMF p K hf) : AmiceK p K) =
          algebraMap (EK p K) (AmiceK p K) b *
            (psToAmiceKUnit p (inOneAddZInt_of_memMF p K hf) : AmiceK p K) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  let hf_int : InOneAddZInt K f := inOneAddZInt_of_memMF p K hf
  have hf_bd : ∀ k : ℕ, ‖f.coeff k‖ ≤ 1 := ((inOneAddZInt_def K f).mp hf_int).2
  obtain ⟨g, hg⟩ := (memMF_analytic_props p K hK hf).2.2 hf_int.inOneAddZ
  have hg_mul : e0kToPS p K g * f = PowerSeries.derivative f := by
    rw [hg, mul_assoc, invOneAddZ_mul hf_int.inOneAddZ, mul_one]
  have hg_bd : ∀ k : ℕ, ‖(e0kToPS p K g).coeff k‖ ≤ 1 := fun k ↦ by
    rw [hg, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_mul (norm_coeff_iterate_derivative_le_one hf_bd 1 ij.1)
      (((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ hf_int)).2 ij.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨(g : EK p K), ?_⟩
  rw [val_psToAmiceKUnit, deriv_psToAmiceK, ← psToAmiceK_e0kToPS p K g hg_bd,
    ← psToAmiceK_mul p hg_bd hf_bd
      (by rw [hg_mul]; exact norm_coeff_iterate_derivative_le_one hf_bd 1)]
  congr 1; exact hg_mul.symm

/-- **Theorem 3** (`theo_alg_ind`, `arXiv:2502.00768v3`, lines 324–331):
over a Frobenius field $K$, series $f_1, \ldots, f_m \in \mathcal{M}\mathcal{F}(K)$ are
algebraically dependent over $E_K$ if and only if there exists a nonzero integer tuple
$a = (a_1, \ldots, a_m) \in \mathbb{Z}^m \setminus \{0\}$ such that
$f_1(z)^{a_1} \cdots f_m(z)^{a_m} \in E_{0, K}$. -/
theorem not_algebraicIndependent_EK_iff_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      ¬ AlgebraicIndependent (EK p K)
          (fun i : Fin m ↦ psToAmiceK p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∃ a : Fin m → ℤ, a ≠ 0 ∧
          ((∏ i : Fin m, inOneAddZIntUnit (inOneAddZInt_of_memMF p K (hf i)) ^ a i :
            K⟦X⟧ˣ) : K⟦X⟧) ∈ Set.range (e0kToPS p K) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  let u : Fin m → (AmiceK p K)ˣ := fun i ↦ psToAmiceKUnit p (inOneAddZInt_of_memMF p K (hf i))
  have hkol := kolchin_amiceK_units p K u (fun i ↦ exists_dlog_EK_of_memMF p K hK (hf i))
  refine hkol.trans (exists_congr fun a ↦ and_congr_right fun _ ↦ ?_)
  have hprod := psToAmiceK_prod_zpow p (Finset.univ : Finset (Fin m))
    (fun i ↦ inOneAddZInt_of_memMF p K (hf i)) a
  rw [← hprod]
  exact (mem_range_e0kToPS_iff_psToAmiceK_mem_EK p K _).symm

/-- Contrapositive (algebraic-independence) form of **Theorem 2.3** (`theo_alg_ind`). -/
theorem algebraicIndependent_EK_iff_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      AlgebraicIndependent (EK p K)
          (fun i : Fin m ↦ psToAmiceK p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∀ a : Fin m → ℤ, a ≠ 0 →
          ((∏ i : Fin m, inOneAddZIntUnit (inOneAddZInt_of_memMF p K (hf i)) ^ a i :
            K⟦X⟧ˣ) : K⟦X⟧) ∉ Set.range (e0kToPS p K) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  rw [← not_iff_not, not_forall]
  push Not
  exact not_algebraicIndependent_EK_iff_of_memMF p K hK hf

/-! ### 4. Lemma 3.3 (`lemm_derivatives`) and Theorem 2.4 (`theo_derivatives`) -/

/-- For any series $f \in 1 + z \mathcal{O}_K⟦z⟧$ whose logarithmic derivative $f'(z)/f(z)$ lies
in $E_{0, K}$, every $r$-th derivative satisfies $f^{(r)}(z) = u_r(z) f(z)$ for an open-disc
analytic element $u_r \in E_{0, K}$ with $\lVert u_r \rVert \le 1$. -/
theorem exists_e0k_iterate_derivative_eq_mul (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {f : K⟦X⟧}
    (hf : InOneAddZInt K f)
    (hdlog : PowerSeries.derivative f * invOneAddZ hf.inOneAddZ ∈ Set.range (e0kToPS p K))
    (r : ℕ) :
    ∃ u : E0K p K, ‖(u : EK p K)‖ ≤ 1 ∧ (PowerSeries.derivative)^[r] f = e0kToPS p K u * f := by
  obtain ⟨dlog, hdlog_eq⟩ := hdlog
  have hdf : PowerSeries.derivative f = e0kToPS p K dlog * f := by
    rw [hdlog_eq, mul_assoc, invOneAddZ_mul hf.inOneAddZ, mul_one]
  have hex : ∃ u : E0K p K, (PowerSeries.derivative)^[r] f = e0kToPS p K u * f := by
    induction r with
    | zero => exact ⟨1, by rw [Function.iterate_zero_apply, map_one, one_mul]⟩
    | succ r ih =>
      obtain ⟨u, hu⟩ := ih
      let du : E0K p K := ⟨AnalyticElement.deriv u.1, deriv_mem_E0K p u.2⟩
      refine ⟨du + u * dlog, ?_⟩
      rw [Function.iterate_succ_apply', hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hdf, map_add, map_mul, e0kToPS_deriv, add_mul, mul_assoc, mul_comm f]
      exact add_comm _ _
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, (norm_e0k_le_one_iff p K u).mpr fun k ↦ ?_, hu⟩
  have hu_eq : e0kToPS p K u = (PowerSeries.derivative)^[r] f * invOneAddZ hf.inOneAddZ := by
    rw [hu, mul_assoc, mul_invOneAddZ hf.inOneAddZ, mul_one]
  rw [hu_eq, PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul
    (norm_coeff_iterate_derivative_le_one (((inOneAddZInt_def K f).mp hf).2) r ij.1)
    (((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ hf)).2 ij.2)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **Lemma 1** (`lemm_derivatives`, `arXiv:2502.00768v3`, lines 488–496):
over a Frobenius field $K$, if $f \in \mathcal{M}\mathcal{F}(K)$ satisfies $f^{(r)}(z) \ne 0$ for
every $r \ge 0$, then for every $r \in \mathbb{N}$ the series $f^{(r)}(z)$ is a unit in
$\mathcal{A}_K$ and $f(z) / f^{(r)}(z) \in E_K \setminus \{0\}$. -/
theorem memMF_div_iterate_derivative_mem_EK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {f : K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : MemMF p K f), (∀ r : ℕ, (PowerSeries.derivative)^[r] f ≠ 0) → ∀ r : ℕ,
      let hf_bd := ((inOneAddZInt_def K f).mp (inOneAddZInt_of_memMF p K hf)).2
      let hfr_bd := norm_coeff_iterate_derivative_le_one hf_bd r
      ∃ (u_fr : (AmiceK p K)ˣ) (v : EK p K),
        (u_fr : AmiceK p K) = psToAmiceK p ((PowerSeries.derivative)^[r] f) hfr_bd ∧
        v ≠ 0 ∧
        psToAmiceK p f hf_bd * (↑u_fr⁻¹ : AmiceK p K) =
          algebraMap (EK p K) (AmiceK p K) v := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf hne r
  let hf_int := inOneAddZInt_of_memMF p K hf
  have hf_bd : ∀ m : ℕ, ‖f.coeff m‖ ≤ 1 := ((inOneAddZInt_def K f).mp hf_int).2
  have hfr_bd := norm_coeff_iterate_derivative_le_one hf_bd r
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_e0k_iterate_derivative_eq_mul p K hf_int
    ((memMF_analytic_props p K hK hf).2.2 hf_int.inOneAddZ) r
  have hfr_amice_ne : psToAmiceK p ((PowerSeries.derivative)^[r] f) hfr_bd ≠ 0 := fun h0 ↦
    hne r <| psToAmiceK_injective p K (hf := hfr_bd)
      (hg := fun m ↦ by rw [map_zero, norm_zero]; exact zero_le_one)
      (h0.trans (AmiceRing.ext fun n ↦ by
        by_cases hn : 0 ≤ n
        · rw [AmiceRing.coeff_zero, ← Int.toNat_of_nonneg hn, coeff_psToAmiceK_natCast, map_zero]
        · rw [AmiceRing.coeff_zero, coeff_psToAmiceK_of_neg p _ _ (not_le.mp hn)]))
  obtain ⟨u_fr, hu_fr⟩ := (isUnit_amiceK_iff_ne_zero p K _).mpr hfr_amice_ne
  have hu_ne : (u : EK p K) ≠ 0 := fun h0 ↦ hne r <| by
    have hu0 : u = 0 := Subtype.ext h0
    rw [hu_eq, hu0, map_zero, zero_mul]
  have hu_amice : (u_fr : AmiceK p K) =
      algebraMap (EK p K) (AmiceK p K) (u : EK p K) * psToAmiceK p f hf_bd := by
    have hu_bd : ∀ m : ℕ, ‖(e0kToPS p K u).coeff m‖ ≤ 1 :=
      (norm_e0k_le_one_iff p K u).mp hu_norm
    rw [hu_fr, ← psToAmiceK_e0kToPS p K u hu_bd,
      ← psToAmiceK_mul p hu_bd hf_bd (by rw [← hu_eq]; exact hfr_bd)]
    congr 1
  refine ⟨u_fr, (u : EK p K)⁻¹, hu_fr, inv_ne_zero hu_ne, ?_⟩
  apply mul_right_cancel₀ u_fr.ne_zero
  rw [mul_assoc, Units.inv_mul, mul_one, hu_amice, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hu_ne, map_one, one_mul]

private noncomputable def scaleMvPoly {B : Type*} [CommRing B] {ι : Type*} (v : ι → B) :
    MvPolynomial ι B →ₐ[B] MvPolynomial ι B :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (v i) * MvPolynomial.X i

private lemma aeval_scaleMvPoly {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {ι : Type*} (v : ι → B) (y : ι → R) (P : MvPolynomial ι B) :
    MvPolynomial.aeval y (scaleMvPoly v P) =
      MvPolynomial.aeval (fun i ↦ algebraMap B R (v i) * y i) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change MvPolynomial.aeval y (MvPolynomial.aeval _ (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [scaleMvPoly, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hp ⊢
    rw [hp]

private lemma scaleMvPoly_comp {B : Type*} [CommRing B] {ι : Type*} (v w : ι → B)
    (hvw : ∀ i : ι, v i * w i = 1) (P : MvPolynomial ι B) :
    scaleMvPoly w (scaleMvPoly v P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change MvPolynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [scaleMvPoly, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at hp ⊢
    rw [hp, ← mul_assoc (MvPolynomial.C (v i)), ← map_mul, hvw i, map_one, one_mul]

/-- Invariance of `AlgebraicIndependent B` under coordinatewise scaling by units of $B^\times$. -/
theorem algebraicIndependent_mul_units_iff {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {ι : Type*} (u : ι → Bˣ) (x : ι → R) :
    AlgebraicIndependent B (fun i : ι ↦ algebraMap B R (u i : B) * x i) ↔
      AlgebraicIndependent B x := by
  have one_dir : ∀ (w : ι → Bˣ) (y : ι → R),
      AlgebraicIndependent B (fun i ↦ algebraMap B R (w i : B) * y i) →
        AlgebraicIndependent B y := fun w y hw ↦
    algebraicIndependent_iff.mpr fun P hP ↦ by
      have hfn :
          (fun i ↦ algebraMap B R (↑(w i)⁻¹ : B) * (algebraMap B R (w i : B) * y i)) = y := by
        funext i
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      have hev : MvPolynomial.aeval (fun i ↦ algebraMap B R (w i : B) * y i)
          (scaleMvPoly (fun i ↦ (↑(w i)⁻¹ : B)) P) = 0 := by
        rwa [aeval_scaleMvPoly, hfn]
      have hQ0 := algebraicIndependent_iff.mp hw _ hev
      have hback := congrArg (scaleMvPoly fun i ↦ (w i : B)) hQ0
      rwa [scaleMvPoly_comp _ _ (fun i ↦ Units.inv_mul (w i)), map_zero] at hback
  refine ⟨one_dir u x, fun hx ↦ one_dir (fun i ↦ (u i)⁻¹) _ ?_⟩
  have hfn :
      (fun i ↦ algebraMap B R (↑(u i)⁻¹ : B) * (algebraMap B R (u i : B) * x i)) = x := by
    funext i
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rwa [hfn]

/-- **Theorem 4** (`theo_derivatives`, `arXiv:2502.00768v3`, lines 333–340):
over a Frobenius field $K$, if $f_1, \ldots, f_m \in \mathcal{M}\mathcal{F}(K)$ satisfy
$f_i^{(r)}(z) \ne 0$ for all $1 \le i \le m$ and all $r \ge 0$, then the following are equivalent:
(i) $f_1, \ldots, f_m$ are algebraically dependent over $E_K$;
(ii) for all $(r_1, \ldots, r_m) \in \mathbb{N}^m$, $f_1^{(r_1)}, \ldots, f_m^{(r_m)}$ are
     algebraically dependent over $E_K$;
(iii) for some $(s_1, \ldots, s_m) \in \mathbb{N}^m$, $f_1^{(s_1)}, \ldots, f_m^{(s_m)}$ are
      algebraically dependent over $E_K$. -/
theorem memMF_derivatives_tfae_EK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      (∀ (i : Fin m) (r : ℕ), (PowerSeries.derivative)^[r] (f i) ≠ 0) →
      List.TFAE
        [¬ AlgebraicIndependent (EK p K)
            (fun i : Fin m ↦ psToAmiceK p (f i)
              (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)),
         ∀ r : Fin m → ℕ, ¬ AlgebraicIndependent (EK p K)
            (fun i : Fin m ↦ psToAmiceK p ((PowerSeries.derivative)^[r i] (f i))
              (norm_coeff_iterate_derivative_le_one
                (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))),
         ∃ s : Fin m → ℕ, ¬ AlgebraicIndependent (EK p K)
            (fun i : Fin m ↦ psToAmiceK p ((PowerSeries.derivative)^[s i] (f i))
              (norm_coeff_iterate_derivative_le_one
                (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (s i)))] := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf hne
  have hequiv : ∀ r : Fin m → ℕ,
      AlgebraicIndependent (EK p K)
        (fun i : Fin m ↦ psToAmiceK p ((PowerSeries.derivative)^[r i] (f i))
          (norm_coeff_iterate_derivative_le_one
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))) ↔
      AlgebraicIndependent (EK p K)
        (fun i : Fin m ↦ psToAmiceK p (f i)
          (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) := fun r ↦ by
    have hex : ∀ i : Fin m, ∃ u : (EK p K)ˣ,
        psToAmiceK p ((PowerSeries.derivative)^[r i] (f i))
          (norm_coeff_iterate_derivative_le_one
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i)) =
          algebraMap (EK p K) (AmiceK p K) (u : EK p K) *
            psToAmiceK p (f i)
              (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) := fun i ↦ by
      let hf_int := inOneAddZInt_of_memMF p K (hf i)
      let hf_bd := ((inOneAddZInt_def K _).mp hf_int).2
      obtain ⟨u, hu_norm, hu_eq⟩ := exists_e0k_iterate_derivative_eq_mul p K hf_int
        ((memMF_analytic_props p K hK (hf i)).2.2 hf_int.inOneAddZ) (r i)
      have hu_ne : (u : EK p K) ≠ 0 := fun h0 ↦ hne i (r i) <| by
        have hu0 : u = 0 := Subtype.ext h0
        rw [hu_eq, hu0, map_zero, zero_mul]
      have hu_bd : ∀ k : ℕ, ‖(e0kToPS p K u).coeff k‖ ≤ 1 :=
        (norm_e0k_le_one_iff p K u).mp hu_norm
      refine ⟨Units.mk0 (u : EK p K) hu_ne, ?_⟩
      rw [Units.val_mk0, ← psToAmiceK_e0kToPS p K u hu_bd,
        ← psToAmiceK_mul p hu_bd hf_bd
          (by rw [← hu_eq]; exact norm_coeff_iterate_derivative_le_one hf_bd (r i))]
      congr 1
    choose u hu using hex
    have hfun : (fun i : Fin m ↦ psToAmiceK p ((PowerSeries.derivative)^[r i] (f i))
        (norm_coeff_iterate_derivative_le_one
          (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))) =
      fun i : Fin m ↦ algebraMap (EK p K) (AmiceK p K) (u i : EK p K) *
        psToAmiceK p (f i)
          (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) := funext hu
    rw [hfun]
    exact algebraicIndependent_mul_units_iff u _
  tfae_have 1 → 2 := fun h1 r ↦ mt (hequiv r).mp h1
  tfae_have 2 → 3 := fun h2 ↦ ⟨0, h2 0⟩
  tfae_have 3 → 1 := fun ⟨s, hs⟩ ↦ mt (hequiv s).mpr hs
  tfae_finish

/-! ### 5. Section 1 main theorems over $E_p$ (`theo_weak_analytic` and `theo_main`) and Dwork's
exponential instantiation -/

private lemma coeff_eq_zero_of_iterate_derivative_eq_zero {K : Type*} [Field K] [CharZero K]
    (k₀ : ℕ) :
    ∀ {g : K⟦X⟧}, (PowerSeries.derivative)^[k₀] g = 0 → ∀ n : ℕ, k₀ ≤ n → g.coeff n = 0 := by
  induction k₀ with
  | zero => intro g hg n _; rw [Function.iterate_zero_apply] at hg; rw [hg, map_zero]
  | succ k₀ ih =>
    intro g hg n hn
    rw [Function.iterate_succ_apply] at hg
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm := ih hg m (by omega)
    rw [PowerSeries.coeff_derivative,
      show ((m : K) + 1) = ((m + 1 : ℕ) : K) by push_cast; rfl] at hm
    exact (mul_eq_zero.mp hm).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

/-- **Theorem 1** (`theo_weak_analytic`, `arXiv:2502.00768v3`, lines 130–137):
let $K / \mathbb{Q}_p$ be a totally ramified finite extension inside $\mathbb{C}_p$ and let
$f(z) \in \mathcal{M}\mathcal{F}(K)$. Then:
(i) $f(z) \in 1 + z \mathcal{O}_K⟦z⟧$;
(ii) $f'(z) / f(z) \in E_p$, so $f(z)$ satisfies a first-order linear differential equation
     $\frac{d}{dz} f = b \cdot f$ with coefficient $b \in E_p$. -/
theorem memMF_weak_analytic_Ep (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsTotallyRamifiedPadic p K) {f : K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    MemMF p K f →
      ∃ (hf_int : InOneAddZInt K f),
        (∀ hdlog_bd : ∀ m : ℕ,
            ‖PowerSeries.coeff m (PowerSeries.derivative f * invOneAddZ hf_int.inOneAddZ)‖ ≤ 1,
          psToAmiceP p (PowerSeries.derivative f * invOneAddZ hf_int.inOneAddZ) hdlog_bd ∈
            Set.range (AnalyticElement.toAmice (K := ℂ_[p]))) ∧
        ∃ b : Ep p,
          AmiceRing.deriv (psToAmiceP p f (((inOneAddZInt_def K f).mp hf_int).2)) =
            algebraMap (Ep p) (AmiceP p) b *
              psToAmiceP p f (((inOneAddZInt_def K f).mp hf_int).2) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  have hFrob : IsFrobeniusField p K := (isFrobeniusField_iff_isTotallyRamifiedPadic p K).mpr hK
  let hf_int := inOneAddZInt_of_memMF p K hf
  have hdlog_E0K := (memMF_analytic_props p K hFrob hf).2.2 hf_int.inOneAddZ
  obtain ⟨bK, hbK⟩ := exists_dlog_EK_of_memMF p K hFrob hf
  refine ⟨hf_int, fun hdlog_bd ↦
    (mem_range_e0kToPS_iff_psToAmiceP_mem_Ep p K hdlog_bd).mp hdlog_E0K, ekToEp p K bK, ?_⟩
  let ψ := AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
  have hcomm_deriv : ∀ g : AmiceK p K, ψ (AmiceRing.deriv g) = AmiceRing.deriv (ψ g) := fun g ↦
    AmiceRing.ext fun n ↦ by
      dsimp only [ψ]
      rw [AmiceRing.coeff_map, AmiceRing.coeff_deriv, AmiceRing.coeff_deriv, AmiceRing.coeff_map,
        map_mul, map_intCast]
  have hbK_map : ψ (AnalyticElement.toAmice bK) = AnalyticElement.toAmice (ekToEp p K bK) := by
    dsimp only [ψ]; rw [toAmice_ekToEp]
  rw [← map_psToAmiceK p f, ← hcomm_deriv]
  change ψ (AmiceRing.deriv (psToAmiceKUnit p hf_int : AmiceK p K)) = _
  rw [hbK, map_mul, algebraMap_analyticElement_amiceRing_apply, hbK_map,
    algebraMap_analyticElement_amiceRing_apply, val_psToAmiceKUnit, map_psToAmiceK]

/-- **Theorem 2(i)** (`theo_main` part (i), `arXiv:2502.00768v3`, lines 142–150):
for a totally ramified finite extension $K / \mathbb{Q}_p$ and
$f_1, \ldots, f_m \in \mathcal{M}\mathcal{F}(K)$, $f_1, \ldots, f_m$ are algebraically dependent
over $E_p$ if and only if there exists a nonzero tuple $a \in \mathbb{Z}^m \setminus \{0\}$ such
that $f_1(z)^{a_1} \cdots f_m(z)^{a_m} \in E_p$. -/
theorem not_algebraicIndependent_Ep_iff_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsTotallyRamifiedPadic p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      ¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∃ a : Fin m → ℤ, a ≠ 0 ∧
          ((∏ i : Fin m, psToAmicePUnit p (inOneAddZInt_of_memMF p K (hf i)) ^ a i :
            (AmiceP p)ˣ) : AmiceP p) ∈ Set.range (AnalyticElement.toAmice (K := ℂ_[p])) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  have hFrob : IsFrobeniusField p K := (isFrobeniusField_iff_isTotallyRamifiedPadic p K).mpr hK
  have hfun : (fun i : Fin m ↦ psToAmiceP p (f i)
      (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) =
    fun i : Fin m ↦ AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
      (psToAmiceK p (f i)
        (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) :=
    funext fun i ↦ (map_psToAmiceK p (f i) _).symm
  rw [hfun, algebraicIndependent_ep_iff_ek p K,
    not_algebraicIndependent_EK_iff_of_memMF p K hFrob hf]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [← psToAmiceP_prod_zpow p (Finset.univ : Finset (Fin m))
    (fun i ↦ inOneAddZInt_of_memMF p K (hf i)) a]
  exact mem_range_e0kToPS_iff_psToAmiceP_mem_Ep p K _

/-- **Theorem 2(ii)** (`theo_main` part (ii), `arXiv:2502.00768v3`, lines 142–150):
for a totally ramified finite extension $K / \mathbb{Q}_p$ and
$f_1, \ldots, f_m \in \mathcal{M}\mathcal{F}(K)$, $f_1, \ldots, f_m$ are algebraically dependent
over $E_p$ if and only if for every $(r_1, \ldots, r_m) \in \mathbb{N}^m$,
$f_1^{(r_1)}, \ldots, f_m^{(r_m)}$ are algebraically dependent over $E_p$. -/
theorem not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsTotallyRamifiedPadic p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      ¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∀ r : Fin m → ℕ, ¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p ((PowerSeries.derivative)^[r i] (f i))
            (norm_coeff_iterate_derivative_le_one
              (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  have hFrob : IsFrobeniusField p K := (isFrobeniusField_iff_isTotallyRamifiedPadic p K).mpr hK
  refine ⟨fun hdep r ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hne : ∀ (i : Fin m) (k : ℕ), (PowerSeries.derivative)^[k] (f i) ≠ 0
    · have htfae := memMF_derivatives_tfae_EK p K hFrob hf hne
      have hfun0 : (fun i : Fin m ↦ psToAmiceP p (f i)
          (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) =
        fun i : Fin m ↦ AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
          (psToAmiceK p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) :=
        funext fun i ↦ (map_psToAmiceK p (f i) _).symm
      have hfun_r : (fun i : Fin m ↦ psToAmiceP p ((PowerSeries.derivative)^[r i] (f i))
          (norm_coeff_iterate_derivative_le_one
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))) =
        fun i : Fin m ↦ AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex_eq p K)
          (psToAmiceK p ((PowerSeries.derivative)^[r i] (f i))
            (norm_coeff_iterate_derivative_le_one
              (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))) :=
        funext fun i ↦ (map_psToAmiceK p _ _).symm
      rw [hfun0, algebraicIndependent_ep_iff_ek p K] at hdep
      rw [hfun_r, algebraicIndependent_ep_iff_ek p K]
      exact (htfae _ (.head _) _ (.tail _ (.head _))).mp hdep r
    · push Not at hne
      obtain ⟨i₀, k₀, hk₀⟩ := hne
      have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
      let g : K⟦X⟧ := (PowerSeries.derivative)^[r i₀] (f i₀)
      have hg_iter : (PowerSeries.derivative)^[k₀] g = 0 := by
        dsimp only [g]
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hk₀]
        clear *-
        induction r i₀ with
        | zero => rfl
        | succ d ih => rw [Function.iterate_succ_apply', ih, map_zero]
      have hzero := coeff_eq_zero_of_iterate_derivative_eq_zero k₀ hg_iter
      have htend : Tendsto (fun n : ℕ ↦ ‖g.coeff n‖) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop k₀] with n hn
          rw [hzero n hn, norm_zero]
      have hg_bd := norm_coeff_iterate_derivative_le_one
        (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i₀))).2) (r i₀)
      obtain ⟨b, hb⟩ := (mem_range_e0kToPS_iff_psToAmiceP_mem_Ep p K hg_bd).mp
        (mem_range_e0kToPS_of_tendsto_coeff_zero p K htend)
      intro hind
      let x_r : Fin m → AmiceP p := fun i ↦
        psToAmiceP p ((PowerSeries.derivative)^[r i] (f i))
          (norm_coeff_iterate_derivative_le_one
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i))
      let P : MvPolynomial (Fin m) (Ep p) := MvPolynomial.X i₀ - MvPolynomial.C b
      have hP_ev : MvPolynomial.aeval x_r P = 0 := by
        dsimp only [P, x_r, g]
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          algebraMap_analyticElement_amiceRing_apply, hb, sub_self]
      have hP0 := algebraicIndependent_iff.mp hind P hP_ev
      have hc : P.coeff (Finsupp.single i₀ 1) = 0 := by simp [hP0]
      dsimp only [P] at hc
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_same,
        MvPolynomial.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero] at hc
      exact one_ne_zero hc
  · simpa only [Pi.zero_apply, Function.iterate_zero_apply] using hall 0

/-- **Theorem 2** (`theo_main`, `arXiv:2502.00768v3`, lines 142–150): combined statement of parts
(i) and (ii) over $E_p$ for any totally ramified finite extension $K / \mathbb{Q}_p$. -/
theorem memMF_main_Ep (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsTotallyRamifiedPadic p K) {m : ℕ}
    {f : Fin m → K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : ∀ i : Fin m, MemMF p K (f i)),
      (¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∃ a : Fin m → ℤ, a ≠ 0 ∧
          ((∏ i : Fin m, psToAmicePUnit p (inOneAddZInt_of_memMF p K (hf i)) ^ a i :
            (AmiceP p)ˣ) : AmiceP p) ∈ Set.range (AnalyticElement.toAmice (K := ℂ_[p]))) ∧
      (¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p (f i)
            (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2)) ↔
        ∀ r : Fin m → ℕ, ¬ AlgebraicIndependent (Ep p)
          (fun i : Fin m ↦ psToAmiceP p ((PowerSeries.derivative)^[r i] (f i))
            (norm_coeff_iterate_derivative_le_one
              (((inOneAddZInt_def K _).mp (inOneAddZInt_of_memMF p K (hf i))).2) (r i)))) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isTotallyRamifiedPadic_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  exact fun hf ↦ ⟨not_algebraicIndependent_Ep_iff_of_memMF p K hK hf,
    not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF p K hK hf⟩

/-- Concrete Section 2.4 instantiation of **Theorem 1.2**: for any prime $p$, Dwork constant
$\pi_p \in \mathbb{C}_p$ ($\pi_p^{p-1} + p = 0$), and order $r \in \mathbb{N}$, Dwork's exponential
$E$-function $\exp(\pi_p z) \in \mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$ is transcendental out
of $E_p$ ($\exp(\pi_p z) \notin E_p$) yet every $r$-th derivative $(\exp(\pi_p z))^{(r)}$ is
algebraic over $E_p$. -/
theorem not_algebraicIndependent_Ep_iterate_derivative_dworkExpSeries (p : ℕ) [Fact p.Prime]
    {π_p : ℂ_[p]} (hπ : IsDworkConstant p π_p) (r : ℕ) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    psToAmiceP p (dworkExpSeries p hπ)
        (fun k ↦ by simpa using norm_coeff_dworkExpSeries_pow_le_one p hπ 1 k) ∉
      Set.range (AnalyticElement.toAmice (K := ℂ_[p])) ∧
    ¬ AlgebraicIndependent (Ep p)
        (fun _ : Fin 1 ↦ psToAmiceP p ((PowerSeries.derivative)^[r] (dworkExpSeries p hπ))
          (norm_coeff_iterate_derivative_le_one
            (((inOneAddZInt_def _ _).mp (inOneAddZInt_dworkExpSeries p hπ)).2) r)) := by
  have hp : p.Prime := Fact.out
  have hFrob := isFrobeniusField_adjoin_dworkConstant p hπ
  have hRam := (isFrobeniusField_iff_isTotallyRamifiedPadic p ℚ_[p]⟮π_p⟯).mp hFrob
  have _ : FiniteDimensional ℚ_[p] ℚ_[p]⟮π_p⟯ := ((isFrobeniusField_iff ℚ_[p]⟮π_p⟯).mp hFrob).1
  let _ := completeSpace_adjoin_dworkConstant p hπ
  dsimp only
  refine ⟨dworkExpSeries_notMem_Ep p hπ, ?_⟩
  let f : Fin 1 → ℚ_[p]⟮π_p⟯⟦X⟧ := fun _ ↦ dworkExpSeries p hπ
  have hf : ∀ i : Fin 1, MemMF p ℚ_[p]⟮π_p⟯ (f i) := fun _ ↦ dworkExpSeries_memMF p hπ
  have hdep0 : ¬ AlgebraicIndependent (Ep p)
      (fun i : Fin 1 ↦ psToAmiceP p (f i)
        (((inOneAddZInt_def _ _).mp (inOneAddZInt_of_memMF p ℚ_[p]⟮π_p⟯ (hf i))).2)) := by
    rw [not_algebraicIndependent_Ep_iff_of_memMF p ℚ_[p]⟮π_p⟯ hRam hf]
    refine ⟨fun _ ↦ (p : ℤ), fun h0 ↦ hp.ne_zero (Int.ofNat.inj (congrFun h0 0)), ?_⟩
    rw [← psToAmiceP_prod_zpow p (Finset.univ : Finset (Fin 1))
      (fun i ↦ inOneAddZInt_of_memMF p ℚ_[p]⟮π_p⟯ (hf i)) (fun _ ↦ (p : ℤ))]
    refine (mem_range_e0kToPS_iff_psToAmiceP_mem_Ep p ℚ_[p]⟮π_p⟯ _).mp ?_
    rw [Fin.prod_univ_one, zpow_natCast, Units.val_pow_eq_pow_val, val_inOneAddZIntUnit]
    exact dworkExpSeries_pow_prime_mem_range_e0kToPS p hπ
  exact (not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF p ℚ_[p]⟮π_p⟯ hRam hf).mp
    hdep0 (fun _ ↦ r)

end Papers.arxiv_2502_00768
