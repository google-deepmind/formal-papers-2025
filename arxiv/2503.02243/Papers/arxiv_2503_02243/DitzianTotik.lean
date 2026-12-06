module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Smoothness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ditzian-Totik Modulus of Smoothness and Peetre K-Functional

This module formalizes the Ditzian-Totik definitions and Peetre $K$-functional equivalence upper
bound in Section 3 (lines 234-262 of `arXiv:2503.02243v1`), defining the weight $\chi^\gamma$, the
first-order Ditzian-Totik modulus of smoothness $\varpi_{\chi^\gamma}(f, \delta)$, the weighted
Sobolev class `MemDitzianSobolev`, and Peetre's $K$-functional $K_{\chi^\gamma}(f, \delta)$, and
proving the Steklov-mollifier upper bound $K_{\chi^\gamma}(f, \delta) \le 8\,
\varpi_{\chi^\gamma}(f, \delta)$ unconditionally from Mathlib. All results are proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2503_02243.ditzianWeight`: Ditzian-Totik weight
  $\chi^\gamma(x) = (x(1 + x))^{\gamma / 2}$.
* `Papers.arxiv_2503_02243.ditzianTotikModulus`: first-order Ditzian-Totik modulus of
  smoothness $\varpi_{\chi^\gamma}(f, \delta)$ on $[0, \infty)$.
* `Papers.arxiv_2503_02243.MemDitzianSobolev`,
  `Papers.arxiv_2503_02243.peetreWeightNorm`,
  `Papers.arxiv_2503_02243.supNormIci`,
  `Papers.arxiv_2503_02243.ditzianPeetreK`: weighted Sobolev space $W_\gamma$, weighted/uniform
  supremum seminorms, and Peetre's $K$-functional $K_{\chi^\gamma}(f, \delta)$.
* `Papers.arxiv_2503_02243.ditzianPeetreK_le_mul_ditzianTotikModulus`: Steklov upper bound
  $K_{\chi^\gamma}(f, \delta) \le 8\,\varpi_{\chi^\gamma}(f, \delta)$ (Eq. `(3.3)`).

## Source correspondence

* Section 3, Ditzian-Totik definitions and Eq. `(3.3)` (lines 234-262): `ditzianWeight`,
  `ditzianTotikModulus`, `MemDitzianSobolev`, `peetreWeightNorm`, `supNormIci`, `ditzianPeetreK`,
  `ditzianPeetreK_le_mul_ditzianTotikModulus`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Interval-Integral Monotonicity Helper -/

/-- Interval integral monotonicity from pointwise inequality on the open interval `(a, b)`. -/
lemma intervalIntegral_mono_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ u ∈ Ioo a b, f u ≤ g u) :
    (∫ u in a..b, f u) ≤ ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_mono_on (hf.1.mono_set Ioo_subset_Ioc_self)
    (hg.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo h

/-! ### Ditzian-Totik Modulus of Smoothness and Peetre $K$-Functional -/

/-- Ditzian-Totik weight function $\chi^\gamma(x) = (x(1 + x))^{\gamma / 2}$ on $[0, \infty)$
for $0 \le \gamma \le 1$, where $\chi(x) = \sqrt{x(1 + x)}$. -/
@[nolint defsWithUnderscore]
noncomputable def ditzianWeight (γ x : ℝ) : ℝ :=
  (x * (1 + x)) ^ (γ / 2)

lemma ditzianWeight_def (γ x : ℝ) :
    ditzianWeight γ x = (x * (1 + x)) ^ (γ / 2) := by rfl

@[simp, grind =]
lemma ditzianWeight_apply (γ x : ℝ) :
    ditzianWeight γ x = (x * (1 + x)) ^ (γ / 2) := by rfl

lemma ditzianWeight_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : ℝ) :
    0 ≤ ditzianWeight γ x := by
  rw [ditzianWeight_def]
  rcases le_or_gt 0 (x * (1 + x)) with hnn | hneg
  · exact Real.rpow_nonneg hnn (γ / 2)
  · rw [Real.rpow_def_of_neg hneg]
    have hpi : 0 ≤ Real.pi := Real.pi_nonneg
    have h1 : -(Real.pi / 2) ≤ (γ / 2) * Real.pi := by nlinarith
    have h2 : (γ / 2) * Real.pi ≤ Real.pi / 2 := by nlinarith
    exact mul_nonneg (Real.exp_nonneg _)
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1 h2)

lemma ditzianWeight_pos (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < ditzianWeight γ x := by
  rw [ditzianWeight_def]
  exact Real.rpow_pos_of_pos (by positivity) (γ / 2)

lemma ditzianWeight_zero_left (x : ℝ) : ditzianWeight 0 x = 1 := by
  rw [ditzianWeight_def, zero_div, Real.rpow_zero]

lemma ditzianWeight_zero_right {γ : ℝ} (hγ : 0 < γ) : ditzianWeight γ 0 = 0 := by
  rw [ditzianWeight_def, zero_mul]
  exact Real.zero_rpow (by positivity)

lemma ditzianWeight_one (x : ℝ) :
    ditzianWeight 1 x = Real.sqrt (x * (1 + x)) := by
  rw [ditzianWeight_def, Real.sqrt_eq_rpow]

lemma ditzianWeight_mono {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ditzianWeight γ x ≤ ditzianWeight γ y := by
  rw [ditzianWeight_def, ditzianWeight_def]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

lemma ditzianWeight_rpow_mul (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    ditzianWeight (1 - γ) x * ditzianWeight γ x = ditzianWeight 1 x := by
  rw [ditzianWeight_def, ditzianWeight_def, ditzianWeight_def,
    ← Real.rpow_add (by positivity : 0 < x * (1 + x))]
  congr 1; ring

/-- Ditzian-Totik first-order modulus of smoothness $\varpi_{\chi^\gamma}(f, \delta)$ on
$[0, \infty)$:
$$\varpi_{\chi^\gamma}(f, \delta) = \sup_{0 \le h \le \delta}
  \sup_{x \pm h \chi^\gamma(x) / 2 \in [0, \infty)}
  \left|f\!\left(x + \frac{h \chi^\gamma(x)}{2}\right) -
    f\!\left(x - \frac{h \chi^\gamma(x)}{2}\right)\right|.$$ -/
@[nolint defsWithUnderscore]
noncomputable def ditzianTotikModulus (γ : ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ h x : ℝ, 0 ≤ h ∧ h ≤ δ ∧ 0 ≤ x - h * ditzianWeight γ x / 2 ∧
    y = |f (x + h * ditzianWeight γ x / 2) - f (x - h * ditzianWeight γ x / 2)|}

lemma ditzianTotikModulus_def (γ : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    ditzianTotikModulus γ f δ =
      sSup {y : ℝ | ∃ h x : ℝ, 0 ≤ h ∧ h ≤ δ ∧ 0 ≤ x - h * ditzianWeight γ x / 2 ∧
        y = |f (x + h * ditzianWeight γ x / 2) - f (x - h * ditzianWeight γ x / 2)|} := by rfl

lemma ditzianTotikModulus_nonneg (γ : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    0 ≤ ditzianTotikModulus γ f δ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact abs_nonneg _

lemma ditzianTotikModulus_bddAbove {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → ℝ} (hf_bdd : Bornology.IsBounded (f '' Ici 0)) (δ : ℝ) :
    BddAbove {y : ℝ | ∃ h x : ℝ, 0 ≤ h ∧ h ≤ δ ∧ 0 ≤ x - h * ditzianWeight γ x / 2 ∧
      y = |f (x + h * ditzianWeight γ x / 2) - f (x - h * ditzianWeight γ x / 2)|} := by
  obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
  refine ⟨2 * max R 0, ?_⟩
  rintro _ ⟨h, x, hh0, _, hlo, rfl⟩
  have hstep : 0 ≤ h * ditzianWeight γ x / 2 :=
    div_nonneg (mul_nonneg hh0 (ditzianWeight_nonneg hγ0 hγ1 x)) zero_le_two
  have hhi : 0 ≤ x + h * ditzianWeight γ x / 2 := by linarith
  have h1 : |f (x + h * ditzianWeight γ x / 2)| ≤ max R 0 :=
    (by simpa [Real.norm_eq_abs] using hR ⟨_, hhi, rfl⟩ :
      |f (x + h * ditzianWeight γ x / 2)| ≤ R).trans (le_max_left R 0)
  have h2 : |f (x - h * ditzianWeight γ x / 2)| ≤ max R 0 :=
    (by simpa [Real.norm_eq_abs] using hR ⟨_, hlo, rfl⟩ :
      |f (x - h * ditzianWeight γ x / 2)| ≤ R).trans (le_max_left R 0)
  calc |f (x + h * ditzianWeight γ x / 2) - f (x - h * ditzianWeight γ x / 2)|
      ≤ |f (x + h * ditzianWeight γ x / 2)| + |f (x - h * ditzianWeight γ x / 2)| := abs_sub _ _
    _ ≤ max R 0 + max R 0 := add_le_add h1 h2
    _ = 2 * max R 0 := by ring

lemma le_ditzianTotikModulus {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → ℝ} (hf_bdd : Bornology.IsBounded (f '' Ici 0)) {δ h x : ℝ}
    (hh0 : 0 ≤ h) (hhδ : h ≤ δ) (hlo : 0 ≤ x - h * ditzianWeight γ x / 2) :
    |f (x + h * ditzianWeight γ x / 2) - f (x - h * ditzianWeight γ x / 2)| ≤
      ditzianTotikModulus γ f δ :=
  le_csSup (ditzianTotikModulus_bddAbove hγ0 hγ1 hf_bdd δ) ⟨h, x, hh0, hhδ, hlo, rfl⟩

/-- Weighted Sobolev class $W_\gamma$ associated with the Ditzian-Totik weight $\chi^\gamma$:
$\psi$ is continuous on $[0, \infty)$, satisfies the fundamental theorem of calculus
$\psi(b) - \psi(a) = \int_a^b \psi'(u)\,du$ for $0 \le a \le b$, has locally integrable
$|\psi'|$ on $[0, u]$, and satisfies $\|\chi^\gamma \psi'\|_\infty < \infty$. -/
@[nolint defsWithUnderscore]
def MemDitzianSobolev (γ : ℝ) (ψ ψ' : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Ici 0) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ u in a..b, ψ' u) = ψ b - ψ a) ∧
    (∀ u : ℝ, 0 < u → IntervalIntegrable (fun t : ℝ ↦ |ψ' t|) volume 0 u) ∧
    BddAbove (Set.range fun u : ℝ ↦ if 0 < u then ditzianWeight γ u * |ψ' u| else 0)

lemma memDitzianSobolev_def (γ : ℝ) (ψ ψ' : ℝ → ℝ) :
    MemDitzianSobolev γ ψ ψ' =
      (ContinuousOn ψ (Ici 0) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ u in a..b, ψ' u) = ψ b - ψ a) ∧
        (∀ u : ℝ, 0 < u → IntervalIntegrable (fun t : ℝ ↦ |ψ' t|) volume 0 u) ∧
        BddAbove (Set.range fun u : ℝ ↦ if 0 < u then ditzianWeight γ u * |ψ' u| else 0)) := by rfl

@[simp, grind =]
lemma memDitzianSobolev_iff {γ : ℝ} {ψ ψ' : ℝ → ℝ} :
    MemDitzianSobolev γ ψ ψ' ↔
      ContinuousOn ψ (Ici 0) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ u in a..b, ψ' u) = ψ b - ψ a) ∧
        (∀ u : ℝ, 0 < u → IntervalIntegrable (fun t : ℝ ↦ |ψ' t|) volume 0 u) ∧
        BddAbove (Set.range fun u : ℝ ↦
          if 0 < u then ditzianWeight γ u * |ψ' u| else 0) := by rfl

/-- Weighted supremum seminorm $\|\chi^\gamma \psi'\| = \sup_{u > 0} \chi^\gamma(u) |\psi'(u)|$. -/
@[nolint defsWithUnderscore]
noncomputable def peetreWeightNorm (γ : ℝ) (ψ' : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun u : ℝ ↦ if 0 < u then ditzianWeight γ u * |ψ' u| else 0)

/-- Supremum norm $\|g\| = \sup_{u \ge 0} |g(u)|$ on $[0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def supNormIci (g : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun u : ℝ ↦ if 0 ≤ u then |g u| else 0)

/-- Peetre's $K$-functional $K_{\chi^\gamma}(f, \delta) =
\inf_{(\psi, \psi') \in W_\gamma,\ \|f - \psi\|_\infty < \infty}
(\|f - \psi\| + \delta \|\chi^\gamma \psi'\|)$
(repairing the minus sign typo in line 240 of `arXiv:2503.02243v1`, and requiring
boundedness of $f - \psi$ on $[0, \infty)$ so the supremum norm is finite). -/
@[nolint defsWithUnderscore]
noncomputable def ditzianPeetreK (γ : ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ ψ ψ' : ℝ → ℝ, MemDitzianSobolev γ ψ ψ' ∧
    BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0) ∧
    y = supNormIci (fun u ↦ f u - ψ u) + δ * peetreWeightNorm γ ψ'}

lemma peetreWeightNorm_def (γ : ℝ) (ψ' : ℝ → ℝ) :
    peetreWeightNorm γ ψ' =
      sSup (Set.range fun u : ℝ ↦ if 0 < u then ditzianWeight γ u * |ψ' u| else 0) := by rfl

lemma supNormIci_def (g : ℝ → ℝ) :
    supNormIci g = sSup (Set.range fun u : ℝ ↦ if 0 ≤ u then |g u| else 0) := by rfl

lemma ditzianPeetreK_def (γ : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    ditzianPeetreK γ f δ =
      sInf {y : ℝ | ∃ ψ ψ' : ℝ → ℝ, MemDitzianSobolev γ ψ ψ' ∧
        BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0) ∧
        y = supNormIci (fun u ↦ f u - ψ u) + δ * peetreWeightNorm γ ψ'} := by rfl

lemma peetreWeightNorm_nonneg (γ : ℝ) (ψ' : ℝ → ℝ) :
    0 ≤ peetreWeightNorm γ ψ' := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, rfl⟩
  dsimp only
  split_ifs with hu
  · exact mul_nonneg (ditzianWeight_pos γ hu).le (abs_nonneg _)
  · exact le_rfl

lemma supNormIci_nonneg (g : ℝ → ℝ) :
    0 ≤ supNormIci g := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, rfl⟩
  dsimp only
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma ditzianPeetreK_nonneg (γ : ℝ) (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ ditzianPeetreK γ f δ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨η, η', _, _, rfl⟩
  exact add_nonneg (supNormIci_nonneg _) (mul_nonneg hδ (peetreWeightNorm_nonneg γ η'))

lemma ditzianWeight_mul_abs_le_peetreWeightNorm {γ : ℝ} {ψ ψ' : ℝ → ℝ}
    (hψ : MemDitzianSobolev γ ψ ψ') {u : ℝ} (hu : 0 < u) :
    ditzianWeight γ u * |ψ' u| ≤ peetreWeightNorm γ ψ' := by
  have hle := le_csSup (memDitzianSobolev_iff.mp hψ).2.2.2 ⟨u, rfl⟩
  have hite : (if 0 < u then ditzianWeight γ u * |ψ' u| else 0) = ditzianWeight γ u * |ψ' u| :=
    ite_eq_left_iff.mpr fun h ↦ absurd hu h
  exact hle.trans_eq' hite

lemma abs_le_supNormIci {g : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |g u| else 0))
    {u : ℝ} (hu : 0 ≤ u) :
    |g u| ≤ supNormIci g := by
  have hle := le_csSup hbdd ⟨u, rfl⟩
  have hite : (if 0 ≤ u then |g u| else 0) = |g u| := ite_eq_left_iff.mpr fun h ↦ absurd hu h
  exact hle.trans_eq' hite

lemma ditzianPeetreK_le {γ : ℝ} {f ψ ψ' : ℝ → ℝ} (hψ : MemDitzianSobolev γ ψ ψ')
    (hbdd : BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ditzianPeetreK γ f δ ≤ supNormIci (fun u ↦ f u - ψ u) + δ * peetreWeightNorm γ ψ' := by
  refine csInf_le ⟨0, ?_⟩ ⟨ψ, ψ', hψ, hbdd, rfl⟩
  rintro _ ⟨η, η', _, _, rfl⟩
  exact add_nonneg (supNormIci_nonneg _) (mul_nonneg hδ (peetreWeightNorm_nonneg γ η'))

/-! ### Weight-Adapted Coordinate $\Phi_\gamma$ and Ditzian-Totik Theorem 2.1.1 Upper Bound -/

lemma intervalIntegrable_rpow_neg_half {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-γ / 2)) volume a b ∧
      (∫ u in a..b, u ^ (-γ / 2)) = (b ^ (1 - γ / 2) - a ^ (1 - γ / 2)) / (1 - γ / 2) := by
  have h1γ : 0 < 1 - γ / 2 := by linarith
  let F : ℝ → ℝ := fun u ↦ u ^ (1 - γ / 2) / (1 - γ / 2)
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((Real.continuous_rpow_const h1γ.le).div_const _).continuousOn
  have hF_deriv : ∀ u ∈ Ioo a b, HasDerivAt F (u ^ (-γ / 2)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have hd :=
      (Real.hasDerivAt_rpow_const (p := 1 - γ / 2) (Or.inl hu_pos.ne')).div_const (1 - γ / 2)
    have hsimp : (1 - γ / 2) * u ^ (1 - γ / 2 - 1) / (1 - γ / 2) = u ^ (-γ / 2) := by
      rw [mul_div_cancel_left₀ _ h1γ.ne']
      congr 1; ring
    exact hd.congr_deriv hsimp
  have hint_ioc : IntegrableOn (fun u : ℝ ↦ u ^ (-γ / 2)) (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv fun u hu ↦
      Real.rpow_nonneg (le_trans ha hu.1.le) _
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-γ / 2)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_ioc
  have heq : (∫ u in a..b, u ^ (-γ / 2)) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hint
  refine ⟨hint, ?_⟩
  rw [heq]
  dsimp only [F]
  ring

lemma intervalIntegrable_ditzianWeight_inv {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ (ditzianWeight γ u)⁻¹) volume a b := by
  have hrpow := (intervalIntegrable_rpow_neg_half hγ0 hγ1 ha hab).1
  refine hrpow.mono_fun ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ (ditzianWeight γ u)⁻¹) (Ioo a b) := by
      refine ContinuousOn.inv₀ ?_ fun u hu ↦
        (ditzianWeight_pos γ (lt_of_le_of_lt ha hu.1)).ne'
      rw [show ditzianWeight γ = fun u : ℝ ↦ (u * (1 + u)) ^ (γ / 2) from rfl]
      exact ((continuous_id.mul (continuous_const.add continuous_id)).continuousOn).rpow_const
        fun u hu ↦ Or.inl (by
          have hu0 : 0 < u := lt_of_le_of_lt ha hu.1
          simp only [Pi.mul_apply, Pi.add_apply, id_eq]; positivity)
    rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have hw_pos : 0 < ditzianWeight γ u := ditzianWeight_pos γ hu_pos
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr hw_pos),
      abs_of_pos (Real.rpow_pos_of_pos hu_pos (-γ / 2)),
      show u ^ (-γ / 2) = (u ^ (γ / 2))⁻¹ by
        rw [show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg hu_pos.le]]
    refine inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) ?_
    rw [ditzianWeight_def]
    exact Real.rpow_le_rpow hu_pos.le (by nlinarith) (by positivity)

private noncomputable def ditzianCoord (γ x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, (ditzianWeight γ u)⁻¹

private lemma ditzianCoord_zero (γ : ℝ) : ditzianCoord γ 0 = 0 :=
  intervalIntegral.integral_same

private lemma ditzianCoord_sub {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    ditzianCoord γ y - ditzianCoord γ x = ∫ u in x..y, (ditzianWeight γ u)⁻¹ := by
  have h1 := intervalIntegrable_ditzianWeight_inv hγ0 hγ1 le_rfl hx
  have h2 := intervalIntegrable_ditzianWeight_inv hγ0 hγ1 hx hxy
  have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
  change ditzianCoord γ x + ∫ u in x..y, (ditzianWeight γ u)⁻¹ = ditzianCoord γ y at hsum
  linarith

private lemma ditzianCoord_sub_le_rpow {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    ditzianCoord γ y - ditzianCoord γ x ≤
      (y ^ (1 - γ / 2) - x ^ (1 - γ / 2)) / (1 - γ / 2) := by
  rw [ditzianCoord_sub hγ0 hγ1 hx hxy, ← (intervalIntegrable_rpow_neg_half hγ0 hγ1 hx hxy).2]
  refine intervalIntegral_mono_on_Ioo hxy
    (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 hx hxy)
    (intervalIntegrable_rpow_neg_half hγ0 hγ1 hx hxy).1 fun u hu ↦ ?_
  have hu_pos : 0 < u := lt_of_le_of_lt hx hu.1
  rw [show u ^ (-γ / 2) = (u ^ (γ / 2))⁻¹ by
    rw [show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg hu_pos.le]]
  refine inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) ?_
  rw [ditzianWeight_def]
  exact Real.rpow_le_rpow hu_pos.le (by nlinarith) (by positivity)

private lemma continuousOn_ditzianCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ContinuousOn (ditzianCoord γ) (Ici 0) := by
  have h1γ : 0 < 1 - γ / 2 := by linarith
  have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ (1 - γ / 2) / (1 - γ / 2)) (Ici 0) :=
    ((Real.continuous_rpow_const h1γ.le).div_const _).continuousOn
  rw [Metric.continuousOn_iff] at hcont_rpow ⊢
  intro x hx ε hε
  obtain ⟨δ, hδ0, hδ⟩ := hcont_rpow x hx ε hε
  refine ⟨δ, hδ0, fun y hy hyx ↦ ?_⟩
  have hxy := hδ y hy hyx
  rw [Real.dist_eq] at hxy ⊢
  rcases le_or_gt x y with hle | hgt
  · have hnn : 0 ≤ ditzianCoord γ y - ditzianCoord γ x := by
      rw [ditzianCoord_sub hγ0 hγ1 hx hle]
      exact intervalIntegral.integral_nonneg hle fun u _ ↦
        inv_nonneg.mpr (ditzianWeight_nonneg hγ0 hγ1 u)
    have hub := ditzianCoord_sub_le_rpow hγ0 hγ1 hx hle
    have hrpow_nn : 0 ≤ y ^ (1 - γ / 2) / (1 - γ / 2) - x ^ (1 - γ / 2) / (1 - γ / 2) := by
      rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hle h1γ.le)) h1γ.le
    rw [abs_of_nonneg hnn]
    rw [abs_of_nonneg hrpow_nn] at hxy
    linarith [show (y ^ (1 - γ / 2) - x ^ (1 - γ / 2)) / (1 - γ / 2) =
      y ^ (1 - γ / 2) / (1 - γ / 2) - x ^ (1 - γ / 2) / (1 - γ / 2) by ring]
  · have hnn : 0 ≤ ditzianCoord γ x - ditzianCoord γ y := by
      rw [ditzianCoord_sub hγ0 hγ1 hy hgt.le]
      exact intervalIntegral.integral_nonneg hgt.le fun u _ ↦
        inv_nonneg.mpr (ditzianWeight_nonneg hγ0 hγ1 u)
    have hub := ditzianCoord_sub_le_rpow hγ0 hγ1 hy hgt.le
    have hrpow_nn : 0 ≤ x ^ (1 - γ / 2) / (1 - γ / 2) - y ^ (1 - γ / 2) / (1 - γ / 2) := by
      rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hgt.le h1γ.le)) h1γ.le
    rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [abs_sub_comm, abs_of_nonneg hrpow_nn] at hxy
    linarith [show (x ^ (1 - γ / 2) - y ^ (1 - γ / 2)) / (1 - γ / 2) =
      x ^ (1 - γ / 2) / (1 - γ / 2) - y ^ (1 - γ / 2) / (1 - γ / 2) by ring]

private lemma strictMonoOn_ditzianCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    StrictMonoOn (ditzianCoord γ) (Ici 0) := by
  intro x hx y hy hxy
  have hpos : 0 < ditzianCoord γ y - ditzianCoord γ x := by
    rw [ditzianCoord_sub hγ0 hγ1 hx hxy.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 hx hxy.le)
      (fun u hu ↦ inv_pos.mpr (ditzianWeight_pos γ (lt_of_le_of_lt hx hu.1))) hxy
  linarith

private lemma tendsto_ditzianCoord_atTop {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Tendsto (ditzianCoord γ) atTop atTop := by
  have hc_pos : 0 < (2 : ℝ) ^ (-γ / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hlog_lim : Tendsto (fun x : ℝ ↦ ditzianCoord γ 1 + (2 : ℝ) ^ (-γ / 2) * Real.log x)
      atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.const_mul_atTop hc_pos)
  refine tendsto_atTop_mono' atTop ?_ hlog_lim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsplit := ditzianCoord_sub hγ0 hγ1 zero_le_one hx1
  have hint_inv : IntervalIntegrable (fun u : ℝ ↦ (2 : ℝ) ^ (-γ / 2) * u⁻¹) volume 1 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx1
      (continuousOn_const.mul
        (continuousOn_id.inv₀ fun u hu ↦ (lt_of_lt_of_le zero_lt_one hu.1).ne'))
  have hmono : (∫ u in (1 : ℝ)..x, (2 : ℝ) ^ (-γ / 2) * u⁻¹) ≤
      ∫ u in (1 : ℝ)..x, (ditzianWeight γ u)⁻¹ := by
    refine intervalIntegral.integral_mono_on hx1 hint_inv
      (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 zero_le_one hx1) fun u hu ↦ ?_
    have hu1 : 1 ≤ u := hu.1
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hquad : u * (1 + u) ≤ 2 * u ^ 2 := by nlinarith
    have hw_le : ditzianWeight γ u ≤ (2 : ℝ) ^ (γ / 2) * u := by
      have h1 : ditzianWeight γ u ≤ (2 * u ^ 2) ^ (γ / 2) := by
        rw [ditzianWeight_def]
        exact Real.rpow_le_rpow (by positivity) hquad (by positivity)
      have h2 : (2 * u ^ 2) ^ (γ / 2) = (2 : ℝ) ^ (γ / 2) * u ^ γ := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg u), ← Real.rpow_natCast,
          ← Real.rpow_mul hu0.le]
        congr 2; ring
      have h3 : u ^ γ ≤ u := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 hγ1
      calc ditzianWeight γ u ≤ (2 : ℝ) ^ (γ / 2) * u ^ γ := by linarith
        _ ≤ (2 : ℝ) ^ (γ / 2) * u := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hinv_ge : ((2 : ℝ) ^ (γ / 2) * u)⁻¹ ≤ (ditzianWeight γ u)⁻¹ :=
      inv_anti₀ (ditzianWeight_pos γ hu0) hw_le
    have heq_lhs : (2 : ℝ) ^ (-γ / 2) * u⁻¹ = ((2 : ℝ) ^ (γ / 2) * u)⁻¹ := by
      rw [mul_inv, show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg zero_le_two]
    linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hx0, div_one] at hmono
  linarith

private lemma hasDerivAt_ditzianCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ditzianCoord γ) ((ditzianWeight γ x)⁻¹) x := by
  have hcont_on : ContinuousOn (fun u : ℝ ↦ (ditzianWeight γ u)⁻¹) (Ioi 0) := by
    refine ContinuousOn.inv₀ ?_ fun u hu ↦ (ditzianWeight_pos γ hu).ne'
    rw [show ditzianWeight γ = fun u : ℝ ↦ (u * (1 + u)) ^ (γ / 2) from rfl]
    exact ((continuous_id.mul (continuous_const.add continuous_id)).continuousOn).rpow_const
      fun u hu ↦ Or.inl (by
        have hu0 : 0 < u := hu; simp only [Pi.mul_apply, Pi.add_apply, id_eq]; positivity)
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 le_rfl hx.le)
    (hcont_on.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hcont_on.continuousAt (Ioi_mem_nhds hx))

private lemma exists_ditzianCoord_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ x : ℝ, 0 ≤ x ∧ ditzianCoord γ x = u := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atTop.mp (tendsto_ditzianCoord_atTop hγ0 hγ1) u)
  have h0 : ditzianCoord γ 0 ≤ u := by rw [ditzianCoord_zero]; exact hu
  have hM : u ≤ ditzianCoord γ (max R 0) := hR (max R 0) (le_max_left R 0)
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc (le_max_right R 0)
    ((continuousOn_ditzianCoord hγ0 hγ1).mono Icc_subset_Ici_self) ⟨h0, hM⟩
  exact ⟨x, hx.1, hxu⟩

private noncomputable def ditzianInvCoord (γ u : ℝ) : ℝ :=
  if h : 0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ u then
    Classical.choose (exists_ditzianCoord_eq h.1 h.2.1 h.2.2)
  else 0

private lemma ditzianInvCoord_nonneg {γ : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    {u : ℝ} (_hu : 0 ≤ u) :
    0 ≤ ditzianInvCoord γ u := by
  dsimp only [ditzianInvCoord]
  split_ifs with h
  · exact (Classical.choose_spec (exists_ditzianCoord_eq h.1 h.2.1 h.2.2)).1
  · exact le_rfl

private lemma ditzianCoord_ditzianInvCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    ditzianCoord γ (ditzianInvCoord γ u) = u := by
  dsimp only [ditzianInvCoord]
  split_ifs with h
  · exact (Classical.choose_spec (exists_ditzianCoord_eq h.1 h.2.1 h.2.2)).2
  · exact absurd ⟨hγ0, hγ1, hu⟩ h

private lemma ditzianInvCoord_ditzianCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ditzianInvCoord γ (ditzianCoord γ x) = x := by
  have hu : 0 ≤ ditzianCoord γ x := by
    rw [← ditzianCoord_zero γ]
    exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl hx hx
  exact (strictMonoOn_ditzianCoord hγ0 hγ1).injOn
    (ditzianInvCoord_nonneg hγ0 hγ1 hu) hx (ditzianCoord_ditzianInvCoord hγ0 hγ1 hu)

private lemma strictMonoOn_ditzianInvCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    StrictMonoOn (ditzianInvCoord γ) (Ici 0) := by
  intro u hu v hv huv
  by_contra! hle
  have hcoord := (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn
    (ditzianInvCoord_nonneg hγ0 hγ1 hv) (ditzianInvCoord_nonneg hγ0 hγ1 hu) hle
  rw [ditzianCoord_ditzianInvCoord hγ0 hγ1 hv, ditzianCoord_ditzianInvCoord hγ0 hγ1 hu] at hcoord
  linarith

private lemma continuousOn_ditzianInvCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ContinuousOn (ditzianInvCoord γ) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  set x₀ : ℝ := ditzianInvCoord γ u₀
  have hx₀ : 0 ≤ x₀ := ditzianInvCoord_nonneg hγ0 hγ1 hu₀
  rcases eq_or_lt_of_le hx₀ with hx₀_zero | hx₀_pos
  · have hu₀_zero : u₀ = 0 := by
      rw [← ditzianCoord_ditzianInvCoord hγ0 hγ1 hu₀]
      change ditzianCoord γ x₀ = 0
      rw [← hx₀_zero, ditzianCoord_zero]
    set δ : ℝ := ditzianCoord γ ε
    have hδ0 : 0 < δ := by
      rw [← ditzianCoord_zero γ]
      exact strictMonoOn_ditzianCoord hγ0 hγ1 le_rfl hε.le hε
    refine ⟨δ, hδ0, fun u hu hud ↦ ?_⟩
    rw [Real.dist_eq, hu₀_zero, sub_zero, abs_of_nonneg hu] at hud
    have hψ_nn : 0 ≤ ditzianInvCoord γ u := ditzianInvCoord_nonneg hγ0 hγ1 hu
    have hψ_lt : ditzianInvCoord γ u < ε := by
      rw [← ditzianInvCoord_ditzianCoord hγ0 hγ1 hε.le]
      exact strictMonoOn_ditzianInvCoord hγ0 hγ1 hu (by linarith : 0 ≤ ditzianCoord γ ε) hud
    rw [Real.dist_eq]
    change |ditzianInvCoord γ u - x₀| < ε
    rw [← hx₀_zero, sub_zero, abs_of_nonneg hψ_nn]
    exact hψ_lt
  · set a : ℝ := max 0 (x₀ - ε / 2)
    set b : ℝ := x₀ + ε / 2
    have ha0 : 0 ≤ a := le_max_left 0 _
    have hax₀ : a < x₀ := max_lt hx₀_pos (by linarith)
    have hx₀b : x₀ < b := by dsimp only [b]; linarith
    have hb0 : 0 ≤ b := le_trans hx₀ hx₀b.le
    have hca : ditzianCoord γ a < u₀ := by
      rw [← ditzianCoord_ditzianInvCoord hγ0 hγ1 hu₀]
      exact strictMonoOn_ditzianCoord hγ0 hγ1 ha0 hx₀ hax₀
    have hcb : u₀ < ditzianCoord γ b := by
      rw [← ditzianCoord_ditzianInvCoord hγ0 hγ1 hu₀]
      exact strictMonoOn_ditzianCoord hγ0 hγ1 hx₀ hb0 hx₀b
    set δ : ℝ := min (u₀ - ditzianCoord γ a) (ditzianCoord γ b - u₀)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun u hu hud ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hud
    have hca_le : 0 ≤ ditzianCoord γ a := by
      rw [← ditzianCoord_zero γ]
      exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl ha0 ha0
    have hcb_le : 0 ≤ ditzianCoord γ b := by
      rw [← ditzianCoord_zero γ]
      exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl hb0 hb0
    have hlt_a : ditzianCoord γ a < u := by
      linarith [hud.1, min_le_left (u₀ - ditzianCoord γ a) (ditzianCoord γ b - u₀)]
    have hlt_b : u < ditzianCoord γ b := by
      linarith [hud.2, min_le_right (u₀ - ditzianCoord γ a) (ditzianCoord γ b - u₀)]
    have ha_lt : a < ditzianInvCoord γ u := by
      rw [← ditzianInvCoord_ditzianCoord hγ0 hγ1 ha0]
      exact strictMonoOn_ditzianInvCoord hγ0 hγ1 hca_le hu hlt_a
    have hlt_b' : ditzianInvCoord γ u < b := by
      rw [← ditzianInvCoord_ditzianCoord hγ0 hγ1 hb0]
      exact strictMonoOn_ditzianInvCoord hγ0 hγ1 hu hcb_le hlt_b
    rw [Real.dist_eq, abs_lt]
    have ha_ge : x₀ - ε / 2 ≤ a := le_max_right 0 _
    dsimp only [b] at hlt_b'
    change -ε < ditzianInvCoord γ u - x₀ ∧ ditzianInvCoord γ u - x₀ < ε
    constructor <;> linarith

private lemma hasDerivAt_ditzianInvCoord {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (ditzianInvCoord γ) (ditzianWeight γ (ditzianInvCoord γ u)) u := by
  set x : ℝ := ditzianInvCoord γ u
  have hx_nn : 0 ≤ x := ditzianInvCoord_nonneg hγ0 hγ1 hu.le
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_nn with hx0 | hxp
    · exfalso
      have hu0 : u = 0 := by
        rw [← ditzianCoord_ditzianInvCoord hγ0 hγ1 hu.le]
        change ditzianCoord γ x = 0
        rw [← hx0, ditzianCoord_zero]
      linarith
    · exact hxp
  have hcont : ContinuousAt (ditzianInvCoord γ) u :=
    (continuousOn_ditzianInvCoord hγ0 hγ1).continuousAt (Ici_mem_nhds hu)
  have hd_coord := hasDerivAt_ditzianCoord hγ0 hγ1 hx_pos
  have hne : (ditzianWeight γ x)⁻¹ ≠ 0 := inv_ne_zero (ditzianWeight_pos γ hx_pos).ne'
  have hinv := hd_coord.of_local_left_inverse hcont hne
    (by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ditzianCoord_ditzianInvCoord hγ0 hγ1 (le_of_lt hv))
  rwa [inv_inv] at hinv

private lemma ditzianInvCoord_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {u v δ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvδ : v ≤ u + δ) :
    ditzianInvCoord γ v - ditzianInvCoord γ u ≤
      2 * δ * ditzianWeight γ ((ditzianInvCoord γ u + ditzianInvCoord γ v) / 2) := by
  set a : ℝ := ditzianInvCoord γ u
  set b : ℝ := ditzianInvCoord γ v
  have ha : 0 ≤ a := ditzianInvCoord_nonneg hγ0 hγ1 hu
  have hab : a ≤ b :=
    (strictMonoOn_ditzianInvCoord hγ0 hγ1).monotoneOn hu (hu.trans huv) huv
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [← heq, sub_self]
    exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) (ditzianWeight_nonneg hγ0 hγ1 _)
  · set m : ℝ := (a + b) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hwm_pos : 0 < ditzianWeight γ m := ditzianWeight_pos γ hm_pos
    have h4 : (4 : ℝ) ^ (γ / 2) ≤ 2 := by
      calc (4 : ℝ) ^ (γ / 2) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have hint_low : (∫ _ in a..b, (2 * ditzianWeight γ m)⁻¹) ≤
        ∫ t in a..b, (ditzianWeight γ t)⁻¹ := by
      refine intervalIntegral_mono_on_Ioo hab intervalIntegrable_const
        (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 ha hab) fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
      have ht_le_2m : t ≤ 2 * m := by dsimp only [m]; linarith [ht.2]
      have h1t_le : 1 + t ≤ 2 * (1 + m) := by linarith
      have hprod_le : t * (1 + t) ≤ 4 * (m * (1 + m)) := by nlinarith
      have hwt_le : ditzianWeight γ t ≤ 2 * ditzianWeight γ m := by
        calc ditzianWeight γ t ≤ (4 * (m * (1 + m))) ^ (γ / 2) := by
              rw [ditzianWeight_def]
              exact Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
          _ = (4 : ℝ) ^ (γ / 2) * ditzianWeight γ m := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ditzianWeight_def]
          _ ≤ 2 * ditzianWeight γ m := mul_le_mul_of_nonneg_right h4 hwm_pos.le
      exact inv_anti₀ (ditzianWeight_pos γ ht_pos) hwt_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_low
    have hcoord_eq : (∫ t in a..b, (ditzianWeight γ t)⁻¹) = v - u := by
      rw [← ditzianCoord_sub hγ0 hγ1 ha hab]
      dsimp only [a, b]
      rw [ditzianCoord_ditzianInvCoord hγ0 hγ1 (hu.trans huv),
        ditzianCoord_ditzianInvCoord hγ0 hγ1 hu]
    have hfrac_le : (b - a) * (2 * ditzianWeight γ m)⁻¹ ≤ δ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac_le (by positivity : 0 ≤ 2 * ditzianWeight γ m)
    rw [mul_assoc, inv_mul_cancel₀ (by positivity : 2 * ditzianWeight γ m ≠ 0), mul_one] at hmul
    linarith [show δ * (2 * ditzianWeight γ m) = 2 * δ * ditzianWeight γ m by ring]

private lemma abs_sub_ditzianInvCoord_le_ditzianTotikModulus_of_quarter
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → ℝ} (hf_bdd : Bornology.IsBounded (f '' Ici 0))
    {δ u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvδ : v ≤ u + δ / 4) :
    |f (ditzianInvCoord γ v) - f (ditzianInvCoord γ u)| ≤ ditzianTotikModulus γ f δ := by
  set a : ℝ := ditzianInvCoord γ u
  set b : ℝ := ditzianInvCoord γ v
  have ha : 0 ≤ a := ditzianInvCoord_nonneg hγ0 hγ1 hu
  have hab : a ≤ b := (strictMonoOn_ditzianInvCoord hγ0 hγ1).monotoneOn hu (hu.trans huv) huv
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [← heq, sub_self, abs_zero]; exact ditzianTotikModulus_nonneg γ f δ
  · set x : ℝ := (a + b) / 2
    have hx_pos : 0 < x := by dsimp only [x]; linarith
    have hwx_pos : 0 < ditzianWeight γ x := ditzianWeight_pos γ hx_pos
    have hchord := ditzianInvCoord_sub_le hγ0 hγ1 hu huv hvδ
    set h : ℝ := (b - a) / ditzianWeight γ x
    have hh_nn : 0 ≤ h := div_nonneg (by linarith) hwx_pos.le
    have hh_le : h ≤ δ := by
      refine (div_le_iff₀ hwx_pos).mpr ?_
      linarith [show 2 * (δ / 4) * ditzianWeight γ x = (δ / 2) * ditzianWeight γ x by ring,
        show 0 ≤ δ * ditzianWeight γ x by linarith]
    have hhalf : h * ditzianWeight γ x / 2 = (b - a) / 2 := by
      dsimp only [h]; field_simp [hwx_pos.ne']
    have hlo : x - h * ditzianWeight γ x / 2 = a := by dsimp only [x]; linarith
    have hhi : x + h * ditzianWeight γ x / 2 = b := by dsimp only [x]; linarith
    rw [← hhi, ← hlo]
    exact le_ditzianTotikModulus hγ0 hγ1 hf_bdd hh_nn hh_le (by rwa [hlo])

private noncomputable def steklovAvg (γ : ℝ) (f : ℝ → ℝ) (δ u : ℝ) : ℝ :=
  δ⁻¹ * ∫ w in u..(u + δ), f (ditzianInvCoord γ w)

/-- Existence of a Steklov-mollified function `(ψ, ψ') ∈ W_γ` simultaneously approximating `f`
within `4 ω_{χ^γ}(f, δ)` in sup norm and satisfying `δ ‖χ^γ ψ'‖ ≤ 4 ω_{χ^γ}(f, δ)`. -/
lemma exists_steklov_ditzianSobolev
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Ici 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ ψ' : ℝ → ℝ,
      MemDitzianSobolev γ ψ ψ' ∧
      BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0) ∧
      supNormIci (fun u ↦ f u - ψ u) ≤ 4 * ditzianTotikModulus γ f δ ∧
      δ * peetreWeightNorm γ ψ' ≤ 4 * ditzianTotikModulus γ f δ := by
  set ω : ℝ := ditzianTotikModulus γ f δ
  have hω_nn : 0 ≤ ω := ditzianTotikModulus_nonneg γ f δ
  let g : ℝ → ℝ := fun w ↦ f (ditzianInvCoord γ w)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf_cont.comp (continuousOn_ditzianInvCoord hγ0 hγ1) fun w hw ↦
      ditzianInvCoord_nonneg hγ0 hγ1 hw
  have hg_osc : ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ u + δ → |g w - g u| ≤ 4 * ω := by
    intro u w hu huw hwδ
    let p : ℕ → ℝ := fun k ↦ u + (k : ℝ) / 4 * (w - u)
    have hstep : ∀ k : ℕ, k ≤ 3 → |g (p (k + 1)) - g (p k)| ≤ ω := fun k hk3 ↦ by
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hpk : 0 ≤ p k := by dsimp only [p]; positivity
      have hpk_le : p k ≤ p (k + 1) := by dsimp only [p]; push_cast; nlinarith
      have hpk_δ : p (k + 1) ≤ p k + δ / 4 := by dsimp only [p]; push_cast; linarith
      exact abs_sub_ditzianInvCoord_le_ditzianTotikModulus_of_quarter
        hγ0 hγ1 hf_bdd hpk hpk_le hpk_δ
    have hp0 : p 0 = u := by dsimp only [p]; simp
    have hp4 : p 4 = w := by dsimp only [p]; push_cast; ring
    have h0 := hstep 0 (by omega)
    have h1 := hstep 1 (by omega)
    have h2 := hstep 2 (by omega)
    have h3 := hstep 3 (by omega)
    calc |g w - g u| = |g (p 4) - g (p 0)| := by rw [hp4, hp0]
      _ ≤ |g (p 4) - g (p 3)| + |g (p 3) - g (p 2)| +
            |g (p 2) - g (p 1)| + |g (p 1) - g (p 0)| := by
          linarith [abs_sub_le (g (p 4)) (g (p 3)) (g (p 0)),
            abs_sub_le (g (p 3)) (g (p 2)) (g (p 0)),
            abs_sub_le (g (p 2)) (g (p 1)) (g (p 0))]
      _ ≤ ω + ω + ω + ω := by linarith
      _ = 4 * ω := by ring
  let ψ : ℝ → ℝ := fun x ↦ steklovAvg γ f δ (ditzianCoord γ x)
  let ψ' : ℝ → ℝ := fun x ↦
    if 0 < x then (g (ditzianCoord γ x + δ) - g (ditzianCoord γ x)) / (δ * ditzianWeight γ x)
    else 0
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
    ContinuousOn.intervalIntegrable_of_Icc hab (hg_cont.mono fun t ht ↦ le_trans ha ht.1)
  have hsteklov_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (steklovAvg γ f δ) ((g (u + δ) - g u) / δ) u := by
    intro u hu
    have hg_ioi : ContinuousOn g (Ioi 0) := hg_cont.mono Ioi_subset_Ici_self
    have hud_pos : 0 < u + δ := by linarith
    have h1 : HasDerivAt (fun v : ℝ ↦ ∫ w in (0 : ℝ)..v, g w) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg_int 0 u le_rfl hu.le)
        (hg_ioi.stronglyMeasurableAtFilter isOpen_Ioi u hu)
        (hg_ioi.continuousAt (Ioi_mem_nhds hu))
    have h2 : HasDerivAt (fun v : ℝ ↦ ∫ w in (0 : ℝ)..(v + δ), g w) (g (u + δ)) u := by
      have hc := (intervalIntegral.integral_hasDerivAt_right (hg_int 0 (u + δ) le_rfl hud_pos.le)
        (hg_ioi.stronglyMeasurableAtFilter isOpen_Ioi (u + δ) hud_pos)
        (hg_ioi.continuousAt (Ioi_mem_nhds hud_pos))).comp u ((hasDerivAt_id u).add_const δ)
      exact hc.congr_deriv (mul_one _)
    have hsub := h2.sub h1
    have heq_fn : steklovAvg γ f δ =ᶠ[𝓝 u]
        fun v : ℝ ↦ δ⁻¹ * ((∫ w in (0 : ℝ)..(v + δ), g w) - ∫ w in (0 : ℝ)..v, g w) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      dsimp only [steklovAvg]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 v le_rfl (le_of_lt hv)) (hg_int v (v + δ) (le_of_lt hv) (by linarith))
      change (∫ w in (0 : ℝ)..v, g w) + (∫ w in v..(v + δ), g w) =
        ∫ w in (0 : ℝ)..(v + δ), g w at hadj
      congr 1; linarith
    refine ((hsub.const_mul δ⁻¹).congr_of_eventuallyEq heq_fn).congr_deriv ?_
    ring
  have hsteklov_cont : ContinuousOn (steklovAvg γ f δ) (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro u₀ hu₀ ε hε
    rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
    · obtain ⟨M, hM⟩ := hf_bdd.subset_closedBall 0
      set B₀ : ℝ := max M 0 + 1
      have hB₀ : 0 < B₀ := by positivity
      have hg_bdd : ∀ w : ℝ, 0 ≤ w → |g w| ≤ B₀ := fun w hw ↦ by
        have h1 : |g w| ≤ M := by
          simpa [Real.norm_eq_abs] using
            hM ⟨ditzianInvCoord γ w, ditzianInvCoord_nonneg hγ0 hγ1 hw, rfl⟩
        dsimp only [B₀]; linarith [le_max_left M 0]
      refine ⟨min δ (ε * δ / (2 * B₀)), lt_min hδ (by positivity), fun u hu hud ↦ ?_⟩
      have hu_nn : 0 ≤ u := hu
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn] at hud
      have hu_lt_δ : u < δ := lt_of_lt_of_le hud (min_le_left _ _)
      have hδu : δ ≤ u + δ := by linarith
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 u le_rfl hu_nn) (hg_int u δ hu_nn hu_lt_δ.le)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int u δ hu_nn hu_lt_δ.le) (hg_int δ (u + δ) hδ.le hδu)
      have hdiff : steklovAvg γ f δ u - steklovAvg γ f δ 0 =
          δ⁻¹ * ((∫ w in δ..(u + δ), g w) - ∫ w in (0 : ℝ)..u, g w) := by
        dsimp only [steklovAvg]
        rw [zero_add, ← hsplit1, ← hsplit2]
        ring
      have h1 : |∫ w in (0 : ℝ)..u, g w| ≤ B₀ * u := by
        calc |∫ w in (0 : ℝ)..u, g w|
            ≤ ∫ w in (0 : ℝ)..u, |g w| := intervalIntegral.abs_integral_le_integral_abs hu_nn
          _ ≤ ∫ _ in (0 : ℝ)..u, B₀ :=
              intervalIntegral.integral_mono_on hu_nn (hg_int 0 u le_rfl hu_nn).abs
                intervalIntegrable_const fun w hw ↦ hg_bdd w hw.1
          _ = B₀ * u := by simp [smul_eq_mul, mul_comm]
      have h2 : |∫ w in δ..(u + δ), g w| ≤ B₀ * u := by
        calc |∫ w in δ..(u + δ), g w|
            ≤ ∫ w in δ..(u + δ), |g w| := intervalIntegral.abs_integral_le_integral_abs hδu
          _ ≤ ∫ _ in δ..(u + δ), B₀ :=
              intervalIntegral.integral_mono_on hδu (hg_int δ (u + δ) hδ.le hδu).abs
                intervalIntegrable_const fun w hw ↦ hg_bdd w (hδ.le.trans hw.1)
          _ = B₀ * u := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      have hub : δ⁻¹ * |(∫ w in δ..(u + δ), g w) - ∫ w in (0 : ℝ)..u, g w| ≤
          δ⁻¹ * (2 * B₀ * u) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hδ).le
        calc |(∫ w in δ..(u + δ), g w) - ∫ w in (0 : ℝ)..u, g w|
            ≤ |∫ w in δ..(u + δ), g w| + |∫ w in (0 : ℝ)..u, g w| := abs_sub _ _
          _ ≤ B₀ * u + B₀ * u := add_le_add h2 h1
          _ = 2 * B₀ * u := by ring
      have hu_lt2 : u < ε * δ / (2 * B₀) := lt_of_lt_of_le hud (min_le_right _ _)
      calc δ⁻¹ * |(∫ w in δ..(u + δ), g w) - ∫ w in (0 : ℝ)..u, g w|
          ≤ δ⁻¹ * (2 * B₀ * u) := hub
        _ < δ⁻¹ * (2 * B₀ * (ε * δ / (2 * B₀))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu_lt2 (by positivity)) (inv_pos.mpr hδ)
        _ = ε := by field_simp [hδ.ne', hB₀.ne']
    · obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp
        (hsteklov_deriv u₀ hu₀_pos).continuousAt ε hε
      exact ⟨δ₁, hδ₁, fun u _ hu ↦ hcont₁ hu⟩
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    hsteklov_cont.comp (continuousOn_ditzianCoord hγ0 hγ1) fun x hx ↦ by
      rw [← ditzianCoord_zero γ]
      exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl hx hx
  have hψ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hcx_pos : 0 < ditzianCoord γ x := by
      rw [← ditzianCoord_zero γ]
      exact strictMonoOn_ditzianCoord hγ0 hγ1 le_rfl hx.le hx
    have hcomp := (hsteklov_deriv (ditzianCoord γ x) hcx_pos).comp x
      (hasDerivAt_ditzianCoord hγ0 hγ1 hx)
    refine hcomp.congr_deriv ?_
    dsimp only [ψ']
    split_ifs
    field_simp [hδ.ne', (ditzianWeight_pos γ hx).ne']
  have hψ'_bdd_pt : ∀ x : ℝ, 0 < x → ditzianWeight γ x * |ψ' x| ≤ (4 * ω) / δ := by
    intro x hx
    dsimp only [ψ']
    split_ifs
    rw [abs_div, abs_of_pos (mul_pos hδ (ditzianWeight_pos γ hx))]
    have hcx_nn : 0 ≤ ditzianCoord γ x := by
      rw [← ditzianCoord_zero γ]
      exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl hx.le hx.le
    have hosc := hg_osc (ditzianCoord γ x) (ditzianCoord γ x + δ) hcx_nn (by linarith) le_rfl
    have hsimp : ditzianWeight γ x *
        (|g (ditzianCoord γ x + δ) - g (ditzianCoord γ x)| / (δ * ditzianWeight γ x)) =
        |g (ditzianCoord γ x + δ) - g (ditzianCoord γ x)| / δ := by
      have hwne := (ditzianWeight_pos γ hx).ne'
      field_simp [hδ.ne', hwne]
    rw [hsimp]
    exact div_le_div_of_nonneg_right hosc hδ.le
  have hψ'_contOn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ContinuousOn ψ' (Ioo a b) := by
    intro a b ha hab
    have heq_on : EqOn ψ'
        (fun t : ℝ ↦ (g (ditzianCoord γ t + δ) - g (ditzianCoord γ t)) / (δ * ditzianWeight γ t))
        (Ioo a b) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
      dsimp only [ψ']
      split_ifs
      rfl
    refine ContinuousOn.congr ?_ heq_on
    have hcoord_sub : ContinuousOn (ditzianCoord γ) (Ioo a b) :=
      (continuousOn_ditzianCoord hγ0 hγ1).mono fun t ht ↦ le_trans ha ht.1.le
    have hnum : ContinuousOn (fun t : ℝ ↦ g (ditzianCoord γ t + δ) - g (ditzianCoord γ t))
        (Ioo a b) := by
      refine ContinuousOn.sub ?_ ?_
      · refine hg_cont.comp (hcoord_sub.add continuousOn_const) fun t ht ↦ ?_
        have ht0 : 0 ≤ t := le_trans ha ht.1.le
        have hct : 0 ≤ ditzianCoord γ t := by
          rw [← ditzianCoord_zero γ]
          exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl ht0 ht0
        change 0 ≤ ditzianCoord γ t + δ; linarith
      · refine hg_cont.comp hcoord_sub fun t ht ↦ ?_
        have ht0 : 0 ≤ t := le_trans ha ht.1.le
        rw [← ditzianCoord_zero γ]
        exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl ht0 ht0
    refine hnum.div ?_ fun t ht ↦
      (mul_pos hδ (ditzianWeight_pos γ (lt_of_le_of_lt ha ht.1))).ne'
    rw [show ditzianWeight γ = fun t : ℝ ↦ (t * (1 + t)) ^ (γ / 2) from rfl]
    exact continuousOn_const.mul
      (((continuous_id.mul (continuous_const.add continuous_id)).continuousOn).rpow_const
        fun t ht ↦ Or.inl (by
          have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
          simp only [Pi.mul_apply, Pi.add_apply, id_eq]; positivity))
  have hψ'_int : ∀ u : ℝ, 0 < u → IntervalIntegrable (fun t : ℝ ↦ |ψ' t|) volume 0 u := by
    intro u hu
    have hdom := (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 le_rfl hu.le).const_mul ((4 * ω) / δ)
    refine hdom.mono_fun ?_ ?_
    · rw [uIoc_of_le hu.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hψ'_contOn 0 u le_rfl hu.le).abs.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hu.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hw_pos : 0 < ditzianWeight γ t := ditzianWeight_pos γ ht.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hw_pos.le))]
      calc |ψ' t| = (ditzianWeight γ t * |ψ' t|) * (ditzianWeight γ t)⁻¹ := by
            field_simp [hw_pos.ne']
        _ ≤ (4 * ω / δ) * (ditzianWeight γ t)⁻¹ :=
            mul_le_mul_of_nonneg_right (hψ'_bdd_pt t ht.1) (inv_nonneg.mpr hw_pos.le)
  have hψ'_int_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable ψ' volume a b := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact IntervalIntegrable.refl
    · have h0b := (hψ'_int b (lt_of_le_of_lt ha hlt)).mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le (le_trans ha hlt.le)]
        exact Icc_subset_Icc ha le_rfl)
      have hmeas : AEStronglyMeasurable ψ' (volume.restrict (uIoc a b)) := by
        rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (hψ'_contOn a b ha hab).aestronglyMeasurable measurableSet_Ioo
      exact h0b.mono_fun' hmeas (Filter.Eventually.of_forall fun t ↦ (Real.norm_eq_abs (ψ' t)).le)
  have hmem_sob : MemDitzianSobolev γ ψ ψ' := by
    refine ⟨hψ_cont, fun a b ha hab ↦ ?_, hψ'_int, ⟨4 * ω / δ, ?_⟩⟩
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hψ_cont.mono fun t ht ↦ le_trans ha ht.1)
        (fun t ht ↦ hψ_deriv t (lt_of_le_of_lt ha ht.1))
        (hψ'_int_ab a b ha hab)
    · rintro _ ⟨x, rfl⟩
      dsimp only
      split_ifs with hx
      · exact hψ'_bdd_pt x hx
      · positivity
  have hweight_norm : peetreWeightNorm γ ψ' ≤ 4 * ω / δ := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨x, rfl⟩
    dsimp only
    split_ifs with hx
    · exact hψ'_bdd_pt x hx
    · positivity
  have hdiff_pt : ∀ x : ℝ, 0 ≤ x → |f x - ψ x| ≤ 4 * ω := by
    intro x hx
    set u : ℝ := ditzianCoord γ x
    have hu : 0 ≤ u := by
      dsimp only [u]; rw [← ditzianCoord_zero γ]
      exact (strictMonoOn_ditzianCoord hγ0 hγ1).monotoneOn le_rfl hx hx
    have hfx_eq : f x = g u := by
      dsimp only [g, u]
      rw [ditzianInvCoord_ditzianCoord hγ0 hγ1 hx]
    have hgu_int : (∫ _ in u..(u + δ), g u) = δ * g u := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hdiff_eq : f x - ψ x = δ⁻¹ * ∫ w in u..(u + δ), (g u - g w) := by
      dsimp only [ψ, steklovAvg]
      calc f x - δ⁻¹ * ∫ w in u..(u + δ), g w
          = δ⁻¹ * (δ * g u - ∫ w in u..(u + δ), g w) := by rw [hfx_eq]; field_simp [hδ.ne']
        _ = δ⁻¹ * ((∫ _ in u..(u + δ), g u) - ∫ w in u..(u + δ), g w) := by rw [hgu_int]
        _ = δ⁻¹ * ∫ w in u..(u + δ), (g u - g w) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hg_int u (u + δ) hu (by linarith))]
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have hint_le : |∫ w in u..(u + δ), (g u - g w)| ≤ 4 * ω * δ := by
      calc |∫ w in u..(u + δ), (g u - g w)|
          ≤ ∫ w in u..(u + δ), |g u - g w| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in u..(u + δ), (4 * ω) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_const.sub (hg_int u (u + δ) hu (by linarith))).abs
              intervalIntegrable_const fun w hw ↦ ?_
            rw [abs_sub_comm]
            exact hg_osc u w hu hw.1 hw.2
        _ = 4 * ω * δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc δ⁻¹ * |∫ w in u..(u + δ), (g u - g w)|
        ≤ δ⁻¹ * (4 * ω * δ) := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hδ).le
      _ = 4 * ω := by field_simp [hδ.ne']
  have hbdd_diff : BddAbove (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x - ψ x| else 0) := by
    refine ⟨4 * ω, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    split_ifs with hx
    · exact hdiff_pt x hx
    · positivity
  have hsup_norm : supNormIci (fun x ↦ f x - ψ x) ≤ 4 * ω :=
    Real.sSup_le (by
      rintro _ ⟨x, rfl⟩
      dsimp only
      split_ifs with hx
      · exact hdiff_pt x hx
      · positivity) (by positivity)
  have hmul_le : δ * peetreWeightNorm γ ψ' ≤ 4 * ω := by
    calc δ * peetreWeightNorm γ ψ' ≤ δ * (4 * ω / δ) :=
          mul_le_mul_of_nonneg_left hweight_norm hδ.le
      _ = 4 * ω := by field_simp [hδ.ne']
  exact ⟨ψ, ψ', hmem_sob, hbdd_diff, hsup_norm, hmul_le⟩

/-- Ditzian-Totik Theorem 2.1.1 upper bound (Eq. `(3.3)` of `arXiv:2503.02243v1`), proved
unconditionally from Mathlib: for $0 \le \gamma \le 1$, $\delta > 0$, and every bounded continuous
function $f$ on $[0, \infty)$,
$$K_{\chi^\gamma}(f, \delta) \le 8\,\varpi_{\chi^\gamma}(f, \delta).$$ -/
theorem ditzianPeetreK_le_mul_ditzianTotikModulus
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Ici 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ditzianPeetreK γ f δ ≤ 8 * ditzianTotikModulus γ f δ := by
  obtain ⟨ψ, ψ', hmem_sob, hbdd_diff, hsup_norm, hmul_le⟩ :=
    exists_steklov_ditzianSobolev hγ0 hγ1 hf_cont hf_bdd hδ
  have hk_le := ditzianPeetreK_le (f := f) hmem_sob hbdd_diff hδ.le
  linarith

/-- Non-degeneracy witness for `ditzianPeetreK`: for `f(u) = min u 1`, `γ = 0`, and `δ = 1`,
`K_{\chi^0}(f, 1) ≥ 1 / 2 > 0`, ruling out `Real.sSup` totalization collapse. -/
theorem ditzianPeetreK_min_pos :
    0 < ditzianPeetreK 0 (fun u : ℝ ↦ min u 1) 1 := by
  set f : ℝ → ℝ := fun u ↦ min u 1
  have hmem0 : MemDitzianSobolev 0 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
    refine ⟨continuousOn_const, fun a b _ _ ↦ by simp, fun u _ ↦ by simp, ⟨0, ?_⟩⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    split_ifs <;> simp
  have hbdd0 : BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - 0| else 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    split_ifs with hu
    · rw [sub_zero, abs_of_nonneg (le_min hu zero_le_one)]
      exact min_le_right _ _
    · exact zero_le_one
  have hne : {y : ℝ | ∃ ψ ψ' : ℝ → ℝ, MemDitzianSobolev 0 ψ ψ' ∧
      BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0) ∧
      y = supNormIci (fun u ↦ f u - ψ u) + 1 * peetreWeightNorm 0 ψ'}.Nonempty :=
    ⟨_, _, _, hmem0, hbdd0, rfl⟩
  have hlow : (1 / 2 : ℝ) ≤ ditzianPeetreK 0 f 1 := by
    refine le_csInf hne ?_
    rintro _ ⟨ψ, ψ', hψ, hbdd, rfl⟩
    set E : ℝ := supNormIci (fun u ↦ f u - ψ u)
    set W : ℝ := peetreWeightNorm 0 ψ'
    have hW_nn : 0 ≤ W := peetreWeightNorm_nonneg 0 ψ'
    have h0 : |f 0 - ψ 0| ≤ E := abs_le_supNormIci hbdd le_rfl
    have h1 : |f 1 - ψ 1| ≤ E := abs_le_supNormIci hbdd zero_le_one
    have hftc : (∫ u in (0 : ℝ)..1, ψ' u) = ψ 1 - ψ 0 := hψ.2.1 0 1 le_rfl zero_le_one
    have hint_le : |ψ 1 - ψ 0| ≤ W := by
      rw [← hftc]
      calc |∫ u in (0 : ℝ)..1, ψ' u|
          ≤ ∫ u in (0 : ℝ)..1, |ψ' u| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, W := by
            refine intervalIntegral_mono_on_Ioo zero_le_one (hψ.2.2.1 1 zero_lt_one)
              intervalIntegrable_const fun u hu ↦ ?_
            have hw := ditzianWeight_mul_abs_le_peetreWeightNorm hψ hu.1
            rwa [ditzianWeight_zero_left, one_mul] at hw
        _ = W := by simp
    have hf0 : f 0 = 0 := min_eq_left zero_le_one
    have hf1 : f 1 = 1 := min_eq_left le_rfl
    have htri : (1 : ℝ) ≤ |f 1 - ψ 1| + |ψ 1 - ψ 0| + |f 0 - ψ 0| := by
      have ht1 := abs_sub_le (f 1) (ψ 1) (f 0)
      have ht2 := abs_sub_le (ψ 1) (ψ 0) (f 0)
      have h10 : |f 1 - f 0| = 1 := by rw [hf1, hf0, sub_zero, abs_one]
      rw [abs_sub_comm (ψ 0) (f 0)] at ht2
      linarith
    linarith
  linarith

end Papers.arxiv_2503_02243
