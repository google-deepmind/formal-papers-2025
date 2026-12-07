module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.PartialTheta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# The Partial Theta Operator and Generalized Lambert Series (Sections 1, 3–6)

This module formalizes Sections 1, 3, 4, 5, and 6 of Ronald Orozco López, *"A Resolvent Approach
to Generalized Lambert Series and $q$-Series Identities"* (`arXiv:2507.15160v2`), under standard
Lean axioms.

## Main declarations

* `weightedClassicalLambert`, `weightedClassicalLambert_def`: weighted classical Lambert series
  from Section 1 and Section 3.3 Example 3.
* `lambdaDeriv`, `lambdaDeriv_def`, `lambdaDeriv_of_ne_zero`, `lambdaDeriv_zero`,
  `lambdaDeriv_zero_of_tendsto`, `lambdaDeriv_eq_sub_qDeriv`, `qDeriv_eq_sub_lambdaDeriv`:
  the $q$-derivative operator $\mathbf{D}_q$ (alias of `QCalculus.lambdaDeriv`), its evaluation
  rules, and its bridge to Jackson's $q$-derivative `QCalculus.qDeriv`.
* `lambdaDeriv_linear_of_ne_zero`, `lambdaDeriv_linear`, `lambdaDeriv_const`,
  `lambdaDeriv_pow_zero`, `lambdaDeriv_pow`, `lambdaDeriv_zpow`, `lambdaDeriv_mul_of_ne_zero`,
  `lambdaDeriv_mul_of_ne_zero_left`, `lambdaDeriv_mul_of_ne_zero_eq`,
  `lambdaDeriv_div_of_ne_zero`, `lambdaDeriv_div_of_ne_zero_eq`, `iterate_lambdaDeriv_zero`,
  `iterate_lambdaDeriv`, `iterate_lambdaDeriv_mul`, `iterate_lambdaDeriv_prod`: algebraic,
  product, quotient, and iterative Leibniz rules for $\mathbf{D}_q$ (Section 3.1).
* `qDilation`, `iterate_qDilation`, `lambdaDeriv_eq_qDilation`,
  `pow_mul_iterate_lambdaDeriv_eq_zpow_mul_iterate_qDilation`: the $q$-dilation operator
  $\mathbf{M}_q$ and Lemma 1 ($\mathbf{D}_q = x^{-1}\mathbf{M}_q$,
  $q^{\binom{n}{2}}\mathbf{D}_q^n = x^{-n}\mathbf{M}_q^n$).
* `partialTheta`, `partialTheta_def`, `hasSum_partialTheta_monomial`, `partialTheta_monomial`,
  `partialTheta_monomial_affine`, `hasSum_partialTheta`, `partialTheta_eq_tsum`,
  `partialTheta_powerSeries_eq_genLambert`, `example_classicalLambert_zero`,
  `example_classicalLambert_q`: the Partial Theta operator $\Theta(y\mathbf{D}_q)$, its dilated
  series representation (valid step in Proposition 5), and the series/monomial formulas of
  Section 3.3 Examples 1–3 (the operator resolvent identity in Proposition 5 and the
  $q$-difference equations in Examples 1–2 fail because $X^{-1}$ and $\mathbf{M}_q$ do not
  commute and are refuted in `Counterexamples.lean`).
* `genLambertSeries`, `genLambertSeries_def`, `genLambertSeries_spec_one_pm_q`,
  `genLambertSeries_spec_q_pm_q_sq_one`, `genLambertSeries_spec_q_pm_q_sq_q`,
  `genLambertSeries_spec_q_pow`, `summable_genLambertSeries_rhs`, `hasSum_genLambertSeries`,
  `genLambertSeries_eq_tsum`, `hasSum_genLambertSeries_entire`, `genLambertSeries_eq_tsum_entire`,
  `genLambertSeries_eq_partialTheta`: generalized Lambert series, Remark 1 specializations, and
  Theorem 2.
* `genLambertMehler`, `genLambertMehler_def`, `genLambertMehler_spec_q_pow`,
  `summable_genLambertMehler_rhs`, `hasSum_genLambertMehler`, `mehler_formula`,
  `mehler_formula_entire`, `genLambertMehler_eq_partialTheta`: generalized Lambert–Mehler series,
  Remark 2 specializations, and Theorem 3.
* `genLambertRogers`, `genLambertRogers_def`, `genLambertRogers_spec_q_pow`,
  `summable_genLambertRogers_rhs`, `hasSum_genLambertRogers`, `rogers_formula`,
  `rogers_formula_entire`, `genLambertRogers_eq_partialTheta`: generalized Lambert–Rogers series,
  $q$-power specialization, and Theorem 4.

## Source correspondence

* Section 1 (`main.tex:109`): weighted classical Lambert series (`weightedClassicalLambert`).
* Section 3.1 (`main.tex:263–343`): $\mathbf{D}_q$, Theorem 1 (`lambdaDeriv_linear`,
  `lambdaDeriv_const`, `lambdaDeriv_pow`, `lambdaDeriv_zpow`), Propositions 1–4
  (`lambdaDeriv_mul_of_ne_zero*`, `iterate_lambdaDeriv`, `iterate_lambdaDeriv_mul`,
  `iterate_lambdaDeriv_prod`), $\mathbf{M}_q$ (`qDilation`, `iterate_qDilation`,
  `lambdaDeriv_eq_qDilation`), and Lemma 1
  (`pow_mul_iterate_lambdaDeriv_eq_zpow_mul_iterate_qDilation`).
* Section 3.2–3.3 (`main.tex:349–429`): Definition 2 (`partialTheta`),
  Proposition 5 dilated-series step (`hasSum_partialTheta`, `partialTheta_eq_tsum`; operator
  resolvent refuted in `Counterexamples.lean`), Example 1 monomial evaluations
  (`partialTheta_monomial`, `partialTheta_monomial_affine`; $q$-difference equation refuted in
  `Counterexamples.lean`), Example 2 series duality (`partialTheta_powerSeries_eq_genLambert`;
  $q$-difference equation refuted in `Counterexamples.lean`), and Example 3
  (`example_classicalLambert_zero`, `example_classicalLambert_q`).
* Section 4 (`main.tex:434–503`): Definition 3 (`genLambertSeries`), Remark 1
  (`genLambertSeries_spec_*`), and Theorem 2 (`genLambertSeries_eq_tsum`,
  `genLambertSeries_eq_partialTheta`).
* Section 5 (`main.tex:505–588`): Definition 4 (`genLambertMehler`), Remark 2
  (`genLambertMehler_spec_q_pow`), and Theorem 3 (`mehler_formula`,
  `genLambertMehler_eq_partialTheta`).
* Section 6 (`main.tex:591–654`): Definition 5 (`genLambertRogers`), $q$-power specialization
  (`genLambertRogers_spec_q_pow`), and Theorem 4 (`rogers_formula`,
  `genLambertRogers_eq_partialTheta`).

## Formalization Notes

See `Counterexamples.lean` and `Papers/arxiv_2507_15160/README.md` (`## Formalization Notes`)
for counterexamples and discussion of the printed discrepancies in `arXiv:2507.15160v2`:

* In Section 3.2 Proposition 5 and Section 3.3 Examples 1–2, the dilated series identity
  $\Theta(y\mathbf{D}_q) f(x) = \sum_{k=0}^{\infty} (y/x)^k \mathbf{M}_q^k f(x)$
  (`partialTheta_eq_tsum`) and the monomial evaluations `partialTheta_monomial` /
  `partialTheta_monomial_affine` hold for $q \neq 0$, $x \neq 0$, and
  $\lVert q^n y \rVert < \lVert x \rVert$, whereas the operator resolvent identity
  $\Theta(y\mathbf{D}_q) = (\mathbf{I} - (y/x)\mathbf{M}_q)^{-1}$ and the $q$-difference
  equation $f(x) - (y/x)f(qx) = g(x)$ fail because $X^{-1}$ and $\mathbf{M}_q$ do not commute
  (refuted in `Counterexamples.lean`). In Example 3 at $y = x = q$, the disk condition
  $\lVert y \rVert < \lVert x \rVert$ fails, though the termwise algebraic simplification
  `example_classicalLambert_q` holds for $q \neq 0$.
* In Section 4 Remark 1 (`main.tex:457`), $\mathcal{L}_a(1, \pm q^{-\beta}, q^{\alpha}; q^{\alpha})$
  prints denominator $1 \mp q^{\alpha n + \beta}$ instead of $1 \mp q^{\alpha n - \beta}$;
  `genLambertSeries_spec_q_pow` formalizes the exact exponent $\alpha n - \beta$.
* In Section 5 Remark 2 (`main.tex:520–532`) and Section 6 (`main.tex:602`), the printed
  specializations write $y^{-\beta}$ for $q^{-\beta}$, and Remark 2 prints numerator
  $q^{2\alpha n}$ instead of $x^{n+1} z^{n+1} t^n = q^{\alpha n}$; `genLambertMehler_spec_q_pow`
  formalizes the exact numerator $q^{\alpha n}$.
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Private analytic and summation helpers -/

private lemma ne_zero_of_norm_lt {x y : ℂ} (h : ‖y‖ < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg y) h)

private lemma norm_pow_mul_le {lam w : ℂ} (hlam : ‖lam‖ < 1) (k : ℕ) :
    ‖lam ^ k * w‖ ≤ ‖w‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ (norm_nonneg lam) hlam.le)

private lemma norm_pow_mul_assoc_le {lam a b c : ℂ} (hlam : ‖lam‖ < 1) (k : ℕ) :
    ‖lam ^ k * a * b * c‖ ≤ ‖a * b * c‖ := by
  rw [show lam ^ k * a * b * c = lam ^ k * (a * b * c) by ring]
  exact norm_pow_mul_le hlam k

private lemma norm_pow_mul_comm_le {lam a b : ℂ} (hlam : ‖lam‖ < 1) (k : ℕ) :
    ‖lam ^ k * a * b‖ ≤ ‖b * a‖ := by
  rw [show lam ^ k * a * b = lam ^ k * (b * a) by ring]
  exact norm_pow_mul_le hlam k

private lemma norm_pow_mul_lt {lam y x : ℂ} (hlam : ‖lam‖ < 1) (hy : ‖y‖ < ‖x‖) (n : ℕ) :
    ‖lam ^ n * y‖ < ‖x‖ :=
  lt_of_le_of_lt (norm_pow_mul_le hlam n) hy

private lemma norm_pow_pow_le_one {lam : ℂ} (hlam : ‖lam‖ < 1) (n k : ℕ) :
    ‖lam ^ n‖ ^ k ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (pow_nonneg (norm_nonneg lam) n) (pow_le_one₀ (norm_nonneg lam) hlam.le)

private lemma summable_geom_norm_div {x y : ℂ} (hy : ‖y‖ < ‖x‖) :
    Summable (fun k : ℕ ↦ ‖y / x‖ ^ k) :=
  summable_geometric_of_lt_one (norm_nonneg _)
    (by rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg y) hy)]; exact hy)

private lemma hasSum_div_sub_geometric {x y lam : ℂ} (n : ℕ)
    (h : ‖lam ^ n * y‖ < ‖x‖) :
    HasSum (fun k : ℕ ↦ (y / x) ^ k * (lam ^ k * x) ^ n)
      (x ^ (n + 1) / (x - lam ^ n * y)) := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt h
  have hlt : ‖lam ^ n * y / x‖ < 1 := by
    rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) h)]
    exact h
  have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (x ^ n)
  have hsum_eq : x ^ n * (1 - lam ^ n * y / x)⁻¹ = x ^ (n + 1) / (x - lam ^ n * y) := by
    rw [one_sub_div hx, inv_div]
    ring
  rw [hsum_eq] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  ring

private lemma hasSum_scaled_div_sub {x y lam : ℂ} (n : ℕ) (c : ℂ)
    (h : ‖lam ^ n * y‖ < ‖x‖) :
    HasSum (fun k : ℕ ↦ c * (y / x) ^ k * (lam ^ k * x) ^ n)
      (c * (x ^ (n + 1) / (x - lam ^ n * y))) := by
  refine ((hasSum_div_sub_geometric n h).mul_left c).congr_fun fun k ↦ ?_
  ring

private lemma summable_norm_pow_of_lt {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {w : ℂ} (hw : ‖w‖ < R) :
    Summable (fun n : ℕ ↦ ‖a n‖ * ‖w‖ ^ n) := by
  obtain ⟨r, hwr, hrR⟩ := exists_between hw
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
  have hr_norm : ‖(r : ℂ)‖ < R := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hrR
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖a n‖ * r ^ n) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ ↦ ‖a n * (r : ℂ) ^ n‖) Filter.atTop (nhds 0) := by
      simpa using (hf (r : ℂ) hr_norm).summable.tendsto_atTop_zero.norm
    refine h.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  have hgeom : Summable (fun n : ℕ ↦ (‖w‖ / r) ^ (n + N)) :=
    (summable_nat_add_iff N).mpr
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hr_pos.le)
        ((div_lt_one hr_pos).mpr hwr))
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (fun n ↦ ?_) hgeom)
  have hle1 : ‖a (n + N)‖ * r ^ (n + N) ≤ 1 := by
    have hdist := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))] at hdist
    exact hdist.le
  have hpow : ‖w‖ ^ (n + N) = r ^ (n + N) * (‖w‖ / r) ^ (n + N) := by
    rw [← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
  rw [hpow, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (div_nonneg (norm_nonneg w) hr_pos.le) _) hle1

private lemma hasSum_of_prod_fiberwise {β γ : Type*} {F : β × γ → ℂ}
    {g₁ : β → ℂ} {g₂ : γ → ℂ} (hF : Summable F)
    (h₁ : ∀ b, HasSum (fun c ↦ F (b, c)) (g₁ b))
    (h₂ : ∀ c, HasSum (fun b ↦ F (b, c)) (g₂ c)) :
    HasSum g₁ (∑' c, g₂ c) := by
  have hg₂ : HasSum g₂ (∑' p, F p) := by
    have h := hF.prod_symm.hasSum.prod_fiberwise h₂
    have hswap : ∑' b : γ × β, F b.swap = ∑' p : β × γ, F p := by
      simpa [Equiv.prodComm] using (Equiv.prodComm γ β).tsum_eq F
    rwa [hswap] at h
  rw [hg₂.tsum_eq]
  exact hF.hasSum.prod_fiberwise h₁

private lemma hasSum_prod_mul {u v : ℕ → ℂ} {a b : ℂ}
    (hu : HasSum u a) (hv : HasSum v b) :
    HasSum (fun q : ℕ × ℕ ↦ u q.1 * v q.2) (a * b) := by
  have hsum : Summable (fun q : ℕ × ℕ ↦ u q.1 * v q.2) :=
    summable_mul_of_summable_norm hu.summable.norm hv.summable.norm
  have heq : ∑' q : ℕ × ℕ, u q.1 * v q.2 = a * b := by
    rw [← tsum_mul_tsum_of_summable_norm hu.summable.norm hv.summable.norm,
      hu.tsum_eq, hv.tsum_eq]
  exact heq ▸ hsum.hasSum

/-! ### Section 1: Weighted classical Lambert series -/

/-- Weighted classical Lambert series
$\mathrm{L}_a(q) = \sum_{n=1}^{\infty} a_n \frac{q^n}{1 - q^n}$
(indexed over $n \in \mathbb{N}$ via $n + 1$). -/
@[expose] noncomputable def weightedClassicalLambert (a : ℕ → ℂ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1)))

/-- Definitional unfolding lemma for `weightedClassicalLambert`. -/
theorem weightedClassicalLambert_def (a : ℕ → ℂ) (q : ℂ) :
    weightedClassicalLambert a q =
      ∑' n : ℕ, a (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1))) :=
  rfl

/-! ### Section 3: The $q$-derivative, $q$-dilation, and Partial Theta operator -/

/-- The $\lambda$-derivative operator $\mathbf{D}_{\lambda}$ acting on complex functions, defined by
$(\mathbf{D}_{\lambda} f)(x) = f(\lambda x) / x$ for $x \neq 0$ and by the punctured limit as
$t \to 0$ when $x = 0$. -/
noncomputable abbrev lambdaDeriv := QCalculus.lambdaDeriv

/-- Definitional unfolding lemma for `lambdaDeriv`. -/
theorem lambdaDeriv_def (lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    lambdaDeriv lam f x =
      if x = 0 then Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun t ↦ f (lam * t) / t)
      else f (lam * x) / x :=
  QCalculus.lambdaDeriv_def lam f x

/-- Evaluation of `lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_of_ne_zero (lam : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam f x = f (lam * x) / x :=
  QCalculus.lambdaDeriv_of_ne_zero lam f hx

/-- Evaluation of `lambdaDeriv` at `0`. -/
theorem lambdaDeriv_zero (lam : ℂ) (f : ℂ → ℂ) :
    lambdaDeriv lam f 0 = Filter.limUnder (nhdsWithin 0 {0}ᶜ) (fun t ↦ f (lam * t) / t) :=
  QCalculus.lambdaDeriv_zero lam f

/-- Evaluation of `lambdaDeriv` at `0` when the defining punctured limit exists. -/
theorem lambdaDeriv_zero_of_tendsto {lam : ℂ} {f : ℂ → ℂ} {l : ℂ}
    (h : Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds l)) :
    lambdaDeriv lam f 0 = l :=
  QCalculus.lambdaDeriv_zero_of_tendsto h

/-- Bridge between `lambdaDeriv` and Jackson's $q$-derivative `QCalculus.qDeriv` away from `0`. -/
theorem lambdaDeriv_eq_sub_qDeriv (lam : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam f x = f x / x - (1 - lam) * QCalculus.qDeriv lam f x :=
  QCalculus.lambdaDeriv_eq_sub_qDeriv lam f hx

/-- Expressing Jackson's $q$-derivative `QCalculus.qDeriv` in terms of `lambdaDeriv`
when $x \neq 0$ and $\lambda \neq 1$. -/
theorem qDeriv_eq_sub_lambdaDeriv {lam : ℂ} (hlam : lam ≠ 1) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    QCalculus.qDeriv lam f x = (f x / x - lambdaDeriv lam f x) / (1 - lam) :=
  QCalculus.qDeriv_eq_sub_lambdaDeriv hlam f hx

/-- Linearity of `lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_linear_of_ne_zero (lam a b : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ a * f t + b * g t) x =
      a * lambdaDeriv lam f x + b * lambdaDeriv lam g x :=
  QCalculus.lambdaDeriv_linear_of_ne_zero lam a b f g hx

/-- Global linearity of `lambdaDeriv` when the punctured limits at `0` exist. -/
theorem lambdaDeriv_linear (lam a b : ℂ) (f g : ℂ → ℂ)
    (hf : ∃ lf, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds lf))
    (hg : ∃ lg, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds lg))
    (x : ℂ) :
    lambdaDeriv lam (fun t ↦ a * f t + b * g t) x =
      a * lambdaDeriv lam f x + b * lambdaDeriv lam g x :=
  QCalculus.lambdaDeriv_linear lam a b f g hf hg x

/-- Action of `lambdaDeriv` on a constant function away from `0`. -/
theorem lambdaDeriv_const (lam c : ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun _ ↦ c) x = c / x :=
  QCalculus.lambdaDeriv_const lam c hx

/-- Action of `lambdaDeriv` on the degree-`0` monomial $t \mapsto t^0$ away from `0`. -/
theorem lambdaDeriv_pow_zero (lam : ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t : ℂ ↦ t ^ 0) x = x⁻¹ :=
  QCalculus.lambdaDeriv_pow_zero lam hx

/-- Action of `lambdaDeriv` on monomials $t \mapsto t^n$ ($n \ge 1$) on $\mathbb{C}$. -/
theorem lambdaDeriv_pow (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    lambdaDeriv lam (fun t ↦ t ^ n) x = lam ^ n * x ^ (n - 1) :=
  QCalculus.lambdaDeriv_pow lam hn x

/-- Action of `lambdaDeriv` on integer powers $t \mapsto t^n$ ($n \in \mathbb{Z}$) away from `0`. -/
theorem lambdaDeriv_zpow (q : ℂ) (n : ℤ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv q (fun t : ℂ ↦ t ^ n) x = q ^ n * x ^ (n - 1) := by
  have hmul : (q * x) ^ n = q ^ n * x ^ n := by
    cases n with
    | ofNat m => simp only [Int.ofNat_eq_natCast, zpow_natCast, mul_pow]
    | negSucc m => simp only [zpow_negSucc, mul_pow, mul_inv]
  rw [lambdaDeriv_of_ne_zero q (fun t : ℂ ↦ t ^ n) hx, zpow_sub_one₀ hx n, div_eq_mul_inv, hmul,
    mul_assoc]

/-- Product rule for `lambdaDeriv` away from `0`: $f(\lambda x)\mathbf{D}_{\lambda} g(x)$. -/
theorem lambdaDeriv_mul_of_ne_zero (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = f (lam * x) * lambdaDeriv lam g x :=
  QCalculus.lambdaDeriv_mul_of_ne_zero lam f g hx

/-- Product rule for `lambdaDeriv` away from `0`: $\mathbf{D}_{\lambda} f(x) g(\lambda x)$. -/
theorem lambdaDeriv_mul_of_ne_zero_left (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = lambdaDeriv lam f x * g (lam * x) :=
  QCalculus.lambdaDeriv_mul_of_ne_zero_left lam f g hx

/-- Symmetric product rule for `lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_mul_of_ne_zero_eq (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = x * lambdaDeriv lam f x * lambdaDeriv lam g x :=
  QCalculus.lambdaDeriv_mul_of_ne_zero_eq lam f g hx

/-- Quotient rule for `lambdaDeriv` away from `0`: $\mathbf{D}_{\lambda} f(x)/g(\lambda x)$. -/
theorem lambdaDeriv_div_of_ne_zero (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x = lambdaDeriv lam f x / g (lam * x) :=
  QCalculus.lambdaDeriv_div_of_ne_zero lam f g hx

/-- Symmetric quotient rule for `lambdaDeriv` away from `0`. -/
theorem lambdaDeriv_div_of_ne_zero_eq (lam : ℂ) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x =
      lambdaDeriv lam f x / (x * lambdaDeriv lam g x) :=
  QCalculus.lambdaDeriv_div_of_ne_zero_eq lam f g hx

/-- Zero-th iterate of `lambdaDeriv` on all of $\mathbb{C}$. -/
theorem iterate_lambdaDeriv_zero (lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    (lambdaDeriv lam)^[0] f x = f x :=
  QCalculus.iterate_lambdaDeriv_zero lam f x

/-- Closed-form expression for the $n$-fold iterate of `lambdaDeriv` away from `0`
($\lambda \neq 0$). -/
theorem iterate_lambdaDeriv (lam : ℂ) (f : ℂ → ℂ) (n : ℕ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    (lambdaDeriv lam)^[n] f x = f (lam ^ n * x) / (lam ^ (n.choose 2) * x ^ n) :=
  QCalculus.iterate_lambdaDeriv lam f n hx hlam

/-- Multiplicativity of the $n$-fold iterate of `lambdaDeriv` away from `0` ($\lambda \neq 0$). -/
theorem iterate_lambdaDeriv_mul (lam : ℂ) (f g : ℂ → ℂ) (n : ℕ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    (lambdaDeriv lam)^[n] (fun t ↦ f t * g t) x =
      lam ^ (n.choose 2) * x ^ n * (lambdaDeriv lam)^[n] f x * (lambdaDeriv lam)^[n] g x :=
  QCalculus.iterate_lambdaDeriv_mul lam f g n hx hlam

/-- $k$-fold Leibniz $q$-rule for the $n$-fold iterate of `lambdaDeriv` away from `0`
($k \ge 1$, $q \neq 0$). -/
theorem iterate_lambdaDeriv_prod {k : ℕ} (hk : 1 ≤ k) (q : ℂ) (hq : q ≠ 0)
    (f : Fin k → ℂ → ℂ) (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    (lambdaDeriv q)^[n] (fun t ↦ ∏ i : Fin k, f i t) x =
      q ^ ((k - 1) * n.choose 2) * x ^ ((k - 1) * n) *
        ∏ i : Fin k, (lambdaDeriv q)^[n] (f i) x := by
  rw [iterate_lambdaDeriv q (fun t ↦ ∏ i : Fin k, f i t) n hx hq]
  simp_rw [iterate_lambdaDeriv q _ n hx hq, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hpow : (q ^ (n.choose 2) * x ^ n) ^ k =
      q ^ ((k - 1) * n.choose 2) * x ^ ((k - 1) * n) * (q ^ (n.choose 2) * x ^ n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [add_tsub_cancel_right, pow_succ, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (n.choose 2) m, mul_comm n m]
  have hpref : q ^ ((k - 1) * n.choose 2) * x ^ ((k - 1) * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hx)
  rw [hpow, mul_div_assoc', mul_div_mul_left _ _ hpref]

/-- The $q$-dilation operator $\mathbf{M}_q$ acting on complex functions by
$(\mathbf{M}_q f)(x) = f(q x)$. -/
@[expose] def qDilation (q : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := f (q * x)

/-- Closed-form expression for the $n$-fold iterate of `qDilation`:
$(\mathbf{M}_q^n f)(x) = f(q^n x)$. -/
theorem iterate_qDilation (q : ℂ) (f : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    (qDilation q)^[n] f x = f (q ^ n * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qDilation, ih, ← mul_assoc, ← pow_succ]

/-- Factorization $\mathbf{D}_q f(x) = x^{-1} \mathbf{M}_q f(x)$ away from `0`. -/
theorem lambdaDeriv_eq_qDilation (q : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lambdaDeriv q f x = x⁻¹ * qDilation q f x := by
  rw [lambdaDeriv_of_ne_zero q f hx, qDilation, div_eq_inv_mul]

/-- Resolvent iteration identity linking `lambdaDeriv` and `qDilation` away from `0` ($q \neq 0$):
$q^{\binom{n}{2}} \mathbf{D}_q^n f(x) = x^{-n} \mathbf{M}_q^n f(x)$. -/
theorem pow_mul_iterate_lambdaDeriv_eq_zpow_mul_iterate_qDilation
    (q : ℂ) (hq : q ≠ 0) (f : ℂ → ℂ) (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    q ^ (n.choose 2) * (lambdaDeriv q)^[n] f x = x ^ (-(n : ℤ)) * (qDilation q)^[n] f x := by
  rw [iterate_lambdaDeriv q f n hx hq, iterate_qDilation, mul_div_assoc',
    mul_div_mul_left _ _ (pow_ne_zero _ hq), zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- The Partial Theta operator $\theta(y\mathbf{D}_{\lambda}) f(x) =
\sum_{n=0}^{\infty} \lambda^{\binom{n}{2}} y^n \mathbf{D}_{\lambda}^n f(x)$. -/
noncomputable abbrev partialTheta := QCalculus.partialTheta

/-- Definitional unfolding lemma for `partialTheta`. -/
theorem partialTheta_def (y lam : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    partialTheta y lam f x =
      ∑' n : ℕ, lam ^ (n.choose 2) * y ^ n * (lambdaDeriv lam)^[n] f x :=
  QCalculus.partialTheta_def y lam f x

/-- `HasSum` version of the resolvent action of `partialTheta` on monomials $t \mapsto t^n$. -/
theorem hasSum_partialTheta_monomial (y lam : ℂ) (n : ℕ) {x : ℂ}
    (hlam : lam ≠ 0) (hnorm : ‖lam ^ n * y‖ < ‖x‖) :
    HasSum
      (fun k : ℕ ↦ lam ^ (k.choose 2) * y ^ k * (lambdaDeriv lam)^[k] (fun t ↦ t ^ n) x)
      (x ^ (n + 1) / (x - lam ^ n * y)) :=
  QCalculus.hasSum_partialTheta_monomial y lam n hlam hnorm

/-- Resolvent action of `partialTheta` on monomials:
$\theta(y\mathbf{D}_{\lambda})\{x^n\} = \frac{x^{n+1}}{x - \lambda^n y}$ for $\lambda \neq 0$ and
$\|\lambda^n y\| < \|x\|$. -/
theorem partialTheta_monomial (y lam : ℂ) (n : ℕ) {x : ℂ}
    (hlam : lam ≠ 0) (hnorm : ‖lam ^ n * y‖ < ‖x‖) :
    partialTheta y lam (fun t ↦ t ^ n) x = x ^ (n + 1) / (x - lam ^ n * y) :=
  QCalculus.partialTheta_monomial y lam n hlam hnorm

/-- Affine monomial evaluation of `partialTheta` (Section 3.3 Example 1):
$\Theta(y\mathbf{D}_q)\{x^{\alpha n + \beta}\} =
\frac{x^{\alpha n + \beta + 1}}{x - q^{\alpha n + \beta} y}$. -/
theorem partialTheta_monomial_affine (y q : ℂ) (α β n : ℕ) {x : ℂ}
    (hq : q ≠ 0) (hnorm : ‖q ^ (α * n + β) * y‖ < ‖x‖) :
    partialTheta y q (fun t ↦ t ^ (α * n + β)) x =
      x ^ (α * n + β + 1) / (x - q ^ (α * n + β) * y) :=
  partialTheta_monomial y q (α * n + β) hq hnorm

/-- `HasSum` series representation of `partialTheta y lam f x` for $x \neq 0$ and
$\lambda \neq 0$. -/
theorem hasSum_partialTheta (y lam : ℂ) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0)
    (hf : Summable (fun k : ℕ ↦ (y / x) ^ k * f (lam ^ k * x))) :
    HasSum (fun k : ℕ ↦ lam ^ (k.choose 2) * y ^ k * (lambdaDeriv lam)^[k] f x)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x)) :=
  QCalculus.hasSum_partialTheta y lam f hx hlam hf

/-- Series evaluation of `partialTheta`:
$\theta(y\mathbf{D}_{\lambda}) f(x) = \sum_{k=0}^{\infty} (y / x)^k f(\lambda^k x)$ for $x \neq 0$
and $\lambda \neq 0$. -/
theorem partialTheta_eq_tsum (y lam : ℂ) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) (hlam : lam ≠ 0) :
    partialTheta y lam f x = ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x) :=
  QCalculus.partialTheta_eq_tsum y lam f hx hlam

/-- Section 3.3 Example 3 ($y = 0$): setting $y = 0$ recovers the original power series
$\sum_{n=1}^{\infty} a_n x^n$ for $x \neq 0$. -/
theorem example_classicalLambert_zero (a : ℕ → ℂ) {x : ℂ} (hx : x ≠ 0) (q : ℂ) :
    (∑' n : ℕ, a (n + 1) * (x ^ (n + 2) / (x - q ^ (n + 1) * 0))) =
      ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
  refine tsum_congr fun n ↦ ?_
  rw [mul_zero, sub_zero, pow_succ, mul_div_cancel_right₀ _ hx]

/-- Section 3.3 Example 3 ($y = x = q$): substituting $y = x = q \neq 0$ recovers the
weighted classical Lambert series $\mathrm{L}_a(q)$. -/
theorem example_classicalLambert_q (a : ℕ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    (∑' n : ℕ, a (n + 1) * (q ^ (n + 2) / (q - q ^ (n + 1) * q))) =
      weightedClassicalLambert a q := by
  rw [weightedClassicalLambert_def]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ', show q - q ^ (n + 1) * q = q * (1 - q ^ (n + 1)) by ring,
    mul_div_mul_left _ _ hq]

/-! ### Section 4: Generalized Lambert series -/

/-- The generalized Lambert series $\sum_{n=0}^{\infty} a_n \frac{x^{n+1}}{x - \lambda^n y} z^n$. -/
@[expose] noncomputable def genLambertSeries (a : ℕ → ℂ) (x y z lam : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (x ^ (n + 1) / (x - lam ^ n * y)) * z ^ n

/-- Definitional unfolding lemma for `genLambertSeries`. -/
theorem genLambertSeries_def (a : ℕ → ℂ) (x y z lam : ℂ) :
    genLambertSeries a x y z lam =
      ∑' n : ℕ, a n * (x ^ (n + 1) / (x - lam ^ n * y)) * z ^ n :=
  rfl

/-- Specialization of `genLambertSeries` at $(x, y, z, \lambda) = (1, \varepsilon q, q, q)$. -/
theorem genLambertSeries_spec_one_pm_q (a : ℕ → ℂ) (ε q : ℂ) :
    genLambertSeries a 1 (ε * q) q q = ∑' n : ℕ, a n * (q ^ n / (1 - ε * q ^ (n + 1))) := by
  refine tsum_congr fun n ↦ ?_
  ring

/-- Specialization of `genLambertSeries` at $(x, y, z, \lambda) = (q, \varepsilon q^2, 1, q)$ for
$q \neq 0$. -/
theorem genLambertSeries_spec_q_pm_q_sq_one (a : ℕ → ℂ) (ε : ℂ) {q : ℂ} (hq : q ≠ 0) :
    genLambertSeries a q (ε * q ^ 2) 1 q =
      ∑' n : ℕ, a n * (q ^ n / (1 - ε * q ^ (n + 1))) := by
  refine tsum_congr fun n ↦ ?_
  rw [one_pow, mul_one, pow_succ',
    show q - q ^ n * (ε * q ^ 2) = q * (1 - ε * (q * q ^ n)) by ring,
    mul_div_mul_left _ _ hq]

/-- Specialization of `genLambertSeries` at $(x, y, z, \lambda) = (q, \varepsilon q^2, q, q)$ for
$q \neq 0$. -/
theorem genLambertSeries_spec_q_pm_q_sq_q (a : ℕ → ℂ) (ε : ℂ) {q : ℂ} (hq : q ≠ 0) :
    genLambertSeries a q (ε * q ^ 2) q q =
      ∑' n : ℕ, a n * (q ^ (2 * n) / (1 - ε * q ^ (n + 1))) := by
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ', show q - q ^ n * (ε * q ^ 2) = q * (1 - ε * (q * q ^ n)) by ring,
    mul_div_mul_left _ _ hq, mul_assoc, div_mul_eq_mul_div, ← pow_add, two_mul]

/-- Specialization of `genLambertSeries` at
$(x, y, z, \lambda) = (1, \varepsilon q^{-\beta}, q^{\alpha}, q^{\alpha})$ for $q \neq 0$ and
$\alpha, \beta \in \mathbb{Z}$. -/
theorem genLambertSeries_spec_q_pow (a : ℕ → ℂ) (ε : ℂ) {q : ℂ} (hq : q ≠ 0) (α β : ℤ) :
    genLambertSeries a 1 (ε * q ^ (-β)) (q ^ α) (q ^ α) =
      ∑' n : ℕ, a n * (q ^ (α * n) / (1 - ε * q ^ (α * n - β))) := by
  refine tsum_congr fun n ↦ ?_
  have hpow : (q ^ α) ^ n = q ^ (α * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
  have hsub : (q ^ α) ^ n * (ε * q ^ (-β)) = ε * q ^ (α * (n : ℤ) - β) := by
    rw [hpow, mul_left_comm, ← zpow_add₀ hq, ← sub_eq_add_neg]
  rw [hsub, hpow]
  ring

private lemma summable_genLambertSeries_prod (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < R) (hlam : ‖lam‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ a p.1 * (y / x) ^ p.2 * (lam ^ p.2 * x * z) ^ p.1) := by
  have haxz : Summable (fun n : ℕ ↦ ‖a n‖ * ‖x * z‖ ^ n) :=
    summable_norm_pow_of_lt hf hxz
  refine Summable.of_norm_bounded (haxz.mul_of_nonneg (summable_geom_norm_div hy)
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (fun k ↦ pow_nonneg (norm_nonneg _) _)) fun p ↦ ?_
  rcases p with ⟨n, k⟩
  have hterm : a n * (y / x) ^ k * (lam ^ k * x * z) ^ n =
      a n * (x * z) ^ n * (y / x) ^ k * (lam ^ n) ^ k := by ring
  rw [hterm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (pow_nonneg (norm_nonneg _) _))
    (norm_pow_pow_le_one hlam n k)

private lemma hasSum_gls_fiber_k (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hxz : ‖x * z‖ < R) (hlam : ‖lam‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ a n * (y / x) ^ k * (lam ^ k * x * z) ^ n)
      ((y / x) ^ k * f (lam ^ k * x * z)) := by
  have hwk : ‖lam ^ k * x * z‖ < R := by rw [mul_assoc]; exact (norm_pow_mul_le hlam k).trans_lt hxz
  exact ((hf (lam ^ k * x * z) hwk).mul_left ((y / x) ^ k)).congr_fun fun n ↦ by ring

/-- Summability of the right-hand series in the generalized Lambert series identity. -/
theorem summable_genLambertSeries_rhs (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < R) (hlam : ‖lam‖ < 1) :
    Summable (fun k : ℕ ↦ (y / x) ^ k * f (lam ^ k * x * z)) :=
  ((summable_genLambertSeries_prod a f R hf hy hxz hlam).prod_symm.hasSum.prod_fiberwise
    (hasSum_gls_fiber_k a f R hf hxz hlam)).summable

/-- `HasSum` expansion for the generalized Lambert series on disk $|w| < R$. -/
theorem hasSum_genLambertSeries (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < R) (hlam : ‖lam‖ < 1) :
    HasSum (fun n : ℕ ↦ a n * (x ^ (n + 1) / (x - lam ^ n * y)) * z ^ n)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x * z)) := by
  have hprod := summable_genLambertSeries_prod a f R hf hy hxz hlam
  refine hasSum_of_prod_fiberwise hprod (fun n ↦ ?_) (hasSum_gls_fiber_k a f R hf hxz hlam)
  have hgeom := hasSum_scaled_div_sub n (a n * z ^ n) (norm_pow_mul_lt hlam hy n)
  rw [show a n * z ^ n * (x ^ (n + 1) / (x - lam ^ n * y)) =
    a n * (x ^ (n + 1) / (x - lam ^ n * y)) * z ^ n by ring] at hgeom
  exact hgeom.congr_fun fun k ↦ by ring

/-- Expansion of the generalized Lambert series:
$\sum_{n=0}^{\infty} a_n \frac{x^{n+1}}{x - \lambda^n y} z^n =
\sum_{k=0}^{\infty} (y / x)^k f(\lambda^k x z)$. -/
theorem genLambertSeries_eq_tsum (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < R) (hlam : ‖lam‖ < 1) :
    genLambertSeries a x y z lam = ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x * z) :=
  (hasSum_genLambertSeries a f R hf hy hxz hlam).tsum_eq

/-- `HasSum` expansion for the generalized Lambert series when $f$ is entire. -/
theorem hasSum_genLambertSeries_entire (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hf : ∀ w : ℂ, HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hlam : ‖lam‖ < 1) :
    HasSum (fun n : ℕ ↦ a n * (x ^ (n + 1) / (x - lam ^ n * y)) * z ^ n)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x * z)) :=
  hasSum_genLambertSeries a f (‖x * z‖ + 1) (fun w _ ↦ hf w) hy (lt_add_one _) hlam

/-- Expansion of the generalized Lambert series when $f$ is entire. -/
theorem genLambertSeries_eq_tsum_entire (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hf : ∀ w : ℂ, HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hlam : ‖lam‖ < 1) :
    genLambertSeries a x y z lam = ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * x * z) :=
  (hasSum_genLambertSeries_entire a f hf hy hlam).tsum_eq

/-- Relation between `genLambertSeries` and `partialTheta` when $\lambda \neq 0$:
$\sum_{n=0}^{\infty} a_n \frac{x^{n+1}}{x - \lambda^n y} z^n =
\theta(y\mathbf{D}_{\lambda})\{f(\cdot\, z)\}(x)$. -/
theorem genLambertSeries_eq_partialTheta (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (f w))
    {x y z lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < R)
    (hlam : ‖lam‖ < 1) (hlam0 : lam ≠ 0) :
    genLambertSeries a x y z lam = partialTheta y lam (fun w ↦ f (w * z)) x := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt hy
  rw [genLambertSeries_eq_tsum a f R hf hy hxz hlam,
    partialTheta_eq_tsum y lam (fun w ↦ f (w * z)) hx hlam0]

/-- Section 3.3 Example 2 (at $z = 1$): dual series identity relating `partialTheta`,
`genLambertSeries`, and the dilated power-series evaluation $\sum_{k=0}^{\infty} (y/x)^k g(q^k x)$
for $q \neq 0$, $\lVert y \rVert < \lVert x \rVert$, $\lVert x \rVert < R$, and
$\lVert q \rVert < 1$. -/
theorem partialTheta_powerSeries_eq_genLambert (a : ℕ → ℂ) (g : ℂ → ℂ) (R : ℝ)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n ↦ a n * w ^ n) (g w))
    {x y q : ℂ} (hy : ‖y‖ < ‖x‖) (hxR : ‖x‖ < R) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    partialTheta y q g x = genLambertSeries a x y 1 q ∧
      genLambertSeries a x y 1 q = ∑' k : ℕ, (y / x) ^ k * g (q ^ k * x) := by
  have hx1 : ‖x * 1‖ < R := by simpa only [mul_one] using hxR
  have hpt := genLambertSeries_eq_partialTheta a g R hg hy hx1 hq hq0
  have hts := genLambertSeries_eq_tsum a g R hg hy hx1 hq
  simp only [mul_one] at hpt hts
  exact ⟨hpt.symm, hts⟩

/-! ### Section 5: Generalized Lambert–Mehler series -/

/-- The generalized Lambert–Mehler type series
$\sum_{n=0}^{\infty} a_n \frac{x^{n+1}}{x - \lambda^n y} \frac{z^{n+1}}{z - \lambda^n w} t^n$. -/
@[expose] noncomputable def genLambertMehler (a : ℕ → ℂ) (x y z w t lam : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (x ^ (n + 1) / (x - lam ^ n * y)) *
    (z ^ (n + 1) / (z - lam ^ n * w)) * t ^ n

/-- Definitional unfolding lemma for `genLambertMehler`. -/
theorem genLambertMehler_def (a : ℕ → ℂ) (x y z w t lam : ℂ) :
    genLambertMehler a x y z w t lam =
      ∑' n : ℕ, a n * (x ^ (n + 1) / (x - lam ^ n * y)) *
        (z ^ (n + 1) / (z - lam ^ n * w)) * t ^ n :=
  rfl

/-- Specialization of `genLambertMehler` at
$(x, y, z, w, t, \lambda) =
(1, \varepsilon_1 q^{-\beta}, 1, \varepsilon_2 q^{-\gamma}, q^{\alpha}, q^{\alpha})$ for $q \neq 0$
and $\alpha, \beta, \gamma \in \mathbb{Z}$, with numerator $q^{\alpha n}$. -/
theorem genLambertMehler_spec_q_pow (a : ℕ → ℂ) (ε₁ ε₂ : ℂ) {q : ℂ} (hq : q ≠ 0)
    (α β γ : ℤ) :
    genLambertMehler a 1 (ε₁ * q ^ (-β)) 1 (ε₂ * q ^ (-γ)) (q ^ α) (q ^ α) =
      ∑' n : ℕ,
        a n * (q ^ (α * n) / ((1 - ε₁ * q ^ (α * n - β)) * (1 - ε₂ * q ^ (α * n - γ)))) := by
  refine tsum_congr fun n ↦ ?_
  have hpow : (q ^ α) ^ n = q ^ (α * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
  have hsub₁ : (q ^ α) ^ n * (ε₁ * q ^ (-β)) = ε₁ * q ^ (α * (n : ℤ) - β) := by
    rw [hpow, mul_left_comm, ← zpow_add₀ hq, ← sub_eq_add_neg]
  have hsub₂ : (q ^ α) ^ n * (ε₂ * q ^ (-γ)) = ε₂ * q ^ (α * (n : ℤ) - γ) := by
    rw [hpow, mul_left_comm, ← zpow_add₀ hq, ← sub_eq_add_neg]
  rw [hsub₁, hsub₂, hpow, one_pow, mul_assoc (a n), one_div_mul_one_div, mul_assoc (a n),
    one_div_mul_eq_div]

private lemma summable_genLambertMehler_prod (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < R) (hlam : ‖lam‖ < 1) :
    Summable (fun p : ℕ × (ℕ × ℕ) ↦
      a p.1 * (w / z) ^ p.2.1 * (y / x) ^ p.2.2 *
        (lam ^ (p.2.1 + p.2.2) * t * x * z) ^ p.1) := by
  have hprod_km : Summable (fun q : ℕ × ℕ ↦ ‖w / z‖ ^ q.1 * ‖y / x‖ ^ q.2) :=
    (summable_geom_norm_div hw).mul_of_nonneg (summable_geom_norm_div hy)
      (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hatxz : Summable (fun n : ℕ ↦ ‖a n‖ * ‖t * x * z‖ ^ n) :=
    summable_norm_pow_of_lt hf htxz
  refine Summable.of_norm_bounded (hatxz.mul_of_nonneg hprod_km
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (fun q ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)))
    fun p ↦ ?_
  rcases p with ⟨n, k, m⟩
  have hterm : a n * (w / z) ^ k * (y / x) ^ m * (lam ^ (k + m) * t * x * z) ^ n =
      a n * (t * x * z) ^ n * (w / z) ^ k * (y / x) ^ m * (lam ^ n) ^ (k + m) := by ring
  rw [hterm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
  simpa only [mul_assoc] using mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _))
    (norm_pow_pow_le_one hlam n (k + m))

private lemma hasSum_mehler_fiber_q (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (htxz : ‖t * x * z‖ < R) (hlam : ‖lam‖ < 1) (q : ℕ × ℕ) :
    HasSum
      (fun n : ℕ ↦ a n * (w / z) ^ q.1 * (y / x) ^ q.2 *
        (lam ^ (q.1 + q.2) * t * x * z) ^ n)
      ((w / z) ^ q.1 * (y / x) ^ q.2 * f (lam ^ (q.1 + q.2) * t * x * z)) := by
  refine ((hf _ ((norm_pow_mul_assoc_le hlam (q.1 + q.2)).trans_lt htxz)).mul_left
    ((w / z) ^ q.1 * (y / x) ^ q.2)).congr_fun fun n ↦ ?_
  ring

/-- Summability of the outer series on the right-hand side of Mehler's formula. -/
theorem summable_genLambertMehler_rhs (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < R) (hlam : ‖lam‖ < 1) :
    Summable (fun k : ℕ ↦
      ∑' n : ℕ, (w / z) ^ k * (y / x) ^ n * f (lam ^ (k + n) * t * x * z)) := by
  have hprod := (summable_genLambertMehler_prod a f R hf hy hw htxz hlam).prod_symm
  exact (hprod.hasSum.prod_fiberwise (hasSum_mehler_fiber_q a f R hf htxz hlam)).summable.prod

/-- `HasSum` version of Mehler's formula on disk $|u| < R$. -/
theorem hasSum_genLambertMehler (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < R) (hlam : ‖lam‖ < 1) :
    HasSum
      (fun n : ℕ ↦ a n * (x ^ (n + 1) / (x - lam ^ n * y)) *
        (z ^ (n + 1) / (z - lam ^ n * w)) * t ^ n)
      (∑' k : ℕ, ∑' n : ℕ, (w / z) ^ k * (y / x) ^ n * f (lam ^ (k + n) * t * x * z)) := by
  have hprod := summable_genLambertMehler_prod a f R hf hy hw htxz hlam
  let g₁ : ℕ → ℂ := fun n ↦
    a n * (x ^ (n + 1) / (x - lam ^ n * y)) * (z ^ (n + 1) / (z - lam ^ n * w)) * t ^ n
  have h₂ := hasSum_mehler_fiber_q (w := w) (z := z) (y := y) (x := x) a f R hf htxz hlam
  have hg₂_sum := (hprod.prod_symm.hasSum.prod_fiberwise h₂).summable
  have hmain := hasSum_of_prod_fiberwise (g₁ := g₁) hprod (fun n ↦ ?_) h₂
  · rwa [hg₂_sum.tsum_prod] at hmain
  · have hgz := hasSum_div_sub_geometric (x := z) (y := w) (lam := lam) n
      (norm_pow_mul_lt hlam hw n)
    have hgx := hasSum_div_sub_geometric (x := x) (y := y) (lam := lam) n
      (norm_pow_mul_lt hlam hy n)
    have hscaled := (hasSum_prod_mul hgz hgx).mul_left (a n * t ^ n)
    have hval : a n * t ^ n *
        ((z ^ (n + 1) / (z - lam ^ n * w)) * (x ^ (n + 1) / (x - lam ^ n * y))) = g₁ n := by
      simp only [g₁]; ring
    rw [hval] at hscaled
    refine hscaled.congr_fun fun q ↦ ?_
    rcases q with ⟨k, m⟩
    rw [pow_add]; ring

/-- Mehler's formula for generalized Lambert–Mehler series:
$\sum_{n=0}^{\infty} a_n \frac{x^{n+1}}{x - \lambda^n y} \frac{z^{n+1}}{z - \lambda^n w} t^n =
\sum_{k=0}^{\infty} \sum_{n=0}^{\infty} (w / z)^k (y / x)^n f(\lambda^{k+n} t x z)$. -/
theorem mehler_formula (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < R) (hlam : ‖lam‖ < 1) :
    genLambertMehler a x y z w t lam =
      ∑' k : ℕ, ∑' n : ℕ, (w / z) ^ k * (y / x) ^ n * f (lam ^ (k + n) * t * x * z) :=
  (hasSum_genLambertMehler a f R hf hy hw htxz hlam).tsum_eq

/-- Mehler's formula when $f$ is entire. -/
theorem mehler_formula_entire (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hf : ∀ u : ℂ, HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t lam : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖) (hlam : ‖lam‖ < 1) :
    genLambertMehler a x y z w t lam =
      ∑' k : ℕ, ∑' n : ℕ, (w / z) ^ k * (y / x) ^ n * f (lam ^ (k + n) * t * x * z) :=
  mehler_formula a f (‖t * x * z‖ + 1) (fun u _ ↦ hf u) hy hw (lt_add_one _) hlam

/-- Operational Partial Theta representation of `genLambertMehler` when $q \neq 0$:
$\mathcal{L}_a(x, y; z, w; t; q) =
\Theta^{(x)}(y\mathbf{D}_q) \Theta^{(z)}(w\mathbf{D}_q) f(t x z)$. -/
theorem genLambertMehler_eq_partialTheta (a : ℕ → ℂ) (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun n ↦ a n * u ^ n) (f u))
    {x y z w t q : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < R) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    genLambertMehler a x y z w t q =
      partialTheta y q (fun u ↦ partialTheta w q (fun v ↦ f (t * u * v)) z) x := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt hy
  have hz : z ≠ 0 := ne_zero_of_norm_lt hw
  have hprod := (summable_genLambertMehler_prod a f R hf hy hw htxz hq).prod_symm
  have h2 := hasSum_mehler_fiber_q (w := w) (z := z) (y := y) (x := x) a f R hf htxz hq
  let F : ℕ → ℕ → ℂ := fun k n ↦ (w / z) ^ k * (y / x) ^ n * f (q ^ (k + n) * t * x * z)
  have hg2_sum : Summable (Function.uncurry F) :=
    (hprod.hasSum.prod_fiberwise h2).summable
  rw [mehler_formula a f R hf hy hw htxz hq,
    show (∑' k : ℕ, ∑' n : ℕ, F k n) = ∑' n : ℕ, ∑' k : ℕ, F k n from hg2_sum.tsum_comm.symm,
    partialTheta_eq_tsum y q _ hx hq0]
  refine tsum_congr fun n ↦ ?_
  rw [partialTheta_eq_tsum w q _ hz hq0, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [show t * (q ^ n * x) * (q ^ k * z) = q ^ (k + n) * t * x * z by rw [pow_add]; ring]
  ring

/-! ### Section 6: Generalized Lambert–Rogers series -/

/-- The generalized Lambert–Rogers type series
$\sum_{n=0}^{\infty} \sum_{m=0}^{\infty} a_n b_m \frac{x^{n+m+1}}{x - \lambda^{n+m} y} t^n s^m$.
-/
@[expose] noncomputable def genLambertRogers (a b : ℕ → ℂ) (x y t s lam : ℂ) : ℂ :=
  ∑' n : ℕ, ∑' m : ℕ,
    a n * b m * (x ^ (n + m + 1) / (x - lam ^ (n + m) * y)) * t ^ n * s ^ m

/-- Definitional unfolding lemma for `genLambertRogers`. -/
theorem genLambertRogers_def (a b : ℕ → ℂ) (x y t s lam : ℂ) :
    genLambertRogers a b x y t s lam =
      ∑' n : ℕ, ∑' m : ℕ,
        a n * b m * (x ^ (n + m + 1) / (x - lam ^ (n + m) * y)) * t ^ n * s ^ m :=
  rfl

/-- Specialization of `genLambertRogers` at
$(x, y, t, s, \lambda) = (1, \varepsilon q^{-\beta}, q^{\alpha}, q^{\alpha}, q^{\alpha})$ for
$q \neq 0$ and $\alpha, \beta \in \mathbb{Z}$. -/
theorem genLambertRogers_spec_q_pow (a b : ℕ → ℂ) (ε : ℂ) {q : ℂ} (hq : q ≠ 0) (α β : ℤ) :
    genLambertRogers a b 1 (ε * q ^ (-β)) (q ^ α) (q ^ α) (q ^ α) =
      ∑' n : ℕ, ∑' m : ℕ,
        a n * b m * (q ^ (α * (n + m)) / (1 - ε * q ^ (α * (n + m) - β))) := by
  refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  have hpow_nm : (q ^ α) ^ (n + m) = q ^ (α * ((n : ℤ) + (m : ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_add]
  have hpow_mul : (q ^ α) ^ n * (q ^ α) ^ m = q ^ (α * ((n : ℤ) + (m : ℤ))) := by
    rw [← pow_add, hpow_nm]
  have hsub : (q ^ α) ^ (n + m) * (ε * q ^ (-β)) = ε * q ^ (α * ((n : ℤ) + (m : ℤ)) - β) := by
    rw [hpow_nm, mul_left_comm, ← zpow_add₀ hq, ← sub_eq_add_neg]
  rw [hsub, one_pow, ← hpow_mul]
  ring

private lemma summable_genLambertRogers_prod (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂)
    (hlam : ‖lam‖ < 1) :
    Summable (fun p : (ℕ × ℕ) × ℕ ↦
      (y / x) ^ p.2 * (a p.1.1 * (lam ^ p.2 * t * x) ^ p.1.1) *
        (b p.1.2 * (lam ^ p.2 * s * x) ^ p.1.2)) := by
  have hprod_nm : Summable (fun q : ℕ × ℕ ↦ (‖a q.1‖ * ‖x * t‖ ^ q.1) *
      (‖b q.2‖ * ‖s * x‖ ^ q.2)) :=
    (summable_norm_pow_of_lt hf hxt).mul_of_nonneg (summable_norm_pow_of_lt hg hsx)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  refine Summable.of_norm_bounded (hprod_nm.mul_of_nonneg (summable_geom_norm_div hy)
    (fun q ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)))
    (fun k ↦ pow_nonneg (norm_nonneg _) _)) fun p ↦ ?_
  rcases p with ⟨⟨n, m⟩, k⟩
  have hterm : (y / x) ^ k * (a n * (lam ^ k * t * x) ^ n) *
      (b m * (lam ^ k * s * x) ^ m) =
      (a n * (x * t) ^ n) * (b m * (s * x) ^ m) * (y / x) ^ k *
        (lam ^ (n + m)) ^ k := by ring
  rw [hterm, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow, norm_pow, norm_pow]
  simpa only [mul_assoc] using mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)))
      (pow_nonneg (norm_nonneg _) _))
    (norm_pow_pow_le_one hlam (n + m) k)

private lemma hasSum_rogers_fiber_k (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂) (hlam : ‖lam‖ < 1)
    (k : ℕ) :
    HasSum (fun q : ℕ × ℕ ↦ (y / x) ^ k * (a q.1 * (lam ^ k * t * x) ^ q.1) *
        (b q.2 * (lam ^ k * s * x) ^ q.2))
      ((y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x)) := by
  have hv : ‖lam ^ k * s * x‖ < R₂ := by
    rw [mul_assoc]; exact lt_of_le_of_lt (norm_pow_mul_le hlam k) hsx
  have hscaled := (hasSum_prod_mul (hf _ ((norm_pow_mul_comm_le hlam k).trans_lt hxt))
    (hg _ hv)).mul_left ((y / x) ^ k)
  rw [← mul_assoc] at hscaled
  exact hscaled.congr_fun fun q ↦ by ring

/-- Summability of the right-hand series in Rogers' formula. -/
theorem summable_genLambertRogers_rhs (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂)
    (hlam : ‖lam‖ < 1) :
    Summable (fun k : ℕ ↦ (y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x)) := by
  have hprod :=
    (summable_genLambertRogers_prod a b f g R₁ R₂ hf hg hy hxt hsx hlam).prod_symm
  exact (hprod.hasSum.prod_fiberwise
    (hasSum_rogers_fiber_k a b f g R₁ R₂ hf hg hxt hsx hlam)).summable

/-- `HasSum` version of Rogers' formula on disks $|u| < R_1$ and $|v| < R_2$. -/
theorem hasSum_genLambertRogers (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂)
    (hlam : ‖lam‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ∑' m : ℕ,
        a n * b m * (x ^ (n + m + 1) / (x - lam ^ (n + m) * y)) * t ^ n * s ^ m)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x)) := by
  have hprod := summable_genLambertRogers_prod a b f g R₁ R₂ hf hg hy hxt hsx hlam
  have hpair : HasSum
      (fun q : ℕ × ℕ ↦
        a q.1 * b q.2 * (x ^ (q.1 + q.2 + 1) / (x - lam ^ (q.1 + q.2) * y)) *
          t ^ q.1 * s ^ q.2)
      (∑' k : ℕ, (y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x)) := by
    refine hasSum_of_prod_fiberwise hprod (fun q ↦ ?_)
      (hasSum_rogers_fiber_k a b f g R₁ R₂ hf hg hxt hsx hlam)
    rcases q with ⟨n, m⟩
    have hgeom := hasSum_scaled_div_sub (n + m) (a n * b m * t ^ n * s ^ m)
      (norm_pow_mul_lt hlam hy (n + m))
    rw [show a n * b m * t ^ n * s ^ m * (x ^ (n + m + 1) / (x - lam ^ (n + m) * y)) =
      a n * b m * (x ^ (n + m + 1) / (x - lam ^ (n + m) * y)) * t ^ n * s ^ m by ring] at hgeom
    exact hgeom.congr_fun fun k ↦ by ring
  exact hpair.prod_fiberwise fun n ↦ (hpair.summable.prod_factor n).hasSum

/-- Rogers' formula for generalized Lambert–Rogers series:
$\sum_{n=0}^{\infty} \sum_{m=0}^{\infty} a_n b_m \frac{x^{n+m+1}}{x - \lambda^{n+m} y} t^n s^m =
\sum_{k=0}^{\infty} (y / x)^k f(\lambda^k t x) g(\lambda^k s x)$. -/
theorem rogers_formula (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hy : ‖y‖ < ‖x‖) (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂)
    (hlam : ‖lam‖ < 1) :
    genLambertRogers a b x y t s lam =
      ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x) :=
  (hasSum_genLambertRogers a b f g R₁ R₂ hf hg hy hxt hsx hlam).tsum_eq

/-- Rogers' formula when $f$ and $g$ are entire. -/
theorem rogers_formula_entire (a b : ℕ → ℂ) (f g : ℂ → ℂ)
    (hf : ∀ u : ℂ, HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s lam : ℂ} (hy : ‖y‖ < ‖x‖) (hlam : ‖lam‖ < 1) :
    genLambertRogers a b x y t s lam =
      ∑' k : ℕ, (y / x) ^ k * f (lam ^ k * t * x) * g (lam ^ k * s * x) :=
  rogers_formula a b f g (‖x * t‖ + 1) (‖s * x‖ + 1) (fun u _ ↦ hf u) (fun v _ ↦ hg v) hy
    (lt_add_one _) (lt_add_one _) hlam

/-- Operational Partial Theta representation of `genLambertRogers` when $q \neq 0$:
$\mathcal{L}_{a,b}(x, y, t, s; q) = \Theta(y\mathbf{D}_q)\{f(t x) g(s x)\}$. -/
theorem genLambertRogers_eq_partialTheta (a b : ℕ → ℂ) (f g : ℂ → ℂ) (R₁ R₂ : ℝ)
    (hf : ∀ u : ℂ, ‖u‖ < R₁ → HasSum (fun n ↦ a n * u ^ n) (f u))
    (hg : ∀ v : ℂ, ‖v‖ < R₂ → HasSum (fun m ↦ b m * v ^ m) (g v))
    {x y t s q : ℂ} (hy : ‖y‖ < ‖x‖) (hxt : ‖x * t‖ < R₁) (hsx : ‖s * x‖ < R₂)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    genLambertRogers a b x y t s q =
      partialTheta y q (fun u ↦ f (t * u) * g (s * u)) x := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt hy
  rw [rogers_formula a b f g R₁ R₂ hf hg hy hxt hsx hq,
    partialTheta_eq_tsum y q (fun u ↦ f (t * u) * g (s * u)) hx hq0]
  refine tsum_congr fun k ↦ ?_
  rw [mul_left_comm t, mul_left_comm s, ← mul_assoc (q ^ k) t x, ← mul_assoc (q ^ k) s x,
    ← mul_assoc]

end Papers.arxiv_2507_15160
