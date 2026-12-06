module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2511_00889.TranslationIdentities

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Normal Convergence, Classical Depth-1 Polylogarithms, and Holomorphicity on $U_r$

Normal convergence definitions and estimates, classical depth-$1$ polylogarithm properties, normal
convergence and holomorphicity of multiple polylogarithms on $U_r$, and binomial-shift normal
summability lemmas (`arXiv:2511.00889v1`), proved under standard Lean axioms.

## Main declarations

- `supNorm`, `supNorm_def`, `supNorm_nonneg`, `norm_le_supNorm`, `supNorm_le`: uniform supremum
  norm on a set.
- `IsNormallySummableOn`, `isNormallySummableOn_def`, `isNormallySummableOn_iff`,
  `IsNormallySummableOn.summable_norm`, `IsNormallySummableOn.summable`,
  `IsNormallySummableOn.supNorm_tsum_le`, `IsNormallySummableOn.supNorm_tsum_sub_sum_le`,
  `IsNormallySummableOn.tendstoUniformlyOn_tsum`: normal summability on a set and uniform
  convergence of finite partial sums.
- `exists_closedPolydisc_subset_of_isOpen`, `isNormallySummableOn_mplTerm_of_isCompact_domainU`,
  `differentiableOn_mplSeries_domainU`, `analyticOnNhd_mplSeries_domainU`: normal convergence on
  compact subsets of $U_r$ and complex differentiability / analyticity of
  $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ on $U_r$.
- `isNormallySummableOn_mplTerm_finOne_of_norm_lt_one`,
  `tendsto_mplPartialSum_finOne_of_norm_lt_one`, `differentiable_mplSeries_finOne_of_norm_lt_one`,
  `analyticOnNhd_mplSeries_finOne_of_norm_lt_one`, `mplSeries_finOne_one_eq_riemannZeta`,
  `sum_Ioo_pow_eq_of_ne_one`, `norm_sum_Ioo_pow_le_of_ne_one`,
  `not_convergent_mplPartialSum_finOne_of_re_lt_zero`: classical depth-$1$ polylogarithm
  convergence, Riemann zeta specialization, geometric partial-sum bound, and divergence for
  $\Re(s) < 0$ on the unit circle.
- `normal_counterexample`, `isNormallySummableOn_of_isCompact_domainU`, `normal_of_two_le`:
  depth-$1$ counterexample at $n_1 = 1$, normal summability for $n_1 \ge 2$ on compact subsets of
  $U_r$, and the full statement for $r \ge 2$.
- `exists_nat_add_mem_domainU`, `minShiftDomainU`, `minShiftDomainU_spec`, `minShiftDomainU_le`,
  `tail_normal`, `tail_normal_tailSum`, `cor_lem_tail_series_bound`: minimal shift into $U_r$ and
  uniform $O(N^{-\epsilon})$ shifted normal-convergence bounds on closed polydiscs.
- `one_lt_re_add_deltaInd_of_mem_domainUz`, `two_lt_re_sum_two_add_deltaInd`,
  `cons_add_one_mem_domainU_of_mem_domainUz`, `merge_prop_Urz_mem_domainUz`,
  `cor_lem_red1_mem_domainUz`, `cor_lem_red2_mem_domainUz`: coordinate-merging domain reductions on
  $U_r(\mathbf{z})$.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1 (lines 91–110, 129–130): classical depth-$1$ Dirichlet series properties and normal
  convergence / holomorphicity of $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ on $U_r$ (`[BS1, Prop 2]`).
- Section 3 (lines 492–531, 649–778): `supNorm` and `IsNormallySummableOn`,
  `normal_counterexample`, `isNormallySummableOn_of_isCompact_domainU`, and `normal_of_two_le`,
  `tail_normal` and `tail_normal_tailSum`, and
  domain-reduction / shifted tail-series estimates for `\label{cor-lem}` and `\label{prop-Urz}`.

## Formalization Notes

1. In Lemma `\label{normal}` (`MP-Domain.tex`, lines 509–516), the stated family includes $n_1 = 1$
   when $r = 1$. For $r = 1$, $z = (1)$, and $K = \{(2)\} \subseteq U_1$, the summand at $n_1 = 1$
   equals $1$ for every $k \ge 0$, so the full family is not normally summable on $K$
   (`normal_counterexample`). Restricting to $n_1 \ge 2$ yields normal summability on every compact
   subset of $U_r$ for all $r \ge 1$ (`isNormallySummableOn_of_isCompact_domainU`), and for
   $r \ge 2$ the ordering $n_1 > n_2 > 0$ forces $n_1 \ge 2$ (`normal_of_two_le`).
-/

public section

namespace Papers.arxiv_2511_00889

open Filter Metric Set Topology

/-! ### Uniform Supremum Norm and Normal Summability -/

/-- Supremum norm $\|f\|_S := \sup_{x \in S} \|f(x)\|$ (with totalized value $0$ on empty or
unbounded images). -/
noncomputable def supNorm {X : Type*} (f : X → ℂ) (S : Set X) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' S)

theorem supNorm_def {X : Type*} (f : X → ℂ) (S : Set X) :
    supNorm f S = sSup ((fun x ↦ ‖f x‖) '' S) := by rfl

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg {X : Type*} (f : X → ℂ) (S : Set X) : 0 ≤ supNorm f S :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Pointwise norm is bounded by `supNorm` when the image of `‖f ·‖` on `S` is bounded above. -/
theorem norm_le_supNorm {X : Type*} {f : X → ℂ} {S : Set X}
    (hB : BddAbove ((fun x ↦ ‖f x‖) '' S)) {x : X} (hx : x ∈ S) : ‖f x‖ ≤ supNorm f S :=
  le_csSup hB ⟨x, hx, rfl⟩

/-- Upper bound on `supNorm` from a nonnegative pointwise norm bound on `S`. -/
theorem supNorm_le {X : Type*} {f : X → ℂ} {S : Set X} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ c) : supNorm f S ≤ c := by
  by_cases hne : S.Nonempty
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, hxEq⟩ ↦ hxEq ▸ hf x hx
  · rw [not_nonempty_iff_eq_empty.mp hne, supNorm_def, image_empty, Real.sSup_empty]
    exact hc

/-- Normal summability of an indexed family of complex-valued functions on a set `S`. -/
def IsNormallySummableOn {X ι : Type*} (f : ι → X → ℂ) (S : Set X) : Prop :=
  (∀ i, BddAbove ((fun x ↦ ‖f i x‖) '' S)) ∧ Summable fun i ↦ supNorm (f i) S

theorem isNormallySummableOn_def {X ι : Type*} (f : ι → X → ℂ) (S : Set X) :
    IsNormallySummableOn f S =
      ((∀ i, BddAbove ((fun x ↦ ‖f i x‖) '' S)) ∧ Summable fun i ↦ supNorm (f i) S) := by rfl

@[simp, grind =] theorem isNormallySummableOn_iff {X ι : Type*} {f : ι → X → ℂ} {S : Set X} :
    IsNormallySummableOn f S ↔
      (∀ i, BddAbove ((fun x ↦ ‖f i x‖) '' S)) ∧ Summable fun i ↦ supNorm (f i) S := by rfl

/-- Pointwise absolute summability on `S` from normal summability. -/
theorem IsNormallySummableOn.summable_norm {X ι : Type*} {f : ι → X → ℂ} {S : Set X}
    (h : IsNormallySummableOn f S) {x : X} (hx : x ∈ S) : Summable fun i ↦ ‖f i x‖ :=
  h.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ norm_le_supNorm (h.1 i) hx

/-- Pointwise summability on `S` from normal summability. -/
theorem IsNormallySummableOn.summable {X ι : Type*} {f : ι → X → ℂ} {S : Set X}
    (h : IsNormallySummableOn f S) {x : X} (hx : x ∈ S) : Summable fun i ↦ f i x :=
  (h.summable_norm hx).of_norm

/-- The `supNorm` of the infinite sum is bounded by the sum of the `supNorm`s. -/
theorem IsNormallySummableOn.supNorm_tsum_le {X ι : Type*} {f : ι → X → ℂ} {S : Set X}
    (h : IsNormallySummableOn f S) :
    supNorm (fun x ↦ ∑' i, f i x) S ≤ ∑' i, supNorm (f i) S := by
  refine supNorm_le (tsum_nonneg fun _ ↦ supNorm_nonneg _ _) fun x hx ↦ ?_
  have hnorm := h.summable_norm hx
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun i ↦ norm_le_supNorm (h.1 i) hx) h.2)

/-- Uniform Cauchy tail bound: the `supNorm` of `∑' i, f i x - ∑ i ∈ s, f i x` on `S` is
bounded by the `tsum` of `supNorm (f i) S` over `i ∉ s`. -/
theorem IsNormallySummableOn.supNorm_tsum_sub_sum_le {X ι : Type*} {f : ι → X → ℂ} {S : Set X}
    (h : IsNormallySummableOn f S) (s : Finset ι) :
    supNorm (fun x ↦ (∑' i, f i x) - ∑ i ∈ s, f i x) S ≤
      ∑' i : {i : ι // i ∉ s}, supNorm (f i.1) S := by
  classical
  refine supNorm_le (tsum_nonneg fun _ ↦ supNorm_nonneg _ _) fun x hx ↦ ?_
  have hxsum := h.summable_norm hx
  rw [← hxsum.of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (hxsum.subtype _)).trans
    ((hxsum.subtype _).tsum_le_tsum (fun i ↦ norm_le_supNorm (h.1 i.1) hx) (h.2.subtype _))

/-- Normal summability on `S` implies uniform convergence of finite partial sums on `S`. -/
theorem IsNormallySummableOn.tendstoUniformlyOn_tsum {X ι : Type*} {f : ι → X → ℂ} {S : Set X}
    (h : IsNormallySummableOn f S) :
    TendstoUniformlyOn (fun (s : Finset ι) x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑' i, f i x)
      atTop S := by
  classical
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have htend := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun i ↦ supNorm (f i) S)).2 ε hε
  filter_upwards [htend] with s hs x hx
  have hxsum := h.summable_norm hx
  rw [dist_eq_norm, ← hxsum.of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm (hxsum.subtype _)).trans ?_) hs
  exact (hxsum.subtype _).tsum_le_tsum (fun i ↦ norm_le_supNorm (h.1 i.1) hx) (h.2.subtype _)

private lemma isNormallySummableOn_of_le {X ι : Type*} {f : ι → X → ℂ} {S : Set X} {c : ι → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hcs : Summable c) (hle : ∀ i, ∀ x ∈ S, ‖f i x‖ ≤ c i) :
    IsNormallySummableOn f S ∧ ∑' i, supNorm (f i) S ≤ ∑' i, c i := by
  have hbdd : ∀ i, BddAbove ((fun x ↦ ‖f i x‖) '' S) := fun i ↦
    ⟨c i, by rintro _ ⟨x, hx, rfl⟩; exact hle i x hx⟩
  have hsup : ∀ i, supNorm (f i) S ≤ c i := fun i ↦ supNorm_le (hc0 i) (hle i)
  have hsum : Summable fun i ↦ supNorm (f i) S :=
    hcs.of_nonneg_of_le (fun _ ↦ supNorm_nonneg _ _) hsup
  exact ⟨⟨hbdd, hsum⟩, hsum.tsum_le_tsum hsup hcs⟩

private lemma isNormallySummableOn_mono {X ι : Type*} {f : ι → X → ℂ} {S₁ S₂ : Set X}
    (hsub : S₁ ⊆ S₂) (h : IsNormallySummableOn f S₂) : IsNormallySummableOn f S₁ := by
  refine ⟨fun i ↦ (h.1 i).mono (image_mono hsub),
    h.2.of_nonneg_of_le (fun _ ↦ supNorm_nonneg _ _) fun i ↦ ?_⟩
  exact supNorm_le (supNorm_nonneg _ _) fun x hx ↦ norm_le_supNorm (h.1 i) (hsub hx)

private lemma isNormallySummableOn_biUnion {X ι κ : Type*} {f : ι → X → ℂ} {t : Finset κ}
    {U : κ → Set X} (h : ∀ j ∈ t, IsNormallySummableOn f (U j)) :
    IsNormallySummableOn f (⋃ j ∈ t, U j) := by
  classical
  have hbdd : ∀ i, BddAbove ((fun x ↦ ‖f i x‖) '' (⋃ j ∈ t, U j)) := fun i ↦
    ⟨∑ j ∈ t, supNorm (f i) (U j), by
      rintro _ ⟨x, hx, rfl⟩
      simp only [mem_iUnion, exists_prop] at hx
      rcases hx with ⟨j, hj, hxj⟩
      exact (norm_le_supNorm ((h j hj).1 i) hxj).trans
        (Finset.single_le_sum (fun k _ ↦ supNorm_nonneg (f i) (U k)) hj)⟩
  have hsum : Summable fun i ↦ ∑ j ∈ t, supNorm (f i) (U j) :=
    summable_sum fun j hj ↦ (h j hj).2
  refine ⟨hbdd, hsum.of_nonneg_of_le (fun _ ↦ supNorm_nonneg _ _) fun i ↦ ?_⟩
  exact supNorm_le (Finset.sum_nonneg fun _ _ ↦ supNorm_nonneg _ _) fun x hx ↦ by
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨j, hj, hxj⟩
    exact (norm_le_supNorm ((h j hj).1 i) hxj).trans
      (Finset.single_le_sum (fun k _ ↦ supNorm_nonneg (f i) (U k)) hj)

private lemma isNormallySummableOn_comp_injective {X ι ι' : Type*} {f : ι → X → ℂ}
    {S : Set X} (h : IsNormallySummableOn f S) {e : ι' → ι} (he : Function.Injective e) :
    IsNormallySummableOn (fun j ↦ f (e j)) S :=
  ⟨fun j ↦ h.1 (e j), h.2.comp_injective he⟩

/-! ### Helper Bounds for Pochhammer Polynomials, Polydiscs, and Prefix Sums -/

private lemma ascPochhammer_eval_nonneg_and_mono :
    ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ y →
      0 ≤ (ascPochhammer ℝ m).eval x ∧ (ascPochhammer ℝ m).eval x ≤ (ascPochhammer ℝ m).eval y
  | 0, _, _, _, _ => by simp
  | m + 1, x, y, hx, hxy => by
    obtain ⟨hpx, hm⟩ := ascPochhammer_eval_nonneg_and_mono m hx hxy
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    refine ⟨mul_nonneg hpx (by positivity), ?_⟩
    exact mul_le_mul hm (by linarith) (by positivity) (hpx.trans hm)

private lemma ascPochhammer_eval_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ m).eval x ≤ (ascPochhammer ℝ m).eval y :=
  (ascPochhammer_eval_nonneg_and_mono m hx hxy).2

private lemma ascPochhammer_ofReal_norm :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x →
      ‖(ascPochhammer ℂ m).eval (x : ℂ)‖ = (ascPochhammer ℝ m).eval x
  | 0, _, _ => by simp
  | m + 1, x, hx => by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul,
      ascPochhammer_ofReal_norm m hx]
    congr 1
    rw [show (x : ℂ) + (m : ℂ) = ((x + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma summable_ascPochhammer_rpow_two (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦
      ((ascPochhammer ℝ (k + 1)).eval (R + 1) / ((k + 1).factorial : ℝ)) *
        (2 : ℝ) ^ (-(k : ℝ)) := by
  have h2 := (summable_norm_ascPochhammer_div_factorial_mul_cpow
    ((R + 2 : ℝ) : ℂ) (n₁ := 2) le_rfl).mul_left ((2 : ℝ) ^ (R + 2))
  refine h2.congr fun k ↦ ?_
  have hpow : (2 : ℝ) ^ (R + 2) * ‖((2 : ℕ) : ℂ) ^ (-(((R + 2 : ℝ) : ℂ) + k))‖ =
      (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos (by decide), Complex.neg_re, Complex.add_re,
      Complex.ofReal_re, Complex.natCast_re, Nat.cast_ofNat, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [norm_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ (R + 2)), mul_assoc, hpow, norm_div,
    Complex.norm_natCast, show (((R + 2 : ℝ) : ℂ) - 1) = ((R + 1 : ℝ) : ℂ) by push_cast; ring,
    ascPochhammer_ofReal_norm (k + 1) (by linarith)]

private lemma summable_rpow_prod_of_mem_domainU {r : ℕ} {σ : Fin r → ℝ}
    (hσ : (fun i ↦ (σ i : ℂ)) ∈ domainU r) :
    Summable fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
      ∏ i : Fin r, (n.1 i : ℝ) ^ (-σ i) := by
  refine (summable_norm_mplTerm_of_mem_domainU (z := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
    hσ).congr fun n ↦ ?_
  rw [mplTerm_def, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_div, norm_pow, norm_one, one_pow, Complex.norm_natCast_cpow_of_pos (n.2.1 i),
    Complex.ofReal_re, one_div, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma sum_Iic_fin_succ {r : ℕ} (f : Fin (r + 1) → ℝ) (j : Fin r) :
    ∑ k ∈ Finset.Iic j.succ, f k = f 0 + ∑ k ∈ Finset.Iic j, f k.succ := by
  rw [show Finset.Iic j.succ = insert 0 ((Finset.Iic j).map ⟨Fin.succ, Fin.succ_injective r⟩) by
    ext k; cases k using Fin.cases with
    | zero => simp
    | succ i => simp,
    Finset.sum_insert (by simp), Finset.sum_map]
  rfl

private lemma sum_Iic_fin_cons_add {r : ℕ} (b : Fin (r + 1) → ℂ) (c : ℂ) (m : Fin (r + 1)) :
    ∑ k ∈ Finset.Iic m, ((Fin.cons (b 0 + c) (Fin.tail b) : Fin (r + 1) → ℂ) k).re =
      c.re + ∑ k ∈ Finset.Iic m, (b k).re := by
  induction m using Fin.induction with
  | zero => simp [show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp]; ring
  | succ j ih =>
    rw [sum_Iic_fin_succ, sum_Iic_fin_succ]
    simp only [Fin.cons_zero, Complex.add_re, Fin.cons_succ, Fin.tail] at ih ⊢
    linarith

private lemma norm_mplTerm_cons_ge_le {r : ℕ} {z s : Fin (r + 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {n : Fin (r + 1) → ℕ} (hn_pos : ∀ i, 0 < n i) (hn0 : 2 ≤ n 0) {σ : Fin (r + 1) → ℝ}
    {k k₀ : ℕ} (hk : k₀ ≤ k) {ε : ℝ}
    (hs0 : σ 0 ≤ (s 0).re + k₀ - ε) (hsi : ∀ i : Fin r, σ i.succ ≤ (s i.succ).re) :
    ‖mplTerm z (Fin.cons (s 0 + k) (Fin.tail s)) n‖ ≤
      (n 0 : ℝ) ^ (-ε) * (∏ i : Fin (r + 1), (n i : ℝ) ^ (-σ i)) *
        (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) := by
  rw [mplTerm_def, norm_prod, Fin.prod_univ_succ,
    Fin.prod_univ_succ (fun i ↦ (n i : ℝ) ^ (-σ i))]
  have hn0pos : (0 : ℝ) < n 0 := Nat.cast_pos.mpr (hn_pos 0)
  have h1 : ‖z 0 ^ n 0 / (n 0 : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) 0‖ ≤
      (n 0 : ℝ) ^ (-ε) * (n 0 : ℝ) ^ (-σ 0) * (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) := by
    rw [Fin.cons_zero, norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (hn_pos 0),
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), Complex.add_re, Complex.natCast_re]
    have hexp : -((s 0).re + (k : ℝ)) ≤ (-ε) + (-σ 0) + (-((k - k₀ : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hk]; linarith
    have hn01 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn_pos 0
    have hpow := Real.rpow_le_rpow_of_exponent_le hn01 hexp
    rw [Real.rpow_add hn0pos, Real.rpow_add hn0pos] at hpow
    have h2 : (n 0 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn0) (by simp)
    calc ‖z 0‖ ^ n 0 * (n 0 : ℝ) ^ (-((s 0).re + k))
        ≤ 1 * (n 0 : ℝ) ^ (-((s 0).re + k)) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hz 0))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (n 0 : ℝ) ^ (-ε) * (n 0 : ℝ) ^ (-σ 0) * (n 0 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) := by
          rw [one_mul]; exact hpow
      _ ≤ (n 0 : ℝ) ^ (-ε) * (n 0 : ℝ) ^ (-σ 0) * (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have htail :
      ∏ i : Fin r,
          ‖z i.succ ^ n i.succ / (n i.succ : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) i.succ‖ ≤
        ∏ i : Fin r, (n i.succ : ℝ) ^ (-σ i.succ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    simp only [Fin.cons_succ, Fin.tail]
    rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (hn_pos i.succ),
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
    have hni1 : (1 : ℝ) ≤ n i.succ := by exact_mod_cast hn_pos i.succ
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (hz i.succ))).trans
      (Real.rpow_le_rpow_of_exponent_le hni1 (by linarith [hsi i]))
  calc ‖z 0 ^ n 0 / (n 0 : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) 0‖ *
        ∏ i : Fin r,
          ‖z i.succ ^ n i.succ / (n i.succ : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) i.succ‖
      ≤ ((n 0 : ℝ) ^ (-ε) * (n 0 : ℝ) ^ (-σ 0) * (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ))) *
          ∏ i : Fin r, (n i.succ : ℝ) ^ (-σ i.succ) :=
        mul_le_mul h1 htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (by norm_num) _))
    _ = (n 0 : ℝ) ^ (-ε) * ((n 0 : ℝ) ^ (-σ 0) * ∏ i : Fin r, (n i.succ : ℝ) ^ (-σ i.succ)) *
          (2 : ℝ) ^ (-((k - k₀ : ℕ) : ℝ)) := by ring

private lemma shift_polydisc_params {r : ℕ} (b : Fin (r + 1) → ℂ) (k₀ : ℕ)
    (hb : Fin.cons (b 0 + k₀) (Fin.tail b) ∈ domainU (r + 1)) :
    ∃ ρ₀ ε : ℝ, 0 < ρ₀ ∧ 0 < ε ∧
      ((fun i : Fin (r + 1) ↦
        ((if i = 0 then (b 0).re + k₀ - ρ₀ - ε else (b i).re - ρ₀ : ℝ) : ℂ)) ∈
        domainU (r + 1)) := by
  let b' : Fin (r + 1) → ℂ := Fin.cons (b 0 + k₀) (Fin.tail b)
  let gaps : Fin (r + 1) → ℝ := fun m ↦ (∑ i ∈ Finset.Iic m, (b' i).re) - (m.1 + 1 : ℝ)
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty gaps
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun m _ ↦
    sub_pos.mpr ((mem_domainU_iff.mp hb) m)
  refine ⟨η / (4 * (r + 1 : ℝ)), η / 4, by positivity, by positivity, ?_⟩
  rw [mem_domainU_iff]; intro m
  have hgap : η ≤ gaps m := Finset.inf'_le _ (Finset.mem_univ m)
  have hsum : ∑ i ∈ Finset.Iic m,
      ((if i = 0 then (b 0).re + k₀ - η / (4 * (r + 1 : ℝ)) - η / 4
        else (b i).re - η / (4 * (r + 1 : ℝ)) : ℝ) : ℂ).re =
      (∑ i ∈ Finset.Iic m, (b' i).re) -
        ((m.1 + 1 : ℝ) * (η / (4 * (r + 1 : ℝ))) + η / 4) := by
    have hsplit : (fun i : Fin (r + 1) ↦
        if i = 0 then (b 0).re + k₀ - η / (4 * (r + 1 : ℝ)) - η / 4
        else (b i).re - η / (4 * (r + 1 : ℝ))) =
        fun i : Fin (r + 1) ↦
          ((b' i).re - η / (4 * (r + 1 : ℝ))) - (if i = 0 then η / 4 else 0) := by
      ext i; cases i using Fin.cases with
      | zero => simp [b']
      | succ j => simp [b', Fin.tail]
    simp only [Complex.ofReal_re, hsplit, Finset.sum_sub_distrib, Finset.sum_const,
      Fin.card_Iic, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_Iic, Fin.zero_le, ↓reduceIte]
    push_cast; ring
  have hm_le : (m.1 + 1 : ℝ) * (η / (4 * (r + 1 : ℝ))) ≤ η / 4 := by
    have hm_r : (m.1 + 1 : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast m.2
    calc (m.1 + 1 : ℝ) * (η / (4 * (r + 1 : ℝ)))
        ≤ (r + 1 : ℝ) * (η / (4 * (r + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_r (by positivity)
      _ = η / 4 := by field_simp
  rw [hsum]; dsimp only [gaps] at hgap; linarith

private lemma shifted_normal_on_closedPolydisc {r : ℕ} {z b : Fin (r + 1) → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (k₀ : ℕ) (hb : Fin.cons (b 0 + k₀) (Fin.tail b) ∈ domainU (r + 1)) :
    ∃ (ρ : Fin (r + 1) → ℝ) (ε C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
      (∀ N : ℕ, 2 ≤ N →
        IsNormallySummableOn
          (fun p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} ×
              {k : ℕ // k₀ ≤ k} ↦
            fun s : Fin (r + 1) → ℂ ↦
              ((ascPochhammer ℂ (p.2.1 + 1)).eval (s 0 - 1) / ((p.2.1 + 1).factorial : ℂ)) *
                mplTerm z (Fin.cons (s 0 + p.2.1) (Fin.tail s)) p.1.1)
          (closedPolydisc b ρ) ∧
        (∑' p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} ×
            {k : ℕ // k₀ ≤ k},
          supNorm
            (fun s : Fin (r + 1) → ℂ ↦
              ((ascPochhammer ℂ (p.2.1 + 1)).eval (s 0 - 1) / ((p.2.1 + 1).factorial : ℂ)) *
                mplTerm z (Fin.cons (s 0 + p.2.1) (Fin.tail s)) p.1.1)
            (closedPolydisc b ρ)) ≤ C * (N : ℝ) ^ (-ε)) ∧
      (∀ M N : ℕ, 2 ≤ N →
        IsNormallySummableOn
          (fun k : {k : ℕ // k₀ ≤ k} ↦
            fun s : Fin (r + 1) → ℂ ↦
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N)
          (closedPolydisc b ρ) ∧
        (∑' k : {k : ℕ // k₀ ≤ k},
          supNorm
            (fun s : Fin (r + 1) → ℂ ↦
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N)
            (closedPolydisc b ρ)) ≤ C * (N : ℝ) ^ (-ε)) := by
  obtain ⟨ρ₀, ε, hρ₀, hε, hσU⟩ := shift_polydisc_params b k₀ hb
  let σ : Fin (r + 1) → ℝ := fun i ↦
    if i = 0 then (b 0).re + k₀ - ρ₀ - ε else (b i).re - ρ₀
  let R : ℝ := ‖b 0‖ + ρ₀
  let ck : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ k₀ * (((ascPochhammer ℝ (k + 1)).eval (R + 1) / ((k + 1).factorial : ℝ)) *
      (2 : ℝ) ^ (-(k : ℝ)))
  let dn : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} → ℝ := fun n ↦
    ∏ i : Fin (r + 1), (n.1 i : ℝ) ^ (-σ i)
  have hR0 : 0 ≤ R := by positivity
  have hck_nonneg : ∀ k, 0 ≤ ck k := fun k ↦
    mul_nonneg (by positivity)
      (mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg_and_mono (k + 1) (by linarith) le_rfl).1
        (by positivity)) (Real.rpow_nonneg (by norm_num) _))
  have hdn_nonneg : ∀ n, 0 ≤ dn n := fun n ↦
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hck_sum : Summable ck := (summable_ascPochhammer_rpow_two R hR0).mul_left ((2 : ℝ) ^ k₀)
  have hdn_sum : Summable dn := summable_rpow_prod_of_mem_domainU hσU
  let C₁ : ℝ := ∑' k : {k : ℕ // k₀ ≤ k}, ck k.1
  let C₂ : ℝ := ∑' n, dn n
  have hck_sub : Summable fun k : {k : ℕ // k₀ ≤ k} ↦ ck k.1 :=
    hck_sum.comp_injective Subtype.coe_injective
  have hC₁ : 0 ≤ C₁ := tsum_nonneg fun k ↦ hck_nonneg k.1
  have hC₂ : 0 ≤ C₂ := tsum_nonneg hdn_nonneg
  have hbound_pt : ∀ (N : ℕ) (hN : 2 ≤ N)
      (n : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0})
      (k : {k : ℕ // k₀ ≤ k}) {s : Fin (r + 1) → ℂ}, s ∈ closedPolydisc b (fun _ ↦ ρ₀) →
      ‖((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
        mplTerm z (Fin.cons (s 0 + k.1) (Fin.tail s)) n.1‖ ≤
        (N : ℝ) ^ (-ε) * (dn ⟨n.1, n.2.1, n.2.2.1⟩ * ck k.1) := by
    intro N hN n k s hs
    have hs0_norm : ‖s 0‖ ≤ R := by
      have hdist := (mem_closedPolydisc_iff.mp hs) 0
      rw [dist_eq_norm] at hdist
      calc ‖s 0‖ = ‖(s 0 - b 0) + b 0‖ := by ring_nf
        _ ≤ ‖s 0 - b 0‖ + ‖b 0‖ := norm_add_le _ _
        _ ≤ ρ₀ + ‖b 0‖ := by linarith
        _ = R := add_comm _ _
    have hpoch : ‖(ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)‖ ≤
        (ascPochhammer ℝ (k.1 + 1)).eval (R + 1) / ((k.1 + 1).factorial : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        ((norm_ascPochhammer_eval_le (s 0) k.1).trans
          (ascPochhammer_eval_mono (k.1 + 1) (by positivity) (by linarith)))
        (by positivity)
    have hs_re : ∀ i : Fin (r + 1), (b i).re - ρ₀ ≤ (s i).re := fun i ↦ by
      have hdist := (mem_closedPolydisc_iff.mp hs) i
      rw [dist_eq_norm] at hdist
      have habs : |(b i - s i).re| ≤ ‖b i - s i‖ := Complex.abs_re_le_norm _
      rw [norm_sub_rev] at habs
      have hsub : (b i - s i).re = (b i).re - (s i).re := by simp
      linarith [(abs_le.mp (habs.trans hdist)).2]
    have hm := norm_mplTerm_cons_ge_le (s := s) hz n.2.1 (hN.trans n.2.2.2) k.2
      (σ := σ) (ε := ε) (by simp only [σ, ↓reduceIte]; linarith [hs_re 0])
      (fun i ↦ by simp only [σ, Fin.succ_ne_zero, ↓reduceIte]; exact hs_re i.succ)
    have hnN : (n.1 0 : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast n.2.2.2) (by linarith)
    have h2pow : (2 : ℝ) ^ (-((k.1 - k₀ : ℕ) : ℝ)) = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (-(k.1 : ℝ)) := by
      rw [Nat.cast_sub k.2, neg_sub, sub_eq_add_neg, Real.rpow_add (by norm_num),
        Real.rpow_natCast, mul_comm]
    have hdn_n : 0 ≤ dn ⟨n.1, n.2.1, n.2.2.1⟩ := hdn_nonneg _
    have hm_le : (n.1 0 : ℝ) ^ (-ε) * dn ⟨n.1, n.2.1, n.2.2.1⟩ *
          (2 : ℝ) ^ (-((k.1 - k₀ : ℕ) : ℝ)) ≤
        (N : ℝ) ^ (-ε) * dn ⟨n.1, n.2.1, n.2.2.1⟩ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (-(k.1 : ℝ))) := by
      rw [← h2pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnN hdn_n)
        (Real.rpow_nonneg (by norm_num) _)
    rw [norm_mul]
    calc ‖(ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)‖ *
          ‖mplTerm z (Fin.cons (s 0 + k.1) (Fin.tail s)) n.1‖
        ≤ ((ascPochhammer ℝ (k.1 + 1)).eval (R + 1) / ((k.1 + 1).factorial : ℝ)) *
            ((N : ℝ) ^ (-ε) * dn ⟨n.1, n.2.1, n.2.2.1⟩ *
              ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ (-(k.1 : ℝ)))) :=
          mul_le_mul hpoch (hm.trans hm_le) (norm_nonneg _)
            (div_nonneg (ascPochhammer_eval_nonneg_and_mono (k.1 + 1) (by linarith) le_rfl).1
              (by positivity))
      _ = (N : ℝ) ^ (-ε) * (dn ⟨n.1, n.2.1, n.2.2.1⟩ * ck k.1) := by dsimp [ck]; ring
  refine ⟨fun _ ↦ ρ₀, ε, C₁ * C₂, fun _ ↦ hρ₀, hε, mul_nonneg hC₁ hC₂, ?_, ?_⟩
  · intro N hN
    let emb : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} →
        {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
      fun n ↦ ⟨n.1, n.2.1, n.2.2.1⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ by injection h with h; exact Subtype.ext h
    have hdn_N : Summable fun n ↦ dn (emb n) := hdn_sum.comp_injective hemb
    have hprod_sum : Summable fun p :
        {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} ×
          {k : ℕ // k₀ ≤ k} ↦ (N : ℝ) ^ (-ε) * (dn (emb p.1) * ck p.2.1) :=
      (hdn_N.mul_of_nonneg hck_sub (fun n ↦ hdn_nonneg (emb n)) fun k ↦ hck_nonneg k.1).mul_left _
    obtain ⟨hnorm, htsum⟩ := isNormallySummableOn_of_le
      (fun p ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (hdn_nonneg _) (hck_nonneg _)))
      hprod_sum fun p s hs ↦ hbound_pt N hN p.1 p.2 hs
    refine ⟨hnorm, htsum.trans ?_⟩
    rw [tsum_mul_left, ← hdn_N.tsum_mul_tsum hck_sub
      (hdn_N.mul_of_nonneg hck_sub (fun n ↦ hdn_nonneg (emb n)) fun k ↦ hck_nonneg k.1)]
    have hdn_le : ∑' n, dn (emb n) ≤ C₂ := tsum_comp_le_tsum_of_inj hdn_sum hdn_nonneg hemb
    calc (N : ℝ) ^ (-ε) * ((∑' n, dn (emb n)) * C₁)
        ≤ (N : ℝ) ^ (-ε) * (C₂ * C₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn_le hC₁)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = C₁ * C₂ * (N : ℝ) ^ (-ε) := by ring
  · intro M N hN
    let ckN : {k : ℕ // k₀ ≤ k} → ℝ := fun k ↦ (N : ℝ) ^ (-ε) * (C₂ * ck k.1)
    have hckN_sum : Summable ckN := (hck_sub.mul_left C₂).mul_left ((N : ℝ) ^ (-ε))
    have hle : ∀ (k : {k : ℕ // k₀ ≤ k}), ∀ s ∈ closedPolydisc b (fun _ ↦ ρ₀),
        ‖((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N‖ ≤ ckN k := by
      intro k s hs
      rw [mplTailSum_def, Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach (mplTailTupleSet (r + 1) M N)]
      let embM : ↥(mplTailTupleSet (r + 1) M N) ↪
          {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
        ⟨fun n ↦ ⟨n.1, fun i ↦ ((mem_mplTailTupleSet_iff.mp n.2).1 i).1,
            (mem_mplTailTupleSet_iff.mp n.2).2.1⟩,
          fun _ _ h ↦ by injection h with h; exact Subtype.ext h⟩
      let S : Finset {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
        (mplTailTupleSet (r + 1) M N).attach.map embM
      have hterm : ∑ n ∈ (mplTailTupleSet (r + 1) M N).attach,
          ‖((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
            mplTerm z (Fin.cons (s 0 + k.1) (Fin.tail s)) n.1‖ ≤
          ∑ n ∈ (mplTailTupleSet (r + 1) M N).attach,
            (N : ℝ) ^ (-ε) * (dn (embM n) * ck k.1) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hmem := mem_mplTailTupleSet_iff.mp n.2
        exact hbound_pt N hN ⟨n.1, fun i ↦ (hmem.1 i).1, hmem.2.1, hmem.2.2 (Nat.succ_pos _)⟩ k hs
      refine hterm.trans ?_
      have hsumS : ∑ n ∈ (mplTailTupleSet (r + 1) M N).attach,
            (N : ℝ) ^ (-ε) * (dn (embM n) * ck k.1) =
          (N : ℝ) ^ (-ε) * ((∑ n ∈ S, dn n) * ck k.1) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_map]
      rw [hsumS]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hdn_sum.sum_le_tsum S fun n _ ↦ hdn_nonneg n) (hck_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨hnorm, htsum⟩ := isNormallySummableOn_of_le
      (f := fun k : {k : ℕ // k₀ ≤ k} ↦ fun s : Fin (r + 1) → ℂ ↦
        ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N)
      (S := closedPolydisc b (fun _ ↦ ρ₀)) (c := ckN)
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg hC₂ (hck_nonneg k.1)))
      hckN_sum hle
    refine ⟨hnorm, htsum.trans ?_⟩
    rw [show (∑' k : {k : ℕ // k₀ ≤ k}, ckN k) = C₁ * C₂ * (N : ℝ) ^ (-ε) by
      simp only [ckN, tsum_mul_left]; ring]

/-! ### Binomial-Shift Normal Summability and Depth-1 Counterexample -/

/-- Counterexample showing that unrestricted binomial-shift normal summability fails at depth
$r = 1$ when $n_1 = 1$: for $z = ![1]$ and $K = \{![2]\} \subseteq U_1$, every summand with
$n = ![1]$ has norm $1$. -/
theorem normal_counterexample :
    IsCompact ({![(2 : ℂ)]} : Set (Fin 1 → ℂ)) ∧
      ({![(2 : ℂ)]} : Set (Fin 1 → ℂ)) ⊆ domainU 1 ∧
      ¬ IsNormallySummableOn
        (fun p : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} × ℕ ↦
          fun s : Fin 1 → ℂ ↦
            ((ascPochhammer ℂ (p.2 + 1)).eval (s 0 - 1) / ((p.2 + 1).factorial : ℂ)) *
              mplTerm ![1] (Fin.cons (s 0 + p.2) (Fin.tail s)) p.1.1)
        ({![(2 : ℂ)]} : Set (Fin 1 → ℂ)) := by
  refine ⟨isCompact_singleton, ?_, fun h ↦ ?_⟩
  · intro s hs m
    rw [mem_singleton_iff.mp hs]
    fin_cases m
    simp [show Finset.Iic (0 : Fin 1) = {0} by decide]
  · let n₁ : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
      ⟨![1], fun i ↦ by fin_cases i; exact zero_lt_one,
        fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)⟩
    have hsum := (h.summable (mem_singleton _)).comp_injective
      (i := fun k : ℕ ↦ (n₁, k)) fun _ _ hk ↦ (Prod.mk.inj hk).2
    have heval : ∀ m : ℕ, (ascPochhammer ℂ m).eval (1 : ℂ) = (m.factorial : ℂ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
        push_cast; ring
    have hconst : (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval ((![(2 : ℂ)] 0) - 1) / ((k + 1).factorial : ℂ)) *
          mplTerm ![1] (Fin.cons (![(2 : ℂ)] 0 + k) (Fin.tail ![2])) n₁.1) =
        fun _ : ℕ ↦ (1 : ℂ) := by
      ext k
      have hpoch :
          (ascPochhammer ℂ (k + 1)).eval ((2 : ℂ) - 1) / ((k + 1).factorial : ℂ) = 1 := by
        rw [show (2 : ℂ) - 1 = 1 by ring, heval (k + 1),
          div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      have hterm : mplTerm ![1] (Fin.cons ((2 : ℂ) + k) (Fin.tail ![2])) ![1] = 1 := by
        rw [mplTerm_def, Fin.prod_univ_one]; simp
      simp only [n₁, Matrix.cons_val_zero, hpoch, hterm, mul_one]
    rw [Function.comp_def, hconst] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- For $r \ge 1$, $|z_i| \le 1$, and any compact subset $K \subseteq U_r$, the binomial-shift
family restricted to $n_1 \ge 2$ is normally summable on $K$. -/
theorem isNormallySummableOn_of_isCompact_domainU {r : ℕ} {z : Fin (r + 1) → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) {K : Set (Fin (r + 1) → ℂ)} (hKc : IsCompact K)
    (hKU : K ⊆ domainU (r + 1)) :
    IsNormallySummableOn
      (fun p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} × ℕ ↦
        fun s : Fin (r + 1) → ℂ ↦
          ((ascPochhammer ℂ (p.2 + 1)).eval (s 0 - 1) / ((p.2 + 1).factorial : ℂ)) *
            mplTerm z (Fin.cons (s 0 + p.2) (Fin.tail s)) p.1.1) K := by
  classical
  have hcover : ∀ b ∈ K, ∃ ρ : Fin (r + 1) → ℝ, (∀ i, 0 < ρ i) ∧
      IsNormallySummableOn
        (fun p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} × ℕ ↦
          fun s : Fin (r + 1) → ℂ ↦
            ((ascPochhammer ℂ (p.2 + 1)).eval (s 0 - 1) / ((p.2 + 1).factorial : ℂ)) *
              mplTerm z (Fin.cons (s 0 + p.2) (Fin.tail s)) p.1.1)
        (polydisc b ρ) := by
    intro b hb
    have hb' : Fin.cons (b 0 + (0 : ℕ)) (Fin.tail b) ∈ domainU (r + 1) := by
      simpa [Nat.cast_zero, add_zero, Fin.cons_self_tail] using hKU hb
    obtain ⟨ρ, _, _, hρ, _, _, hN, _⟩ := shifted_normal_on_closedPolydisc hz 0 hb'
    have hnorm := (hN 2 le_rfl).1
    let e : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} × ℕ →
        {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} × {k : ℕ // 0 ≤ k} :=
      fun p ↦ (p.1, ⟨p.2, Nat.zero_le _⟩)
    have he : Function.Injective e := fun p₁ p₂ h ↦ by
      ext1
      · exact (Prod.mk.inj h).1
      · exact Subtype.ext_iff.mp (Prod.mk.inj h).2
    refine ⟨ρ, hρ, isNormallySummableOn_mono
      (fun s hs ↦ mem_closedPolydisc_iff.mpr fun i ↦ ((mem_polydisc_iff.mp hs) i).le)
      (isNormallySummableOn_comp_injective hnorm he)⟩
  choose ρ hρ hnorm_poly using fun (b : K) ↦ hcover b.1 b.2
  have hopen : ∀ b : K, IsOpen (polydisc b.1 (ρ b)) := fun b ↦ isOpen_polydisc _ _
  have hsub : K ⊆ ⋃ b : K, polydisc b.1 (ρ b) := fun b hb ↦
    mem_iUnion.mpr ⟨⟨b, hb⟩, mem_polydisc_iff.mpr fun i ↦ by
      simpa only [dist_self] using hρ ⟨b, hb⟩ i⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun b : K ↦ polydisc b.1 (ρ b)) hopen hsub
  exact isNormallySummableOn_mono ht (isNormallySummableOn_biUnion fun b _ ↦ hnorm_poly b)

/-- For $r \ge 2$ and $|z_i| \le 1$, the full binomial-shift family is normally summable on every
compact subset $K \subseteq U_r$. -/
theorem normal_of_two_le {r : ℕ} {z : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {K : Set (Fin (r + 2) → ℂ)} (hKc : IsCompact K) (hKU : K ⊆ domainU (r + 2)) :
    IsNormallySummableOn
      (fun p : {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} × ℕ ↦
        fun s : Fin (r + 2) → ℂ ↦
          ((ascPochhammer ℂ (p.2 + 1)).eval (s 0 - 1) / ((p.2 + 1).factorial : ℂ)) *
            mplTerm z (Fin.cons (s 0 + p.2) (Fin.tail s)) p.1.1) K := by
  let e : {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} × ℕ →
      {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} × ℕ :=
    fun p ↦ (⟨p.1.1, p.1.2.1, p.1.2.2, by
      have h1 := p.1.2.1 1
      have hlt := p.1.2.2 (show (0 : Fin (r + 2)) < 1 from Fin.mk_lt_mk.mpr zero_lt_one)
      omega⟩, p.2)
  have he : Function.Injective e := fun p₁ p₂ h ↦ by
    ext1
    · have h1 := (Prod.mk.inj h).1; injection h1 with h1; exact Subtype.ext h1
    · exact (Prod.mk.inj h).2
  exact isNormallySummableOn_comp_injective
    (isNormallySummableOn_of_isCompact_domainU hz hKc hKU) he

/-! ### Minimal Shift and Polydisc Tail Normal Summability -/

/-- For every $b \in \mathbb{C}^{r+1}$, there exists $k_0 \in \mathbb{N}$ such that
$(b_0 + k_0, b_1, \ldots, b_r) \in U_{r+1}$. -/
theorem exists_nat_add_mem_domainU {r : ℕ} (b : Fin (r + 1) → ℂ) :
    ∃ k₀ : ℕ, Fin.cons (b 0 + k₀) (Fin.tail b) ∈ domainU (r + 1) := by
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun m : Fin (r + 1) ↦ (m.1 + 1 : ℝ) - ∑ k ∈ Finset.Iic m, (b k).re
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt B
  refine ⟨k₀, mem_domainU_iff.mpr fun m ↦ ?_⟩
  rw [sum_Iic_fin_cons_add, Complex.natCast_re]
  have hm : (m.1 + 1 : ℝ) - ∑ k ∈ Finset.Iic m, (b k).re ≤ B :=
    Finset.le_sup' (f := fun m : Fin (r + 1) ↦ (m.1 + 1 : ℝ) - ∑ k ∈ Finset.Iic m, (b k).re)
      (Finset.mem_univ m)
  linarith

/-- Least $k_0 \in \mathbb{N}$ such that $(b_0 + k_0, b_1, \ldots, b_r) \in U_{r+1}$. -/
noncomputable def minShiftDomainU {r : ℕ} (b : Fin (r + 1) → ℂ) : ℕ := by
  classical
  exact Nat.find (exists_nat_add_mem_domainU b)

/-- The minimal shift `minShiftDomainU b` places $(b_0 + k_0, b_1, \ldots, b_r)$ inside
`domainU (r + 1)`. -/
theorem minShiftDomainU_spec {r : ℕ} (b : Fin (r + 1) → ℂ) :
    Fin.cons (b 0 + minShiftDomainU b) (Fin.tail b) ∈ domainU (r + 1) := by
  classical
  exact Nat.find_spec (exists_nat_add_mem_domainU b)

/-- Minimality of `minShiftDomainU b`. -/
theorem minShiftDomainU_le {r : ℕ} {b : Fin (r + 1) → ℂ} {k : ℕ}
    (hk : Fin.cons (b 0 + k) (Fin.tail b) ∈ domainU (r + 1)) : minShiftDomainU b ≤ k := by
  classical
  exact Nat.find_le hk

/-- Around any $b \in \mathbb{C}^{r+1}$, for $|z_i| \le 1$ and $k_0 = \mathrm{minShiftDomainU}(b)$,
there exist a closed polydisc $\overline{D}$ around $b$, $\epsilon > 0$, and $C \ge 0$ such that
the shifted binomial-shift family for $n_1 \ge N \ge 2$ and $k \ge k_0$ is normally summable on
$\overline{D}$ with sum at most $C N^{-\epsilon}$. -/
theorem tail_normal {r : ℕ} {z : Fin (r + 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (b : Fin (r + 1) → ℂ) :
    ∃ (ρ : Fin (r + 1) → ℝ) (ε C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
        ∀ N : ℕ, 2 ≤ N →
          IsNormallySummableOn
            (fun p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} ×
                {k : ℕ // minShiftDomainU b ≤ k} ↦
              fun s : Fin (r + 1) → ℂ ↦
                ((ascPochhammer ℂ (p.2.1 + 1)).eval (s 0 - 1) / ((p.2.1 + 1).factorial : ℂ)) *
                  mplTerm z (Fin.cons (s 0 + p.2.1) (Fin.tail s)) p.1.1)
            (closedPolydisc b ρ) ∧
          (∑' p : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ N ≤ n 0} ×
              {k : ℕ // minShiftDomainU b ≤ k},
            supNorm
              (fun s : Fin (r + 1) → ℂ ↦
                ((ascPochhammer ℂ (p.2.1 + 1)).eval (s 0 - 1) / ((p.2.1 + 1).factorial : ℂ)) *
                  mplTerm z (Fin.cons (s 0 + p.2.1) (Fin.tail s)) p.1.1)
              (closedPolydisc b ρ)) ≤ C * (N : ℝ) ^ (-ε) := by
  obtain ⟨ρ, ε, C, hρ, hε, hC, hN, _⟩ :=
    shifted_normal_on_closedPolydisc hz (minShiftDomainU b) (minShiftDomainU_spec b)
  exact ⟨ρ, ε, C, hρ, hε, hC, hN⟩

/-- Tail-sum corollary of `tail_normal` for `mplTailSum`: normal summability and $O(N^{-\epsilon})$
sup-norm sum over $k \ge \mathrm{minShiftDomainU}(b)$, uniformly in $M$ and $N \ge 2$. -/
theorem tail_normal_tailSum {r : ℕ} {z : Fin (r + 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (b : Fin (r + 1) → ℂ) :
    ∃ (ρ : Fin (r + 1) → ℝ) (ε C : ℝ),
      (∀ i, 0 < ρ i) ∧ 0 < ε ∧ 0 ≤ C ∧
        ∀ M N : ℕ, 2 ≤ N →
          IsNormallySummableOn
            (fun k : {k : ℕ // minShiftDomainU b ≤ k} ↦
              fun s : Fin (r + 1) → ℂ ↦
                ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                  mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N)
            (closedPolydisc b ρ) ∧
          (∑' k : {k : ℕ // minShiftDomainU b ≤ k},
            supNorm
              (fun s : Fin (r + 1) → ℂ ↦
                ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                  mplTailSum z (Fin.cons (s 0 + k.1) (Fin.tail s)) M N)
              (closedPolydisc b ρ)) ≤ C * (N : ℝ) ^ (-ε) := by
  obtain ⟨ρ, ε, C, hρ, hε, hC, _, hM⟩ :=
    shifted_normal_on_closedPolydisc hz (minShiftDomainU b) (minShiftDomainU_spec b)
  exact ⟨ρ, ε, C, hρ, hε, hC, hM⟩

/-! ### Domain Reductions on `domainUz` and Shifted Tail-Series Bounds -/

private lemma lt_qIndex_iff_forall_subProd_eq_one {n : ℕ} (w : Fin n → ℂ) (m : Fin n) :
    m.1 + 1 < qIndex w ↔ ∀ k ≤ m.1, subProd w 0 k = 1 := by
  refine ⟨fun h k hk ↦ subProd_lt_qIndex w (by omega), fun hall ↦ ?_⟩
  by_contra hnot
  have hqw : qIndex w ≤ m.1 + 1 := Nat.not_lt.mp hnot
  have h1 : 1 ≤ qIndex w := one_le_qIndex w
  exact subProd_qIndex_ne_one (by omega) (hall (qIndex w - 1) (by omega))

private lemma sum_Iic_merge_head {r : ℕ} (a : Fin (r + 2) → ℂ) (c : ℂ) (m : Fin (r + 1)) :
    ∑ k ∈ Finset.Iic m,
        ((Fin.cons (a 0 + a 1 + c) (Fin.tail (Fin.tail a)) : Fin (r + 1) → ℂ) k).re =
      c.re + ∑ k ∈ Finset.Iic m.succ, (a k).re := by
  have hcons : Fin.cons (a 0 + a 1 + c) (Fin.tail (Fin.tail a)) =
      Fin.cons ((Fin.tail a) 0 + (a 0 + c)) (Fin.tail (Fin.tail a)) := by
    congr 1; simp [Fin.tail]; ring
  rw [hcons, sum_Iic_fin_cons_add (Fin.tail a) (a 0 + c) m, sum_Iic_fin_succ]
  simp only [Complex.add_re, Fin.tail]; ring

/-- For any $\mathbf{a} \in U_{r+1}(\mathbf{z})$, $\Re(a_1) + \delta(z_1) > 1$. -/
theorem one_lt_re_add_deltaInd_of_mem_domainUz {r : ℕ} {z a : Fin (r + 1) → ℂ}
    (ha : a ∈ domainUz z) :
    1 < (a 0).re + (deltaInd (z 0) : ℝ) := by
  have h0 := (mem_domainUz_iff.mp ha) 0
  rw [show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp, Finset.sum_singleton] at h0
  by_cases hz0 : z 0 = 1
  · have hq1 : qIndex z ≠ 1 := by simp [qIndex_eq_one_iff (Nat.succ_pos r) z, hz0]
    have hqgt : 1 < qIndex z := by have := one_le_qIndex z; omega
    simp only [Fin.val_zero, zero_add, hqgt, ↓reduceIte, Nat.cast_zero] at h0
    simp only [hz0, deltaInd_one, Nat.cast_zero, add_zero]; linarith
  · simp only [deltaInd_of_ne_one hz0, Nat.cast_one]
    split_ifs at h0 <;> linarith

/-- For any $\mathbf{a} \in U_2(\mathbf{z})$, $\Re(a_1) + \Re(a_2) + \delta(z_1) + \delta(z_2) > 2$.
-/
theorem two_lt_re_sum_two_add_deltaInd {z a : Fin 2 → ℂ} (ha : a ∈ domainUz z) :
    2 < (a 0).re + (a 1).re + (deltaInd (z 0) : ℝ) + (deltaInd (z 1) : ℝ) := by
  have h1 := (mem_domainUz_iff.mp ha) 1
  rw [show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.sum_pair (by decide)] at h1
  simp only [Fin.val_one, Nat.cast_one] at h1
  by_cases hz0 : z 0 = 1
  · by_cases hz1 : z 1 = 1
    · have hq : qIndex z = 3 := (qIndex_eq_succ_iff z).mpr fun i ↦ by fin_cases i <;> assumption
      simp only [hz0, hz1, hq, deltaInd_one, Nat.cast_zero, add_zero, show (1 : ℕ) + 1 < 3 by omega,
        ↓reduceIte] at h1 ⊢
      linarith
    · simp only [hz0, deltaInd_one, Nat.cast_zero, deltaInd_of_ne_one hz1, Nat.cast_one]
      split_ifs at h1 <;> linarith
  · have hnn : (0 : ℝ) ≤ (deltaInd (z 1) : ℝ) := Nat.cast_nonneg _
    simp only [deltaInd_of_ne_one hz0, Nat.cast_one]
    split_ifs at h1 <;> linarith

/-- Shifting the first coordinate by $+1$ maps $U_{r+1}(\mathbf{z})$ into $U_{r+1}$. -/
theorem cons_add_one_mem_domainU_of_mem_domainUz {r : ℕ} {z a : Fin (r + 1) → ℂ}
    (ha : a ∈ domainUz z) :
    Fin.cons (a 0 + 1) (Fin.tail a) ∈ domainU (r + 1) := by
  rw [mem_domainU_iff]; intro m
  rw [sum_Iic_fin_cons_add a 1 m, Complex.one_re]
  have hm := (mem_domainUz_iff.mp ha) m
  split_ifs at hm <;> linarith

private lemma merge_mem_domainU_of_mem_domainUz {r : ℕ} {z a : Fin (r + 2) → ℂ}
    (ha : a ∈ domainUz z) :
    Fin.cons (a 0 + a 1 + (deltaInd (z 0) : ℂ)) (Fin.tail (Fin.tail a)) ∈ domainU (r + 1) := by
  rw [mem_domainU_iff]; intro m
  rw [sum_Iic_merge_head, Complex.natCast_re]
  have hm := (mem_domainUz_iff.mp ha) m.succ
  have hnn : (0 : ℝ) ≤ (deltaInd (z 0) : ℝ) := Nat.cast_nonneg _
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hm
  split_ifs at hm <;> linarith

/-- Merging the first two coordinates maps $U_{r+2}(\mathbf{z})$ into
$U_{r+1}(z_1 z_2, z_3, \ldots, z_{r+2})$ for `\label{prop-Urz}`. -/
theorem merge_prop_Urz_mem_domainUz {r : ℕ} {z a : Fin (r + 2) → ℂ} (ha : a ∈ domainUz z) :
    Fin.cons (a 0 + a 1 + (deltaInd (z 0) : ℂ) - 1) (Fin.tail (Fin.tail a)) ∈
      domainUz (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))) := by
  let zM := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  rw [mem_domainUz_iff]; intro m
  rw [show a 0 + a 1 + (deltaInd (z 0) : ℂ) - 1 = a 0 + a 1 + ((deltaInd (z 0) : ℂ) - 1) by ring,
    sum_Iic_merge_head]
  simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
  have hm := (mem_domainUz_iff.mp ha) m.succ
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hm
  by_cases hz0 : z 0 = 1
  · rw [show deltaInd (z 0) = 0 by simp [hz0], Nat.cast_zero]
    split_ifs with hqm
    · have hallM := (lt_qIndex_iff_forall_subProd_eq_one zM m).mp hqm
      have hqsucc : m.1 + 1 + 1 < qIndex z := by
        refine (lt_qIndex_iff_forall_subProd_eq_one z m.succ).mpr fun l hl ↦ ?_
        rcases l with _ | k
        · simpa [subProd_self z (Nat.succ_pos _)] using hz0
        · have hk := hallM k (by simp only [Fin.val_succ] at hl; omega)
          rwa [subProd_merge_head] at hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hqsucc h] at hm; linarith
    · split_ifs at hm <;> linarith
  · simp only [deltaInd_of_ne_one hz0, Nat.cast_one]
    split_ifs at hm ⊢ <;> linarith

/-- First inductive domain reduction in `\label{cor-lem}`: merging coordinates $1$ and $2$
(in $0$-based indexing) preserves membership in `domainUz`. -/
theorem cor_lem_red1_mem_domainUz {r : ℕ} {z a : Fin (r + 3) → ℂ} (ha : a ∈ domainUz z) :
    (Fin.cons (a 0)
        (Fin.cons (a 1 + a 2 + (deltaInd (z 1) : ℂ) - 1)
          (Fin.tail (Fin.tail (Fin.tail a))) : Fin (r + 1) → ℂ) : Fin (r + 2) → ℂ) ∈
      domainUz
        (Fin.cons (z 0) (Fin.cons (z 1 * z 2)
          (Fin.tail (Fin.tail (Fin.tail z))) : Fin (r + 1) → ℂ) : Fin (r + 2) → ℂ) := by
  let z₁ : Fin (r + 2) → ℂ := Fin.cons (z 0)
    (Fin.cons (z 1 * z 2) (Fin.tail (Fin.tail (Fin.tail z))) : Fin (r + 1) → ℂ)
  let a₁ : Fin (r + 2) → ℂ := Fin.cons (a 0)
    (Fin.cons (a 1 + a 2 + (deltaInd (z 1) : ℂ) - 1)
      (Fin.tail (Fin.tail (Fin.tail a))) : Fin (r + 1) → ℂ)
  have hsub0 : subProd z₁ 0 0 = z 0 := by rw [subProd_self z₁ (Nat.succ_pos _)]; rfl
  have hsub_succ : ∀ k : ℕ, subProd z₁ 0 (k + 1) = subProd z 0 (k + 2) := fun k ↦ by
    rw [subProd_split z₁ (i := 0) (m := 0) (j := k + 1) (by omega) (Nat.zero_le _),
      subProd_split z (i := 0) (m := 0) (j := k + 2) (by omega) (Nat.zero_le _),
      hsub0, subProd_self z (Nat.succ_pos _), ← subProd_tail z₁ 0 k, ← subProd_tail z 0 (k + 1)]
    simp only [z₁, Fin.tail_cons]
    have hmerge := subProd_merge_head (Fin.tail z) k
    simp only [Fin.tail, Fin.succ_zero_eq_one] at hmerge ⊢
    exact congrArg (z 0 * ·) hmerge
  change a₁ ∈ domainUz z₁; rw [mem_domainUz_iff]; intro m
  cases m using Fin.cases with
  | zero =>
    have hq_iff : 1 < qIndex z₁ ↔ 1 < qIndex z := by
      have h := (lt_qIndex_iff_forall_subProd_eq_one z₁ 0).trans
        ((by simp [z₁] : (∀ k ≤ (0 : Fin (r + 2)).1, subProd z₁ 0 k = 1) ↔
          ∀ k ≤ (0 : Fin (r + 3)).1, subProd z 0 k = 1).trans
          (lt_qIndex_iff_forall_subProd_eq_one z 0).symm)
      simpa using h
    have h0 := (mem_domainUz_iff.mp ha) 0
    rw [show Finset.Iic (0 : Fin (r + 3)) = {0} by ext; simp] at h0
    rw [show Finset.Iic (0 : Fin ((r + 1) + 1)) = {0} by ext; simp]
    simpa [a₁, hq_iff] using h0
  | succ j =>
    rw [sum_Iic_fin_succ]
    have htail_sum : ∑ k ∈ Finset.Iic j, (a₁ k.succ).re =
        ((deltaInd (z 1) : ℝ) - 1) + ∑ k ∈ Finset.Iic j.succ, (a k.succ).re := by
      have heq : ∀ k : Fin (r + 1), a₁ k.succ =
          (Fin.cons ((Fin.tail a) 0 + (Fin.tail a) 1 + ((deltaInd (z 1) : ℂ) - 1))
            (Fin.tail (Fin.tail (Fin.tail a))) : Fin (r + 1) → ℂ) k := fun k ↦ by
        cases k using Fin.cases <;> simp [a₁, Fin.tail]; ring
      simp_rw [heq]
      rw [sum_Iic_merge_head (Fin.tail a) ((deltaInd (z 1) : ℂ) - 1) j]; simp [Fin.tail]
    have ha_sum : (a₁ 0).re + ∑ k ∈ Finset.Iic j, (a₁ k.succ).re =
        ((deltaInd (z 1) : ℝ) - 1) + ∑ k ∈ Finset.Iic j.succ.succ, (a k).re := by
      rw [htail_sum, sum_Iic_fin_succ (fun k ↦ (a k).re) j.succ]
      simp only [a₁, Fin.cons_zero]; ring
    rw [ha_sum]
    have hm := (mem_domainUz_iff.mp ha) j.succ.succ
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hm ⊢
    by_cases hz1 : z 1 = 1
    · rw [show deltaInd (z 1) = 0 by simp [hz1], Nat.cast_zero]
      split_ifs with hqj
      · change j.succ.1 + 1 < qIndex z₁ at hqj
        have hall₁ := (lt_qIndex_iff_forall_subProd_eq_one z₁ j.succ).mp hqj
        have hq_z : j.1 + 1 + 1 + 1 < qIndex z := by
          refine (lt_qIndex_iff_forall_subProd_eq_one z j.succ.succ).mpr fun l hl ↦ ?_
          have hz0 : z 0 = 1 := by simpa [z₁] using hall₁ 0 (Nat.zero_le _)
          rcases l with _ | _ | k
          · simpa [subProd_self z (Nat.succ_pos _)] using hz0
          · rw [subProd_succ_right z (Nat.zero_le 1) (by omega), subProd_self z (Nat.succ_pos _)]
            simp [hz0, hz1]
          · have hk := hall₁ (k + 1) (by simp only [Fin.val_succ] at hl ⊢; omega)
            rwa [hsub_succ k] at hk
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_z h] at hm; linarith
      · split_ifs at hm <;> linarith
    · simp only [deltaInd_of_ne_one hz1, Nat.cast_one]
      split_ifs at hm ⊢ <;> linarith

/-- Second inductive domain reduction in `\label{cor-lem}`: merging coordinates $0$ and $1$
with shift $\delta(z_1) + \delta(z_2) - 1 - \delta(z_1 z_2)$ preserves membership in `domainUz`. -/
theorem cor_lem_red2_mem_domainUz {r : ℕ} {z a : Fin (r + 3) → ℂ} (ha : a ∈ domainUz z) :
    Fin.cons
        (a 0 + a 1 + (deltaInd (z 0) : ℂ) + (deltaInd (z 1) : ℂ) - 1 -
          (deltaInd (z 0 * z 1) : ℂ))
        (Fin.tail (Fin.tail a)) ∈
      domainUz (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))) := by
  let z₂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  let c : ℂ := (deltaInd (z 0) : ℂ) + (deltaInd (z 1) : ℂ) - 1 - (deltaInd (z 0 * z 1) : ℂ)
  rw [mem_domainUz_iff]; intro m
  rw [show a 0 + a 1 + (deltaInd (z 0) : ℂ) + (deltaInd (z 1) : ℂ) - 1 -
      (deltaInd (z 0 * z 1) : ℂ) = a 0 + a 1 + c by dsimp [c]; ring,
    sum_Iic_merge_head]
  have hm := (mem_domainUz_iff.mp ha) m.succ
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hm
  by_cases hz01 : z 0 * z 1 = 1
  · by_cases hz0 : z 0 = 1
    · have hz1 : z 1 = 1 := by simpa [hz0] using hz01
      rw [show c.re = -1 by simp [c, hz0, hz1]]
      split_ifs with hqm
      · have hall₂ := (lt_qIndex_iff_forall_subProd_eq_one z₂ m).mp hqm
        have hq_z : m.1 + 1 + 1 < qIndex z := by
          refine (lt_qIndex_iff_forall_subProd_eq_one z m.succ).mpr fun l hl ↦ ?_
          rcases l with _ | k
          · simpa [subProd_self z (Nat.succ_pos _)] using hz0
          · have hk := hall₂ k (by simp only [Fin.val_succ] at hl; omega)
            rwa [subProd_merge_head] at hk
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_z h] at hm; linarith
      · split_ifs at hm <;> linarith
    · have hz1 : z 1 ≠ 1 := fun h1 ↦ hz0 (by simpa [h1] using hz01)
      rw [show c.re = 1 by simp [c, hz01, deltaInd_of_ne_one hz0, deltaInd_of_ne_one hz1]]
      split_ifs at hm ⊢ <;> linarith
  · have hq₂ : qIndex z₂ = 1 := (qIndex_eq_one_iff (Nat.succ_pos _) z₂).mpr hz01
    have hnot_both : ¬(z 0 = 1 ∧ z 1 = 1) := fun ⟨h0, h1⟩ ↦ hz01 (by simp [h0, h1])
    have hc_ge : (-1 : ℝ) ≤ c.re := by
      dsimp [c]; rw [deltaInd_of_ne_one hz01]
      by_cases h0 : z 0 = 1
      · have h1 : z 1 ≠ 1 := fun h1 ↦ hnot_both ⟨h0, h1⟩
        simp [h0, deltaInd_of_ne_one h1]
      · by_cases h1 : z 1 = 1 <;> simp [deltaInd_of_ne_one h0, h1]
    rw [hq₂, ite_eq_right_iff.mpr (by omega)]
    split_ifs at hm <;> linarith

/-- Uniform $O(M^{-\epsilon})$ majorant for the shifted binomial-Pochhammer tail series in
`\label{cor-lem}` around any $\mathbf{a} \in U_{r+2}(\mathbf{z})$. -/
theorem cor_lem_tail_series_bound {r : ℕ} {z a : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (ha : a ∈ domainUz z) :
    ∃ (ρ₀ ε C : ℝ), 0 < ρ₀ ∧ 0 < ε ∧ 0 ≤ C ∧
      (∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
        2 * ε ≤ (s 0).re + (deltaInd (z 0) : ℝ) - 1) ∧
      ∀ M : ℕ, 2 ≤ M → ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
        ∃ d : ℕ → ℝ, (∀ j, 0 ≤ d j) ∧ Summable d ∧ (∑' j, d j) ≤ C * (M : ℝ) ^ (-ε) ∧
          ∀ j : ℕ,
            ‖((ascPochhammer ℂ ((1 - deltaInd (z 1) + j) + 1)).eval
                (s 1 + (deltaInd (z 1) : ℂ) - 1) /
                (((1 - deltaInd (z 1) + j) + 1).factorial : ℂ)) *
              ((z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
                mplTailSum (Fin.tail z)
                  (Fin.cons (s 1 + (deltaInd (z 1) : ℂ) + ((1 - deltaInd (z 1) + j : ℕ) : ℂ))
                    (Fin.tail (Fin.tail s))) M 2)‖ ≤ d j := by
  let δ₀ := deltaInd (z 0); let δ₁ := deltaInd (z 1)
  let b : Fin (r + 1) → ℂ := Fin.cons (a 0 + a 1 + (δ₀ : ℂ)) (Fin.tail (Fin.tail a))
  have hbU : b ∈ domainU (r + 1) := merge_mem_domainU_of_mem_domainUz ha
  let gaps : Fin (r + 1) → ℝ := fun m ↦ (∑ i ∈ Finset.Iic m, (b i).re) - (m.1 + 1 : ℝ)
  let ηU : ℝ := Finset.univ.inf' Finset.univ_nonempty gaps
  have hηU : 0 < ηU := (Finset.lt_inf'_iff _).mpr fun m _ ↦ sub_pos.mpr ((mem_domainU_iff.mp hbU) m)
  have ha0 := one_lt_re_add_deltaInd_of_mem_domainUz ha
  let η₀ : ℝ := (a 0).re + (δ₀ : ℝ) - 1
  have hη₀ : 0 < η₀ := by dsimp [η₀, δ₀]; linarith
  let ρ₀ : ℝ := min (ηU / (4 * (r + 2 : ℝ))) (η₀ / 4)
  let ε : ℝ := min (ηU / 4) (η₀ / 4)
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let σ : Fin (r + 1) → ℝ := fun i ↦
    if i = 0 then (a 0).re + (a 1).re + (δ₀ : ℝ) - 2 * ρ₀ - ε else (a i.succ).re - ρ₀
  have hσU : (fun i ↦ (σ i : ℂ)) ∈ domainU (r + 1) := by
    rw [mem_domainU_iff]; intro m
    have hgap : ηU ≤ gaps m := Finset.inf'_le _ (Finset.mem_univ m)
    have hsplit : σ = fun i : Fin (r + 1) ↦
        ((b i).re - ρ₀) - (if i = 0 then ρ₀ + ε else 0) := by
      ext i; cases i using Fin.cases with
      | zero => simp [σ, b]; ring
      | succ k => simp [σ, b, Fin.tail]
    have hsum : ∑ i ∈ Finset.Iic m, ((σ i : ℂ)).re =
        (∑ i ∈ Finset.Iic m, (b i).re) - ((m.1 + 2 : ℝ) * ρ₀ + ε) := by
      simp only [Complex.ofReal_re, hsplit, Finset.sum_sub_distrib, Finset.sum_const,
        Fin.card_Iic, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_Iic, Fin.zero_le, ↓reduceIte]
      push_cast; ring
    have hm_le : (m.1 + 2 : ℝ) * ρ₀ ≤ ηU / 4 := by
      have hm_r : (m.1 + 2 : ℝ) ≤ (r + 2 : ℝ) := by exact_mod_cast Nat.succ_le_succ m.2
      calc (m.1 + 2 : ℝ) * ρ₀ ≤ (r + 2 : ℝ) * (ηU / (4 * (r + 2 : ℝ))) :=
            mul_le_mul hm_r (min_le_left _ _) hρ₀.le (by positivity)
        _ = ηU / 4 := by field_simp
    have hε_le : ε ≤ ηU / 4 := min_le_left _ _
    rw [hsum]; dsimp only [gaps] at hgap; linarith
  let T := {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  let dn : T → ℝ := fun n ↦ ∏ i : Fin (r + 1), (n.1 i : ℝ) ^ (-σ i)
  have hdn_nonneg : ∀ n, 0 ≤ dn n := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdn_sum : Summable dn := summable_rpow_prod_of_mem_domainU hσU
  let C_U : ℝ := ∑' n : T, dn n
  have hC_U : 0 ≤ C_U := tsum_nonneg hdn_nonneg
  let R : ℝ := ‖a 1‖ + ρ₀ + 1
  let ck : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ (k + 1)).eval (R + 1) / ((k + 1).factorial : ℝ)) * (2 : ℝ) ^ (-(k : ℝ))
  have hck_nonneg : ∀ k, 0 ≤ ck k := fun k ↦
    mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg_and_mono (k + 1) (by positivity) le_rfl).1
      (by positivity)) (Real.rpow_nonneg (by norm_num) _)
  have hck_sum : Summable ck := summable_ascPochhammer_rpow_two R (by positivity)
  let cShift : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (1 - δ₁) * ck (j + (1 - δ₁))
  have hcShift_nonneg : ∀ j, 0 ≤ cShift j := fun _ ↦ mul_nonneg (by positivity) (hck_nonneg _)
  have hcShift_sum : Summable cShift :=
    ((summable_nat_add_iff (1 - δ₁)).mpr hck_sum).mul_left ((2 : ℝ) ^ (1 - δ₁))
  let C_K : ℝ := ∑' j : ℕ, cShift j
  have hs_re_ge : ∀ {s : Fin (r + 2) → ℂ}, s ∈ closedPolydisc a (fun _ ↦ ρ₀) →
      ∀ i : Fin (r + 2), (a i).re - ρ₀ ≤ (s i).re := fun {s} hs i ↦ by
    have hdist := (mem_closedPolydisc_iff.mp hs) i; rw [dist_eq_norm] at hdist
    have habs := (Complex.abs_re_le_norm (a i - s i)).trans
      (by simpa only [norm_sub_rev] using hdist)
    linarith [(abs_le.mp habs).2, show (a i - s i).re = (a i).re - (s i).re by simp]
  have hs0_cond : ∀ s ∈ closedPolydisc a (fun _ ↦ ρ₀),
      2 * ε ≤ (s 0).re + (δ₀ : ℝ) - 1 := fun s hs ↦ by
    have h0 := hs_re_ge hs 0
    have hρ₀_le : ρ₀ ≤ η₀ / 4 := min_le_right _ _; have hε_le : ε ≤ η₀ / 4 := min_le_right _ _
    dsimp [η₀] at hρ₀_le hε_le; linarith
  refine ⟨ρ₀, ε, (2 : ℝ) ^ ε * (C_U * C_K), hρ₀, hε,
    mul_nonneg (by positivity) (mul_nonneg hC_U (tsum_nonneg hcShift_nonneg)), hs0_cond, ?_⟩
  intro M hM s hs
  let d : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * (C_U * cShift j)
  refine ⟨d, fun j ↦ mul_nonneg (by positivity) (mul_nonneg hC_U (hcShift_nonneg j)),
    (hcShift_sum.mul_left C_U).mul_left _,
    (by simp only [d, tsum_mul_left, C_K]; ring_nf; exact le_rfl), fun j ↦ ?_⟩
  have hδ₁_le : δ₁ ≤ 1 := deltaInd_le_one (z 1)
  have hshift_eq : (δ₁ : ℂ) + ((1 - δ₁ + j : ℕ) : ℂ) = 1 + (j : ℂ) := by
    exact_mod_cast (by omega : δ₁ + (1 - δ₁ + j) = 1 + j)
  have hs1_norm : ‖s 1 + (δ₁ : ℂ)‖ ≤ R := by
    have hdist := (mem_closedPolydisc_iff.mp hs) 1; rw [dist_eq_norm] at hdist
    have hδ1 : ‖(δ₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_natCast]; exact_mod_cast hδ₁_le
    have h1 := norm_add_le ((s 1 - a 1) + a 1) (δ₁ : ℂ)
    have h2 := norm_add_le (s 1 - a 1) (a 1)
    rw [show (s 1 - a 1) + a 1 + (δ₁ : ℂ) = s 1 + (δ₁ : ℂ) by ring] at h1
    dsimp [R]; linarith
  have hpoch : ‖(ascPochhammer ℂ ((1 - δ₁ + j) + 1)).eval (s 1 + (δ₁ : ℂ) - 1) /
        (((1 - δ₁ + j) + 1).factorial : ℂ)‖ * (2 : ℝ) ^ (-(j : ℝ)) ≤ cShift j := by
    rw [Nat.add_comm (1 - δ₁) j, norm_div, Complex.norm_natCast]
    have hp := (norm_ascPochhammer_eval_le (s 1 + (δ₁ : ℂ)) (j + (1 - δ₁))).trans
      (ascPochhammer_eval_mono (j + (1 - δ₁) + 1) (y := R + 1) (by positivity) (by linarith))
    have h2pow : (2 : ℝ) ^ (-(j : ℝ)) =
        (2 : ℝ) ^ (1 - δ₁) * (2 : ℝ) ^ (-((j + (1 - δ₁) : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (1 - δ₁), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [h2pow]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity))
      (by positivity)).trans_eq (by dsimp [cShift, ck]; ring)
  have htail_le :
      ‖(z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
        mplTailSum (Fin.tail z)
          (Fin.cons (s 1 + (δ₁ : ℂ) + ((1 - δ₁ + j : ℕ) : ℂ)) (Fin.tail (Fin.tail s))) M 2‖ ≤
        (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * (C_U * (2 : ℝ) ^ (-(j : ℝ))) := by
    rw [show s 1 + (δ₁ : ℂ) + ((1 - δ₁ + j : ℕ) : ℂ) = s 1 + 1 + (j : ℂ) by
      rw [add_assoc, hshift_eq]; ring, mplTailSum_def, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach (mplTailTupleSet (r + 1) M 2)]
    let embM : ↥(mplTailTupleSet (r + 1) M 2) ↪ T :=
      ⟨fun n ↦ ⟨n.1, fun i ↦ ((mem_mplTailTupleSet_iff.mp n.2).1 i).1,
          (mem_mplTailTupleSet_iff.mp n.2).2.1⟩,
        fun _ _ h ↦ by injection h with h; exact Subtype.ext h⟩
    let S : Finset T := (mplTailTupleSet (r + 1) M 2).attach.map embM
    have hterm : ∀ n : ↥(mplTailTupleSet (r + 1) M 2),
        ‖(z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)) *
          mplTerm (Fin.tail z) (Fin.cons (s 1 + 1 + (j : ℂ)) (Fin.tail (Fin.tail s))) n.1‖ ≤
          (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * (dn (embM n) * (2 : ℝ) ^ (-(j : ℝ))) := by
      intro n
      have hmem := mem_mplTailTupleSet_iff.mp n.2
      have hn0_pos : 0 < n.1 0 := (hmem.1 0).1
      have hn0_ge2 : 2 ≤ n.1 0 := hmem.2.2 (Nat.succ_pos _)
      have hn0_le : n.1 0 ≤ M - 1 := by have := (hmem.1 0).2; omega
      have hα_ge : 0 ≤ (s 0).re + (δ₀ : ℝ) - 1 - ε := by linarith [hs0_cond s hs]
      have hpre : ‖z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (δ₀ : ℂ) - 1)‖ ≤
          (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * (n.1 0 : ℝ) ^ (-((s 0).re + (δ₀ : ℝ) - 1 - ε)) := by
        rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
          norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega),
          div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
        have hexp_eq : -((s 0 + (δ₀ : ℂ) - 1).re) = (-ε) + (-((s 0).re + (δ₀ : ℝ) - 1 - ε)) := by
          simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]; ring
        rw [hexp_eq, Real.rpow_add (by exact_mod_cast (by omega : 0 < M - 1))]
        have hhalf : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
          linarith
        have hM_eps : ((M - 1 : ℕ) : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) := by
          have h := Real.rpow_le_rpow_of_nonpos (z := -ε) (by positivity) hhalf (by linarith)
          rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg] at h; linarith
        have hM_n0 := Real.rpow_le_rpow_of_nonpos (y := ((M - 1 : ℕ) : ℝ))
          (z := -((s 0).re + (δ₀ : ℝ) - 1 - ε)) (Nat.cast_pos.mpr hn0_pos)
          (by exact_mod_cast hn0_le) (by linarith)
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hz 0))).trans
          (mul_le_mul hM_eps hM_n0 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
      have hm_term :
          (n.1 0 : ℝ) ^ (-((s 0).re + (δ₀ : ℝ) - 1 - ε)) *
            ‖mplTerm (Fin.tail z)
              (Fin.cons (s 1 + 1 + (j : ℂ)) (Fin.tail (Fin.tail s))) n.1‖ ≤
            dn (embM n) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [mplTerm_def, norm_prod, Fin.prod_univ_succ,
          show dn (embM n) = (n.1 0 : ℝ) ^ (-σ 0) *
            ∏ i : Fin r, (n.1 i.succ : ℝ) ^ (-σ i.succ) from
            Fin.prod_univ_succ (fun i ↦ (n.1 i : ℝ) ^ (-σ i))]
        have hhead :
            (n.1 0 : ℝ) ^ (-((s 0).re + (δ₀ : ℝ) - 1 - ε)) *
              ‖(Fin.tail z) 0 ^ n.1 0 /
                (n.1 0 : ℂ) ^
                  (Fin.cons (s 1 + 1 + (j : ℂ)) (Fin.tail (Fin.tail s)) : Fin (r + 1) → ℂ) 0‖ ≤
              (n.1 0 : ℝ) ^ (-σ 0) * (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [Fin.cons_zero, norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos hn0_pos,
            div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
          have hz1_le : ‖(Fin.tail z) 0‖ ^ n.1 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz 1)
          have hexp_le : -((s 0).re + (δ₀ : ℝ) - 1 - ε) + (-((s 1 + 1 + (j : ℂ)).re)) ≤
              (-σ 0) + (-(j : ℝ)) := by
            simp only [σ, ↓reduceIte, Complex.add_re, Complex.one_re, Complex.natCast_re]
            linarith [hs_re_ge hs 0, hs_re_ge hs 1]
          have hpow := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (Nat.succ_le_of_lt hn0_pos) : (1 : ℝ) ≤ n.1 0) hexp_le
          rw [Real.rpow_add (Nat.cast_pos.mpr hn0_pos),
            Real.rpow_add (Nat.cast_pos.mpr hn0_pos)] at hpow
          have h2le : (n.1 0 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn0_ge2) (by simp)
          exact ((mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hz1_le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hpow).trans
            (mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        have hrest :
            ∏ i : Fin r,
              ‖(Fin.tail z) i.succ ^ n.1 i.succ /
                (n.1 i.succ : ℂ) ^
                  (Fin.cons (s 1 + 1 + (j : ℂ))
                    (Fin.tail (Fin.tail s)) : Fin (r + 1) → ℂ) i.succ‖ ≤
              ∏ i : Fin r, (n.1 i.succ : ℝ) ^ (-σ i.succ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          simp only [Fin.cons_succ, Fin.tail]
          rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (hmem.1 i.succ).1,
            div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
          have hre := hs_re_ge hs i.succ.succ
          have hσi : σ i.succ = (a i.succ.succ).re - ρ₀ := by simp [σ]
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (norm_nonneg _) (hz i.succ.succ))).trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hmem.1 i.succ).1) (by linarith))
        rw [← mul_assoc]
        exact (mul_le_mul hhead hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right hpre (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hm_term (by positivity))
    refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans ?_
    have hsumS : ∑ n ∈ (mplTailTupleSet (r + 1) M 2).attach,
          (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * (dn (embM n) * (2 : ℝ) ^ (-(j : ℝ))) =
        (2 : ℝ) ^ ε * (M : ℝ) ^ (-ε) * ((∑ n ∈ S, dn n) * (2 : ℝ) ^ (-(j : ℝ))) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_map]
    rw [hsumS]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hdn_sum.sum_le_tsum S fun n _ ↦ hdn_nonneg n) (by positivity))
      (by positivity)
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoch hC_U) (by positivity))

/-! ### Normal Convergence and Holomorphicity on `domainU` -/

/-- Around any point of an open set in `Fin r → ℂ`, there exists a strictly positive polyradius
whose closed polydisc is contained in the open set. -/
theorem exists_closedPolydisc_subset_of_isOpen {r : ℕ} {U : Set (Fin r → ℂ)} (hU : IsOpen U)
    {a : Fin r → ℂ} (ha : a ∈ U) :
    ∃ ρ : Fin r → ℝ, (∀ i, 0 < ρ i) ∧ closedPolydisc a ρ ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨fun _ ↦ ε / 2, fun _ ↦ half_pos hε, fun s hs ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact fun i ↦ lt_of_le_of_lt ((mem_closedPolydisc_iff.mp hs) i) (half_lt_self hε)

/-- For any depth `r`, `∀ i, ‖z i‖ ≤ 1`, and any compact subset `K ⊆ domainU r`, the multiple
polylogarithm summand family is normally summable on `K`. -/
theorem isNormallySummableOn_mplTerm_of_isCompact_domainU {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) {K : Set (Fin r → ℂ)} (hKc : IsCompact K) (hKU : K ⊆ domainU r) :
    IsNormallySummableOn
      (fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦ fun s ↦ mplTerm z s n.1) K := by
  classical
  rcases r with _ | r
  · have hfin : Finite {n : Fin 0 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
      Finite.of_injective Subtype.val Subtype.coe_injective
    exact (isNormallySummableOn_of_le (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      Summable.of_finite fun n s _ ↦ by simp [mplTerm_zero]).1
  · have hcover : ∀ b ∈ K, ∃ ρ : Fin (r + 1) → ℝ, (∀ i, 0 < ρ i) ∧
        IsNormallySummableOn
          (fun n : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
            fun s ↦ mplTerm z s n.1) (polydisc b ρ) := by
      intro b hb
      have hb' : Fin.cons (b 0 + (0 : ℕ)) (Fin.tail b) ∈ domainU (r + 1) := by
        simpa [Nat.cast_zero, add_zero, Fin.cons_self_tail] using hKU hb
      obtain ⟨ρ₀, ε, hρ₀, hε, hσU⟩ := shift_polydisc_params b 0 hb'
      let σ : Fin (r + 1) → ℝ := fun i ↦
        if i = 0 then (b 0).re + (0 : ℕ) - ρ₀ - ε else (b i).re - ρ₀
      let dn : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} → ℝ := fun n ↦
        ∏ i : Fin (r + 1), (n.1 i : ℝ) ^ (-σ i)
      refine ⟨fun _ ↦ ρ₀, fun _ ↦ hρ₀,
        (isNormallySummableOn_of_le (c := dn)
          (fun n ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (summable_rpow_prod_of_mem_domainU hσU) fun n s hs ↦ ?_).1⟩
      rw [mplTerm_def, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hdist := ((mem_polydisc_iff.mp hs) i).le
      rw [dist_eq_norm] at hdist
      have habs : |(b i - s i).re| ≤ ‖b i - s i‖ := Complex.abs_re_le_norm _
      rw [norm_sub_rev] at habs
      have hsub : (b i - s i).re = (b i).re - (s i).re := by simp
      have hs_re : σ i ≤ (s i).re := by
        dsimp only [σ]
        split_ifs with hi
        · subst hi
          simp only [Nat.cast_zero, add_zero] at *
          linarith [(abs_le.mp (habs.trans hdist)).2]
        · linarith [(abs_le.mp (habs.trans hdist)).2]
      rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (n.2.1 i),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) (hz i))).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.2.1 i) (by linarith))
    choose ρ hρ hnorm_poly using fun (b : K) ↦ hcover b.1 b.2
    have hopen : ∀ b : K, IsOpen (polydisc b.1 (ρ b)) := fun b ↦ isOpen_polydisc _ _
    have hsub : K ⊆ ⋃ b : K, polydisc b.1 (ρ b) := fun b hb ↦
      mem_iUnion.mpr ⟨⟨b, hb⟩, mem_polydisc_iff.mpr fun i ↦ by
        simpa only [dist_self] using hρ ⟨b, hb⟩ i⟩
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun b : K ↦ polydisc b.1 (ρ b)) hopen hsub
    exact isNormallySummableOn_mono ht (isNormallySummableOn_biUnion fun b _ ↦ hnorm_poly b)

/-- When `∀ i, ‖z i‖ ≤ 1`, `mplSeries z` is complex differentiable on `domainU r`. -/
theorem differentiableOn_mplSeries_domainU {r : ℕ} {z : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    DifferentiableOn ℂ (mplSeries z) (domainU r) := by
  let T := {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  intro a ha
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedPolydisc_subset_of_isOpen (isOpen_domainU r) ha
  have hpoly_sub : polydisc a ρ ⊆ closedPolydisc a ρ := fun s hs ↦
    mem_closedPolydisc_iff.mpr fun i ↦ ((mem_polydisc_iff.mp hs) i).le
  have hnorm := isNormallySummableOn_mplTerm_of_isCompact_domainU hz
    (isCompact_closedPolydisc a ρ) hsub
  have hunif := hnorm.tendstoUniformlyOn_tsum.mono hpoly_sub
  have hdiff_tsum : DifferentiableOn ℂ (fun s ↦ ∑' n : T, mplTerm z s n.1) (polydisc a ρ) :=
    hunif.differentiableOn
      (Filter.Eventually.of_forall fun S ↦
        (Differentiable.fun_sum fun n _ ↦ differentiable_mplTerm z n.2.1).differentiableOn)
      (isOpen_polydisc a ρ)
  have hdiff_mpl : DifferentiableOn ℂ (mplSeries z) (polydisc a ρ) :=
    hdiff_tsum.congr fun s hs ↦ mplSeries_eq_tsum_of_mem_domainU hz (hsub (hpoly_sub hs))
  exact (hdiff_mpl.differentiableAt
    ((isOpen_polydisc a ρ).mem_nhds
      (mem_polydisc_iff.mpr fun i ↦ by simpa only [dist_self] using hρ i))).differentiableWithinAt

/-- When `∀ i, ‖z i‖ ≤ 1`, `mplSeries z` is analytic on `domainU r`. -/
theorem analyticOnNhd_mplSeries_domainU {r : ℕ} {z : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    AnalyticOnNhd ℂ (mplSeries z) (domainU r) :=
  (differentiableOn_mplSeries_domainU hz).analyticOnNhd_of_finiteDimensional (isOpen_domainU r)

/-! ### Classical Depth-1 Polylogarithm Properties -/

private def finOneTupleEquiv : ℕ ≃ {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} where
  toFun m := ⟨![m + 1], fun i ↦ by fin_cases i; exact Nat.succ_pos m,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)⟩
  invFun n := n.1 0 - 1
  left_inv m := Nat.add_sub_cancel m 1
  right_inv n := Subtype.ext (by ext i; fin_cases i; exact Nat.sub_add_cancel (n.2.1 0))

private lemma tendsto_mplPartialSum_tsum_of_summable {r : ℕ} {z s : Fin r → ℂ}
    (hsum : Summable fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
      mplTerm z s n.1) :
    Tendsto (mplPartialSum z s) atTop
      (𝓝 (∑' n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}, mplTerm z s n.1)) := by
  let T := {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  let emb : ∀ N, ↥(mplTupleSet r N) ↪ T := fun N ↦
    ⟨fun n ↦ ⟨n.1, fun i ↦ ((mem_mplTupleSet_iff.mp n.2).1 i).1,
        (mem_mplTupleSet_iff.mp n.2).2⟩,
      fun _ _ h ↦ by injection h with h; exact Subtype.ext h⟩
  let F : ℕ → Finset T := fun N ↦ (mplTupleSet r N).attach.map (emb N)
  have hF : Tendsto F atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro S
    refine ⟨(S.sup fun n ↦ Finset.univ.sup fun i ↦ n.1 i) + 1,
      fun M hM n hn ↦ Finset.mem_map.mpr ?_⟩
    have hn_mem : n.1 ∈ mplTupleSet r M := mem_mplTupleSet_iff.mpr ⟨fun i ↦ ⟨n.2.1 i, by
      have h1 : n.1 i ≤ Finset.univ.sup fun j ↦ n.1 j := Finset.le_sup (Finset.mem_univ i)
      have h2 := Finset.le_sup (f := fun m : T ↦ Finset.univ.sup fun j ↦ m.1 j) hn
      omega⟩, n.2.2⟩
    exact ⟨⟨n.1, hn_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  refine (hsum.hasSum.comp hF).congr fun N ↦ ?_
  dsimp only [Function.comp_def, F]
  rw [Finset.sum_map, mplPartialSum_def, ← Finset.sum_attach (mplTupleSet r N)]
  rfl

/-- In depth `1`, when `‖z 0‖ < 1`, the polylogarithm summand family is normally summable on
every compact subset `K ⊆ ℂ¹`. -/
theorem isNormallySummableOn_mplTerm_finOne_of_norm_lt_one {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1)
    {K : Set (Fin 1 → ℂ)} (hKc : IsCompact K) :
    IsNormallySummableOn
      (fun n : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦ fun s ↦ mplTerm z s n.1) K := by
  obtain ⟨R, hRpos, hR⟩ := hKc.isBounded.exists_pos_norm_le
  let k : ℕ := ⌈R⌉₊
  have hgeo : Summable (fun m : ℕ ↦ (m : ℝ) ^ k * ‖z 0‖ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hinj : Function.Injective
      (fun n : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦ n.1 0) :=
    fun n₁ n₂ h ↦ Subtype.ext (by ext i; fin_cases i; exact h)
  refine (isNormallySummableOn_of_le
    (c := fun n : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
      (n.1 0 : ℝ) ^ k * ‖z 0‖ ^ n.1 0)
    (fun _ ↦ by positivity) (hgeo.comp_injective hinj) fun n s hs ↦ ?_).1
  rw [mplTerm_def, Fin.prod_univ_one, norm_div, norm_pow,
    Complex.norm_natCast_cpow_of_pos (n.2.1 0), div_eq_mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hs0 : ‖s 0‖ ≤ R := (norm_le_pi_norm s 0).trans (hR s hs)
  have hre : -(s 0).re ≤ (k : ℝ) := by
    have habs : |(s 0).re| ≤ ‖s 0‖ := Complex.abs_re_le_norm (s 0)
    have hk : R ≤ (k : ℝ) := Nat.le_ceil R
    linarith [(abs_le.mp habs).1]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.2.1 0) hre).trans_eq
    (Real.rpow_natCast _ k)

/-- In depth `1`, when `‖z 0‖ < 1`, `mplPartialSum z s` converges to `mplSeries z s` at every
`s : Fin 1 → ℂ`. -/
theorem tendsto_mplPartialSum_finOne_of_norm_lt_one {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1)
    (s : Fin 1 → ℂ) :
    Tendsto (mplPartialSum z s) atTop (𝓝 (mplSeries z s)) := by
  have hsum := (isNormallySummableOn_mplTerm_finOne_of_norm_lt_one hz isCompact_singleton).summable
    (mem_singleton s)
  have ht := tendsto_mplPartialSum_tsum_of_summable hsum
  rw [mplSeries_def, ht.limUnder_eq]
  exact ht

/-- In depth `1`, when `‖z 0‖ < 1`, `mplSeries z` is entire on `Fin 1 → ℂ`. -/
theorem differentiable_mplSeries_finOne_of_norm_lt_one {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1) :
    Differentiable ℂ (mplSeries z) := by
  let T := {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  intro a
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  have hpoly_sub : polydisc a ρ ⊆ closedPolydisc a ρ := fun s hs ↦
    mem_closedPolydisc_iff.mpr fun i ↦ ((mem_polydisc_iff.mp hs) i).le
  have hnorm := isNormallySummableOn_mplTerm_finOne_of_norm_lt_one hz
    (isCompact_closedPolydisc a ρ)
  have hunif := hnorm.tendstoUniformlyOn_tsum.mono hpoly_sub
  have hdiff_tsum : DifferentiableOn ℂ (fun s ↦ ∑' n : T, mplTerm z s n.1) (polydisc a ρ) :=
    hunif.differentiableOn
      (Filter.Eventually.of_forall fun S ↦
        (Differentiable.fun_sum fun n _ ↦ differentiable_mplTerm z n.2.1).differentiableOn)
      (isOpen_polydisc a ρ)
  have hdiff_mpl : DifferentiableOn ℂ (mplSeries z) (polydisc a ρ) :=
    hdiff_tsum.congr fun s hs ↦ by
      have ht := tendsto_mplPartialSum_tsum_of_summable (hnorm.summable (hpoly_sub hs))
      rw [mplSeries_def, ht.limUnder_eq]
  exact hdiff_mpl.differentiableAt
    ((isOpen_polydisc a ρ).mem_nhds
      (mem_polydisc_iff.mpr fun _ ↦ by simp [ρ]))

/-- In depth `1`, when `‖z 0‖ < 1`, `mplSeries z` is analytic on `Set.univ`. -/
theorem analyticOnNhd_mplSeries_finOne_of_norm_lt_one {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1) :
    AnalyticOnNhd ℂ (mplSeries z) Set.univ :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (differentiable_mplSeries_finOne_of_norm_lt_one hz).differentiableOn isOpen_univ

/-- At `z = ![1]` and `1 < (s 0).re`, the depth-`1` multiple polylogarithm coincides with the
Riemann zeta function `riemannZeta (s 0)`. -/
theorem mplSeries_finOne_one_eq_riemannZeta {s : Fin 1 → ℂ} (hs : 1 < (s 0).re) :
    mplSeries ![1] s = riemannZeta (s 0) := by
  have hsU : s ∈ domainU 1 := mem_domainU_of_one_lt_re fun i ↦ by fin_cases i; exact hs
  rw [mplSeries_eq_tsum_of_mem_domainU (fun i ↦ by fin_cases i; simp) hsU,
    ← finOneTupleEquiv.tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1; ext m
  change mplTerm ![1] s ![m + 1] = 1 / ((m : ℂ) + 1) ^ s 0
  rw [mplTerm_def, Fin.prod_univ_one]
  simp

/-- Geometric partial-sum identity `∑_{0 < n < N} z₀^n = (z₀ - z₀^N) / (1 - z₀)` for `z₀ ≠ 1`
and `1 ≤ N`. -/
theorem sum_Ioo_pow_eq_of_ne_one {z₀ : ℂ} (hz₀ : z₀ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, z₀ ^ n = (z₀ - z₀ ^ N) / (1 - z₀) := by
  have h1z : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz₀.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero => rw [show Finset.Ioo 0 1 = ∅ by decide]; simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hset : Finset.Ioo 0 (m + 1 + 1) = insert (m + 1) (Finset.Ioo 0 (m + 1)) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih hm1, pow_succ z₀ (m + 1)]
    field_simp [h1z]
    ring

/-- Uniform bound `‖∑_{0 < n < N} z₀^n‖ ≤ 2 / ‖1 - z₀‖` on the unit circle away from `1`. -/
theorem norm_sum_Ioo_pow_le_of_ne_one {z₀ : ℂ} (hz₁ : ‖z₀‖ = 1) (hz₀ : z₀ ≠ 1) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Ioo 0 N, z₀ ^ n‖ ≤ 2 / ‖1 - z₀‖ := by
  rw [sum_Ioo_pow_eq_of_ne_one hz₀ hN, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z₀ - z₀ ^ N‖ ≤ ‖z₀‖ + ‖z₀ ^ N‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz₁, one_pow]; norm_num

/-- In depth `1`, when `‖z 0‖ = 1` and `(s 0).re < 0`, the partial sums `mplPartialSum z s` do
not converge. -/
theorem not_convergent_mplPartialSum_finOne_of_re_lt_zero {z s : Fin 1 → ℂ} (hz : ‖z 0‖ = 1)
    (hs : (s 0).re < 0) :
    ¬ ∃ L : ℂ, Tendsto (mplPartialSum z s) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff : Tendsto (fun N : ℕ ↦ mplPartialSum z s (N + 1) - mplPartialSum z s N)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hnorm : Tendsto (fun N : ℕ ↦ ‖mplPartialSum z s (N + 1) - mplPartialSum z s N‖)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hdiff
  have hlt := ((tendsto_order.1 hnorm).2 1 zero_lt_one).and (eventually_ge_atTop 1)
  obtain ⟨N, hNlt, hN1⟩ := hlt.exists
  have hset : mplTailTupleSet 1 (N + 1) N = {![N]} := by
    ext n; simp only [mem_mplTailTupleSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hb, _, htail⟩ ↦ ?_, by
      rintro rfl
      exact ⟨fun i ↦ by fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega,
        fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide),
        fun _ ↦ le_rfl⟩⟩
    ext i; fin_cases i
    have h0 := hb 0
    have ht : N ≤ n 0 := htail zero_lt_one
    simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega
  have hjump : mplPartialSum z s (N + 1) - mplPartialSum z s N = z 0 ^ N / (N : ℂ) ^ s 0 := by
    rw [mplPartialSum_sub_eq_mplTailSum le_rfl hN1 (Nat.le_succ N), mplTailSum_def, hset,
      Finset.sum_singleton, mplTerm_def, Fin.prod_univ_one]
    simp
  have hge1 : (1 : ℝ) ≤ ‖mplPartialSum z s (N + 1) - mplPartialSum z s N‖ := by
    rw [hjump, norm_div, norm_pow, hz, one_pow,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < N), one_div,
      ← Real.rpow_neg (Nat.cast_nonneg N)]
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  linarith

end Papers.arxiv_2511_00889
