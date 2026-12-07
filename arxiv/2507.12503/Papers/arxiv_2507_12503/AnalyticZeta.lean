module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.WeightedZeta
public import Papers.arxiv_2507_12503.IharaFormula

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Analytic Convergence of the Weighted Ihara Zeta Euler Product and Complex Corollary 2

Analytic convergence over `ℂ` of the weighted Ihara zeta Euler product
$z_X(u; \alpha) = \prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})^{-1}$ inside the disk `‖u‖ * |V| < 1`,
agreement with $\det(I - u B_\alpha)^{-1}$, and the full three-way complex Ihara determinant
formula (Corollary 2) under standard Lean axioms.

## Main declarations

- **Summability & Euler product convergence**: `summable_primTaillessCycleClass_pow`,
  `summable_primTaillessCycleClass_weight_mul_pow`, `tprod_weightedZetaInv_complex_ne_zero`,
  `hasProd_weightedZetaInv_complex`, `hasProd_weightedZeta_complex`.
- **Analytic determinant & Corollary 2 identities**: `tprod_weightedZetaInv_complex_eq_det`,
  `tprod_weightedZeta_complex_mul_det_eq_one`, `tprod_weightedZetaInv_complex_eq_ihara_cleared`,
  `tprod_weightedZetaInv_complex_eq_ihara`, `tprod_weightedZeta_complex_inv_eq_ihara`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 3.1, Corollary 2, lines 407–484).
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix Polynomial PowerSeries.WithPiTopology

/-! ### 1. Absolute Summability and Analytic Euler Product Convergence over `ℂ` -/

section AnalyticConvergence

/-- Absolute summability of `‖u‖ ^ |C|` over primitive tailless cycle classes when
`‖u‖ * |V| < 1`. -/
theorem summable_primTaillessCycleClass_pow {V : Type*} [Fintype V] (G : Digraph V) {u : ℂ}
    (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    Summable fun c : PrimTaillessCycleClass G ↦ ‖u‖ ^ c.1.length := by
  let σ : (Σ k : ℕ, {c : PrimTaillessCycleClass G // c.1.length = k}) ≃
      PrimTaillessCycleClass G :=
    Equiv.sigmaFiberEquiv (fun c : PrimTaillessCycleClass G ↦ c.1.length)
  rw [← σ.summable_iff]
  change Summable fun x : Σ k : ℕ, {c : PrimTaillessCycleClass G // c.1.length = k} ↦
    ‖u‖ ^ x.2.1.1.length
  have hnonneg : ∀ x : Σ k : ℕ, {c : PrimTaillessCycleClass G // c.1.length = k},
      0 ≤ ‖u‖ ^ x.1 := fun x ↦ pow_nonneg (norm_nonneg u) x.1
  have hsum_eq : (fun x : Σ k : ℕ, {c : PrimTaillessCycleClass G // c.1.length = k} ↦
      ‖u‖ ^ x.2.1.1.length) = fun x ↦ ‖u‖ ^ x.1 := by
    ext ⟨k, c, hc⟩; exact congrArg (‖u‖ ^ ·) hc
  rw [hsum_eq, summable_sigma_of_nonneg hnonneg]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have : Finite {c : PrimTaillessCycleClass G // c.1.length = k} :=
      (PrimTaillessCycleClass.finite_length_eq G k).to_subtype
    exact Summable.of_finite
  · have hgeom : Summable fun k : ℕ ↦ (‖u‖ * (Fintype.card V : ℝ)) ^ k :=
      summable_geometric_of_lt_one (mul_nonneg (norm_nonneg u) (Nat.cast_nonneg _)) hu
    refine hgeom.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ pow_nonneg (norm_nonneg u) k)
      fun k ↦ ?_
    have : Finite {c : PrimTaillessCycleClass G // c.1.length = k} :=
      (PrimTaillessCycleClass.finite_length_eq G k).to_subtype
    let _ : Fintype {c : PrimTaillessCycleClass G // c.1.length = k} := Fintype.ofFinite _
    rw [tsum_fintype (L := SummationFilter.unconditional _)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_le : (Fintype.card {c : PrimTaillessCycleClass G // c.1.length = k} : ℝ) ≤
        ((Fintype.card V : ℝ) ^ k) := by
      have hnat := PrimTaillessCycleClass.ncard_length_eq_le G k
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hnat
      exact_mod_cast hnat
    calc (Fintype.card {c : PrimTaillessCycleClass G // c.1.length = k} : ℝ) * ‖u‖ ^ k
        ≤ (Fintype.card V : ℝ) ^ k * ‖u‖ ^ k :=
          mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (norm_nonneg u) k)
      _ = (‖u‖ * (Fintype.card V : ℝ)) ^ k := by rw [mul_comm, mul_pow]

/-- Summability of `-α^{r(C)} u^{|C|}` over primitive tailless cycle classes when `‖α‖ = 1`
and `‖u‖ * |V| < 1`. -/
theorem summable_primTaillessCycleClass_weight_mul_pow {V : Type*} [Fintype V] (G : Digraph V)
    (R : ℕ) {α u : ℂ} (hα : ‖α‖ = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    Summable fun c : PrimTaillessCycleClass G ↦
      -(α ^ (c.1.rotation G R).val * u ^ c.1.length) := by
  refine (summable_primTaillessCycleClass_pow G hu).of_norm_bounded fun c ↦ ?_
  simp [hα]

private lemma norm_u_lt_one_of_primTailless {V : Type*} [Fintype V] {G : Digraph V} {u : ℂ}
    (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) (c : PrimTaillessCycleClass G) : ‖u‖ < 1 := by
  have hne : Nonempty V := ⟨c.1.rep.base⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith [norm_nonneg u]

private lemma factor_ne_zero {V : Type*} [Fintype V] {G : Digraph V} (R : ℕ) {α u : ℂ}
    (hα : ‖α‖ = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) (c : PrimTaillessCycleClass G) :
    1 - α ^ (c.1.rotation G R).val * u ^ c.1.length ≠ 0 := by
  have hu1 : ‖u‖ < 1 := norm_u_lt_one_of_primTailless hu c
  have hnorm : ‖α ^ (c.1.rotation G R).val * u ^ c.1.length‖ < 1 := by
    simp [hα, pow_lt_one₀ (norm_nonneg u) hu1 c.length_pos.ne']
  intro h0
  have heq : α ^ (c.1.rotation G R).val * u ^ c.1.length = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Nonvanishing of the convergent analytic Euler product $\prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})$
for `‖u‖ * |V| < 1`. -/
theorem tprod_weightedZetaInv_complex_ne_zero {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    {α u : ℂ} (hα : ‖α‖ = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    ∏' c : PrimTaillessCycleClass G,
      (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length) ≠ 0 := by
  have hs := Complex.summable_log_one_add_of_summable
    (summable_primTaillessCycleClass_weight_mul_pow G R hα hu)
  have hne : ∀ c : PrimTaillessCycleClass G,
      1 + -(α ^ (c.1.rotation G R).val * u ^ c.1.length) ≠ 0 := fun c ↦ by
    simpa [sub_eq_add_neg] using factor_ne_zero R hα hu c
  have hp := Complex.hasProd_of_hasSum_log hne hs.hasSum
  simp [sub_eq_add_neg, hp.tprod_eq]

/-- Analytic convergence of the reciprocal Euler product
$\prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})$ over `ℂ` when `‖α‖ = 1` and `‖u‖ * |V| < 1`. -/
theorem hasProd_weightedZetaInv_complex {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    {α u : ℂ} (hα : ‖α‖ = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    HasProd (fun c : PrimTaillessCycleClass G ↦ 1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)
      (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)) := by
  have hm := Complex.multipliable_one_add_of_summable
    (summable_primTaillessCycleClass_weight_mul_pow G R hα hu)
  simpa [sub_eq_add_neg] using hm.hasProd

/-- Analytic convergence of the weighted Ihara zeta Euler product
$z_X(u; \alpha) = \prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})^{-1}$ over `ℂ` when `‖α‖ = 1` and
`‖u‖ * |V| < 1`. -/
theorem hasProd_weightedZeta_complex {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    {α u : ℂ} (hα : ‖α‖ = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    HasProd
      (fun c : PrimTaillessCycleClass G ↦ (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)⁻¹)
      (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length))⁻¹ :=
  (hasProd_weightedZetaInv_complex G R hα hu).inv₀
    (tprod_weightedZetaInv_complex_ne_zero G R hα hu)

/-! ### 2. Analytic Equivalence with `det(I - u B_α)` and Complex Corollary 2 -/

private lemma poly_one_sub_pow_expand {ι : Type*} (s : Finset ι) (a : ι → ℂ) (l : ι → ℕ) :
    (∏ c ∈ s, ((1 : ℂ[X]) - Polynomial.C (a c) * Polynomial.X ^ l c)) =
      ∑ t ∈ s.powerset, Polynomial.C ((-1 : ℂ) ^ t.card * ∏ c ∈ t, a c) *
        Polynomial.X ^ (∑ c ∈ t, l c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_iff_ne.mpr fun t ht u hu ↦ by
        rw [Finset.mem_image] at hu; obtain ⟨t', _, rfl⟩ := hu
        exact fun heq ↦ hc (Finset.mem_powerset.mp ht (heq.symm ▸ Finset.mem_insert_self c t')))]
    have hsum_img : (∑ t ∈ s.powerset.image (insert c),
          Polynomial.C ((-1 : ℂ) ^ t.card * ∏ x ∈ t, a x) *
            Polynomial.X ^ (∑ x ∈ t, l x)) =
        (-Polynomial.C (a c) * Polynomial.X ^ l c) *
          ∑ t ∈ s.powerset, Polynomial.C ((-1 : ℂ) ^ t.card * ∏ x ∈ t, a x) *
            Polynomial.X ^ (∑ x ∈ t, l x) := by
      rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have h1 : c ∉ t₁ := fun h ↦ hc (Finset.mem_powerset.mp ht₁ h)
        have h2 : c ∉ t₂ := fun h ↦ hc (Finset.mem_powerset.mp ht₂ h)
        exact (Finset.erase_insert h1).symm.trans ((congrArg (Finset.erase · c) heq).trans
          (Finset.erase_insert h2)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hct : c ∉ t := fun h ↦ hc (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hct, Finset.prod_insert hct, Finset.sum_insert hct,
        pow_succ', pow_add]
      simp only [map_mul, map_neg, map_one]
      ring
    rw [hsum_img, sub_mul, one_mul]
    ring

private lemma invFactor_expand {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ)
    (c : PrimTaillessCycleClass G) :
    (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) =
      PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
  simp only [PrimTaillessCycleClass.coe_posLength, map_sub, map_one, map_mul,
    PowerSeries.expand_C, PowerSeries.expand_X]

/-- Analytic identity $\prod_{[C]} (1 - \alpha^{r(C)} u^{|C|}) = \det(I - u B_\alpha)$ for all
`u : ℂ` inside the convergence disk `‖u‖ * |V| < 1`. -/
theorem tprod_weightedZetaInv_complex_eq_det {V : Type*} [Fintype V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α u : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1)
    (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)) =
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
        u • complexNonBacktrackingMatrix G α).det := by
  classical
  by_cases hu0 : u = 0
  · subst hu0
    have hfac : ∀ c : PrimTaillessCycleClass G,
        (1 - α ^ (c.1.rotation G R).val * (0 : ℂ) ^ c.1.length) = 1 := fun c ↦ by
      simp [zero_pow c.length_pos.ne']
    simp [hfac]
  · by_cases hneV : IsEmpty (PrimTaillessCycleClass G)
    · have hf1 : (fun c : PrimTaillessCycleClass G ↦
          1 - α ^ (c.1.rotation G R).val * u ^ c.1.length) = fun _ ↦ 1 :=
        funext fun c ↦ hneV.elim c
      have htprod : (∏' c : PrimTaillessCycleClass G,
          (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)) = 1 := by
        rw [hf1, tprod_one]
      have hf1s : (fun c : PrimTaillessCycleClass G ↦
          1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) =
          fun _ ↦ 1 :=
        funext fun c ↦ hneV.elim c
      have hseries : weightedZetaInvSeries G R α = 1 := by
        rw [weightedZetaInvSeries_def, hf1s, tprod_one]
      have hdet_ser := (weightedZetaInvSeries_eq_det G R hα hR).symm.trans hseries
      let D_poly : ℂ[X] :=
        ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det
      have hpoly_eq : (D_poly : PowerSeries ℂ) = 1 := by
        rw [← hdet_ser, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
        congr 1; ext e f
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
        split_ifs <;> simp
      have hD1 : D_poly = 1 := Polynomial.coe_eq_one_iff.mp hpoly_eq
      have hev : (Polynomial.evalRingHom u) D_poly = 1 := by rw [hD1, map_one]
      have hev_det : (Polynomial.evalRingHom u) D_poly =
          ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
            u • complexNonBacktrackingMatrix G α).det := by
        rw [RingHom.map_det]; congr 1; ext e f
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      rw [htprod, ← hev_det, hev]
    · rw [not_isEmpty_iff] at hneV
      obtain ⟨c₀⟩ := hneV
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        have : Nonempty V := ⟨c₀.1.rep.base⟩
        exact_mod_cast Fintype.card_pos
      let M : ℝ := (Fintype.card V : ℝ)
      let r₁ : ℝ := (‖u‖ + M⁻¹) / 2
      have hu_lt_r₁ : ‖u‖ < r₁ := by
        have huM : ‖u‖ < M⁻¹ := by
          rw [inv_eq_one_div, lt_div_iff₀ hVpos]; exact hu
        dsimp only [r₁]; linarith
      have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg u) hu_lt_r₁
      have hr₁_M : r₁ * M < 1 := by
        have hM1 : M⁻¹ * M = 1 := inv_mul_cancel₀ hVpos.ne'
        have huM : ‖u‖ * M < 1 := hu
        dsimp only [r₁]
        nlinarith
      let θ : ℝ := ‖u‖ / r₁
      have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg u) hr₁_pos.le
      have hθ1 : θ < 1 := (div_lt_one hr₁_pos).mpr hu_lt_r₁
      let u₁ : ℂ := (r₁ : ℂ)
      have hu₁ : ‖u₁‖ * (Fintype.card V : ℝ) < 1 := by
        simpa [u₁, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] using hr₁_M
      have hsum_r₁ := summable_primTaillessCycleClass_pow G hu₁
      have hsum_r₁' : Summable fun c : PrimTaillessCycleClass G ↦ r₁ ^ c.1.length := by
        simpa [u₁, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] using hsum_r₁
      let S : ℝ := Real.exp (∑' c : PrimTaillessCycleClass G, r₁ ^ c.1.length)
      let s : ℕ → Finset (PrimTaillessCycleClass G) := fun n ↦
        (PrimTaillessCycleClass.finite_length_le G n).toFinset
      let f : PrimTaillessCycleClass G → ℂ := fun c ↦
        1 - α ^ (c.1.rotation G R).val * u ^ c.1.length
      have hlim_prod : Filter.Tendsto (fun n : ℕ ↦ ∏ c ∈ s n, f c) Filter.atTop
          (nhds (∏' c : PrimTaillessCycleClass G, f c)) := by
        refine (hasProd_weightedZetaInv_complex G R hα hu).comp ?_
        change Filter.Tendsto s Filter.atTop Filter.atTop
        rw [Filter.tendsto_atTop_atTop]
        intro t
        refine ⟨t.sup (fun c ↦ c.1.length), fun n hn c hc ↦ ?_⟩
        exact (PrimTaillessCycleClass.finite_length_le G n).mem_toFinset.mpr
          ((Finset.le_sup hc).trans hn)
      let D_poly : ℂ[X] :=
        ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det
      have hev_det : D_poly.eval u =
          ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
            u • complexNonBacktrackingMatrix G α).det := by
        change (Polynomial.evalRingHom u) D_poly = _
        rw [RingHom.map_det]; congr 1; ext e f
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      have hP_series : ∀ n : ℕ, ∀ k ≤ n,
          (∏ c ∈ s n, ((1 : ℂ[X]) -
            Polynomial.C (α ^ (c.1.rotation G R).val) * Polynomial.X ^ c.1.length)).coeff k =
          D_poly.coeff k := by
        intro n k hk
        let P_n : ℂ[X] := ∏ c ∈ s n, ((1 : ℂ[X]) -
          Polynomial.C (α ^ (c.1.rotation G R).val) * Polynomial.X ^ c.1.length)
        have hLHS : P_n.coeff k = PowerSeries.coeff k (weightedZetaInvSeries G R α) := by
          have h1 : (P_n : PowerSeries ℂ) = ∏ c ∈ s n,
              PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
                (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
            dsimp only [P_n]
            rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
            refine Finset.prod_congr rfl fun c _ ↦ ?_
            have hX : ((Polynomial.X ^ c.1.length : ℂ[X]) : PowerSeries ℂ) =
                PowerSeries.X ^ c.1.length := by
              rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow,
                Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
            conv_lhs =>
              rw [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
                Polynomial.coe_C, Polynomial.coeToPowerSeries.ringHom_apply, hX]
            exact invFactor_expand G R α c
          rw [← Polynomial.coeff_coe, h1, weightedZetaInvSeries_def]
          have h2 : (∏' c : PrimTaillessCycleClass G,
              (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)) =
              ∏' c : PrimTaillessCycleClass G,
                PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
                  (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
            congr 1; funext c; exact invFactor_expand G R α c
          rw [h2, PowerSeries.coeff_tprod_expand (m := PrimTaillessCycleClass.posLength)
            (fun l ↦ by
              simpa [PrimTaillessCycleClass.coe_posLength] using
                PrimTaillessCycleClass.finite_length_le G l)
            (fun _ ↦ by simp)
            fun c hc ↦ (PrimTaillessCycleClass.finite_length_le G n).mem_toFinset.mpr
              (le_trans (by simpa [PrimTaillessCycleClass.coe_posLength] using hc) hk)]
        have hRHS : D_poly.coeff k = PowerSeries.coeff k (weightedZetaInvSeries G R α) := by
          rw [weightedZetaInvSeries_eq_det G R hα hR, ← Polynomial.coeff_coe,
            ← Polynomial.coeToPowerSeries.ringHom_apply]
          congr 2
          rw [RingHom.map_det]; congr 1; ext e f
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
            Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
          split_ifs <;> simp
        exact hLHS.trans hRHS.symm
      have hbound : ∀ n ≥ D_poly.natDegree,
          ‖(∏ c ∈ s n, f c) - D_poly.eval u‖ ≤ θ ^ n * S := by
        intro n hn
        let P_n : ℂ[X] := ∏ c ∈ s n, ((1 : ℂ[X]) -
          Polynomial.C (α ^ (c.1.rotation G R).val) * Polynomial.X ^ c.1.length)
        have hP_eval : P_n.eval u = ∏ c ∈ s n, f c := by
          simp [P_n, f, Polynomial.eval_prod]
        rw [← hP_eval]
        let N : ℕ := max n P_n.natDegree
        have hN_n : n ≤ N := le_max_left n P_n.natDegree
        have hN_P : P_n.natDegree ≤ N := le_max_right n P_n.natDegree
        have hN_D : D_poly.natDegree ≤ N := hn.trans hN_n
        have hP_sum : P_n.eval u = ∑ k ∈ Finset.range (N + 1), P_n.coeff k * u ^ k := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN_P)]
        have hD_sum : D_poly.eval u = ∑ k ∈ Finset.range (N + 1), D_poly.coeff k * u ^ k := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN_D)]
        have hdiff_eval : P_n.eval u - D_poly.eval u =
            ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1), P_n.coeff k * u ^ k := by
          rw [hP_sum, hD_sum, ← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_succ hN_n)),
            ← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_succ hN_n))]
          have hlow : ∑ k ∈ Finset.range (n + 1), P_n.coeff k * u ^ k =
              ∑ k ∈ Finset.range (n + 1), D_poly.coeff k * u ^ k :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [hP_series n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
          have hhi : ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1), D_poly.coeff k * u ^ k =
              0 := Finset.sum_eq_zero fun k hk ↦ by
            have hgt : n < k := by
              have hmem := Finset.mem_sdiff.mp hk
              simp only [Finset.mem_range] at hmem
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hn hgt), zero_mul]
          rw [hlow, hhi, zero_add, add_sub_cancel_right]
        have hP_exp : P_n = ∑ t ∈ (s n).powerset,
            Polynomial.C ((-1 : ℂ) ^ t.card * ∏ c ∈ t, α ^ (c.1.rotation G R).val) *
              Polynomial.X ^ (∑ c ∈ t, c.1.length) :=
          poly_one_sub_pow_expand (s n) (fun c ↦ α ^ (c.1.rotation G R).val) (fun c ↦ c.1.length)
        have hcoeff_bd : ∀ k : ℕ, ‖P_n.coeff k‖ ≤
            ((s n).powerset.filter fun t ↦ ∑ c ∈ t, c.1.length = k).card := by
          intro k
          rw [hP_exp, ← Polynomial.lcoeff_apply, map_sum]
          simp_rw [Polynomial.lcoeff_apply]
          calc ‖∑ t ∈ (s n).powerset,
                (Polynomial.C ((-1 : ℂ) ^ t.card * ∏ c ∈ t, α ^ (c.1.rotation G R).val) *
                  Polynomial.X ^ (∑ c ∈ t, c.1.length)).coeff k‖
              ≤ ∑ t ∈ (s n).powerset,
                  ‖(Polynomial.C ((-1 : ℂ) ^ t.card * ∏ c ∈ t, α ^ (c.1.rotation G R).val) *
                    Polynomial.X ^ (∑ c ∈ t, c.1.length)).coeff k‖ := norm_sum_le _ _
            _ = ∑ t ∈ (s n).powerset,
                  if ∑ c ∈ t, c.1.length = k then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Polynomial.coeff_C_mul_X_pow]
                by_cases hsum : ∑ c ∈ t, c.1.length = k
                · simp [hsum.symm, hα]
                · simp [hsum, ne_comm.mp hsum]
            _ = ((s n).powerset.filter fun t ↦ ∑ c ∈ t, c.1.length = k).card := by
                simp only [Finset.sum_boole]
        calc ‖P_n.eval u - D_poly.eval u‖
            = ‖∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1), P_n.coeff k * u ^ k‖ := by
              rw [hdiff_eval]
          _ ≤ ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1), ‖P_n.coeff k‖ * ‖u‖ ^ k := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [norm_mul, norm_pow]
          _ ≤ ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1),
                ∑ _t ∈ (s n).powerset.filter (fun t ↦ ∑ c ∈ t, c.1.length = k),
                  ‖u‖ ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg (norm_nonneg u) k)
          _ = ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1),
                ∑ t ∈ (s n).powerset.filter (fun t ↦ ∑ c ∈ t, c.1.length = k),
                  ‖u‖ ^ (∑ c ∈ t, c.1.length) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
              rw [(Finset.mem_filter.mp ht).2]
          _ ≤ ∑ t ∈ (s n).powerset.filter (fun t ↦ n < ∑ c ∈ t, c.1.length),
                ‖u‖ ^ (∑ c ∈ t, c.1.length) := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
                  (fun _ _ _ ↦ pow_nonneg (norm_nonneg u) _)
                rw [Finset.mem_biUnion] at ht
                obtain ⟨k, hk, ht'⟩ := ht
                rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
                rw [Finset.mem_filter] at ht' ⊢
                exact ⟨ht'.1, by omega⟩
              · intro k₁ _ k₂ _ hne
                exact Finset.disjoint_left.mpr fun t h₁ h₂ ↦ hne
                  ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
          _ ≤ ∑ t ∈ (s n).powerset.filter (fun t ↦ n < ∑ c ∈ t, c.1.length),
                θ ^ n * ∏ c ∈ t, r₁ ^ c.1.length := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have hgt : n < ∑ c ∈ t, c.1.length := (Finset.mem_filter.mp ht).2
              have hu_eq : ‖u‖ = θ * r₁ := (div_mul_cancel₀ ‖u‖ hr₁_pos.ne').symm
              rw [hu_eq, mul_pow, Finset.prod_pow_eq_pow_sum]
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₁_pos.le _)
              exact pow_le_pow_of_le_one hθ0 hθ1.le hgt.le
          _ ≤ ∑ t ∈ (s n).powerset, θ ^ n * ∏ c ∈ t, r₁ ^ c.1.length := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ mul_nonneg (pow_nonneg hθ0 n)
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr₁_pos.le _)
          _ = θ ^ n * ∑ t ∈ (s n).powerset, ∏ c ∈ t, r₁ ^ c.1.length := by
              rw [Finset.mul_sum]
          _ = θ ^ n * ∏ c ∈ s n, (1 + r₁ ^ c.1.length) := by
              rw [Finset.prod_one_add]
          _ ≤ θ ^ n * ∏ c ∈ s n, Real.exp (r₁ ^ c.1.length) := by
              refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                fun c _ ↦ ?_) (pow_nonneg hθ0 n)
              linarith [Real.add_one_le_exp (r₁ ^ c.1.length)]
          _ = θ ^ n * Real.exp (∑ c ∈ s n, r₁ ^ c.1.length) := by
              rw [Real.exp_sum]
          _ ≤ θ ^ n * S := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (hsum_r₁'.sum_le_tsum (s n) fun _ _ ↦ pow_nonneg hr₁_pos.le _))
                (pow_nonneg hθ0 n)
      have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ θ ^ n * S) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const S)
      have hlim_det : Filter.Tendsto (fun n : ℕ ↦ ∏ c ∈ s n, f c) Filter.atTop
          (nhds (D_poly.eval u)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_rhs
        filter_upwards [Filter.eventually_ge_atTop D_poly.natDegree] with n hn
        exact hbound n hn
      rw [← hev_det]
      exact tendsto_nhds_unique hlim_prod hlim_det

/-- Analytic zeta-determinant inverse identity
$z_X(u; \alpha) \cdot \det(I - u B_\alpha) = 1$ for `‖u‖ * |V| < 1`. -/
theorem tprod_weightedZeta_complex_mul_det_eq_one {V : Type*} [Fintype V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α u : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1)
    (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)⁻¹) *
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
        u • complexNonBacktrackingMatrix G α).det = 1 := by
  rw [(hasProd_weightedZeta_complex G R hα hu).tprod_eq,
    tprod_weightedZetaInv_complex_eq_det G R hα hR hu]
  refine inv_mul_cancel₀ ?_
  rw [← tprod_weightedZetaInv_complex_eq_det G R hα hR hu]
  exact tprod_weightedZetaInv_complex_ne_zero G R hα hu

/-- Cleared three-way complex Corollary 2 identity for `‖u‖ * |V| < 1`:
$(1 - u^2)^n \prod_{[C]} (1 - \alpha^{r(C)} u^{|C|}) = (1 - u^2)^m \det(I - u A_\alpha +
u^2 (D - I))$. -/
theorem tprod_weightedZetaInv_complex_eq_ihara_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsLoopless) (R : ℕ) [NeZero R]
    {α u : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1) :
    (1 - u ^ 2) ^ Fintype.card V *
        (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)) =
      (1 - u ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  classical
  let _ : Fintype G.toSimpleGraphInclusive.Dart := Fintype.ofFinite _
  rw [tprod_weightedZetaInv_complex_eq_det G R hα hR hu]
  exact ihara_eval_cleared G hG hα u

/-- Full three-way complex Corollary 2 identity for `‖u‖ * |V| < 1` and `u ^ 2 ≠ 1`:
$\prod_{[C]} (1 - \alpha^{r(C)} u^{|C|}) = (1 - u^2)^{m - n} \det(I - u A_\alpha +
u^2 (D - I))$. -/
theorem tprod_weightedZetaInv_complex_eq_ihara {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsLoopless) (R : ℕ) [NeZero R]
    {α u : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1)
    (hu2 : u ^ 2 ≠ 1) :
    (∏' c : PrimTaillessCycleClass G, (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)) =
      (1 - u ^ 2) ^ ((G.toSimpleGraphInclusive.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  classical
  let _ : Fintype G.toSimpleGraphInclusive.Dart := Fintype.ofFinite _
  rw [tprod_weightedZetaInv_complex_eq_det G R hα hR hu]
  exact ihara_eval G hG hα hu2

/-- Reciprocal weighted Ihara zeta formula $z_X(u; \alpha)^{-1} = (1 - u^2)^{m - n}
\det(I - u A_\alpha + u^2 (D - I))$ for `‖u‖ * |V| < 1` and `u ^ 2 ≠ 1`. -/
theorem tprod_weightedZeta_complex_inv_eq_ihara {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsLoopless) (R : ℕ) [NeZero R]
    {α u : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (hu : ‖u‖ * (Fintype.card V : ℝ) < 1)
    (hu2 : u ^ 2 ≠ 1) :
    (∏' c : PrimTaillessCycleClass G,
        (1 - α ^ (c.1.rotation G R).val * u ^ c.1.length)⁻¹)⁻¹ =
      (1 - u ^ 2) ^ ((G.toSimpleGraphInclusive.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  rw [(hasProd_weightedZeta_complex G R hα hu).tprod_eq, inv_inv]
  exact tprod_weightedZetaInv_complex_eq_ihara G hG R hα hR hu hu2

end AnalyticConvergence

end Papers.arxiv_2507_12503
