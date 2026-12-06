module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_04366.Defs

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational Inner Functions on the Bidisc, Level Zero Sets, and Knese Symbols

Proves the analytic and algebraic properties of bivariate reflection polynomials and rational
inner functions on `Complex.bidisc` studied in `arXiv:2509.04366`: unimodularity on the
distinguished boundary, Rudin's reflection inequality and maximum-modulus dichotomy on the open
bidisc, the counterexample and repaired statement for level-set zero loci, automatic
non-constancy under finite or singleton torus zero loci via Hurwitz's theorem, boundary-distance
bounds, and the algebraic properties of the Knese and twisted-Knese symbols.

## Main declarations

* `Papers.arxiv_2509_04366.evalPair_reflectPoly_eq_zero_iff`,
  `Papers.arxiv_2509_04366.norm_rifFun_of_mem_distinguishedBoundary`,
  `Papers.arxiv_2509_04366.differentiableOn_rifFun`:
  torus zero equivalence, unimodularity on $\mathbb{T}^2$, and holomorphicity on $\mathbb{D}^2$.
* `Papers.arxiv_2509_04366.norm_reflectPoly_le_of_isStableOnBidisc`,
  `Papers.arxiv_2509_04366.norm_rifFun_le_one`,
  `Papers.arxiv_2509_04366.mapsTo_rifFun_ball_or_exists_unimodular_const`,
  `Papers.arxiv_2509_04366.mapsTo_rifFun_ball_iff_forall_levelPoly_ne_zero`:
  Rudin's inequality $|\widetilde{p}| \le |p|$ and the maximum-modulus dichotomy on $\mathbb{D}^2$.
* `Papers.arxiv_2509_04366.counterexamplePoly`,
  `Papers.arxiv_2509_04366.not_lemma_zeroset_without_nonconst`,
  `Papers.arxiv_2509_04366.lemma_zeroset`:
  counterexample $p(z_1, z_2) = 1 - z_1 z_2$ to the literal level-set lemma when $\widetilde{p}/p$
  is constant, together with the repaired level-set theorem.
* `Papers.arxiv_2509_04366.zeroSet_inter_closure_bidisc_subset_distinguishedBoundary_of_finite`,
  `Papers.arxiv_2509_04366.mapsTo_rifFun_ball_of_finite_torusZeros`,
  `Papers.arxiv_2509_04366.mapsTo_rifFun_ball_of_unique_torusZero`,
  `Papers.arxiv_2509_04366.pos_bidegree_of_unique_torusZero`:
  Hurwitz boundary structure and automatic image inclusion $\phi(\mathbb{D}^2) \subset \mathbb{D}$
  for stable polynomials with finitely many (or a unique) $\mathbb{T}^2$-zeros.
* `Papers.arxiv_2509_04366.remark_infDist_ge_min`,
  `Papers.arxiv_2509_04366.one_sub_norm_bounds`,
  `Papers.arxiv_2509_04366.infDist_ge_half_boundaryProd`:
  lower bounds on $\mathrm{dist}(z, Z)$ in terms of $1 - |z_j|$ and $1 - |z_j|^2$.
* `Papers.arxiv_2509_04366.knese_sum_of_squares`,
  `Papers.arxiv_2509_04366.isStableOnBidisc_knesePoly`,
  `Papers.arxiv_2509_04366.unique_torusZero_knesePoly`,
  `Papers.arxiv_2509_04366.isStableOnBidisc_twistedKnesePoly`,
  `Papers.arxiv_2509_04366.unique_torusZero_twistedKnesePoly`:
  bidegree, reflection formulas, sum-of-squares identity, stability, and unique $\mathbb{T}^2$-zero
  for the Knese and twisted-Knese denominators.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Section 1 (`Introduction`, lines 35–39): torus reflection properties, Rudin's inequality, and
    the Knese rational inner function.
  - Section 2 (`Statement and proof of the main result`, Lemma 2.2 at lines 53–59,
    Remark 2.3 at lines 60–62, Theorem 2.5 at lines 72–82): level-set zero loci,
    non-constancy for finite/singleton torus zero loci, and boundary-distance bounds.
  - Section 3 (`Comments`, lines 104–108): sum-of-squares identity for $2 - z_1 - z_2$ and the
    twisted-Knese family $p_{A, B}(z_1, z_2) = 2 - A z_1 - B z_2$.

## Formalization Notes

* Lemma 2.2 (`main.tex` lines 53–55) states that for every polynomial $p$
  stable on $\mathbb{D}^2$ vanishing at some $\tau \in \mathbb{T}^2$ and every
  $\zeta \in \mathbb{T}$, $\mathcal{Z}(\widetilde{p} - \zeta p) \cap \mathbb{D}^2 = \varnothing$.
  Without excluding unimodular-constant quotients $\widetilde{p}/p \equiv \zeta_0$, the bidegree
  $(1, 1)$ polynomial $p(z_1, z_2) = 1 - z_1 z_2$ (`counterexamplePoly`) is stable on
  $\mathbb{D}^2$ and vanishes at $(1, 1) \in \mathbb{T}^2$, yet $\widetilde{p} = -p$ so
  $P_{-1} = 0$ vanishes on all of $\mathbb{D}^2$ (`not_lemma_zeroset_without_nonconst`). Adding
  $\phi(\mathbb{D}^2) \subset \mathbb{D}$ restores the full claim (`lemma_zeroset`), and under
  Theorem 2.5's hypothesis that $p$ has finitely many (in particular, one) zeros on $\mathbb{T}^2$,
  $\phi(\mathbb{D}^2) \subset \mathbb{D}$ holds automatically
  (`mapsTo_rifFun_ball_of_finite_torusZeros`, `mapsTo_rifFun_ball_of_unique_torusZero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter Metric MvPolynomial Set Topology

/-! ### Torus and Reflection Properties -/

/-- On the distinguished boundary $\mathbb{T}^2$, $\widetilde{p}(\zeta) = 0$ if and only if
$p(\zeta) = 0$. -/
theorem evalPair_reflectPoly_eq_zero_iff {p : MvPolynomial (Fin 2) ℂ} {ζ : ℂ × ℂ}
    (hζ : ζ ∈ Complex.distinguishedBoundary) :
    evalPair (reflectPoly p) ζ = 0 ↔ evalPair p ζ = 0 := by
  rw [← norm_eq_zero, norm_evalPair_reflectPoly_of_mem_distinguishedBoundary p hζ, norm_eq_zero]

/-- At any nonsingular point $\zeta \in \mathbb{T}^2$ where $p(\zeta) \ne 0$, the rational inner
function $\widetilde{p}/p$ is unimodular. -/
theorem norm_rifFun_of_mem_distinguishedBoundary {p : MvPolynomial (Fin 2) ℂ} {ζ : ℂ × ℂ}
    (hζ : ζ ∈ Complex.distinguishedBoundary) (hp : evalPair p ζ ≠ 0) :
    ‖rifFun p ζ‖ = 1 := by
  rw [rifFun_def, norm_div, norm_evalPair_reflectPoly_of_mem_distinguishedBoundary p hζ,
    div_self (norm_ne_zero_iff.mpr hp)]

/-- If `p` is stable on `Complex.bidisc`, then `rifFun p` is complex-differentiable on
`Complex.bidisc`. -/
theorem differentiableOn_rifFun {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p) :
    DifferentiableOn ℂ (rifFun p) Complex.bidisc := by
  have hfun : rifFun p = fun z ↦ evalPair (reflectPoly p) z * (evalPair p z)⁻¹ := by
    ext z; simp [rifFun_def, div_eq_mul_inv]
  rw [hfun]
  refine (differentiable_evalPair (reflectPoly p)).differentiableOn.mul ?_
  intro z hz
  exact ((differentiable_evalPair p).differentiableAt.differentiableWithinAt).inv
    ((isStableOnBidisc_def p).mp hp z hz)

/-! ### Rudin's Inequality and Maximum Modulus Dichotomy on the Bidisc -/

private def radSeq (k : ℕ) : ℝ :=
  1 - ((k : ℝ) + 2)⁻¹

private theorem radSeq_pos (k : ℕ) : 0 < radSeq k := by
  have h1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [ k.cast_nonneg (α := ℝ) ]
  have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith [show radSeq k = 1 - ((k : ℝ) + 2)⁻¹ from rfl]

private theorem radSeq_lt_one (k : ℕ) : radSeq k < 1 := by
  have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
  linarith [show radSeq k = 1 - ((k : ℝ) + 2)⁻¹ from rfl]

private theorem tendsto_radSeq : Tendsto radSeq atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  exact hsub

/-- Rudin's reflection inequality: for every polynomial `p` stable on `Complex.bidisc` and every
`z ∈ Complex.bidisc`, `‖evalPair (reflectPoly p) z‖ ≤ ‖evalPair p z‖`. -/
theorem norm_reflectPoly_le_of_isStableOnBidisc {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    ‖evalPair (reflectPoly p) z‖ ≤ ‖evalPair p z‖ := by
  rw [Complex.mem_bidisc_iff] at hz
  have hz' : ∀ i : Fin 2, ‖(![z.1, z.2] : Fin 2 → ℂ) i‖ ≤ 1 :=
    Fin.forall_fin_two.mpr ⟨hz.1.le, hz.2.le⟩
  simpa only [evalPair_def] using hp.norm_eval_reflection_le hz'

/-- If `p` is stable on `Complex.bidisc`, then `‖rifFun p z‖ ≤ 1` for all `z ∈ Complex.bidisc`. -/
theorem norm_rifFun_le_one {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p) {z : ℂ × ℂ}
    (hz : z ∈ Complex.bidisc) :
    ‖rifFun p z‖ ≤ 1 := by
  have hpz : evalPair p z ≠ 0 := isStableOnBidisc_def p |>.mp hp z hz
  rw [rifFun_def, norm_div, div_le_one (norm_pos_iff.mpr hpz)]
  exact norm_reflectPoly_le_of_isStableOnBidisc hp hz

/-- Maximum-modulus dichotomy on `Complex.bidisc`: for any polynomial `p` stable on
`Complex.bidisc`, either `rifFun p` maps `Complex.bidisc` into the open unit disc
`Metric.ball 0 1`, or `reflectPoly p = C ζ₀ * p` for some unimodular constant `ζ₀`. -/
theorem mapsTo_rifFun_ball_or_exists_unimodular_const {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) :
    MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1) ∨
      ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ reflectPoly p = MvPolynomial.C ζ₀ * p := by
  by_cases hmaps : MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1)
  · exact Or.inl hmaps
  · right
    have hex : ∃ z₀ ∈ Complex.bidisc, rifFun p z₀ ∉ Metric.ball (0 : ℂ) 1 := by
      by_contra hall
      push Not at hall
      exact hmaps hall
    obtain ⟨z₀, hz₀, hnot⟩ := hex
    rw [mem_ball_zero_iff, not_lt] at hnot
    have hnorm : ‖rifFun p z₀‖ = 1 := le_antisymm (norm_rifFun_le_one hp hz₀) hnot
    let ζ₀ : ℂ := rifFun p z₀
    have hz₀_pair : z₀.1 ∈ ball (0 : ℂ) 1 ∧ z₀.2 ∈ ball (0 : ℂ) 1 := by
      rwa [Complex.bidisc_def, Set.mem_prod] at hz₀
    have hslice1 : ∀ w₁ ∈ ball (0 : ℂ) 1, rifFun p (w₁, z₀.2) = ζ₀ := by
      have hd1 : DifferentiableOn ℂ (fun w₁ : ℂ ↦ rifFun p (w₁, z₀.2)) (ball (0 : ℂ) 1) :=
        (differentiableOn_rifFun hp).comp
          (differentiable_id.prodMk (differentiable_const z₀.2)).differentiableOn
          fun u hu ↦ by rw [Complex.bidisc_def]; exact ⟨hu, hz₀_pair.2⟩
      have hmax1 : IsMaxOn (norm ∘ fun w₁ : ℂ ↦ rifFun p (w₁, z₀.2)) (ball (0 : ℂ) 1) z₀.1 := by
        intro u hu
        simp only [Function.comp_apply]
        have hub : (u, z₀.2) ∈ Complex.bidisc := by
          rw [Complex.bidisc_def]; exact ⟨hu, hz₀_pair.2⟩
        exact (norm_rifFun_le_one hp hub).trans_eq hnorm.symm
      have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hd1 hz₀_pair.1 hmax1
      intro w₁ hw₁
      exact heq hw₁
    have hall_eq : ∀ z ∈ Complex.bidisc, rifFun p z = ζ₀ := by
      intro z hz
      have hz_pair : z.1 ∈ ball (0 : ℂ) 1 ∧ z.2 ∈ ball (0 : ℂ) 1 := by
        rwa [Complex.bidisc_def, Set.mem_prod] at hz
      have hd2 : DifferentiableOn ℂ (fun w₂ : ℂ ↦ rifFun p (z.1, w₂)) (ball (0 : ℂ) 1) :=
        (differentiableOn_rifFun hp).comp
          ((differentiable_const z.1).prodMk differentiable_id).differentiableOn
          fun u hu ↦ by rw [Complex.bidisc_def]; exact ⟨hz_pair.1, hu⟩
      have hval : rifFun p (z.1, z₀.2) = ζ₀ := hslice1 z.1 hz_pair.1
      have hmax2 : IsMaxOn (norm ∘ fun w₂ : ℂ ↦ rifFun p (z.1, w₂)) (ball (0 : ℂ) 1) z₀.2 := by
        intro u hu
        simp only [Function.comp_apply, hval]
        have hub : (z.1, u) ∈ Complex.bidisc := by
          rw [Complex.bidisc_def]; exact ⟨hz_pair.1, hu⟩
        exact (norm_rifFun_le_one hp hub).trans_eq hnorm.symm
      have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hd2 hz₀_pair.2 hmax2
      simpa [hval] using heq hz_pair.2
    refine ⟨ζ₀, hnorm, ?_⟩
    refine eq_of_evalPair_eq_on_open Complex.isOpen_bidisc Complex.isConnected_bidisc.nonempty
      fun z hz ↦ ?_
    have hpz : evalPair p z ≠ 0 := isStableOnBidisc_def p |>.mp hp z hz
    have hdiv := hall_eq z hz
    rw [rifFun_def, div_eq_iff hpz] at hdiv
    simpa using hdiv

/-- If `p` is stable on `Complex.bidisc`, then `reflectPoly p` is nonzero. -/
theorem reflectPoly_ne_zero {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p) :
    reflectPoly p ≠ 0 :=
  MvPolynomial.reflection_ne_zero hp.ne_zero

/-- For a polynomial `p` stable on `Complex.bidisc`, `rifFun p` maps `Complex.bidisc` into
`Metric.ball 0 1` if and only if every unimodular level polynomial `levelPoly p ζ` is nonzero. -/
theorem mapsTo_rifFun_ball_iff_forall_levelPoly_ne_zero {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) :
    MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1) ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → levelPoly p ζ ≠ 0 := by
  constructor
  · intro hmaps ζ hζ h0
    have hmem : (0, 0) ∈ Complex.bidisc := by simp
    have hp0 : evalPair p (0, 0) ≠ 0 := isStableOnBidisc_def p |>.mp hp (0, 0) hmem
    have hl0 : evalPair (levelPoly p ζ) (0, 0) = 0 := by simp [h0]
    rw [evalPair_levelPoly, sub_eq_zero] at hl0
    have hrif : rifFun p (0, 0) = ζ := by
      rw [rifFun_def, hl0, mul_div_cancel_right₀ _ hp0]
    have hlt : ‖rifFun p (0, 0)‖ < 1 := mem_ball_zero_iff.mp (hmaps hmem)
    rw [hrif, hζ] at hlt
    exact lt_irrefl 1 hlt
  · intro hall
    rcases mapsTo_rifFun_ball_or_exists_unimodular_const hp with hmaps | ⟨ζ₀, hζ₀, hrefl⟩
    · exact hmaps
    · refine absurd ?_ (hall ζ₀ hζ₀)
      rw [levelPoly_def, hrefl, sub_self]

/-- For a polynomial `p` stable on `Complex.bidisc`, `rifFun p` maps `Complex.bidisc` into
`Metric.ball 0 1` if and only if `rifFun p` is not constant on `Complex.bidisc`. -/
theorem mapsTo_rifFun_ball_iff_not_exists_const {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) :
    MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1) ↔
      ¬ ∃ c : ℂ, ∀ z ∈ Complex.bidisc, rifFun p z = c := by
  constructor
  · rintro hmaps ⟨c, hc⟩
    have hpoly : reflectPoly p = MvPolynomial.C c * p := by
      refine eq_of_evalPair_eq_on_open Complex.isOpen_bidisc Complex.isConnected_bidisc.nonempty
        fun z hz ↦ ?_
      have hpz : evalPair p z ≠ 0 := isStableOnBidisc_def p |>.mp hp z hz
      have hcz := hc z hz
      rw [rifFun_def, div_eq_iff hpz] at hcz
      simpa using hcz
    obtain ⟨θ, hθ⟩ := Complex.exists_polytorus_eval_ne_zero hp.ne_zero
    let u := polydiscRadialPoint (fun _ ↦ 1) θ
    have hu : u ∈ Complex.polytorus (Fin 2) := Complex.polydiscRadialPoint_one_mem_polytorus θ
    have hnorm_eq : ‖MvPolynomial.eval u p.reflection‖ = ‖MvPolynomial.eval u p‖ :=
      MvPolynomial.norm_eval_reflection_polytorus p hu
    rw [show p.reflection = reflectPoly p from rfl, hpoly, eval_mul, eval_C, norm_mul] at hnorm_eq
    have hc1 : ‖c‖ = 1 := by
      have hp_pos : 0 < ‖MvPolynomial.eval u p‖ := norm_pos_iff.mpr hθ
      nlinarith
    have hlt : ‖rifFun p (0, 0)‖ < 1 := mem_ball_zero_iff.mp (hmaps (by simp))
    rw [hc (0, 0) (by simp), hc1] at hlt
    exact lt_irrefl 1 hlt
  · intro hnc
    rcases mapsTo_rifFun_ball_or_exists_unimodular_const hp with hmaps | ⟨ζ₀, _, hrefl⟩
    · exact hmaps
    · refine absurd ⟨ζ₀, fun z hz ↦ ?_⟩ hnc
      have hpz : evalPair p z ≠ 0 := isStableOnBidisc_def p |>.mp hp z hz
      rw [rifFun_def, hrefl, evalPair_mul, evalPair_C, mul_div_cancel_right₀ _ hpz]

/-! ### Counterexample and Repaired Level-Set Theorem -/

private theorem evalPair_eq_of_degreeOf_zero_eq_zero {p : MvPolynomial (Fin 2) ℂ}
    (h : p.degreeOf 0 = 0) (z₁ w₁ z₂ : ℂ) :
    evalPair p (z₁, z₂) = evalPair p (w₁, z₂) := by
  simp only [evalPair_def, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 0 hd).trans_eq h)
  rw [Fin.prod_univ_two, Fin.prod_univ_two, hd0]
  simp

private def openNonzeroAxes : Set (ℂ × ℂ) :=
  {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 ≠ 0}

private theorem isOpen_openNonzeroAxes : IsOpen openNonzeroAxes :=
  (isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_compl_singleton.preimage continuous_snd)

private theorem nonempty_openNonzeroAxes : openNonzeroAxes.Nonempty :=
  ⟨(1, 1), one_ne_zero, one_ne_zero⟩

/-- The bidegree $(1, 1)$ stable polynomial $1 - z_1 z_2$, whose reflection polynomial satisfies
$\widetilde{p} = -p$. -/
@[nolint defsWithUnderscore]
def counterexamplePoly : MvPolynomial (Fin 2) ℂ :=
  1 - MvPolynomial.X 0 * MvPolynomial.X 1

/-- Definitional expansion of `counterexamplePoly`. -/
theorem counterexamplePoly_def :
    counterexamplePoly = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl

@[simp, grind =]
theorem evalPair_counterexamplePoly (z : ℂ × ℂ) :
    evalPair counterexamplePoly z = 1 - z.1 * z.2 := by
  simp [counterexamplePoly_def]

private theorem degreeOf_neg_le {p : MvPolynomial (Fin 2) ℂ} (i : Fin 2) :
    (-p).degreeOf i ≤ p.degreeOf i := by
  have heq : (-p).degreeOf i = ((-1 : MvPolynomial (Fin 2) ℂ) * p).degreeOf i := by
    rw [neg_eq_neg_one_mul]
  rw [heq]
  have h1 : (-1 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (-1) := by simp
  rw [h1]
  exact MvPolynomial.degreeOf_C_mul_le p i (-1)

private theorem degreeOf_sub_le (p q : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    (p - q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.degreeOf_add_le i p (-q)).trans
    (max_le_max le_rfl (degreeOf_neg_le i))

/-- `counterexamplePoly` has bidegree `(1, 1)`. -/
theorem bidegree_counterexamplePoly : bidegree counterexamplePoly = (1, 1) := by
  rw [bidegree_def]
  have hle0 : counterexamplePoly.degreeOf 0 ≤ 1 := by
    rw [counterexamplePoly_def]
    refine (degreeOf_sub_le _ _ 0).trans (max_le (by simp) ?_)
    refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
    simp [MvPolynomial.degreeOf_X]
  have hle1 : counterexamplePoly.degreeOf 1 ≤ 1 := by
    rw [counterexamplePoly_def]
    refine (degreeOf_sub_le _ _ 1).trans (max_le (by simp) ?_)
    refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
    simp [MvPolynomial.degreeOf_X]
  have hne0 : counterexamplePoly.degreeOf 0 ≠ 0 := by
    intro h0
    have heq := evalPair_eq_of_degreeOf_zero_eq_zero h0 1 0 1
    simp at heq
  have hne1 : counterexamplePoly.degreeOf 1 ≠ 0 := by
    intro h1
    have heq : evalPair counterexamplePoly (1, 1) = evalPair counterexamplePoly (1, 0) := by
      simp only [evalPair_def, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : d 1 = 0 :=
        Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 1 hd).trans_eq h1)
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hd1]
      simp
    simp at heq
  exact Prod.ext (by omega) (by omega)

/-- `counterexamplePoly` is stable on `Complex.bidisc`. -/
theorem isStableOnBidisc_counterexamplePoly : IsStableOnBidisc counterexamplePoly := by
  rw [isStableOnBidisc_iff]
  intro z hz1 hz2 h0
  rw [evalPair_counterexamplePoly, sub_eq_zero] at h0
  have hprod : ‖z.1 * z.2‖ < 1 := by
    rw [norm_mul]
    calc ‖z.1‖ * ‖z.2‖ ≤ 1 * ‖z.2‖ := mul_le_mul_of_nonneg_right hz1.le (norm_nonneg _)
      _ = ‖z.2‖ := one_mul _
      _ < 1 := hz2
  rw [← h0, norm_one] at hprod
  exact lt_irrefl 1 hprod

/-- `counterexamplePoly` vanishes at `(1, 1) ∈ Complex.distinguishedBoundary`. -/
theorem counterexamplePoly_vanishes_at_one :
    ((1 : ℂ), (1 : ℂ)) ∈ Complex.distinguishedBoundary ∧
      evalPair counterexamplePoly (1, 1) = 0 := by
  simp

/-- The reflection polynomial of `counterexamplePoly` is `-counterexamplePoly`. -/
theorem reflectPoly_counterexamplePoly :
    reflectPoly counterexamplePoly = -counterexamplePoly := by
  have hdeg := bidegree_counterexamplePoly
  rw [bidegree_def, Prod.mk.injEq] at hdeg
  refine eq_of_evalPair_eq_on_open isOpen_openNonzeroAxes nonempty_openNonzeroAxes fun z hz ↦ ?_
  rcases hz with ⟨hz1, hz2⟩
  rw [evalPair_reflectPoly_of_ne_zero counterexamplePoly hz1 hz2, hdeg.1, hdeg.2]
  simp only [pow_one, evalPair_counterexamplePoly, evalPair_neg, map_sub, map_one, map_mul,
    map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
  field_simp
  ring

/-- Without excluding unimodular-constant rational inner functions, a bidegree `(1, 1)` polynomial
can be stable on `Complex.bidisc` and vanish on `Complex.distinguishedBoundary` while having a
unimodular level polynomial whose zero set meets `Complex.bidisc`. -/
theorem not_lemma_zeroset_without_nonconst :
    ∃ p : MvPolynomial (Fin 2) ℂ,
      bidegree p = (1, 1) ∧
      IsStableOnBidisc p ∧
      (∃ τ ∈ Complex.distinguishedBoundary, evalPair p τ = 0) ∧
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (zeroSet (levelPoly p ζ) ∩ Complex.bidisc).Nonempty := by
  refine ⟨counterexamplePoly, bidegree_counterexamplePoly, isStableOnBidisc_counterexamplePoly,
    ⟨(1, 1), counterexamplePoly_vanishes_at_one⟩, -1, by simp, (0, 0), ?_, by simp⟩
  simp [reflectPoly_counterexamplePoly]

private theorem zeroSet_levelPoly_inter_bidisc_eq_empty {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (hmaps : MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    zeroSet (levelPoly p ζ) ∩ Complex.bidisc = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, mem_zeroSet_iff, evalPair_levelPoly, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hsub hz
  have hpz : evalPair p z ≠ 0 := isStableOnBidisc_def p |>.mp hp z hz
  have hrif : rifFun p z = ζ := by
    rw [rifFun_def, sub_eq_zero.mp hsub, mul_div_cancel_right₀ _ hpz]
  have hlt : ‖rifFun p z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  rw [hrif, hζ] at hlt
  exact lt_irrefl 1 hlt

/-- Repaired level-set structure theorem: if `p` is stable on `Complex.bidisc`, vanishes at some
point of `Complex.distinguishedBoundary`, and `rifFun p` maps `Complex.bidisc` into
`Metric.ball 0 1`, then for every unimodular `ζ`, `zeroSet (levelPoly p ζ)` is nonempty, misses
both `Complex.bidisc` and the exterior bidisc, and meets `closure Complex.bidisc` only inside
`frontier Complex.bidisc`. -/
theorem lemma_zeroset {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p)
    (hτ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p τ = 0)
    (hmaps : MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    zeroSet (levelPoly p ζ) ∩ Complex.bidisc = ∅ ∧
      zeroSet (levelPoly p ζ) ∩ closure Complex.bidisc ⊆ frontier Complex.bidisc ∧
      (zeroSet (levelPoly p ζ)).Nonempty ∧
      zeroSet (levelPoly p ζ) ∩
        ((Metric.closedBall (0 : ℂ) 1)ᶜ ×ˢ (Metric.closedBall (0 : ℂ) 1)ᶜ) = ∅ := by
  have hempty := zeroSet_levelPoly_inter_bidisc_eq_empty hp hmaps hζ
  refine ⟨hempty, ?_, ?_, ?_⟩
  · intro z hz
    rw [frontier, Complex.isOpen_bidisc.interior_eq]
    refine ⟨hz.2, fun hmem ↦ ?_⟩
    have : z ∈ (∅ : Set (ℂ × ℂ)) := hempty ▸ ⟨hz.1, hmem⟩
    exact this.elim
  · obtain ⟨τ, hτ_bd, hτ_zero⟩ := hτ
    refine ⟨τ, ?_⟩
    rw [mem_zeroSet_iff, evalPair_levelPoly,
      (evalPair_reflectPoly_eq_zero_iff hτ_bd).mpr hτ_zero, hτ_zero]
    ring
  · ext z
    simp only [Set.mem_inter_iff, mem_zeroSet_iff, evalPair_levelPoly, Set.mem_prod,
      Set.mem_compl_iff, mem_closedBall_zero_iff, not_le, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hsub hz1 hz2
    have hz1_ne : z.1 ≠ 0 := norm_pos_iff.mp ( zero_lt_one.trans hz1 )
    have hz2_ne : z.2 ≠ 0 := norm_pos_iff.mp ( zero_lt_one.trans hz2 )
    let w : ℂ × ℂ := (((starRingEnd ℂ) z.1)⁻¹, ((starRingEnd ℂ) z.2)⁻¹)
    have hw_bidisc : w ∈ Complex.bidisc := by
      rw [Complex.mem_bidisc_iff]
      simp only [w, norm_inv, RingHomIsometric.norm_map]
      exact ⟨inv_lt_one_of_one_lt₀ hz1, inv_lt_one_of_one_lt₀ hz2⟩
    have hw1_ne : w.1 ≠ 0 := inv_ne_zero (star_ne_zero.mpr hz1_ne)
    have hw2_ne : w.2 ≠ 0 := inv_ne_zero (star_ne_zero.mpr hz2_ne)
    have hw_inv : (((starRingEnd ℂ) w.1)⁻¹, ((starRingEnd ℂ) w.2)⁻¹) = z := by
      ext <;> simp [w]
    have hrefl_z := evalPair_reflectPoly_of_ne_zero p hz1_ne hz2_ne
    rw [sub_eq_zero.mp hsub] at hrefl_z
    have hconj := congr_arg (starRingEnd ℂ) hrefl_z
    simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
    have hrefl_w := evalPair_reflectPoly_of_ne_zero p hw1_ne hw2_ne
    rw [hw_inv] at hrefl_w
    have hw1_mul : w.1 * (starRingEnd ℂ) z.1 = 1 := inv_mul_cancel₀ (star_ne_zero.mpr hz1_ne)
    have hw2_mul : w.2 * (starRingEnd ℂ) z.2 = 1 := inv_mul_cancel₀ (star_ne_zero.mpr hz2_ne)
    have hζ_mul : ζ * (starRingEnd ℂ) ζ = 1 := by
      rw [Complex.mul_conj', hζ]; norm_num
    have hw_eq : evalPair (reflectPoly p) w = ζ * evalPair p w := by
      rw [hrefl_w]
      calc w.1 ^ p.degreeOf 0 * w.2 ^ p.degreeOf 1 * (starRingEnd ℂ) (evalPair p z)
          = (ζ * (starRingEnd ℂ) ζ) *
              (w.1 ^ p.degreeOf 0 * w.2 ^ p.degreeOf 1 * (starRingEnd ℂ) (evalPair p z)) := by
              rw [hζ_mul, one_mul]
        _ = ζ * (w.1 ^ p.degreeOf 0 * w.2 ^ p.degreeOf 1 *
              ((starRingEnd ℂ) ζ * (starRingEnd ℂ) (evalPair p z))) := by ring
        _ = ζ * (w.1 ^ p.degreeOf 0 * w.2 ^ p.degreeOf 1 *
              (((starRingEnd ℂ) z.1) ^ p.degreeOf 0 * ((starRingEnd ℂ) z.2) ^ p.degreeOf 1 *
                evalPair p w)) := by rw [← hconj]
        _ = ζ * ((w.1 * (starRingEnd ℂ) z.1) ^ p.degreeOf 0 *
              (w.2 * (starRingEnd ℂ) z.2) ^ p.degreeOf 1 * evalPair p w) := by
              simp only [mul_pow]; ring
        _ = ζ * evalPair p w := by rw [hw1_mul, hw2_mul]; simp
    have hw_mem : w ∈ zeroSet (levelPoly p ζ) ∩ Complex.bidisc := by
      refine ⟨?_, hw_bidisc⟩
      rw [mem_zeroSet_iff, evalPair_levelPoly, hw_eq, sub_self]
    rw [hempty] at hw_mem
    exact hw_mem

/-- Non-constancy formulation of `lemma_zeroset`: if `p` is stable on `Complex.bidisc`, vanishes
at some point of `Complex.distinguishedBoundary`, and `rifFun p` is not constant on
`Complex.bidisc`, then for every unimodular `ζ`, `zeroSet (levelPoly p ζ)` is nonempty, misses both
`Complex.bidisc` and the exterior bidisc, and meets `closure Complex.bidisc` only inside
`frontier Complex.bidisc`. -/
theorem lemma_zeroset_of_nonconst {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p)
    (hτ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p τ = 0)
    (hnonconst : ¬ ∃ c : ℂ, ∀ z ∈ Complex.bidisc, rifFun p z = c)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    zeroSet (levelPoly p ζ) ∩ Complex.bidisc = ∅ ∧
      zeroSet (levelPoly p ζ) ∩ closure Complex.bidisc ⊆ frontier Complex.bidisc ∧
      (zeroSet (levelPoly p ζ)).Nonempty ∧
      zeroSet (levelPoly p ζ) ∩
        ((Metric.closedBall (0 : ℂ) 1)ᶜ ×ˢ (Metric.closedBall (0 : ℂ) 1)ᶜ) = ∅ :=
  lemma_zeroset hp hτ ((mapsTo_rifFun_ball_iff_not_exists_const hp).mpr hnonconst) hζ

/-! ### Automatic Non-Constancy and Boundary Structure under Finite Torus Zeros -/

private theorem infinite_sphere_zero_one : (Metric.sphere (0 : ℂ) 1).Infinite := by
  let u : ℕ → ℂ := fun k ↦ ((k : ℂ) + Complex.I) / ((k : ℂ) - Complex.I)
  have hden : ∀ k : ℕ, (k : ℂ) - Complex.I ≠ 0 := by
    intro k h
    have := congr_arg Complex.im h
    simp at this
  have hmem : ∀ k : ℕ, u k ∈ Metric.sphere (0 : ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    have hconj : (k : ℂ) - Complex.I = (starRingEnd ℂ) ((k : ℂ) + Complex.I) := by
      simp [sub_eq_add_neg]
    have hnum : (k : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congr_arg Complex.im h
      simp at this
    dsimp only [u]
    rw [hconj, norm_div, RingHomIsometric.norm_map, div_self (norm_ne_zero_iff.mpr hnum)]
  have hinj : Function.Injective u := by
    intro j k hjk
    have hmul := (div_eq_div_iff (hden j) (hden k)).mp hjk
    have hsub : ((j : ℂ) + Complex.I) * ((k : ℂ) - Complex.I) -
        ((k : ℂ) + Complex.I) * ((j : ℂ) - Complex.I) = 0 := sub_eq_zero.mpr hmul
    have hcalc : ((j : ℂ) + Complex.I) * ((k : ℂ) - Complex.I) -
        ((k : ℂ) + Complex.I) * ((j : ℂ) - Complex.I) =
          (2 * Complex.I) * ((k : ℂ) - (j : ℂ)) := by ring
    rw [hcalc, mul_eq_zero] at hsub
    rcases hsub with h2i | hkj
    · exfalso
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2i
    · exact Nat.cast_inj.mp (sub_eq_zero.mp hkj).symm
  exact Set.infinite_of_injective_forall_mem hinj hmem

private def swapPoly (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p

private theorem evalPair_swapPoly (p : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) :
    evalPair (swapPoly p) z = evalPair p z.swap := by
  rw [swapPoly, evalPair_def, evalPair_def, MvPolynomial.eval_rename]
  have hfn : ![z.1, z.2] ∘ Equiv.swap (0 : Fin 2) 1 = ![z.swap.1, z.swap.2] := by
    funext i
    fin_cases i <;> rfl
  exact congr_arg (fun f ↦ MvPolynomial.eval f p) hfn

private theorem degreeOf_swapPoly_zero (p : MvPolynomial (Fin 2) ℂ) :
    (swapPoly p).degreeOf 0 = p.degreeOf 1 := by
  simpa [swapPoly] using
    MvPolynomial.degreeOf_rename_of_injective (f := Equiv.swap (0 : Fin 2) 1)
      (Equiv.injective _) 1 (p := p)

private theorem degreeOf_swapPoly_one (p : MvPolynomial (Fin 2) ℂ) :
    (swapPoly p).degreeOf 1 = p.degreeOf 0 := by
  simpa [swapPoly] using
    MvPolynomial.degreeOf_rename_of_injective (f := Equiv.swap (0 : Fin 2) 1)
      (Equiv.injective _) 0 (p := p)

private theorem isStableOnBidisc_swapPoly {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p) :
    IsStableOnBidisc (swapPoly p) := by
  rw [isStableOnBidisc_iff] at hp ⊢
  intro z hz1 hz2
  rw [evalPair_swapPoly]
  exact hp z.swap hz2 hz1

private theorem reflectPoly_swapPoly (p : MvPolynomial (Fin 2) ℂ) :
    reflectPoly (swapPoly p) = swapPoly (reflectPoly p) := by
  refine eq_of_evalPair_eq_on_open isOpen_openNonzeroAxes nonempty_openNonzeroAxes fun z hz ↦ ?_
  rcases hz with ⟨hz1, hz2⟩
  rw [evalPair_reflectPoly_of_ne_zero (swapPoly p) hz1 hz2, degreeOf_swapPoly_zero,
    degreeOf_swapPoly_one, evalPair_swapPoly, evalPair_swapPoly,
    evalPair_reflectPoly_of_ne_zero p hz2 hz1]
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  ring

private theorem finite_torusZeros_swapPoly {p : MvPolynomial (Fin 2) ℂ}
    (hfin : {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0}.Finite) :
    {τ ∈ Complex.distinguishedBoundary | evalPair (swapPoly p) τ = 0}.Finite := by
  refine (hfin.image Prod.swap).subset fun τ hτ ↦ ?_
  simp only [mem_ofPred_eq] at hτ
  refine ⟨τ.swap, ⟨?_, ?_⟩, Prod.swap_swap τ⟩
  · rw [Complex.mem_distinguishedBoundary_iff]
    rw [Complex.mem_distinguishedBoundary_iff] at hτ
    exact ⟨hτ.1.2, hτ.1.1⟩
  · simpa [evalPair_swapPoly] using hτ.2

private theorem not_zero_on_sphere_prod_ball_of_finite {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (hfin : {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0}.Finite) {z : ℂ × ℂ}
    (hz1 : ‖z.1‖ = 1) (hz2 : ‖z.2‖ < 1) :
    evalPair p z ≠ 0 := by
  intro hpz
  let F : ℕ → ℂ → ℂ := fun k w ↦ evalPair p ((radSeq k : ℂ) * z.1, w)
  let g : ℂ → ℂ := fun w ↦ evalPair p (z.1, w)
  have hK : IsCompact (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have huc : UniformContinuousOn (evalPair p)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    hK.uniformContinuousOn_of_continuous (continuous_evalPair p).continuousOn
  have hconv : TendstoUniformlyOn F g atTop (ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have htend : Tendsto (fun k : ℕ ↦ dist ((radSeq k : ℂ) * z.1) z.1) atTop (𝓝 0) := by
      have hc : Tendsto (fun k : ℕ ↦ (radSeq k : ℂ) * z.1) atTop (𝓝 z.1) := by
        have ht : Tendsto (fun k : ℕ ↦ (radSeq k : ℂ)) atTop (𝓝 1) := by
          have hc' : Tendsto (fun k : ℕ ↦ ((radSeq k : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_radSeq
          simpa using hc'
        simpa using ht.mul tendsto_const_nhds
      simpa [dist_self] using hc.dist (tendsto_const_nhds (x := z.1))
    filter_upwards [htend (gt_mem_nhds hδ)] with k hk w hw
    have ha : ((radSeq k : ℂ) * z.1, w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
      refine ⟨?_, ball_subset_closedBall hw⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (radSeq_pos k).le, hz1, mul_one]
      exact (radSeq_lt_one k).le
    have hb : (z.1, w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨mem_closedBall_zero_iff.mpr hz1.le, ball_subset_closedBall hw⟩
    have hdw : dist (z.1, w) ((radSeq k : ℂ) * z.1, w) < δ := by
      simpa [Prod.dist_eq, dist_comm] using hk
    exact hdist (z.1, w) hb ((radSeq k : ℂ) * z.1, w) ha hdw
  have hF_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) 1) :=
    Filter.Eventually.of_forall fun k ↦
      ((differentiable_evalPair p).comp
        ((differentiable_const _).prodMk differentiable_id)).differentiableOn
  have hF_nz : ∃ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) 1, F k w ≠ 0 := by
    refine (Filter.Eventually.of_forall fun k w hw ↦ ?_).frequently
    have h1 : ‖(radSeq k : ℂ) * z.1‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (radSeq_pos k).le, hz1, mul_one]
      exact radSeq_lt_one k
    exact isStableOnBidisc_iff p |>.mp hp _ h1 (mem_ball_zero_iff.mp hw)
  have hhurw := Complex.hurwitz_forall_ne_or_forall_eq_zero isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hF_diff hconv.tendstoLocallyUniformlyOn hF_nz
  have hg_ball : ∀ w ∈ ball (0 : ℂ) 1, g w = 0 := by
    rcases hhurw with hne | hall
    · exact absurd hpz (hne z.2 (mem_ball_zero_iff.mpr hz2))
    · exact hall
  have hg_cl : closure (ball (0 : ℂ) 1) ⊆ {w : ℂ | g w = 0} :=
    closure_minimal hg_ball
      (isClosed_singleton.preimage
        ((continuous_evalPair p).comp (continuous_const.prodMk continuous_id)))
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆
      Prod.snd '' {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0} := by
    intro ζ₂ hζ₂
    have hcl : ζ₂ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall hζ₂
    refine ⟨(z.1, ζ₂), ⟨?_, hg_cl hcl⟩, rfl⟩
    rw [Complex.mem_distinguishedBoundary_iff]
    exact ⟨hz1, mem_sphere_zero_iff_norm.mp hζ₂⟩
  exact infinite_sphere_zero_one ((hfin.image Prod.snd).subset hsphere)

/-- If `p` is stable on `Complex.bidisc` and has only finitely many zeros on
`Complex.distinguishedBoundary`, then every zero of `p` in `closure Complex.bidisc` lies on
`Complex.distinguishedBoundary`. -/
theorem zeroSet_inter_closure_bidisc_subset_distinguishedBoundary_of_finite
    {p : MvPolynomial (Fin 2) ℂ} (hp : IsStableOnBidisc p)
    (hfin : {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0}.Finite) :
    zeroSet p ∩ closure Complex.bidisc ⊆ Complex.distinguishedBoundary := by
  intro z ⟨hz0, hzcl⟩
  rw [mem_zeroSet_iff] at hz0
  rw [Complex.mem_closure_bidisc_iff] at hzcl
  rw [Complex.mem_distinguishedBoundary_iff]
  rcases hzcl.1.lt_or_eq with h1lt | h1eq
  · rcases hzcl.2.lt_or_eq with h2lt | h2eq
    · exact absurd hz0 (isStableOnBidisc_iff p |>.mp hp z h1lt h2lt)
    · exfalso
      refine not_zero_on_sphere_prod_ball_of_finite (isStableOnBidisc_swapPoly hp)
        (finite_torusZeros_swapPoly hfin) h2eq h1lt (z := z.swap) ?_
      simpa [evalPair_swapPoly] using hz0
  · rcases hzcl.2.lt_or_eq with h2lt | h2eq
    · exact absurd hz0 (not_zero_on_sphere_prod_ball_of_finite hp hfin h1eq h2lt)
    · exact ⟨h1eq, h2eq⟩

private theorem not_unimodular_reflectPoly_of_pos_degreeOf_zero {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (hfin : {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0}.Finite)
    (hn : 0 < p.degreeOf 0) {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1)
    (hrefl : reflectPoly p = MvPolynomial.C ζ₀ * p) : False := by
  let n := p.degreeOf 0
  let m := p.degreeOf 1
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆
      Prod.snd '' {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0} := by
    intro ζ₂ hζ₂
    have hζ₂_norm : ‖ζ₂‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₂
    have hζ₂_ne : ζ₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₂_norm]; exact one_ne_zero)
    have hζ₂_inv : ((starRingEnd ℂ) ζ₂)⁻¹ = ζ₂ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [mul_comm, Complex.mul_conj', hζ₂_norm]; norm_num
    let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C ζ₂] p
    have hq_eval : ∀ w : ℂ, q.eval w = evalPair p (w, ζ₂) := by
      intro w
      rw [evalPair_def, ← Polynomial.coe_evalRingHom]
      have hcomp := MvPolynomial.eval₂_comp_right (Polynomial.evalRingHom w)
        Polynomial.C ![Polynomial.X, Polynomial.C ζ₂] p
      have hfn : (Polynomial.evalRingHom w) ∘ ![Polynomial.X, Polynomial.C ζ₂] = ![w, ζ₂] := by
        funext i; fin_cases i <;> simp
      change Polynomial.evalRingHom w
        (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C ζ₂] p) = _
      rw [hcomp, hfn, MvPolynomial.eval₂_map]
      have hring : (Polynomial.evalRingHom w).comp Polynomial.C = RingHom.id ℂ := by
        ext c; simp
      rw [hring]
      rfl
    have hq_ball : ∀ w ∈ ball (0 : ℂ) 1, q.eval w ≠ 0 := by
      intro w hw h0
      rw [hq_eval] at h0
      have hmem : (w, ζ₂) ∈ zeroSet p ∩ closure Complex.bidisc := by
        refine ⟨mem_zeroSet_iff.mpr h0, ?_⟩
        rw [Complex.mem_closure_bidisc_iff]
        exact ⟨(mem_ball_zero_iff.mp hw).le, hζ₂_norm.le⟩
      have hbd := zeroSet_inter_closure_bidisc_subset_distinguishedBoundary_of_finite hp hfin hmem
      rw [Complex.mem_distinguishedBoundary_iff] at hbd
      linarith [mem_ball_zero_iff.mp hw, hbd.1]
    have hq_deg_le : q.natDegree ≤ n := by
      have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
      have hq_sum : q = ∑ d ∈ p.support,
          Polynomial.C (p.coeff d) * (Polynomial.X ^ d 0 * Polynomial.C ζ₂ ^ d 1) := by
        have heq_p : q = MvPolynomial.eval₂Hom Polynomial.C
            ![Polynomial.X, Polynomial.C ζ₂]
              (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) := by
          rw [← hp_sum]; rfl
        rw [heq_p, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp
      rw [hq_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
      have hterm : Polynomial.C (p.coeff d) * (Polynomial.X ^ d 0 * Polynomial.C ζ₂ ^ d 1) =
          Polynomial.C (p.coeff d * ζ₂ ^ d 1) * Polynomial.X ^ d 0 := by
        rw [← map_pow, mul_comm (Polynomial.X ^ d 0), ← mul_assoc, ← map_mul]
      rw [hterm]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 0 hd)
    have hq_feq : ∀ w : ℂ, w ≠ 0 →
        ζ₀ * q.eval w = w ^ n * ζ₂ ^ m * (starRingEnd ℂ) (q.eval (((starRingEnd ℂ) w)⁻¹)) := by
      intro w hw
      have hlhs : evalPair (reflectPoly p) (w, ζ₂) = ζ₀ * q.eval w := by
        rw [hrefl, evalPair_mul, evalPair_C, hq_eval]
      rw [← hlhs, evalPair_reflectPoly_of_ne_zero p hw hζ₂_ne, hζ₂_inv, hq_eval]
    have hq_deg_ge : n ≤ q.natDegree := by
      by_contra hlt
      push Not at hlt
      let R : ℂ → ℂ := fun w ↦ ζ₂ ^ m *
        ∑ i ∈ Finset.range (q.natDegree + 1), (starRingEnd ℂ) (q.coeff i) * w ^ (n - i)
      have hR_eq : ∀ w : ℂ, w ≠ 0 → ζ₀ * q.eval w = R w := by
        intro w hw
        rw [hq_feq w hw, Polynomial.eval_eq_sum_range, map_sum, mul_comm (w ^ n), mul_assoc,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := (Finset.mem_range_succ_iff.mp hi).trans hlt.le
        simp only [map_mul, map_pow, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hsplit : w ^ n = w ^ (n - i) * w ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [hsplit, inv_pow, mul_left_comm (w ^ (n - i) * w ^ i), mul_assoc (w ^ (n - i)),
          mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one, mul_comm]
      have hseq_ne : ∀ k : ℕ, (((k : ℝ) + 1 : ℂ))⁻¹ ≠ 0 := by
        intro k
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hne : ((k : ℝ) + 1 : ℂ) ≠ 0 := by
          simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
        exact inv_ne_zero hne
      have hseq_tend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1 : ℂ))⁻¹) atTop (𝓝 0) := by
        have hr : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa using hc
      have hlhs_t : Tendsto (fun k : ℕ ↦ ζ₀ * q.eval ((((k : ℝ) + 1 : ℂ))⁻¹)) atTop
          (𝓝 (ζ₀ * q.eval 0)) :=
        tendsto_const_nhds.mul (q.continuous.continuousAt.tendsto.comp hseq_tend)
      have hR_cont : Continuous R :=
        continuous_const.mul
          (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow (n - i)))
      have hrhs_t : Tendsto (fun k : ℕ ↦ R ((((k : ℝ) + 1 : ℂ))⁻¹)) atTop (𝓝 (R 0)) :=
        hR_cont.continuousAt.tendsto.comp hseq_tend
      have heq0 : ζ₀ * q.eval 0 = R 0 :=
        tendsto_nhds_unique hlhs_t (hrhs_t.congr'
          (Filter.Eventually.of_forall fun k ↦ (hR_eq _ (hseq_ne k)).symm))
      have hR0 : R 0 = 0 := by
        simp only [R]
        rw [Finset.sum_eq_zero, mul_zero]
        intro i hi
        have hsub_ne : n - i ≠ 0 := by
          have hi_lt : i < n := (Finset.mem_range_succ_iff.mp hi).trans_lt hlt
          omega
        rw [zero_pow hsub_ne, mul_zero]
      rw [hR0, mul_eq_zero] at heq0
      rcases heq0 with hζ0 | hq0
      · rw [hζ0, norm_zero] at hζ₀
        exact zero_ne_one hζ₀
      · exact hq_ball 0 (mem_ball_self zero_lt_one) hq0
    have hq_pos : 0 < q.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (hn.trans_le hq_deg_ge)
    obtain ⟨w₀, hw₀⟩ := Complex.exists_root hq_pos
    rw [Polynomial.IsRoot.def] at hw₀
    have hw₀_ge : 1 ≤ ‖w₀‖ := by
      by_contra hlt1
      push Not at hlt1
      exact hq_ball w₀ (mem_ball_zero_iff.mpr hlt1) hw₀
    have hw₀_le : ‖w₀‖ ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt1)
      have hu₀ : ((starRingEnd ℂ) w₀)⁻¹ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv, RingHomIsometric.norm_map]
        exact inv_lt_one_of_one_lt₀ hgt1
      have hfeq := hq_feq w₀ hw₀_ne
      rw [hw₀, mul_zero] at hfeq
      have hprod_ne : w₀ ^ n * ζ₂ ^ m * (starRingEnd ℂ) (q.eval (((starRingEnd ℂ) w₀)⁻¹)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hw₀_ne) (pow_ne_zero _ hζ₂_ne))
          (star_ne_zero.mpr (hq_ball _ hu₀))
      exact hprod_ne hfeq.symm
    have hw₀_norm : ‖w₀‖ = 1 := le_antisymm hw₀_le hw₀_ge
    refine ⟨(w₀, ζ₂), ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.mem_distinguishedBoundary_iff]
      exact ⟨hw₀_norm, hζ₂_norm⟩
    · rwa [← hq_eval]
  exact infinite_sphere_zero_one ((hfin.image Prod.snd).subset hsphere)

/-- If `p` is stable on `Complex.bidisc` and has a nonempty finite set of zeros on
`Complex.distinguishedBoundary`, then `rifFun p` maps `Complex.bidisc` into `Metric.ball 0 1`. -/
theorem mapsTo_rifFun_ball_of_finite_torusZeros {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (hτ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p τ = 0)
    (hfin : {τ ∈ Complex.distinguishedBoundary | evalPair p τ = 0}.Finite) :
    MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1) := by
  rcases mapsTo_rifFun_ball_or_exists_unimodular_const hp with hmaps | ⟨ζ₀, hζ₀, hrefl⟩
  · exact hmaps
  · exfalso
    have hdeg_pos : 0 < p.degreeOf 0 ∨ 0 < p.degreeOf 1 := by
      by_contra h0
      push Not at h0
      have hd0 : p.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero h0.1
      have hd1 : p.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero h0.2
      obtain ⟨τ, _, hτ0⟩ := hτ
      have heq1 := evalPair_eq_of_degreeOf_zero_eq_zero hd0 τ.1 0 τ.2
      have hd1_swap : (swapPoly p).degreeOf 0 = 0 := by rw [degreeOf_swapPoly_zero, hd1]
      have heq2 := evalPair_eq_of_degreeOf_zero_eq_zero hd1_swap τ.2 0 0
      simp only [evalPair_swapPoly, Prod.swap_prod_mk] at heq2
      have hp00 : evalPair p (0, 0) = 0 := by rw [← heq2, ← heq1, hτ0]
      exact isStableOnBidisc_def p |>.mp hp (0, 0) (by simp) hp00
    rcases hdeg_pos with hn | hm
    · exact not_unimodular_reflectPoly_of_pos_degreeOf_zero hp hfin hn hζ₀ hrefl
    · have hswap_refl : reflectPoly (swapPoly p) = MvPolynomial.C ζ₀ * swapPoly p := by
        rw [reflectPoly_swapPoly, hrefl, swapPoly, swapPoly, map_mul, MvPolynomial.rename_C]
      have hswap_deg : 0 < (swapPoly p).degreeOf 0 := by
        rwa [degreeOf_swapPoly_zero]
      exact not_unimodular_reflectPoly_of_pos_degreeOf_zero (isStableOnBidisc_swapPoly hp)
        (finite_torusZeros_swapPoly hfin) hswap_deg hζ₀ hswap_refl

/-- If `p` is stable on `Complex.bidisc` and has a unique zero on
`Complex.distinguishedBoundary`, then `rifFun p` maps `Complex.bidisc` into `Metric.ball 0 1`. -/
theorem mapsTo_rifFun_ball_of_unique_torusZero {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (huniq : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p τ = 0) :
    MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨τ, ⟨hτ_bd, hτ_zero⟩, hτ_eq⟩ := huniq
  have hfin : {ω ∈ Complex.distinguishedBoundary | evalPair p ω = 0}.Finite :=
    (Set.finite_singleton τ).subset fun ω hω ↦ hτ_eq ω ⟨hω.1, hω.2⟩
  exact mapsTo_rifFun_ball_of_finite_torusZeros hp ⟨τ, hτ_bd, hτ_zero⟩ hfin

private theorem pos_degreeOf_zero_of_unique_torusZero {p : MvPolynomial (Fin 2) ℂ}
    (huniq : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p τ = 0) :
    0 < p.degreeOf 0 := by
  by_contra h0
  have hd0 : p.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
  obtain ⟨τ, ⟨hτ_bd, hτ_zero⟩, hτ_eq⟩ := huniq
  rw [Complex.mem_distinguishedBoundary_iff] at hτ_bd
  have hneg_bd : (-τ.1, τ.2) ∈ Complex.distinguishedBoundary := by
    rw [Complex.mem_distinguishedBoundary_iff, norm_neg]
    exact hτ_bd
  have hneg_zero : evalPair p (-τ.1, τ.2) = 0 := by
    rw [evalPair_eq_of_degreeOf_zero_eq_zero hd0 (-τ.1) τ.1 τ.2, hτ_zero]
  have heq := congr_arg Prod.fst (hτ_eq (-τ.1, τ.2) ⟨hneg_bd, hneg_zero⟩)
  simp only at heq
  have hτ1_zero : τ.1 = 0 := by
    have h2 : (2 : ℂ) * τ.1 = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hτ1_zero, norm_zero] at hτ_bd
  exact zero_ne_one hτ_bd.1

/-- Any bivariate polynomial with a unique zero on `Complex.distinguishedBoundary` has strictly
positive degree in both variables. -/
theorem pos_bidegree_of_unique_torusZero {p : MvPolynomial (Fin 2) ℂ}
    (huniq : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p τ = 0) :
    0 < p.degreeOf 0 ∧ 0 < p.degreeOf 1 := by
  refine ⟨pos_degreeOf_zero_of_unique_torusZero huniq, ?_⟩
  obtain ⟨τ, ⟨hτ_bd, hτ_zero⟩, hτ_eq⟩ := huniq
  have hswap_uniq : ∃! ω : ℂ × ℂ,
      ω ∈ Complex.distinguishedBoundary ∧ evalPair (swapPoly p) ω = 0 := by
    refine ⟨τ.swap, ⟨?_, ?_⟩, fun ω ⟨hω_bd, hω_zero⟩ ↦ ?_⟩
    · rw [Complex.mem_distinguishedBoundary_iff] at hτ_bd ⊢
      exact ⟨hτ_bd.2, hτ_bd.1⟩
    · simpa [evalPair_swapPoly] using hτ_zero
    · have hω_swap_bd : ω.swap ∈ Complex.distinguishedBoundary := by
        rw [Complex.mem_distinguishedBoundary_iff] at hω_bd ⊢
        exact ⟨hω_bd.2, hω_bd.1⟩
      have h := hτ_eq ω.swap ⟨hω_swap_bd, by rwa [← evalPair_swapPoly]⟩
      simpa using congr_arg Prod.swap h
  rw [← degreeOf_swapPoly_zero]
  exact pos_degreeOf_zero_of_unique_torusZero hswap_uniq

/-! ### Boundary Distance Estimates -/

/-- If `Z` is nonempty and disjoint from `Complex.bidisc`, then for every `z : ℂ × ℂ`,
`min (1 - ‖z.1‖) (1 - ‖z.2‖) ≤ Metric.infDist z Z`. -/
theorem remark_infDist_ge_min {Z : Set (ℂ × ℂ)} (hZ_ne : Z.Nonempty)
    (hZ_disj : Z ∩ Complex.bidisc = ∅) {z : ℂ × ℂ} :
    min (1 - ‖z.1‖) (1 - ‖z.2‖) ≤ Metric.infDist z Z := by
  refine (Metric.le_infDist hZ_ne).mpr fun w hw ↦ ?_
  have hw_not : w ∉ Complex.bidisc := fun hwb ↦ by
    have : w ∈ (∅ : Set (ℂ × ℂ)) := hZ_disj ▸ ⟨hw, hwb⟩
    exact this.elim
  rw [Complex.mem_bidisc_iff, not_and_or, not_lt, not_lt] at hw_not
  rw [Prod.dist_eq]
  rcases hw_not with hw1 | hw2
  · refine (min_le_left _ _).trans ?_
    have htri : ‖w.1‖ - ‖z.1‖ ≤ dist z.1 w.1 := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le w.1 z.1
    exact (by linarith : 1 - ‖z.1‖ ≤ ‖w.1‖ - ‖z.1‖).trans (htri.trans (le_max_left _ _))
  · refine (min_le_right _ _).trans ?_
    have htri : ‖w.2‖ - ‖z.2‖ ≤ dist z.2 w.2 := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le w.2 z.2
    exact (by linarith : 1 - ‖z.2‖ ≤ ‖w.2‖ - ‖z.2‖).trans (htri.trans (le_max_right _ _))

/-- Two-sided comparison between `1 - ‖u‖` and `1 - ‖u‖ ^ 2` on the open unit disc. -/
theorem one_sub_norm_bounds {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    1 - ‖u‖ ≤ 1 - ‖u‖ ^ 2 ∧ 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by
  have hlt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hnn : 0 ≤ ‖u‖ := norm_nonneg u
  exact ⟨by nlinarith, by nlinarith⟩

/-- Product boundary-distance lower bound on `Complex.bidisc`: for any nonempty `Z` disjoint from
`Complex.bidisc`, `(1 / 2) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ≤ Metric.infDist z Z`. -/
theorem infDist_ge_half_boundaryProd {Z : Set (ℂ × ℂ)} (hZ_ne : Z.Nonempty)
    (hZ_disj : Z ∩ Complex.bidisc = ∅) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 2) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ≤ Metric.infDist z Z := by
  refine (le_min ?_ ?_).trans (remark_infDist_ge_min hZ_ne hZ_disj)
  · have hz_pair : z.1 ∈ ball (0 : ℂ) 1 ∧ z.2 ∈ ball (0 : ℂ) 1 := by
      rwa [Complex.bidisc_def, Set.mem_prod] at hz
    have hb1 := (one_sub_norm_bounds hz_pair.1).2
    have hnn1 : 0 ≤ 1 - ‖z.1‖ ^ 2 := (one_sub_norm_bounds hz_pair.1).1.trans'
      (sub_nonneg.mpr (mem_ball_zero_iff.mp hz_pair.1).le)
    have hle2 : 1 - ‖z.2‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg ‖z.2‖)
    calc (1 / 2) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2))
        ≤ (1 / 2) * ((1 - ‖z.1‖ ^ 2) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 hnn1) (by norm_num)
      _ ≤ (1 / 2) * (2 * (1 - ‖z.1‖)) := by linarith
      _ = 1 - ‖z.1‖ := by ring
  · have hz_pair : z.1 ∈ ball (0 : ℂ) 1 ∧ z.2 ∈ ball (0 : ℂ) 1 := by
      rwa [Complex.bidisc_def, Set.mem_prod] at hz
    have hb2 := (one_sub_norm_bounds hz_pair.2).2
    have hnn2 : 0 ≤ 1 - ‖z.2‖ ^ 2 := (one_sub_norm_bounds hz_pair.2).1.trans'
      (sub_nonneg.mpr (mem_ball_zero_iff.mp hz_pair.2).le)
    have hle1 : 1 - ‖z.1‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg ‖z.1‖)
    calc (1 / 2) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2))
        ≤ (1 / 2) * (1 * (1 - ‖z.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 hnn2) (by norm_num)
      _ ≤ (1 / 2) * (2 * (1 - ‖z.2‖)) := by linarith
      _ = 1 - ‖z.2‖ := by ring

/-! ### Knese and Twisted-Knese Algebraic Properties -/

private theorem knesePoly_eq_twistedKnesePoly_one :
    knesePoly = twistedKnesePoly 1 1 := by
  simp [knesePoly_def, twistedKnesePoly_def]

/-- For nonzero `A, B : ℂ`, `twistedKnesePoly A B` has bidegree `(1, 1)`. -/
theorem bidegree_twistedKnesePoly {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    bidegree (twistedKnesePoly A B) = (1, 1) := by
  rw [bidegree_def]
  have h2_eq : (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
  have hle0 : (twistedKnesePoly A B).degreeOf 0 ≤ 1 := by
    rw [twistedKnesePoly_def, h2_eq]
    refine (degreeOf_sub_le _ _ 0).trans (max_le ?_ ?_)
    · refine (degreeOf_sub_le _ _ 0).trans (max_le (by simp) ?_)
      refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_self]
    · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_of_ne (by decide)]
      norm_num
  have hle1 : (twistedKnesePoly A B).degreeOf 1 ≤ 1 := by
    rw [twistedKnesePoly_def, h2_eq]
    refine (degreeOf_sub_le _ _ 1).trans (max_le ?_ ?_)
    · refine (degreeOf_sub_le _ _ 1).trans (max_le (by simp) ?_)
      refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_of_ne (by decide)]
      norm_num
    · refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_self]
  have hne0 : (twistedKnesePoly A B).degreeOf 0 ≠ 0 := by
    intro h0
    have heq := evalPair_eq_of_degreeOf_zero_eq_zero h0 1 0 0
    simp only [evalPair_twistedKnesePoly, mul_one, mul_zero, sub_zero] at heq
    exact hA (by linear_combination -heq)
  have hne1 : (twistedKnesePoly A B).degreeOf 1 ≠ 0 := by
    intro h1
    have hd_swap : (swapPoly (twistedKnesePoly A B)).degreeOf 0 = 0 := by
      rw [degreeOf_swapPoly_zero, h1]
    have heq := evalPair_eq_of_degreeOf_zero_eq_zero hd_swap 1 0 0
    simp only [evalPair_swapPoly, Prod.swap_prod_mk, evalPair_twistedKnesePoly, mul_zero,
      mul_one, sub_zero] at heq
    exact hB (by linear_combination -heq)
  exact Prod.ext (by omega) (by omega)

/-- For unimodular `A, B : ℂ`, the reflection polynomial of `twistedKnesePoly A B` is
`2 * X 0 * X 1 - C (conj B) * X 0 - C (conj A) * X 1`. -/
theorem reflectPoly_twistedKnesePoly {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    reflectPoly (twistedKnesePoly A B) =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C ((starRingEnd ℂ) B) * MvPolynomial.X 0 -
        MvPolynomial.C ((starRingEnd ℂ) A) * MvPolynomial.X 1 := by
  have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
  have hB_ne : B ≠ 0 := norm_ne_zero_iff.mp (by rw [hB]; exact one_ne_zero)
  have hdeg := bidegree_twistedKnesePoly hA_ne hB_ne
  rw [bidegree_def, Prod.mk.injEq] at hdeg
  refine eq_of_evalPair_eq_on_open isOpen_openNonzeroAxes nonempty_openNonzeroAxes fun z hz ↦ ?_
  rcases hz with ⟨hz1, hz2⟩
  rw [evalPair_reflectPoly_of_ne_zero (twistedKnesePoly A B) hz1 hz2, hdeg.1, hdeg.2]
  simp only [pow_one, evalPair_twistedKnesePoly, evalPair_sub, evalPair_mul, evalPair_ofNat,
    evalPair_C, evalPair_X_zero, evalPair_X_one, map_sub, map_ofNat, map_mul, map_inv₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  field_simp
  ring

/-- For unimodular `A, B : ℂ`, `twistedKnesePoly A B` is stable on `Complex.bidisc`. -/
theorem isStableOnBidisc_twistedKnesePoly {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    IsStableOnBidisc (twistedKnesePoly A B) := by
  rw [isStableOnBidisc_iff]
  intro z hz1 hz2 h0
  rw [evalPair_twistedKnesePoly] at h0
  have hsum : A * z.1 + B * z.2 = 2 := by linear_combination -h0
  have hlt : ‖A * z.1 + B * z.2‖ < 2 :=
    (norm_add_le _ _).trans_lt (by rw [norm_mul, norm_mul, hA, hB, one_mul, one_mul]; linarith)
  rw [hsum, Complex.norm_ofNat] at hlt
  exact lt_irrefl 2 hlt

/-- For unimodular `A, B : ℂ`, `twistedKnesePoly A B` has a unique zero on
`Complex.distinguishedBoundary`, namely `(conj A, conj B)`. -/
theorem unique_torusZero_twistedKnesePoly {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧
      evalPair (twistedKnesePoly A B) τ = 0 := by
  have hA_mul : A * (starRingEnd ℂ) A = 1 := by rw [Complex.mul_conj', hA]; norm_num
  have hB_mul : B * (starRingEnd ℂ) B = 1 := by rw [Complex.mul_conj', hB]; norm_num
  refine ⟨((starRingEnd ℂ) A, (starRingEnd ℂ) B), ⟨?_, ?_⟩, fun τ ⟨hτ_bd, hτ0⟩ ↦ ?_⟩
  · rw [Complex.mem_distinguishedBoundary_iff]
    simp [hA, hB]
  · rw [evalPair_twistedKnesePoly, hA_mul, hB_mul]
    norm_num
  · rw [Complex.mem_distinguishedBoundary_iff] at hτ_bd
    rw [evalPair_twistedKnesePoly] at hτ0
    let u := A * τ.1
    let v := B * τ.2
    have hu_norm : ‖u‖ = 1 := by simp [u, hA, hτ_bd.1]
    have hv_norm : ‖v‖ = 1 := by simp [v, hB, hτ_bd.2]
    have huv : u + v = 2 := by linear_combination -hτ0
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hv_sq : v.re ^ 2 + v.im ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hre : u.re + v.re = 2 := by simpa using congr_arg Complex.re huv
    have him : u.im + v.im = 0 := by simpa using congr_arg Complex.im huv
    have hure_le : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
    have hvre_le : v.re ≤ 1 := by nlinarith [sq_nonneg v.im]
    have hure_eq : u.re = 1 := by linarith
    have hvre_eq : v.re = 1 := by linarith
    have huim_eq : u.im = 0 := by nlinarith
    have hvim_eq : v.im = 0 := by linarith
    have hu1 : u = 1 := Complex.ext hure_eq huim_eq
    have hv1 : v = 1 := Complex.ext hvre_eq hvim_eq
    have hτ1 : τ.1 = (starRingEnd ℂ) A := by
      calc τ.1 = ((starRingEnd ℂ) A * A) * τ.1 := by rw [mul_comm _ A, hA_mul, one_mul]
        _ = (starRingEnd ℂ) A * u := mul_assoc _ _ _
        _ = (starRingEnd ℂ) A := by rw [hu1, mul_one]
    have hτ2 : τ.2 = (starRingEnd ℂ) B := by
      calc τ.2 = ((starRingEnd ℂ) B * B) * τ.2 := by rw [mul_comm _ B, hB_mul, one_mul]
        _ = (starRingEnd ℂ) B * v := mul_assoc _ _ _
        _ = (starRingEnd ℂ) B := by rw [hv1, mul_one]
    exact Prod.ext hτ1 hτ2

/-- `knesePoly` has bidegree `(1, 1)`. -/
theorem bidegree_knesePoly : bidegree knesePoly = (1, 1) := by
  rw [knesePoly_eq_twistedKnesePoly_one]
  exact bidegree_twistedKnesePoly one_ne_zero one_ne_zero

/-- The reflection polynomial of `knesePoly` is `2 * X 0 * X 1 - X 0 - X 1`. -/
theorem reflectPoly_knesePoly :
    reflectPoly knesePoly =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 - MvPolynomial.X 1 := by
  simpa only [map_ofNat] using Complex.reflection_bidiscExampleDenom

/-- Knese's sum-of-squares identity on `ℂ × ℂ`. -/
theorem knese_sum_of_squares (z : ℂ × ℂ) :
    ‖2 - z.1 - z.2‖ ^ 2 - ‖2 * z.1 * z.2 - z.1 - z.2‖ ^ 2 =
      2 * (1 - ‖z.2‖ ^ 2) * ‖1 - z.1‖ ^ 2 + 2 * (1 - ‖z.1‖ ^ 2) * ‖1 - z.2‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
    Complex.one_im]
  ring

/-- `knesePoly` is stable on `Complex.bidisc`. -/
theorem isStableOnBidisc_knesePoly : IsStableOnBidisc knesePoly :=
  Complex.isStableOnPolydisc_bidiscExampleDenom

/-- `knesePoly` has a unique zero on `Complex.distinguishedBoundary`, namely `(1, 1)`. -/
theorem unique_torusZero_knesePoly :
    ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair knesePoly τ = 0 := by
  rw [knesePoly_eq_twistedKnesePoly_one]
  exact unique_torusZero_twistedKnesePoly (norm_one (α := ℂ)) (norm_one (α := ℂ))

end Papers.arxiv_2509_04366
