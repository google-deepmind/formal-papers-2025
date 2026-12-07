module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_06937.BadlyApproximableCircles
public import Papers.arxiv_2512_06937.MatrixTheorem
import Papers.arxiv_2512_06937.NeatSubsets

/-!
# Generalized Lagrange Theorems and Bounded Partial Quotients for Hermitian Forms

This module formalizes the main consequences of the matrix finiteness theorem for quadratic surds
and roots of Hermitian quadratic polynomials over discrete Euclidean subrings
$\Gamma \le \mathbb{C}$ from S. G. Dani and Ojas Sahasrabudhe, *Continued fraction expansions of
complex numbers, Lagrange's theorem, and badly approximable numbers*
(`Lagrange.tex`, `arXiv:2512.06937v1`), together with the bridge to
circles of badly approximable numbers and concrete Gaussian integer witnesses.

## Main declarations

* `Papers.arxiv_2512_06937.exists_infinite_iter_and_partialQuot_eq_of_isQuadraticSurd`,
  `Papers.arxiv_2512_06937.eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion`,
  `Papers.arxiv_2512_06937.eventuallyPeriodic_of_isQuadraticSurd_partialQuot_cond`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_iff_eventuallyPeriodic_nearestIntAlgorithm`: infinite
  repetition of an
  iterate-partial-quotient pair for general continued fraction expansions of quadratic surds under
  either `iterRadius a z < 1` or monotone denominator norms, eventual periodicity of algorithmic
  expansions, specialization under the partial-quotient growth condition, and the full
  Hurwitz-Lagrange biconditional for `nearestIntAlgorithm`.
* `Papers.arxiv_2512_06937.finite_range_iter_and_partialQuot_of_isQuadraticSurd`: finiteness of
  `Set.range z` and
  `Set.range a` when both `iterRadius a z < 1` and `n ↦ ‖(convDen a n : ℂ)‖` is monotone.
* `Papers.arxiv_2512_06937.eventuallyPeriodic_farthestWithinAlgorithm_of_isQuadraticSurd`:
  eventual periodicity of
  the farthest-within-$r$ continued fraction expansion (`coveringRadius Γ < r < 1`) of any
  quadratic surd.
* `Papers.arxiv_2512_06937.exists_strictMono_convergent_root_or_isBounded_partialQuot`,
  `Papers.arxiv_2512_06937.isBounded_partialQuot_of_hermitianQuadPoly_no_root`: dichotomy for
  monotone-denominator
  continued fraction expansions of roots of Hermitian quadratic polynomials over $\Gamma$ between
  infinitely many convergent roots and bounded partial quotients, and boundedness whenever the
  Hermitian quadratic polynomial has no root in `quotientSubfield Γ`.
* `Papers.arxiv_2512_06937.hermitianPartialQuotBound`,
  `Papers.arxiv_2512_06937.hermitianPartialQuotBound_def`,
  `Papers.arxiv_2512_06937.hermitianPartialQuotBound_nonneg`,
  `Papers.arxiv_2512_06937.norm_partialQuot_le_hermitianPartialQuotBound`,
  `Papers.arxiv_2512_06937.norm_partialQuot_le_hermitianPartialQuotBound_iSup`: explicit
  closed-form bound
  depending solely on $a, b, c$ and a uniform bound $M$ on $\|\delta_n\|$ ($n \ge 1$) controlling
  every partial quotient $\|a_n\|$.
* `Papers.arxiv_2512_06937.isBounded_partialQuot_of_mem_complexCircle_disjoint`,
  `Papers.arxiv_2512_06937.eventuallyPeriodic_nearestIntAlgorithm_sqrt_two_gaussianInt`,
  `Papers.arxiv_2512_06937.isBounded_partialQuot_sqrt_three_gaussianInt`,
  `Papers.arxiv_2512_06937.exists_monotone_isCFExpansion_sqrt_three_gaussianInt`:
  circle-disjointness boundedness
  bridge and concrete Gaussian integer non-vacuity witnesses for $\sqrt{2}$ and $\sqrt{3}$.

## Source correspondence

Coverage of the remaining theorems and remarks of Section 3.2 and Section 3.3 of
`Lagrange.tex` (`arXiv:2512.06937v1`):
* Corollary 3.5 and Corollary 3.5(i) (`lines 435–450`, plus the application of
  Proposition 2.7 noted on `line 342`):
  `Papers.arxiv_2512_06937.exists_infinite_iter_and_partialQuot_eq_of_isQuadraticSurd`,
  `Papers.arxiv_2512_06937.eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion`,
  `Papers.arxiv_2512_06937.eventuallyPeriodic_of_isQuadraticSurd_partialQuot_cond`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_iff_eventuallyPeriodic_nearestIntAlgorithm`.
* Corollary 3.5(ii) (`lines 441–443, 451`):
  `Papers.arxiv_2512_06937.finite_range_iter_and_partialQuot_of_isQuadraticSurd`.
* Farthest-within-$r$ algorithm remark (`lines 459–462`):
  `Papers.arxiv_2512_06937.eventuallyPeriodic_farthestWithinAlgorithm_of_isQuadraticSurd`.
* Corollary 3.9 and Remark 3.10
  (`lines 472–498`):
  `Papers.arxiv_2512_06937.exists_strictMono_convergent_root_or_isBounded_partialQuot`,
  `Papers.arxiv_2512_06937.isBounded_partialQuot_of_hermitianQuadPoly_no_root`,
  `Papers.arxiv_2512_06937.hermitianPartialQuotBound`,
  `Papers.arxiv_2512_06937.norm_partialQuot_le_hermitianPartialQuotBound`,
  `Papers.arxiv_2512_06937.norm_partialQuot_le_hermitianPartialQuotBound_iSup`.
* Bridge to Section 3.4 circles (`lines 503–505, 518`):
  `Papers.arxiv_2512_06937.isBounded_partialQuot_of_mem_complexCircle_disjoint`,
  `Papers.arxiv_2512_06937.isBounded_partialQuot_sqrt_three_gaussianInt`,
  `Papers.arxiv_2512_06937.exists_monotone_isCFExpansion_sqrt_three_gaussianInt`.

## Formalization Notes

None beyond the minor Remark 3.8 circle-denominator typographical slip (`a` vs `a^2` on `line 469`)
already documented and repaired in `SigmaForms.lean` and `MatrixTheorem.lean`.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

/-! ### 1. Generalized Lagrange theorems for quadratic surds -/

private lemma exists_infinite_fiber_of_mapsTo_finite {α β : Type*} {N : Set α} {T : Set β}
    {f : α → β} (hN : N.Infinite) (hT : T.Finite) (hmaps : Set.MapsTo f N T) :
    ∃ y ∈ T, {x ∈ N | f x = y}.Infinite := by
  by_contra! hfin
  have hsub : N ⊆ ⋃ y ∈ T, {x ∈ N | f x = y} := fun x hx ↦
    Set.mem_biUnion (hmaps hx) ⟨hx, rfl⟩
  exact hN ((hT.biUnion hfin).subset hsub)

section QuadraticSurds

variable {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]

/-- If $z_0$ is a quadratic surd with respect to a discrete Euclidean subring $\Gamma \le
\mathbb{C}$ and $(a, z)$ is a continued fraction expansion of $z_0$ such that either
`iterRadius a z < 1` or `n ↦ ‖(convDen a n : ℂ)‖` is monotone, then there exist
$\zeta \notin \mathrm{quotientSubfield}\,\Gamma$ and $a_0 \in \Gamma$ such that $z_n = \zeta$ and
$a_n = a_0$ for infinitely many $n \ge 1$. -/
theorem exists_infinite_iter_and_partialQuot_eq_of_isQuadraticSurd {z₀ : ℂ} {a : ℕ → Γ}
    {z : ℕ → ℂ} (hz : IsQuadraticSurd Γ z₀) (hcf : IsCFExpansion z₀ a z)
    (hcond : iterRadius a z < 1 ∨ Monotone fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) :
    ∃ ζ ∉ quotientSubfield Γ, ∃ a₀ : Γ, {n : ℕ | 1 ≤ n ∧ z n = ζ ∧ a n = a₀}.Infinite := by
  have hex_neat : ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N := by
    rcases hcond with hrad | hmono
    · exact exists_infinite_isNeatSubset_of_iterRadius_lt_one hcf hrad
    · exact exists_infinite_isNeatSubset_of_norm_convDen_mono hcf
        ((monotone_norm_convDen_iff a).mp hmono)
  obtain ⟨N, hN_inf, hN⟩ := hex_neat
  obtain ⟨hZ_fin, hA_fin⟩ := finite_iter_and_partialQuot_of_isNeatSubset hz hcf hN
  let T : Set (ℂ × Γ) := ((fun n ↦ z (n + 1)) '' N) ×ˢ ((fun n ↦ a (n + 1)) '' N)
  have hmaps : Set.MapsTo (fun n : ℕ ↦ (z (n + 1), a (n + 1))) N T := fun n hn ↦
    ⟨⟨n, hn, rfl⟩, ⟨n, hn, rfl⟩⟩
  obtain ⟨⟨ζ, a₀⟩, ⟨⟨n₁, -, hn₁_eq⟩, -⟩, hfib_inf⟩ :=
    exists_infinite_fiber_of_mapsTo_finite hN_inf (hZ_fin.prod hA_fin) hmaps
  have hζ_not_mem : ζ ∉ quotientSubfield Γ := by
    have hn₁_eq' : z (n₁ + 1) = ζ := hn₁_eq
    exact hn₁_eq' ▸ hcf.iter_not_mem_quotientSubfield (n₁ + 1)
  refine ⟨ζ, hζ_not_mem, a₀, (hfib_inf.image Nat.succ_injective.injOn).mono ?_⟩
  rintro _ ⟨n, ⟨-, hpair⟩, rfl⟩
  exact ⟨Nat.le_add_left 1 n, (Prod.ext_iff.mp hpair).1, (Prod.ext_iff.mp hpair).2⟩

/-- Every algorithmic continued fraction expansion $(a, z)$ of a quadratic surd $z_0$ over a
discrete Euclidean subring $\Gamma \le \mathbb{C}$ satisfying either `iterRadius a z < 1` or
monotonicity of `n ↦ ‖(convDen a n : ℂ)‖` is eventually periodic. -/
theorem eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion {z₀ : ℂ} {f : ℂ → Γ}
    {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsQuadraticSurd Γ z₀)
    (halg : IsAlgorithmicCFExpansion z₀ f a z)
    (hcond : iterRadius a z < 1 ∨ Monotone fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) :
    ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀, a (n + k) = a n := by
  obtain ⟨ζ, -, a₀, hinf⟩ :=
    exists_infinite_iter_and_partialQuot_eq_of_isQuadraticSurd hz halg.isCFExpansion hcond
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  obtain ⟨n₁, hn₁, hlt⟩ := Set.infinite_iff_exists_gt.mp hinf n₀
  let k : ℕ := n₁ - n₀
  have hz_base : z (n₀ + k) = z n₀ := by rw [show n₀ + k = n₁ by omega, hn₁.2.1, hn₀.2.1]
  have hz_per : ∀ m : ℕ, z (n₀ + m + k) = z (n₀ + m) := fun m ↦ by
    induction m with
    | zero => simpa only [Nat.add_zero] using hz_base
    | succ m ih =>
      have ha_eq : a (n₀ + m + k) = a (n₀ + m) := by
        rw [halg.partialQuot_eq, halg.partialQuot_eq, ih]
      rw [show n₀ + (m + 1) + k = (n₀ + m + k) + 1 by omega,
        show n₀ + (m + 1) = (n₀ + m) + 1 by omega,
        halg.isCFExpansion.isIterationSeq.succ_eq, halg.isCFExpansion.isIterationSeq.succ_eq,
        ih, ha_eq]
  refine ⟨n₀, k, by omega, fun n hn ↦ ?_⟩
  rw [halg.partialQuot_eq, halg.partialQuot_eq,
    show z (n + k) = z n by simpa only [Nat.add_sub_of_le hn] using hz_per (n - n₀)]

/-- Every algorithmic continued fraction expansion $(a, z)$ of a quadratic surd $z_0$ over a
discrete Euclidean subring $\Gamma \le \mathbb{C}$ whose partial quotients satisfy $\|a_n\| > 1$,
$\|a_{n+1}\| = \sqrt{2} \implies \|a_n + \overline{a_{n+1}}\| \ge 2$, and
$\|a_{n+1}\| = \sqrt{3} \implies \|2 a_n + \overline{a_{n+1}}\| \ge 3$ for all $n \ge 1$ is
eventually periodic. -/
theorem eventuallyPeriodic_of_isQuadraticSurd_partialQuot_cond {z₀ : ℂ} {f : ℂ → Γ}
    {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsQuadraticSurd Γ z₀)
    (halg : IsAlgorithmicCFExpansion z₀ f a z)
    (hgt : ∀ n : ℕ, 1 ≤ n → 1 < ‖(a n : ℂ)‖)
    (hsqrt2 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 2 →
      2 ≤ ‖(a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖)
    (hsqrt3 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 3 →
      3 ≤ ‖2 * (a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖) :
    ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀, a (n + k) = a n :=
  eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion hz halg
    (Or.inr (strictMono_norm_convDen_of_partialQuot_cond hgt hsqrt2 hsqrt3).monotone)

/-- Hurwitz-Lagrange theorem for the nearest-integer continued fraction algorithm over any discrete
Euclidean subring $\Gamma \le \mathbb{C}$: a complex number $z_0 \notin \mathrm{quotientSubfield}\,
\Gamma$ is a quadratic surd with respect to $\Gamma$ if and only if its nearest-integer partial
quotient sequence is eventually periodic. -/
theorem isQuadraticSurd_iff_eventuallyPeriodic_nearestIntAlgorithm {z₀ : ℂ}
    (hz₀ : z₀ ∉ quotientSubfield Γ) :
    IsQuadraticSurd Γ z₀ ↔
      ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀,
        algPartialQuot z₀ (nearestIntAlgorithm Γ) (n + k) =
          algPartialQuot z₀ (nearestIntAlgorithm Γ) n := by
  have halg := isAlgorithmicCFExpansion_algPartialQuot hz₀ (isCFAlgorithm_nearestIntAlgorithm Γ)
  exact ⟨fun hz ↦ eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion hz halg
      (Or.inl (iterRadius_nearestIntAlgorithm_lt_one halg)),
    isQuadraticSurd_of_eventuallyPeriodic halg.isCFExpansion⟩

/-- If $z_0$ is a quadratic surd with respect to a discrete Euclidean subring $\Gamma \le
\mathbb{C}$ and $(a, z)$ is a continued fraction expansion of $z_0$ satisfying both
`iterRadius a z < 1` and monotonicity of `n ↦ ‖(convDen a n : ℂ)‖`, then both `Set.range z` and
`Set.range a` are finite. -/
theorem finite_range_iter_and_partialQuot_of_isQuadraticSurd {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsQuadraticSurd Γ z₀) (hcf : IsCFExpansion z₀ a z) (hrad : iterRadius a z < 1)
    (hmono : Monotone fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) :
    (Set.range z).Finite ∧ (Set.range a).Finite := by
  let N : Set ℕ := {n : ℕ | 1 ≤ n}
  have hN : IsNeatSubset a z N :=
    hcf.isIterationSeq.isNeatSubset_iff_exists_lt_one.mpr
      ⟨fun _ hn ↦ hn,
        ⟨iterRadius a z, hrad, fun _ hn ↦ hcf.isIterationSeq.norm_sub_le_iterRadius hn⟩,
        fun n hn ↦ (monotone_norm_convDen_iff a).mp hmono n hn⟩
  obtain ⟨hZ_fin, hA_fin⟩ := finite_iter_and_partialQuot_of_isNeatSubset hz hcf hN
  refine ⟨((hZ_fin.insert (z 1)).insert (z 0)).subset ?_,
    ((hA_fin.insert (a 1)).insert (a 0)).subset ?_⟩
  · rintro _ ⟨m, rfl⟩
    rcases m with _ | _ | k
    · exact Set.mem_insert (z 0) _
    · exact Set.mem_insert_of_mem (z 0) (Set.mem_insert (z 1) _)
    · exact Set.mem_insert_of_mem (z 0)
        (Set.mem_insert_of_mem (z 1) ⟨k + 1, Nat.le_add_left 1 k, rfl⟩)
  · rintro _ ⟨m, rfl⟩
    rcases m with _ | _ | k
    · exact Set.mem_insert (a 0) _
    · exact Set.mem_insert_of_mem (a 0) (Set.mem_insert (a 1) _)
    · exact Set.mem_insert_of_mem (a 0)
        (Set.mem_insert_of_mem (a 1) ⟨k + 1, Nat.le_add_left 1 k, rfl⟩)

/-- For any radius $r$ satisfying `coveringRadius Γ < r < 1`, the continued fraction expansion of
any quadratic surd $z_0$ generated by `farthestWithinAlgorithm Γ r hr₀` is eventually periodic. -/
theorem eventuallyPeriodic_farthestWithinAlgorithm_of_isQuadraticSurd {r : ℝ} {z₀ : ℂ}
    (hr₀ : coveringRadius Γ < r) (hr₁ : r < 1) (hz : IsQuadraticSurd Γ z₀) :
    ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀,
      algPartialQuot z₀ (farthestWithinAlgorithm Γ r hr₀) (n + k) =
        algPartialQuot z₀ (farthestWithinAlgorithm Γ r hr₀) n := by
  have hz₀ : z₀ ∉ quotientSubfield Γ := (isQuadraticSurd_iff.mp hz).1
  have halg := isAlgorithmicCFExpansion_algPartialQuot hz₀
    (isCFAlgorithm_farthestWithinAlgorithm Γ hr₀ hr₁.le)
  have hrad : iterRadius (algPartialQuot z₀ (farthestWithinAlgorithm Γ r hr₀))
      (algIterSeq z₀ (farthestWithinAlgorithm Γ r hr₀)) < 1 :=
    iterRadius_lt_one_of_fundamentalSet_subset_ball halg hr₁
      (fun ζ _ ↦ norm_sub_farthestWithinAlgorithm_lt Γ hr₀ ζ)
  exact eventuallyPeriodic_of_isQuadraticSurd_isAlgorithmicCFExpansion hz halg (Or.inl hrad)

end QuadraticSurds

/-! ### 2. Bounded partial quotients for roots of Hermitian quadratic polynomials -/

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ k : ℕ, nk k ∈ S := by
  have hex : ∀ m : ℕ, ∃ n : ℕ, n ∈ S ∧ m < n := fun m ↦ Set.infinite_iff_exists_gt.mp hS m
  let nk : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex prev).choose
  refine ⟨nk, strictMono_nat_of_lt_succ fun k ↦ (hex (nk k)).choose_spec.2, fun k ↦ ?_⟩
  induction k with
  | zero => exact (hex 0).choose_spec.1
  | succ k _ => exact (hex (nk k)).choose_spec.1

private lemma diag_im_eq_zero_of_isSigmaSymm_starRingEnd {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsSigmaSymm (starRingEnd ℂ) Y) (i : Fin 2) :
    (Y i i).im = 0 := by
  have hsymm := isSigmaSymm_iff.mp hY
  have hconj : starRingEnd ℂ (Y i i) = Y i i :=
    (congr_fun (congr_fun hsymm.symm i) i).trans (Matrix.transpose_apply Y i i)
  exact conj_eq_iff_im.mp hconj

private lemma sigmaForm_starRingEnd_eq_hermitianQuadPoly {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsSigmaSymm (starRingEnd ℂ) Y) (w : ℂ) :
    sigmaForm (starRingEnd ℂ) Y w 1 = hermitianQuadPoly (Y 0 0) (Y 0 1) (Y 1 1) w := by
  rw [sigmaForm_def, hermitianQuadPoly_def, hY.apply_one_zero, map_one, mul_one]
  ring

private noncomputable def hermitianMatrixRadius (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖Y 0 1 / Y 0 0‖ + Real.sqrt ((‖Y 0 1‖ ^ 2 - (Y 0 0).re * (Y 1 1).re) / (Y 0 0).re ^ 2)

private lemma norm_le_hermitianMatrixRadius {Y : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (hY : IsSigmaSymm (starRingEnd ℂ) Y) (h00 : Y 0 0 ≠ 0)
    (hw : sigmaForm (starRingEnd ℂ) Y w 1 = 0) :
    ‖w‖ ≤ hermitianMatrixRadius Y := by
  rw [sigmaForm_starRingEnd_eq_hermitianQuadPoly hY w] at hw
  exact norm_le_of_hermitianQuadPoly_eq_zero
    (diag_im_eq_zero_of_isSigmaSymm_starRingEnd hY 0)
    (diag_im_eq_zero_of_isSigmaSymm_starRingEnd hY 1) h00 hw

/-- Explicit closed-form upper bound depending solely on $a, b, c \in \mathbb{C}$ and a uniform
relative-error bound $M \in \mathbb{R}$, controlling $\|a_n\|$ for all $n \in \mathbb{N}$ along any
monotone-denominator continued fraction expansion of a root of a $K$-rootless Hermitian quadratic
polynomial $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$. -/
noncomputable def hermitianPartialQuotBound (a b c : ℂ) (M : ℝ) : ℝ :=
  let r₀ := 2 * ‖b‖ + Real.sqrt (‖a‖ * ‖c‖)
  let r₁ := ‖a‖ * (2 * r₀ + 1) + 2 * ‖b‖
  let B := sigmaCongrEntryBound (twoByTwo a b (starRingEnd ℂ b) c) M
  max (r₀ + 1) (max (r₁ + 1) (3 * B + 1))

/-- Definitional equation for `hermitianPartialQuotBound`. -/
theorem hermitianPartialQuotBound_def (a b c : ℂ) (M : ℝ) :
    hermitianPartialQuotBound a b c M =
      max (2 * ‖b‖ + Real.sqrt (‖a‖ * ‖c‖) + 1)
        (max (‖a‖ * (2 * (2 * ‖b‖ + Real.sqrt (‖a‖ * ‖c‖)) + 1) + 2 * ‖b‖ + 1)
          (3 * sigmaCongrEntryBound (twoByTwo a b (starRingEnd ℂ b) c) M + 1)) := by
  rfl

/-- `hermitianPartialQuotBound` is always nonnegative. -/
theorem hermitianPartialQuotBound_nonneg (a b c : ℂ) (M : ℝ) :
    0 ≤ hermitianPartialQuotBound a b c M :=
  le_trans (by positivity) (le_max_left _ _)

private lemma norm_hermitianQuadPoly_sub_le (a b c u v : ℂ) :
    ‖hermitianQuadPoly a b c u - hermitianQuadPoly a b c v‖ ≤
      (‖a‖ * (‖u‖ + ‖v‖) + 2 * ‖b‖) * ‖v - u‖ := by
  have hid : hermitianQuadPoly a b c u - hermitianQuadPoly a b c v =
      (a * u + b) * starRingEnd ℂ (u - v) +
        (a * starRingEnd ℂ v + starRingEnd ℂ b) * (u - v) := by
    rw [hermitianQuadPoly_def, hermitianQuadPoly_def, map_sub]; ring
  have h1 : ‖a * u + b‖ ≤ ‖a‖ * ‖u‖ + ‖b‖ := by
    simpa only [norm_mul] using norm_add_le (a * u) b
  have h2 : ‖a * starRingEnd ℂ v + starRingEnd ℂ b‖ ≤ ‖a‖ * ‖v‖ + ‖b‖ := by
    simpa only [norm_mul, norm_conj] using norm_add_le (a * starRingEnd ℂ v) (starRingEnd ℂ b)
  rw [hid]
  calc ‖(a * u + b) * starRingEnd ℂ (u - v) + (a * starRingEnd ℂ v + starRingEnd ℂ b) * (u - v)‖
      ≤ ‖(a * u + b) * starRingEnd ℂ (u - v)‖ +
          ‖(a * starRingEnd ℂ v + starRingEnd ℂ b) * (u - v)‖ := norm_add_le _ _
    _ = (‖a * u + b‖ + ‖a * starRingEnd ℂ v + starRingEnd ℂ b‖) * ‖v - u‖ := by
        rw [norm_mul, norm_mul, norm_conj, norm_sub_rev u v]; ring
    _ ≤ (‖a‖ * ‖u‖ + ‖b‖ + (‖a‖ * ‖v‖ + ‖b‖)) * ‖v - u‖ :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _)
    _ = (‖a‖ * (‖u‖ + ‖v‖) + 2 * ‖b‖) * ‖v - u‖ := by ring

section HermitianForms

variable {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]

private lemma hermitianMatrix_mem_subringMatrixAddSubgroup (a_coeff b_coeff c_coeff : Γ) :
    twoByTwo (a_coeff : ℂ) (b_coeff : ℂ) (starRingEnd ℂ (b_coeff : ℂ)) (c_coeff : ℂ) ∈
      subringMatrixAddSubgroup Γ := by
  rw [mem_subringMatrixAddSubgroup_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, twoByTwo_zero_zero,
    twoByTwo_zero_one, twoByTwo_one_zero, twoByTwo_one_one]
  · exact a_coeff.2
  · exact b_coeff.2
  · exact star_mem Γ b_coeff.2
  · exact c_coeff.2

private lemma sigmaCongr_cfMatrix_zero_zero_ne_zero {a_coeff b_coeff c_coeff : Γ} {z₀ : ℂ}
    {a : ℕ → Γ} {z : ℕ → ℂ} (hcf : IsCFExpansion z₀ a z) {n : ℕ}
    (hne : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ)
      ((↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)) ≠ 0) :
    sigmaCongr (starRingEnd ℂ) (cfMatrix a n)
      (twoByTwo (a_coeff : ℂ) (b_coeff : ℂ)
        (starRingEnd ℂ (b_coeff : ℂ)) (c_coeff : ℂ)) 0 0 ≠ 0 := fun h00 ↦ by
  rw [sigmaCongr_zero_zero, cfMatrix_zero_zero, cfMatrix_one_zero,
    sigmaForm_eq_zero_iff_div_one (hcf.coe_convDen_ne_zero n),
    ← hermitianQuadPoly_eq_sigmaForm] at h00
  exact hne h00

private lemma leading_ne_zero_of_hermitianQuadPoly_no_root {a_coeff b_coeff c_coeff : Γ} {z₀ : ℂ}
    (hc_im : (c_coeff : ℂ).im = 0)
    (hz₀ : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) z₀ = 0)
    (hno_root : ∀ w ∈ quotientSubfield Γ,
      hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) w ≠ 0) :
    a_coeff ≠ 0 := by
  intro ha0
  have ha_coe : (a_coeff : ℂ) = 0 := by simp [ha0]
  rw [ha_coe] at hz₀ hno_root
  by_cases hb0 : (b_coeff : ℂ) = 0
  · rw [hb0, hermitianQuadPoly_def, map_zero] at hz₀
    have hc0 : (c_coeff : ℂ) = 0 := by linear_combination hz₀
    refine hno_root 0 (quotientSubfield Γ).zero_mem ?_
    rw [hb0, hc0, hermitianQuadPoly_def, map_zero]
    ring
  · let b : ℂ := (b_coeff : ℂ)
    let c : ℂ := (c_coeff : ℂ)
    have hconj_b_ne : starRingEnd ℂ b ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hb0
    have hconj_c : starRingEnd ℂ c = c := conj_eq_iff_im.mpr hc_im
    let w : ℂ := -(c * b) / (2 * (b * starRingEnd ℂ b))
    have hw_mem : w ∈ quotientSubfield Γ := by
      have hb_K : b ∈ quotientSubfield Γ := coe_mem_quotientSubfield Γ b_coeff
      have hc_K : c ∈ quotientSubfield Γ := coe_mem_quotientSubfield Γ c_coeff
      have hcb_K : starRingEnd ℂ b ∈ quotientSubfield Γ :=
        coe_mem_quotientSubfield Γ ⟨starRingEnd ℂ b, star_mem Γ b_coeff.2⟩
      exact (quotientSubfield Γ).div_mem
        ((quotientSubfield Γ).neg_mem ((quotientSubfield Γ).mul_mem hc_K hb_K))
        ((quotientSubfield Γ).mul_mem (ofNat_mem (quotientSubfield Γ) 2)
          ((quotientSubfield Γ).mul_mem hb_K hcb_K))
    refine hno_root w hw_mem ?_
    have hconj_w : starRingEnd ℂ w = -(c * starRingEnd ℂ b) / (2 * (b * starRingEnd ℂ b)) := by
      dsimp only [w]
      rw [map_div₀, map_neg, map_mul, map_mul, map_mul, map_ofNat, starRingEnd_self_apply, hconj_c]
      ring
    rw [hermitianQuadPoly_def, hconj_w]
    dsimp only [w, b, c]; field_simp [hb0, hconj_b_ne]; ring

/-- Dichotomy for continued fraction expansions of roots of Hermitian quadratic polynomials over a
discrete Euclidean subring $\Gamma \le \mathbb{C}$: if $a, b, c \in \Gamma$ satisfy
$\mathrm{Im}(a) = \mathrm{Im}(c) = 0$, $z_0 \in \mathbb{C}$ is a root of
$P(\zeta) = a \zeta \bar{\zeta} + b \bar{\zeta} + \bar{b} \zeta + c$, and $(a_n, z_n)$ is a
continued fraction expansion of $z_0$ over $\Gamma$ with $\|q_{n-1}\| \le \|q_n\|$ for all
$n \ge 1$, then either there exists a strictly increasing sequence $(n_k)$ in $\mathbb{N}_{\ge 1}$
with $P(p_{n_k} / q_{n_k}) = 0$ for all $k$, or the partial quotients $\{a_n \mid n \in
\mathbb{N}\}$ form a bounded subset of $\mathbb{C}$. -/
theorem exists_strictMono_convergent_root_or_isBounded_partialQuot {a_coeff b_coeff c_coeff : Γ}
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (ha_im : (a_coeff : ℂ).im = 0) (hc_im : (c_coeff : ℂ).im = 0)
    (hz₀ : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) z₀ = 0)
    (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    (∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ k : ℕ, 1 ≤ nk k ∧
      hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ)
        ((↑(convNum a (nk k)) : ℂ) / (↑(convDen a (nk k)) : ℂ)) = 0) ∨
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
  refine or_iff_not_imp_left.mpr fun hnot_seq ↦ ?_
  let R_set : Set ℕ := {n : ℕ | 1 ≤ n ∧
    hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ)
      ((↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)) = 0}
  have hR_fin : R_set.Finite := by
    by_contra hR_inf; exact hnot_seq (exists_strictMono_of_infinite (Set.not_finite.mp hR_inf))
  obtain ⟨N₀, hN₀⟩ := hR_fin.bddAbove
  let n' : ℕ := N₀ + 1
  have hno_root_ge : ∀ n ≥ n', hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ)
      ((↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)) ≠ 0 := fun n hn hroot ↦ by
    have := hN₀ ⟨by omega, hroot⟩; omega
  let X : Matrix (Fin 2) (Fin 2) ℂ :=
    twoByTwo (a_coeff : ℂ) (b_coeff : ℂ) (starRingEnd ℂ (b_coeff : ℂ)) (c_coeff : ℂ)
  have hX_symm := isSigmaSymm_hermitianMatrix ha_im hc_im (b_coeff : ℂ)
  have hf_z0 : sigmaForm (starRingEnd ℂ) X z₀ 1 = 0 :=
    (hermitianQuadPoly_eq_sigmaForm _ _ _ z₀).symm.trans hz₀
  have hzero := isNontrivialSigmaZero_iff.mpr
    ⟨one_ne_zero, by simpa only [div_one] using hcf.not_mem_quotientSubfield, hf_z0⟩
  have hX_mem := subringMatrixAddSubgroup_le_invScaleMatrixAddSubgroup Γ Nat.one_pos
    (hermitianMatrix_mem_subringMatrixAddSubgroup a_coeff b_coeff c_coeff)
  obtain ⟨α, hα1, -⟩ := exists_gt_one_infinite_iter_norm hcf.isIterationSeq
  let N : Set ℕ := {n : ℕ | n' ≤ n ∧ α < ‖z (n + 1)‖}
  have hN : IsNeatSubset a z N := by
    rw [hcf.isIterationSeq.isNeatSubset_iff_exists_lt_one]
    refine ⟨fun n hn ↦ by have := hn.1; omega, ⟨α⁻¹, inv_lt_one_of_one_lt₀ hα1, fun n hn ↦ ?_⟩,
      fun n hn ↦ hmono n (by have := hn.1; omega)⟩
    have hinv : ‖z n - (a n : ℂ)‖ = ‖z (n + 1)‖⁻¹ := by
      rw [hcf.isIterationSeq.succ_eq n, norm_inv, inv_inv]
    exact hinv ▸ inv_anti₀ (zero_lt_one.trans hα1) hn.2.le
  have hM_fin := finite_sigmaCongr_cfMatrix_of_isNeatSubset isConjOrId_starRingEnd hX_symm hzero
    (by simpa only [div_one] using hcf) hN hX_mem
  obtain ⟨C₁, hC₁⟩ := (hM_fin.image hermitianMatrixRadius).bddAbove
  obtain ⟨C₀, hC₀⟩ := ((Set.finite_le_nat n').image fun m ↦ ‖z m‖).bddAbove
  let B_all : ℝ := max C₀ (max C₁ α)
  have hz_bound : ∀ m : ℕ, ‖z m‖ ≤ B_all := fun m ↦ by
    by_cases hm : m ≤ n'
    · exact (hC₀ ⟨m, hm, rfl⟩).trans (le_max_left _ _)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
      have hn' : n' ≤ n := by omega
      by_cases hnN : n ∈ N
      · let Y := sigmaCongr (starRingEnd ℂ) (cfMatrix a n) X
        have hY_symm := hX_symm.sigmaCongr isConjOrId_starRingEnd (cfMatrix a n)
        have hY00 := sigmaCongr_cfMatrix_zero_zero_ne_zero hcf (hno_root_ge n hn')
        have hroot := (sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix X (starRingEnd ℂ) hcf n).mp hf_z0
        exact ((norm_le_hermitianMatrixRadius hY_symm hY00 hroot).trans
          (hC₁ ⟨Y, ⟨n, hnN, rfl⟩, rfl⟩)).trans ((le_max_left C₁ α).trans (le_max_right C₀ _))
      · exact (not_lt.mp fun hgt ↦ hnN ⟨hn', hgt⟩).trans
          ((le_max_right C₁ α).trans (le_max_right C₀ _))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨B_all + 1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (hcf.isIterationSeq.norm_partialQuot_le m).trans (add_le_add (hz_bound m) le_rfl)

/-- If a Hermitian quadratic polynomial $P(\zeta) = a \zeta \bar{\zeta} + b \bar{\zeta} + \bar{b}
\zeta + c$ with $a, b, c \in \Gamma$ and $\mathrm{Im}(a) = \mathrm{Im}(c) = 0$ has no root in
`quotientSubfield Γ`, then for any root $z_0$ of $P$ and any continued fraction expansion $(a, z)$
of $z_0$ over $\Gamma$ with $\|q_{n-1}\| \le \|q_n\|$ for all $n \ge 1$, the partial quotients
$\{a_n \mid n \in \mathbb{N}\}$ are bounded in $\mathbb{C}$. -/
theorem isBounded_partialQuot_of_hermitianQuadPoly_no_root {a_coeff b_coeff c_coeff : Γ} {z₀ : ℂ}
    {a : ℕ → Γ} {z : ℕ → ℂ}
    (ha_im : (a_coeff : ℂ).im = 0) (hc_im : (c_coeff : ℂ).im = 0)
    (hz₀ : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) z₀ = 0)
    (hno_root : ∀ w ∈ quotientSubfield Γ,
      hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) w ≠ 0)
    (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
  rcases exists_strictMono_convergent_root_or_isBounded_partialQuot ha_im hc_im hz₀ hcf hmono with
    ⟨nk, -, hnk⟩ | hbdd
  · exfalso
    have hmem : (↑(convNum a (nk 0)) : ℂ) / (↑(convDen a (nk 0)) : ℂ) ∈ quotientSubfield Γ :=
      mem_quotientSubfield_iff.mpr
        ⟨convNum a (nk 0), convDen a (nk 0), hcf.convDen_ne_zero (nk 0), rfl⟩
    exact hno_root _ hmem (hnk 0).2
  · exact hbdd

/-- Quantitative uniform partial-quotient bound for $K$-rootless Hermitian quadratic polynomials:
under the hypotheses of `isBounded_partialQuot_of_hermitianQuadPoly_no_root`, if
$\|\delta_n\| \le M$ for all $n \ge 1$, then every partial quotient satisfies
$\|a_n\| \le \mathrm{hermitianPartialQuotBound}\,a\,b\,c\,M$ (a bound depending solely on $a, b, c$
and $M$). -/
theorem norm_partialQuot_le_hermitianPartialQuotBound {a_coeff b_coeff c_coeff : Γ} {z₀ : ℂ}
    {a : ℕ → Γ} {z : ℕ → ℂ} {M : ℝ}
    (ha_im : (a_coeff : ℂ).im = 0) (hc_im : (c_coeff : ℂ).im = 0)
    (hz₀ : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) z₀ = 0)
    (hno_root : ∀ w ∈ quotientSubfield Γ,
      hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) w ≠ 0)
    (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖)
    (hM : ∀ n : ℕ, 1 ≤ n → ‖relError z₀ a n‖ ≤ M) (n : ℕ) :
    ‖(a n : ℂ)‖ ≤ hermitianPartialQuotBound (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) M := by
  let A : ℂ := (a_coeff : ℂ); let B : ℂ := (b_coeff : ℂ); let C : ℂ := (c_coeff : ℂ)
  let X : Matrix (Fin 2) (Fin 2) ℂ := twoByTwo A B (starRingEnd ℂ B) C
  let r₀ : ℝ := 2 * ‖B‖ + Real.sqrt (‖A‖ * ‖C‖)
  let r₁ : ℝ := ‖A‖ * (2 * r₀ + 1) + 2 * ‖B‖
  let B_mat : ℝ := sigmaCongrEntryBound X M
  have hA_ge_one : 1 ≤ ‖A‖ :=
    one_le_norm_of_ne_zero (leading_ne_zero_of_hermitianQuadPoly_no_root hc_im hz₀ hno_root)
  have hf_z0 : sigmaForm (starRingEnd ℂ) X z₀ 1 = 0 := by
    rwa [← hermitianQuadPoly_eq_sigmaForm]
  have hz₀_le : ‖z₀‖ ≤ r₀ := by
    have hmul := norm_mul_root_le_of_sigmaForm_zero isConjOrId_starRingEnd hf_z0
    simp only [X, twoByTwo_zero_zero, twoByTwo_zero_one, twoByTwo_one_zero,
      twoByTwo_one_one, norm_mul, norm_conj] at hmul
    have h1 : ‖z₀‖ ≤ ‖A‖ * ‖z₀‖ := le_mul_of_one_le_left (norm_nonneg z₀) hA_ge_one
    dsimp only [r₀]; linarith
  have ha0_le : ‖(a 0 : ℂ)‖ ≤ r₀ + 1 := by
    have h0 := hcf.isIterationSeq.norm_partialQuot_le 0
    rw [hcf.zero_eq] at h0; linarith
  rcases n with _ | _ | k
  · exact ha0_le.trans (le_max_left _ _)
  · let val₀ : ℂ := hermitianQuadPoly A B C (a 0 : ℂ)
    have hval₀_mem : val₀ ∈ Γ := by
      dsimp only [val₀]; rw [hermitianQuadPoly_def]
      exact Γ.add_mem (Γ.add_mem (Γ.add_mem
        (Γ.mul_mem (Γ.mul_mem a_coeff.2 (a 0).2) (star_mem Γ (a 0).2))
        (Γ.mul_mem b_coeff.2 (star_mem Γ (a 0).2)))
        (Γ.mul_mem (star_mem Γ b_coeff.2) (a 0).2)) c_coeff.2
    have hval₀_ne : (⟨val₀, hval₀_mem⟩ : Γ) ≠ 0 := fun h0 ↦
      hno_root (a 0 : ℂ) (coe_mem_quotientSubfield Γ (a 0)) (congrArg Subtype.val h0)
    have hval₀_ge : 1 ≤ ‖val₀‖ := one_le_norm_of_ne_zero hval₀_ne
    have hval₀_up : ‖val₀‖ ≤ r₁ * ‖z₀ - (a 0 : ℂ)‖ := by
      have hsub := norm_hermitianQuadPoly_sub_le A B C (a 0 : ℂ) z₀
      rw [hz₀, sub_zero] at hsub
      refine hsub.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      dsimp only [r₁]; nlinarith [norm_nonneg A]
    have hz1_mul : ‖z₀ - (a 0 : ℂ)‖ * ‖z 1‖ = 1 := by
      rw [hcf.isIterationSeq.succ_eq 0, hcf.zero_eq, norm_inv]
      exact mul_inv_cancel₀
        (norm_ne_zero_iff.mpr (hcf.zero_eq ▸ hcf.isIterationSeq.sub_ne_zero 0))
    have hz1_le : ‖z 1‖ ≤ r₁ := by
      calc ‖z 1‖ = 1 * ‖z 1‖ := (one_mul _).symm
        _ ≤ (r₁ * ‖z₀ - (a 0 : ℂ)‖) * ‖z 1‖ :=
            mul_le_mul_of_nonneg_right (hval₀_ge.trans hval₀_up) (norm_nonneg _)
        _ = r₁ := by rw [mul_assoc, hz1_mul, mul_one]
    exact ((hcf.isIterationSeq.norm_partialQuot_le 1).trans (add_le_add hz1_le le_rfl)).trans
      ((le_max_left (r₁ + 1) _).trans (le_max_right (r₀ + 1) _))
  · let m : ℕ := k + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 k
    have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl)
    have hX_symm : IsSigmaSymm (starRingEnd ℂ) X := isSigmaSymm_hermitianMatrix ha_im hc_im B
    let Y : Matrix (Fin 2) (Fin 2) ℂ := sigmaCongr (starRingEnd ℂ) (cfMatrix a m) X
    have hq0 : 1 ≤ ‖cfMatrix a m 1 0‖ :=
      cfMatrix_one_zero a m ▸ one_le_norm_of_ne_zero (hcf.convDen_ne_zero m)
    have hq1 : 1 ≤ ‖cfMatrix a m 1 1‖ := by
      rw [cfMatrix_one_one, convDenPrev_succ]; exact one_le_norm_of_ne_zero (hcf.convDen_ne_zero k)
    have hδ0 : ‖cfMatrix a m 1 0 * (cfMatrix a m 1 0 * z₀ - cfMatrix a m 0 0)‖ ≤ M := by
      simpa only [cfMatrix_one_zero, cfMatrix_zero_zero, ← relError_def] using hM m hm1
    have hδ1 : ‖cfMatrix a m 1 1 * (cfMatrix a m 1 1 * z₀ - cfMatrix a m 0 1)‖ ≤ M + 1 := by
      have hpred : ‖relError z₀ a k‖ ≤ ‖relError z₀ a m‖ + 1 := by
        simpa only [m, Nat.add_sub_cancel] using norm_relError_pred_le hcf hm1 (hmono m hm1)
      simpa only [m, cfMatrix_one_one, cfMatrix_zero_one, convDenPrev_succ, convNumPrev_succ,
        ← relError_def] using hpred.trans (add_le_add (hM m hm1) le_rfl)
    have hY_entry : ∀ i j : Fin 2, ‖Y i j‖ ≤ B_mat :=
      norm_sigmaCongr_entry_le_sigmaCongrEntryBound isConjOrId_starRingEnd hX_symm hf_z0
        (det_cfMatrix_eq_one_or_neg_one a m) hq0 hq1 hM_nonneg hδ0 hδ1
    have hY_mem : Y ∈ subringMatrixAddSubgroup Γ := by
      dsimp only [Y]; rw [sigmaCongr_def]
      have hg_mem := cfMatrix_mem_subringMatrixAddSubgroup a m
      have hg_left : ((cfMatrix a m).transpose).map (starRingEnd ℂ) ∈
          subringMatrixAddSubgroup Γ :=
        mem_subringMatrixAddSubgroup_iff.mpr fun i j ↦
          star_mem Γ (mem_subringMatrixAddSubgroup_iff.mp hg_mem j i)
      exact mul_mem_subringMatrixAddSubgroup
        (mul_mem_subringMatrixAddSubgroup hg_left
          (hermitianMatrix_mem_subringMatrixAddSubgroup a_coeff b_coeff c_coeff)) hg_mem
    have hconv_K : (↑(convNum a m) : ℂ) / (↑(convDen a m) : ℂ) ∈ quotientSubfield Γ :=
      mem_quotientSubfield_iff.mpr ⟨convNum a m, convDen a m, hcf.convDen_ne_zero m, rfl⟩
    have hY00_ne : (⟨Y 0 0, mem_subringMatrixAddSubgroup_iff.mp hY_mem 0 0⟩ : Γ) ≠ 0 :=
      fun h0 ↦ sigmaCongr_cfMatrix_zero_zero_ne_zero hcf (hno_root _ hconv_K)
        (congrArg Subtype.val h0)
    have hY00_ge : 1 ≤ ‖Y 0 0‖ := one_le_norm_of_ne_zero hY00_ne
    have hroot : sigmaForm (starRingEnd ℂ) Y (z (m + 1)) 1 = 0 :=
      (sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix X (starRingEnd ℂ) hcf m).mp hf_z0
    have hmul_root := norm_mul_root_le_of_sigmaForm_zero isConjOrId_starRingEnd hroot
    have hB_nonneg : 0 ≤ B_mat := sigmaCongrEntryBound_nonneg X M
    have hsqrt_le : Real.sqrt (‖Y 0 0‖ * ‖Y 1 1‖) ≤ B_mat := by
      rw [← Real.sqrt_sq hB_nonneg, sq]
      exact Real.sqrt_le_sqrt (mul_le_mul (hY_entry 0 0) (hY_entry 1 1) (norm_nonneg _) hB_nonneg)
    have hzm1_le : ‖z (m + 1)‖ ≤ 3 * B_mat := by
      have h1 : ‖z (m + 1)‖ ≤ ‖Y 0 0 * z (m + 1)‖ := by
        rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hY00_ge
      linarith [hY_entry 0 1, hY_entry 1 0]
    exact ((hcf.isIterationSeq.norm_partialQuot_le (m + 1)).trans
      (add_le_add hzm1_le le_rfl)).trans ((le_max_right (r₁ + 1) _).trans (le_max_right (r₀ + 1) _))

/-- Supremum specialization of `norm_partialQuot_le_hermitianPartialQuotBound` when the sequence of
relative-error norms $k \mapsto \|\delta_{k+1}\|$ is bounded above. -/
theorem norm_partialQuot_le_hermitianPartialQuotBound_iSup {a_coeff b_coeff c_coeff : Γ} {z₀ : ℂ}
    {a : ℕ → Γ} {z : ℕ → ℂ}
    (ha_im : (a_coeff : ℂ).im = 0) (hc_im : (c_coeff : ℂ).im = 0)
    (hz₀ : hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) z₀ = 0)
    (hno_root : ∀ w ∈ quotientSubfield Γ,
      hermitianQuadPoly (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ) w ≠ 0)
    (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖relError z₀ a (k + 1)‖)) (n : ℕ) :
    ‖(a n : ℂ)‖ ≤
      hermitianPartialQuotBound (a_coeff : ℂ) (b_coeff : ℂ) (c_coeff : ℂ)
        (⨆ k : ℕ, ‖relError z₀ a (k + 1)‖) := by
  refine norm_partialQuot_le_hermitianPartialQuotBound ha_im hc_im hz₀ hno_root hcf hmono ?_ n
  intro m hm
  rcases m with _ | k
  · omega
  · exact le_ciSup hbdd k

/-! ### 3. Bridge to badly approximable circles and Gaussian integer witnesses -/

/-- If $C(\zeta, r)$ is a circle centered at $\zeta \in \mathrm{quotientSubfield}\,\Gamma$ of
positive radius $r > 0$ with $r^2 \in \mathbb{Q}$ that is disjoint from `quotientSubfield Γ`, then
for every $z_0 \in C(\zeta, r)$ and every continued fraction expansion $(a, z)$ of $z_0$ over
$\Gamma$ with $\|q_{n-1}\| \le \|q_n\|$ for all $n \ge 1$, the partial quotients
$\{a_n \mid n \in \mathbb{N}\}$ are bounded in $\mathbb{C}$. -/
theorem isBounded_partialQuot_of_mem_complexCircle_disjoint {ζ z₀ : ℂ} {r : ℝ} {a : ℕ → Γ}
    {z : ℕ → ℂ} (hζ : ζ ∈ quotientSubfield Γ) (hr : 0 < r) (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ))
    (hdisj : Disjoint (complexCircle ζ r) (quotientSubfield Γ : Set ℂ))
    (hz₀ : z₀ ∈ complexCircle ζ r) (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
  obtain ⟨a_c, b_c, c_c, ha_im, hc_im, -, hcirc_eq⟩ :=
    exists_hermitianQuadPoly_complexCircle hζ hr hr2
  have hz₀_root : hermitianQuadPoly (a_c : ℂ) (b_c : ℂ) (c_c : ℂ) z₀ = 0 := by
    have hmem : z₀ ∈ {w : ℂ | hermitianQuadPoly (a_c : ℂ) (b_c : ℂ) (c_c : ℂ) w = 0} :=
      hcirc_eq ▸ hz₀
    exact hmem
  have hno_root : ∀ w ∈ quotientSubfield Γ,
      hermitianQuadPoly (a_c : ℂ) (b_c : ℂ) (c_c : ℂ) w ≠ 0 := by
    intro w hwK hw0
    have hw_circ : w ∈ complexCircle ζ r := hcirc_eq.symm ▸ hw0
    exact Set.disjoint_left.mp hdisj hw_circ hwK
  exact isBounded_partialQuot_of_hermitianQuadPoly_no_root ha_im hc_im hz₀_root hno_root hcf hmono

end HermitianForms

/-- Concrete Gaussian integer Hurwitz-Lagrange witness: the nearest-integer continued fraction
expansion of $\sqrt{2}$ over `gaussianIntSubring` is eventually periodic. -/
theorem eventuallyPeriodic_nearestIntAlgorithm_sqrt_two_gaussianInt :
    ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀,
      algPartialQuot (Real.sqrt 2 : ℂ) (nearestIntAlgorithm gaussianIntSubring) (n + k) =
        algPartialQuot (Real.sqrt 2 : ℂ) (nearestIntAlgorithm gaussianIntSubring) n := by
  have hsurd : IsQuadraticSurd gaussianIntSubring (Real.sqrt 2 : ℂ) :=
    isQuadraticSurd_sqrt_two gaussianIntSubring
  exact (isQuadraticSurd_iff_eventuallyPeriodic_nearestIntAlgorithm
    (isQuadraticSurd_iff.mp hsurd).1).mp hsurd

/-- Concrete Gaussian integer Hermitian-circle witness: every continued fraction expansion $(a, z)$
of $\sqrt{3} \in C(0, \sqrt{3})$ over `gaussianIntSubring` with monotone denominator norms has
bounded partial quotients. -/
theorem isBounded_partialQuot_sqrt_three_gaussianInt {a : ℕ → gaussianIntSubring} {z : ℕ → ℂ}
    (hcf : IsCFExpansion (Real.sqrt 3 : ℂ) a z)
    (hmono : Monotone fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : ∃ q : ℚ, Real.sqrt 3 ^ 2 = (q : ℝ) :=
    ⟨3, by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num⟩
  have hdisj : Disjoint (complexCircle 0 (Real.sqrt 3))
      (quotientSubfield gaussianIntSubring : Set ℂ) :=
    (forall_mem_complexCircle_isBadlyApproximable_iff_disjoint
      (quotientSubfield gaussianIntSubring).zero_mem hr hr2).mp
      forall_mem_complexCircle_sqrt_three_gaussianInt
  have hz₀ : (Real.sqrt 3 : ℂ) ∈ complexCircle 0 (Real.sqrt 3) := by
    rw [mem_complexCircle_iff_norm_eq hr.le, sub_zero, norm_real, Real.norm_of_nonneg hr.le]
  exact isBounded_partialQuot_of_mem_complexCircle_disjoint
    (quotientSubfield gaussianIntSubring).zero_mem hr hr2 hdisj hz₀ hcf
    ((monotone_norm_convDen_iff a).mp hmono)

private def sqrtThreeNatQuot : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then 1 else 2

private noncomputable def sqrtThreeIter : ℕ → ℂ
  | 0 => (Real.sqrt 3 : ℂ)
  | n + 1 => if n % 2 = 0 then (1 + (Real.sqrt 3 : ℂ)) / 2 else 1 + (Real.sqrt 3 : ℂ)

private lemma convDen_natCast_eq {Γ : Subring ℂ} (m : ℕ → ℕ) (n : ℕ) :
    (↑(convDen (fun k ↦ (m k : Γ)) n) : ℂ) = ((convDen m n : ℕ) : ℂ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [convDen_one, convDen_one]; exact Subring.coe_natCast Γ (m 1)
    · rw [convDen_add_two, convDen_add_two, Subring.coe_add, Subring.coe_mul, Nat.cast_add,
        Nat.cast_mul, ih (k + 1) (by omega), ih k (by omega), Subring.coe_natCast]

private lemma monotone_convDen_of_pos (m : ℕ → ℕ) (hm : ∀ k : ℕ, 1 ≤ m (k + 1)) :
    Monotone (convDen m) := by
  have hpos : ∀ n : ℕ, 1 ≤ convDen m n := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | k
      · rw [convDen_zero]
      · rw [convDen_one]; exact hm 0
      · rw [convDen_add_two]; nlinarith [ih (k + 1) (by omega), hm (k + 1)]
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | k
  · rw [convDen_zero, convDen_one]; exact hm 0
  · rw [convDen_add_two]; nlinarith [hpos (k + 1), hm (k + 1)]

/-- Joint non-vacuity witness on `gaussianIntSubring`: $\sqrt{3} \in C(0, \sqrt{3})$ admits an
explicit monotone-denominator continued fraction expansion $(a, z)$ with bounded relative errors
satisfying the hypotheses of `isBounded_partialQuot_sqrt_three_gaussianInt` and
`norm_partialQuot_le_hermitianPartialQuotBound`. -/
theorem exists_monotone_isCFExpansion_sqrt_three_gaussianInt :
    ∃ (a : ℕ → gaussianIntSubring) (z : ℕ → ℂ) (M : ℝ),
      IsCFExpansion (Real.sqrt 3 : ℂ) a z ∧
        Monotone (fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) ∧
        (∀ n : ℕ, 1 ≤ n → ‖relError (Real.sqrt 3 : ℂ) a n‖ ≤ M) ∧
        (∀ n : ℕ, ‖(a n : ℂ)‖ ≤ hermitianPartialQuotBound 1 0 (-3) M) := by
  let a : ℕ → gaussianIntSubring := fun n ↦ (sqrtThreeNatQuot n : gaussianIntSubring)
  let z : ℕ → ℂ := sqrtThreeIter
  have hs_sq_real : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt1 : 1 < Real.sqrt 3 := by nlinarith
  have hs_lt : Real.sqrt 3 < 9 / 5 := by nlinarith
  have hs_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs_sq_real
  have hinv_one : ((Real.sqrt 3 : ℂ) - 1)⁻¹ = (1 + (Real.sqrt 3 : ℂ)) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2 : ℂ) * hs_sq)
  have hinv_half : (((Real.sqrt 3 : ℂ) - 1) / 2)⁻¹ = 1 + (Real.sqrt 3 : ℂ) :=
    inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2 : ℂ) * hs_sq)
  have hnorm_sub1 : 0 < ‖(Real.sqrt 3 : ℂ) - 1‖ ∧ ‖(Real.sqrt 3 : ℂ) - 1‖ ≤ 4 / 5 := by
    have hc : (Real.sqrt 3 : ℂ) - 1 = ((Real.sqrt 3 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hnorm_half : 0 < ‖((Real.sqrt 3 : ℂ) - 1) / 2‖ ∧ ‖((Real.sqrt 3 : ℂ) - 1) / 2‖ ≤ 4 / 5 := by
    have hc : ((Real.sqrt 3 : ℂ) - 1) / 2 = (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hstep : ∀ n : ℕ, 0 < ‖z n - (a n : ℂ)‖ ∧ ‖z n - (a n : ℂ)‖ ≤ 4 / 5 ∧
      z (n + 1) = (z n - (a n : ℂ))⁻¹ := fun n ↦ by
    rcases n with _ | k
    · dsimp only [a, z, sqrtThreeNatQuot, sqrtThreeIter]
      simp only [Nat.cast_one, OneMemClass.coe_one, Nat.zero_mod, ↓reduceIte]
      exact ⟨hnorm_sub1.1, hnorm_sub1.2, hinv_one.symm⟩
    · by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        dsimp only [a, z, sqrtThreeNatQuot, sqrtThreeIter]
        simp only [hk, hk1, ↓reduceIte, Nat.cast_one, OneMemClass.coe_one]
        rw [show (1 + (Real.sqrt 3 : ℂ)) / 2 - 1 = ((Real.sqrt 3 : ℂ) - 1) / 2 by ring]
        exact ⟨hnorm_half.1, hnorm_half.2, hinv_half.symm⟩
      · have hk1 : (k + 1) % 2 = 0 := by omega
        dsimp only [a, z, sqrtThreeNatQuot, sqrtThreeIter]
        simp only [hk, hk1, ↓reduceIte, Nat.cast_ofNat]
        have hcoe2 : ((2 : gaussianIntSubring) : ℂ) = 2 := rfl
        rw [hcoe2, show 1 + (Real.sqrt 3 : ℂ) - 2 = (Real.sqrt 3 : ℂ) - 1 by ring]
        exact ⟨hnorm_sub1.1, hnorm_sub1.2, hinv_one.symm⟩
  have hcf : IsCFExpansion (Real.sqrt 3 : ℂ) a z :=
    isCFExpansion_iff.mpr ⟨rfl, isIterationSeq_iff.mpr fun n ↦
      ⟨(hstep n).1, (hstep n).2.1.trans_lt (by norm_num), (hstep n).2.2⟩⟩
  have hmono_nat : Monotone (convDen sqrtThreeNatQuot) :=
    monotone_convDen_of_pos sqrtThreeNatQuot fun k ↦ by
      dsimp only [sqrtThreeNatQuot]; split_ifs <;> omega
  have hmono : Monotone fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖ := fun i j hij ↦ by
    dsimp only [a]
    rw [convDen_natCast_eq, convDen_natCast_eq, Complex.norm_natCast, Complex.norm_natCast]
    exact_mod_cast hmono_nat hij
  have hN : IsNeatSubset a z {n : ℕ | 1 ≤ n} :=
    hcf.isIterationSeq.isNeatSubset_iff_exists_lt_one.mpr
      ⟨fun _ hn ↦ hn, ⟨4 / 5, by norm_num, fun n _ ↦ (hstep n).2.1⟩,
        fun n hn ↦ (monotone_norm_convDen_iff a).mp hmono n hn⟩
  obtain ⟨M, -, hM_pair⟩ := exists_norm_relError_le_of_isNeatSubset hcf hN
  have hM : ∀ n : ℕ, 1 ≤ n → ‖relError (Real.sqrt 3 : ℂ) a n‖ ≤ M := fun n hn ↦ (hM_pair n hn).1
  let c₃ : gaussianIntSubring := -((3 : ℕ) : gaussianIntSubring)
  have hc₃ : (c₃ : ℂ) = -3 := by rw [NegMemClass.coe_neg, Subring.coe_natCast]; norm_num
  have hz₀_poly : hermitianQuadPoly ((1 : gaussianIntSubring) : ℂ)
      ((0 : gaussianIntSubring) : ℂ) (c₃ : ℂ) (Real.sqrt 3 : ℂ) = 0 := by
    rw [hermitianQuadPoly_def, hc₃, OneMemClass.coe_one, ZeroMemClass.coe_zero, map_zero,
      conj_ofReal]
    linear_combination hs_sq
  have hdisj : Disjoint (complexCircle 0 (Real.sqrt 3))
      (quotientSubfield gaussianIntSubring : Set ℂ) :=
    (forall_mem_complexCircle_isBadlyApproximable_iff_disjoint
      (quotientSubfield gaussianIntSubring).zero_mem hs_pos ⟨3, by norm_num [hs_sq_real]⟩).mp
      forall_mem_complexCircle_sqrt_three_gaussianInt
  have hno_root : ∀ w ∈ quotientSubfield gaussianIntSubring,
      hermitianQuadPoly ((1 : gaussianIntSubring) : ℂ) ((0 : gaussianIntSubring) : ℂ)
        (c₃ : ℂ) w ≠ 0 := fun w hwK hw0 ↦ by
    have hw_circ : w ∈ complexCircle 0 (Real.sqrt 3) := by
      rw [mem_complexCircle_iff, sub_zero, hs_sq_real]
      rw [hermitianQuadPoly_def, hc₃, OneMemClass.coe_one, ZeroMemClass.coe_zero, map_zero] at hw0
      have hmul : w * starRingEnd ℂ w = 3 := by linear_combination hw0
      have hnsq : ((Complex.normSq w : ℝ) : ℂ) = (3 : ℂ) := by simpa only [mul_conj] using hmul
      rw [← normSq_eq_norm_sq]; exact_mod_cast hnsq
    exact Set.disjoint_left.mp hdisj hw_circ hwK
  refine ⟨a, z, M, hcf, hmono, hM, fun n ↦ ?_⟩
  have hbound := norm_partialQuot_le_hermitianPartialQuotBound
    (a_coeff := (1 : gaussianIntSubring)) (b_coeff := (0 : gaussianIntSubring)) (c_coeff := c₃)
    (by simp) (by simp [hc₃]) hz₀_poly hno_root hcf ((monotone_norm_convDen_iff a).mp hmono) hM n
  simpa only [OneMemClass.coe_one, ZeroMemClass.coe_zero, hc₃] using hbound

end Papers.arxiv_2512_06937

end
