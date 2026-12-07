module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Butler, Guanchao Feng, Petar Djuric,
   "Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological
   Signal Processing", arXiv:2510.06165 (v2), https://arxiv.org/abs/2510.06165, DOI:
   https://doi.org/10.1109/ICASSP55912.2026.11461829. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06165.HigherOrderTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multilinear Monomial Attributions and Ground-Truth Interaction Recovery

Closed-form first-, second-, and third-order Integrated Gradients attributions on multilinear
monomials `∏ m ∈ S, x_m` at baseline `0`, together with exact interaction-graph and third-order
structure recovery for the synthetic polynomial model in Section 4.1 (`eq:synthpoly`).

## Main declarations

- `Papers.arxiv_2510_06165.igAttribution_monomial_zero`,
  `Papers.arxiv_2510_06165.secondOrderAttribution_monomial_zero`, and
  `Papers.arxiv_2510_06165.thirdOrderAttribution_monomial_zero`: Exact first-, second-, and
  third-order attributions of a multilinear monomial `∏ m ∈ S, x_m` from baseline `0`.
- `Papers.arxiv_2510_06165.synthPoly`: Ground-truth 8-feature polynomial model
  `f(x) = 3 x_0 x_1 x_2 + x_3 + x_4 + x_4 x_5 + x_5 x_6 x_7` (`eq:synthpoly`, 0-indexed).
- `Papers.arxiv_2510_06165.interactionGraph_synthPoly_adj_iff`: Exact characterization of the
  second-order interaction graph edges on `synthPoly`: two distinct features are adjacent iff they
  belong jointly to `{0, 1, 2}`, `{4, 5}`, or `{5, 6, 7}` (when the corresponding monomial value is
  nonzero).
- `Papers.arxiv_2510_06165.thirdOrderAttribution_synthPoly_zero_one_two`,
  `Papers.arxiv_2510_06165.thirdOrderAttribution_synthPoly_five_six_seven`, and
  `Papers.arxiv_2510_06165.thirdOrderAttribution_synthPoly_four_five_vanish`: Exact third-order
  recovery separating cubic interactions (`{0, 1, 2}`, `{5, 6, 7}`) from purely quadratic
  interactions (`{4, 5}`).

## Source correspondence

Formalizes the prototypical monomial example in Section 2 (`f(x_1, x_2) = 3 x_1 x_2`, line 106) and
the ground-truth interaction recovery claims in Section 4.1 (`Synthetic data experiment`,
equation `(14)` / `eq:synthpoly`, lines 223–236) of Kurt Butler, Guanchao Feng, and Petar M.
Djurić, *Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological
Signal Processing* (`arXiv:2510.06165v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06165

open PaperLib.Curvilinear MeasureTheory intervalIntegral

private lemma differentiableAt_finset_prod {D : ℕ} (S : Finset (Fin D))
    (y : EuclideanSpace ℝ (Fin D)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a S ha ih =>
    have hfn : (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ insert a S, z m) =
        fun z ↦ z a * ∏ m ∈ S, z m :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfn]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) a).differentiableAt).mul ih

private lemma partialDeriv_finset_prod {D : ℕ} (S : Finset (Fin D)) (i : Fin D)
    (y : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) y =
      if i ∈ S then ∏ m ∈ S.erase i, y m else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a S ha ih =>
    have hfn : (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ insert a S, z m) =
        fun z ↦ z a * ∏ m ∈ S, z m :=
      funext fun z ↦ Finset.prod_insert ha
    have hproj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ z a) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) a).differentiableAt
    rw [hfn, partialDeriv_mul hproj (differentiableAt_finset_prod S y) i, partialDeriv_coord, ih]
    by_cases hia : i = a
    · subst hia
      simp [ha]
    · have hai : a ≠ i := Ne.symm hia
      simp only [hai, ↓reduceIte, zero_mul, zero_add, Finset.mem_insert, hia, false_or]
      split_ifs with his
      · have ha_not : a ∉ S.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hai, Finset.prod_insert ha_not]
      · ring

private lemma hasDerivAt_pow_aux : ∀ (n : ℕ) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t
  | 0, t => by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have hfn : (fun s : ℝ ↦ s ^ (0 + 1)) = fun s : ℝ ↦ s := funext pow_one
    have hval : (((0 : ℕ) : ℝ) + 1) * t ^ 0 = 1 := by simp
    rw [hfn, hval]
    exact h1
  | n + 1, t => by
    have hfn : (fun s : ℝ ↦ s ^ (n + 1 + 1)) = fun s : ℝ ↦ s ^ (n + 1) * s :=
      funext fun s ↦ pow_succ s (n + 1)
    rw [hfn]
    have hm := (hasDerivAt_pow_aux n t).mul (hasDerivAt_id' t)
    have hval : (((n : ℝ) + 1) * t ^ n) * t + t ^ (n + 1) * 1 =
        (((n + 1 : ℕ) : ℝ) + 1) * t ^ (n + 1) := by
      push_cast
      rw [pow_succ]
      ring
    rwa [hval] at hm

private lemma intervalIntegral_pow_zero_one (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / ((k : ℝ) + 1)) (t ^ k) t := by
    intro t
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow_aux k t).div_const ((k : ℝ) + 1)
    convert h1 using 1
    field_simp [hpos]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- First-order Integrated Gradients attribution of a multilinear monomial `∏ m ∈ S, z m` at
baseline `0`: splits the monomial value equally (`1 / |S|`) among its active variables `i ∈ S`. -/
theorem igAttribution_monomial_zero {D : ℕ} (S : Finset (Fin D)) (i : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) x =
      if i ∈ S then (1 / (S.card : ℝ)) * ∏ m ∈ S, x m else 0 := by
  classical
  rw [igAttribution_def]
  simp only [PiLp.zero_apply, sub_zero]
  by_cases his : i ∈ S
  · simp only [his, ↓reduceIte]
    have hpd : ∀ t : ℝ,
        partialDeriv i (fun z ↦ ∏ m ∈ S, z m) (linePath x 0 t) =
          t ^ (S.card - 1) * ∏ m ∈ S.erase i, x m := by
      intro t
      rw [partialDeriv_finset_prod S i]
      simp only [his, ↓reduceIte, linePath_apply, PiLp.zero_apply, mul_zero, add_zero]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem his]
    simp_rw [hpd, intervalIntegral.integral_mul_const, intervalIntegral_pow_zero_one]
    have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, his⟩
    have hexp : ((S.card - 1 : ℕ) : ℝ) + 1 = (S.card : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hcard_pos
    rw [hexp]
    have hprod_split : x i * ∏ m ∈ S.erase i, x m = ∏ m ∈ S, x m :=
      Finset.mul_prod_erase S _ his
    calc
      x i * ((1 / (S.card : ℝ)) * ∏ m ∈ S.erase i, x m)
        = (1 / (S.card : ℝ)) * (x i * ∏ m ∈ S.erase i, x m) := by ring
      _ = (1 / (S.card : ℝ)) * ∏ m ∈ S, x m := by rw [hprod_split]
  · simp only [his, ↓reduceIte]
    have hpd : ∀ t : ℝ,
        partialDeriv i (fun z ↦ ∏ m ∈ S, z m) (linePath x 0 t) = 0 := by
      intro t
      rw [partialDeriv_finset_prod S i]
      simp [his]
    simp only [hpd, intervalIntegral.integral_zero, mul_zero]

/-- Second-order attribution of a multilinear monomial `∏ m ∈ S, z m` at baseline `0`: equals
`(1 / |S|^2) * ∏ m ∈ S, x m` when both `i ∈ S` and `j ∈ S`, and `0` otherwise. -/
theorem secondOrderAttribution_monomial_zero {D : ℕ} (S : Finset (Fin D)) (i j : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) x =
      if i ∈ S ∧ j ∈ S then (1 / (S.card : ℝ) ^ 2) * ∏ m ∈ S, x m else 0 := by
  have hinner : igAttribution j 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) =
      fun y ↦ if j ∈ S then (1 / (S.card : ℝ)) * ∏ m ∈ S, y m else 0 :=
    funext fun y ↦ igAttribution_monomial_zero S j y
  rw [secondOrderAttribution_def, hinner]
  by_cases hjs : j ∈ S
  · simp only [hjs, ↓reduceIte, and_true]
    rw [igAttribution_const_mul, igAttribution_monomial_zero]
    split_ifs with his
    · ring
    · ring
  · simp only [hjs, ↓reduceIte, and_false]
    exact igAttribution_zero i 0 x

/-- Third-order attribution of a multilinear monomial `∏ m ∈ S, z m` at baseline `0`: equals
`(1 / |S|^3) * ∏ m ∈ S, x m` when `i, j, k ∈ S`, and `0` otherwise. -/
theorem thirdOrderAttribution_monomial_zero {D : ℕ} (S : Finset (Fin D)) (i j k : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    thirdOrderAttribution i j k 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) x =
      if i ∈ S ∧ j ∈ S ∧ k ∈ S then (1 / (S.card : ℝ) ^ 3) * ∏ m ∈ S, x m else 0 := by
  have hinner : secondOrderAttribution j k 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) =
      fun y ↦ if j ∈ S ∧ k ∈ S then (1 / (S.card : ℝ) ^ 2) * ∏ m ∈ S, y m else 0 :=
    funext fun y ↦ secondOrderAttribution_monomial_zero S j k y
  have hdef : thirdOrderAttribution i j k 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) x =
      igAttribution i 0
        (secondOrderAttribution j k 0 (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m)) x := rfl
  rw [hdef, hinner]
  by_cases hjks : j ∈ S ∧ k ∈ S
  · simp only [hjks, ↓reduceIte, and_true]
    rw [igAttribution_const_mul, igAttribution_monomial_zero]
    split_ifs with his
    · ring
    · ring
  · simp only [hjks, ↓reduceIte, and_false]
    exact igAttribution_zero i 0 x

/-- **Prototypical bivariate interaction monomial** (`f(x_1, x_2) = 3 x_1 x_2` in Section 2,
line 106): mixed second-order attribution at baseline `0` equals `(3 / 4) * x 0 * x 1`. -/
theorem secondOrderAttribution_three_mul_pair (x : EuclideanSpace ℝ (Fin 2)) :
    secondOrderAttribution 0 1 0 (fun z : EuclideanSpace ℝ (Fin 2) ↦ 3 * (z 0 * z 1)) x =
      (3 / 4) * x 0 * x 1 := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 3 * (z 0 * z 1)) =
      fun z ↦ 3 * ∏ m ∈ ({0, 1} : Finset (Fin 2)), z m := by
    ext z
    simp [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  rw [hfn, secondOrderAttribution_const_mul, secondOrderAttribution_monomial_zero]
  norm_num [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- **Synthetic benchmark polynomial** (`eq:synthpoly` in Section 4.1, 0-indexed on `Fin 8`):
`f(x) = 3 x_0 x_1 x_2 + x_3 + x_4 + x_4 x_5 + x_5 x_6 x_7`. -/
noncomputable def synthPoly (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  3 * (∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), x m) +
    (∏ m ∈ ({3} : Finset (Fin 8)), x m) +
    (∏ m ∈ ({4} : Finset (Fin 8)), x m) +
    (∏ m ∈ ({4, 5} : Finset (Fin 8)), x m) +
    (∏ m ∈ ({5, 6, 7} : Finset (Fin 8)), x m)

/-- Definitional unfolding of `synthPoly` in terms of `Finset` monomial products. -/
theorem synthPoly_def (x : EuclideanSpace ℝ (Fin 8)) :
    synthPoly x =
      3 * (∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), x m) +
        (∏ m ∈ ({3} : Finset (Fin 8)), x m) +
        (∏ m ∈ ({4} : Finset (Fin 8)), x m) +
        (∏ m ∈ ({4, 5} : Finset (Fin 8)), x m) +
        (∏ m ∈ ({5, 6, 7} : Finset (Fin 8)), x m) := by
  rfl

/-- Coordinate expansion of `synthPoly x`. -/
@[simp]
theorem synthPoly_apply (x : EuclideanSpace ℝ (Fin 8)) :
    synthPoly x =
      3 * x 0 * x 1 * x 2 + x 3 + x 4 + x 4 * x 5 + x 5 * x 6 * x 7 := by
  rw [synthPoly_def]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

private lemma contDiff_finset_prod {D : ℕ} (S : Finset (Fin D)) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ S, z m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using contDiff_const
  | insert a S ha ih =>
    have hfn : (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ m ∈ insert a S, z m) =
        fun z ↦ z a * ∏ m ∈ S, z m :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfn]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) a).contDiff).mul ih

/-- Smoothness (`C^∞`) of `synthPoly`. -/
theorem contDiff_synthPoly : ContDiff ℝ ⊤ synthPoly := by
  unfold synthPoly
  exact ((((contDiff_const.mul (contDiff_finset_prod ({0, 1, 2} : Finset (Fin 8)))).add
    (contDiff_finset_prod ({3} : Finset (Fin 8)))).add
    (contDiff_finset_prod ({4} : Finset (Fin 8)))).add
    (contDiff_finset_prod ({4, 5} : Finset (Fin 8)))).add
    (contDiff_finset_prod ({5, 6, 7} : Finset (Fin 8)))

private lemma secondOrderAttribution_synthPoly_expand (i j : Fin 8)
    (x : EuclideanSpace ℝ (Fin 8)) :
    secondOrderAttribution i j 0 synthPoly x =
      3 * secondOrderAttribution i j 0 (fun z ↦ ∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), z m) x +
      secondOrderAttribution i j 0 (fun z ↦ ∏ m ∈ ({3} : Finset (Fin 8)), z m) x +
      secondOrderAttribution i j 0 (fun z ↦ ∏ m ∈ ({4} : Finset (Fin 8)), z m) x +
      secondOrderAttribution i j 0 (fun z ↦ ∏ m ∈ ({4, 5} : Finset (Fin 8)), z m) x +
      secondOrderAttribution i j 0 (fun z ↦ ∏ m ∈ ({5, 6, 7} : Finset (Fin 8)), z m) x := by
  have hcd : ∀ S : Finset (Fin 8),
      ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 8) ↦ ∏ m ∈ S, z m) :=
    fun S ↦ (contDiff_finset_prod S).of_le (by exact_mod_cast le_top)
  have h1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 8) ↦
      3 * ∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), z m) :=
    contDiff_const.mul (hcd _)
  unfold synthPoly
  rw [secondOrderAttribution_add i j 0
      (((h1.add (hcd _)).add (hcd _)).add (hcd _)) (hcd _),
    secondOrderAttribution_add i j 0 ((h1.add (hcd _)).add (hcd _)) (hcd _),
    secondOrderAttribution_add i j 0 (h1.add (hcd _)) (hcd _),
    secondOrderAttribution_add i j 0 h1 (hcd _),
    secondOrderAttribution_const_mul]

private lemma thirdOrderAttribution_synthPoly_expand (i j k : Fin 8)
    (x : EuclideanSpace ℝ (Fin 8)) :
    thirdOrderAttribution i j k 0 synthPoly x =
      3 * thirdOrderAttribution i j k 0 (fun z ↦ ∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), z m) x +
      thirdOrderAttribution i j k 0 (fun z ↦ ∏ m ∈ ({3} : Finset (Fin 8)), z m) x +
      thirdOrderAttribution i j k 0 (fun z ↦ ∏ m ∈ ({4} : Finset (Fin 8)), z m) x +
      thirdOrderAttribution i j k 0 (fun z ↦ ∏ m ∈ ({4, 5} : Finset (Fin 8)), z m) x +
      thirdOrderAttribution i j k 0 (fun z ↦ ∏ m ∈ ({5, 6, 7} : Finset (Fin 8)), z m) x := by
  have hcd : ∀ S : Finset (Fin 8),
      ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 8) ↦ ∏ m ∈ S, z m) :=
    fun S ↦ (contDiff_finset_prod S).of_le (by exact_mod_cast le_top)
  have h1 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 8) ↦
      3 * ∏ m ∈ ({0, 1, 2} : Finset (Fin 8)), z m) :=
    contDiff_const.mul (hcd _)
  unfold synthPoly
  simp only [← iteratedAttribution_triple]
  rw [iteratedAttribution_add [i, j, k] 0
      (((h1.add (hcd _)).add (hcd _)).add (hcd _)) (hcd _),
    iteratedAttribution_add [i, j, k] 0 ((h1.add (hcd _)).add (hcd _)) (hcd _),
    iteratedAttribution_add [i, j, k] 0 (h1.add (hcd _)) (hcd _),
    iteratedAttribution_add [i, j, k] 0 h1 (hcd _),
    iteratedAttribution_const_mul]

/-- **Second-order interaction recovery on `{0, 1, 2}`**: features `0` and `1` have mixed
second-order attribution `(1 / 3) * x 0 * x 1 * x 2` at baseline `0`. -/
theorem secondOrderAttribution_synthPoly_zero_one (x : EuclideanSpace ℝ (Fin 8)) :
    secondOrderAttribution 0 1 0 synthPoly x = (1 / 3) * x 0 * x 1 * x 2 := by
  rw [secondOrderAttribution_synthPoly_expand]
  simp only [secondOrderAttribution_monomial_zero]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- **Second-order interaction recovery on `{4, 5}`**: features `4` and `5` have mixed
second-order attribution `(1 / 4) * x 4 * x 5` at baseline `0`. -/
theorem secondOrderAttribution_synthPoly_four_five (x : EuclideanSpace ℝ (Fin 8)) :
    secondOrderAttribution 4 5 0 synthPoly x = (1 / 4) * x 4 * x 5 := by
  rw [secondOrderAttribution_synthPoly_expand]
  simp only [secondOrderAttribution_monomial_zero]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- **Second-order interaction recovery on `{5, 6, 7}`**: features `5` and `6` have mixed
second-order attribution `(1 / 9) * x 5 * x 6 * x 7` at baseline `0`. -/
theorem secondOrderAttribution_synthPoly_five_six (x : EuclideanSpace ℝ (Fin 8)) :
    secondOrderAttribution 5 6 0 synthPoly x = (1 / 9) * x 5 * x 6 * x 7 := by
  rw [secondOrderAttribution_synthPoly_expand]
  simp only [secondOrderAttribution_monomial_zero]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- Feature `3` (representing `x_4` in 1-indexed notation) acts purely additively and is isolated
in `interactionGraph 0 synthPoly x`. -/
theorem secondOrderAttribution_synthPoly_three_isolated {j : Fin 8} (hj : j ≠ 3)
    (x : EuclideanSpace ℝ (Fin 8)) :
    secondOrderAttribution 3 j 0 synthPoly x = 0 := by
  rw [secondOrderAttribution_synthPoly_expand]
  simp only [secondOrderAttribution_monomial_zero]
  fin_cases j <;> simp_all

/-- **Exact characterization of the ground-truth second-order interaction graph** (`eq:synthpoly`,
Section 4.1): at any input `x` with strictly positive coordinates (`∀ m, 0 < x m`, e.g. drawn
from `(0, 1)^8`), distinct features `i ≠ j` are adjacent in `interactionGraph 0 synthPoly x` if
and only if `{i, j}` is contained in one of the three ground-truth interaction hyperedges
`{0, 1, 2}`, `{4, 5}`, or `{5, 6, 7}`. -/
theorem interactionGraph_synthPoly_adj_iff {x : EuclideanSpace ℝ (Fin 8)}
    (hx : ∀ m : Fin 8, 0 < x m) (i j : Fin 8) :
    (interactionGraph 0 synthPoly x).Adj i j ↔
      i ≠ j ∧
        ((i ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 8))) ∨
         (i ∈ ({4, 5} : Finset (Fin 8)) ∧ j ∈ ({4, 5} : Finset (Fin 8))) ∨
         (i ∈ ({5, 6, 7} : Finset (Fin 8)) ∧ j ∈ ({5, 6, 7} : Finset (Fin 8)))) := by
  have hcd2 : ContDiff ℝ 2 synthPoly := contDiff_synthPoly.of_le (by exact_mod_cast le_top)
  rw [interactionGraph_adj_iff hcd2, secondOrderAttribution_synthPoly_expand]
  simp only [secondOrderAttribution_monomial_zero]
  have hnz : ∀ m : Fin 8, x m ≠ 0 := fun m ↦ (hx m).ne'
  have hc012 : (({0, 1, 2} : Finset (Fin 8)).card : ℝ) = 3 := by exact_mod_cast (by decide)
  have hc45 : (({4, 5} : Finset (Fin 8)).card : ℝ) = 2 := by exact_mod_cast (by decide)
  have hc567 : (({5, 6, 7} : Finset (Fin 8)).card : ℝ) = 3 := by exact_mod_cast (by decide)
  rw [hc012, hc45, hc567]
  fin_cases i <;> fin_cases j <;> simp [hnz]

/-- **Third-order interaction recovery on `{0, 1, 2}`** (Section 4.1):
the cubic term `3 x_0 x_1 x_2` yields `(1 / 9) * x 0 * x 1 * x 2` at baseline `0`. -/
theorem thirdOrderAttribution_synthPoly_zero_one_two (x : EuclideanSpace ℝ (Fin 8)) :
    thirdOrderAttribution 0 1 2 0 synthPoly x = (1 / 9) * x 0 * x 1 * x 2 := by
  rw [thirdOrderAttribution_synthPoly_expand]
  simp only [thirdOrderAttribution_monomial_zero]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- **Third-order interaction recovery on `{5, 6, 7}`** (Section 4.1):
the cubic term `x_5 x_6 x_7` yields `(1 / 27) * x 5 * x 6 * x 7` at baseline `0`. -/
theorem thirdOrderAttribution_synthPoly_five_six_seven (x : EuclideanSpace ℝ (Fin 8)) :
    thirdOrderAttribution 5 6 7 0 synthPoly x = (1 / 27) * x 5 * x 6 * x 7 := by
  rw [thirdOrderAttribution_synthPoly_expand]
  simp only [thirdOrderAttribution_monomial_zero]
  norm_num [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- Quadratic interactions (`x_4 x_5`) vanish at third order for every third feature
`k ∉ {4, 5}`. -/
theorem thirdOrderAttribution_synthPoly_four_five_vanish {k : Fin 8} (hk4 : k ≠ 4) (hk5 : k ≠ 5)
    (x : EuclideanSpace ℝ (Fin 8)) :
    thirdOrderAttribution 4 5 k 0 synthPoly x = 0 := by
  rw [thirdOrderAttribution_synthPoly_expand]
  simp only [thirdOrderAttribution_monomial_zero]
  fin_cases k <;> simp_all

end Papers.arxiv_2510_06165
