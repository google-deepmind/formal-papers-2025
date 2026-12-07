module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, "Uniform Continuity
   in Distribution for Borel Transformations of Random Fields", arXiv:2512.24441,
   https://arxiv.org/abs/2512.24441. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24441.RandomFields
public import Papers.arxiv_2512_24441.SeqSpaceMain

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Uniform Continuity in Distribution with Respect to the $L^2$-Field Metric

Formalization of Corollary 4.1 (`cor:4.1`, Section 4, lines 383–414) of Bufetov's paper
*Uniform Continuity in Distribution for Borel Transformations of Random Fields*
(`arXiv:2512.24441`).

## Main declarations

* `Papers.«arxiv-2512.24441».ennrealRatioOneAdd`: The continuous monotone contraction
  $x \mapsto x / (1 + x)$ on $[0, \infty]$ with $\infty \mapsto 1$.
* `Papers.«arxiv-2512.24441».l2FieldDist` &
  `Papers.«arxiv-2512.24441».l2FieldPseudoMetricSpace`: The metric $d_2$ (`eq:d2`, lines 400–407)
  on $\mathscr{B}(\ell_1^+, \ell_2^+; \widetilde{\ell}_1^+, \widetilde{\ell}_2^+)$ defined by
  summing $2^{-(\ell+1)} \sup_\eta \|g(\eta,\cdot)(s_\ell) - \widehat{g}(\eta,\cdot)(s_\ell)\|_{L^2}
  / (1 + \sup_\eta \|g(\eta,\cdot)(s_\ell) - \widehat{g}(\eta,\cdot)(s_\ell)\|_{L^2})$ over a
  countable dense sequence $(s_\ell)_{\ell \in \mathbb{N}} \subset S$.
* `Papers.«arxiv-2512.24441».m2MetricSpace` &
  `Papers.«arxiv-2512.24441».m2ChebyshevMetricSpace`: The weak-topology-inducing Lévy–Prokhorov
  metric on $\mathfrak{M}_2(\widetilde{\ell}_1^+, \widetilde{\ell}_2^+)$ (via Proposition 4.3,
  `prop4_3_isEmbedding`) and the induced Tchebycheff uniform metric on
  $\mathscr{B}(\mathfrak{M}_2(\ell_1^+, \ell_2^+), \mathfrak{M}_2(\widetilde{\ell}_1^+,
  \widetilde{\ell}_2^+))$.
* `Papers.«arxiv-2512.24441».cor4_1_uniformContinuous`: Corollary 4.1 (`cor:4.1`, lines 410–414),
  proving uniform continuity of $g \mapsto g_*$ from
  $(\mathscr{B}(\ell_1^+, \ell_2^+; \widetilde{\ell}_1^+, \widetilde{\ell}_2^+), d_2)$ to
  $\mathscr{B}(\mathfrak{M}_2(\ell_1^+, \ell_2^+), \mathfrak{M}_2(\widetilde{\ell}_1^+,
  \widetilde{\ell}_2^+))$ endowed with the Tchebycheff uniform metric.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Contraction $x \mapsto x / (1 + x)$ on $\mathbb{R}_{\ge 0}^\infty$ and Metric $d_2$ -/

/-- The continuous monotone subadditive contraction $x \mapsto x / (1 + x)$ extended to
`ℝ≥0∞` by mapping `⊤ ↦ 1`. -/
noncomputable def ennrealRatioOneAdd (x : ℝ≥0∞) : ℝ :=
  if x = ⊤ then 1 else ratioOneAdd x.toReal

lemma ennrealRatioOneAdd_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ennrealRatioOneAdd x = ratioOneAdd x.toReal :=
  ite_eq_right fun h ↦ absurd h hx

@[simp]
lemma ennrealRatioOneAdd_top : ennrealRatioOneAdd ⊤ = 1 := by
  simp [ennrealRatioOneAdd]

@[simp]
lemma ennrealRatioOneAdd_zero : ennrealRatioOneAdd 0 = 0 := by
  simp [ennrealRatioOneAdd, ratioOneAdd_def]

lemma ennrealRatioOneAdd_nonneg (x : ℝ≥0∞) : 0 ≤ ennrealRatioOneAdd x := by
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [ennrealRatioOneAdd_of_ne_top hx]
    exact ratioOneAdd_nonneg ENNReal.toReal_nonneg

lemma ennrealRatioOneAdd_le_one (x : ℝ≥0∞) : ennrealRatioOneAdd x ≤ 1 := by
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [ennrealRatioOneAdd_of_ne_top hx]
    exact ratioOneAdd_le_one ENNReal.toReal_nonneg

lemma ennrealRatioOneAdd_mono {x y : ℝ≥0∞} (hxy : x ≤ y) :
    ennrealRatioOneAdd x ≤ ennrealRatioOneAdd y := by
  by_cases hy : y = ⊤
  · rw [hy, ennrealRatioOneAdd_top]
    exact ennrealRatioOneAdd_le_one x
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    rw [ennrealRatioOneAdd_of_ne_top hx, ennrealRatioOneAdd_of_ne_top hy]
    exact ratioOneAdd_mono ENNReal.toReal_nonneg (ENNReal.toReal_mono hy hxy)

lemma ennrealRatioOneAdd_add_le (x y : ℝ≥0∞) :
    ennrealRatioOneAdd (x + y) ≤ ennrealRatioOneAdd x + ennrealRatioOneAdd y := by
  by_cases hx : x = ⊤
  · subst hx
    simp only [top_add, ennrealRatioOneAdd_top]
    linarith [ennrealRatioOneAdd_nonneg y]
  by_cases hy : y = ⊤
  · subst hy
    simp only [add_top, ennrealRatioOneAdd_top]
    linarith [ennrealRatioOneAdd_nonneg x]
  have hxy : x + y ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
  rw [ennrealRatioOneAdd_of_ne_top hxy, ennrealRatioOneAdd_of_ne_top hx,
    ennrealRatioOneAdd_of_ne_top hy, ENNReal.toReal_add hx hy]
  exact ratioOneAdd_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma ennrealRatioOneAdd_lt_half_imp {x : ℝ≥0∞} {c : ℝ} (hc : c ≤ 1 / 2)
    (hlt : ennrealRatioOneAdd x < c) :
    x ≠ ⊤ ∧ x.toReal ≤ 2 * c := by
  have hx_ne : x ≠ ⊤ := by
    intro htop
    rw [htop, ennrealRatioOneAdd_top] at hlt
    linarith
  rw [ennrealRatioOneAdd_of_ne_top hx_ne] at hlt
  refine ⟨hx_ne, ?_⟩
  rw [ratioOneAdd_def] at hlt
  have hpos : 0 < 1 + x.toReal := by linarith [ENNReal.toReal_nonneg (a := x)]
  rw [div_lt_iff₀ hpos] at hlt
  nlinarith [ENNReal.toReal_nonneg (a := x)]

/-- The $l$-th coordinate supremum term in the $L^2$-field metric (`eq:d2`, lines 400–407). -/
noncomputable def l2FieldTerm {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) : ℝ :=
  sSup (Set.range fun η : M2Set ℓ₁ ℓ₂ ↦
    ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2
      (restrictToSubtype hV η.1 (h𝔑V η.1 η.2))))

lemma l2FieldTerm_bddAbove {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    BddAbove (Set.range fun η : M2Set ℓ₁ ℓ₂ ↦
      ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2
        (restrictToSubtype hV η.1 (h𝔑V η.1 η.2)))) :=
  ⟨1, by rintro _ ⟨η, rfl⟩; exact ennrealRatioOneAdd_le_one _⟩

lemma l2FieldTerm_nonneg {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    0 ≤ l2FieldTerm hV h𝔑V s g₁ g₂ l := by
  by_cases hne : Nonempty (M2Set ℓ₁ ℓ₂)
  · obtain ⟨η⟩ := hne
    exact (ennrealRatioOneAdd_nonneg _).trans
      (le_csSup (l2FieldTerm_bddAbove hV h𝔑V s g₁ g₂ l) ⟨η, rfl⟩)
  · have hemp : IsEmpty (M2Set ℓ₁ ℓ₂) := not_nonempty_iff.mp hne
    rw [l2FieldTerm, Set.range_eq_empty, Real.sSup_empty]

lemma l2FieldTerm_le_one {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    l2FieldTerm hV h𝔑V s g₁ g₂ l ≤ 1 := by
  by_cases hne : Nonempty (M2Set ℓ₁ ℓ₂)
  · have : Nonempty (M2Set ℓ₁ ℓ₂) := hne
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    exact ennrealRatioOneAdd_le_one _
  · have hemp : IsEmpty (M2Set ℓ₁ ℓ₂) := not_nonempty_iff.mp hne
    rw [l2FieldTerm, Set.range_eq_empty, Real.sSup_empty]
    norm_num

lemma l2FieldTerm_apply_le {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ)
    (η : M2Set ℓ₁ ℓ₂) :
    ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2
      (restrictToSubtype hV η.1 (h𝔑V η.1 η.2))) ≤ l2FieldTerm hV h𝔑V s g₁ g₂ l :=
  le_csSup (l2FieldTerm_bddAbove hV h𝔑V s g₁ g₂ l) ⟨η, rfl⟩

@[simp]
lemma l2FieldTerm_self {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    l2FieldTerm hV h𝔑V s g g l = 0 := by
  by_cases hne : Nonempty (M2Set ℓ₁ ℓ₂)
  · have : Nonempty (M2Set ℓ₁ ℓ₂) := hne
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (l2FieldTerm_nonneg hV h𝔑V s g g l)
    rintro _ ⟨η, rfl⟩
    simp
  · have hemp : IsEmpty (M2Set ℓ₁ ℓ₂) := not_nonempty_iff.mp hne
    rw [l2FieldTerm, Set.range_eq_empty, Real.sSup_empty]

lemma l2FieldTerm_comm {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    l2FieldTerm hV h𝔑V s g₁ g₂ l = l2FieldTerm hV h𝔑V s g₂ g₁ l := by
  unfold l2FieldTerm
  congr 1
  ext x
  simp only [mem_range]
  constructor <;> rintro ⟨η, rfl⟩ <;> refine ⟨η, ?_⟩ <;>
  · have hneg : (fun v : V ↦ g₂ η v (s l) - g₁ η v (s l)) =
        -(fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) := by
      ext v; simp [neg_sub]
    rw [hneg, eLpNorm_neg]

lemma l2FieldTerm_triangle {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ g₃ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    l2FieldTerm hV h𝔑V s g₁ g₃ l ≤
      l2FieldTerm hV h𝔑V s g₁ g₂ l + l2FieldTerm hV h𝔑V s g₂ g₃ l := by
  by_cases hne : Nonempty (M2Set ℓ₁ ℓ₂)
  · have : Nonempty (M2Set ℓ₁ ℓ₂) := hne
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    let μ := (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V)
    have hmeas1 : Measurable (fun v : V ↦ g₁ η v (s l)) :=
      (measurable_pi_apply (s l)).comp (g₁.measurable_apply η)
    have hmeas2 : Measurable (fun v : V ↦ g₂ η v (s l)) :=
      (measurable_pi_apply (s l)).comp (g₂.measurable_apply η)
    have hmeas3 : Measurable (fun v : V ↦ g₃ η v (s l)) :=
      (measurable_pi_apply (s l)).comp (g₃.measurable_apply η)
    have hsplit : (fun v : V ↦ g₁ η v (s l) - g₃ η v (s l)) =
        (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) +
          (fun v : V ↦ g₂ η v (s l) - g₃ η v (s l)) := by
      ext v; simp [sub_add_sub_cancel]
    have hlp : eLpNorm (fun v : V ↦ g₁ η v (s l) - g₃ η v (s l)) 2 μ ≤
        eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2 μ +
          eLpNorm (fun v : V ↦ g₂ η v (s l) - g₃ η v (s l)) 2 μ := by
      rw [hsplit]
      exact eLpNorm_add_le (by norm_num)
    calc
      ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₃ η v (s l)) 2 μ)
        ≤ ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2 μ +
            eLpNorm (fun v : V ↦ g₂ η v (s l) - g₃ η v (s l)) 2 μ) :=
          ennrealRatioOneAdd_mono hlp
      _ ≤ ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₁ η v (s l) - g₂ η v (s l)) 2 μ) +
            ennrealRatioOneAdd (eLpNorm (fun v : V ↦ g₂ η v (s l) - g₃ η v (s l)) 2 μ) :=
          ennrealRatioOneAdd_add_le _ _
      _ ≤ l2FieldTerm hV h𝔑V s g₁ g₂ l + l2FieldTerm hV h𝔑V s g₂ g₃ l :=
          add_le_add (l2FieldTerm_apply_le hV h𝔑V s g₁ g₂ l η)
            (l2FieldTerm_apply_le hV h𝔑V s g₂ g₃ l η)
  · have hemp : IsEmpty (M2Set ℓ₁ ℓ₂) := not_nonempty_iff.mp hne
    simp only [l2FieldTerm, Set.range_eq_empty, Real.sSup_empty, add_zero, le_refl]

/-- The $L^2$-field distance $d_2(g, \widehat{g})$ (`eq:d2`, lines 400–407). -/
noncomputable def l2FieldDist {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) : ℝ :=
  ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l

lemma l2FieldDist_term_nonneg {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    0 ≤ (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l :=
  mul_nonneg (by positivity) (l2FieldTerm_nonneg hV h𝔑V s g₁ g₂ l)

lemma l2FieldDist_term_le_pow {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l ≤ (2 : ℝ)⁻¹ ^ (l + 1) := by
  calc
    (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l
      ≤ (2 : ℝ)⁻¹ ^ (l + 1) * 1 :=
        mul_le_mul_of_nonneg_left (l2FieldTerm_le_one hV h𝔑V s g₁ g₂ l) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (l + 1) := mul_one _

lemma l2FieldDist_summable {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :
    Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l) :=
  Summable.of_nonneg_of_le (l2FieldDist_term_nonneg hV h𝔑V s g₁ g₂)
    (l2FieldDist_term_le_pow hV h𝔑V s g₁ g₂) summable_half_pow_succ

lemma l2FieldDist_nonneg {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :
    0 ≤ l2FieldDist hV h𝔑V s g₁ g₂ :=
  tsum_nonneg (l2FieldDist_term_nonneg hV h𝔑V s g₁ g₂)

lemma l2FieldDist_term_le {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) (l : ℕ) :
    (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l ≤ l2FieldDist hV h𝔑V s g₁ g₂ :=
  (l2FieldDist_summable hV h𝔑V s g₁ g₂).le_tsum l
    (fun k _ ↦ l2FieldDist_term_nonneg hV h𝔑V s g₁ g₂ k)

@[simp]
lemma l2FieldDist_self {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :
    l2FieldDist hV h𝔑V s g g = 0 := by
  simp [l2FieldDist]

lemma l2FieldDist_comm {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :
    l2FieldDist hV h𝔑V s g₁ g₂ = l2FieldDist hV h𝔑V s g₂ g₁ := by
  simp only [l2FieldDist, l2FieldTerm_comm]

lemma l2FieldDist_triangle {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) (g₁ g₂ g₃ : BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :
    l2FieldDist hV h𝔑V s g₁ g₃ ≤
      l2FieldDist hV h𝔑V s g₁ g₂ + l2FieldDist hV h𝔑V s g₂ g₃ := by
  unfold l2FieldDist
  rw [← (l2FieldDist_summable hV h𝔑V s g₁ g₂).tsum_add (l2FieldDist_summable hV h𝔑V s g₂ g₃)]
  refine (l2FieldDist_summable hV h𝔑V s g₁ g₃).tsum_le_tsum (fun l ↦ ?_)
    ((l2FieldDist_summable hV h𝔑V s g₁ g₂).add (l2FieldDist_summable hV h𝔑V s g₂ g₃))
  calc
    (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₃ l
      ≤ (2 : ℝ)⁻¹ ^ (l + 1) *
          (l2FieldTerm hV h𝔑V s g₁ g₂ l + l2FieldTerm hV h𝔑V s g₂ g₃ l) :=
        mul_le_mul_of_nonneg_left (l2FieldTerm_triangle hV h𝔑V s g₁ g₂ g₃ l) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁ g₂ l +
          (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₂ g₃ l := by ring

/-- `PseudoMetricSpace` structure on `BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)` induced by
`l2FieldDist` (`eq:d2`, lines 400–407). -/
@[expose, instance_reducible]
noncomputable def l2FieldPseudoMetricSpace {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    (s : ℕ → S) :
    PseudoMetricSpace (BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) where
  dist := l2FieldDist hV h𝔑V s
  dist_self := l2FieldDist_self hV h𝔑V s
  dist_comm := l2FieldDist_comm hV h𝔑V s
  dist_triangle := l2FieldDist_triangle hV h𝔑V s

/-! ### Weak-Topology Metric on $\mathfrak{M}_2(\widetilde{\ell}_1^+, \widetilde{\ell}_2^+)$
and Corollary 4.1 (`cor:4.1`) -/

/-- Evaluation of a field $t \in \mathbb{C}^S$ along a sequence $s : \mathbb{N} \to S$. -/
def evalSeq {S : Type*} (s : ℕ → S) (t : S → ℂ) (l : ℕ) : ℂ := t (s l)

lemma continuous_evalSeq {S : Type*} (s : ℕ → S) : Continuous (evalSeq s) :=
  continuous_pi fun l ↦ continuous_apply (s l)

lemma measurable_evalSeq {S : Type*} (s : ℕ → S) : Measurable (evalSeq s) :=
  Measurable.of_eval fun l ↦ measurable_pi_apply (s l)

/-- Pushforward of a probability measure on $\mathbb{C}^S$ to $\mathbb{C}^{\mathbb{N}}$ along
$t \mapsto (t(s_l))_{l \in \mathbb{N}}$. -/
noncomputable def evalSeqMeasure {S : Type*}
    (s : ℕ → S) (η : ProbabilityMeasure (S → ℂ)) : ProbabilityMeasure (ℕ → ℂ) :=
  η.map (evalSeq s)

lemma measurable_evalSeqMeasure {S : Type*}
    (s : ℕ → S) : Measurable (evalSeqMeasure s) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun b : ProbabilityMeasure (S → ℂ) ↦
      (Measure.map (evalSeq s) (b : Measure (S → ℂ))) A) =
      fun b : ProbabilityMeasure (S → ℂ) ↦ (b : Measure (S → ℂ)) (evalSeq s ⁻¹' A) := by
    ext b
    exact Measure.map_apply (measurable_evalSeq s) hA
  rw [heq]
  exact (Measure.measurable_coe ((measurable_evalSeq s) hA)).comp measurable_subtype_coe

/-- By Proposition 4.3 (`prop4_3_isEmbedding`), for a dense sequence $s : \mathbb{N} \to S$,
evaluating along $(s_l)_{l \in \mathbb{N}}$ embeds $\mathfrak{M}_2(\widetilde{\ell}_1^+,
\widetilde{\ell}_2^+)$ topologically into $\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$. -/
theorem evalSeqMeasure_isEmbedding {S : Type*} [MetricSpace S]
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s) (hℓ₂_nonneg : ∀ p : S × S, 0 ≤ ℓ₂ p)
    (hℓ₂_cont : Continuous ℓ₂) (hℓ₂_diag : ∀ s : S, ℓ₂ (s, s) = 0)
    {s : ℕ → S} (hs_dense : DenseRange s) :
    let _ : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
    Topology.IsEmbedding (fun η : M2Set ℓ₁ ℓ₂ ↦ evalSeqMeasure s η.1) := by
  intro _instTop
  classical
  let S₀ : Set S := Set.range s
  have hS₀_dense : Dense S₀ := hs_dense
  have hS₀_cnt : S₀.Countable := Set.countable_range s
  have : Countable S₀ := hS₀_cnt.to_subtype
  have hemb_S₀ := prop4_3_isEmbedding hℓ₁ hℓ₂_nonneg hℓ₂_cont hℓ₂_diag hS₀_dense
  let toℕ : (S₀ → ℂ) → (ℕ → ℂ) := fun u l ↦ u ⟨s l, ⟨l, rfl⟩⟩
  have htoℕ_cont : Continuous toℕ :=
    continuous_pi fun l ↦ continuous_apply (⟨s l, ⟨l, rfl⟩⟩ : S₀)
  let fromℕ : (ℕ → ℂ) → (S₀ → ℂ) := fun w x ↦ w (Classical.choose x.2)
  have hfromℕ_cont : Continuous fromℕ :=
    continuous_pi fun x ↦ continuous_apply (Classical.choose x.2)
  have hpush_emb : Topology.IsEmbedding
      (fun μ : ProbabilityMeasure (S₀ → ℂ) ↦ μ.map toℕ) := by
    refine Topology.IsEmbedding.of_leftInverse
      (fun μ : ProbabilityMeasure (S₀ → ℂ) ↦ ?_)
      (ProbabilityMeasure.continuous_map hfromℕ_cont)
      (ProbabilityMeasure.continuous_map htoℕ_cont)
    ext A hA
    rw [ProbabilityMeasure.map_apply' _ hfromℕ_cont.measurable.aemeasurable hA,
      ProbabilityMeasure.map_apply' _ htoℕ_cont.measurable.aemeasurable
        (hfromℕ_cont.measurable hA)]
    congr 1; ext u
    suffices fromℕ (toℕ u) = u by simp [this]
    funext x
    have hx : (⟨s (Classical.choose x.2), ⟨Classical.choose x.2, rfl⟩⟩ : S₀) = x :=
      Subtype.ext (Classical.choose_spec x.2)
    exact congrArg u hx
  have hcomp_eq : (fun η : M2Set ℓ₁ ℓ₂ ↦ evalSeqMeasure s η.1) =
      (fun μ : ProbabilityMeasure (S₀ → ℂ) ↦ μ.map toℕ) ∘
        (fun η : M2Set ℓ₁ ℓ₂ ↦ subFieldProjMeasure S₀ η.1) := by
    ext η A hA
    dsimp only [Function.comp_apply, evalSeqMeasure]
    rw [ProbabilityMeasure.map_apply' _ (measurable_evalSeq s).aemeasurable hA,
      ProbabilityMeasure.map_apply' _ htoℕ_cont.measurable.aemeasurable hA,
      subFieldProjMeasure_def,
      ProbabilityMeasure.map_apply' _ (measurable_subFieldProj S₀).aemeasurable
        (htoℕ_cont.measurable hA)]
    rfl
  rw [hcomp_eq]
  exact hpush_emb.comp hemb_S₀

lemma evalSeqMeasure_isCompact_closure {S : Type*}
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ} (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s) (s : ℕ → S) :
    IsCompact (closure (Set.range fun η : M2Set ℓ₁ ℓ₂ ↦ evalSeqMeasure s η.1)) := by
  let S₀ : Set S := Set.range s
  have hS₀_cnt : S₀.Countable := Set.countable_range s
  have : Countable S₀ := hS₀_cnt.to_subtype
  have hS₀_cpt : IsCompact (closure (subFieldProjMeasure S₀ '' M2Set ℓ₁ ℓ₂)) :=
    m2Set_countable_isCompact_closure hℓ₁ S₀
  let toℕ : (S₀ → ℂ) → (ℕ → ℂ) := fun u l ↦ u ⟨s l, ⟨l, rfl⟩⟩
  have htoℕ_cont : Continuous toℕ :=
    continuous_pi fun l ↦ continuous_apply (⟨s l, ⟨l, rfl⟩⟩ : S₀)
  let imS₀ : Set (ProbabilityMeasure (ℕ → ℂ)) :=
    (fun μ : ProbabilityMeasure (S₀ → ℂ) ↦ μ.map toℕ) ''
      closure (subFieldProjMeasure S₀ '' M2Set ℓ₁ ℓ₂)
  have him_cpt : IsCompact imS₀ :=
    hS₀_cpt.image (ProbabilityMeasure.continuous_map htoℕ_cont)
  have hsub : (Set.range fun η : M2Set ℓ₁ ℓ₂ ↦ evalSeqMeasure s η.1) ⊆ imS₀ := by
    rintro _ ⟨η, rfl⟩
    refine ⟨subFieldProjMeasure S₀ η.1, subset_closure ⟨η.1, η.2, rfl⟩, ?_⟩
    ext A hA
    dsimp only [evalSeqMeasure]
    rw [ProbabilityMeasure.map_apply' _ (measurable_evalSeq s).aemeasurable hA,
      ProbabilityMeasure.map_apply' _ htoℕ_cont.measurable.aemeasurable hA,
      subFieldProjMeasure_def,
      ProbabilityMeasure.map_apply' _ (measurable_subFieldProj S₀).aemeasurable
        (htoℕ_cont.measurable hA)]
    rfl
  exact IsCompact.of_isClosed_subset him_cpt isClosed_closure
    (him_cpt.isClosed.closure_subset_iff.mpr hsub)

/-- The canonical weak-topology-inducing metric on $\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ obtained
by pulling back the Lévy–Prokhorov distance on $\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ along
`evalSeqMeasure s` via Proposition 4.3 (`evalSeqMeasure_isEmbedding`). -/
@[expose, instance_reducible]
noncomputable def m2MetricSpace {S : Type*} [MetricSpace S]
    {ℓ₁ : S → ℝ} {ℓ₂ : S × S → ℝ}
    (hℓ₁ : ∀ s : S, 0 ≤ ℓ₁ s) (hℓ₂_nonneg : ∀ p : S × S, 0 ≤ ℓ₂ p)
    (hℓ₂_cont : Continuous ℓ₂) (hℓ₂_diag : ∀ s : S, ℓ₂ (s, s) = 0)
    {s : ℕ → S} (hs_dense : DenseRange s) :
    MetricSpace (M2Set ℓ₁ ℓ₂) :=
  let : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
  let instLP := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := ℕ → ℂ)
  @MetricSpace.induced (M2Set ℓ₁ ℓ₂) (LevyProkhorov (ProbabilityMeasure (ℕ → ℂ)))
    (fun η ↦ LevyProkhorov.ofMeasure (evalSeqMeasure s η.1))
    (fun _ _ h ↦
      (evalSeqMeasure_isEmbedding hℓ₁ hℓ₂_nonneg hℓ₂_cont hℓ₂_diag hs_dense).injective
        (congrArg LevyProkhorov.toMeasure h))
    instLP

/-- The Tchebycheff uniform `MetricSpace` on $\mathscr{B}(\mathfrak{M}_2(\ell_1^+, \ell_2^+),
\mathfrak{M}_2(\widetilde{\ell}_1^+, \widetilde{\ell}_2^+))$ induced by `m2MetricSpace`. -/
@[expose, instance_reducible]
noncomputable def m2ChebyshevMetricSpace {S : Type*} [MetricSpace S]
    {ℓ₁ ℓtilde₁ : S → ℝ} {ℓ₂ ℓtilde₂ : S × S → ℝ}
    (hℓtilde₁ : ∀ s : S, 0 ≤ ℓtilde₁ s)
    (hℓtilde₂_nonneg : ∀ p : S × S, 0 ≤ ℓtilde₂ p)
    (hℓtilde₂_cont : Continuous ℓtilde₂)
    (hℓtilde₂_diag : ∀ s : S, ℓtilde₂ (s, s) = 0)
    {s : ℕ → S} (hs_dense : DenseRange s) :
    MetricSpace (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂)) :=
  let : TopologicalSpace (ProbabilityMeasure (S → ℂ)) := weakFieldTopologicalSpace S
  let postSeq : BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂) →
      BorelMeasureMap (M2Set ℓ₁ ℓ₂) (ℕ → ℂ) :=
    fun h ↦
      ⟨fun η ↦ evalSeqMeasure s (h.1 η),
       (measurable_evalSeqMeasure s).comp h.1.measurable⟩
  @MetricSpace.induced
    (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂))
    (BorelMeasureMap (M2Set ℓ₁ ℓ₂) (ℕ → ℂ))
    postSeq
    (fun h₁ h₂ h ↦ by
      ext1
      ext1
      funext η
      have hη : evalSeqMeasure s (h₁.1 η) = evalSeqMeasure s (h₂.1 η) :=
        congrFun (congrArg BorelMeasureMap.toFun h) η
      exact congrArg Subtype.val
        ((evalSeqMeasure_isEmbedding hℓtilde₁ hℓtilde₂_nonneg hℓtilde₂_cont hℓtilde₂_diag
          hs_dense).injective (a₁ := ⟨h₁.1 η, h₁.2 η⟩) (a₂ := ⟨h₂.1 η, h₂.2 η⟩) hη))
    borelMeasureMapMetricSpace

/-- **Corollary 4.1 (`cor:4.1`)**: Let $S$ be a complete separable metric space, let
$\ell_1^+, \widetilde{\ell}_1^+ : S \to \mathbb{R}_{>0}$ and $\ell_2^+, \widetilde{\ell}_2^+ :
S \times S \to \mathbb{R}_{\ge 0}$ be continuous functions vanishing on the diagonal, let
$V \subset \mathbb{C}^S$ be a Borel set of full $\eta$-measure for all
$\eta \in \mathfrak{M}_2(\ell_1^+, \ell_2^+)$, and let $S_0 = \{s_l\}_{l \in \mathbb{N}} \subset S$
be a countable dense subset. Then the pushforward correspondence $g \mapsto g_*$ is uniformly
continuous from $(\mathscr{B}(\ell_1^+, \ell_2^+; \widetilde{\ell}_1^+, \widetilde{\ell}_2^+), d_2)$
to $\mathscr{B}(\mathfrak{M}_2(\ell_1^+, \ell_2^+), \mathfrak{M}_2(\widetilde{\ell}_1^+,
\widetilde{\ell}_2^+))$ endowed with the Tchebycheff uniform metric. -/
theorem cor4_1_uniformContinuous {S : Type*} [MetricSpace S]
    {ℓ₁ ℓtilde₁ : S → ℝ} {ℓ₂ ℓtilde₂ : S × S → ℝ}
    (hℓtilde₁ : ∀ s : S, 0 ≤ ℓtilde₁ s)
    (hℓtilde₂_nonneg : ∀ p : S × S, 0 ≤ ℓtilde₂ p)
    (hℓtilde₂_cont : Continuous ℓtilde₂)
    (hℓtilde₂_diag : ∀ s : S, ℓtilde₂ (s, s) = 0)
    {V : Set (S → ℂ)} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ M2Set ℓ₁ ℓ₂, (η : Measure (S → ℂ)) V = 1)
    {s : ℕ → S} (hs_dense : DenseRange s) :
    let _instDomain : PseudoMetricSpace (BorelKernelMap (M2Set ℓ₁ ℓ₂) V (S → ℂ)) :=
      l2FieldPseudoMetricSpace hV h𝔑V s
    let instSubDom : PseudoMetricSpace
        (BorelTargetKernelMap hV h𝔑V (M2Set ℓtilde₁ ℓtilde₂)) :=
      Subtype.pseudoMetricSpace
    let instCodBM : MetricSpace
        (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂)) :=
      m2ChebyshevMetricSpace hℓtilde₁ hℓtilde₂_nonneg hℓtilde₂_cont hℓtilde₂_diag hs_dense
    @UniformContinuous
      (BorelTargetKernelMap hV h𝔑V (M2Set ℓtilde₁ ℓtilde₂))
      (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂))
      instSubDom.toUniformSpace instCodBM.toUniformSpace
      (fun g ↦ ⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩) := by
  intro _instDomain instSubDom instCodBM
  let K_ℕ : Set (ProbabilityMeasure (ℕ → ℂ)) :=
    closure (Set.range fun η : M2Set ℓtilde₁ ℓtilde₂ ↦ evalSeqMeasure s η.1)
  have hK_ℕ_cpt : IsCompact K_ℕ := evalSeqMeasure_isCompact_closure hℓtilde₁ s
  let mapSeq : BorelTargetKernelMap hV h𝔑V (M2Set ℓtilde₁ ℓtilde₂) →
      BorelTargetKernelMap hV h𝔑V K_ℕ :=
    fun g ↦
      ⟨⟨fun η v ↦ evalSeq s (g.1 η v),
        (measurable_evalSeq s).comp g.1.measurable_toFun⟩,
       fun η ↦ by
        have hpush_eq : pushforwardMap hV h𝔑V
            ⟨fun η v ↦ evalSeq s (g.1 η v),
              (measurable_evalSeq s).comp g.1.measurable_toFun⟩ η =
            evalSeqMeasure s (pushforwardMap hV h𝔑V g.1 η) := by
          ext A hA
          dsimp only [evalSeqMeasure]
          rw [pushforwardMap_apply hV h𝔑V _ η hA,
            ProbabilityMeasure.map_apply' _ (measurable_evalSeq s).aemeasurable hA,
            pushforwardMap_apply hV h𝔑V g.1 η ((measurable_evalSeq s) hA)]
          rfl
        rw [hpush_eq]
        exact subset_closure ⟨⟨pushforwardMap hV h𝔑V g.1 η, g.2 η⟩, rfl⟩⟩
  let instDomℕ : PseudoMetricSpace (BorelKernelMap (M2Set ℓ₁ ℓ₂) V (ℕ → ℂ)) :=
    probPseudoMetricSpace hV h𝔑V
  let instSubDomℕ : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V K_ℕ) :=
    Subtype.pseudoMetricSpace
  let instBMℕ : MetricSpace (BorelMeasureMap (M2Set ℓ₁ ℓ₂) (ℕ → ℂ)) :=
    borelMeasureMapMetricSpace
  let instSubBMℕ : MetricSpace (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) K_ℕ) :=
    Subtype.metricSpace
  have hmapSeq_uc : @UniformContinuous
      (BorelTargetKernelMap hV h𝔑V (M2Set ℓtilde₁ ℓtilde₂))
      (BorelTargetKernelMap hV h𝔑V K_ℕ)
      instSubDom.toUniformSpace instSubDomℕ.toUniformSpace mapSeq := by
    rw [@Metric.uniformContinuous_iff _ _ instSubDom instSubDomℕ]
    intro r hr
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (2 : ℝ)⁻¹ ^ N₀ < ε / 2 :=
      exists_pow_lt_of_lt_one (half_pos hε_pos) (by norm_num)
    let N : ℕ := N₀ + 1
    have hN_pow : (2 : ℝ)⁻¹ ^ N < ε / 2 := by
      have hle : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ N₀ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N₀)
      exact hle.trans_lt hN₀
    let cN : ℝ := ε / (N : ℝ)
    have hcN_pos : 0 < cN := div_pos hε_pos (by positivity)
    let αN : ℝ := ε / (2 * (N : ℝ))
    have hαN_pos : 0 < αN := div_pos hε_pos (by positivity)
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ N * min (1 / 2) ((αN * Real.sqrt cN) / 2)
    have hδ₀_pos : 0 < δ₀ := by
      have hmin_pos : 0 < min (1 / 2) ((αN * Real.sqrt cN) / 2) :=
        lt_min (by norm_num) (by positivity)
      exact mul_pos (by positivity) hmin_pos
    refine ⟨δ₀, hδ₀_pos, fun {g₁ g₂} hg ↦ ?_⟩
    change l2FieldDist hV h𝔑V s g₁.1 g₂.1 < δ₀ at hg
    have hsup_le : probSupTail hV h𝔑V (mapSeq g₁).1 (mapSeq g₂).1 ε ≤ ε := by
      by_cases hne : Nonempty (M2Set ℓ₁ ℓ₂)
      · have : Nonempty (M2Set ℓ₁ ℓ₂) := hne
        rw [probSupTail_def]
        refine Real.iSup_le (fun η ↦ ?_) hε_pos.le
        let μ := restrictToSubtype hV η.1 (h𝔑V η.1 η.2)
        have hsub_union : {v : V | ε < dist ((mapSeq g₁).1 η v) ((mapSeq g₂).1 η v)} ⊆
            ⋃ l ∈ Finset.range N,
              {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} := by
          intro v hv
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range] at hv ⊢
          by_contra! hall
          have hfin_le : ∑ l ∈ Finset.range N,
              (2 : ℝ)⁻¹ ^ (l + 1) *
                ratioOneAdd ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖ ≤ ε / 2 := by
            calc
              ∑ l ∈ Finset.range N,
                  (2 : ℝ)⁻¹ ^ (l + 1) *
                    ratioOneAdd ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖
                ≤ ∑ _l ∈ Finset.range N, αN := by
                    refine Finset.sum_le_sum fun l hl ↦ ?_
                    have h0 : ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖ ≤ αN :=
                      hall l (Finset.mem_range.mp hl)
                    have h1 : ratioOneAdd ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖ ≤ αN :=
                      (ratioOneAdd_le_self (norm_nonneg _)).trans h0
                    calc
                      (2 : ℝ)⁻¹ ^ (l + 1) *
                          ratioOneAdd ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖
                        ≤ 1 * ratioOneAdd ‖(mapSeq g₁).1 η v l - (mapSeq g₂).1 η v l‖ :=
                            mul_le_mul_of_nonneg_right
                              (pow_le_one₀ (by positivity) (by norm_num))
                              (ratioOneAdd_nonneg (norm_nonneg _))
                      _ ≤ αN := by linarith
              _ = (N : ℝ) * αN := by simp
              _ = ε / 2 := by
                    dsimp only [αN]
                    have hN_ne : (N : ℝ) ≠ 0 := by positivity
                    field_simp
          have htail_seq : ∑' k : ℕ,
              (2 : ℝ)⁻¹ ^ (k + N + 1) *
                ratioOneAdd ‖(mapSeq g₁).1 η v (k + N) - (mapSeq g₂).1 η v (k + N)‖ ≤
              (2 : ℝ)⁻¹ ^ N := by
            have ht_le : ∀ k : ℕ,
                (2 : ℝ)⁻¹ ^ (k + N + 1) *
                  ratioOneAdd ‖(mapSeq g₁).1 η v (k + N) - (mapSeq g₂).1 η v (k + N)‖ ≤
                (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (k + 1) := by
              intro k
              calc
                (2 : ℝ)⁻¹ ^ (k + N + 1) *
                    ratioOneAdd ‖(mapSeq g₁).1 η v (k + N) - (mapSeq g₂).1 η v (k + N)‖
                  ≤ (2 : ℝ)⁻¹ ^ (k + N + 1) :=
                      seqComplexDist_term_le_pow ((mapSeq g₁).1 η v) ((mapSeq g₂).1 η v) (k + N)
                _ = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (k + 1) := by
                      rw [← pow_add]; congr 1; omega
            calc
              ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 1) *
                  ratioOneAdd ‖(mapSeq g₁).1 η v (k + N) - (mapSeq g₂).1 η v (k + N)‖
                ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (k + 1) :=
                    ((seqComplexDist_summable ((mapSeq g₁).1 η v)
                      ((mapSeq g₂).1 η v)).comp_injective
                      (add_left_injective N)).tsum_le_tsum ht_le
                      (summable_half_pow_succ.mul_left _)
              _ = (2 : ℝ)⁻¹ ^ N * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := tsum_mul_left
              _ = (2 : ℝ)⁻¹ ^ N := by rw [tsum_half_pow_succ, mul_one]
          have hdist_split :=
            (seqComplexDist_summable ((mapSeq g₁).1 η v)
              ((mapSeq g₂).1 η v)).sum_add_tsum_nat_add N
          change seqComplexDist ((mapSeq g₁).1 η v) ((mapSeq g₂).1 η v) > ε at hv
          rw [seqComplexDist_def, ← hdist_split] at hv
          linarith
        have hterm_cN : ∀ l ∈ Finset.range N,
            (μ : Measure V).real {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} ≤ cN := by
          intro l hl
          have hlN : l < N := Finset.mem_range.mp hl
          have hterm_lt : (2 : ℝ)⁻¹ ^ (l + 1) * l2FieldTerm hV h𝔑V s g₁.1 g₂.1 l < δ₀ :=
            (l2FieldDist_term_le hV h𝔑V s g₁.1 g₂.1 l).trans_lt hg
          have hδ₀_le : δ₀ ≤ (2 : ℝ)⁻¹ ^ (l + 1) * min (1 / 2) ((αN * Real.sqrt cN) / 2) := by
            have hpow_le : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ (l + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlN)
            exact mul_le_mul_of_nonneg_right hpow_le
              (le_min (by norm_num) (by positivity))
          have hlt_min : l2FieldTerm hV h𝔑V s g₁.1 g₂.1 l <
              min (1 / 2) ((αN * Real.sqrt cN) / 2) :=
            lt_of_mul_lt_mul_left (hterm_lt.trans_le hδ₀_le) (by positivity)
          have hη_lt := (l2FieldTerm_apply_le hV h𝔑V s g₁.1 g₂.1 l η).trans_lt hlt_min
          obtain ⟨hnorm_ne, hnorm_le⟩ :=
            ennrealRatioOneAdd_lt_half_imp (min_le_left _ _) hη_lt
          have hnorm_le' : (eLpNorm (fun v : V ↦ g₁.1 η v (s l) - g₂.1 η v (s l)) 2
              (μ : Measure V)).toReal ≤ αN * Real.sqrt cN := by
            linarith [min_le_right (1 / 2) ((αN * Real.sqrt cN) / 2)]
          have hcheb := mul_meas_ge_le_pow_eLpNorm' (μ := (μ : Measure V))
            (f := fun v : V ↦ g₁.1 η v (s l) - g₂.1 η v (s l)) (p := 2)
            (by norm_num) (by norm_num) (ENNReal.ofReal αN)
          have hsub_l : {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} ⊆
              {v : V | ENNReal.ofReal αN ≤ ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖ₑ} := by
            intro v hv
            simp only [mem_ofPred_eq] at hv ⊢
            exact ENNReal.ofReal_le_iff_le_toReal (eNorm_ne_top) |>.mpr
              (by simpa [eNorm_eq_nnNorm] using hv.le)
          have hmul_le : ENNReal.ofReal (αN ^ 2) *
              (μ : Measure V) {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} ≤
              ENNReal.ofReal ((αN * Real.sqrt cN) ^ 2) := by
            calc
              ENNReal.ofReal (αN ^ 2) *
                  (μ : Measure V) {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖}
                ≤ ENNReal.ofReal αN ^ (2 : ℕ) *
                    (μ : Measure V) {v : V | ENNReal.ofReal αN ≤
                      ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖ₑ} := by
                  rw [ENNReal.ofReal_pow hαN_pos.le]
                  exact mul_le_mul_right (measure_mono hsub_l) _
              _ ≤ eLpNorm (fun v : V ↦ g₁.1 η v (s l) - g₂.1 η v (s l)) 2
                    (μ : Measure V) ^ (2 : ℕ) := by
                  simpa using hcheb
              _ ≤ ENNReal.ofReal (αN * Real.sqrt cN) ^ (2 : ℕ) :=
                  pow_le_pow_left'
                    ((ENNReal.le_ofReal_iff_toReal_le hnorm_ne (by positivity)).mpr hnorm_le') 2
              _ = ENNReal.ofReal ((αN * Real.sqrt cN) ^ 2) :=
                  (ENNReal.ofReal_pow (by positivity) 2).symm
          have hreal_mul : αN ^ 2 *
              (μ : Measure V).real {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} ≤
              (αN * Real.sqrt cN) ^ 2 := by
            have h1 := (ENNReal.toReal_le_toReal
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              ENNReal.ofReal_ne_top).mpr hmul_le
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
              ENNReal.toReal_ofReal (sq_nonneg _)] at h1
            exact h1
          have hsq_eq : (αN * Real.sqrt cN) ^ 2 = αN ^ 2 * cN := by
            rw [mul_pow, Real.sq_sqrt hcN_pos.le]
          rw [hsq_eq] at hreal_mul
          exact le_of_mul_le_mul_left hreal_mul (sq_pos_of_pos hαN_pos)
        have hreal_union :
            (μ : Measure V).real {v : V | ε < dist ((mapSeq g₁).1 η v) ((mapSeq g₂).1 η v)} ≤
            ∑ l ∈ Finset.range N,
              (μ : Measure V).real {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} := by
          have hmeas_union := measure_biUnion_finset_le (μ := (μ : Measure V))
            (Finset.range N) (fun l ↦ {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖})
          have h1 := (measure_mono hsub_union).trans hmeas_union
          have hsum_ne : ∑ l ∈ Finset.range N,
              (μ : Measure V) {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
          have h2 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hsum_ne).mpr h1
          rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h2
        calc
          (μ : Measure V).real {v : V | ε < dist ((mapSeq g₁).1 η v) ((mapSeq g₂).1 η v)}
            ≤ ∑ l ∈ Finset.range N,
                (μ : Measure V).real {v : V | αN < ‖g₁.1 η v (s l) - g₂.1 η v (s l)‖} :=
              hreal_union
          _ ≤ ∑ _l ∈ Finset.range N, cN := Finset.sum_le_sum hterm_cN
          _ = (N : ℝ) * cN := by simp
          _ = ε := by
              dsimp only [cN]
              have hN_ne : (N : ℝ) ≠ 0 := by positivity
              field_simp
      · have hemp : IsEmpty (M2Set ℓ₁ ℓ₂) := not_nonempty_iff.mp hne
        rw [probSupTail_def]
        simp [hε_pos.le]
    have hky_le : kyFanDist hV h𝔑V (mapSeq g₁).1 (mapSeq g₂).1 ≤ ε :=
      csInf_le (kyFanDist_set_bddBelow hV h𝔑V (mapSeq g₁).1 (mapSeq g₂).1)
        ⟨hε_pos.le, hsup_le⟩
    exact hky_le.trans_lt (half_lt_self hr)
  have hthm23 := thm2_3_uniformContinuous hV h𝔑V hK_ℕ_cpt
  rw [@Metric.uniformContinuous_iff _ _ instSubDom instCodBM.toPseudoMetricSpace]
  rw [@Metric.uniformContinuous_iff _ _ instSubDomℕ instSubBMℕ.toPseudoMetricSpace] at hthm23
  rw [@Metric.uniformContinuous_iff _ _ instSubDom instSubDomℕ] at hmapSeq_uc
  intro r hr
  obtain ⟨δ₁, hδ₁, hstep₁⟩ := hthm23 r hr
  obtain ⟨δ₂, hδ₂, hstep₂⟩ := hmapSeq_uc δ₁ hδ₁
  refine ⟨δ₂, hδ₂, fun {g₁ g₂} hg ↦ ?_⟩
  have h1 := hstep₁ (hstep₂ hg)
  have hlp : ∀ g : BorelTargetKernelMap hV h𝔑V (M2Set ℓtilde₁ ℓtilde₂),
      (⟨fun η ↦ evalSeqMeasure s (pushforwardBorelMap hV h𝔑V g.1 η),
        (measurable_evalSeqMeasure s).comp (pushforwardBorelMap hV h𝔑V g.1).measurable⟩ :
        BorelMeasureMap (M2Set ℓ₁ ℓ₂) (ℕ → ℂ)) =
      pushforwardBorelMap hV h𝔑V (mapSeq g).1 := by
    intro g
    ext1
    funext η
    apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    simp only [pushforwardBorelMap_apply]
    dsimp only [evalSeqMeasure]
    rw [ProbabilityMeasure.map_apply' _ (measurable_evalSeq s).aemeasurable hA,
      pushforwardMap_apply hV h𝔑V _ η hA,
      pushforwardMap_apply hV h𝔑V g.1 η ((measurable_evalSeq s) hA)]
    rfl
  have hdist_eq :
      @dist (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓtilde₁ ℓtilde₂)) instCodBM.toDist
        ⟨pushforwardBorelMap hV h𝔑V g₁.1, g₁.2⟩
        ⟨pushforwardBorelMap hV h𝔑V g₂.1, g₂.2⟩ =
      @dist (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) K_ℕ) instSubBMℕ.toDist
        ⟨pushforwardBorelMap hV h𝔑V (mapSeq g₁).1, (mapSeq g₁).2⟩
        ⟨pushforwardBorelMap hV h𝔑V (mapSeq g₂).1, (mapSeq g₂).2⟩ := by
    change chebyshevLPDist _ _ = chebyshevLPDist _ _
    dsimp only
    rw [hlp g₁, hlp g₂]
  rwa [hdist_eq]

/-- **Joint intended-domain non-vacuity on the uncountable Polish space `S = ℝ`**:
for `ℓ₁(s) = 1` and `ℓ₂(s₁, s₂) = |s₁ - s₂|` on `ℝ`, the Dirac mass at the zero field lies in
`M2Set ℓ₁ ℓ₂`, `M2Set ℓ₁ ℓ₂` is nonempty, and Corollary 4.1 (`cor4_1_uniformContinuous`)
instantiates directly without extra hypotheses on `ℝ → ℂ`. -/
theorem cor4_1_nonvacuous_real :
    let ℓ₁ : ℝ → ℝ := fun _ ↦ 1
    let ℓ₂ : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    ∃ (η₀ : ProbabilityMeasure (ℝ → ℂ)) (s : ℕ → ℝ) (hs : DenseRange s),
      η₀ ∈ M2Set ℓ₁ ℓ₂ ∧
      let _instDomain : PseudoMetricSpace (BorelKernelMap (M2Set ℓ₁ ℓ₂) Set.univ (ℝ → ℂ)) :=
        l2FieldPseudoMetricSpace MeasurableSet.univ (fun _ _ ↦ by simp) s
      let instSubDom : PseudoMetricSpace
          (BorelTargetKernelMap MeasurableSet.univ (fun _ _ ↦ by simp) (M2Set ℓ₁ ℓ₂)) :=
        Subtype.pseudoMetricSpace
      let instCodBM : MetricSpace
          (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓ₁ ℓ₂)) :=
        m2ChebyshevMetricSpace (fun _ ↦ by norm_num) (fun _ ↦ abs_nonneg _)
          (continuous_abs.comp (continuous_fst.sub continuous_snd))
          (fun x ↦ by simp [ℓ₂]) hs
      @UniformContinuous
        (BorelTargetKernelMap MeasurableSet.univ (fun _ _ ↦ by simp) (M2Set ℓ₁ ℓ₂))
        (BorelTargetMeasureMap (M2Set ℓ₁ ℓ₂) (M2Set ℓ₁ ℓ₂))
        instSubDom.toUniformSpace instCodBM.toUniformSpace
        (fun g ↦ ⟨pushforwardBorelMap MeasurableSet.univ (fun _ _ ↦ by simp) g.1, g.2⟩) := by
  intro ℓ₁ ℓ₂
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq ℝ
  let δ₀ : ProbabilityMeasure (ℝ → ℂ) := ⟨Measure.dirac 0, inferInstance⟩
  have hae0 : ∀ (φ : (ℝ → ℂ) → ℂ) (_ : Measurable φ) (_ : φ 0 = 0),
      φ =ᵐ[(δ₀ : Measure (ℝ → ℂ))] 0 := by
    intro φ hφ_meas hφ0
    rw [Filter.EventuallyEq, ae_iff]
    change Measure.dirac (0 : ℝ → ℂ) (φ ⁻¹' {0})ᶜ = 0
    rw [Measure.dirac_apply' _ (hφ_meas (measurableSet_singleton 0)).compl]
    simp [hφ0]
  have hdirac : δ₀ ∈ M2Set ℓ₁ ℓ₂ := by
    refine ⟨fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · have hae := hae0 (fun t : ℝ → ℂ ↦ t x) (measurable_pi_apply x) rfl
      refine ⟨(MemLp.zero).ae_eq hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
      simp [ℓ₁]
    · have hae := hae0 (fun t : ℝ → ℂ ↦ t x₁ - t x₂)
        ((measurable_pi_apply x₁).sub (measurable_pi_apply x₂)) (by simp)
      refine ⟨(MemLp.zero).ae_eq hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
      simp [ℓ₂, abs_nonneg]
  exact ⟨δ₀, s, hs, hdirac,
    cor4_1_uniformContinuous (fun _ ↦ by norm_num) (fun _ ↦ abs_nonneg _)
      (continuous_abs.comp (continuous_fst.sub continuous_snd))
      (fun x ↦ by simp)
      MeasurableSet.univ (fun _ _ ↦ by simp) hs⟩

/-- **Counterexample showing density of `S₀` is necessary in Corollary 4.1 (`cor:4.1`)**:
taking `S = ℝ`, `ℓ₁ ≡ 1`, `ℓ₂(s₁, s₂) = |s₁ - s₂|`, `V = univ`, and the constant (non-dense)
sequence `s l = 0`, there exist `g₁, g₂ ∈ ℬ(ℓ₁, ℓ₂; ℓ₁, ℓ₂)` with `l2FieldDist ... s g₁ g₂ = 0`
whose induced pushforward maps `g₁_* ≠ g₂_*` differ (hence `g ↦ g_*` is not continuous, let
alone uniformly continuous, for any `T₀`/metric topology on `BorelTargetMeasureMap`). -/
theorem cor4_1_without_dense_counterexample :
    let ℓ₁ : ℝ → ℝ := fun _ ↦ 1
    let ℓ₂ : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    let s : ℕ → ℝ := fun _ ↦ 0
    ∃ g₁ g₂ : BorelTargetKernelMap (𝔑 := M2Set ℓ₁ ℓ₂) (V := Set.univ)
        MeasurableSet.univ (fun _ _ ↦ by simp) (M2Set ℓ₁ ℓ₂),
      ¬ DenseRange s ∧
      l2FieldDist (V := Set.univ) MeasurableSet.univ (fun _ _ ↦ by simp) s g₁.1 g₂.1 = 0 ∧
      pushforwardBorelMap MeasurableSet.univ (fun _ _ ↦ by simp) g₁.1 ≠
        pushforwardBorelMap MeasurableSet.univ (fun _ _ ↦ by simp) g₂.1 := by
  intro ℓ₁ ℓ₂ s
  let f : ℝ → ℂ := fun r ↦ ((min (1 : ℝ) |r| : ℝ) : ℂ)
  let δ₀ : ProbabilityMeasure (ℝ → ℂ) := ⟨Measure.dirac 0, inferInstance⟩
  let δf : ProbabilityMeasure (ℝ → ℂ) := ⟨Measure.dirac f, inferInstance⟩
  have hδ₀_mem : δ₀ ∈ M2Set ℓ₁ ℓ₂ := by
    refine ⟨fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · have hae : (fun t : ℝ → ℂ ↦ t x) =ᵐ[(δ₀ : Measure (ℝ → ℂ))] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        have hm : MeasurableSet ((fun t : ℝ → ℂ ↦ t x) ⁻¹' {0})ᶜ :=
          ((measurable_pi_apply x) (measurableSet_singleton 0)).compl
        change Measure.dirac (0 : ℝ → ℂ) ((fun t : ℝ → ℂ ↦ t x) ⁻¹' {0})ᶜ = 0
        rw [Measure.dirac_apply' _ hm]
        simp
      refine ⟨MemLp.zero.ae_eq hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
      simp [ℓ₁]
    · have hae : (fun t : ℝ → ℂ ↦ t x₁ - t x₂) =ᵐ[(δ₀ : Measure (ℝ → ℂ))] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        have hm : MeasurableSet ((fun t : ℝ → ℂ ↦ t x₁ - t x₂) ⁻¹' {0})ᶜ :=
          (((measurable_pi_apply x₁).sub (measurable_pi_apply x₂))
            (measurableSet_singleton 0)).compl
        change Measure.dirac (0 : ℝ → ℂ) ((fun t : ℝ → ℂ ↦ t x₁ - t x₂) ⁻¹' {0})ᶜ = 0
        rw [Measure.dirac_apply' _ hm]
        simp
      refine ⟨MemLp.zero.ae_eq hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
      simp [ℓ₂, abs_nonneg]
  have hδf_mem : δf ∈ M2Set ℓ₁ ℓ₂ := by
    refine ⟨fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · have hae : (fun t : ℝ → ℂ ↦ t x) =ᵐ[(δf : Measure (ℝ → ℂ))] fun _ ↦ f x := by
        rw [Filter.EventuallyEq, ae_iff]
        have hm : MeasurableSet ((fun t : ℝ → ℂ ↦ t x) ⁻¹' {f x})ᶜ :=
          ((measurable_pi_apply x) (measurableSet_singleton (f x))).compl
        change Measure.dirac f ((fun t : ℝ → ℂ ↦ t x) ⁻¹' {f x})ᶜ = 0
        rw [Measure.dirac_apply' _ hm]
        simp
      have hmem : MemLp (fun t : ℝ → ℂ ↦ t x) 2 (δf : Measure (ℝ → ℂ)) :=
        (memLp_const (f x)).ae_eq hae.symm
      refine ⟨hmem, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, toReal_eNorm,
        f, Complex.norm_real, Real.norm_eq_abs]
      calc
        |(min (1 : ℝ) |x|)| = min (1 : ℝ) |x| :=
          abs_of_nonneg (le_min zero_le_one (abs_nonneg x))
        _ ≤ 1 := min_le_left _ _
    · have hae : (fun t : ℝ → ℂ ↦ t x₁ - t x₂) =ᵐ[(δf : Measure (ℝ → ℂ))]
          fun _ ↦ f x₁ - f x₂ := by
        rw [Filter.EventuallyEq, ae_iff]
        have hm : MeasurableSet ((fun t : ℝ → ℂ ↦ t x₁ - t x₂) ⁻¹' {f x₁ - f x₂})ᶜ :=
          (((measurable_pi_apply x₁).sub (measurable_pi_apply x₂))
            (measurableSet_singleton (f x₁ - f x₂))).compl
        change Measure.dirac f ((fun t : ℝ → ℂ ↦ t x₁ - t x₂) ⁻¹' {f x₁ - f x₂})ᶜ = 0
        rw [Measure.dirac_apply' _ hm]
        simp
      have hmem : MemLp (fun t : ℝ → ℂ ↦ t x₁ - t x₂) 2 (δf : Measure (ℝ → ℂ)) :=
        (memLp_const (f x₁ - f x₂)).ae_eq hae.symm
      refine ⟨hmem, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, toReal_eNorm,
        f, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hmin1 : |(min (1 : ℝ) |x₁| - min (1 : ℝ) |x₂|)| ≤ |(|x₁| - |x₂|)| := by
        rw [abs_le]
        constructor
        · have h1 := min_le_min_left (1 : ℝ) (show |x₂| ≤ |x₁| + |(|x₁| - |x₂|)| by
            linarith [neg_le_abs (|x₁| - |x₂|)])
          have h2 : min (1 : ℝ) (|x₁| + |(|x₁| - |x₂|)|) ≤
              min (1 : ℝ) |x₁| + |(|x₁| - |x₂|)| := by
            rcases le_total 1 |x₁| with hle | hle
            · simp [min_eq_left hle,
                min_eq_left (hle.trans (le_add_of_nonneg_right (abs_nonneg _))), abs_nonneg]
            · rw [min_eq_right hle]
              exact min_le_right _ _
          linarith
        · have h1 := min_le_min_left (1 : ℝ) (show |x₁| ≤ |x₂| + |(|x₁| - |x₂|)| by
            linarith [le_abs_self (|x₁| - |x₂|)])
          have h2 : min (1 : ℝ) (|x₂| + |(|x₁| - |x₂|)|) ≤
              min (1 : ℝ) |x₂| + |(|x₁| - |x₂|)| := by
            rcases le_total 1 |x₂| with hle | hle
            · simp [min_eq_left hle,
                min_eq_left (hle.trans (le_add_of_nonneg_right (abs_nonneg _))), abs_nonneg]
            · rw [min_eq_right hle]
              exact min_le_right _ _
          linarith
      exact hmin1.trans (abs_abs_sub_abs_le_abs_sub x₁ x₂)
  let g₁ : BorelTargetKernelMap (𝔑 := M2Set ℓ₁ ℓ₂) (V := Set.univ)
      MeasurableSet.univ (fun _ _ ↦ by simp) (M2Set ℓ₁ ℓ₂) :=
    ⟨⟨fun _ _ ↦ 0, measurable_const⟩, fun η ↦ by
      have hpush : pushforwardMap MeasurableSet.univ (fun _ _ ↦ by simp)
          ⟨fun _ _ ↦ (0 : ℝ → ℂ), measurable_const⟩ η = δ₀ := by
        apply ProbabilityMeasure.toMeasure_injective
        ext A hA
        rw [pushforwardMap_apply MeasurableSet.univ (fun _ _ ↦ by simp) _ η hA]
        simp only [restrictToSubtype_apply]
        by_cases h0 : (0 : ℝ → ℂ) ∈ A
        · have hpre : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ (0 : ℝ → ℂ)) ⁻¹' A = Set.univ := by
            ext v; simp [h0]
          have huniv : (η.1 : Measure (ℝ → ℂ)) Set.univ = 1 := by simp
          rw [hpre, Set.image_univ, Subtype.range_coe, huniv]
          simp [δ₀, Measure.dirac_apply' _ hA, h0]
        · have hpre : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ (0 : ℝ → ℂ)) ⁻¹' A = ∅ := by
            ext v; simp [h0]
          rw [hpre, Set.image_empty, measure_empty]
          simp [δ₀, Measure.dirac_apply' _ hA, h0]
      rwa [hpush]⟩
  let g₂ : BorelTargetKernelMap (𝔑 := M2Set ℓ₁ ℓ₂) (V := Set.univ)
      MeasurableSet.univ (fun _ _ ↦ by simp) (M2Set ℓ₁ ℓ₂) :=
    ⟨⟨fun _ _ ↦ f, measurable_const⟩, fun η ↦ by
      have hpush : pushforwardMap MeasurableSet.univ (fun _ _ ↦ by simp)
          ⟨fun _ _ ↦ f, measurable_const⟩ η = δf := by
        apply ProbabilityMeasure.toMeasure_injective
        ext A hA
        rw [pushforwardMap_apply MeasurableSet.univ (fun _ _ ↦ by simp) _ η hA]
        simp only [restrictToSubtype_apply]
        by_cases hfA : f ∈ A
        · have hpre : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ f) ⁻¹' A = Set.univ := by
            ext v; simp [hfA]
          have huniv : (η.1 : Measure (ℝ → ℂ)) Set.univ = 1 := by simp
          rw [hpre, Set.image_univ, Subtype.range_coe, huniv]
          simp [δf, Measure.dirac_apply' _ hA, hfA]
        · have hpre : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ f) ⁻¹' A = ∅ := by
            ext v; simp [hfA]
          rw [hpre, Set.image_empty, measure_empty]
          simp [δf, Measure.dirac_apply' _ hA, hfA]
      rwa [hpush]⟩
  refine ⟨g₁, g₂, ?_, ?_, ?_⟩
  · intro hdense
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp
      (hdense.closure_eq ▸ Set.mem_univ (1 : ℝ)) (1 / 2 : ℝ) (by norm_num)
    simp only [s, Real.dist_eq, sub_zero, abs_one] at hn
    norm_num at hn
  · unfold l2FieldDist
    have hterm0 : ∀ l : ℕ,
        l2FieldTerm MeasurableSet.univ (fun _ _ ↦ by simp) s g₁.1 g₂.1 l = 0 := by
      intro l
      unfold l2FieldTerm
      have hzero : ∀ η : M2Set ℓ₁ ℓ₂,
          ennrealRatioOneAdd (eLpNorm (fun v : (Set.univ : Set (ℝ → ℂ)) ↦
            g₁.1 η v (s l) - g₂.1 η v (s l)) 2
            (restrictToSubtype MeasurableSet.univ η.1 (by simp))) = 0 := by
        intro η
        have hfn : (fun v : (Set.univ : Set (ℝ → ℂ)) ↦ g₁.1 η v (s l) - g₂.1 η v (s l)) = 0 := by
          ext v
          simp [g₁, g₂, s, f]
        rw [hfn, eLpNorm_zero, ennrealRatioOneAdd_zero]
      simp_rw [hzero]
      have : Nonempty (M2Set ℓ₁ ℓ₂) := ⟨⟨δ₀, hδ₀_mem⟩⟩
      exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨_, rfl⟩; rfl))
        (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩ ⟨⟨δ₀, hδ₀_mem⟩, rfl⟩)
    simp [hterm0]
  · intro heq
    have hη₀ : pushforwardMap MeasurableSet.univ (fun _ _ ↦ by simp) g₁.1 ⟨δ₀, hδ₀_mem⟩ =
        pushforwardMap MeasurableSet.univ (fun _ _ ↦ by simp) g₂.1 ⟨δ₀, hδ₀_mem⟩ :=
      congrFun (congrArg BorelMeasureMap.toFun heq) ⟨δ₀, hδ₀_mem⟩
    let A : Set (ℝ → ℂ) := {t : ℝ → ℂ | t 1 = 0}
    have hA : MeasurableSet A := (measurable_pi_apply (1 : ℝ)) (measurableSet_singleton 0)
    have h1 := congrArg (fun μ : ProbabilityMeasure (ℝ → ℂ) ↦ (μ : Measure (ℝ → ℂ)) A) hη₀
    rw [pushforwardMap_apply MeasurableSet.univ (fun _ _ ↦ by simp) g₁.1 ⟨δ₀, hδ₀_mem⟩ hA,
      pushforwardMap_apply MeasurableSet.univ (fun _ _ ↦ by simp) g₂.1 ⟨δ₀, hδ₀_mem⟩ hA] at h1
    simp only [g₁, g₂, restrictToSubtype_apply] at h1
    have hpre1 : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ (0 : ℝ → ℂ)) ⁻¹' A = Set.univ := by
      ext v; simp [A]
    have hpre2 : (fun _ : (Set.univ : Set (ℝ → ℂ)) ↦ f) ⁻¹' A = ∅ := by
      ext v; simp [A, f]
    rw [hpre1, hpre2, Set.image_univ, Subtype.range_coe, Set.image_empty, measure_empty] at h1
    simp only [δ₀] at h1
    norm_num at h1

end Papers.arxiv_2512_24441
