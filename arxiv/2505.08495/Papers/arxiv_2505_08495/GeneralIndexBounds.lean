module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08495.IntersectionBounds

/-!
# Section 5 Index Sets, Multiplicity Counters, and Replacement Bounds for `𝓑(n, 2, k₁, k₂)`

This module defines the exponent pair index sets `𝒳₁`, `𝒳₂`, `𝒳`, `𝒴`, `𝒵` and multiplicity
counters `c₁` through `c₅` from Section 5 of `arXiv:2505.08495v1`, proves their exact
cardinalities and sum bounds, and establishes Eq. `(5)` and Lemmas 5.1–5.3 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_08495.idxX1`, `Papers.arxiv_2505_08495.idxX2`,
  `Papers.arxiv_2505_08495.idxX`, `Papers.arxiv_2505_08495.idxY`,
  `Papers.arxiv_2505_08495.idxZ`: exponent pair index sets.
* `Papers.arxiv_2505_08495.countC1`, `Papers.arxiv_2505_08495.countC2`,
  `Papers.arxiv_2505_08495.countC3`, `Papers.arxiv_2505_08495.countC4`,
  `Papers.arxiv_2505_08495.countC5`: fiber-sum multiplicity counters.
* `Papers.arxiv_2505_08495.card_idxX1`, `Papers.arxiv_2505_08495.card_idxX1_eq_succ`,
  `Papers.arxiv_2505_08495.card_idxX2`, `Papers.arxiv_2505_08495.card_idxZ`,
  `Papers.arxiv_2505_08495.disjoint_idxX1_idxX2`,
  `Papers.arxiv_2505_08495.disjoint_idxY_idxZ`: cardinalities and disjointness of index sets.
* `Papers.arxiv_2505_08495.sum_countC1_le`, `Papers.arxiv_2505_08495.sum_countC1_hi_eq`,
  `Papers.arxiv_2505_08495.sum_countC2_le`, `Papers.arxiv_2505_08495.sum_countC3_le`,
  `Papers.arxiv_2505_08495.sum_countC4_le`, `Papers.arxiv_2505_08495.sum_countC5_le`:
  multiplicity counter sum bounds.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge_of_mem_idxX1_le`,
  `IsBallTilingSet.ncard_pairPowerSet_eq_of_mem_idxX1_le_of_ncard_le_two`,
  `IsBallTilingSet.ncard_pairPowerSet_ge_of_mem_idxX1_le_of_ne_neg`,
  `IsBallTilingSet.ncard_pairPowerSet_eq_of_mem_idxX1_le_of_sub_le`,
  `IsBallTilingSet.ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ`,
  `IsBallTilingSet.ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_ncard_le_two`,
  `IsBallTilingSet.ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_even_sum`,
  `IsBallTilingSet.ncard_pairPowerSet_eq_of_mem_idxX2`,
  `IsBallTilingSet.one_notMem_pairPowerSet_of_mem_idxX`:
  Lemma 5.1.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_ncard_pairPowerSet_idxX_ge`,
  `IsBallTilingSet.sum_ncard_pairPowerSet_idxX_ge_of_ncard_le_two`,
  `IsBallTilingSet.two_mul_sum_ncard_pairPowerSet_idxZ_eq`:
  Lemma 5.2 and Eq. `(5)`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_psiPow_add_psi_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.psiPow_eq_zero_of_nonpos_sub_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_psiPow_shift_le`:
  Lemma 5.3.

## Source correspondence

* Section 5 (`L636–643`): `idxX1`, `idxX2`, `idxX`, `idxY`, `idxZ`.
* Section 5, Eq. `(5)` (`L656`): `two_mul_sum_ncard_pairPowerSet_idxZ_eq`.
* Section 5, Lemma 5.1 (`\label{lemma-new4}`, `L672–679`): `ncard_pairPowerSet_ge_of_mem_idxX1_le`,
  `ncard_pairPowerSet_eq_of_mem_idxX1_le_of_ncard_le_two`,
  `ncard_pairPowerSet_ge_of_mem_idxX1_le_of_ne_neg`,
  `ncard_pairPowerSet_eq_of_mem_idxX1_le_of_sub_le`,
  `ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ`,
  `ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_ncard_le_two`,
  `ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_even_sum`,
  `ncard_pairPowerSet_eq_of_mem_idxX2`, `one_notMem_pairPowerSet_of_mem_idxX`.
* Section 5, Lemma 5.2 (`\label{la}`, `L686–688`): `sum_ncard_pairPowerSet_idxX_ge`,
  `sum_ncard_pairPowerSet_idxX_ge_of_ncard_le_two`.
* Section 5, Lemma 5.3 (`\label{ex1}`, `L707–715`): `sum_psiPow_add_psi_le`,
  `psiPow_eq_zero_of_nonpos_sub_le`, `sum_psiPow_shift_le`.
* Section 5 (`L720`, `L747`, `L770–772`, `L811–812`, `L908`, `L933–936`): `countC1`, `countC2`,
  `countC3`, `countC4`, `countC5` and their sum bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Exponent index sets and multiplicity counters -/

/-- The first replacement index set `𝒳₁ = {(i, j) : i ∈ [-k₁, -k₂ - 1], j ∈ [k₂ + 1, k₁],
j - i ≤ k₁ + k₂ + 1}`. -/
def idxX1 (k₁ k₂ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k₁ : ℤ)) (-(k₂ : ℤ) - 1) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
    fun p ↦ p.2 - p.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) + 1

theorem idxX1_def (k₁ k₂ : ℕ) :
    idxX1 k₁ k₂ =
      (Finset.Icc (-(k₁ : ℤ)) (-(k₂ : ℤ) - 1) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
        fun p ↦ p.2 - p.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) + 1 := by
  rfl

/-- The second replacement index set `𝒳₂ = {(i, j) : i ∈ [-k₂ - M, -k₂ - 1], j ∈ [-k₂, k₂]^*}`. -/
def idxX2 (k₂ M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(k₂ : ℤ) - (M : ℤ)) (-(k₂ : ℤ) - 1) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)

theorem idxX2_def (k₂ M : ℕ) :
    idxX2 k₂ M =
      Finset.Icc (-(k₂ : ℤ) - (M : ℤ)) (-(k₂ : ℤ) - 1) ×ˢ
        puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) := by
  rfl

/-- The combined replacement index set `𝒳 = 𝒳₁ ∪ 𝒳₂`. -/
def idxX (k₁ k₂ M : ℕ) : Finset (ℤ × ℤ) :=
  idxX1 k₁ k₂ ∪ idxX2 k₂ M

theorem idxX_def (k₁ k₂ M : ℕ) : idxX k₁ k₂ M = idxX1 k₁ k₂ ∪ idxX2 k₂ M := by rfl

/-- The lower-triangle pair index set `𝒴 = {(i, j) : i ∈ [-k₂, k₂]^*, j ∈ [-k₂, k₁]^*, i ≤ j}`. -/
def idxY (k₁ k₂ : ℕ) : Finset (ℤ × ℤ) :=
  (puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter
    fun p ↦ p.1 ≤ p.2

theorem idxY_def (k₁ k₂ : ℕ) :
    idxY k₁ k₂ =
      (puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter
        fun p ↦ p.1 ≤ p.2 := by
  rfl

/-- The upper-triangle pair index set `𝒵 = {(i, j) : i ∈ [k₂ + 1, k₁], j ∈ [k₂ + 1, k₁], i ≤ j}`. -/
def idxZ (k₁ k₂ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
    fun p ↦ p.1 ≤ p.2

theorem idxZ_def (k₁ k₂ : ℕ) :
    idxZ k₁ k₂ =
      (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
        fun p ↦ p.1 ≤ p.2 := by
  rfl

/-- The multiplicity counter `c₁(ℓ) = |{(a, b) ∈ [k₂ + 1, k₁]² : a + b = ℓ}|`. -/
def countC1 (k₁ k₂ : ℕ) (ℓ : ℤ) : ℕ :=
  ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
    fun p ↦ p.1 + p.2 = ℓ).card

theorem countC1_def (k₁ k₂ : ℕ) (ℓ : ℤ) :
    countC1 k₁ k₂ ℓ =
      ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter
        fun p ↦ p.1 + p.2 = ℓ).card := by
  rfl

/-- The multiplicity counter `c₂(ℓ) = |{(a, b) ∈ [k₂ + 1, k₂ + M] × [k₂ + 1, k₁] : a + b = ℓ}|`. -/
def countC2 (k₁ k₂ M : ℕ) (ℓ : ℤ) : ℕ :=
  ((Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ)) ×ˢ
    Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter fun p ↦ p.1 + p.2 = ℓ).card

theorem countC2_def (k₁ k₂ M : ℕ) (ℓ : ℤ) :
    countC2 k₁ k₂ M ℓ =
      ((Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ)) ×ˢ
        Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).filter fun p ↦ p.1 + p.2 = ℓ).card := by
  rfl

/-- The multiplicity counter `c₃(ℓ) = |{(a, b) ∈ [k₂ + 1, k₁] × [-k₂, k₂]^* : a + b = ℓ}|`. -/
def countC3 (k₁ k₂ : ℕ) (ℓ : ℤ) : ℕ :=
  ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)).filter
    fun p ↦ p.1 + p.2 = ℓ).card

theorem countC3_def (k₁ k₂ : ℕ) (ℓ : ℤ) :
    countC3 k₁ k₂ ℓ =
      ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)).filter
        fun p ↦ p.1 + p.2 = ℓ).card := by
  rfl

/-- The multiplicity counter `c₄(ℓ) = |{(i₂, j₁) ∈ [-k₂, k₂]^* × [-k₂, k₂]^* : j₁ - i₂ = ℓ}|`. -/
def countC4 (k₂ : ℕ) (ℓ : ℤ) : ℕ :=
  ((puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)).filter
    fun p ↦ p.2 - p.1 = ℓ).card

theorem countC4_def (k₂ : ℕ) (ℓ : ℤ) :
    countC4 k₂ ℓ =
      ((puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)).filter
        fun p ↦ p.2 - p.1 = ℓ).card := by
  rfl

/-- The multiplicity counter `c₅(ℓ) = |{(j₂, i₁) ∈ [k₂ + 1, k₁] × [-k₂ - M, -k₂ - 1] :
j₂ - i₁ = ℓ}|`. -/
def countC5 (k₁ k₂ M : ℕ) (ℓ : ℤ) : ℕ :=
  ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ
    Finset.Icc (-(k₂ : ℤ) - (M : ℤ)) (-(k₂ : ℤ) - 1)).filter fun p ↦ p.1 - p.2 = ℓ).card

theorem countC5_def (k₁ k₂ M : ℕ) (ℓ : ℤ) :
    countC5 k₁ k₂ M ℓ =
      ((Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) ×ˢ
        Finset.Icc (-(k₂ : ℤ) - (M : ℤ)) (-(k₂ : ℤ) - 1)).filter
          fun p ↦ p.1 - p.2 = ℓ).card := by
  rfl

/-! ### 2. Combinatorial counting lemmas and interval helpers -/

private def pairSumCount (A B : Finset ℤ) (ℓ : ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p ↦ p.1 + p.2 = ℓ).card

theorem sum_card_filter_eq (S : Finset (ℤ × ℤ)) (L : Finset ℤ) (g : ℤ × ℤ → ℤ) :
    ∑ ℓ ∈ L, (S.filter fun p ↦ g p = ℓ).card = (S.filter fun p ↦ g p ∈ L).card := by
  let S' := S.filter fun p ↦ g p ∈ L
  have hcongr : ∑ ℓ ∈ L, (S.filter fun p ↦ g p = ℓ).card =
      ∑ ℓ ∈ L, (S'.filter fun p ↦ g p = ℓ).card := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    congr 1; ext p; simp only [S', Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hℓ⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hcongr, ← Finset.card_eq_sum_card_fiberwise (f := g) (s := S') (t := L)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)]

private theorem sum_pairSumCount_le (A B L : Finset ℤ) :
    ∑ ℓ ∈ L, pairSumCount A B ℓ ≤ A.card * B.card := by
  have h := sum_card_filter_eq (A ×ˢ B) L (fun p ↦ p.1 + p.2)
  dsimp only [pairSumCount]; rw [h]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])

private theorem two_mul_card_triangle (m d : ℕ) (hmd : m ≤ d) :
    2 * ((Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ)).filter
      fun p : ℤ × ℤ ↦ p.1 + p.2 ≤ (m : ℤ) + 1).card = m * (m + 1) := by
  let S := (Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ)).filter
    fun p : ℤ × ℤ ↦ p.1 + p.2 ≤ (m : ℤ) + 1
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S)
    (t := Finset.Icc (1 : ℤ) (m : ℤ)) fun p hp ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hrow : ∀ a ∈ Finset.Icc (1 : ℤ) (m : ℤ),
      (S.filter fun p ↦ p.1 = a).card = m + 1 - a.toNat := by
    intro a ha; rw [Finset.mem_Icc] at ha
    have hbij : S.filter (fun p ↦ p.1 = a) =
        (Finset.Icc (1 : ℤ) ((m : ℤ) + 1 - a)).image fun b ↦ (a, b) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      refine ⟨fun ⟨⟨⟨_, hy⟩, _⟩, hxa⟩ ↦ ⟨y, ⟨hy.1, by omega⟩, hxa.symm, rfl⟩,
        fun ⟨b, hb, hax, hby⟩ ↦ ⟨⟨⟨hax ▸ ha, hby ▸ hb.1, by omega⟩, by omega⟩, hax.symm⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Int.card_Icc]
    omega
  rw [hfib, Finset.sum_congr rfl hrow]; clear hfib hrow S
  induction m with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have htop : n + 1 + 1 - ((n + 1 : ℕ) : ℤ).toNat = 1 := by
      rw [Int.toNat_natCast]; omega
    have hshift : ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), (n + 1 + 1 - x.toNat) =
        ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ), ((n + 1 - x.toNat) + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mem_Icc] at hx; omega
    rw [htop, hshift, Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, smul_eq_mul,
      mul_one]
    have ih' := ih (by omega); simp only [add_sub_cancel_right, Int.toNat_natCast] at ih' ⊢
    linarith only [ih']

private theorem card_triangle (m d : ℕ) (hmd : m ≤ d) :
    ((Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ)).filter
      fun p : ℤ × ℤ ↦ p.1 + p.2 ≤ (m : ℤ) + 1).card = m * (m + 1) / 2 := by
  have h := two_mul_card_triangle m d hmd; omega

private theorem card_eq_triangle_div_two (S : Finset (ℤ × ℤ)) (m d : ℕ) (hmd : m ≤ d)
    (f : ℤ × ℤ → ℤ × ℤ) (g : ℤ × ℤ → ℤ × ℤ)
    (hmaps : ∀ p ∈ S,
      f p ∈ (Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ)).filter
        fun q : ℤ × ℤ ↦ q.1 + q.2 ≤ (m : ℤ) + 1)
    (hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, f p₁ = f p₂ → p₁ = p₂)
    (hsurj : ∀ q ∈ (Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ)).filter
      (fun q : ℤ × ℤ ↦ q.1 + q.2 ≤ (m : ℤ) + 1), g q ∈ S ∧ f (g q) = q) :
    S.card = m * (m + 1) / 2 := by
  rw [Finset.card_bij (fun p _ ↦ f p) hmaps hinj
    (fun q hq ↦ ⟨g q, (hsurj q hq).1, (hsurj q hq).2⟩), card_triangle m d hmd]

theorem two_mul_half_mul_succ (d : ℕ) : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
  rcases Nat.even_mul_succ_self d with ⟨v, hv⟩; omega

theorem sq_sub_self_eq_mul_pred (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; rw [sq, Nat.mul_succ, Nat.add_sub_cancel]

theorem mem_puncturedIcc_of_bounds (k₁ k₂ : ℕ) (x : ℤ)
    (h1 : -(k₂ : ℤ) ≤ x) (h2 : x ≤ (k₁ : ℤ)) (h3 : x ≠ 0) :
    x ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
  mem_puncturedIcc.mpr ⟨h1, h2, h3⟩

theorem mem_puncturedIcc_left (k₁ k₂ : ℕ) (x : ℤ)
    (hlo : -(k₁ : ℤ) ≤ x) (hhi : x ≤ (k₂ : ℤ)) (hne : x ≠ 0) :
    x ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ) :=
  mem_puncturedIcc.mpr ⟨hlo, hhi, hne⟩

theorem mem_puncturedIcc_diff (k₁ k₂ : ℕ) (x : ℤ)
    (hlo : -2 * (k₂ : ℤ) ≤ x) (hhi : x ≤ (k₁ : ℤ) + (k₂ : ℤ)) (hne : x ≠ 0) :
    x ∈ puncturedIcc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ)) :=
  mem_puncturedIcc.mpr ⟨hlo, hhi, hne⟩

theorem mem_idxX_bounds {k₁ k₂ M : ℕ} (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) {p : ℤ × ℤ}
    (hp : p ∈ idxX k₁ k₂ M) :
    p.1 ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ) ∧
      p.2 ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ∧ p.1 ≠ p.2 ∧ p.1 ≤ -(k₂ : ℤ) - 1 := by
  have hM_int : (M : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by omega
  rcases Finset.mem_union.mp (idxX_def k₁ k₂ M ▸ hp) with hp1 | hp2
  · simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1
    exact ⟨mem_puncturedIcc_left k₁ k₂ p.1 (by omega) (by omega) (by omega),
      mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega), by omega, by omega⟩
  · simp only [idxX2_def, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hp2
    exact ⟨mem_puncturedIcc_left k₁ k₂ p.1 (by omega) (by omega) (by omega),
      mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega), by omega, by omega⟩

theorem sum_le_sum_of_injOn {α β : Type*}
    (s : Finset α) (t : Finset β) (f : α → β) (g : α → ℕ) (h : β → ℕ)
    (hmaps : ∀ x ∈ s, f x ∈ t) (hinj : Set.InjOn f s) (hle : ∀ x ∈ s, g x ≤ h (f x)) :
    ∑ x ∈ s, g x ≤ ∑ y ∈ t, h y := by
  classical
  exact (Finset.sum_le_sum hle).trans ((Finset.sum_image hinj).symm.trans_le
    (Finset.sum_le_sum_of_subset fun _ hx ↦
      let ⟨x, hxs, hfx⟩ := Finset.mem_image.mp hx; hfx ▸ hmaps x hxs))

theorem sum_le_sum_of_injOn_filter {α β : Type*}
    (s : Finset α) (t : Finset β) (P : α → Prop)
    (f : α → β) (g : α → ℕ) (h : β → ℕ)
    (hzero : ∀ x ∈ s, ¬ P x → g x = 0) (hmaps : ∀ x ∈ s, P x → f x ∈ t)
    (hinj : Set.InjOn f {x ∈ s | P x}) (hle : ∀ x ∈ s, P x → g x ≤ h (f x)) :
    ∑ x ∈ s, g x ≤ ∑ y ∈ t, h y := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s P g,
    Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2,
    add_zero]
  refine sum_le_sum_of_injOn (s.filter P) t f g h
    (fun x hx ↦ let ⟨hxs, hP⟩ := Finset.mem_filter.mp hx; hmaps x hxs hP)
    (fun x hx y hy heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy; exact hinj hx hy heq)
    (fun x hx ↦ let ⟨hxs, hP⟩ := Finset.mem_filter.mp hx; hle x hxs hP)

theorem sum_pairOp_mul_le (A B : Finset ℤ) {α : Type*} (R : Finset α)
    (L : Finset ℤ) (op : ℤ × ℤ → ℤ) (P : (ℤ × ℤ) × α → Prop) [DecidablePred P]
    (hL : ∀ q ∈ (A ×ˢ B) ×ˢ R, P q → op q.1 ∈ L) (w : ℤ → α → ℕ) :
    ∑ q ∈ ((A ×ˢ B) ×ˢ R).filter P, w (op q.1) q.2 ≤
      ∑ ℓ ∈ L, ((A ×ˢ B).filter fun p ↦ op p = ℓ).card * ∑ r ∈ R, w ℓ r := by
  let S := ((A ×ˢ B) ×ˢ R).filter P
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : (ℤ × ℤ) × α ↦ op q.1)
    (s := S) (t := L) (f := fun q ↦ w (op q.1) q.2) fun q hq ↦ by
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq; exact hL q hq1 hq2]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hcongr : ∑ q ∈ S.filter (fun q ↦ op q.1 = ℓ), w (op q.1) q.2 =
      ∑ q ∈ S.filter (fun q ↦ op q.1 = ℓ), w ℓ q.2 :=
    Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [hcongr]
  have hsub : S.filter (fun q ↦ op q.1 = ℓ) ⊆
      ((A ×ˢ B).filter (fun p ↦ op p = ℓ)) ×ˢ R := by
    intro q hq; obtain ⟨hqS, hqℓ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqS; obtain ⟨hp, hr⟩ := Finset.mem_product.mp hqP
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hqℓ⟩, hr⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_; rw [Finset.sum_product]; simp

theorem sum_prod_psiPow_le {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) (ℓ : ℤ)
    (U V : Finset ℤ) (s : ℤ → ℤ) (op : ℤ → ℤ → ℤ)
    (hlo : ∀ u ∈ U, -((k₁ : ℤ) + (k₂ : ℤ)) ≤ s u) (hhi : ∀ u ∈ U, s u ≤ 0)
    (hmaps : ∀ u ∈ U, ∀ v ∈ V, op u v ∈ Finset.Icc (s u) (s u + (k₁ : ℤ) + (k₂ : ℤ)))
    (hinj : ∀ u ∈ U, Set.InjOn (op u) V) :
    ∑ r ∈ U ×ˢ V, psiPow T ℓ (op r.1 r.2) ≤ U.card * T.ncard := by
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum (g := fun _ ↦ T.ncard) fun u hu ↦ ?_).trans ?_
  · exact (sum_le_sum_of_injOn V (Finset.Icc (s u) (s u + (k₁ : ℤ) + (k₂ : ℤ))) (op u) _ _
      (hmaps u hu) (hinj u hu) (fun _ _ ↦ le_rfl)).trans
      (h.sum_psiPow_le hk ℓ (hlo u hu) (hhi u hu))
  · rw [Finset.sum_const, smul_eq_mul]

theorem disjoint_idxX1_idxX2 (k₁ k₂ M : ℕ) : Disjoint (idxX1 k₁ k₂) (idxX2 k₂ M) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  simp only [idxX1_def, idxX2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    mem_puncturedIcc] at hp1 hp2
  omega

theorem disjoint_idxY_idxZ (k₁ k₂ : ℕ) : Disjoint (idxY k₁ k₂) (idxZ k₁ k₂) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  simp only [idxY_def, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hp1
  simp only [idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp2
  omega

theorem card_idxX2 (k₂ M : ℕ) : (idxX2 k₂ M).card = 2 * M * k₂ := by
  rw [idxX2_def, Finset.card_product, Int.card_Icc, card_puncturedIcc_neg_natCast_natCast]
  have h1 : (-(k₂ : ℤ) - 1 + 1 - (-(k₂ : ℤ) - (M : ℤ))).toNat = M := by omega
  rw [h1]; ring

theorem card_idxX1 {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    (idxX1 k₁ k₂).card = (k₁ - k₂) * (k₁ - k₂ + 1) / 2 := by
  refine card_eq_triangle_div_two (idxX1 k₁ k₂) (k₁ - k₂) (k₁ - k₂) le_rfl
    (fun p ↦ (-p.1 - (k₂ : ℤ), p.2 - (k₂ : ℤ)))
    (fun q ↦ (-q.1 - (k₂ : ℤ), q.2 + (k₂ : ℤ)))
    (fun p hp ↦ by
      simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega)
    (fun p₁ _ p₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun q hq ↦ by
      simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, Prod.ext (by omega) (by omega)⟩)

theorem card_idxX1_eq_succ {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    ((idxX1 k₁ k₂).filter fun p ↦ p.2 - p.1 = (k₁ : ℤ) + (k₂ : ℤ) + 1).card = k₁ - k₂ := by
  have hbij : ((idxX1 k₁ k₂).filter fun p ↦ p.2 - p.1 = (k₁ : ℤ) + (k₂ : ℤ) + 1).card =
      (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).card := by
    refine Finset.card_bij (fun p _ ↦ -p.1)
      (fun p hp ↦ by
        simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        omega)
      (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq ↦ by
        simp only [Finset.mem_filter] at hp₁ hp₂; dsimp only at heq
        exact Prod.ext (by omega) (by omega))
      (fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        refine ⟨(-a, (k₁ : ℤ) + (k₂ : ℤ) + 1 - a), ?_, by simp⟩
        simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega)
  rw [hbij, Int.card_Icc]; omega

theorem card_idxZ {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    (idxZ k₁ k₂).card = (k₁ - k₂) * (k₁ - k₂ + 1) / 2 := by
  refine card_eq_triangle_div_two (idxZ k₁ k₂) (k₁ - k₂) (k₁ - k₂) le_rfl
    (fun p ↦ (p.1 - (k₂ : ℤ), (k₁ : ℤ) + 1 - p.2))
    (fun q ↦ (q.1 + (k₂ : ℤ), (k₁ : ℤ) + 1 - q.2))
    (fun p hp ↦ by
      simp only [idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega)
    (fun p₁ _ p₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun q hq ↦ by
      simp only [idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, Prod.ext (by omega) (by omega)⟩)

theorem sum_countC1_le {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (L : Finset ℤ) :
    ∑ ℓ ∈ L, countC1 k₁ k₂ ℓ ≤ (k₁ - k₂) ^ 2 := by
  have h := sum_pairSumCount_le (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ))
    (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)) L
  rw [Int.card_Icc] at h
  have hc : ((k₁ : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = k₁ - k₂ := by omega
  rw [hc, ← sq] at h; exact h

theorem sum_countC1_hi_eq {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ)), countC1 k₁ k₂ ℓ =
      (k₁ - k₂) * (k₁ - k₂ + 1) / 2 := by
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) (2 * (k₁ : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  rw [Finset.sum_congr rfl fun ℓ _ ↦ countC1_def k₁ k₂ ℓ,
    sum_card_filter_eq (A ×ˢ A) L (fun p ↦ p.1 + p.2)]
  refine card_eq_triangle_div_two ((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ L) (k₁ - k₂) (k₁ - k₂)
    le_rfl (fun p ↦ ((k₁ : ℤ) + 1 - p.1, (k₁ : ℤ) + 1 - p.2))
    (fun q ↦ ((k₁ : ℤ) + 1 - q.1, (k₁ : ℤ) + 1 - q.2))
    (fun p hp ↦ by
      simp only [A, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
    (fun p₁ _ p₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun q hq ↦ by
      simp only [A, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, Prod.ext (by omega) (by omega)⟩)

theorem sum_countC2_le {k₁ k₂ M : ℕ} (hk : k₂ ≤ k₁) (L : Finset ℤ) :
    ∑ ℓ ∈ L, countC2 k₁ k₂ M ℓ ≤ M * (k₁ - k₂) := by
  have h := sum_pairSumCount_le (Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ)))
    (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)) L
  rw [Int.card_Icc, Int.card_Icc] at h
  have hc1 : ((k₂ : ℤ) + (M : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = M := by omega
  have hc2 : ((k₁ : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = k₁ - k₂ := by omega
  rw [hc1, hc2] at h; exact h

theorem sum_countC3_le {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) {L : Finset ℤ}
    (hL : ∀ ℓ ∈ L, (k₁ : ℤ) + 1 ≤ ℓ) :
    ∑ ℓ ∈ L, countC3 k₁ k₂ ℓ ≤ (k₁ - k₂) * k₂ := by
  have hcongr : ∑ ℓ ∈ L, countC3 k₁ k₂ ℓ =
      ∑ ℓ ∈ L, pairSumCount (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ))
        (Finset.Icc (1 : ℤ) (k₂ : ℤ)) ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_lo := hL ℓ hℓ
    rw [countC3_def]; dsimp only [pairSumCount]; congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc]; omega
  rw [hcongr]
  have h := sum_pairSumCount_le (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ))
    (Finset.Icc (1 : ℤ) (k₂ : ℤ)) L
  rw [Int.card_Icc, Int.card_Icc] at h
  have hc1 : ((k₁ : ℤ) + 1 - ((k₂ : ℤ) + 1)).toNat = k₁ - k₂ := by omega
  have hc2 : ((k₂ : ℤ) + 1 - 1).toNat = k₂ := by omega
  rw [hc1, hc2] at h; exact h

theorem sum_countC4_le (k₂ : ℕ) :
    ∑ ℓ ∈ Finset.Icc (-2 * (k₂ : ℤ)) (-(k₂ : ℤ) - 1), countC4 k₂ ℓ ≤ k₂ * (k₂ + 1) / 2 := by
  let L := Finset.Icc (-2 * (k₂ : ℤ)) (-(k₂ : ℤ) - 1)
  let I := puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ)
  rw [Finset.sum_congr rfl fun ℓ _ ↦ countC4_def k₂ ℓ,
    sum_card_filter_eq (I ×ˢ I) L (fun p ↦ p.2 - p.1)]
  exact le_of_eq (card_eq_triangle_div_two ((I ×ˢ I).filter fun p ↦ p.2 - p.1 ∈ L) k₂ k₂ le_rfl
    (fun p ↦ ((k₂ : ℤ) + 1 - p.1, p.2 + (k₂ : ℤ) + 1))
    (fun q ↦ ((k₂ : ℤ) + 1 - q.1, q.2 - (k₂ : ℤ) - 1))
    (fun p hp ↦ by
      simp only [I, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hp ⊢; omega)
    (fun p₁ _ p₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun q hq ↦ by
      simp only [I, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mem_puncturedIcc] at hq ⊢
      exact ⟨by omega, Prod.ext (by omega) (by omega)⟩))

theorem sum_countC5_le {k₁ k₂ M : ℕ} (hM : M ≤ k₁ - k₂) :
    ∑ ℓ ∈ Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ) + (M : ℤ)),
      countC5 k₁ k₂ M ℓ ≤ M * (M + 1) / 2 := by
  let L := Finset.Icc ((k₁ : ℤ) + (k₂ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ) + (M : ℤ))
  let A := Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)
  let B := Finset.Icc (-(k₂ : ℤ) - (M : ℤ)) (-(k₂ : ℤ) - 1)
  rw [Finset.sum_congr rfl fun ℓ _ ↦ countC5_def k₁ k₂ M ℓ,
    sum_card_filter_eq (A ×ˢ B) L (fun p ↦ p.1 - p.2)]
  exact le_of_eq (card_eq_triangle_div_two ((A ×ˢ B).filter fun p ↦ p.1 - p.2 ∈ L) M (k₁ - k₂) hM
    (fun p ↦ ((k₂ : ℤ) + (M : ℤ) + 1 + p.2, (k₁ : ℤ) + 1 - p.1))
    (fun q ↦ ((k₁ : ℤ) + 1 - q.2, q.1 - (k₂ : ℤ) - (M : ℤ) - 1))
    (fun p hp ↦ by
      simp only [A, B, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
    (fun p₁ _ p₂ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun q hq ↦ by
      simp only [A, B, L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, Prod.ext (by omega) (by omega)⟩))

/-! ### 3. Replacement cardinalities and fiber-sum bounds -/

namespace IsBallTilingSet

section CommGroup

variable {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! #### Lemma 5.1 -/

private theorem mem_idxX1_punctured {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂) :
    i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ) ∧
      j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ∧
      0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ) + 1 := by
  simp only [idxX1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij
  exact ⟨mem_puncturedIcc_left k₁ k₂ i (by omega) (by omega) (by omega),
    mem_puncturedIcc_of_bounds k₁ k₂ j (by omega) (by omega) (by omega), by omega, by omega⟩

/-- Lower bound on `|S(i, j)|` for `(i, j) ∈ 𝒳₁` with `j - i ≤ k₁ + k₂`. -/
theorem ncard_pairPowerSet_ge_of_mem_idxX1_le (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hij : (i, j) ∈ idxX1 k₁ k₂) (hle : j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) :
    (pairPowerSet T i j).ncard + (if -i = j then 2 else 1) * psi T (j - i) (-i) j ≥
      T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, hpos, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_ge h hi hj (Or.inl ⟨hpos, hle⟩)

/-- Exact cardinality `|S(i, j)| = |T|^2 - |T| - ψ(j - i, -i, j)` for `(i, j) ∈ 𝒳₁` with
`j - i ≤ k₁ + k₂` when `|T| ≤ 2`. -/
theorem ncard_pairPowerSet_eq_of_mem_idxX1_le_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hT : T.ncard ≤ 2) {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂)
    (hle : j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard - psi T (j - i) (-i) j := by
  obtain ⟨hi, hj, hpos, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_eq_of_ncard_le_two h hT hi hj (Or.inl ⟨hpos, hle⟩)

/-- Lower bound `|S(i, j)| + ψ(j - i, -i, j) ≥ |T|^2 - |T|` for `(i, j) ∈ 𝒳₁` with
`j - i ≤ k₁ + k₂` and `-i ≠ j`. -/
theorem ncard_pairPowerSet_ge_of_mem_idxX1_le_of_ne_neg (h : IsBallTilingSet k₁ k₂ T)
    {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂) (hle : j - i ≤ (k₁ : ℤ) + (k₂ : ℤ))
    (hnij : -i ≠ j) :
    (pairPowerSet T i j).ncard + psi T (j - i) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, hpos, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_ge_of_ne_neg h hi hj hnij (Or.inl ⟨hpos, hle⟩)

/-- Exact cardinality `|S(i, j)| = |T|^2 - |T|` for `(i, j) ∈ 𝒳₁` with `j - i ≤ k₁`. -/
theorem ncard_pairPowerSet_eq_of_mem_idxX1_le_of_sub_le (h : IsBallTilingSet k₁ k₂ T)
    {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂) (hle : j - i ≤ (k₁ : ℤ)) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, hpos, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_eq_of_sub_le h hi hj hpos hle

/-- Lower bound on `|S(i, j)|` for `(i, j) ∈ 𝒳₁` on the boundary `j - i = k₁ + k₂ + 1`. -/
theorem ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hij : (i, j) ∈ idxX1 k₁ k₂) (heq : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      (if -i = j then 2 else 1) * psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥
      T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, _, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_ge_of_eq_succ h hi hj heq

/-- Lower bound on `|S(i, j)|` without the diagonal factor for `(i, j) ∈ 𝒳₁` on the boundary
`j - i = k₁ + k₂ + 1` when `|T| ≤ 2`. -/
theorem ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hT : T.ncard ≤ 2) {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂)
    (heq : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, _, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_ge_of_eq_succ_of_ncard_le_two h hT hi hj heq

/-- Lower bound on `|S(i, j)|` without the diagonal factor for `(i, j) ∈ 𝒳₁` on the boundary
`j - i = k₁ + k₂ + 1` when `2 ∣ k₁ + k₂`. -/
theorem ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_even_sum (h : IsBallTilingSet k₁ k₂ T)
    (heven : 2 ∣ k₁ + k₂) {i j : ℤ} (hij : (i, j) ∈ idxX1 k₁ k₂)
    (heq : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  obtain ⟨hi, hj, _, _⟩ := mem_idxX1_punctured hij
  exact ncard_pairPowerSet_ge_of_eq_succ_of_even_sum h heven hi hj heq

/-- Exact cardinality `|S(i, j)| = |T|^2 - |T|` for `(i, j) ∈ 𝒳₂` when `M ≤ k₁ - k₂`. -/
theorem ncard_pairPowerSet_eq_of_mem_idxX2 (h : IsBallTilingSet k₁ k₂ T) (hM : M ≤ k₁ - k₂)
    {i j : ℤ} (hij : (i, j) ∈ idxX2 k₂ M) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard := by
  simp only [idxX2_def, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hij
  rw [← ncard_pairPowerSet_neg,
    h.ncard_pairPowerSet_of_ne
      (mem_puncturedIcc_of_bounds k₁ k₂ (-i) (by omega) (by omega) (by omega))
      (mem_puncturedIcc_of_bounds k₁ k₂ (-j) (by omega) (by omega) (by omega)) (by omega),
    sq_sub_self_eq_mul_pred]

/-- The group identity `1` does not belong to `S(i, j)` for any `(i, j) ∈ 𝒳` when `M ≤ k₁ - k₂`. -/
theorem one_notMem_pairPowerSet_of_mem_idxX (h : IsBallTilingSet k₁ k₂ T) (hM : M ≤ k₁ - k₂)
    {i j : ℤ} (hij : (i, j) ∈ idxX k₁ k₂ M) :
    (1 : G) ∉ pairPowerSet T i j := by
  rcases Finset.mem_union.mp (idxX_def k₁ k₂ M ▸ hij) with h1 | h2
  · obtain ⟨hi, hj, _, _⟩ := mem_idxX1_punctured h1
    exact one_notMem_pairPowerSet_of_neg_mem h hi hj
  · simp only [idxX2_def, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at h2
    exact one_notMem_pairPowerSet_of_neg_mem h
      (mem_puncturedIcc_of_bounds k₂ k₁ i (by omega) (by omega) (by omega))
      (mem_puncturedIcc_of_bounds k₁ k₂ j (by omega) (by omega) (by omega))

/-! #### Lemma 5.2 and Eq. `(5)` -/

private theorem sum_ncard_pairPowerSet_idxX_ge_aux (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) (w : ℤ × ℤ → ℕ)
    (hEq : ∀ p ∈ idxX1 k₁ k₂, p.2 - p.1 = (k₁ : ℤ) + (k₂ : ℤ) + 1 →
      (pairPowerSet T p.1 p.2).ncard +
        ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 + w p ≥
        T.ncard ^ 2 - T.ncard)
    (hLt : ∀ p ∈ idxX1 k₁ k₂, p.2 - p.1 ≤ (k₁ : ℤ) + (k₂ : ℤ) →
      (pairPowerSet T p.1 p.2).ncard + w p ≥ T.ncard ^ 2 - T.ncard) :
    ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
      (k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) +
      ∑ p ∈ idxX1 k₁ k₂, w p ≥
      ((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard) := by
  rw [idxX_def, Finset.sum_union (disjoint_idxX1_idxX2 k₁ k₂ M)]
  have hX2 : ∑ p ∈ idxX2 k₂ M, (pairPowerSet T p.1 p.2).ncard =
      (2 * M * k₂) * (T.ncard ^ 2 - T.ncard) := by
    rw [Finset.sum_congr rfl fun p hp ↦ ncard_pairPowerSet_eq_of_mem_idxX2 h hM hp,
      Finset.sum_const, card_idxX2, smul_eq_mul]
  let Xeq := (idxX1 k₁ k₂).filter fun p : ℤ × ℤ ↦ p.2 - p.1 = (k₁ : ℤ) + (k₂ : ℤ) + 1
  let Xlt := (idxX1 k₁ k₂).filter fun p : ℤ × ℤ ↦ ¬ (p.2 - p.1 = (k₁ : ℤ) + (k₂ : ℤ) + 1)
  have hsplit1 : ∀ f : ℤ × ℤ → ℕ, ∑ p ∈ idxX1 k₁ k₂, f p = ∑ p ∈ Xeq, f p + ∑ p ∈ Xlt, f p :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have hcard_split : Xeq.card + Xlt.card = (idxX1 k₁ k₂).card :=
    Finset.card_filter_add_card_filter_not _
  have hXeq_card : Xeq.card = k₁ - k₂ := card_idxX1_eq_succ hk
  have hXeq : ∑ p ∈ Xeq, (pairPowerSet T p.1 p.2).ncard +
      Xeq.card * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) +
      ∑ p ∈ Xeq, w p ≥ Xeq.card * (T.ncard ^ 2 - T.ncard) := by
    have hc1 : Xeq.card * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) =
        ∑ _ ∈ Xeq, (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) := by simp
    have hc2 : Xeq.card * (T.ncard ^ 2 - T.ncard) =
        ∑ _ ∈ Xeq, (T.ncard ^ 2 - T.ncard) := by simp
    rw [hc1, hc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp1, hpeq⟩ := Finset.mem_filter.mp hp
    exact hEq p hp1 hpeq
  have hXlt : ∑ p ∈ Xlt, (pairPowerSet T p.1 p.2).ncard +
      ∑ p ∈ Xlt, w p ≥ Xlt.card * (T.ncard ^ 2 - T.ncard) := by
    have hc : Xlt.card * (T.ncard ^ 2 - T.ncard) =
        ∑ _ ∈ Xlt, (T.ncard ^ 2 - T.ncard) := by simp
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp1, hne⟩ := Finset.mem_filter.mp hp
    have hp1' := hp1; simp only [idxX1_def, Finset.mem_filter] at hp1'
    exact hLt p hp1 (by omega)
  rw [hX2, hsplit1 (fun p ↦ (pairPowerSet T p.1 p.2).ncard), hsplit1 w,
    Nat.mul_comm (k₁ - k₂ + 1) (k₁ - k₂), ← card_idxX1 hk, ← hcard_split, ← hXeq_card,
    Nat.add_mul, Nat.add_mul]
  omega

/-- Aggregate lower bound on `∑_{(i, j) ∈ 𝒳} |S(i, j)|`. -/
theorem sum_ncard_pairPowerSet_idxX_ge (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
      (k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) +
      ∑ p ∈ idxX1 k₁ k₂,
        (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 ≥
      ((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard) :=
  sum_ncard_pairPowerSet_idxX_ge_aux h hk hM
    (fun p ↦ (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2)
    (fun p hp hpeq ↦ by
      have hb := ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ h hp hpeq
      rwa [hpeq])
    (fun p hp hle ↦ ncard_pairPowerSet_ge_of_mem_idxX1_le h hp hle)

/-- Aggregate lower bound on `∑_{(i, j) ∈ 𝒳} |S(i, j)|` without the diagonal factor when
`|T| ≤ 2`. -/
theorem sum_ncard_pairPowerSet_idxX_ge_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hT : T.ncard ≤ 2) (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
      (k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) +
      ∑ p ∈ idxX1 k₁ k₂, psi T (p.2 - p.1) (-p.1) p.2 ≥
      ((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard) :=
  sum_ncard_pairPowerSet_idxX_ge_aux h hk hM
    (fun p ↦ psi T (p.2 - p.1) (-p.1) p.2)
    (fun p hp hpeq ↦ by
      have hb := ncard_pairPowerSet_ge_of_mem_idxX1_eq_succ_of_ncard_le_two h hT hp hpeq
      rwa [hpeq])
    (fun p hp hle ↦ by
      have heq := ncard_pairPowerSet_eq_of_mem_idxX1_le_of_ncard_le_two h hT hp hle
      omega)

/-- Exact identity `2 * ∑_{(i, j) ∈ 𝒵} |S(i, j)| = (k₁ - k₂)^2 * (|T|^2 - |T|)`. -/
theorem two_mul_sum_ncard_pairPowerSet_idxZ_eq (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) :
    2 * ∑ p ∈ idxZ k₁ k₂, (pairPowerSet T p.1 p.2).ncard =
      (k₁ - k₂) ^ 2 * (T.ncard ^ 2 - T.ncard) := by
  let Zdiag := (idxZ k₁ k₂).filter fun p : ℤ × ℤ ↦ p.1 = p.2
  let Zoff := (idxZ k₁ k₂).filter fun p : ℤ × ℤ ↦ ¬ (p.1 = p.2)
  have hsplit : ∑ p ∈ idxZ k₁ k₂, (pairPowerSet T p.1 p.2).ncard =
      ∑ p ∈ Zdiag, (pairPowerSet T p.1 p.2).ncard +
        ∑ p ∈ Zoff, (pairPowerSet T p.1 p.2).ncard :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcard_split : Zdiag.card + Zoff.card = (idxZ k₁ k₂).card :=
    Finset.card_filter_add_card_filter_not _
  have hZdiag_card : Zdiag.card = k₁ - k₂ := by
    have hbij : Zdiag.card = (Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          simp only [Zdiag, idxZ_def, Finset.mem_filter, Finset.mem_product] at hp
          exact hp.1.1.1)
        (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq ↦ by
          simp only [Zdiag, Finset.mem_filter] at hp₁ hp₂; dsimp only at heq
          exact Prod.ext heq (hp₁.2.symm.trans (heq.trans hp₂.2)))
        (fun a ha ↦ ⟨(a, a), by
          simp only [Zdiag, idxZ_def, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨ha, ha⟩, le_rfl⟩, trivial⟩, rfl⟩)
    rw [hbij, Int.card_Icc]; omega
  have hZdiag_sum : ∑ p ∈ Zdiag, (pairPowerSet T p.1 p.2).ncard =
      Zdiag.card * T.ncard.choose 2 := by
    rw [Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_const, smul_eq_mul]
    simp only [Zdiag, idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [hp.2, h.ncard_pairPowerSet_diag
      (mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega))]
  have hZoff_sum : ∑ p ∈ Zoff, (pairPowerSet T p.1 p.2).ncard =
      Zoff.card * (T.ncard ^ 2 - T.ncard) := by
    rw [Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_const, smul_eq_mul]
    simp only [Zoff, idxZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [h.ncard_pairPowerSet_of_ne
      (mem_puncturedIcc_of_bounds k₁ k₂ p.1 (by omega) (by omega) (by omega))
      (mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega)) hp.2,
      sq_sub_self_eq_mul_pred]
  have h2Z : 2 * (idxZ k₁ k₂).card = (k₁ - k₂) * (k₁ - k₂ + 1) := by
    rw [card_idxZ hk, two_mul_half_mul_succ]
  have hch : 2 * T.ncard.choose 2 = T.ncard ^ 2 - T.ncard := by
    rw [Nat.choose_two_right, sq_sub_self_eq_mul_pred]
    rcases Nat.even_mul_pred_self T.ncard with ⟨v, hv⟩; omega
  rw [hsplit, hZdiag_sum, hZoff_sum]
  calc 2 * (Zdiag.card * T.ncard.choose 2 + Zoff.card * (T.ncard ^ 2 - T.ncard))
      = Zdiag.card * (2 * T.ncard.choose 2) +
          (2 * Zoff.card) * (T.ncard ^ 2 - T.ncard) := by ring
    _ = (Zdiag.card + 2 * Zoff.card) * (T.ncard ^ 2 - T.ncard) := by rw [hch]; ring
    _ = (k₁ - k₂) ^ 2 * (T.ncard ^ 2 - T.ncard) := by
        congr 1
        have hrel : Zdiag.card + 2 * Zoff.card = 2 * (idxZ k₁ k₂).card - Zdiag.card := by omega
        rw [hrel, h2Z, hZdiag_card, sq]
        have h1 : (k₁ - k₂) * (k₁ - k₂ + 1) = (k₁ - k₂) * (k₁ - k₂) + (k₁ - k₂) := by ring
        omega

/-! #### Lemma 5.3 -/

/-- Fiber-sum bound over `[-k₂, k₁]^*` and `𝒴 ∪ 𝒵`. -/
theorem sum_psiPow_add_psi_le (h : IsBallTilingSet k₁ k₂ T) (ℓ : ℤ) :
    (∑ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), psiPow T ℓ i +
      ∑ p ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ p.1 p.2 ≤ T.ncard) ∧
    (ℓ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) →
      ∑ p ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ p.1 p.2 = 0) := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  have hbij : ∑ p ∈ idxY k₁ k₂ ∪ idxZ k₁ k₂, psi T ℓ p.1 p.2 =
      ∑ i ∈ I, ∑ j ∈ I.filter (i ≤ ·), psi T ℓ i j := by
    rw [← Finset.sum_sigma (s := I) (t := fun i ↦ I.filter (i ≤ ·))
      (f := fun p ↦ psi T ℓ p.1 p.2)]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_union, idxY_def, idxZ_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc, Finset.mem_sigma, I] at hp ⊢
        rcases hp with ⟨⟨⟨h1, h2⟩, hle⟩⟩ | ⟨⟨⟨h1, h2⟩, hle⟩⟩ <;> omega)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq ↦ by cases heq; rfl)
      (fun ⟨i, j⟩ hij ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_puncturedIcc, I] at hij
        refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.mem_union, idxY_def, idxZ_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_puncturedIcc]
        by_cases hik₂ : i ≤ (k₂ : ℤ)
        · left; omega
        · right; omega)
      (fun _ _ ↦ rfl)
  refine ⟨?_, fun hℓ ↦ ?_⟩
  · dsimp only [I] at hbij; rw [hbij]; have hsum := h.psi_sum_eq ℓ; omega
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_union, idxY_def, idxZ_def, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, mem_puncturedIcc] at hp
    rcases hp with ⟨⟨⟨h1, h2⟩, _⟩⟩ | ⟨⟨⟨h1, h2⟩, _⟩⟩
    · exact h.psi_eq_zero_of_mem_puncturedIcc hℓ
        (mem_puncturedIcc_of_bounds k₁ k₂ p.1 (by omega) (by omega) (by omega))
        (mem_puncturedIcc.mpr h2)
    · exact h.psi_eq_zero_of_mem_puncturedIcc hℓ
        (mem_puncturedIcc_of_bounds k₁ k₂ p.1 (by omega) (by omega) (by omega))
        (mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega))

/-- Vanishing of `ψ(ℓ, i)` for `-k₁ ≤ i ≤ 0` and `0 < ℓ - i ≤ k₁ + k₂`. -/
theorem psiPow_eq_zero_of_nonpos_sub_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) {ℓ i : ℤ}
    (hilo : -(k₁ : ℤ) ≤ i) (hihi : i ≤ 0) (hpos : 0 < ℓ - i)
    (hle : ℓ - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) : psiPow T ℓ i = 0 :=
  h.psiPow_eq_zero_of_sub_le hk (by omega) hihi hpos hle

/-- Shifted fiber sum `∑_{i = 1}^{k₁ + k₂} ψ(ℓ, u + i) ≤ |T|` for `-k₁ ≤ u ≤ 0`. -/
theorem sum_psiPow_shift_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) (ℓ : ℤ) {u : ℤ}
    (hulo : -(k₁ : ℤ) ≤ u) (huhi : u ≤ 0) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((k₁ : ℤ) + (k₂ : ℤ)), psiPow T ℓ (u + i) ≤ T.ncard := by
  have hreidx : ∑ i ∈ Finset.Icc (1 : ℤ) ((k₁ : ℤ) + (k₂ : ℤ)), psiPow T ℓ (u + i) =
      ∑ j ∈ Finset.Icc (u + 1) (u + (k₁ : ℤ) + (k₂ : ℤ)), psiPow T ℓ j := by
    refine Finset.sum_bij (fun i _ ↦ u + i)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨j - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hreidx]
  refine (Finset.sum_le_sum_of_subset fun j hj ↦ ?_).trans
    (h.sum_psiPow_le hk ℓ (by omega) huhi)
  rw [Finset.mem_Icc] at hj ⊢; omega

end CommGroup

end IsBallTilingSet

end Papers.arxiv_2505_08495
