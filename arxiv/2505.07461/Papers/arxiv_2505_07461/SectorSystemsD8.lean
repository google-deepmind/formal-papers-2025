/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.SymbolicIBP
public import Papers.arxiv_2505_07461.Transgression

/-!
# Concrete `D = 8` Sector IBP Systems and Nullspace-Elimination Transgression

Instantiates the symbolic integration-by-parts linear system and odd-term nullspace elimination
carrier `SectorIBPSystem` concretely on every curvature-power sector `(\bar{a}, 4 - a)` (`a = 4,
3, 2, 1`) in dimension `D = 8` (`n = 4`), characterizes the permutation sets, distinct canonical
representatives, and cyclic orbit cardinalities explicitly, assembles the resulting `7`-form
Chern-Simons potential via `csPotentialFromSectors`, proves `d\mathcal{K}_7 = \mathcal{P}_8`
directly from `symbolicIBP_transgression`, and establishes term-by-term agreement with the
explicit five-term `7`-form potential and `csTransgressionForm`.

## Main declarations

* `Papers.arxiv_2505_07461.distinctPermSet_four_four`,
  `Papers.arxiv_2505_07461.distinctPermSet_four_three`,
  `Papers.arxiv_2505_07461.distinctPermSet_four_two`,
  `Papers.arxiv_2505_07461.distinctPermSet_four_one`: explicit minimum-decimal canonical
  representative sets `S_{\mathrm{dist}}^{\{\bar{a}, 4-a\}}` for `a = 4, 3, 2, 1`, together with
  their cyclic orbit cardinalities (`cycOrbitCard_four_four`, `cycOrbitCard_four_three`,
  `cycOrbitCard_four_two_first`, `cycOrbitCard_four_two_second`, `cycOrbitCard_four_one`), full
  permutation sets (`permSet_four_four`, `permSet_four_three`, `permSet_four_two`,
  `permSet_four_one`), and `\{\bar{3}, 1\}` cyclic equivalence (`cycOrbit_four_three`,
  `evalBlockWord_eq_of_mem_permSet_four_three`).
* `Papers.arxiv_2505_07461.appBSectorSystem4`,
  `Papers.arxiv_2505_07461.appBSectorSystem3`,
  `Papers.arxiv_2505_07461.appBSectorSystem2`,
  `Papers.arxiv_2505_07461.appBSectorSystem1`: concrete `SectorIBPSystem` instances on sectors
  `\{\bar{4}, 0\}`, `\{\bar{3}, 1\}` (`m = 2`, `r_{\mathrm{odd}} = 1`, `K = (2, 1)`, `k = 5`),
  `\{\bar{2}, 2\}` (`m = 1`, `r_{\mathrm{odd}} = 0`), and `\{\bar{1}, 3\}` (`m = 1`,
  `r_{\mathrm{odd}} = 0`), together with explicit sector transgression identities
  (`sector_transgression_four_zero`, `appBSectorSystem3_potential_eq_shifted`,
  `sector_transgression_three_one`, `sector_transgression_two_two`,
  `sector_transgression_one_three`).
* `Papers.arxiv_2505_07461.appBAllSectors`, `Papers.arxiv_2505_07461.appBCsPotential7`,
  `Papers.arxiv_2505_07461.mextDerivₗ_appBCsPotential7`,
  `Papers.arxiv_2505_07461.appBCsPotential7_eq_explicit`,
  `Papers.arxiv_2505_07461.appBCsPotential7_eq_csTransgressionForm`: sector assembly in `D = 8`,
  transgression `d\mathcal{K}_7 = \mathcal{P}_8` via `symbolicIBP_transgression`, explicit
  five-term expansion, and agreement with `csTransgressionForm τ conn 4`.

## Source correspondence

* Appendix A (`\label{sec:appb}`, lines 771–810): explicit
  permutation sets `P^{\{\bar{4}, 0\}}`, `P^{\{\bar{3}, 1\}}`, `P^{\{\bar{2}, 2\}}`,
  `P^{\{\bar{1}, 3\}}`, distinct partition sets `S_{\mathrm{dist}}^{\{\bar{4}, 0\}}`,
  `S_{\mathrm{dist}}^{\{\bar{3}, 1\}}`, `S_{\mathrm{dist}}^{\{\bar{2}, 2\}}`,
  `S_{\mathrm{dist}}^{\{\bar{1}, 3\}}`, and cyclic equivalence of `P^{\{\bar{3}, 1\}}`.
* Appendix A (`\label{eq:app_4-0}`, lines 814–820): sector `\{\bar{4}, 0\}` IBP equation and
  transgression identity.
* Appendix A (lines 822–866): sector `\{\bar{3}, 1\}` two-equation symbolic
  IBP matrix system, `M_{\mathrm{even}} = (2, 1)^T`, `M_{\mathrm{odd}} = (1, -2)^T`, nullspace
  vector `K^{\{\bar{3}, 1\}} = c(2, 1)`, and eliminated sector transgression identity.
* Appendix A (lines 868–906): sector `\{\bar{2}, 2\}` symbolic IBP matrix
  identity `2(1, 1) u_{\mathrm{even}} = d u_d`, `K^{\{\bar{2}, 2\}} = 1/2`, and transgression.
* Appendix A (lines 908–924): sector `\{\bar{1}, 3\}` symbolic IBP identity
  `7 (4 d\omega \wedge \omega^6) = d(4 \omega^7)`, `K^{\{\bar{1}, 3\}} = 1/7`, and transgression.
* Appendix A (lines 926–936): assembly of `\mathcal{P}_8 = d\mathcal{K}_7` in five-term form.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2505_07461

/-! ### 1. Explicit `D = 8` Permutation Sets, Canonical Representatives, and Orbit Sizes -/

private theorem blockWordToNat_four (w : BlockWord 4) :
    blockWordToNat w =
      (if w 0 then 8 else 0) + (if w 1 then 4 else 0) +
        (if w 2 then 2 else 0) + (if w 3 then 1 else 0) := by
  rw [blockWordToNat_def, Fin.sum_univ_four]
  have h0 : (0 : Fin 4).1 = 0 := rfl
  have h1 : (1 : Fin 4).1 = 1 := rfl
  have h2 : (2 : Fin 4).1 = 2 := rfl
  have h3 : (3 : Fin 4).1 = 3 := rfl
  rw [h0, h1, h2, h3]
  norm_num

private theorem dwCount_four (w : BlockWord 4) :
    dwCount w =
      (if w 0 = false then 1 else 0) + (if w 1 = false then 1 else 0) +
        (if w 2 = false then 1 else 0) + (if w 3 = false then 1 else 0) := by
  rw [dwCount_def, Finset.card_filter, Fin.sum_univ_four]

private theorem canonBlockWord_eq_self_of_shift_le (w : BlockWord 4)
    (hle : ∀ k : Fin 5, blockWordToNat w ≤ blockWordToNat (shiftBlockWord k.1 w)) :
    canonBlockWord w = w := by
  rcases (blockCycEquiv_def w (canonBlockWord w)).mp (blockCycEquiv_canonBlockWord w) with ⟨k, hk⟩
  apply blockWordToNat_injective
  apply le_antisymm
  · exact blockWordToNat_canonBlockWord_le (mem_cycOrbit_iff.mpr (blockCycEquiv_refl w))
  · rw [← hk]
    exact hle k

/-- Explicit permutation set `P^{\{\bar{4}, 0\}}` in dimension `D = 8` (`n = 4`). -/
theorem permSet_four_four :
    permSet 4 4 = {![false, false, false, false]} := by
  have hmem : (![false, false, false, false] : BlockWord 4) ∈ permSet 4 4 := by
    rw [mem_permSet_iff, dwCount_four]; decide
  have hcard : (permSet 4 4).card = 1 := by rw [permSet_card]; decide
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
    (by simp [hcard])).symm

/-- Explicit permutation set `P^{\{\bar{3}, 1\}}` in dimension `D = 8` (`n = 4`). -/
theorem permSet_four_three :
    permSet 4 3 =
      {![false, false, false, true], ![false, false, true, false],
        ![false, true, false, false], ![true, false, false, false]} := by
  let S : Finset (BlockWord 4) :=
    {![false, false, false, true], ![false, false, true, false],
      ![false, true, false, false], ![true, false, false, false]}
  have hsub : S ⊆ permSet 4 3 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (rw [mem_permSet_iff, dwCount_four]; decide)
  have hcardS : S.card = 4 := by decide
  have hcardP : (permSet 4 3).card = 4 := by rw [permSet_card]; decide
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Explicit permutation set `P^{\{\bar{2}, 2\}}` in dimension `D = 8` (`n = 4`). -/
theorem permSet_four_two :
    permSet 4 2 =
      {![false, false, true, true], ![false, true, false, true], ![false, true, true, false],
        ![true, false, false, true], ![true, false, true, false], ![true, true, false, false]} := by
  let S : Finset (BlockWord 4) :=
    {![false, false, true, true], ![false, true, false, true], ![false, true, true, false],
      ![true, false, false, true], ![true, false, true, false], ![true, true, false, false]}
  have hsub : S ⊆ permSet 4 2 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mem_permSet_iff, dwCount_four]; decide)
  have hcardS : S.card = 6 := by decide
  have hcardP : (permSet 4 2).card = 6 := by rw [permSet_card]; decide
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Explicit permutation set `P^{\{\bar{1}, 3\}}` in dimension `D = 8` (`n = 4`). -/
theorem permSet_four_one :
    permSet 4 1 =
      {![false, true, true, true], ![true, false, true, true],
        ![true, true, false, true], ![true, true, true, false]} := by
  let S : Finset (BlockWord 4) :=
    {![false, true, true, true], ![true, false, true, true],
      ![true, true, false, true], ![true, true, true, false]}
  have hsub : S ⊆ permSet 4 1 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (rw [mem_permSet_iff, dwCount_four]; decide)
  have hcardS : S.card = 4 := by decide
  have hcardP : (permSet 4 1).card = 4 := by rw [permSet_card]; decide
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- The distinct canonical block-word set `S_{\mathrm{dist}}^{\{\bar{4}, 0\}}` consists solely of
`![false, false, false, false]` (`(d\omega)^4`). -/
theorem distinctPermSet_four_four :
    distinctPermSet 4 4 = {![false, false, false, false]} := by
  have hmem : (![false, false, false, false] : BlockWord 4) ∈ distinctPermSet 4 4 := by
    rw [mem_distinctPermSet_iff]
    refine ⟨by rw [dwCount_four]; decide, canonBlockWord_eq_self_of_shift_le _ fun k ↦ ?_⟩
    fin_cases k <;> (simp only [blockWordToNat_four, shiftBlockWord_apply]; decide)
  have hcard : (distinctPermSet 4 4).card = 1 := by
    rw [distinctPermSet_card_eq_orbitCardMultiset_card, table1_D8.2.2.2.2]; decide
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
    (by simp [hcard])).symm

/-- The canonical block word `(d\omega)^4` (`![false, false, false, false]`) has cyclic orbit
cardinality `1`. -/
@[simp]
theorem cycOrbitCard_four_four :
    cycOrbitCard ![false, false, false, false] = 1 := by
  have h := sum_distinctPermSet_cycOrbitCard 4 4
  rw [distinctPermSet_four_four, Finset.sum_singleton] at h
  exact h

/-- The distinct canonical block-word set `S_{\mathrm{dist}}^{\{\bar{3}, 1\}}` consists solely of
`![false, false, false, true]` (`(d\omega)^3 \wedge \omega^2`). -/
theorem distinctPermSet_four_three :
    distinctPermSet 4 3 = {![false, false, false, true]} := by
  have hmem : (![false, false, false, true] : BlockWord 4) ∈ distinctPermSet 4 3 := by
    rw [mem_distinctPermSet_iff]
    refine ⟨by rw [dwCount_four]; decide, canonBlockWord_eq_self_of_shift_le _ fun k ↦ ?_⟩
    fin_cases k <;> (simp only [blockWordToNat_four, shiftBlockWord_apply]; decide)
  have hcard : (distinctPermSet 4 3).card = 1 := by
    rw [distinctPermSet_card_eq_orbitCardMultiset_card, table1_D8.2.2.2.1]; decide
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
    (by simp [hcard])).symm

/-- The canonical block word `(d\omega)^3 \wedge \omega^2` (`![false, false, false, true]`) has
cyclic orbit cardinality `4`. -/
@[simp]
theorem cycOrbitCard_four_three :
    cycOrbitCard ![false, false, false, true] = 4 := by
  have h := sum_distinctPermSet_cycOrbitCard 4 3
  rw [distinctPermSet_four_three, Finset.sum_singleton] at h
  exact h

/-- All four block words in `P^{\{\bar{3}, 1\}}` form the single cyclic orbit of the canonical
representative `![false, false, false, true]`. -/
theorem cycOrbit_four_three :
    cycOrbit ![false, false, false, true] = permSet 4 3 := by
  have h := biUnion_distinctPermSet_cycOrbit 4 3
  rw [distinctPermSet_four_three, Finset.singleton_biUnion] at h
  exact h

/-- The distinct canonical block-word set `S_{\mathrm{dist}}^{\{\bar{2}, 2\}}` consists of
`![false, false, true, true]` (`(d\omega)^2 \wedge \omega^4`) and `![false, true, false, true]`
(`(d\omega) \wedge \omega^2 \wedge (d\omega) \wedge \omega^2`). -/
theorem distinctPermSet_four_two :
    distinctPermSet 4 2 = {![false, false, true, true], ![false, true, false, true]} := by
  have hm1 : (![false, false, true, true] : BlockWord 4) ∈ distinctPermSet 4 2 := by
    rw [mem_distinctPermSet_iff]
    refine ⟨by rw [dwCount_four]; decide, canonBlockWord_eq_self_of_shift_le _ fun k ↦ ?_⟩
    fin_cases k <;> (simp only [blockWordToNat_four, shiftBlockWord_apply]; decide)
  have hm2 : (![false, true, false, true] : BlockWord 4) ∈ distinctPermSet 4 2 := by
    rw [mem_distinctPermSet_iff]
    refine ⟨by rw [dwCount_four]; decide, canonBlockWord_eq_self_of_shift_le _ fun k ↦ ?_⟩
    fin_cases k <;> (simp only [blockWordToNat_four, shiftBlockWord_apply]; decide)
  have hsub : ({![false, false, true, true], ![false, true, false, true]} :
      Finset (BlockWord 4)) ⊆ distinctPermSet 4 2 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcardS : ({![false, false, true, true], ![false, true, false, true]} :
      Finset (BlockWord 4)).card = 2 := by decide
  have hcardD : (distinctPermSet 4 2).card = 2 := by
    rw [distinctPermSet_card_eq_orbitCardMultiset_card, table1_D8.2.2.1]; decide
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- The alternating canonical block word
`(d\omega) \wedge \omega^2 \wedge (d\omega) \wedge \omega^2` (`![false, true, false, true]`) has
cyclic orbit cardinality `2`. -/
@[simp]
theorem cycOrbitCard_four_two_second :
    cycOrbitCard ![false, true, false, true] = 2 := by
  have horb : cycOrbit (![false, true, false, true] : BlockWord 4) =
      {![false, true, false, true], ![true, false, true, false]} := by
    ext v
    rw [mem_cycOrbit_iff, blockCycEquiv_def, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
      · right; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
      · left; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
      · right; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
      · left; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
    · rintro (rfl | rfl)
      · exact ⟨0, shiftBlockWord_zero _⟩
      · refine ⟨1, ?_⟩; ext i; fin_cases i <;> (rw [shiftBlockWord_apply]; decide)
  rw [cycOrbitCard_def, horb]
  decide

/-- The canonical block word `(d\omega)^2 \wedge \omega^4` (`![false, false, true, true]`) has
cyclic orbit cardinality `4`. -/
@[simp]
theorem cycOrbitCard_four_two_first :
    cycOrbitCard ![false, false, true, true] = 4 := by
  have h := sum_distinctPermSet_cycOrbitCard 4 2
  have hne : (![false, false, true, true] : BlockWord 4) ≠ ![false, true, false, true] := by
    decide
  rw [distinctPermSet_four_two, Finset.sum_pair hne, cycOrbitCard_four_two_second] at h
  have hchoose : Nat.choose 4 2 = 6 := by decide
  omega

/-- The distinct canonical block-word set `S_{\mathrm{dist}}^{\{\bar{1}, 3\}}` consists solely of
`![false, true, true, true]` (`(d\omega) \wedge \omega^6`). -/
theorem distinctPermSet_four_one :
    distinctPermSet 4 1 = {![false, true, true, true]} := by
  have hmem : (![false, true, true, true] : BlockWord 4) ∈ distinctPermSet 4 1 := by
    rw [mem_distinctPermSet_iff]
    refine ⟨by rw [dwCount_four]; decide, canonBlockWord_eq_self_of_shift_le _ fun k ↦ ?_⟩
    fin_cases k <;> (simp only [blockWordToNat_four, shiftBlockWord_apply]; decide)
  have hcard : (distinctPermSet 4 1).card = 1 := by
    rw [distinctPermSet_card_eq_orbitCardMultiset_card, table1_D8.2.1]; decide
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
    (by simp [hcard])).symm

/-- The canonical block word `(d\omega) \wedge \omega^6` (`![false, true, true, true]`) has cyclic
orbit cardinality `4`. -/
@[simp]
theorem cycOrbitCard_four_one :
    cycOrbitCard ![false, true, true, true] = 4 := by
  have h := sum_distinctPermSet_cycOrbitCard 4 1
  rw [distinctPermSet_four_one, Finset.sum_singleton] at h
  exact h

/-! ### 2. Concrete `SectorIBPSystem` Instances for All Four `D = 8` Sectors -/

section SectorSystems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Every block word in `P^{\{\bar{3}, 1\}}` evaluates to the same traced `8`-form as the
canonical representative `![false, false, false, true]`. -/
theorem evalBlockWord_eq_of_mem_permSet_four_three (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) {w : BlockWord 4} (hw : w ∈ permSet 4 3) :
    evalBlockWord τ conn w = evalBlockWord τ conn ![false, false, false, true] := by
  rw [← cycOrbit_four_three, mem_cycOrbit_iff] at hw
  exact (evalBlockWord_eq_of_equiv τ conn hw).symm

private theorem wedge_formPow_zero_one (conn : SmoothForm I M A 1) :
    formWedge (formPow conn 0) conn = conn := by
  rw [formPow_zero]
  exact (castForm_rfl _).symm.trans (formWedge_constOneForm_left conn)

private theorem wedge_formPow_zero_two (α : SmoothForm I M A 2) :
    formWedge (formPow α 0) α = α := by
  rw [formPow_zero]
  exact (castForm_rfl _).symm.trans (formWedge_constOneForm_left α)

@[irreducible]
private def wAtom {a b : ℕ} (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    SmoothForm I M A (a + b) :=
  formWedge α β

@[irreducible]
private def tAtom (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    SmoothForm I M ℝ k :=
  trForm τ α

private theorem formWedge_eq_wAtom {a b : ℕ} (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    formWedge α β = wAtom α β := by
  unfold wAtom; rfl

private theorem trForm_eq_tAtom (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    trForm τ α = tAtom τ α := by
  unfold tAtom; rfl

private theorem wAtom_right_one {a b : ℕ} (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) (γ : SmoothForm I M A 1) :
    wAtom α (wAtom β γ) = wAtom (wAtom α β) γ := by
  unfold wAtom
  rw [← formWedge_assoc, castForm_rfl]

private theorem wAtom_right_two {a b : ℕ} (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) (γ : SmoothForm I M A 2) :
    wAtom α (wAtom β γ) = wAtom (wAtom α β) γ := by
  unfold wAtom
  rw [← formWedge_assoc, castForm_rfl]

private theorem tAtom_rot_conn {a : ℕ} (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (conn : SmoothForm I M A 1)
    (hdeg : 1 + a = a + 1 := by rfl) (hpar : Even (a * 1) := by decide) :
    tAtom τ (wAtom α conn) = castForm hdeg (tAtom τ (wAtom conn α)) := by
  unfold tAtom wAtom
  rw [trForm_wedge_comm, hpar.neg_one_pow, one_smul]

private theorem tAtom_rot_even {a b : ℕ} (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (β : SmoothForm I M A b)
    (hdeg : b + a = a + b := by rfl) (hpar : Even (a * b) := by decide) :
    tAtom τ (wAtom α β) = castForm hdeg (tAtom τ (wAtom β α)) := by
  unfold tAtom wAtom
  rw [trForm_wedge_comm, hpar.neg_one_pow, one_smul]

private theorem evalFormWord_rot_pos (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {d : ℕ} (L L₁ L₂ R : List FormAtom)
    (hL : L = L₁ ++ L₂ := by rfl) (hR : L₂ ++ L₁ = R := by rfl)
    (hd₁ : formWordDeg L = d := by simp)
    (hd₂ : formWordDeg R = d := by simp)
    (hpar : (-1 : ℝ) ^ (formWordDeg L₁ * formWordDeg L₂) = 1 := by norm_num) :
    castForm hd₁ (evalFormWord τ conn L) =
      castForm hd₂ (evalFormWord τ conn R) := by
  subst hL; subst hR
  rw [evalFormWord_append_comm τ conn L₁ L₂, hpar, one_smul, castForm_castForm]

private theorem evalFormWord_rot_neg (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {d : ℕ} (L L₁ L₂ R : List FormAtom)
    (hL : L = L₁ ++ L₂ := by rfl) (hR : L₂ ++ L₁ = R := by rfl)
    (hd₁ : formWordDeg L = d := by simp)
    (hd₂ : formWordDeg R = d := by simp)
    (hpar : (-1 : ℝ) ^ (formWordDeg L₁ * formWordDeg L₂) = -1 := by norm_num) :
    castForm hd₁ (evalFormWord τ conn L) =
      -castForm hd₂ (evalFormWord τ conn R) := by
  subst hL; subst hR
  rw [evalFormWord_append_comm τ conn L₁ L₂, hpar, neg_one_smul, castForm_neg, castForm_castForm]

private theorem evalBlockWord_four_eq (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (b₀ b₁ b₂ b₃ : Bool) (L : List FormAtom)
    (hL : duplicateBlocks (List.ofFn (![b₀, b₁, b₂, b₃] : BlockWord 4)) = L := by simp)
    (hd : formWordDeg L = 8 := by simp) :
    evalBlockWord τ conn ![b₀, b₁, b₂, b₃] = castForm hd (evalFormWord τ conn L) := by
  have hdup := evalFormWord_duplicateBlocks τ conn (![b₀, b₁, b₂, b₃] : BlockWord 4)
  subst hL
  rw [hdup, castForm_castForm]
  rfl

private theorem evalFormWordRaw_cons_cast (conn : SmoothForm I M A 1) (a : FormAtom)
    (L : List FormAtom) {da d : ℕ} {α : SmoothForm I M A da}
    (hda : a.deg = da) (hd : formWordDeg L = d)
    (hα : castForm hda (evalFormAtom conn a) = α) :
    castForm (show formWordDeg (a :: L) = da + d by rw [formWordDeg_cons, hda, hd])
        (evalFormWordRaw conn (a :: L)) =
      formWedge α (castForm hd (evalFormWordRaw conn L)) := by
  subst hda; subst hd; subst hα
  rw [evalFormWordRaw_cons]
  rfl

private theorem evalFormWordRaw_cons_w (conn : SmoothForm I M A 1) (L : List FormAtom)
    {d : ℕ} (hd : formWordDeg L = d := by simp) :
    castForm (show formWordDeg (.w :: L) = 1 + d by rw [formWordDeg_cons, FormAtom.deg_w, hd])
        (evalFormWordRaw conn (.w :: L)) =
      formWedge conn (castForm hd (evalFormWordRaw conn L)) :=
  evalFormWordRaw_cons_cast conn .w L FormAtom.deg_w hd (evalFormAtom_w conn)

private theorem evalFormWordRaw_cons_dw (conn : SmoothForm I M A 1) (L : List FormAtom)
    {d : ℕ} (hd : formWordDeg L = d := by simp) :
    castForm (show formWordDeg (.dw :: L) = 2 + d by rw [formWordDeg_cons, FormAtom.deg_dw, hd])
        (evalFormWordRaw conn (.dw :: L)) =
      formWedge (mextDerivₗ I 1 conn) (castForm hd (evalFormWordRaw conn L)) :=
  evalFormWordRaw_cons_cast conn .dw L FormAtom.deg_dw hd (evalFormAtom_dw conn)

private theorem evalFormWordRaw_singleton_w (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w] = 1 := by simp) :
    castForm hd (evalFormWordRaw conn [.w]) = conn := by
  have h1 := evalFormWordRaw_cons_w conn [] formWordDeg_nil
  have hnil : castForm formWordDeg_nil (evalFormWordRaw conn []) = constOneForm :=
    evalFormWordRaw_nil conn
  rw [hnil, formWedge_constOneForm_right] at h1
  exact h1

private theorem evalFormWordRaw_singleton_dw (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.dw] = 2 := by simp) :
    castForm hd (evalFormWordRaw conn [.dw]) = mextDerivₗ I 1 conn := by
  have h1 := evalFormWordRaw_cons_dw conn [] formWordDeg_nil
  have hnil : castForm formWordDeg_nil (evalFormWordRaw conn []) = constOneForm :=
    evalFormWordRaw_nil conn
  rw [hnil, formWedge_constOneForm_right] at h1
  exact h1

private theorem evalFormWord_pot_4_0 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w, .dw, .dw, .dw] = 7 := by simp) :
    castForm hd (evalFormWord τ conn [.w, .dw, .dw, .dw]) =
      trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3)) := by
  rw [evalFormWord_def, ← trForm_castForm]
  have hraw :
      castForm (show formWordDeg [.w, .dw, .dw, .dw] = 1 + (2 + (2 + 2)) by simp)
          (evalFormWordRaw conn [.w, .dw, .dw, .dw]) =
        formWedge conn
          (formWedge (mextDerivₗ I 1 conn)
            (formWedge (mextDerivₗ I 1 conn) (mextDerivₗ I 1 conn))) := by
    rw [evalFormWordRaw_cons_w conn [.dw, .dw, .dw],
      evalFormWordRaw_cons_dw conn [.dw, .dw],
      evalFormWordRaw_cons_dw conn [.dw],
      evalFormWordRaw_singleton_dw conn]
  rw [show castForm hd (evalFormWordRaw conn [.w, .dw, .dw, .dw]) =
      castForm (show formWordDeg [.w, .dw, .dw, .dw] = 1 + (2 + (2 + 2)) by simp)
        (evalFormWordRaw conn [.w, .dw, .dw, .dw]) from rfl, hraw]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formPow_succ]
  rw [wedge_formPow_zero_two]
  simp only [formWedge_eq_wAtom, wAtom_right_two]

private theorem evalFormWord_pot_3_1_a (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w, .dw, .dw, .w, .w] = 7 := by simp) :
    castForm hd (evalFormWord τ conn [.w, .dw, .dw, .w, .w]) =
      trForm τ
        (formWedge conn (formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 2))) := by
  rw [evalFormWord_def, ← trForm_castForm]
  have hraw :
      castForm (show formWordDeg [.w, .dw, .dw, .w, .w] = 1 + (2 + (2 + (1 + 1))) by simp)
          (evalFormWordRaw conn [.w, .dw, .dw, .w, .w]) =
        formWedge conn
          (formWedge (mextDerivₗ I 1 conn)
            (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn))) := by
    rw [evalFormWordRaw_cons_w conn [.dw, .dw, .w, .w],
      evalFormWordRaw_cons_dw conn [.dw, .w, .w],
      evalFormWordRaw_cons_dw conn [.w, .w],
      evalFormWordRaw_cons_w conn [.w],
      evalFormWordRaw_singleton_w conn]
  rw [show castForm hd (evalFormWordRaw conn [.w, .dw, .dw, .w, .w]) =
      castForm (show formWordDeg [.w, .dw, .dw, .w, .w] = 1 + (2 + (2 + (1 + 1))) by simp)
        (evalFormWordRaw conn [.w, .dw, .dw, .w, .w]) from rfl, hraw]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formPow_succ, wedge_formPow_zero_one]
  rw [wedge_formPow_zero_two]
  simp only [formWedge_eq_wAtom, wAtom_right_one, wAtom_right_two]

private theorem evalFormWord_pot_3_1_b (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w, .dw, .w, .w, .dw] = 7 := by simp) :
    castForm hd (evalFormWord τ conn [.w, .dw, .w, .w, .dw]) =
      trForm τ
        (formWedge conn
          (formWedge (formWedge (mextDerivₗ I 1 conn) (formPow conn 2))
            (mextDerivₗ I 1 conn))) := by
  rw [evalFormWord_def, ← trForm_castForm]
  have hraw :
      castForm (show formWordDeg [.w, .dw, .w, .w, .dw] = 1 + (2 + (1 + (1 + 2))) by simp)
          (evalFormWordRaw conn [.w, .dw, .w, .w, .dw]) =
        formWedge conn
          (formWedge (mextDerivₗ I 1 conn)
            (formWedge conn (formWedge conn (mextDerivₗ I 1 conn)))) := by
    rw [evalFormWordRaw_cons_w conn [.dw, .w, .w, .dw],
      evalFormWordRaw_cons_dw conn [.w, .w, .dw],
      evalFormWordRaw_cons_w conn [.w, .dw],
      evalFormWordRaw_cons_w conn [.dw],
      evalFormWordRaw_singleton_dw conn]
  rw [show castForm hd (evalFormWordRaw conn [.w, .dw, .w, .w, .dw]) =
      castForm (show formWordDeg [.w, .dw, .w, .w, .dw] = 1 + (2 + (1 + (1 + 2))) by simp)
        (evalFormWordRaw conn [.w, .dw, .w, .w, .dw]) from rfl, hraw]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formPow_succ, wedge_formPow_zero_one]
  simp only [formWedge_eq_wAtom, wAtom_right_one, wAtom_right_two]

private theorem evalFormWord_pot_2_2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w, .dw, .w, .w, .w, .w] = 7 := by simp) :
    castForm hd (evalFormWord τ conn [.w, .dw, .w, .w, .w, .w]) =
      trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)) := by
  rw [evalFormWord_def, ← trForm_castForm]
  have hraw :
      castForm
          (show formWordDeg [.w, .dw, .w, .w, .w, .w] = 1 + (2 + (1 + (1 + (1 + 1)))) by simp)
          (evalFormWordRaw conn [.w, .dw, .w, .w, .w, .w]) =
        formWedge conn
          (formWedge (mextDerivₗ I 1 conn)
            (formWedge conn (formWedge conn (formWedge conn conn)))) := by
    rw [evalFormWordRaw_cons_w conn [.dw, .w, .w, .w, .w],
      evalFormWordRaw_cons_dw conn [.w, .w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w],
      evalFormWordRaw_cons_w conn [.w],
      evalFormWordRaw_singleton_w conn]
  rw [show castForm hd (evalFormWordRaw conn [.w, .dw, .w, .w, .w, .w]) =
      castForm
        (show formWordDeg [.w, .dw, .w, .w, .w, .w] = 1 + (2 + (1 + (1 + (1 + 1)))) by simp)
        (evalFormWordRaw conn [.w, .dw, .w, .w, .w, .w]) from rfl, hraw]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formPow_succ, wedge_formPow_zero_one]
  simp only [formWedge_eq_wAtom, wAtom_right_one]

private theorem evalFormWord_pot_1_3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (hd : formWordDeg [.w, .w, .w, .w, .w, .w, .w] = 7 := by simp) :
    castForm hd (evalFormWord τ conn [.w, .w, .w, .w, .w, .w, .w]) =
      trForm τ (formWedge conn (formPow conn 6)) := by
  rw [evalFormWord_def, ← trForm_castForm]
  have hraw :
      castForm
          (show formWordDeg [.w, .w, .w, .w, .w, .w, .w] =
            1 + (1 + (1 + (1 + (1 + (1 + 1))))) by simp)
          (evalFormWordRaw conn [.w, .w, .w, .w, .w, .w, .w]) =
        formWedge conn
          (formWedge conn
            (formWedge conn (formWedge conn (formWedge conn (formWedge conn conn))))) := by
    rw [evalFormWordRaw_cons_w conn [.w, .w, .w, .w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w, .w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w, .w],
      evalFormWordRaw_cons_w conn [.w, .w],
      evalFormWordRaw_cons_w conn [.w],
      evalFormWordRaw_singleton_w conn]
  rw [show castForm hd (evalFormWordRaw conn [.w, .w, .w, .w, .w, .w, .w]) =
      castForm
        (show formWordDeg [.w, .w, .w, .w, .w, .w, .w] =
          1 + (1 + (1 + (1 + (1 + (1 + 1))))) by simp)
        (evalFormWordRaw conn [.w, .w, .w, .w, .w, .w, .w]) from rfl, hraw]
  simp only [formPow_succ, wedge_formPow_zero_one]
  simp only [formWedge_eq_wAtom, wAtom_right_one]

private theorem ibp_zero_8 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d p : ℕ) (pre post : List FormAtom)
    (hcorr : (symbolicIBP pre post).correctionTerms = [])
    (hd : formWordDeg (pre ++ [.dw] ++ post) = d := by simp)
    (hp : formWordDeg (pre ++ [.w] ++ post) = p := by simp)
    (hpd : p + 1 = d := by rfl)
    (hsgn : ((-1 : ℤ) ^ formWordDeg pre : ℤ) = 1 := by decide) :
    castForm hd (evalFormWord τ conn (pre ++ [.dw] ++ post)) =
      castForm hpd (mextDerivₗ I p (castForm hp (evalFormWord τ conn (pre ++ [.w] ++ post)))) := by
  subst hd; subst hp
  have h := evalFormWord_symbolicIBP_split τ conn pre post
  rw [hsgn, hcorr] at h
  simp only [Int.cast_one, one_smul, evalSignedWordList_def, evalSignedRawList_nil, trForm_zero,
    add_zero] at h
  exact h

private theorem ibp_two_8 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d p : ℕ) (pre post L₁ L₂ : List FormAtom) (s₁ s₂ : ℤ)
    (hcorr : (symbolicIBP pre post).correctionTerms = [(s₁, L₁), (s₂, L₂)])
    (hd : formWordDeg (pre ++ [.dw] ++ post) = d := by simp)
    (hp : formWordDeg (pre ++ [.w] ++ post) = p := by simp)
    (hpd : p + 1 = d := by rfl)
    (hsgn : ((-1 : ℤ) ^ formWordDeg pre : ℤ) = 1 := by decide)
    (h₁ : formWordDeg L₁ = d := by simp) (h₂ : formWordDeg L₂ = d := by simp) :
    castForm hd (evalFormWord τ conn (pre ++ [.dw] ++ post)) =
      castForm hpd (mextDerivₗ I p (castForm hp (evalFormWord τ conn (pre ++ [.w] ++ post)))) +
        ((s₁ : ℝ) • castForm h₁ (evalFormWord τ conn L₁) +
          (s₂ : ℝ) • castForm h₂ (evalFormWord τ conn L₂)) := by
  subst hd; subst hp
  have h := evalFormWord_symbolicIBP_split τ conn pre post
  rw [hsgn, hcorr] at h
  simp only [Int.cast_one, one_smul, evalSignedWordList_def, evalSignedRawList_cons,
    evalSignedRawList_nil, h₁, h₂, ↓reduceDIte, add_zero, trForm_add, trForm_smul,
    trForm_castForm, ← evalFormWord_def] at h
  exact h

private theorem ibp_four_8 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d p : ℕ) (pre post L₁ L₂ L₃ L₄ : List FormAtom) (s₁ s₂ s₃ s₄ : ℤ)
    (hcorr : (symbolicIBP pre post).correctionTerms =
      [(s₁, L₁), (s₂, L₂), (s₃, L₃), (s₄, L₄)])
    (hd : formWordDeg (pre ++ [.dw] ++ post) = d := by simp)
    (hp : formWordDeg (pre ++ [.w] ++ post) = p := by simp)
    (hpd : p + 1 = d := by rfl)
    (hsgn : ((-1 : ℤ) ^ formWordDeg pre : ℤ) = 1 := by decide)
    (h₁ : formWordDeg L₁ = d := by simp) (h₂ : formWordDeg L₂ = d := by simp)
    (h₃ : formWordDeg L₃ = d := by simp) (h₄ : formWordDeg L₄ = d := by simp) :
    castForm hd (evalFormWord τ conn (pre ++ [.dw] ++ post)) =
      castForm hpd (mextDerivₗ I p (castForm hp (evalFormWord τ conn (pre ++ [.w] ++ post)))) +
        ((s₁ : ℝ) • castForm h₁ (evalFormWord τ conn L₁) +
          ((s₂ : ℝ) • castForm h₂ (evalFormWord τ conn L₂) +
            ((s₃ : ℝ) • castForm h₃ (evalFormWord τ conn L₃) +
              (s₄ : ℝ) • castForm h₄ (evalFormWord τ conn L₄)))) := by
  subst hd; subst hp
  have h := evalFormWord_symbolicIBP_split τ conn pre post
  rw [hsgn, hcorr] at h
  simp only [Int.cast_one, one_smul, evalSignedWordList_def, evalSignedRawList_cons,
    evalSignedRawList_nil, h₁, h₂, h₃, h₄, ↓reduceDIte, add_zero, trForm_add, trForm_smul,
    trForm_castForm, ← evalFormWord_def] at h
  exact h

private theorem ibp_six_8 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d p : ℕ) (pre post L₁ L₂ L₃ L₄ L₅ L₆ : List FormAtom) (s₁ s₂ s₃ s₄ s₅ s₆ : ℤ)
    (hcorr : (symbolicIBP pre post).correctionTerms =
      [(s₁, L₁), (s₂, L₂), (s₃, L₃), (s₄, L₄), (s₅, L₅), (s₆, L₆)])
    (hd : formWordDeg (pre ++ [.dw] ++ post) = d := by simp)
    (hp : formWordDeg (pre ++ [.w] ++ post) = p := by simp)
    (hpd : p + 1 = d := by rfl)
    (hsgn : ((-1 : ℤ) ^ formWordDeg pre : ℤ) = 1 := by decide)
    (h₁ : formWordDeg L₁ = d := by simp) (h₂ : formWordDeg L₂ = d := by simp)
    (h₃ : formWordDeg L₃ = d := by simp) (h₄ : formWordDeg L₄ = d := by simp)
    (h₅ : formWordDeg L₅ = d := by simp) (h₆ : formWordDeg L₆ = d := by simp) :
    castForm hd (evalFormWord τ conn (pre ++ [.dw] ++ post)) =
      castForm hpd (mextDerivₗ I p (castForm hp (evalFormWord τ conn (pre ++ [.w] ++ post)))) +
        ((s₁ : ℝ) • castForm h₁ (evalFormWord τ conn L₁) +
          ((s₂ : ℝ) • castForm h₂ (evalFormWord τ conn L₂) +
            ((s₃ : ℝ) • castForm h₃ (evalFormWord τ conn L₃) +
              ((s₄ : ℝ) • castForm h₄ (evalFormWord τ conn L₄) +
                ((s₅ : ℝ) • castForm h₅ (evalFormWord τ conn L₅) +
                  (s₆ : ℝ) • castForm h₆ (evalFormWord τ conn L₆)))))) := by
  subst hd; subst hp
  have h := evalFormWord_symbolicIBP_split τ conn pre post
  rw [hsgn, hcorr] at h
  simp only [Int.cast_one, one_smul, evalSignedWordList_def, evalSignedRawList_cons,
    evalSignedRawList_nil, h₁, h₂, h₃, h₄, h₅, h₆, ↓reduceDIte, add_zero, trForm_add,
    trForm_smul, trForm_castForm, ← evalFormWord_def] at h
  exact h

private theorem sum_distinctPermSet_singleton {a : ℕ} {w : BlockWord 4}
    (hset : distinctPermSet 4 a = {w})
    {V : Type*} [AddCommMonoid V] (f : distinctPermSet 4 a → V) :
    ∑ s : distinctPermSet 4 a, f s = f ⟨w, by rw [hset]; exact Finset.mem_singleton_self w⟩ := by
  rw [Finset.univ_eq_attach]
  have hatt : (distinctPermSet 4 a).attach =
      {⟨w, by rw [hset]; exact Finset.mem_singleton_self w⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (hset ▸ hx)
  rw [hatt, Finset.sum_singleton]

private theorem ibp_sector_4_0 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalBlockWord τ conn ![false, false, false, false] =
      mextDerivₗ I 7 (trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3))) := by
  rw [evalBlockWord_four_eq τ conn false false false false [.dw, .dw, .dw, .dw]]
  have h := ibp_zero_8 τ conn 8 7 [] [.dw, .dw, .dw] (by simp [symbolicIBP_def])
  simp only [List.nil_append, List.cons_append, castForm_rfl] at h
  rw [evalFormWord_pot_4_0] at h
  exact h

/-- Concrete `SectorIBPSystem` instance for the `D = 8`, `\{\bar{4}, 0\}` sector (`a = 4`),
encoding `\mathrm{Tr}((d\omega)^4) = d\,\mathrm{Tr}(\omega \wedge (d\omega)^3)` with `m = 1` and
`r_{\mathrm{odd}} = 0`. -/
def appBSectorSystem4 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    SectorIBPSystem τ conn (n := 4) (by decide) 4 where
  m := 1
  rOdd := 0
  uOdd := Fin.elim0
  uDeriv _ := trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3))
  mEven := Matrix.of fun _ _ ↦ 1
  mOdd := Matrix.of fun _ j ↦ j.elim0
  matrix_eqn i := by
    rw [sum_distinctPermSet_singleton distinctPermSet_four_four]
    fin_cases i
    simp only [Matrix.of_apply, cycOrbitCard_four_four, Nat.cast_one, one_smul, castForm_rfl,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ibp_sector_4_0 τ conn
  kVec _ := 1
  kScale := 1
  kScale_ne_zero := one_ne_zero
  odd_annihilated j := j.elim0
  even_projected _ := by simp

/-- Sector Chern-Simons `7`-form potential contributed by `appBSectorSystem4`. -/
@[simp]
theorem appBSectorSystem4_potential (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (appBSectorSystem4 τ conn).potential =
      trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3)) := by
  rw [SectorIBPSystem.potential_def]
  change (1 : ℝ)⁻¹ •
      ∑ _ : Fin 1, (1 : ℝ) • trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3)) = _
  rw [Fin.sum_univ_one]
  module

/-- Eliminated transgression identity for the `D = 8`, `\{\bar{4}, 0\}` sector:
`\mathrm{Tr}((d\omega)^4) = d\,\mathrm{Tr}(\omega \wedge (d\omega)^3)`. -/
theorem sector_transgression_four_zero (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalBlockWord τ conn ![false, false, false, false] =
      mextDerivₗ I 7 (trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3))) := by
  have h := (appBSectorSystem4 τ conn).sector_transgression
  rw [distinctPermSet_four_four, Finset.sum_singleton, cycOrbitCard_four_four, Nat.cast_one,
    one_smul, appBSectorSystem4_potential, castForm_rfl] at h
  exact h.symm

/-- Canonical odd `8`-form basis element `\mathrm{Tr}((d\omega)^2 \wedge \omega \wedge d\omega
\wedge \omega)` appearing in the `D = 8`, `\{\bar{3}, 1\}` sector system. -/
def appBOddForm31 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 8 :=
  castForm (by simp) (evalFormWord τ conn [.dw, .dw, .w, .dw, .w])

/-- Definitional formula for `appBOddForm31`. -/
theorem appBOddForm31_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    appBOddForm31 τ conn =
      castForm (by simp) (evalFormWord τ conn [.dw, .dw, .w, .dw, .w]) := by rfl

private theorem ibp_sector_3_1_eq0 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (2 : ℝ) • ((4 : ℝ) • evalBlockWord τ conn ![false, false, false, true]) =
      mextDerivₗ I 7
          ((4 : ℝ) • trForm τ
            (formWedge conn (formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 2)))) +
        (4 : ℝ) • appBOddForm31 τ conn := by
  rw [evalBlockWord_four_eq τ conn false false false true [.dw, .dw, .dw, .w, .w],
    appBOddForm31_def]
  have h := ibp_two_8 τ conn 8 7 [] [.dw, .dw, .w, .w]
    [.w, .dw, .dw, .dw, .w] [.w, .dw, .dw, .w, .dw] 1 (-1) (by simp [symbolicIBP_def])
  simp only [List.nil_append, List.cons_append, Int.cast_one, Int.cast_neg, one_smul,
    neg_one_smul, castForm_rfl] at h
  rw [evalFormWord_pot_3_1_a,
    evalFormWord_rot_neg τ conn [.w, .dw, .dw, .dw, .w] [.w] [.dw, .dw, .dw, .w]
      [.dw, .dw, .dw, .w, .w],
    evalFormWord_rot_neg τ conn [.w, .dw, .dw, .w, .dw] [.w] [.dw, .dw, .w, .dw]
      [.dw, .dw, .w, .dw, .w]] at h
  let E : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .dw, .dw, .w, .w])
  let O : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .dw, .w, .dw, .w])
  let D : SmoothForm I M ℝ 8 :=
    mextDerivₗ I 7
      (trForm τ
        (formWedge conn (formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 2))))
  have h' : E = D + (-E + - -O) := h
  have htwo : (2 : ℝ) • E = D + O := by
    rw [two_smul]
    nth_rw 1 [h']
    abel
  have hfour := congrArg ((4 : ℝ) • ·) htwo
  rw [smul_smul, mul_comm (4 : ℝ) 2, ← smul_smul, smul_add, ← map_smul] at hfour
  exact hfour

private theorem ibp_sector_3_1_eq1 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (4 : ℝ) • evalBlockWord τ conn ![false, false, false, true] =
      mextDerivₗ I 7
          ((4 : ℝ) • trForm τ
            (formWedge conn
              (formWedge (formWedge (mextDerivₗ I 1 conn) (formPow conn 2))
                (mextDerivₗ I 1 conn)))) +
        (-2 : ℝ) • ((4 : ℝ) • appBOddForm31 τ conn) := by
  rw [evalBlockWord_four_eq τ conn false false false true [.dw, .dw, .dw, .w, .w],
    appBOddForm31_def]
  have h := ibp_two_8 τ conn 8 7 [.dw] [.dw, .w, .w]
    [.dw, .w, .dw, .dw, .w] [.dw, .w, .dw, .w, .dw] 1 (-1) (by simp [symbolicIBP_def])
  simp only [List.nil_append, List.cons_append, Int.cast_one, Int.cast_neg, one_smul,
    neg_one_smul, castForm_rfl] at h
  rw [evalFormWord_rot_pos τ conn [.dw, .w, .dw, .w, .w] [.dw] [.w, .dw, .w, .w]
      [.w, .dw, .w, .w, .dw],
    evalFormWord_pot_3_1_b,
    evalFormWord_rot_neg τ conn [.dw, .w, .dw, .dw, .w] [.dw, .w] [.dw, .dw, .w]
      [.dw, .dw, .w, .dw, .w],
    evalFormWord_rot_pos τ conn [.dw, .w, .dw, .w, .dw] [.dw, .w, .dw, .w] [.dw]
      [.dw, .dw, .w, .dw, .w]] at h
  have hfour := congrArg ((4 : ℝ) • ·) h
  rw [smul_add, ← map_smul] at hfour
  rw [hfour]
  module

/-- Concrete `SectorIBPSystem` instance for the `D = 8`, `\{\bar{3}, 1\}` sector (`a = 3`), with
`m = 2` independent IBP equations, `r_{\mathrm{odd}} = 1` odd `8`-form basis element
`4\,\mathrm{Tr}((d\omega)^2 \wedge \omega \wedge d\omega \wedge \omega)`,
`M_{\mathrm{even}} = (2, 1)^T`, `M_{\mathrm{odd}} = (1, -2)^T`, nullspace vector `K = (2, 1)`,
and normalization constant `k = 5`. -/
def appBSectorSystem3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    SectorIBPSystem τ conn (n := 4) (by decide) 3 where
  m := 2
  rOdd := 1
  uOdd _ := (4 : ℝ) • appBOddForm31 τ conn
  uDeriv :=
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    ![ (4 : ℝ) • trForm τ (formWedge conn (formWedge (formPow dω 2) (formPow conn 2))),
       (4 : ℝ) • trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 2)) dω)) ]
  mEven := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
  mOdd := Matrix.of fun i _ ↦ if i = 0 then 1 else -2
  matrix_eqn i := by
    rw [sum_distinctPermSet_singleton distinctPermSet_four_three, Fin.sum_univ_one]
    fin_cases i
    · change ((if (0 : Fin 2) = 0 then (2 : ℝ) else 1) •
          ((cycOrbitCard ![false, false, false, true] : ℝ) •
            evalBlockWord τ conn ![false, false, false, true])) =
        mextDerivₗ I 7
          ((4 : ℝ) • trForm τ
            (formWedge conn (formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 2)))) +
          (if (0 : Fin 2) = 0 then (1 : ℝ) else -2) • ((4 : ℝ) • appBOddForm31 τ conn)
      simp only [↓reduceIte, cycOrbitCard_four_three, Nat.cast_ofNat, one_smul]
      exact ibp_sector_3_1_eq0 τ conn
    · change ((if (1 : Fin 2) = 0 then (2 : ℝ) else 1) •
          ((cycOrbitCard ![false, false, false, true] : ℝ) •
            evalBlockWord τ conn ![false, false, false, true])) =
        mextDerivₗ I 7
          ((4 : ℝ) • trForm τ
            (formWedge conn
              (formWedge (formWedge (mextDerivₗ I 1 conn) (formPow conn 2))
                (mextDerivₗ I 1 conn)))) +
          (if (1 : Fin 2) = 0 then (1 : ℝ) else -2) • ((4 : ℝ) • appBOddForm31 τ conn)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, cycOrbitCard_four_three, Nat.cast_ofNat, one_smul]
      exact ibp_sector_3_1_eq1 τ conn
  kVec := ![2, 1]
  kScale := 5
  kScale_ne_zero := by norm_num
  odd_annihilated j := by
    fin_cases j
    rw [Fin.sum_univ_two]
    norm_num
  even_projected _ := by
    rw [Fin.sum_univ_two]
    norm_num

/-- Sector Chern-Simons `7`-form potential contributed by `appBSectorSystem3`, eliminating the
odd `8`-form via `K = (2, 1)` and scaling by `1 / 5`. -/
theorem appBSectorSystem3_potential (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    (appBSectorSystem3 τ conn).potential =
      (8 / 5 : ℝ) • trForm τ (formWedge conn (formWedge (formPow dω 2) (formPow conn 2))) +
        (4 / 5 : ℝ) •
          trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 2)) dω)) := by
  dsimp only
  rw [SectorIBPSystem.potential_def]
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  change (5 : ℝ)⁻¹ •
      ∑ i : Fin 2, (![2, 1] : Fin 2 → ℝ) i •
        (![ (4 : ℝ) • trForm τ (formWedge conn (formWedge (formPow dω 2) (formPow conn 2))),
            (4 : ℝ) •
              trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 2)) dω)) ] :
          Fin 2 → SmoothForm I M ℝ 7) i = _
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-- Cyclic-trace rewriting of the `\{\bar{3}, 1\}` sector potential into the shifted form
`(8/5)\,\mathrm{Tr}((d\omega)^2 \wedge \omega^3) +
(4/5)\,\mathrm{Tr}(d\omega \wedge \omega \wedge d\omega \wedge \omega^2)`. -/
theorem appBSectorSystem3_potential_eq_shifted (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    (appBSectorSystem3 τ conn).potential =
      (8 / 5 : ℝ) • trForm τ (formWedge (formPow dω 2) (formPow conn 3)) +
        (4 / 5 : ℝ) •
          trForm τ (formWedge (formWedge (formWedge dω conn) dω) (formPow conn 2)) := by
  dsimp only
  rw [appBSectorSystem3_potential]
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have h1 :
      trForm τ (formWedge conn (formWedge (formPow dω 2) (formPow conn 2))) =
        trForm τ (formWedge (formPow dω 2) (formPow conn 3)) := by
    simp only [formPow_succ, wedge_formPow_zero_one]
    repeat rw [wedge_formPow_zero_two]
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, wAtom_right_one, wAtom_right_two]
    symm
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two]
  have h2 :
      trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 2)) dω)) =
        trForm τ (formWedge (formWedge (formWedge dω conn) dω) (formPow conn 2)) := by
    simp only [formPow_succ, wedge_formPow_zero_one]
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_even τ _ dω, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two]
  rw [h1, h2]

/-- Eliminated transgression identity for the `D = 8`, `\{\bar{3}, 1\}` sector:
`4\,\mathrm{Tr}((d\omega)^3 \wedge \omega^2) =
d((8/5)\,\mathrm{Tr}((d\omega)^2 \wedge \omega^3) +
(4/5)\,\mathrm{Tr}(d\omega \wedge \omega \wedge d\omega \wedge \omega^2))`. -/
theorem sector_transgression_three_one (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    (4 : ℝ) • evalBlockWord τ conn ![false, false, false, true] =
      mextDerivₗ I 7
        ((8 / 5 : ℝ) • trForm τ (formWedge (formPow dω 2) (formPow conn 3)) +
          (4 / 5 : ℝ) •
            trForm τ (formWedge (formWedge (formWedge dω conn) dω) (formPow conn 2))) := by
  dsimp only
  have h := (appBSectorSystem3 τ conn).sector_transgression
  rw [distinctPermSet_four_three, Finset.sum_singleton, cycOrbitCard_four_three, Nat.cast_ofNat,
    appBSectorSystem3_potential_eq_shifted, castForm_rfl] at h
  exact h.symm

private theorem ibp_sector_2_2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (2 : ℝ) • ((4 : ℝ) • evalBlockWord τ conn ![false, false, true, true]) +
        (2 : ℝ) • ((2 : ℝ) • evalBlockWord τ conn ![false, true, false, true]) =
      mextDerivₗ I 7
        ((4 : ℝ) •
          trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4))) := by
  rw [evalBlockWord_four_eq τ conn false false true true [.dw, .dw, .w, .w, .w, .w],
    evalBlockWord_four_eq τ conn false true false true [.dw, .w, .w, .dw, .w, .w]]
  have h := ibp_four_8 τ conn 8 7 [] [.dw, .w, .w, .w, .w]
    [.w, .dw, .dw, .w, .w, .w] [.w, .dw, .w, .dw, .w, .w]
    [.w, .dw, .w, .w, .dw, .w] [.w, .dw, .w, .w, .w, .dw]
    1 (-1) 1 (-1) (by simp [symbolicIBP_def])
  simp only [List.nil_append, List.cons_append, Int.cast_one, Int.cast_neg, one_smul,
    neg_one_smul, castForm_rfl] at h
  rw [evalFormWord_pot_2_2,
    evalFormWord_rot_neg τ conn [.w, .dw, .dw, .w, .w, .w] [.w] [.dw, .dw, .w, .w, .w]
      [.dw, .dw, .w, .w, .w, .w],
    evalFormWord_rot_neg τ conn [.w, .dw, .w, .dw, .w, .w] [.w] [.dw, .w, .dw, .w, .w]
      [.dw, .w, .dw, .w, .w, .w],
    evalFormWord_rot_neg τ conn [.w, .dw, .w, .w, .dw, .w] [.w] [.dw, .w, .w, .dw, .w]
      [.dw, .w, .w, .dw, .w, .w],
    evalFormWord_rot_pos τ conn [.w, .dw, .w, .w, .w, .dw] [.w, .dw, .w, .w, .w] [.dw]
      [.dw, .w, .dw, .w, .w, .w]] at h
  let E₁ : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w])
  let E₂ : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .w, .w, .dw, .w, .w])
  let O₂ : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .w, .dw, .w, .w, .w])
  let D : SmoothForm I M ℝ 8 :=
    mextDerivₗ I 7
      (trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)))
  have h' : E₁ = D + (-E₁ + (- -O₂ + (-E₂ + -O₂))) := h
  have hlin : (2 : ℝ) • E₁ + E₂ = D := by
    rw [two_smul]
    nth_rw 1 [h']
    abel
  have hfour := congrArg ((4 : ℝ) • ·) hlin
  rw [← map_smul] at hfour
  rw [← hfour]
  module

/-- Concrete `SectorIBPSystem` instance for the `D = 8`, `\{\bar{2}, 2\}` sector (`a = 2`),
encoding `2 (1, 1) (4 (d\omega)^2 \wedge \omega^4,\; 2 d\omega \wedge \omega^2 \wedge d\omega
\wedge \omega^2)^T = d(4\,\mathrm{Tr}(\omega \wedge d\omega \wedge \omega^4))` with `m = 1`,
`r_{\mathrm{odd}} = 0`, `K = (1/2)`, and `k = 1`. -/
def appBSectorSystem2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    SectorIBPSystem τ conn (n := 4) (by decide) 2 where
  m := 1
  rOdd := 0
  uOdd := Fin.elim0
  uDeriv _ :=
    (4 : ℝ) • trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4))
  mEven := Matrix.of fun _ _ ↦ 2
  mOdd := Matrix.of fun _ j ↦ j.elim0
  matrix_eqn i := by
    have hne : (![false, false, true, true] : BlockWord 4) ≠ ![false, true, false, true] := by
      decide
    have hsum :
        ∑ s : distinctPermSet 4 2,
            (Matrix.of fun (_ : Fin 1) (_ : distinctPermSet 4 2) ↦ (2 : ℝ)) i s •
              ((cycOrbitCard s.1 : ℝ) • evalBlockWord τ conn s.1) =
          ∑ w ∈ distinctPermSet 4 2,
            (2 : ℝ) • ((cycOrbitCard w : ℝ) • evalBlockWord τ conn w) := by
      rw [← Finset.sum_coe_sort (distinctPermSet 4 2)]
      rfl
    rw [hsum, distinctPermSet_four_two, Finset.sum_pair hne]
    fin_cases i
    simp only [cycOrbitCard_four_two_first, cycOrbitCard_four_two_second,
      Nat.cast_ofNat, castForm_rfl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ibp_sector_2_2 τ conn
  kVec _ := 1 / 2
  kScale := 1
  kScale_ne_zero := one_ne_zero
  odd_annihilated j := j.elim0
  even_projected _ := by
    rw [Fin.sum_univ_one]
    norm_num

/-- Sector Chern-Simons `7`-form potential contributed by `appBSectorSystem2`. -/
@[simp]
theorem appBSectorSystem2_potential (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (appBSectorSystem2 τ conn).potential =
      (2 : ℝ) • trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)) := by
  rw [SectorIBPSystem.potential_def]
  change (1 : ℝ)⁻¹ •
      ∑ _ : Fin 1,
        (1 / 2 : ℝ) •
          ((4 : ℝ) •
            trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4))) = _
  rw [Fin.sum_univ_one]
  module

/-- Eliminated transgression identity for the `D = 8`, `\{\bar{2}, 2\}` sector:
`4\,\mathrm{Tr}((d\omega)^2 \wedge \omega^4) +
2\,\mathrm{Tr}(d\omega \wedge \omega^2 \wedge d\omega \wedge \omega^2) =
d(2\,\mathrm{Tr}(\omega \wedge d\omega \wedge \omega^4))`. -/
theorem sector_transgression_two_two (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (4 : ℝ) • evalBlockWord τ conn ![false, false, true, true] +
        (2 : ℝ) • evalBlockWord τ conn ![false, true, false, true] =
      mextDerivₗ I 7
        ((2 : ℝ) •
          trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4))) := by
  have hne : (![false, false, true, true] : BlockWord 4) ≠ ![false, true, false, true] := by
    decide
  have h := (appBSectorSystem2 τ conn).sector_transgression
  rw [distinctPermSet_four_two, Finset.sum_pair hne, cycOrbitCard_four_two_first,
    cycOrbitCard_four_two_second, Nat.cast_ofNat, Nat.cast_ofNat, appBSectorSystem2_potential,
    castForm_rfl] at h
  exact h.symm

private theorem ibp_sector_1_3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (7 : ℝ) • ((4 : ℝ) • evalBlockWord τ conn ![false, true, true, true]) =
      mextDerivₗ I 7 ((4 : ℝ) • trForm τ (formWedge conn (formPow conn 6))) := by
  rw [evalBlockWord_four_eq τ conn false true true true [.dw, .w, .w, .w, .w, .w, .w]]
  have h := ibp_six_8 τ conn 8 7 [] [.w, .w, .w, .w, .w, .w]
    [.w, .dw, .w, .w, .w, .w, .w] [.w, .w, .dw, .w, .w, .w, .w]
    [.w, .w, .w, .dw, .w, .w, .w] [.w, .w, .w, .w, .dw, .w, .w]
    [.w, .w, .w, .w, .w, .dw, .w] [.w, .w, .w, .w, .w, .w, .dw]
    1 (-1) 1 (-1) 1 (-1) (by simp [symbolicIBP_def])
  simp only [List.nil_append, List.cons_append, Int.cast_one, Int.cast_neg, one_smul,
    neg_one_smul, castForm_rfl] at h
  rw [evalFormWord_pot_1_3,
    evalFormWord_rot_neg τ conn [.w, .dw, .w, .w, .w, .w, .w] [.w] [.dw, .w, .w, .w, .w, .w]
      [.dw, .w, .w, .w, .w, .w, .w],
    evalFormWord_rot_pos τ conn [.w, .w, .dw, .w, .w, .w, .w] [.w, .w] [.dw, .w, .w, .w, .w]
      [.dw, .w, .w, .w, .w, .w, .w],
    evalFormWord_rot_neg τ conn [.w, .w, .w, .dw, .w, .w, .w] [.w, .w, .w] [.dw, .w, .w, .w]
      [.dw, .w, .w, .w, .w, .w, .w],
    evalFormWord_rot_pos τ conn [.w, .w, .w, .w, .dw, .w, .w] [.w, .w, .w, .w] [.dw, .w, .w]
      [.dw, .w, .w, .w, .w, .w, .w],
    evalFormWord_rot_neg τ conn [.w, .w, .w, .w, .w, .dw, .w] [.w, .w, .w, .w, .w] [.dw, .w]
      [.dw, .w, .w, .w, .w, .w, .w],
    evalFormWord_rot_pos τ conn [.w, .w, .w, .w, .w, .w, .dw] [.w, .w, .w, .w, .w, .w] [.dw]
      [.dw, .w, .w, .w, .w, .w, .w]] at h
  let E : SmoothForm I M ℝ 8 :=
    castForm (by simp) (evalFormWord τ conn [.dw, .w, .w, .w, .w, .w, .w])
  let D : SmoothForm I M ℝ 8 :=
    mextDerivₗ I 7 (trForm τ (formWedge conn (formPow conn 6)))
  have h' : E = D + (-E + (-E + (-E + (-E + (-E + -E))))) := h
  have hseven : (7 : ℝ) • E = D := by
    calc
      (7 : ℝ) • E = E + (6 : ℝ) • E := by module
      _ = D := by nth_rw 1 [h']; module
  have hfour := congrArg ((4 : ℝ) • ·) hseven
  rw [← map_smul] at hfour
  rw [← hfour]
  module

/-- Concrete `SectorIBPSystem` instance for the `D = 8`, `\{\bar{1}, 3\}` sector (`a = 1`),
encoding `7 (4\,\mathrm{Tr}(d\omega \wedge \omega^6)) = d(4\,\mathrm{Tr}(\omega^7))` with `m = 1`,
`r_{\mathrm{odd}} = 0`, `K = (1/7)`, and `k = 1`. -/
def appBSectorSystem1 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    SectorIBPSystem τ conn (n := 4) (by decide) 1 where
  m := 1
  rOdd := 0
  uOdd := Fin.elim0
  uDeriv _ := (4 : ℝ) • trForm τ (formWedge conn (formPow conn 6))
  mEven := Matrix.of fun _ _ ↦ 7
  mOdd := Matrix.of fun _ j ↦ j.elim0
  matrix_eqn i := by
    rw [sum_distinctPermSet_singleton distinctPermSet_four_one]
    fin_cases i
    simp only [Matrix.of_apply, cycOrbitCard_four_one, Nat.cast_ofNat, castForm_rfl,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ibp_sector_1_3 τ conn
  kVec _ := 1 / 7
  kScale := 1
  kScale_ne_zero := one_ne_zero
  odd_annihilated j := j.elim0
  even_projected _ := by
    rw [Fin.sum_univ_one]
    norm_num

/-- Sector Chern-Simons `7`-form potential contributed by `appBSectorSystem1`. -/
@[simp]
theorem appBSectorSystem1_potential (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (appBSectorSystem1 τ conn).potential =
      (4 / 7 : ℝ) • trForm τ (formWedge conn (formPow conn 6)) := by
  rw [SectorIBPSystem.potential_def]
  change (1 : ℝ)⁻¹ •
      ∑ _ : Fin 1, (1 / 7 : ℝ) • ((4 : ℝ) • trForm τ (formWedge conn (formPow conn 6))) = _
  rw [Fin.sum_univ_one]
  module

/-- Eliminated transgression identity for the `D = 8`, `\{\bar{1}, 3\}` sector:
`4\,\mathrm{Tr}(d\omega \wedge \omega^6) = d((4/7)\,\mathrm{Tr}(\omega^7))`. -/
theorem sector_transgression_one_three (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (4 : ℝ) • evalBlockWord τ conn ![false, true, true, true] =
      mextDerivₗ I 7 ((4 / 7 : ℝ) • trForm τ (formWedge conn (formPow conn 6))) := by
  have h := (appBSectorSystem1 τ conn).sector_transgression
  rw [distinctPermSet_four_one, Finset.sum_singleton, cycOrbitCard_four_one, Nat.cast_ofNat,
    appBSectorSystem1_potential, castForm_rfl] at h
  exact h.symm

/-! ### 3. Sector Assembly and `D = 8` Transgression via `symbolicIBP_transgression` -/

/-- Complete family of concrete `D = 8` (`n = 4`) `SectorIBPSystem` instances indexed by
`a ∈ Finset.Icc 1 4`. -/
def appBAllSectors (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    ∀ a ∈ Finset.Icc 1 4, SectorIBPSystem τ conn (n := 4) (by decide) a
  | 1, _ => appBSectorSystem1 τ conn
  | 2, _ => appBSectorSystem2 τ conn
  | 3, _ => appBSectorSystem3 τ conn
  | 4, _ => appBSectorSystem4 τ conn
  | 0, h => absurd (Finset.mem_Icc.mp h).1 (by decide)
  | _ + 5, h => absurd (Finset.mem_Icc.mp h).2 (by omega)

/-- Evaluating `appBAllSectors` at `a = 1` returns `appBSectorSystem1`. -/
@[simp]
theorem appBAllSectors_one (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (h : 1 ∈ Finset.Icc 1 4) :
    appBAllSectors τ conn 1 h = appBSectorSystem1 τ conn := by rfl

/-- Evaluating `appBAllSectors` at `a = 2` returns `appBSectorSystem2`. -/
@[simp]
theorem appBAllSectors_two (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (h : 2 ∈ Finset.Icc 1 4) :
    appBAllSectors τ conn 2 h = appBSectorSystem2 τ conn := by rfl

/-- Evaluating `appBAllSectors` at `a = 3` returns `appBSectorSystem3`. -/
@[simp]
theorem appBAllSectors_three (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (h : 3 ∈ Finset.Icc 1 4) :
    appBAllSectors τ conn 3 h = appBSectorSystem3 τ conn := by rfl

/-- Evaluating `appBAllSectors` at `a = 4` returns `appBSectorSystem4`. -/
@[simp]
theorem appBAllSectors_four (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (h : 4 ∈ Finset.Icc 1 4) :
    appBAllSectors τ conn 4 h = appBSectorSystem4 τ conn := by rfl

/-- The `7`-form Chern-Simons potential `\mathcal{K}_7` in dimension `D = 8` assembled across all
four sectors `1 ≤ a ≤ 4` via `csPotentialFromSectors`. -/
def appBCsPotential7 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 7 :=
  csPotentialFromSectors (n := 4) (by decide) (appBAllSectors τ conn)

/-- Definitional formula for `appBCsPotential7`. -/
theorem appBCsPotential7_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    appBCsPotential7 τ conn =
      csPotentialFromSectors (n := 4) (by decide) (appBAllSectors τ conn) := by rfl

/-- **Nullspace-Elimination Transgression in Dimension `D = 8`**: the exterior derivative of the
sector-assembled `7`-form potential `appBCsPotential7` equals the `8`-dimensional Pontryagin
density `\mathcal{P}_8`, proved directly via `symbolicIBP_transgression`. -/
theorem mextDerivₗ_appBCsPotential7 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 7 (appBCsPotential7 τ conn) = pontryaginDensity τ conn 4 := by
  rw [appBCsPotential7_def]
  exact symbolicIBP_transgression (n := 4) (by decide) (appBAllSectors τ conn)

/-- Explicit five-term expansion of the sector-assembled `7`-form Chern-Simons potential
`appBCsPotential7`. -/
theorem appBCsPotential7_eq_explicit (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    appBCsPotential7 τ conn =
      trForm τ (formWedge conn
        (formPow dω 3 +
          (8 / 5 : ℝ) • formWedge (formPow dω 2) (formPow conn 2) +
          (4 / 5 : ℝ) • formWedge (formWedge dω (formPow conn 2)) dω +
          (2 : ℝ) • formWedge dω (formPow conn 4) +
          (4 / 7 : ℝ) • formPow conn 6)) := by
  dsimp only
  rw [appBCsPotential7_def, csPotentialFromSectors_def]
  have sum4 : ∀ (f : (a : ℕ) → a ∈ Finset.Icc 1 4 → SmoothForm I M ℝ 7),
      ∑ x ∈ (Finset.Icc 1 4).attach, f x.1 x.2 =
        f 1 (by decide) + f 2 (by decide) + f 3 (by decide) + f 4 (by decide) := by
    intro f
    conv_lhs =>
      rw [show (Finset.Icc 1 4).attach =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} by decide]
    simp [add_assoc]
  rw [sum4 (fun a ha ↦ (appBAllSectors τ conn a ha).potential)]
  simp only [appBAllSectors_one, appBAllSectors_two, appBAllSectors_three, appBAllSectors_four,
    appBSectorSystem1_potential, appBSectorSystem2_potential, appBSectorSystem3_potential,
    appBSectorSystem4_potential]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have hassoc2 :
      trForm τ (formWedge (formWedge conn dω) (formPow conn 4)) =
        trForm τ (formWedge conn (formWedge dω (formPow conn 4))) := by
    rw [wedge_assoc_num, trForm_castForm, castForm_rfl]
  rw [hassoc2]
  simp only [formWedge_add_right, formWedge_smul_right, trForm_add, trForm_smul]
  abel

private theorem wedge_csWordForm_empty (conn : SmoothForm I M A 1) (α : SmoothForm I M A 2) :
    formWedge (csWordForm conn (#v[] : Vector Bool 0)) α = α := by
  rw [csWordForm_empty]
  exact (castForm_rfl _).symm.trans (formWedge_constOneForm_left α)

/-- Agreement between the sector-assembled `D = 8` potential `appBCsPotential7` and the general
binary-word transgression potential `csTransgressionForm τ conn 4`. -/
theorem appBCsPotential7_eq_csTransgressionForm (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    appBCsPotential7 τ conn = csTransgressionForm τ conn 4 := by
  rw [appBCsPotential7_eq_explicit, csTransgressionForm_succ_def]
  have hfalse : csLetterForm conn false = (mextDerivₗ I 1 conn : SmoothForm I M A 2) :=
    csLetterForm_false conn
  simp only [allBoolWords_succ, allBoolWords_zero, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, countTrue_push, countTrue_empty, ↓reduceIte, csWordForm_push, hfalse,
    csLetterForm_true, wedge_csWordForm_empty, castForm_rfl]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formPow_succ, wedge_formPow_zero_one, wedge_formPow_zero_two,
    formWedge_add_right, formWedge_smul_right, trForm_add, trForm_smul]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, wAtom_right_one, wAtom_right_two]
  have h100 :
      tAtom τ (wAtom (wAtom (wAtom (wAtom conn conn) conn) dω) dω) =
        tAtom τ (wAtom (wAtom (wAtom (wAtom conn dω) dω) conn) conn) := by
    symm
    iterate 2 (
      rw [tAtom_rot_conn τ _ conn, castForm_rfl]
      simp only [wAtom_right_one, wAtom_right_two])
  have h101 :
      tAtom τ (wAtom (wAtom (wAtom (wAtom (wAtom conn conn) conn) dω) conn) conn) =
        tAtom τ (wAtom (wAtom (wAtom (wAtom (wAtom conn dω) conn) conn) conn) conn) := by
    symm
    iterate 2 (
      rw [tAtom_rot_conn τ _ conn, castForm_rfl]
      simp only [wAtom_right_one, wAtom_right_two])
  have h110 :
      tAtom τ (wAtom (wAtom (wAtom (wAtom (wAtom conn conn) conn) conn) conn) dω) =
        tAtom τ (wAtom (wAtom (wAtom (wAtom (wAtom conn dω) conn) conn) conn) conn) := by
    symm
    iterate 4 (
      rw [tAtom_rot_conn τ _ conn, castForm_rfl]
      simp only [wAtom_right_one, wAtom_right_two])
  rw [h100, h101, h110]
  norm_num
  module

end SectorSystems

end Papers.arxiv_2505_07461
