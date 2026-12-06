module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs
import Papers.arxiv_2507_12272.Semicontinuity

/-!
# Three-Prong Example: Weak Dense Orbit Without Transitivity

This module formalizes Example 5.3 of `arXiv:2507.12272` under standard Lean axioms on the
three-prong continuum $X = (\{0, 1, 2\} \times [0, 1]) \cup ([0, 2] \times \{0\})$, proving that
any Vietoris-continuous extension `F : ↥prongSpace → NonemptyCompacts ↥prongSpace` of the
prescribed map `G` on $\{0, 1, 2\} \times [0, 1]$ is non-transitive yet admits a weak dense orbit
from every point of $\{2\} \times [0, 1]$, and constructing an explicit continuous witness
`prongMap`.

## Main declarations

- `prongSpace`, `prongSpace_def`, `mem_prongSpace_iff`: the three-prong continuum in
  $\mathbb{R}^2$.
- `IsProngMapExtension`, `isProngMapExtension_def`, `isProngMapExtension_iff`: extension
  predicate for maps agreeing with `G` on $\{0, 1, 2\} \times [0, 1]$.
- `not_isSetTransitive_of_isProngMapExtension`, `hasSetWeakDenseOrbit_of_isProngMapExtension`:
  general Example 5.3 theorems for any Vietoris-continuous extension `F`.
- `prongMap`, `coe_prongMap_zero`, `coe_prongMap_one`, `coe_prongMap_two`,
  `isProngMapExtension_prongMap`, `isVietorisContinuous_prongMap`,
  `not_isSetTransitive_prongMap`, `hasSetWeakDenseOrbit_prongMap_of_fst_eq_two`: explicit
  continuous witness and its corollaries.

## Source correspondence

- `arXiv:2507.12272`, Section 5 (`\label{DensOrbTrans}`), Example 5.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology
open TopologicalSpace (NonemptyCompacts)

section Example53

/-- **Example 5.3**: The three-prong continuum
$X = (\{0, 1, 2\} \times [0, 1]) \cup ([0, 2] \times \{0\}) \subset \mathbb{R}^2$. -/
def prongSpace : Set (ℝ × ℝ) :=
  ({0, 1, 2} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 2 ×ˢ {0})

theorem prongSpace_def :
    prongSpace = ({0, 1, 2} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 2 ×ˢ {0}) := by rfl

@[simp, grind =]
theorem mem_prongSpace_iff {p : ℝ × ℝ} :
    p ∈ prongSpace ↔
      ((p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
        ((0 ≤ p.1 ∧ p.1 ≤ 2) ∧ p.2 = 0) := by
  simp [prongSpace, and_assoc]

/-- **Example 5.3**: Predicate stating that `F : ↥prongSpace → NonemptyCompacts ↥prongSpace`
extends the prescribed set-valued map `G` on $\{0, 1, 2\} \times [0, 1]$. -/
def IsProngMapExtension (F : ↥prongSpace → NonemptyCompacts ↥prongSpace) : Prop :=
  (∀ x : ↥prongSpace, x.1.1 = 0 → (F x : Set ↥prongSpace) = {x}) ∧
  (∀ x : ↥prongSpace, x.1.1 = 1 →
    (F x : Set ↥prongSpace) = {y : ↥prongSpace | y.1.1 = 2 ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1}) ∧
  (∀ x : ↥prongSpace, x.1.1 = 2 →
    (F x : Set ↥prongSpace) =
      {y : ↥prongSpace | (y.1.1 ∈ ({0, 1} : Set ℝ) ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1) ∨
        (y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 0)})

theorem isProngMapExtension_def (F : ↥prongSpace → NonemptyCompacts ↥prongSpace) :
    IsProngMapExtension F =
      ((∀ x : ↥prongSpace, x.1.1 = 0 → (F x : Set ↥prongSpace) = {x}) ∧
      (∀ x : ↥prongSpace, x.1.1 = 1 →
        (F x : Set ↥prongSpace) = {y : ↥prongSpace | y.1.1 = 2 ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1}) ∧
      (∀ x : ↥prongSpace, x.1.1 = 2 →
        (F x : Set ↥prongSpace) =
          {y : ↥prongSpace | (y.1.1 ∈ ({0, 1} : Set ℝ) ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1) ∨
            (y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 0)})) := by rfl

theorem isProngMapExtension_iff {F : ↥prongSpace → NonemptyCompacts ↥prongSpace} :
    IsProngMapExtension F ↔
      (∀ x : ↥prongSpace, x.1.1 = 0 → (F x : Set ↥prongSpace) = {x}) ∧
      (∀ x : ↥prongSpace, x.1.1 = 1 →
        (F x : Set ↥prongSpace) = {y : ↥prongSpace | y.1.1 = 2 ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1}) ∧
      (∀ x : ↥prongSpace, x.1.1 = 2 →
        (F x : Set ↥prongSpace) =
          {y : ↥prongSpace | (y.1.1 ∈ ({0, 1} : Set ℝ) ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1) ∨
            (y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 0)}) := by exact Iff.rfl

private lemma setMapIter_of_isProngMapExtension_fst_eq_zero
    {F : ↥prongSpace → NonemptyCompacts ↥prongSpace}
    (hF : IsProngMapExtension F) {x : ↥prongSpace} (hx : x.1.1 = 0) (k : ℕ) :
    setMapIter F k x = {x} := by
  induction k with
  | zero => exact setMapIter_zero F x
  | succ k ih =>
    rw [setMapIter_succ, ih]; ext z
    simp only [mem_setImage_iff, mem_singleton_iff, exists_eq_left,
      (isProngMapExtension_iff.mp hF).1 x hx]

/-- **Example 5.3**: Any extension `F` of `G` on $\{0, 1, 2\} \times [0, 1]$ fails to be
transitive on `prongSpace`. -/
theorem not_isSetTransitive_of_isProngMapExtension
    {F : ↥prongSpace → NonemptyCompacts ↥prongSpace}
    (hF : IsProngMapExtension F) : ¬ IsSetTransitive F := by
  intro htrans
  rw [isSetTransitive_iff] at htrans
  let U : Set ↥prongSpace := Subtype.val ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 2))
  let V : Set ↥prongSpace := Subtype.val ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (1 / 2 : ℝ) 1)
  obtain ⟨x, hxU, k, _, y, hy_iter, hyV⟩ := htrans U V
    ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val)
    ⟨⟨(0, 1 / 4), mem_prongSpace_iff.mpr (Or.inl ⟨Or.inl rfl, by norm_num, by norm_num⟩)⟩,
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
    ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val)
    ⟨⟨(0, 3 / 4), mem_prongSpace_iff.mpr (Or.inl ⟨Or.inl rfl, by norm_num, by norm_num⟩)⟩,
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  have hx0 : x.1.1 = 0 := by
    rcases mem_prongSpace_iff.mp x.2 with ⟨hx | hx | hx, _⟩ | ⟨_, hy0⟩
    · exact hx
    · have : x.1.1 ∈ Set.Ioo (-1 : ℝ) 1 := hxU.1; rw [hx] at this; norm_num at this
    · have : x.1.1 ∈ Set.Ioo (-1 : ℝ) 1 := hxU.1; rw [hx] at this; norm_num at this
    · have : x.1.2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := hxU.2; rw [hy0] at this; norm_num at this
  rw [setMapIter_of_isProngMapExtension_fst_eq_zero hF hx0 k, mem_singleton_iff] at hy_iter
  subst y
  linarith [hxU.2.2, hyV.2.1]

/-- **Example 5.3**: For any Vietoris-continuous extension `F` of `G` on
$\{0, 1, 2\} \times [0, 1]$, every point `x₀ ∈ {2} × [0, 1]` has a weak dense orbit under `F`. -/
theorem hasSetWeakDenseOrbit_of_isProngMapExtension
    {F : ↥prongSpace → NonemptyCompacts ↥prongSpace}
    (hFc : IsVietorisContinuous (fun x ↦ (F x : Set ↥prongSpace)))
    (hF : IsProngMapExtension F) {x₀ : ↥prongSpace} (hx₀ : x₀.1.1 = 2) :
    HasSetWeakDenseOrbit F x₀ := by
  rw [hasSetWeakDenseOrbit_iff]
  intro U _ ⟨u, huU⟩
  obtain ⟨hF0, hF1, hF2⟩ := isProngMapExtension_iff.mp hF
  have step_two_eq2 : u.1.1 = 2 → u.1.2 ∈ Set.Icc (0 : ℝ) 1 →
      ∃ k : ℕ, 0 < k ∧ (setMapIter F k x₀ ∩ U).Nonempty := by
    intro hu1 hy
    let p₁ : ↥prongSpace :=
      ⟨(1, 0), mem_prongSpace_iff.mpr (Or.inl ⟨Or.inr (Or.inl rfl), le_rfl, zero_le_one⟩)⟩
    have hp₁ : p₁ ∈ setMapIter F 1 x₀ := by
      rw [setMapIter_one, hF2 x₀ hx₀]; exact Or.inl ⟨Or.inr rfl, le_rfl, zero_le_one⟩
    refine ⟨2, by norm_num, ⟨u, ?_, huU⟩⟩
    rw [setMapIter_succ, mem_setImage_iff]
    exact ⟨p₁, hp₁, by rw [hF1 p₁ rfl]; exact ⟨hu1, hy⟩⟩
  rcases mem_prongSpace_iff.mp u.2 with ⟨hu1 | hu1 | hu1, hy0, hy1⟩ | ⟨⟨hx0, hx2⟩, hy0⟩
  · exact ⟨1, zero_lt_one,
      ⟨u, by rw [setMapIter_one, hF2 x₀ hx₀]; exact Or.inl ⟨Or.inl hu1, hy0, hy1⟩, huU⟩⟩
  · exact ⟨1, zero_lt_one,
      ⟨u, by rw [setMapIter_one, hF2 x₀ hx₀]; exact Or.inl ⟨Or.inr hu1, hy0, hy1⟩, huU⟩⟩
  · exact step_two_eq2 hu1 ⟨hy0, hy1⟩
  · by_cases hu_le1 : u.1.1 ≤ 1
    · exact ⟨1, zero_lt_one,
        ⟨u, by rw [setMapIter_one, hF2 x₀ hx₀]; exact Or.inr ⟨⟨hx0, hu_le1⟩, hy0⟩, huU⟩⟩
    · push Not at hu_le1
      by_cases hu_eq2 : u.1.1 = 2
      · exact step_two_eq2 hu_eq2 (by rw [hy0]; exact ⟨le_rfl, zero_le_one⟩)
      · let r : ℝ := u.1.1
        have hr_lt : r < 2 := lt_of_le_of_ne hx2 hu_eq2
        let γ : unitInterval → ↥prongSpace := fun t ↦
          ⟨((t : ℝ), 0), mem_prongSpace_iff.mpr (Or.inr ⟨⟨t.2.1, by linarith [t.2.2]⟩, rfl⟩)⟩
        have hγ : Continuous γ := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
        let I : Set ↥prongSpace := γ '' Set.univ
        have hI_sub : I ⊆ (F x₀ : Set ↥prongSpace) := by
          rintro _ ⟨t, -, rfl⟩; rw [hF2 x₀ hx₀]; exact Or.inr ⟨t.2, rfl⟩
        have hFI_conn : IsConnected (F '' I) :=
          (isConnected_univ.image γ hγ.continuousOn).image F
            ((isVietorisContinuous_iff_continuous F).mp hFc).continuousOn
        let V₁ := NonemptyCompacts.vietorisUpper {y : ↥prongSpace | y.1.1 < r}
        let V₂ := NonemptyCompacts.vietorisLower {y : ↥prongSpace | r < y.1.1}
        have hV₁ : IsOpen V₁ := NonemptyCompacts.isOpen_vietorisUpper
          (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const)
        have hV₂ : IsOpen V₂ := NonemptyCompacts.isOpen_vietorisLower
          (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val))
        have hdisj : V₁ ∩ V₂ = ∅ := by
          ext K
          simp only [V₁, V₂, mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            NonemptyCompacts.mem_vietorisUpper_iff, NonemptyCompacts.mem_vietorisLower_iff]
          rintro hsub ⟨y, hyK, hyr⟩
          have hy1 : y.1.1 < r := hsub hyK
          have hy2 : r < y.1.1 := hyr
          linarith
        have h0_mem : F (γ 0) ∈ V₁ := by
          rw [NonemptyCompacts.mem_vietorisUpper_iff, hF0 (γ 0) rfl]
          rintro y rfl; change (0 : ℝ) < r; linarith
        have h1_mem : F (γ 1) ∈ V₂ := by
          rw [NonemptyCompacts.mem_vietorisLower_iff, hF1 (γ 1) rfl]
          exact ⟨⟨(2, 0), mem_prongSpace_iff.mpr
            (Or.inl ⟨Or.inr (Or.inr rfl), le_rfl, zero_le_one⟩)⟩, ⟨rfl, le_rfl, zero_le_one⟩,
            hr_lt⟩
        have h_not_sub : ¬ (F '' I ⊆ V₁ ∪ V₂) := by
          intro hsub
          rcases isPreconnected_iff_subset_of_disjoint.mp hFI_conn.isPreconnected
              V₁ V₂ hV₁ hV₂ hsub (by rw [hdisj, inter_empty]) with hsub1 | hsub2
          · exact hdisj.subset ⟨hsub1 ⟨γ 1, ⟨1, mem_univ _, rfl⟩, rfl⟩, h1_mem⟩
          · exact hdisj.subset ⟨h0_mem, hsub2 ⟨γ 0, ⟨0, mem_univ _, rfl⟩, rfl⟩⟩
        obtain ⟨K, ⟨q, hqI, rfl⟩, hK_not⟩ := Set.not_subset.mp h_not_sub
        rw [mem_union, not_or, NonemptyCompacts.mem_vietorisUpper_iff, Set.not_subset] at hK_not
        obtain ⟨⟨a, haFq, ha_not⟩, hFq2⟩ := hK_not
        have ha_le : a.1.1 ≤ r := by
          by_contra! hlt
          exact hFq2 (NonemptyCompacts.mem_vietorisLower_iff.mpr ⟨a, haFq, hlt⟩)
        have ha1 : a.1.1 = r := le_antisymm ha_le (not_lt.mp ha_not)
        have ha2 : a.1.2 = 0 := by
          rcases mem_prongSpace_iff.mp a.2 with ⟨h | h | h, _⟩ | ⟨_, h0⟩ <;>
            first | exact h0 | linarith
        obtain rfl : a = u := Subtype.ext (Prod.ext ha1 (ha2.trans hy0.symm))
        refine ⟨2, by norm_num, ⟨a, ?_, huU⟩⟩
        rw [setMapIter_succ, setMapIter_one, mem_setImage_iff]
        exact ⟨q, hI_sub hqI, haFq⟩

private lemma continuous_nonemptyCompacts_range_curry {T K X : Type*}
    [TopologicalSpace T] [TopologicalSpace K] [CompactSpace K] [Nonempty K] [TopologicalSpace X]
    {g : T → K → X} (hg : Continuous (Function.uncurry g)) :
    Continuous fun t : T ↦
      (⟨⟨Set.range (g t), isCompact_range (hg.comp (Continuous.prodMk_right t))⟩,
        Set.range_nonempty (g t)⟩ : NonemptyCompacts X) := by
  rw [NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.continuous_iff]
  rintro B hB
  obtain ⟨k, -, U, hUo, rfl⟩ := NonemptyCompacts.mem_vietorisBasicBasis_iff.mp hB
  have hpre : (fun t : T ↦ (⟨⟨Set.range (g t),
        isCompact_range (hg.comp (Continuous.prodMk_right t))⟩,
        Set.range_nonempty (g t)⟩ : NonemptyCompacts X)) ⁻¹' NonemptyCompacts.vietorisBasic U =
      {t : T | Set.range (g t) ⊆ ⋃ j, U j} ∩
        ⋂ j, {t : T | (Set.range (g t) ∩ U j).Nonempty} := by
    ext t; simp [NonemptyCompacts.mem_vietorisBasic_iff]
  rw [hpre]
  refine IsOpen.inter (isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦ ?_)
    (isOpen_iInter_of_finite fun j ↦ isOpen_iff_mem_nhds.mpr fun t₀ ⟨_, ⟨k₀, rfl⟩, hk₀⟩ ↦ ?_)
  · have htube : ({t₀} : Set T) ×ˢ (Set.univ : Set K) ⊆ Function.uncurry g ⁻¹' ⋃ j, U j := by
      rintro ⟨t, k⟩ ⟨ht, -⟩; rw [mem_singleton_iff] at ht; subst ht; exact ht₀ (mem_range_self k)
    obtain ⟨W, V, hW, _, ht₀W, hunivV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        ((isOpen_iUnion hUo).preimage hg) htube
    refine Filter.mem_of_superset (hW.mem_nhds (ht₀W rfl)) fun t htW _ ⟨k, hk⟩ ↦ ?_
    subst hk; exact hWV (mk_mem_prod htW (hunivV (mem_univ k)))
  · exact Filter.mem_of_superset
      (((hUo j).preimage (hg.comp (Continuous.prodMk_left k₀))).mem_nhds hk₀)
      fun t ht ↦ ⟨g t k₀, mem_range_self k₀, ht⟩

private noncomputable def prongSegRaw (u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 then (2 * u, 0) else (2, u - 1)

private noncomputable def prongSegCurve (u : ℝ) : ↥prongSpace :=
  ⟨prongSegRaw (max 0 (min 2 u)), by
    have hv0 : 0 ≤ max 0 (min 2 u) := le_max_left _ _
    have hv2 : max 0 (min 2 u) ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    dsimp [prongSegRaw]; split_ifs
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨Or.inr (Or.inr rfl), ⟨by linarith, by linarith⟩⟩⟩

private lemma prongSegCurve_val_of_mem {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    (prongSegCurve u : ℝ × ℝ) = prongSegRaw u := by
  change prongSegRaw (max 0 (min 2 u)) = prongSegRaw u
  rw [(max_eq_right (le_min (by norm_num) hu0)).trans (min_eq_right hu2)]

private lemma continuous_prongSegCurve : Continuous prongSegCurve := by
  refine Continuous.subtype_mk ?_ _
  have hraw : Continuous prongSegRaw := by
    rw [show prongSegRaw = fun u : ℝ ↦ if u ≤ 1 then (2 * u, 0) else (2, u - 1) from rfl]
    exact Continuous.if_le ((continuous_const.mul continuous_id).prodMk continuous_const)
      (continuous_const.prodMk (continuous_id.sub continuous_const)) continuous_id continuous_const
      fun u hu ↦ by subst hu; norm_num
  exact hraw.comp (continuous_const.max (continuous_const.min continuous_id))

private noncomputable def prongAllRaw (u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 then (2, 1 - u)
  else if u ≤ 2 then (3 - u, 0)
  else if u ≤ 3 then (1, u - 2)
  else if u ≤ 4 then (1, 4 - u)
  else if u ≤ 5 then (5 - u, 0)
  else (0, u - 5)

private noncomputable def prongAllCurve (u : ℝ) : ↥prongSpace :=
  ⟨prongAllRaw (max 0 (min 6 u)), by
    have hv0 : 0 ≤ max 0 (min 6 u) := le_max_left _ _
    have hv6 : max 0 (min 6 u) ≤ 6 := max_le (by norm_num) (min_le_left _ _)
    dsimp [prongAllRaw]; split_ifs
    · exact Or.inl ⟨Or.inr (Or.inr rfl), ⟨by linarith, by linarith⟩⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨Or.inr (Or.inl rfl), ⟨by linarith, by linarith⟩⟩
    · exact Or.inl ⟨Or.inr (Or.inl rfl), ⟨by linarith, by linarith⟩⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨Or.inl rfl, ⟨by linarith, by linarith⟩⟩⟩

private lemma prongAllCurve_val_of_mem {u : ℝ} (hu0 : 0 ≤ u) (hu6 : u ≤ 6) :
    (prongAllCurve u : ℝ × ℝ) = prongAllRaw u := by
  change prongAllRaw (max 0 (min 6 u)) = prongAllRaw u
  rw [(max_eq_right (le_min (by norm_num) hu0)).trans (min_eq_right hu6)]

private lemma continuous_prongAllCurve : Continuous prongAllCurve := by
  refine Continuous.subtype_mk ?_ _
  have hraw : Continuous prongAllRaw := by
    rw [show prongAllRaw = fun u : ℝ ↦
        if u ≤ 1 then (2, 1 - u) else if u ≤ 2 then (3 - u, 0) else if u ≤ 3 then (1, u - 2)
        else if u ≤ 4 then (1, 4 - u) else if u ≤ 5 then (5 - u, 0) else (0, u - 5) from rfl]
    refine Continuous.if_le (continuous_const.prodMk (continuous_const.sub continuous_id))
      (Continuous.if_le ((continuous_const.sub continuous_id).prodMk continuous_const)
        (Continuous.if_le (continuous_const.prodMk (continuous_id.sub continuous_const))
          (Continuous.if_le (continuous_const.prodMk (continuous_const.sub continuous_id))
            (Continuous.if_le ((continuous_const.sub continuous_id).prodMk continuous_const)
              (continuous_const.prodMk (continuous_id.sub continuous_const))
              continuous_id continuous_const fun u hu ↦ by subst hu; norm_num)
            continuous_id continuous_const fun u hu ↦ by subst hu; norm_num)
          continuous_id continuous_const fun u hu ↦ by subst hu; norm_num)
        continuous_id continuous_const fun u hu ↦ by subst hu; norm_num)
      continuous_id continuous_const fun u hu ↦ by subst hu; norm_num
  exact hraw.comp (continuous_const.max (continuous_const.min continuous_id))

private noncomputable def prongCurveSeg {T : Type*} [TopologicalSpace T]
    (γ : ℝ → ↥prongSpace) (hγ : Continuous γ) (a b : T → ℝ)
    (ha : Continuous a) (hb : Continuous b) : T → NonemptyCompacts ↥prongSpace :=
  fun t ↦
    ⟨⟨Set.range fun u : unitInterval ↦ γ (a t + (b t - a t) * (u : ℝ)),
      isCompact_range (hγ.comp ((ha.comp continuous_const).add
        (((hb.comp continuous_const).sub (ha.comp continuous_const)).mul
          continuous_subtype_val)))⟩,
     Set.range_nonempty _⟩

private lemma continuous_prongCurveSeg {T : Type*} [TopologicalSpace T]
    (γ : ℝ → ↥prongSpace) (hγ : Continuous γ) (a b : T → ℝ)
    (ha : Continuous a) (hb : Continuous b) : Continuous (prongCurveSeg γ hγ a b ha hb) :=
  continuous_nonemptyCompacts_range_curry
    (g := fun t (u : unitInterval) ↦ γ (a t + (b t - a t) * (u : ℝ)))
    (hγ.comp ((ha.comp continuous_fst).add
      (((hb.comp continuous_fst).sub (ha.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))))

private lemma range_prongCurveSeg_eq_image_Icc {T : Type*} [TopologicalSpace T]
    (γ : ℝ → ↥prongSpace) (hγ : Continuous γ) (a b : T → ℝ)
    (ha : Continuous a) (hb : Continuous b) (t : T) (hab : a t ≤ b t) :
    (prongCurveSeg γ hγ a b ha hb t : Set ↥prongSpace) = γ '' Set.Icc (a t) (b t) := by
  ext z
  simp only [prongCurveSeg, NonemptyCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk,
    mem_range, mem_image, mem_Icc]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨a t + (b t - a t) * (u : ℝ), ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩
  · rintro ⟨v, ⟨hav, hvb⟩, rfl⟩
    by_cases heq : a t = b t
    · exact ⟨0, by simp [le_antisymm (heq ▸ hvb) hav]⟩
    · have hpos : 0 < b t - a t := sub_pos.mpr (lt_of_le_of_ne hab heq)
      refine ⟨⟨(v - a t) / (b t - a t), div_nonneg (sub_nonneg.mpr hav) (le_of_lt hpos),
        (div_le_one hpos).mpr (sub_le_sub_right hvb (a t))⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (ne_of_gt hpos), add_sub_cancel]

private noncomputable def prongHoriz (s : ℝ) : NonemptyCompacts ↥prongSpace :=
  if s ≤ 1 then
    prongCurveSeg prongSegCurve continuous_prongSegCurve
      (fun r : ℝ ↦ max 0 (3 * r - 2)) (fun r : ℝ ↦ min 2 (4 * r))
      (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
      (continuous_const.min (continuous_const.mul continuous_id)) s
  else
    prongCurveSeg prongAllCurve continuous_prongAllCurve
      (fun r : ℝ ↦ 2 * (r - 1)) (fun r : ℝ ↦ 1 + 5 * (r - 1))
      (continuous_const.mul (continuous_id.sub continuous_const))
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))) s

private lemma prongHoriz_zero :
    prongHoriz 0 = ({⟨(0, 0), Or.inr ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩} :
      NonemptyCompacts ↥prongSpace) := by
  ext z
  simp only [prongHoriz, zero_le_one, ↓reduceIte, NonemptyCompacts.coe_singleton,
    mem_singleton_iff]
  rw [range_prongCurveSeg_eq_image_Icc _ _ _ _ _ _ (0 : ℝ) (by norm_num)]
  norm_num; constructor
  · rintro rfl; apply Subtype.ext
    rw [prongSegCurve_val_of_mem le_rfl (by norm_num)]; norm_num [prongSegRaw]
  · rintro rfl; apply Subtype.ext
    rw [prongSegCurve_val_of_mem le_rfl (by norm_num)]; norm_num [prongSegRaw]

private lemma coe_prongHoriz_one :
    (prongHoriz 1 : Set ↥prongSpace) =
      {x : ↥prongSpace | x.1.1 = 2 ∧ x.1.2 ∈ Set.Icc (0 : ℝ) 1} := by
  simp only [prongHoriz, le_rfl, ↓reduceIte]
  rw [range_prongCurveSeg_eq_image_Icc _ _ _ _ _ _ (1 : ℝ) (by norm_num)]
  norm_num; ext x
  simp only [mem_image, mem_Icc, mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    rw [prongSegCurve_val_of_mem (by linarith) hu2]
    dsimp [prongSegRaw]; split_ifs with h
    · have hu_eq : u = 1 := le_antisymm h hu1
      subst hu_eq; exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨hx1, hy0, hy1⟩
    refine ⟨x.1.2 + 1, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    rw [prongSegCurve_val_of_mem (by linarith) (by linarith)]
    dsimp [prongSegRaw]; split_ifs
    · ext <;> simp [hx1, show x.1.2 = 0 by linarith]
    · ext <;> simp [hx1]

private lemma coe_prongHoriz_two :
    (prongHoriz 2 : Set ↥prongSpace) =
      {x : ↥prongSpace | (x.1.1 ∈ ({0, 1} : Set ℝ) ∧ x.1.2 ∈ Set.Icc (0 : ℝ) 1) ∨
        (x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 0)} := by
  have h2 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
  simp only [prongHoriz, h2, ↓reduceIte]
  rw [range_prongCurveSeg_eq_image_Icc _ _ _ _ _ _ (2 : ℝ) (by norm_num)]
  norm_num; ext x
  simp only [mem_image, mem_Icc, mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu2, hu6⟩, rfl⟩
    rw [prongAllCurve_val_of_mem (by linarith) hu6]
    dsimp [prongAllRaw]; split_ifs with h1 h2 h3 h4 h5
    · linarith
    · have hu_eq : u = 2 := le_antisymm h2 hu2
      subst hu_eq; exact Or.inl ⟨Or.inr (by norm_num), by norm_num, by norm_num⟩
    · exact Or.inl ⟨Or.inr rfl, by linarith, by linarith⟩
    · exact Or.inl ⟨Or.inr rfl, by linarith, by linarith⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨Or.inl rfl, by linarith, by linarith⟩
  · rintro (⟨hx | hx, hy0, hy1⟩ | ⟨⟨hx0, hx1⟩, hy⟩)
    · refine ⟨5 + x.1.2, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      rw [prongAllCurve_val_of_mem (by linarith) (by linarith)]
      dsimp [prongAllRaw]; split_ifs <;> first | linarith | (ext <;> linarith)
    · refine ⟨2 + x.1.2, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      rw [prongAllCurve_val_of_mem (by linarith) (by linarith)]
      dsimp [prongAllRaw]; split_ifs <;> first | linarith | (ext <;> linarith)
    · refine ⟨5 - x.1.1, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      rw [prongAllCurve_val_of_mem (by linarith) (by linarith)]
      dsimp [prongAllRaw]; split_ifs <;> first | linarith | (ext <;> linarith)

private lemma continuous_prongHoriz : Continuous prongHoriz := by
  refine Continuous.if_le (continuous_prongCurveSeg _ _ _ _ _ _)
    (continuous_prongCurveSeg _ _ _ _ _ _) continuous_id continuous_const fun s hs ↦ ?_
  subst hs
  have hL1 : prongCurveSeg prongSegCurve continuous_prongSegCurve
      (fun r : ℝ ↦ max 0 (3 * r - 2)) (fun r : ℝ ↦ min 2 (4 * r))
      (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
      (continuous_const.min (continuous_const.mul continuous_id)) 1 = prongHoriz 1 := by
    simp [prongHoriz]
  rw [hL1]; ext z
  rw [coe_prongHoriz_one, range_prongCurveSeg_eq_image_Icc _ _ _ _ _ _ (1 : ℝ) (by norm_num)]
  norm_num; constructor
  · rintro ⟨hx1, hy0, hy1⟩
    refine ⟨1 - z.1.2, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    rw [prongAllCurve_val_of_mem (by linarith) (by linarith)]
    dsimp [prongAllRaw]
    have hle : 1 - z.1.2 ≤ 1 := by linarith
    simp only [hle, ↓reduceIte]; ext <;> simp [hx1]
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    rw [prongAllCurve_val_of_mem hu0 (by linarith)]
    dsimp [prongAllRaw]; simp only [hu1, ↓reduceIte]
    exact ⟨trivial, by linarith, by linarith⟩

/-- **Example 5.3**: Explicit Vietoris-continuous extension `F : prongSpace → NonemptyCompacts`
of the set-valued map `G` on `{0, 1, 2} × [0, 1]`. -/
noncomputable def prongMap (x : ↥prongSpace) : NonemptyCompacts ↥prongSpace :=
  if x.1.1 = 0 then ({x} : NonemptyCompacts ↥prongSpace) else prongHoriz x.1.1

@[simp]
theorem coe_prongMap_zero {x : ↥prongSpace} (hx : x.1.1 = 0) :
    (prongMap x : Set ↥prongSpace) = {x} := by
  simp [prongMap, hx]

@[simp]
theorem coe_prongMap_one {x : ↥prongSpace} (hx : x.1.1 = 1) :
    (prongMap x : Set ↥prongSpace) =
      {y : ↥prongSpace | y.1.1 = 2 ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1} := by
  rw [prongMap]; split_ifs <;> first | linarith | rw [hx, coe_prongHoriz_one]

@[simp]
theorem coe_prongMap_two {x : ↥prongSpace} (hx : x.1.1 = 2) :
    (prongMap x : Set ↥prongSpace) =
      {y : ↥prongSpace | (y.1.1 ∈ ({0, 1} : Set ℝ) ∧ y.1.2 ∈ Set.Icc (0 : ℝ) 1) ∨
        (y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 0)} := by
  rw [prongMap]; split_ifs <;> first | linarith | rw [hx, coe_prongHoriz_two]

/-- **Example 5.3**: `prongMap` extends `G` on $\{0, 1, 2\} \times [0, 1]$. -/
theorem isProngMapExtension_prongMap : IsProngMapExtension prongMap :=
  isProngMapExtension_iff.mpr
    ⟨fun _ hx ↦ coe_prongMap_zero hx, fun _ hx ↦ coe_prongMap_one hx,
      fun _ hx ↦ coe_prongMap_two hx⟩

/-- **Example 5.3**: `prongMap` is Vietoris continuous on `prongSpace`. -/
theorem isVietorisContinuous_prongMap :
    IsVietorisContinuous (fun x ↦ (prongMap x : Set ↥prongSpace)) := by
  rw [isVietorisContinuous_iff_continuous]
  let A : Set ↥prongSpace := {x | x.1.1 = 0}
  let B : Set ↥prongSpace :=
    Subtype.val ⁻¹' (({1, 2} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 2 ×ˢ {0}))
  have hfst : Continuous fun x : ↥prongSpace ↦ x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have cA : ContinuousOn prongMap A :=
    NonemptyCompacts.continuous_singleton.continuousOn.congr
      fun x (hx : x.1.1 = 0) ↦ by simp [prongMap, hx]
  have cB : ContinuousOn prongMap B :=
    (continuous_prongHoriz.comp hfst).continuousOn.congr fun x hx ↦ by
      simp only [B, mem_preimage, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff] at hx
      by_cases h0 : x.1.1 = 0
      · have hy0 : x.1.2 = 0 := by
          rcases hx with ⟨h1 | h2, _⟩ | ⟨_, hy⟩ <;> [linarith; linarith; exact hy]
        obtain rfl : x = ⟨(0, 0), Or.inr ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩ :=
          Subtype.ext (Prod.ext h0 hy0)
        simp [prongMap, prongHoriz_zero]
      · simp [prongMap, h0]
  have hunion := cA.union_of_isClosed cB (isClosed_singleton.preimage hfst)
    ((((isClosed_singleton.union isClosed_singleton).prod isClosed_Icc).union
      (isClosed_Icc.prod isClosed_singleton)).preimage continuous_subtype_val)
  have hcov : A ∪ B = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq, mem_preimage, mem_prod,
      mem_insert_iff, mem_singleton_iff]
    rcases mem_prongSpace_iff.mp x.2 with ⟨h0 | h1 | h2, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨Or.inl h1, hy⟩)
    · exact Or.inr (Or.inl ⟨Or.inr h2, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
  rw [hcov] at hunion
  exact continuousOn_univ.mp hunion

/-- **Example 5.3**: `prongMap` is not transitive on `prongSpace`. -/
theorem not_isSetTransitive_prongMap : ¬ IsSetTransitive prongMap :=
  not_isSetTransitive_of_isProngMapExtension isProngMapExtension_prongMap

/-- **Example 5.3**: Every point `x₀ ∈ {2} × [0, 1]` has a weak dense orbit under `prongMap`. -/
theorem hasSetWeakDenseOrbit_prongMap_of_fst_eq_two {x₀ : ↥prongSpace} (hx₀ : x₀.1.1 = 2) :
    HasSetWeakDenseOrbit prongMap x₀ :=
  hasSetWeakDenseOrbit_of_isProngMapExtension isVietorisContinuous_prongMap
    isProngMapExtension_prongMap hx₀

end Example53

end Papers.arxiv_2507_12272
