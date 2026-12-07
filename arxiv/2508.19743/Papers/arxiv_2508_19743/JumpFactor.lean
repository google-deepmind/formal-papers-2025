module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19743.JumpCF

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Jump-Transformation Factors and Generalized `J_A` Theorem (Section 3.1 Remark & Figure 2)

Formalizes the Section 3.1 Remark (`superoptimal_continued_fractions.tex:444–455`) and Figure 2
(`\label{fibonacci-1d_fig}`) of S. Sanderson, *Superoptimal continued fractions*
(`arXiv:2508.19743v2`):

1. **First-entry jump transformations**: defines `gaussEntryTime A x` (first nonnegative index
   `k : ℕ` with `gaussMap^[k] x ∈ A`) and the jump transformation
   `jumpTransform A x = gaussMap^[gaussEntryTime A x + 1] x` (leaving points that never enter `A`
   fixed), together with measurability and `[0, 1)`-invariance.
2. **One-dimensional factor `(jumpFactorMap b, genGaussMeasure b)` for `b > 1`**: proves the
   semiconjugacy `jumpFactorMap b ∘ Prod.fst = Prod.fst ∘ inducedNakadaMap (jumpRegion b)` on
   `nakadaIrrDomain` (hence `inducedNakadaMeasure (jumpRegion b)`-a.e.) and pointwise on
   `jumpRegionWordDigit b W a` under the sharp initial-coordinate guard, and deduces measure
   preservation, ergodicity, and absolute continuity with respect to `volume.restrict (Ico 0 1)`.
3. **Explicit Figure 2 branches (`b = 2`)**: evaluates `jumpFactorMap 2 0 = 0` and proves the exact
   rational linear branch formula on every Fibonacci cell `fibRegionDigit n a` (`a ≥ 2`).
4. **Generalized `J_A` construction**: for any measurable `A ⊆ Ico 0 1` with
   `gaussMeasure (Ico 0 1 \ gaussMap '' A) = 0`, puts `Δ = nakadaMap '' (A ×ˢ Icc 0 1)` and proves
   `MeasurableSet Δ`, `0 < nakadaMeasure Δ`, the factor relation `J_A ∘ π = π ∘ 𝒢_Δ` on
   `nakadaIrrDomain` and `inducedNakadaMeasure Δ`-a.e., and that `π_*(ν̄_Δ)` is an ergodic,
   absolutely continuous invariant probability measure for `jumpTransform A`.
5. **Witness**: verifies all hypotheses and conclusions of `jumpTransform_ergodic_acip` on the
   half-interval `A = Icc (0 : ℝ) (1 / 2)` alongside explicit point evaluations.

## Main declarations

- `gaussEntryTime`, `jumpTransform`, `jumpFactorMap`, `jumpInducedRegion`, `jumpInducedMeasure`
- `gaussEntryTime_jumpFactor_eq`, `jumpFactorMap_jumpRegionWordDigit`,
  `inducedNakadaMap_fst_eq_jumpFactorMap_of_guard`,
  `hittingTime_jumpRegion_eq_gaussEntryTime_add_one`,
  `inducedNakadaMap_fst_eq_jumpFactorMap_of_irrDomain`, `ae_semiconj_jumpFactorMap`,
  `measurePreserving_jumpFactorMap`, `ergodic_jumpFactorMap`,
  `genGaussMeasure_absolutelyContinuous_volume_Ico`
- `jumpFactorMap_two_zero`, `jumpFactorMap_two_fibRegionDigit`
- `jumpInducedRegion_eq`, `measurableSet_jumpInducedRegion`, `nakadaMeasure_jumpInducedRegion`,
  `nakadaMeasure_jumpInducedRegion_pos`, `hittingTime_jumpInducedRegion_eq_gaussEntryTime_add_one`,
  `inducedNakadaMap_fst_jumpInducedRegion_eq`, `isProbabilityMeasure_jumpInducedMeasure`,
  `jumpInducedMeasure_absolutelyContinuous`, `measurePreserving_jumpTransform`,
  `ergodic_jumpTransform`, `jumpTransform_ergodic_acip`
- `jumpTransform_half_interval_witness`
-/

public section

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2508_19743

/-! ### 1. First-Entry Times and Jump Transformations of the Gauss Map -/

section JumpTransformDefs

/-- First entry time `n_A(x) = inf {k ∈ ℕ | G^k(x) ∈ A}` in `ℕ∞` (equal to `⊤` if `x` never
enters `A`). -/
@[expose] noncomputable def gaussEntryTime (A : Set ℝ) (x : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | gaussMap^[k] x ∈ A})

/-- Definitional unfolding of `gaussEntryTime`. -/
theorem gaussEntryTime_def (A : Set ℝ) (x : ℝ) :
    gaussEntryTime A x = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | gaussMap^[k] x ∈ A}) := rfl

private lemma gaussEntryTime_eq_natCast_sInf {A : Set ℝ} {x : ℝ}
    (hT : {k : ℕ | gaussMap^[k] x ∈ A}.Nonempty) :
    gaussEntryTime A x = ((sInf {k : ℕ | gaussMap^[k] x ∈ A} : ℕ) : ℕ∞) := by
  rw [gaussEntryTime_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le ⟨sInf {k : ℕ | gaussMap^[k] x ∈ A}, Nat.sInf_mem hT, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hk)

theorem gaussEntryTime_eq_top_iff {A : Set ℝ} {x : ℝ} :
    gaussEntryTime A x = ⊤ ↔ ∀ k : ℕ, gaussMap^[k] x ∉ A := by
  constructor
  · intro h k hk
    have hlt : gaussEntryTime A x ≤ (k : ℕ∞) := sInf_le ⟨k, hk, rfl⟩
    rw [h] at hlt
    exact ENat.top_ne_natCast k (le_antisymm le_top hlt).symm
  · intro h
    have hemp : {k : ℕ | gaussMap^[k] x ∈ A} = ∅ := eq_empty_of_forall_notMem h
    simp [gaussEntryTime_def, hemp]

theorem gaussEntryTime_ne_top_iff {A : Set ℝ} {x : ℝ} :
    gaussEntryTime A x ≠ ⊤ ↔ ∃ k : ℕ, gaussMap^[k] x ∈ A := by
  simp only [ne_eq, gaussEntryTime_eq_top_iff, not_forall, not_not]

theorem gaussEntryTime_eq_nat_iff {A : Set ℝ} {x : ℝ} {n : ℕ} :
    gaussEntryTime A x = (n : ℕ∞) ↔
      gaussMap^[n] x ∈ A ∧ ∀ m : ℕ, m < n → gaussMap^[m] x ∉ A := by
  constructor
  · intro h
    have hne : gaussEntryTime A x ≠ ⊤ := h ▸ ENat.natCast_ne_top n
    obtain ⟨k, hk⟩ := gaussEntryTime_ne_top_iff.mp hne
    rw [gaussEntryTime_eq_natCast_sInf ⟨k, hk⟩, Nat.cast_inj] at h
    have hmem_inf : gaussMap^[sInf {k : ℕ | gaussMap^[k] x ∈ A}] x ∈ A :=
      Set.mem_ofPred_eq.mp (Nat.sInf_mem (s := {k : ℕ | gaussMap^[k] x ∈ A}) ⟨k, hk⟩)
    refine ⟨h ▸ hmem_inf, fun m hm hmem ↦ ?_⟩
    have hle : sInf {k : ℕ | gaussMap^[k] x ∈ A} ≤ m :=
      Nat.sInf_le (Set.mem_ofPred_eq.mpr hmem)
    omega
  · rintro ⟨hn, hmin⟩
    rw [gaussEntryTime_eq_natCast_sInf ⟨n, hn⟩, Nat.cast_inj]
    refine le_antisymm (Nat.sInf_le hn) ?_
    by_contra! hlt
    have hmem_inf : gaussMap^[sInf {k : ℕ | gaussMap^[k] x ∈ A}] x ∈ A :=
      Set.mem_ofPred_eq.mp (Nat.sInf_mem (s := {k : ℕ | gaussMap^[k] x ∈ A}) ⟨n, hn⟩)
    exact hmin _ hlt hmem_inf

/-- Borel measurability of `gaussEntryTime A` whenever `A` is measurable. -/
theorem measurable_gaussEntryTime {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (gaussEntryTime A) := by
  refine measurable_to_countable' fun y ↦ ?_
  rcases eq_or_ne y ⊤ with rfl | hy
  · have hpre : gaussEntryTime A ⁻¹' {⊤} = ⋂ k : ℕ, (gaussMap^[k]) ⁻¹' Aᶜ := by
      ext x; simp [gaussEntryTime_eq_top_iff]
    rw [hpre]
    exact MeasurableSet.iInter fun k ↦ (hA.compl.preimage (measurable_gaussMap.iterate k))
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hy
    have hpre : gaussEntryTime A ⁻¹' {(n : ℕ∞)} =
        (gaussMap^[n]) ⁻¹' A ∩ ⋂ m : ℕ, ⋂ (_ : m < n), (gaussMap^[m]) ⁻¹' Aᶜ := by
      ext x; simp [gaussEntryTime_eq_nat_iff]
    rw [hpre]
    exact (hA.preimage (measurable_gaussMap.iterate n)).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        hA.compl.preimage (measurable_gaussMap.iterate m))

/-- The jump transformation `J_A(x) = G^{n_A(x) + 1}(x)` of `gaussMap` associated to `A ⊆ [0, 1)`,
extended by the identity at points whose forward `gaussMap`-orbit never visits `A`. -/
@[expose] noncomputable def jumpTransform (A : Set ℝ) (x : ℝ) : ℝ :=
  if gaussEntryTime A x = ⊤ then x else gaussMap^[(gaussEntryTime A x).toNat + 1] x

/-- Definitional unfolding of `jumpTransform`. -/
theorem jumpTransform_def (A : Set ℝ) (x : ℝ) :
    jumpTransform A x =
      if gaussEntryTime A x = ⊤ then x else gaussMap^[(gaussEntryTime A x).toNat + 1] x := rfl

@[simp, grind ←]
theorem jumpTransform_of_gaussEntryTime_eq_nat {A : Set ℝ} {x : ℝ} {n : ℕ}
    (h : gaussEntryTime A x = (n : ℕ∞)) :
    jumpTransform A x = gaussMap^[n + 1] x := by
  rw [jumpTransform_def, h]; simp

@[simp, grind =]
theorem jumpTransform_of_gaussEntryTime_eq_top {A : Set ℝ} {x : ℝ}
    (h : gaussEntryTime A x = ⊤) :
    jumpTransform A x = x := by
  simp [jumpTransform_def, h]

theorem jumpTransform_eq_iterate_toNat {A : Set ℝ} {x : ℝ} (hfin : gaussEntryTime A x ≠ ⊤) :
    jumpTransform A x = gaussMap^[(gaussEntryTime A x).toNat + 1] x := by
  simp [jumpTransform_def, hfin]

/-- `jumpTransform A` preserves `[0, 1)`. -/
theorem jumpTransform_mapsTo_Ico (A : Set ℝ) :
    MapsTo (jumpTransform A) (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) := by
  intro x hx
  by_cases htop : gaussEntryTime A x = ⊤
  · simpa [jumpTransform_def, htop] using hx
  · rw [jumpTransform_eq_iterate_toNat htop, Function.iterate_succ_apply']
    exact gaussMap_mem_Ico _

/-- Borel measurability of `jumpTransform A` whenever `A` is measurable. -/
theorem measurable_jumpTransform {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (jumpTransform A) := by
  have hm := measurable_gaussEntryTime hA
  intro S hS
  have hpre : jumpTransform A ⁻¹' S =
      ((gaussEntryTime A ⁻¹' {⊤}) ∩ S) ∪
        ⋃ n : ℕ, ((gaussEntryTime A ⁻¹' {(n : ℕ∞)}) ∩ (gaussMap^[n + 1]) ⁻¹' S) := by
    ext x
    cases h : gaussEntryTime A x using ENat.recTopCoe with
    | top => simp [h]
    | coe n => simp [h]
  rw [hpre]
  refine (((measurableSet_singleton (⊤ : ℕ∞)).preimage hm).inter hS).union
    (MeasurableSet.iUnion fun n ↦ ?_)
  exact ((measurableSet_singleton (n : ℕ∞)).preimage hm).inter
    ((measurable_gaussMap.iterate (n + 1)) hS)

/-- The one-dimensional factor map `G_Δ = jumpTransform [0, 1 / b]` for the jump region
`Δ = [0, 1) × [0, 1 / b]`. -/
@[expose] noncomputable def jumpFactorMap (b : ℕ) : ℝ → ℝ :=
  jumpTransform (Icc (0 : ℝ) (1 / (b : ℝ)))

/-- Definitional unfolding of `jumpFactorMap`. -/
theorem jumpFactorMap_def (b : ℕ) :
    jumpFactorMap b = jumpTransform (Icc (0 : ℝ) (1 / (b : ℝ))) := rfl

/-- Borel measurability of `jumpFactorMap b`. -/
theorem measurable_jumpFactorMap (b : ℕ) : Measurable (jumpFactorMap b) :=
  measurable_jumpTransform measurableSet_Icc

/-- `jumpFactorMap b` preserves `[0, 1)`. -/
theorem jumpFactorMap_mapsTo_Ico (b : ℕ) :
    MapsTo (jumpFactorMap b) (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) :=
  jumpTransform_mapsTo_Ico (Icc (0 : ℝ) (1 / (b : ℝ)))

end JumpTransformDefs

/-! ### 2. One-Dimensional Factor `(jumpFactorMap b, genGaussMeasure b)` for `b > 1` -/

section JumpFactorSection

private lemma measurePreserving_of_ae_semiconj {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μ' : Measure β} {g : α → β} {f : α → α} {f' : β → β}
    (hg : MeasurePreserving g μ μ') (hf : MeasurePreserving f μ μ) (hf' : Measurable f')
    (h_ae : (fun x ↦ g (f x)) =ᵐ[μ] (fun x ↦ f' (g x))) :
    MeasurePreserving f' μ' μ' := by
  refine ⟨hf', ?_⟩
  calc
    Measure.map f' μ' = Measure.map f' (Measure.map g μ) := by rw [hg.map_eq]
    _ = Measure.map (f' ∘ g) μ := Measure.map_map hf' hg.measurable
    _ = Measure.map (g ∘ f) μ := Measure.map_congr h_ae.symm
    _ = Measure.map g (Measure.map f μ) := (Measure.map_map hg.measurable hf.measurable).symm
    _ = Measure.map g μ := by rw [hf.map_eq]
    _ = μ' := hg.map_eq

private lemma ergodic_of_ae_semiconj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μ' : Measure β} {g : α → β} {f : α → α} {f' : β → β}
    (hg : MeasurePreserving g μ μ') (hf : Ergodic f μ) (hf' : Measurable f')
    (h_ae : (fun x ↦ g (f x)) =ᵐ[μ] (fun x ↦ f' (g x))) :
    Ergodic f' μ' := by
  refine ⟨measurePreserving_of_ae_semiconj hg hf.toMeasurePreserving hf' h_ae, ⟨fun s hs₀ hs₁ ↦ ?_⟩⟩
  rw [← hg.aeconst_preimage hs₀]
  refine hf.aeconst_set (hs₀.preimage hg.quasiMeasurePreserving) ?_
  have h1 : f ⁻¹' (g ⁻¹' s) =ᵐ[μ] g ⁻¹' (f' ⁻¹' s) :=
    eventuallyEqSet_iff.mpr (h_ae.mono fun x hx ↦ by simp only [mem_preimage, hx])
  exact h1.trans (hg.quasiMeasurePreserving.preimage_ae_eq hs₁)

private lemma iterate_gaussMap_pos_of_cfDigit_pos {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {k : ℕ}
    (hdig : 1 ≤ cfDigit x (k + 1)) : 0 < gaussMap^[k] x := by
  rw [← one_le_cfDigit_succ_iff hx k]; exact hdig

private lemma iterate_gaussMap_mem_Ioc_inv_of_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    {k d : ℕ} (hd1 : 1 ≤ d) (hdig : cfDigit x (k + 1) = d) :
    gaussMap^[k] x ∈ Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) := by
  have hy_pos : 0 < gaussMap^[k] x := iterate_gaussMap_pos_of_cfDigit_pos hx (by omega)
  have hfl : (⌊(gaussMap^[k] x)⁻¹⌋ : ℤ) = (d : ℤ) := by
    rw [← gaussDigit_eq_floor_inv, ← cfDigit_succ_cast_int hx k, hdig]
  have hlt : (d : ℝ) ≤ (gaussMap^[k] x)⁻¹ ∧ (gaussMap^[k] x)⁻¹ < (d : ℝ) + 1 := by
    simpa [Int.floor_eq_iff] using hfl
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  refine ⟨?_, ?_⟩
  · rw [one_div_lt (by positivity) hy_pos, one_div]; exact hlt.2
  · rw [le_one_div hy_pos hd_pos, one_div]; exact hlt.1

/-- **First-entry time on `Δ_W(a)`**: for `1 < b`, `W ∈ 𝒲_b`, `b ≤ a`, and `z ∈ Δ_W(a)`,
`gaussEntryTime (Icc 0 (1 / b)) z.1 = W.length`. -/
theorem gaussEntryTime_jumpFactor_eq {b : ℕ} (hb : 1 < b) {W : List ℕ} (hW : IsJumpWord b W)
    {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a) :
    gaussEntryTime (Icc (0 : ℝ) (1 / (b : ℝ))) z.1 = (W.length : ℕ∞) := by
  have hW1 : ∀ w ∈ W, 1 ≤ w := fun w hw ↦ (hW w hw).1
  obtain ⟨hzJ, hdigW, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit hb hW1 ha hz
  have hb_pos : (0 : ℝ) < b := by positivity
  refine gaussEntryTime_eq_nat_iff.mpr ⟨?_, fun m hm hmem ↦ ?_⟩
  · have hmemA := iterate_gaussMap_mem_Ioc_inv_of_cfDigit hzJ.1 (by omega) hdigA
    have ha_ge : (b : ℝ) ≤ a := by exact_mod_cast ha
    exact ⟨le_trans (by positivity) hmemA.1.le,
      hmemA.2.trans (one_div_le_one_div_of_le hb_pos ha_ge)⟩
  · have hm_mem :=
      iterate_gaussMap_mem_Ioc_inv_of_cfDigit hzJ.1 (hW _ (List.getElem_mem hm)).1 (hdigW m hm)
    have hwm_lt : (W[m] : ℝ) + 1 ≤ b := by
      exact_mod_cast (hW _ (List.getElem_mem hm)).2
    have hlt_inv : 1 / (b : ℝ) < gaussMap^[m] z.1 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hwm_lt) hm_mem.1
    linarith [hmem.2]

/-- Explicit iterate evaluation `jumpFactorMap b z.1 = gaussMap^[W.length + 1] z.1` on
`Δ_W(a)`. -/
theorem jumpFactorMap_jumpRegionWordDigit {b : ℕ} (hb : 1 < b) {W : List ℕ} (hW : IsJumpWord b W)
    {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a) :
    jumpFactorMap b z.1 = gaussMap^[W.length + 1] z.1 :=
  jumpTransform_of_gaussEntryTime_eq_nat (gaussEntryTime_jumpFactor_eq hb hW ha hz)

/-- Pointwise factor identity `(inducedNakadaMap (jumpRegion b) z).1 = jumpFactorMap b z.1`
on `Δ_W(a)` under the sharp initial-coordinate guard. -/
theorem inducedNakadaMap_fst_eq_jumpFactorMap_of_guard {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : IsJumpWord b W) {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    (inducedNakadaMap (jumpRegion b) z).1 = jumpFactorMap b z.1 := by
  rw [inducedNakadaMap_jumpRegion_eq hb hW ha hz hy_guard, iterate_nakadaMap_fst,
    jumpFactorMap_jumpRegionWordDigit hb hW ha hz]

private lemma nakadaMap_iterate_mem_jumpRegion_iff_of_irr {b : ℕ} (hb : 1 < b)
    {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) (k : ℕ) :
    nakadaMap^[k + 1] z ∈ jumpRegion b ↔ gaussMap^[k] z.1 ∈ Icc (0 : ℝ) (1 / (b : ℝ)) := by
  have hw : nakadaMap^[k] z ∈ nakadaIrrDomain := by
    induction k with
    | zero => exact hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact nakadaMap_mem_nakadaIrrDomain ih
  set w := nakadaMap^[k] z
  have hw1 : w.1 ∈ Ioo (0 : ℝ) 1 := hw.1
  have hw2 : w.2 ∈ Ioo (0 : ℝ) 1 := hw.2.1
  have hw1_ne : w.1 ≠ 0 := hw1.1.ne'
  have hw_next_dom : nakadaMap w ∈ nakadaDomain :=
    mapsTo_nakadaMap_nakadaDomain (nakadaIrrDomain_subset_nakadaDomain hw)
  have hdigit : 1 ≤ gaussDigit w.1 := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]
    exact_mod_cast ((one_lt_inv₀ hw1.1).mpr hw1.2).le
  have hsum_pos : (0 : ℝ) < (gaussDigit w.1 : ℝ) + w.2 := by
    have : (1 : ℝ) ≤ gaussDigit w.1 := by exact_mod_cast hdigit
    linarith [hw2.1]
  have hb_pos : (0 : ℝ) < b := by positivity
  rw [Function.iterate_succ_apply', mem_jumpRegion_iff,
    show (nakadaMap w).2 = ((gaussDigit w.1 : ℝ) + w.2)⁻¹ by
      rw [show w = (w.1, w.2) from rfl, nakadaMap_of_ne_zero hw1_ne]]
  refine ⟨fun ⟨_, _, hle⟩ ↦ ?_,
    fun hmem ↦ ⟨hw_next_dom.1, show 0 ≤ ((gaussDigit w.1 : ℝ) + w.2)⁻¹ from
      inv_nonneg.mpr hsum_pos.le, ?_⟩⟩
  · have hb_le : (b : ℝ) ≤ (gaussDigit w.1 : ℝ) + w.2 := by
      rw [← one_div, one_div_le_one_div hsum_pos hb_pos] at hle
      exact hle
    have hdig_ge : (b : ℤ) ≤ gaussDigit w.1 := by
      by_contra! hlt
      have : (gaussDigit w.1 : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [hw2.2]
    have hinv_ge : (b : ℝ) ≤ w.1⁻¹ := by
      have hfl : ((b : ℤ) : ℝ) ≤ (gaussDigit w.1 : ℝ) := by exact_mod_cast hdig_ge
      rw [gaussDigit_eq_floor_inv] at hfl
      exact hfl.trans (Int.floor_le w.1⁻¹)
    rw [← iterate_nakadaMap_fst]
    refine ⟨hw1.1.le, ?_⟩
    rw [le_one_div hw1.1 hb_pos, one_div]
    exact hinv_ge
  · have hle : gaussMap^[k] z.1 ≤ 1 / (b : ℝ) := hmem.2
    rw [← iterate_nakadaMap_fst (n := k) (z := z), le_one_div hw1.1 hb_pos, one_div] at hle
    have hdig_ge : (b : ℝ) ≤ (gaussDigit w.1 : ℝ) := by
      exact_mod_cast (gaussDigit_eq_floor_inv w.1).symm ▸ Int.le_floor.mpr hle
    rw [← one_div, one_div_le_one_div hsum_pos hb_pos]
    linarith [hw2.1]

/-- Exact hitting-time / first-entry identity on the full-measure irrational core
`nakadaIrrDomain`: `j_Δ(z) = n_{[0, 1/b]}(z.1) + 1`. -/
theorem hittingTime_jumpRegion_eq_gaussEntryTime_add_one {b : ℕ} (hb : 1 < b)
    {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    hittingTime (jumpRegion b) z = gaussEntryTime (Icc (0 : ℝ) (1 / (b : ℝ))) z.1 + 1 := by
  set A := Icc (0 : ℝ) (1 / (b : ℝ))
  by_cases htop : gaussEntryTime A z.1 = ⊤
  · rw [htop, top_add]
    refine hittingTime_eq_top_iff.mpr fun n hn hmem ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hg := (nakadaMap_iterate_mem_jumpRegion_iff_of_irr hb hz k).mp hmem
    exact gaussEntryTime_eq_top_iff.mp htop k hg
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn, ← Nat.cast_one, ← Nat.cast_add]
    obtain ⟨hmem, hmin⟩ := gaussEntryTime_eq_nat_iff.mp hn.symm
    refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt hmem' ↦ ?_⟩
    · exact (nakadaMap_iterate_mem_jumpRegion_iff_of_irr hb hz n).mpr hmem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact hmin k (by omega) ((nakadaMap_iterate_mem_jumpRegion_iff_of_irr hb hz k).mp hmem')

/-- Exact pointwise factor identity `G_Δ(π(z)) = π(𝒢_Δ(z))` on `nakadaIrrDomain`. -/
theorem inducedNakadaMap_fst_eq_jumpFactorMap_of_irrDomain {b : ℕ} (hb : 1 < b)
    {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    (inducedNakadaMap (jumpRegion b) z).1 = jumpFactorMap b z.1 := by
  set A := Icc (0 : ℝ) (1 / (b : ℝ))
  by_cases htop : gaussEntryTime A z.1 = ⊤
  · have hht : hittingTime (jumpRegion b) z = ⊤ := by
      rw [hittingTime_jumpRegion_eq_gaussEntryTime_add_one hb hz, htop, top_add]
    rw [inducedNakadaMap_of_hittingTime_eq_top hht, jumpFactorMap_def,
      jumpTransform_of_gaussEntryTime_eq_top htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hht : hittingTime (jumpRegion b) z = ((n + 1 : ℕ) : ℕ∞) := by
      rw [hittingTime_jumpRegion_eq_gaussEntryTime_add_one hb hz, ← hn]; norm_cast
    rw [inducedNakadaMap_of_hittingTime_eq_nat hht, iterate_nakadaMap_fst, jumpFactorMap_def,
      jumpTransform_of_gaussEntryTime_eq_nat hn.symm]

/-- Almost-everywhere semiconjugacy `π ∘ 𝒢_Δ = G_Δ ∘ π` under `inducedNakadaMeasure (jumpRegion b)`.
-/
theorem ae_semiconj_jumpFactorMap {b : ℕ} (hb : 1 < b) :
    (fun z ↦ (inducedNakadaMap (jumpRegion b) z).1) =ᵐ[inducedNakadaMeasure (jumpRegion b)]
      fun z ↦ jumpFactorMap b z.1 := by
  have hcompl : inducedNakadaMeasure (jumpRegion b) nakadaIrrDomainᶜ = 0 := by
    rw [inducedNakadaMeasure_apply (measurableSet_jumpRegion b)]
    have hle : nakadaMeasure (jumpRegion b ∩ nakadaIrrDomainᶜ) ≤ nakadaMeasure nakadaIrrDomainᶜ :=
      measure_mono inter_subset_right
    rw [nakadaMeasure_nakadaIrrDomain_compl, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hcompl
  intro hmem
  exact hz (inducedNakadaMap_fst_eq_jumpFactorMap_of_irrDomain hb hmem)

/-- `jumpFactorMap b` preserves `genGaussMeasure b` for every `1 < b`. -/
theorem measurePreserving_jumpFactorMap {b : ℕ} (hb : 1 < b) :
    MeasurePreserving (jumpFactorMap b) (genGaussMeasure (b : ℝ)) (genGaussMeasure (b : ℝ)) := by
  have hb1 : 1 ≤ b := le_of_lt hb
  have hb_pos : (0 : ℝ) < b := by positivity
  have hmp_fst :
      MeasurePreserving Prod.fst (inducedNakadaMeasure (jumpRegion b))
        (genGaussMeasure (b : ℝ)) := by
    refine ⟨measurable_fst, ?_⟩
    rw [map_fst_inducedNakadaMeasure_jumpRegion hb1, genGaussMeasure_def,
      Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [genGaussDensity_eq, one_div])
  exact measurePreserving_of_ae_semiconj hmp_fst
    (measurePreserving_inducedNakadaMap (measurableSet_jumpRegion b))
    (measurable_jumpFactorMap b) (ae_semiconj_jumpFactorMap hb)

/-- Ergodicity of the 1D factor `(jumpFactorMap b, genGaussMeasure b)` for every `1 < b`. -/
theorem ergodic_jumpFactorMap {b : ℕ} (hb : 1 < b) :
    Ergodic (jumpFactorMap b) (genGaussMeasure (b : ℝ)) := by
  have hb1 : 1 ≤ b := le_of_lt hb
  have hmp_fst :
      MeasurePreserving Prod.fst (inducedNakadaMeasure (jumpRegion b))
        (genGaussMeasure (b : ℝ)) := by
    refine ⟨measurable_fst, ?_⟩
    rw [map_fst_inducedNakadaMeasure_jumpRegion hb1, genGaussMeasure_def,
      Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [genGaussDensity_eq, one_div])
  exact ergodic_of_ae_semiconj hmp_fst
    (ergodic_inducedNakadaMap (measurableSet_jumpRegion b))
    (measurable_jumpFactorMap b) (ae_semiconj_jumpFactorMap hb)

/-- Absolute continuity of `genGaussMeasure b` with respect to `volume.restrict (Ico 0 1)`. -/
theorem genGaussMeasure_absolutelyContinuous_volume_Ico (b : ℕ) :
    genGaussMeasure (b : ℝ) ≪ volume.restrict (Ico (0 : ℝ) 1) := by
  rw [genGaussMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact withDensity_absolutelyContinuous _ _

end JumpFactorSection

/-! ### 3. Explicit `b = 2` Graph Formula (Figure 2 / `\label{fibonacci-1d_fig}`) -/

section FigureTwoBranches

/-- Boundary evaluation `jumpFactorMap 2 0 = 0` matching the origin on Figure 2. -/
theorem jumpFactorMap_two_zero : jumpFactorMap 2 0 = 0 := by
  have h0 : gaussEntryTime (Icc (0 : ℝ) (1 / ((2 : ℕ) : ℝ))) 0 = (0 : ℕ∞) := by
    refine gaussEntryTime_eq_nat_iff.mpr
      ⟨⟨le_rfl, by norm_num⟩, fun m hm ↦ absurd hm (by omega)⟩
  rw [jumpFactorMap_def, jumpTransform_of_gaussEntryTime_eq_nat h0, Function.iterate_one,
    gaussMap_zero]

/-- **Explicit Figure 2 branch formula (`b = 2`)**: for every `n : ℕ`, `a ≥ 2`, and `x` with
`(x, 0) ∈ fibRegionDigit n a`, the denominator `F_{n+1} x - F_n` is nonzero and
`jumpFactorMap 2 x = ((a F_n + F_{n-1}) - (a F_{n+1} + F_n) x) / (F_{n+1} x - F_n)`. -/
theorem jumpFactorMap_two_fibRegionDigit {n a : ℕ} (ha : 2 ≤ a) {x : ℝ}
    (hx : (x, (0 : ℝ)) ∈ fibRegionDigit n a) :
    (Nat.fib (n + 1) : ℝ) * x - (Nat.fib n : ℝ) ≠ 0 ∧
      jumpFactorMap 2 x =
        (((a : ℝ) * Nat.fib n + fibPrev n) - ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n) * x) /
          ((Nat.fib (n + 1) : ℝ) * x - (Nat.fib n : ℝ)) := by
  have hW := isJumpWord_fibWord n
  have hW1 : ∀ w ∈ fibWord n, 1 ≤ w := fun w hw ↦ (hW w hw).1
  obtain ⟨hzJ, hdigW, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit (by omega : 1 < 2) hW1 ha hx
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := hzJ.1
  have hd : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ cfDigit x j := by
    intro j hj1 hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rcases lt_or_eq_of_le (show k ≤ n by omega) with hk_lt | hk_eq
    · have hk' : k < (fibWord n).length := by simpa [length_fibWord] using hk_lt
      have hdig_k := hdigW k hk'
      simp only [fibWord_def, List.getElem_replicate] at hdig_k
      omega
    · rw [hk_eq, ← length_fibWord n, hdigA]
      omega
  set Mℤ : Matrix (Fin 2) (Fin 2) ℤ := cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ)) 1 (n + 1)
  set M : Matrix (Fin 2) (Fin 2) ℝ := cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) 1 (n + 1)
  have hMℤ : Mℤ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (Nat.fib n : ℤ)
      | 0, 1 => ((a * Nat.fib n + fibPrev n : ℕ) : ℤ)
      | 1, 0 => (Nat.fib (n + 1) : ℤ)
      | 1, 1 => ((a * Nat.fib (n + 1) + Nat.fib n : ℕ) : ℤ) := by
    have hcb := cfBlockMatrix_eq_wordMatrix (f := cfDigit x) (W := fibWord n) (a := a) hdigW
      (by simpa [length_fibWord] using hdigA)
    simp only [length_fibWord, wordNum_fibWord, wordNum_fibWord_append, wordDen_fibWord,
      wordDen_fibWord_append] at hcb
    dsimp only [Mℤ]
    rw [hcb]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.cast_add, Nat.cast_mul]
  have hM_map : M = Mℤ.map (Int.castRingHom ℝ) := by
    dsimp only [M, Mℤ]
    rw [map_cfBlockMatrix]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
  have hM : M = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (Nat.fib n : ℝ)
      | 0, 1 => (a : ℝ) * Nat.fib n + fibPrev n
      | 1, 0 => (Nat.fib (n + 1) : ℝ)
      | 1, 1 => (a : ℝ) * Nat.fib (n + 1) + Nat.fib n := by
    rw [hM_map, hMℤ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.cast_add, Nat.cast_mul]
  have hdet : M.det = (-1 : ℝ) ^ (n + 1) := det_cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) 1 (n + 1)
  have hdet_ne : M.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (by norm_num)
  have hxm := mobius_cfBlockMatrix_cfDigit_gaussMap hx_ico hd
  have hgm := mobius_inv_cfBlockMatrix_cfDigit hx_ico hd
  set g : ℝ := gaussMap^[n + 1] x
  have hg_nn : 0 ≤ g := (iterate_gaussMap_mem_Ico hx_ico (n + 1)).1
  have hden_pos : 0 < M 1 0 * g + M 1 1 := by
    have hfib_pos : (0 : ℝ) < Nat.fib (n + 1) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hM10 : (0 : ℝ) ≤ M 1 0 := by rw [hM]; exact hfib_pos.le
    have hM11 : (0 : ℝ) < M 1 1 := by rw [hM]; simp only [Matrix.of_apply]; positivity
    nlinarith
  have hx_eq : x = (M 0 0 * g + M 0 1) / (M 1 0 * g + M 1 1) := by
    rw [← mobius_def M g]; exact hxm.symm
  have hden_x : (Nat.fib (n + 1) : ℝ) * x - (Nat.fib n : ℝ) ≠ 0 := by
    have heq : (Nat.fib (n + 1) : ℝ) * x - (Nat.fib n : ℝ) = -(M.det) / (M 1 0 * g + M 1 1) := by
      have hM00 : M 0 0 = (Nat.fib n : ℝ) := by rw [hM]; simp only [Matrix.of_apply]
      have hM10 : M 1 0 = (Nat.fib (n + 1) : ℝ) := by rw [hM]; simp only [Matrix.of_apply]
      rw [hx_eq, Matrix.det_fin_two, eq_div_iff hden_pos.ne', sub_mul, mul_assoc,
        div_mul_cancel₀ _ hden_pos.ne', hM00, hM10]
      ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr hdet_ne) hden_pos.ne'
  refine ⟨hden_x, ?_⟩
  rw [jumpFactorMap_jumpRegionWordDigit (by omega : 1 < 2) hW ha hx, length_fibWord]
  dsimp only
  change g = _
  rw [← hgm, ← mobius_adjugate_eq_inv hdet_ne, mobius_def, Matrix.adjugate_fin_two]
  have hnum : (M 1 1 * x + -(M 0 1)) =
      -((((a : ℝ) * Nat.fib n + fibPrev n) - ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n) * x)) := by
    rw [hM]; simp only [Matrix.of_apply]; ring
  have hden' : (-M 1 0 * x + M 0 0) = -((Nat.fib (n + 1) : ℝ) * x - (Nat.fib n : ℝ)) := by
    rw [hM]; simp only [Matrix.of_apply]; ring
  change (M 1 1 * x + -(M 0 1)) / (-M 1 0 * x + M 0 0) = _
  rw [hnum, hden', neg_div_neg_eq]

end FigureTwoBranches

/-! ### 4. Generalized `J_A` Theorem (`tex:447`) -/

section GeneralizedJumpTransform

/-- Induced Nakada target region `Δ = 𝒢(A × [0, 1])` associated to `A ⊆ [0, 1)`. -/
@[expose] noncomputable def jumpInducedRegion (A : Set ℝ) : Set (ℝ × ℝ) :=
  nakadaMap '' (A ×ˢ Icc (0 : ℝ) 1)

/-- Definitional unfolding of `jumpInducedRegion`. -/
theorem jumpInducedRegion_def (A : Set ℝ) :
    jumpInducedRegion A = nakadaMap '' (A ×ˢ Icc (0 : ℝ) 1) := rfl

/-- Pushforward probability measure `ν_A = π_*(ν̄_Δ)` for `Δ = nakadaMap '' (A ×ˢ Icc 0 1)`. -/
@[expose] noncomputable def jumpInducedMeasure (A : Set ℝ) : Measure ℝ :=
  Measure.map Prod.fst (inducedNakadaMeasure (jumpInducedRegion A))

/-- Definitional unfolding of `jumpInducedMeasure`. -/
theorem jumpInducedMeasure_def (A : Set ℝ) :
    jumpInducedMeasure A = Measure.map Prod.fst (inducedNakadaMeasure (jumpInducedRegion A)) := rfl

/-- Inclusion `jumpInducedRegion A ⊆ nakadaDomain` whenever `A ⊆ Ico 0 1`. -/
theorem jumpInducedRegion_subset_nakadaDomain {A : Set ℝ} (hA : A ⊆ Ico (0 : ℝ) 1) :
    jumpInducedRegion A ⊆ nakadaDomain := by
  rintro _ ⟨z, hz, rfl⟩
  exact mapsTo_nakadaMap_nakadaDomain ⟨hA hz.1, hz.2⟩

private lemma gaussDigit_eq_succ_iff_mem_Ioc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a : ℕ) :
    gaussDigit x = (a + 1 : ℤ) ↔ x ∈ Ioc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)) := by
  rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff, mem_Ioc]
  push_cast
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  constructor
  · rintro ⟨hle, hlt⟩
    refine ⟨(one_div_lt ha2 hx.1).mpr (by rw [one_div]; linarith),
      (le_one_div hx.1 ha1).mpr (by rw [one_div]; exact hle)⟩
  · rintro ⟨hlt, hle⟩
    have h1 := (one_div_lt ha2 hx.1).mp hlt
    have h2 := (le_one_div hx.1 ha1).mp hle
    rw [one_div] at h1 h2
    exact ⟨h2, by linarith⟩

/-- Explicit Borel representation of `jumpInducedRegion A = nakadaMap '' (A ×ˢ Icc 0 1)` for
`A ⊆ Ico 0 1`. -/
theorem jumpInducedRegion_eq {A : Set ℝ} (hA : A ⊆ Ico (0 : ℝ) 1) :
    jumpInducedRegion A =
      {z : ℝ × ℝ | z.1 = 0 ∧ (0 : ℝ) ∈ A ∧ z.2 ∈ Icc (0 : ℝ) 1} ∪
        ⋃ a : ℕ, {z : ℝ × ℝ | z.1 ∈ Ico (0 : ℝ) 1 ∧
          z.2 ∈ Icc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)) ∧ ((a : ℝ) + 1 + z.1)⁻¹ ∈ A} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hxA, hy⟩, heq⟩
    have hx := hA hxA
    rcases eq_or_ne x 0 with rfl | hx0
    · left
      rw [nakadaMap_zero_left] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, hxA, hy⟩
    · right
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
      have hdig_ge : (1 : ℤ) ≤ gaussDigit x := by
        rw [gaussDigit_eq_floor_inv, Int.le_floor]
        exact_mod_cast ((one_lt_inv₀ hx_oo.1).mpr hx_oo.2).le
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ gaussDigit x - 1 by omega)
      have hdig : gaussDigit x = (a + 1 : ℤ) := by omega
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      rw [nakadaMap_of_ne_zero hx0] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hx_eq : ((a : ℝ) + 1 + gaussMap x)⁻¹ = x := by
        have := inv_eq_gaussDigit_add_gaussMap x
        rw [hdig] at this
        push_cast at this
        rw [← this, inv_inv]
      have hv_eq : ((gaussDigit x : ℝ) + y)⁻¹ = ((a : ℝ) + 1 + y)⁻¹ := by
        rw [hdig]; push_cast; ring
      refine mem_iUnion.mpr ⟨a, gaussMap_mem_Ico x, ?_, hx_eq.symm ▸ hxA⟩
      have hden_ge : (a : ℝ) + 1 ≤ (a : ℝ) + 1 + y := by linarith [hy.1]
      have hden_le : (a : ℝ) + 1 + y ≤ (a : ℝ) + 2 := by linarith [hy.2]
      dsimp only [mem_Icc]
      rw [hv_eq, ← one_div]
      exact ⟨one_div_le_one_div_of_le (by linarith) hden_le,
        one_div_le_one_div_of_le ha1 hden_ge⟩
  · rintro (hzero | hiU)
    · obtain ⟨rfl, h0A, hv⟩ := hzero
      exact ⟨(0, v), ⟨h0A, hv⟩, nakadaMap_zero_left v⟩
    · obtain ⟨a, hu, hv, hxA⟩ := mem_iUnion.mp hiU
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      set x : ℝ := ((a : ℝ) + 1 + u)⁻¹
      set y : ℝ := v⁻¹ - ((a : ℝ) + 1)
      have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv.1
      have hx_ne : x ≠ 0 := inv_ne_zero (by linarith [hu.1])
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := by
        have h1 : v⁻¹ ≤ (a : ℝ) + 2 := by
          rw [← one_div]; exact (one_div_le ha2 hv_pos).mp hv.1
        have h2 : (a : ℝ) + 1 ≤ v⁻¹ := by
          rw [← one_div]; exact (le_one_div hv_pos ha1).mp hv.2
        exact ⟨by linarith, by linarith⟩
      refine ⟨(x, y), ⟨hxA, hy_mem⟩, ?_⟩
      rw [nakadaMap_of_ne_zero hx_ne]
      have hgd : gaussDigit x = ((a + 1 : ℕ) : ℤ) := by
        simpa [x, gaussBranch_eq_inv] using gaussDigit_gaussBranch ((a + 1 : ℕ) : ℤ) hu.1 hu.2
      have hgm : gaussMap x = u := by
        simpa [x, gaussBranch_eq_inv] using gaussMap_gaussBranch ((a + 1 : ℕ) : ℤ) hu.1 hu.2
      have hinv : ((gaussDigit x : ℝ) + y)⁻¹ = v := by
        rw [hgd]; push_cast; simp [y]
      exact Prod.ext hgm hinv

/-- Borel measurability of `jumpInducedRegion A` whenever `A ⊆ Ico 0 1` is measurable. -/
theorem measurableSet_jumpInducedRegion {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) : MeasurableSet (jumpInducedRegion A) := by
  rw [jumpInducedRegion_eq hA_sub]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun a ↦ ?_)
  · by_cases h0 : (0 : ℝ) ∈ A
    · have hset : {z : ℝ × ℝ | z.1 = 0 ∧ (0 : ℝ) ∈ A ∧ z.2 ∈ Icc (0 : ℝ) 1} =
          {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [h0]
      rw [hset]; exact (measurableSet_singleton 0).prod measurableSet_Icc
    · have hset : {z : ℝ × ℝ | z.1 = 0 ∧ (0 : ℝ) ∈ A ∧ z.2 ∈ Icc (0 : ℝ) 1} = ∅ := by
        ext z; simp [h0]
      rw [hset]; exact MeasurableSet.empty
  · have h1 : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ico (0 : ℝ) 1} :=
      measurableSet_Ico.preimage measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Icc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1))} :=
      measurableSet_Icc.preimage measurable_snd
    have h3 : MeasurableSet {z : ℝ × ℝ | ((a : ℝ) + 1 + z.1)⁻¹ ∈ A} :=
      hA_meas.preimage ((measurable_const.add measurable_fst).inv)
    exact h1.inter (h2.inter h3)

private lemma nakadaMap_injOn_nakadaIrrDomain {w u : ℝ × ℝ}
    (hw : w ∈ nakadaIrrDomain) (hu : u ∈ nakadaDomain) (heq : nakadaMap u = nakadaMap w) :
    u = w := by
  have hw_img := nakadaMap_mem_nakadaIrrDomain hw
  have hw1_ne : w.1 ≠ 0 := hw.1.1.ne'
  have hu1_ne : u.1 ≠ 0 := fun h0 ↦ by
    have h := congrArg Prod.fst heq
    rw [show u = (0, u.2) from Prod.ext h0 rfl, nakadaMap_zero_left] at h
    exact hw_img.1.1.ne h
  have h1 : gaussMap u.1 = gaussMap w.1 := by
    have := congrArg Prod.fst heq; simpa [nakadaMap_fst] using this
  have h2 : ((gaussDigit u.1 : ℝ) + u.2)⁻¹ = ((gaussDigit w.1 : ℝ) + w.2)⁻¹ := by
    have := congrArg Prod.snd heq
    rw [show u = (u.1, u.2) from rfl, show w = (w.1, w.2) from rfl,
      nakadaMap_of_ne_zero hu1_ne, nakadaMap_of_ne_zero hw1_ne] at this
    exact this
  have hu1_oo : u.1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1.1 (Ne.symm hu1_ne), hu.1.2⟩
  have hdu : (1 : ℤ) ≤ gaussDigit u.1 := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]
    exact_mod_cast ((one_lt_inv₀ hu1_oo.1).mpr hu1_oo.2).le
  have hdw : (1 : ℤ) ≤ gaussDigit w.1 := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]
    exact_mod_cast ((one_lt_inv₀ hw.1.1).mpr hw.1.2).le
  have hsum_eq : (gaussDigit u.1 : ℝ) + u.2 = (gaussDigit w.1 : ℝ) + w.2 := by
    exact inv_inj.mp h2
  have hu2_lt : u.2 < 1 := by
    refine lt_of_le_of_ne hu.2.2 fun h1_eq ↦ ?_
    rw [h1_eq] at hsum_eq
    have hw2_rat : w.2 = ((gaussDigit u.1 + 1 - gaussDigit w.1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact hw.2.2.2.ne_int _ hw2_rat
  have hdig_eq : gaussDigit u.1 = gaussDigit w.1 := by
    have hfu : ⌊(gaussDigit u.1 : ℝ) + u.2⌋ = gaussDigit u.1 :=
      Int.floor_eq_iff.mpr ⟨by linarith [hu.2.1], by linarith⟩
    have hfw : ⌊(gaussDigit w.1 : ℝ) + w.2⌋ = gaussDigit w.1 :=
      Int.floor_eq_iff.mpr ⟨by linarith [hw.2.1.1], by linarith [hw.2.1.2]⟩
    rw [← hfu, hsum_eq, hfw]
  have hu2_eq : u.2 = w.2 := by rw [hdig_eq] at hsum_eq; linarith
  have hu1_eq : u.1 = w.1 := by
    have hinv_u := inv_eq_gaussDigit_add_gaussMap u.1
    have hinv_w := inv_eq_gaussDigit_add_gaussMap w.1
    rw [hdig_eq, h1, ← hinv_w] at hinv_u
    exact inv_inj.mp hinv_u
  exact Prod.ext hu1_eq hu2_eq

private lemma mem_preimage_jumpInducedRegion_iff_of_irr {A : Set ℝ} (hA : A ⊆ Ico (0 : ℝ) 1)
    {w : ℝ × ℝ} (hw : w ∈ nakadaIrrDomain) :
    nakadaMap w ∈ jumpInducedRegion A ↔ w.1 ∈ A := by
  constructor
  · rintro ⟨u, hu, heq⟩
    have heq' := nakadaMap_injOn_nakadaIrrDomain hw ⟨hA hu.1, hu.2⟩ heq
    exact heq' ▸ hu.1
  · intro hwA
    exact ⟨w, ⟨hwA, Ioo_subset_Icc_self hw.2.1⟩, rfl⟩

/-- `nakadaMeasure (jumpInducedRegion A) = gaussMeasure A` for measurable `A ⊆ Ico 0 1`. -/
theorem nakadaMeasure_jumpInducedRegion {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) :
    nakadaMeasure (jumpInducedRegion A) = gaussMeasure A := by
  have hΔ_meas := measurableSet_jumpInducedRegion hA_sub hA_meas
  rw [← nakadaMeasure_preimage_nakadaMap hΔ_meas,
    ← measurePreserving_fst_nakadaMeasure.measure_preimage hA_meas.nullMeasurableSet]
  refine measure_congr (eventuallyEqSet_iff.mpr ?_)
  rw [ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) nakadaMeasure_nakadaIrrDomain_compl
  intro hmem
  exact hz (mem_preimage_jumpInducedRegion_iff_of_irr hA_sub hmem)

/-- Positive Gauss measure of any `A ⊆ Ico 0 1` whose Gauss image covers `Ico 0 1` `ν_G`-a.e. -/
theorem gaussMeasure_pos_of_ae_surj_gaussMap {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_surj : gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) = 0) :
    0 < gaussMeasure A := by
  by_contra hle
  have hA0 : gaussMeasure A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hvol_A : volume.restrict (Ico (0 : ℝ) 1) A = 0 :=
    volume_Ico_absolutelyContinuous_gaussMeasure hA0
  have himg_sub : gaussMap '' A ⊆ {(0 : ℝ)} ∪ ⋃ a : ℕ,
      (fun x : ℝ ↦ x⁻¹ - ((a : ℝ) + 1)) '' (A ∩ Ioc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1))) := by
    rintro y ⟨x, hxA, rfl⟩
    have hx := hA_sub hxA
    rcases eq_or_ne x 0 with rfl | hx0
    · left; simp
    · right
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
      have hdig_ge : (1 : ℤ) ≤ gaussDigit x := by
        rw [gaussDigit_eq_floor_inv, Int.le_floor]
        exact_mod_cast ((one_lt_inv₀ hx_oo.1).mpr hx_oo.2).le
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ gaussDigit x - 1 by omega)
      have hdig : gaussDigit x = (a + 1 : ℤ) := by omega
      have hmem_Ioc := (gaussDigit_eq_succ_iff_mem_Ioc hx_oo a).mp hdig
      refine mem_iUnion.mpr ⟨a, x, ⟨hxA, hmem_Ioc⟩, ?_⟩
      rw [gaussMap_eq_fract_inv, Int.fract, ← gaussDigit_eq_floor_inv, hdig]
      push_cast; ring
  have hvol_piece : ∀ a : ℕ, volume ((fun x : ℝ ↦ x⁻¹ - ((a : ℝ) + 1)) ''
      (A ∩ Ioc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)))) = 0 := fun a ↦ by
    set s := A ∩ Ioc (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1))
    have hs0 : volume s = 0 := by
      have hs_sub' : s ⊆ A ∩ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hA_sub hx.1⟩
      have hle_vol : volume s ≤ volume (A ∩ Ico (0 : ℝ) 1) := measure_mono hs_sub'
      rwa [← Measure.restrict_apply' measurableSet_Ico, hvol_A, nonpos_iff_eq_zero] at hle_vol
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hs0
    intro x hx
    have hx_ne : x ≠ 0 := (lt_trans (by positivity) hx.2.1).ne'
    exact ((differentiableAt_id.inv hx_ne).sub (differentiableAt_const _)).differentiableWithinAt
  have hvol_img : volume (gaussMap '' A) = 0 := by
    refine measure_mono_null himg_sub ?_
    exact measure_union_null (by simp) (measure_iUnion_null hvol_piece)
  have hgauss_img : gaussMeasure (gaussMap '' A) = 0 := by
    refine gaussMeasure_absolutelyContinuous_volume_Ico ?_
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol_img.le)
  have hIco_one : gaussMeasure (Ico (0 : ℝ) 1) = 1 := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Ico (0 : ℝ) 1 ∪ {1} := fun x hx ↦
      hx.2.lt_or_eq.imp (fun hlt ↦ ⟨hx.1, hlt⟩) fun heq ↦ heq
    have hcc : gaussMeasure (Icc (0 : ℝ) 1) = 1 := by
      have htot := measure_compl (μ := gaussMeasure)
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (measure_ne_top gaussMeasure _)
      rw [gaussMeasure_compl_Icc, measure_univ] at htot
      exact prob_le_one.antisymm (tsub_eq_zero_iff_le.mp htot.symm)
    have hle1 : 1 ≤ gaussMeasure (Ico (0 : ℝ) 1) + gaussMeasure {1} := by
      rw [← hcc]
      exact (measure_mono hsub).trans (measure_union_le _ _)
    rw [gaussMeasure_singleton, add_zero] at hle1
    exact hle1.antisymm' prob_le_one
  have hcover : Ico (0 : ℝ) 1 ⊆ gaussMap '' A ∪ (Ico (0 : ℝ) 1 \ gaussMap '' A) := by
    intro x hx; by_cases h : x ∈ gaussMap '' A <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have hle0 : gaussMeasure (Ico (0 : ℝ) 1) ≤ 0 := by
    calc
      gaussMeasure (Ico (0 : ℝ) 1)
          ≤ gaussMeasure (gaussMap '' A ∪ (Ico (0 : ℝ) 1 \ gaussMap '' A)) := measure_mono hcover
      _ ≤ gaussMeasure (gaussMap '' A) + gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) :=
        measure_union_le _ _
      _ = 0 := by rw [hgauss_img, hA_surj, zero_add]
  rw [hIco_one] at hle0
  exact one_ne_zero (le_antisymm hle0 zero_le)

/-- Positivity `0 < nakadaMeasure (jumpInducedRegion A)` under the Section 3.1 surjectivity
hypothesis. -/
theorem nakadaMeasure_jumpInducedRegion_pos {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) (hA_surj : gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) = 0) :
    0 < nakadaMeasure (jumpInducedRegion A) := by
  rw [nakadaMeasure_jumpInducedRegion hA_sub hA_meas]
  exact gaussMeasure_pos_of_ae_surj_gaussMap hA_sub hA_surj

/-- On `nakadaIrrDomain`, `hittingTime (jumpInducedRegion A) z = gaussEntryTime A z.1 + 1`. -/
theorem hittingTime_jumpInducedRegion_eq_gaussEntryTime_add_one {A : Set ℝ}
    (hA_sub : A ⊆ Ico (0 : ℝ) 1) {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    hittingTime (jumpInducedRegion A) z = gaussEntryTime A z.1 + 1 := by
  have hirr : ∀ k : ℕ, nakadaMap^[k] z ∈ nakadaIrrDomain := fun k ↦ by
    induction k with
    | zero => exact hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact nakadaMap_mem_nakadaIrrDomain ih
  have hmem_iff : ∀ k : ℕ,
      nakadaMap^[k + 1] z ∈ jumpInducedRegion A ↔ gaussMap^[k] z.1 ∈ A := fun k ↦ by
    rw [Function.iterate_succ_apply', mem_preimage_jumpInducedRegion_iff_of_irr hA_sub (hirr k),
      iterate_nakadaMap_fst]
  by_cases htop : gaussEntryTime A z.1 = ⊤
  · rw [htop, top_add]
    refine hittingTime_eq_top_iff.mpr fun n hn hmem ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact gaussEntryTime_eq_top_iff.mp htop k ((hmem_iff k).mp hmem)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn, ← Nat.cast_one, ← Nat.cast_add]
    obtain ⟨hmem, hmin⟩ := gaussEntryTime_eq_nat_iff.mp hn.symm
    refine hittingTime_eq_nat_iff.mpr ⟨by omega, (hmem_iff n).mpr hmem, fun m hm1 hmlt hmem' ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact hmin k (by omega) ((hmem_iff k).mp hmem')

/-- Pointwise factor identity `J_A(π(z)) = π(𝒢_Δ(z))` on `nakadaIrrDomain` for
`Δ = nakadaMap '' (A ×ˢ Icc 0 1)`. -/
theorem inducedNakadaMap_fst_jumpInducedRegion_eq {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    (inducedNakadaMap (jumpInducedRegion A) z).1 = jumpTransform A z.1 := by
  by_cases htop : gaussEntryTime A z.1 = ⊤
  · have hht : hittingTime (jumpInducedRegion A) z = ⊤ := by
      rw [hittingTime_jumpInducedRegion_eq_gaussEntryTime_add_one hA_sub hz, htop, top_add]
    rw [inducedNakadaMap_of_hittingTime_eq_top hht, jumpTransform_of_gaussEntryTime_eq_top htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hht : hittingTime (jumpInducedRegion A) z = ((n + 1 : ℕ) : ℕ∞) := by
      rw [hittingTime_jumpInducedRegion_eq_gaussEntryTime_add_one hA_sub hz, ← hn]; norm_cast
    rw [inducedNakadaMap_of_hittingTime_eq_nat hht, iterate_nakadaMap_fst,
      jumpTransform_of_gaussEntryTime_eq_nat hn.symm]

/-- Almost-everywhere semiconjugacy `π ∘ 𝒢_Δ = J_A ∘ π` under `inducedNakadaMeasure Δ` for
`Δ = nakadaMap '' (A ×ˢ Icc 0 1)`. -/
theorem ae_semiconj_jumpTransform {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) :
    (fun z ↦ (inducedNakadaMap (jumpInducedRegion A) z).1) =ᵐ[
        inducedNakadaMeasure (jumpInducedRegion A)]
      fun z ↦ jumpTransform A z.1 := by
  have hcompl : inducedNakadaMeasure (jumpInducedRegion A) nakadaIrrDomainᶜ = 0 := by
    rw [inducedNakadaMeasure_apply (measurableSet_jumpInducedRegion hA_sub hA_meas)]
    have hle : nakadaMeasure (jumpInducedRegion A ∩ nakadaIrrDomainᶜ) ≤
        nakadaMeasure nakadaIrrDomainᶜ := measure_mono inter_subset_right
    rw [nakadaMeasure_nakadaIrrDomain_compl, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hcompl
  intro hmem
  exact hz (inducedNakadaMap_fst_jumpInducedRegion_eq hA_sub hmem)

/-- `jumpInducedMeasure A = π_*(ν̄_Δ)` is a probability measure whenever
`0 < nakadaMeasure (jumpInducedRegion A)`. -/
theorem isProbabilityMeasure_jumpInducedMeasure {A : Set ℝ}
    (hpos : 0 < nakadaMeasure (jumpInducedRegion A)) :
    IsProbabilityMeasure (jumpInducedMeasure A) := by
  have : IsProbabilityMeasure (inducedNakadaMeasure (jumpInducedRegion A)) :=
    isProbabilityMeasure_inducedNakadaMeasure hpos.ne'
  rw [jumpInducedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- `jumpInducedMeasure A` is absolutely continuous with respect to Lebesgue measure on
`[0, 1)`. -/
theorem jumpInducedMeasure_absolutelyContinuous (A : Set ℝ) :
    jumpInducedMeasure A ≪ volume.restrict (Ico (0 : ℝ) 1) := by
  rw [jumpInducedMeasure_def, inducedNakadaMeasure_def]
  have hcond : ProbabilityTheory.cond nakadaMeasure (jumpInducedRegion A) ≪ nakadaMeasure :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hmap : Measure.map Prod.fst (ProbabilityTheory.cond nakadaMeasure (jumpInducedRegion A)) ≪
      Measure.map Prod.fst nakadaMeasure := hcond.map measurable_fst
  rw [measurePreserving_fst_nakadaMeasure.map_eq] at hmap
  exact hmap.trans gaussMeasure_absolutelyContinuous_volume_Ico

/-- `jumpTransform A` preserves `jumpInducedMeasure A`. -/
theorem measurePreserving_jumpTransform {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) :
    MeasurePreserving (jumpTransform A) (jumpInducedMeasure A) (jumpInducedMeasure A) := by
  have hΔ_meas := measurableSet_jumpInducedRegion hA_sub hA_meas
  have hmp_fst : MeasurePreserving Prod.fst
      (inducedNakadaMeasure (jumpInducedRegion A)) (jumpInducedMeasure A) :=
    ⟨measurable_fst, rfl⟩
  exact measurePreserving_of_ae_semiconj hmp_fst
    (measurePreserving_inducedNakadaMap hΔ_meas)
    (measurable_jumpTransform hA_meas) (ae_semiconj_jumpTransform hA_sub hA_meas)

/-- `jumpTransform A` is ergodic with respect to `jumpInducedMeasure A`. -/
theorem ergodic_jumpTransform {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) :
    Ergodic (jumpTransform A) (jumpInducedMeasure A) := by
  have hΔ_meas := measurableSet_jumpInducedRegion hA_sub hA_meas
  have hmp_fst : MeasurePreserving Prod.fst
      (inducedNakadaMeasure (jumpInducedRegion A)) (jumpInducedMeasure A) :=
    ⟨measurable_fst, rfl⟩
  exact ergodic_of_ae_semiconj hmp_fst
    (ergodic_inducedNakadaMap hΔ_meas)
    (measurable_jumpTransform hA_meas) (ae_semiconj_jumpTransform hA_sub hA_meas)

/-- **Generalized `J_A` Theorem (Section 3.1 Remark)**: for any measurable `A ⊆ [0, 1)` with
`gaussMeasure ([0, 1) \ gaussMap '' A) = 0`, setting `Δ = nakadaMap '' (A ×ˢ [0, 1])` yields a
positive-measure Borel induced region on which `J_A ∘ π = π ∘ 𝒢_Δ` on `nakadaIrrDomain` and
`ν̄_Δ`-a.e., and `ν_A := π_*(ν̄_Δ)` is an ergodic, absolutely continuous invariant probability
measure for `jumpTransform A`. -/
theorem jumpTransform_ergodic_acip {A : Set ℝ} (hA_sub : A ⊆ Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) (hA_surj : gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) = 0) :
    MeasurableSet (jumpInducedRegion A) ∧
      0 < nakadaMeasure (jumpInducedRegion A) ∧
      (∀ z ∈ nakadaIrrDomain,
        (inducedNakadaMap (jumpInducedRegion A) z).1 = jumpTransform A z.1) ∧
      ((fun z ↦ (inducedNakadaMap (jumpInducedRegion A) z).1) =ᵐ[
          inducedNakadaMeasure (jumpInducedRegion A)]
        fun z ↦ jumpTransform A z.1) ∧
      IsProbabilityMeasure (jumpInducedMeasure A) ∧
      jumpInducedMeasure A ≪ volume.restrict (Ico (0 : ℝ) 1) ∧
      MeasurePreserving (jumpTransform A) (jumpInducedMeasure A) (jumpInducedMeasure A) ∧
      Ergodic (jumpTransform A) (jumpInducedMeasure A) :=
  ⟨measurableSet_jumpInducedRegion hA_sub hA_meas,
    nakadaMeasure_jumpInducedRegion_pos hA_sub hA_meas hA_surj,
    fun _ hz ↦ inducedNakadaMap_fst_jumpInducedRegion_eq hA_sub hz,
    ae_semiconj_jumpTransform hA_sub hA_meas,
    isProbabilityMeasure_jumpInducedMeasure
      (nakadaMeasure_jumpInducedRegion_pos hA_sub hA_meas hA_surj),
    jumpInducedMeasure_absolutelyContinuous A,
    measurePreserving_jumpTransform hA_sub hA_meas,
    ergodic_jumpTransform hA_sub hA_meas⟩

end GeneralizedJumpTransform

/-! ### 5. Domain-Authentic Non-Vacuity Witness -/

section Witnesses

/-- **Joint non-vacuity and sharpness witness on `A = [0, 1 / 2]`**: verifies all hypotheses
and conclusions of `jumpTransform_ergodic_acip` jointly on a proper positive-measure subset of
`[0, 1)` (`nakadaMeasure (jumpInducedRegion A) = log (3 / 2) / log 2`), identifies
`jumpTransform A = jumpFactorMap 2`, and checks explicit evaluations at `2 / 5` and `2 / 3`. -/
theorem jumpTransform_half_interval_witness :
    let A : Set ℝ := Icc (0 : ℝ) (1 / 2)
    A ⊆ Ico (0 : ℝ) 1 ∧ MeasurableSet A ∧
      gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) = 0 ∧
      nakadaMeasure (jumpInducedRegion A) = ENNReal.ofReal (Real.log (3 / 2) / Real.log 2) ∧
      0 < nakadaMeasure (jumpInducedRegion A) ∧
      nakadaMeasure (jumpInducedRegion A) < 1 ∧
      jumpTransform A = jumpFactorMap 2 ∧
      IsProbabilityMeasure (jumpInducedMeasure A) ∧
      jumpInducedMeasure A ≪ volume.restrict (Ico (0 : ℝ) 1) ∧
      MeasurePreserving (jumpTransform A) (jumpInducedMeasure A) (jumpInducedMeasure A) ∧
      Ergodic (jumpTransform A) (jumpInducedMeasure A) ∧
      jumpFactorMap 2 (2 / 5 : ℝ) = 1 / 2 ∧
      jumpFactorMap 2 (2 / 3 : ℝ) = 0 := by
  set A : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hA_sub : A ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have himg : Ico (0 : ℝ) 1 ⊆ gaussMap '' A := fun y hy ↦ by
    refine ⟨((2 : ℝ) + y)⁻¹, ⟨inv_nonneg.mpr (by linarith [hy.1]), ?_⟩, ?_⟩
    · rw [← one_div, one_div_le (by linarith [hy.1]) (by norm_num)]
      linarith [hy.1]
    · simpa [gaussBranch_eq_inv] using gaussMap_gaussBranch (2 : ℤ) hy.1 hy.2
  have hA_surj : gaussMeasure (Ico (0 : ℝ) 1 \ gaussMap '' A) = 0 := by
    rw [Set.sdiff_eq_empty.mpr himg, measure_empty]
  have hmeas_eq :
      nakadaMeasure (jumpInducedRegion A) = ENNReal.ofReal (Real.log (3 / 2) / Real.log 2) := by
    rw [nakadaMeasure_jumpInducedRegion hA_sub hA_meas,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      gaussMeasure_real_Icc_zero ⟨by norm_num, by norm_num⟩, gaussCDF_eq]
    norm_num
  have hlt1 : nakadaMeasure (jumpInducedRegion A) < 1 := by
    rw [hmeas_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfrac : Real.log (3 / 2 : ℝ) / Real.log 2 < 1 :=
      (div_lt_one hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    exact ENNReal.ofReal_lt_one.mpr hfrac
  obtain ⟨_, hpos, _, _, hprob, hac, hmp, herg⟩ :=
    jumpTransform_ergodic_acip hA_sub hA_meas hA_surj
  have h25 : jumpFactorMap 2 (2 / 5 : ℝ) = 1 / 2 := by
    have h0 : gaussEntryTime (Icc (0 : ℝ) (1 / ((2 : ℕ) : ℝ))) (2 / 5 : ℝ) = (0 : ℕ∞) := by
      refine gaussEntryTime_eq_nat_iff.mpr
        ⟨⟨by norm_num, by norm_num⟩, fun m hm ↦ absurd hm (by omega)⟩
    rw [jumpFactorMap_def, jumpTransform_of_gaussEntryTime_eq_nat h0, Function.iterate_one,
      gaussMap_eq_fract_inv (2 / 5 : ℝ)]
    norm_num [Int.fract]
  have h23 : jumpFactorMap 2 (2 / 3 : ℝ) = 0 := by
    have h1 : gaussEntryTime (Icc (0 : ℝ) (1 / ((2 : ℕ) : ℝ))) (2 / 3 : ℝ) = (1 : ℕ∞) := by
      refine gaussEntryTime_eq_nat_iff.mpr ⟨?_, fun m hm ↦ ?_⟩
      · rw [Function.iterate_one, gaussMap_eq_fract_inv (2 / 3 : ℝ)]
        have hfr : Int.fract (2 / 3 : ℝ)⁻¹ = 1 / 2 := by
          rw [Int.fract, show (⌊(2 / 3 : ℝ)⁻¹⌋ : ℤ) = 1 from
            Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
          norm_num
        rw [hfr]
        exact ⟨by norm_num, by norm_num⟩
      · obtain rfl : m = 0 := by omega
        rintro ⟨_, hle⟩; norm_num at hle
    rw [jumpFactorMap_def, jumpTransform_of_gaussEntryTime_eq_nat h1,
      show (1 + 1 : ℕ) = 2 by rfl, Function.iterate_succ_apply', Function.iterate_one,
      gaussMap_eq_fract_inv (2 / 3 : ℝ)]
    have hg23 : Int.fract (2 / 3 : ℝ)⁻¹ = 1 / 2 := by
      rw [Int.fract, show (⌊(2 / 3 : ℝ)⁻¹⌋ : ℤ) = 1 from
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
      norm_num
    rw [hg23, gaussMap_eq_fract_inv (1 / 2 : ℝ)]
    norm_num
  exact ⟨hA_sub, hA_meas, hA_surj, hmeas_eq, hpos, hlt1, rfl, hprob, hac, hmp, herg, h25, h23⟩

end Witnesses

end Papers.arxiv_2508_19743
