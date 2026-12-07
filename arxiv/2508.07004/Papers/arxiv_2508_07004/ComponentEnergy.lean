module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Copy
public import Papers.arxiv_2508_07004.EnergyProperties

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strong-Component Energy Bounds, Subadditivity Criteria, and Strict Subadditivity Example

Strong-component energy theory from Section 3 of *On the Spectrum and Energy of Digraphs with
Self-Loops* (`arXiv:2508.07004v2`) inside `namespace Papers.«arxiv-2508.07004»`: strong-component
subdigraphs, Rada's loopless additivity, the `2σ` deviation bound, `Fin k`-indexed and
partition-free `D.SCC` subadditivity criteria, and the strict subadditivity example
`exampleK2Plus.sum exampleC3TwoLoops`
($\overleftrightarrow{K_2^+} \cup (\overrightarrow{C_3})_{S'}$).

## Main declarations

- `Papers.«arxiv-2508.07004».sccSubdigraph`, `Papers.«arxiv-2508.07004».sccGlobalPosCount`,
  `Papers.«arxiv-2508.07004».sccLocalPosCount`,
  `Papers.«arxiv-2508.07004».energy_eq_sum_scc_shifted`,
  `Papers.«arxiv-2508.07004».energy_eq_sum_scc_of_isLoopless`,
  `Papers.«arxiv-2508.07004».abs_energy_sub_sum_scc_le`
- `Papers.«arxiv-2508.07004».energy_le_sum_scc_of_weighted_globalPosCount_le`,
  `Papers.«arxiv-2508.07004».energy_lt_sum_scc_of_weighted_globalPosCount_lt`,
  `Papers.«arxiv-2508.07004».weighted_localPosCount_le_of_energy_le_sum_scc`,
  `Papers.«arxiv-2508.07004».weighted_localPosCount_lt_of_energy_lt_sum_scc`,
  `Papers.«arxiv-2508.07004».weighted_localPosCount_sub_le_weighted_globalPosCount_sub`
- `Papers.«arxiv-2508.07004».exampleK2Plus`, `Papers.«arxiv-2508.07004».exampleC3TwoLoops`,
  `Papers.«arxiv-2508.07004».energy_exampleK2Plus`,
  `Papers.«arxiv-2508.07004».energy_exampleK2Plus_sum_exampleC3TwoLoops_lt`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  - `\eqref{energy_eq}`, `\eqref{sum_energy_components_eq}`, loopless additivity (lines 519–536).
  - Strict subadditivity example and Figure 1 (lines 539–609).
  - Component deviation bound `|E(D_S) - ∑ E(D_i)| ≤ 2σ` (lines 612–652).
  - `\label{suffcond1}`, density remark, necessary condition, comparison remark (lines 656–760).

-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial Relation
open scoped Matrix

/-! ### 1. Strong-Component Subdigraphs, Shifted Energy Sum, and Deviation Bound -/

section ComponentDecomposition

variable {V : Type*}

/-- The induced subdigraph $D_C$ of `D` on the vertex set of a strong component `C : D.SCC`. -/
noncomputable def sccSubdigraph [Fintype V] (D : Digraph V) (C : D.SCC) :
    Digraph (C.finset : Set V) := D.induce (C.finset : Set V)
theorem sccSubdigraph_def [Fintype V] (D : Digraph V) (C : D.SCC) :
    sccSubdigraph D C = D.induce (C.finset : Set V) := by rfl

/-- The global self-loop density $\sigma / n$ of `D`. -/
noncomputable def loopDensity [Fintype V] (D : Digraph V) : ℝ :=
  (D.loopCount : ℝ) / (Fintype.card V : ℝ)
theorem loopDensity_def [Fintype V] (D : Digraph V) :
    loopDensity D = (D.loopCount : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- The local self-loop density $\sigma_C / n_C$ of a strong component `C : D.SCC`. -/
noncomputable def sccLoopDensity [Fintype V] (D : Digraph V) (C : D.SCC) : ℝ :=
  ((sccSubdigraph D C).loopCount : ℝ) / (C.finset.card : ℝ)
theorem sccLoopDensity_def [Fintype V] (D : Digraph V) (C : D.SCC) :
    sccLoopDensity D C = ((sccSubdigraph D C).loopCount : ℝ) / (C.finset.card : ℝ) := by rfl

/-- The count $|A_C|$ of eigenvalues of `sccSubdigraph D C` with real part `> σ / n`. -/
noncomputable def sccGlobalPosCount [Fintype V] (D : Digraph V) (C : D.SCC) : ℕ :=
  ((eigenvaluesC (sccSubdigraph D C)).filter fun z ↦
    (D.loopCount : ℝ) / (Fintype.card V : ℝ) < z.re).card
theorem sccGlobalPosCount_def [Fintype V] (D : Digraph V) (C : D.SCC) :
    sccGlobalPosCount D C = ((eigenvaluesC (sccSubdigraph D C)).filter fun z ↦
      (D.loopCount : ℝ) / (Fintype.card V : ℝ) < z.re).card := by rfl

/-- The count $|B_C|$ of eigenvalues of `sccSubdigraph D C` with real part `> σ_C / n_C`. -/
noncomputable def sccLocalPosCount [Fintype V] (D : Digraph V) (C : D.SCC) : ℕ :=
  ((eigenvaluesC (sccSubdigraph D C)).filter fun z ↦
    ((sccSubdigraph D C).loopCount : ℝ) / (C.finset.card : ℝ) < z.re).card
theorem sccLocalPosCount_def [Fintype V] (D : Digraph V) (C : D.SCC) :
    sccLocalPosCount D C = ((eigenvaluesC (sccSubdigraph D C)).filter fun z ↦
      ((sccSubdigraph D C).loopCount : ℝ) / (C.finset.card : ℝ) < z.re).card := by rfl

/-- Strong components of `D` whose local loop density strictly exceeds $\sigma / n$. -/
noncomputable def sccUpperSet [Fintype V] (D : Digraph V) [Fintype D.SCC] : Finset D.SCC := by
  classical exact Finset.univ.filter fun C ↦ loopDensity D < sccLoopDensity D C
@[simp, grind =] theorem mem_sccUpperSet_iff [Fintype V] (D : Digraph V) [Fintype D.SCC]
    {C : D.SCC} : C ∈ sccUpperSet D ↔ loopDensity D < sccLoopDensity D C := by
  classical simp [sccUpperSet]

/-- Strong components of `D` whose local loop density is at most $\sigma / n$. -/
noncomputable def sccLowerSet [Fintype V] (D : Digraph V) [Fintype D.SCC] : Finset D.SCC := by
  classical exact Finset.univ.filter fun C ↦ sccLoopDensity D C ≤ loopDensity D
@[simp, grind =] theorem mem_sccLowerSet_iff [Fintype V] (D : Digraph V) [Fintype D.SCC]
    {C : D.SCC} : C ∈ sccLowerSet D ↔ sccLoopDensity D C ≤ loopDensity D := by
  classical simp [sccLowerSet]

private lemma card_coe_finset {U : Type*} (s : Finset U) [Fintype (s : Set U)] :
    Fintype.card (s : Set U) = s.card :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans (Fintype.card_coe s)
private lemma sum_map_finset_sum {ι α : Type*} (s : Finset ι) (M : ι → Multiset α) (f : α → ℝ) :
    (((∑ i ∈ s, M i).map f)).sum = ∑ i ∈ s, ((M i).map f).sum := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
private lemma sum_map_le_sum_map {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hfg a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
private lemma abs_sum_map_sub_le {α : Type*} (s : Multiset α) (f g : α → ℝ) {B : ℝ}
    (hB : ∀ x ∈ s, |f x - g x| ≤ B) : |(s.map f).sum - (s.map g).sum| ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha := hB a (Multiset.mem_cons_self a t)
    have ht := ih fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx)
    have htri : |(f a + (t.map f).sum) - (g a + (t.map g).sum)| ≤
        |f a - g a| + |(t.map f).sum - (t.map g).sum| := by
      simpa [add_sub_add_comm] using abs_add_le (f a - g a) ((t.map f).sum - (t.map g).sum)
    linarith

/-- Strong-component expansion of `energy D` using the global loop-density shift $\sigma / n$. -/
theorem energy_eq_sum_scc_shifted [Fintype V] (D : Digraph V) [Fintype D.SCC] :
    energy D = ∑ C : D.SCC, ((eigenvaluesC (sccSubdigraph D C)).map fun z ↦
      |z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)|).sum := by
  rw [energy_def, eigenvaluesC_eq_sum_scc D, sum_map_finset_sum]; rfl

/-- Energy formula for an individual strong component subdigraph `sccSubdigraph D C`. -/
theorem energy_sccSubdigraph [Fintype V] (D : Digraph V) (C : D.SCC) :
    energy (sccSubdigraph D C) = ((eigenvaluesC (sccSubdigraph D C)).map fun z ↦
      |z.re - ((sccSubdigraph D C).loopCount : ℝ) / (C.finset.card : ℝ)|).sum := by
  rw [energy_def, card_coe_finset]

/-- For a loopless digraph, the energy equals the sum of the energies of its strong components. -/
theorem energy_eq_sum_scc_of_isLoopless [Fintype V] (D : Digraph V) [Fintype D.SCC]
    (h : D.IsLoopless) :
    energy D = ∑ C : D.SCC, energy (D.induce (C.finset : Set V)) := by
  have h0 : D.loopCount = 0 := (loopCount_eq_zero_iff_isLoopless D).mpr h
  rw [energy_eq_sum_scc_shifted D]; refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hC0 : (D.induce (C.finset : Set V)).loopCount = 0 :=
    (loopCount_eq_zero_iff_isLoopless _).mpr fun u hu ↦ h u.1 (Digraph.induce_adj.mp hu)
  rw [← sccSubdigraph_def, energy_sccSubdigraph, h0, sccSubdigraph_def, hC0]; simp

/-- The absolute difference between `energy D` and the sum of the energies of the strong
components of `D` is at most `2 * D.loopCount`. -/
theorem abs_energy_sub_sum_scc_le [Fintype V] (D : Digraph V) [Fintype D.SCC] :
    |energy D - ∑ C : D.SCC, energy (D.induce (C.finset : Set V))| ≤
      2 * (D.loopCount : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have _ : IsEmpty D.SCC := ⟨fun C ↦ let ⟨v, _⟩ := C.carrier_nonempty; isEmptyElim v⟩
    have he : eigenvaluesC D = 0 :=
      Multiset.card_eq_zero.mp (by simp [card_eigenvaluesC, Fintype.card_eq_zero])
    have hσ : D.loopCount = 0 := by
      have hle := Digraph.loopCount_le_card D; rw [Fintype.card_eq_zero] at hle; omega
    simp [energy_def, he, hσ]
  · let c := loopDensity D
    have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcardR : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_nc : (∑ C : D.SCC, (C.finset.card : ℝ) * c) = (D.loopCount : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Digraph.SCC.sum_card_finset]
      exact mul_div_cancel₀ _ hcardR
    have hsum_σC : (∑ C : D.SCC, ((sccSubdigraph D C).loopCount : ℝ)) =
        (D.loopCount : ℝ) := by rw [loopCount_eq_sum_scc D, Nat.cast_sum]; rfl
    let g (C : D.SCC) : ℝ := ((eigenvaluesC (sccSubdigraph D C)).map fun z ↦ |z.re - c|).sum
    have hbound_C (C : D.SCC) : |g C - energy (sccSubdigraph D C)| ≤
        (C.finset.card : ℝ) * c + ((sccSubdigraph D C).loopCount : ℝ) := by
      let cC := sccLoopDensity D C
      have hcC_nn : 0 ≤ cC := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnC : (C.finset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.card_finset_pos.ne'
      have hle := abs_sum_map_sub_le (eigenvaluesC (sccSubdigraph D C))
        (fun z : ℂ ↦ |z.re - c|) (fun z : ℂ ↦ |z.re - cC|) (B := c + cC) fun z _ ↦ by
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
          rw [sub_sub_sub_cancel_left, abs_le]; constructor <;> linarith
      rw [card_eigenvaluesC, card_coe_finset] at hle
      dsimp [g]; rw [energy_sccSubdigraph, ← sccLoopDensity_def]
      have hncC : (C.finset.card : ℝ) * cC = ((sccSubdigraph D C).loopCount : ℝ) :=
        mul_div_cancel₀ _ hnC
      linarith
    rw [energy_eq_sum_scc_shifted D]
    change |(∑ C : D.SCC, g C) - ∑ C : D.SCC, energy (sccSubdigraph D C)| ≤
      2 * (D.loopCount : ℝ)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun C _ ↦ hbound_C C).trans
      (by rw [Finset.sum_add_distrib, hsum_nc, hsum_σC]; linarith))

end ComponentDecomposition

/-! ### 2. Sufficient and Necessary Conditions for Strong-Component Subadditivity -/

section SubadditivityConditions

variable {V : Type*}

private lemma sum_sccLoopDensity_sub_mul_card [Fintype V] [Nonempty V] (D : Digraph V)
    [Fintype D.SCC] :
    ∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * (C.finset.card : ℝ) = 0 := by
  have hcardR : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (∑ C : D.SCC, sccLoopDensity D C * (C.finset.card : ℝ)) = (D.loopCount : ℝ) := by
    have hcongr : ∀ C : D.SCC, sccLoopDensity D C * (C.finset.card : ℝ) =
        ((sccSubdigraph D C).loopCount : ℝ) := fun C ↦
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr C.card_finset_pos.ne')
    simp_rw [hcongr, loopCount_eq_sum_scc D, Nat.cast_sum]; rfl
  have h2 : (∑ C : D.SCC, loopDensity D * (C.finset.card : ℝ)) = (D.loopCount : ℝ) := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, Digraph.SCC.sum_card_finset, loopDensity_def,
      div_mul_cancel₀ _ hcardR]
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- On a nonempty finite digraph, it is impossible for every strong component to have local loop
density strictly smaller than the global loop density $\sigma / n$. -/
theorem not_forall_scc_loopDensity_lt [Fintype V] [Nonempty V] (D : Digraph V) :
    ¬ ∀ C : D.SCC, sccLoopDensity D C < loopDensity D := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  intro hall; obtain ⟨v₀⟩ := ‹Nonempty V›
  have hneg : ∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * (C.finset.card : ℝ) < 0 :=
    Finset.sum_neg (fun C _ ↦ mul_neg_of_neg_of_pos (sub_neg.mpr (hall C))
      (Nat.cast_pos.mpr C.card_finset_pos)) ⟨D.toSCC v₀, Finset.mem_univ _⟩
  exact hneg.ne (sum_sccLoopDensity_sub_mul_card D)

/-- On a nonempty finite digraph, it is impossible for every strong component to have local loop
density strictly larger than the global loop density $\sigma / n$. -/
theorem not_forall_scc_loopDensity_gt [Fintype V] [Nonempty V] (D : Digraph V) :
    ¬ ∀ C : D.SCC, loopDensity D < sccLoopDensity D C := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  intro hall; obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < ∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * (C.finset.card : ℝ) :=
    Finset.sum_pos (fun C _ ↦ mul_pos (sub_pos.mpr (hall C))
      (Nat.cast_pos.mpr C.card_finset_pos)) ⟨D.toSCC v₀, Finset.mem_univ _⟩
  exact hpos.ne' (sum_sccLoopDensity_sub_mul_card D)

private lemma card_filter_le_card_filter {α : Type*} (s : Multiset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ s, p x → q x) :
    (s.filter p).card ≤ (s.filter q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    have ihr := ih fun x hx ↦ hpq x (Multiset.mem_cons_of_mem hx)
    by_cases hp : p a
    · simp [hp, hpq a (Multiset.mem_cons_self a r) hp, ihr]
    · by_cases hq : q a <;> simp [hp, hq] <;> omega

/-- When a component's loop density exceeds $\sigma / n$, we have $|B_C| \le |A_C|$. -/
theorem sccLocalPosCount_le_sccGlobalPosCount_of_lt [Fintype V] {D : Digraph V} {C : D.SCC}
    (h : loopDensity D < sccLoopDensity D C) :
    sccLocalPosCount D C ≤ sccGlobalPosCount D C := by
  rw [sccLocalPosCount_def, sccGlobalPosCount_def, ← sccLoopDensity_def, ← loopDensity_def]
  exact card_filter_le_card_filter _ fun _ _ hz ↦ h.trans hz

/-- When a component's loop density is at most $\sigma / n$, we have $|A_C| \le |B_C|$. -/
theorem sccGlobalPosCount_le_sccLocalPosCount_of_le [Fintype V] {D : Digraph V} {C : D.SCC}
    (h : sccLoopDensity D C ≤ loopDensity D) :
    sccGlobalPosCount D C ≤ sccLocalPosCount D C := by
  rw [sccGlobalPosCount_def, sccLocalPosCount_def, ← loopDensity_def, ← sccLoopDensity_def]
  exact card_filter_le_card_filter _ fun _ _ hz ↦ h.trans_lt hz

private lemma filter_sum_sub_eq_sum_ite (s : Multiset ℂ) (t : ℝ) :
    ((s.filter fun z ↦ t < z.re).map fun z ↦ z.re - t).sum =
      (s.map fun z ↦ if t < z.re then z.re - t else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a r ih => by_cases h : t < a.re <;> simp [h, ih]
private lemma mul_filter_card_eq_sum_ite (s : Multiset ℂ) (a t : ℝ) :
    a * (((s.filter fun z ↦ t < z.re).card : ℕ) : ℝ) =
      (s.map fun z ↦ a * (if t < z.re then (1 : ℝ) else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x r ih =>
    by_cases h : t < x.re
    · rw [Multiset.filter_cons_of_pos r h]; simp [h, ih, mul_add, add_comm]
    · rw [Multiset.filter_cons_of_neg r h]; simp [h, ih]
private lemma sum_map_sub_fn {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    (s.map f).sum - (s.map g).sum = (s.map fun x ↦ f x - g x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a r ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; ring
private lemma filter_finset_sum {ι α : Type*} (s : Finset ι) (M : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, M i).filter p = ∑ i ∈ s, (M i).filter p := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]
private lemma scc_energy_diff_sandwich [Fintype V] (D : Digraph V) [Fintype D.SCC] :
    (2 * ∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * (sccLocalPosCount D C : ℝ)) ≤
      energy D - ∑ C : D.SCC, energy (sccSubdigraph D C) ∧
    energy D - ∑ C : D.SCC, energy (sccSubdigraph D C) ≤
      2 * ∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * (sccGlobalPosCount D C : ℝ) := by
  classical
  let α := loopDensity D; let β := sccLoopDensity D
  let posSum (C : D.SCC) (t : ℝ) : ℝ :=
    (((eigenvaluesC (sccSubdigraph D C)).filter fun z ↦ t < z.re).map fun z ↦ z.re - t).sum
  have hED : energy D = ∑ C : D.SCC, 2 * posSum C α := by
    rw [energy_eq_two_mul_sum_pos D, eigenvaluesC_eq_sum_scc D]
    change 2 * (((∑ C : D.SCC, eigenvaluesC (sccSubdigraph D C)).filter fun z ↦ α < z.re).map
      fun z ↦ z.re - α).sum = _
    rw [filter_finset_sum, sum_map_finset_sum, Finset.mul_sum]
  have hEC (C : D.SCC) : energy (sccSubdigraph D C) = 2 * posSum C (β C) := by
    rw [energy_eq_two_mul_sum_pos (sccSubdigraph D C), card_coe_finset]; rfl
  have hC_bounds (C : D.SCC) :
      (β C - α) * (sccLocalPosCount D C : ℝ) ≤ posSum C α - posSum C (β C) ∧
      posSum C α - posSum C (β C) ≤ (β C - α) * (sccGlobalPosCount D C : ℝ) := by
    let s := eigenvaluesC (sccSubdigraph D C); dsimp [posSum]
    rw [filter_sum_sub_eq_sum_ite, filter_sum_sub_eq_sum_ite, sum_map_sub_fn,
      sccLocalPosCount_def, ← sccLoopDensity_def, mul_filter_card_eq_sum_ite,
      sccGlobalPosCount_def, ← loopDensity_def, mul_filter_card_eq_sum_ite]
    refine ⟨sum_map_le_sum_map s fun z _ ↦ ?_, sum_map_le_sum_map s fun z _ ↦ ?_⟩ <;>
      (split_ifs <;> linarith)
  have hdiff_tot : energy D - ∑ C : D.SCC, energy (sccSubdigraph D C) =
      2 * ∑ C : D.SCC, (posSum C α - posSum C (β C)) := by
    rw [hED, Finset.sum_congr rfl fun C _ ↦ hEC C, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff_tot]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ ↦ (hC_bounds C).1) (by norm_num),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ ↦ (hC_bounds C).2) (by norm_num)⟩
private lemma sum_scc_split_sign [Fintype V] (D : Digraph V) [Fintype D.SCC] (w : D.SCC → ℝ) :
    (∑ C : D.SCC, (sccLoopDensity D C - loopDensity D) * w C) =
      (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) * w C) -
        (∑ C ∈ sccLowerSet D, (loopDensity D - sccLoopDensity D C) * w C) := by
  classical
  have hdisj : Disjoint (sccUpperSet D) (sccLowerSet D) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((mem_sccUpperSet_iff D).mp h1).not_ge ((mem_sccLowerSet_iff D).mp h2)
  have hunion : sccUpperSet D ∪ sccLowerSet D = Finset.univ := by ext C; simp [lt_or_ge]
  rw [← hunion, Finset.sum_union hdisj]
  have hneg : (∑ C ∈ sccLowerSet D, (sccLoopDensity D C - loopDensity D) * w C) =
      - (∑ C ∈ sccLowerSet D, (loopDensity D - sccLoopDensity D C) * w C) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, sub_eq_add_neg]
private lemma map_filter_fin_eq_sccSets [Fintype V] {D : Digraph V} [Fintype D.SCC] {k l : ℕ}
    (e : Fin k ≃ D.SCC) (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < l).map e.toEmbedding = sccUpperSet D ∧
    (Finset.univ.filter fun i : Fin k ↦ l ≤ i.1).map e.toEmbedding = sccLowerSet D := by
  refine ⟨?_, ?_⟩ <;> ext C <;>
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_sccUpperSet_iff, mem_sccLowerSet_iff]
  · refine ⟨fun hi ↦ by simpa using hgt (e.symm C) hi, fun hC ↦ ?_⟩
    by_contra hnot; have hle' := hle (e.symm C) (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at hle'; exact hC.not_ge hle'
  · refine ⟨fun hi ↦ by simpa using hle (e.symm C) hi, fun hC ↦ ?_⟩
    by_contra hnot; have hgt' := hgt (e.symm C) (not_le.mp hnot)
    simp only [Equiv.apply_symm_apply] at hgt'; exact hgt'.not_ge hC

/-- **Partition-free sufficient condition for strong-component energy subadditivity**. -/
theorem energy_le_sum_scc_of_scc_weighted_globalPosCount_le [Fintype V] (D : Digraph V)
    [Fintype D.SCC] (hw : (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) *
      (sccGlobalPosCount D C : ℝ)) ≤ ∑ C ∈ sccLowerSet D,
        (loopDensity D - sccLoopDensity D C) * (sccGlobalPosCount D C : ℝ)) :
    energy D ≤ ∑ C : D.SCC, energy (sccSubdigraph D C) := by
  linarith [(scc_energy_diff_sandwich D).2,
    sum_scc_split_sign D (fun C ↦ (sccGlobalPosCount D C : ℝ))]

/-- **Partition-free strict sufficient condition for strong-component energy subadditivity**. -/
theorem energy_lt_sum_scc_of_scc_weighted_globalPosCount_lt [Fintype V] (D : Digraph V)
    [Fintype D.SCC] (hw : (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) *
      (sccGlobalPosCount D C : ℝ)) < ∑ C ∈ sccLowerSet D,
        (loopDensity D - sccLoopDensity D C) * (sccGlobalPosCount D C : ℝ)) :
    energy D < ∑ C : D.SCC, energy (sccSubdigraph D C) := by
  linarith [(scc_energy_diff_sandwich D).2,
    sum_scc_split_sign D (fun C ↦ (sccGlobalPosCount D C : ℝ))]

/-- **Partition-free necessary condition for strong-component energy subadditivity**. -/
theorem scc_weighted_localPosCount_le_of_energy_le_sum_scc [Fintype V] (D : Digraph V)
    [Fintype D.SCC] (hE : energy D ≤ ∑ C : D.SCC, energy (sccSubdigraph D C)) :
    (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) * (sccLocalPosCount D C : ℝ)) ≤
      ∑ C ∈ sccLowerSet D, (loopDensity D - sccLoopDensity D C) * (sccLocalPosCount D C : ℝ) := by
  linarith [(scc_energy_diff_sandwich D).1,
    sum_scc_split_sign D (fun C ↦ (sccLocalPosCount D C : ℝ))]

/-- **Partition-free strict necessary condition for strong-component energy subadditivity**. -/
theorem scc_weighted_localPosCount_lt_of_energy_lt_sum_scc [Fintype V] (D : Digraph V)
    [Fintype D.SCC] (hE : energy D < ∑ C : D.SCC, energy (sccSubdigraph D C)) :
    (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) * (sccLocalPosCount D C : ℝ)) <
      ∑ C ∈ sccLowerSet D, (loopDensity D - sccLoopDensity D C) * (sccLocalPosCount D C : ℝ) := by
  linarith [(scc_energy_diff_sandwich D).1,
    sum_scc_split_sign D (fun C ↦ (sccLocalPosCount D C : ℝ))]

/-- **Partition-free comparison between local and global weighted eigenvalue counts**. -/
theorem scc_weighted_localPosCount_sub_le_weighted_globalPosCount_sub [Fintype V] (D : Digraph V)
    [Fintype D.SCC] :
    (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) * (sccLocalPosCount D C : ℝ)) -
      (∑ C ∈ sccLowerSet D, (loopDensity D - sccLoopDensity D C) * (sccLocalPosCount D C : ℝ)) ≤
    (∑ C ∈ sccUpperSet D, (sccLoopDensity D C - loopDensity D) * (sccGlobalPosCount D C : ℝ)) -
      (∑ C ∈ sccLowerSet D,
        (loopDensity D - sccLoopDensity D C) * (sccGlobalPosCount D C : ℝ)) := by
  have ⟨h1, h2⟩ := scc_energy_diff_sandwich D
  linarith [sum_scc_split_sign D (fun C ↦ (sccLocalPosCount D C : ℝ)),
    sum_scc_split_sign D (fun C ↦ (sccGlobalPosCount D C : ℝ))]

/-- **Indexed sufficient condition for strong-component energy subadditivity** along an ordering
`e : Fin k ≃ D.SCC` separating components with loop density `> σ / n` (`i.1 < l`) from those with
loop density `≤ σ / n` (`l ≤ i.1`). -/
theorem energy_le_sum_scc_of_weighted_globalPosCount_le [Fintype V] {D : Digraph V} {k l : ℕ}
    (e : Fin k ≃ D.SCC) (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D)
    (hw : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccGlobalPosCount D (e i) : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccGlobalPosCount D (e i) : ℝ)) :
    energy D ≤ ∑ i : Fin k, energy (sccSubdigraph D (e i)) := by
  let _ : Fintype D.SCC := Fintype.ofEquiv (Fin k) e
  have ⟨hm1, hm2⟩ := map_filter_fin_eq_sccSets e hgt hle
  rw [e.sum_comp (fun C ↦ energy (sccSubdigraph D C))]
  exact energy_le_sum_scc_of_scc_weighted_globalPosCount_le D
    (by rwa [← hm1, ← hm2, Finset.sum_map, Finset.sum_map])

/-- **Indexed strict sufficient condition for strong-component energy subadditivity**. -/
theorem energy_lt_sum_scc_of_weighted_globalPosCount_lt [Fintype V] {D : Digraph V} {k l : ℕ}
    (e : Fin k ≃ D.SCC) (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D)
    (hw : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccGlobalPosCount D (e i) : ℝ)) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccGlobalPosCount D (e i) : ℝ)) :
    energy D < ∑ i : Fin k, energy (sccSubdigraph D (e i)) := by
  let _ : Fintype D.SCC := Fintype.ofEquiv (Fin k) e
  have ⟨hm1, hm2⟩ := map_filter_fin_eq_sccSets e hgt hle
  rw [e.sum_comp (fun C ↦ energy (sccSubdigraph D C))]
  exact energy_lt_sum_scc_of_scc_weighted_globalPosCount_lt D
    (by rwa [← hm1, ← hm2, Finset.sum_map, Finset.sum_map])

/-- **Indexed necessary condition for strong-component energy subadditivity**. -/
theorem weighted_localPosCount_le_of_energy_le_sum_scc [Fintype V] {D : Digraph V} {k l : ℕ}
    (e : Fin k ≃ D.SCC) (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D)
    (hE : energy D ≤ ∑ i : Fin k, energy (sccSubdigraph D (e i))) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccLocalPosCount D (e i) : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccLocalPosCount D (e i) : ℝ) := by
  let _ : Fintype D.SCC := Fintype.ofEquiv (Fin k) e
  have ⟨hm1, hm2⟩ := map_filter_fin_eq_sccSets e hgt hle
  rw [e.sum_comp (fun C ↦ energy (sccSubdigraph D C))] at hE
  have hnec := scc_weighted_localPosCount_le_of_energy_le_sum_scc D hE
  rwa [← hm1, ← hm2, Finset.sum_map, Finset.sum_map] at hnec

/-- **Indexed strict necessary condition for strong-component energy subadditivity**. -/
theorem weighted_localPosCount_lt_of_energy_lt_sum_scc [Fintype V] {D : Digraph V} {k l : ℕ}
    (e : Fin k ≃ D.SCC) (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D)
    (hE : energy D < ∑ i : Fin k, energy (sccSubdigraph D (e i))) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccLocalPosCount D (e i) : ℝ)) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccLocalPosCount D (e i) : ℝ) := by
  let _ : Fintype D.SCC := Fintype.ofEquiv (Fin k) e
  have ⟨hm1, hm2⟩ := map_filter_fin_eq_sccSets e hgt hle
  rw [e.sum_comp (fun C ↦ energy (sccSubdigraph D C))] at hE
  have hnec := scc_weighted_localPosCount_lt_of_energy_lt_sum_scc D hE
  rwa [← hm1, ← hm2, Finset.sum_map, Finset.sum_map] at hnec

/-- **Indexed comparison between local and global weighted eigenvalue counts**. -/
theorem weighted_localPosCount_sub_le_weighted_globalPosCount_sub [Fintype V] {D : Digraph V}
    {k l : ℕ} (e : Fin k ≃ D.SCC)
    (hgt : ∀ i : Fin k, i.1 < l → loopDensity D < sccLoopDensity D (e i))
    (hle : ∀ i : Fin k, l ≤ i.1 → sccLoopDensity D (e i) ≤ loopDensity D) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccLocalPosCount D (e i) : ℝ)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccLocalPosCount D (e i) : ℝ)) ≤
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l),
        (sccLoopDensity D (e i) - loopDensity D) * (sccGlobalPosCount D (e i) : ℝ)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
        (loopDensity D - sccLoopDensity D (e i)) * (sccGlobalPosCount D (e i) : ℝ)) := by
  let _ : Fintype D.SCC := Fintype.ofEquiv (Fin k) e
  have ⟨hm1, hm2⟩ := map_filter_fin_eq_sccSets e hgt hle
  have hcmp := scc_weighted_localPosCount_sub_le_weighted_globalPosCount_sub D
  rwa [← hm1, ← hm2, Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map] at hcmp

end SubadditivityConditions

/-! ### 3. Strict Subadditivity Example (`exampleK2Plus.sum exampleC3TwoLoops`) -/

section StrictSubadditivityExample

private lemma invariants_of_iso {U W : Type*} [Fintype U] [Fintype W]
    {D₁ : Digraph U} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    eigenvaluesC D₁ = eigenvaluesC D₂ ∧ D₁.loopCount = D₂.loopCount ∧
      energy D₁ = energy D₂ := by
  classical
  have hmat : Matrix.reindex φ.toEquiv φ.toEquiv (D₁.adjMatrix ℂ) = D₂.adjMatrix ℂ := by
    ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply]
    have hiff : D₁.Adj (φ.symm x) (φ.symm y) ↔ D₂.Adj x y := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact if_congr hiff rfl rfl
  have heig : eigenvaluesC D₁ = eigenvaluesC D₂ := by
    rw [eigenvaluesC_def, eigenvaluesC_def, ← hmat, Matrix.charpoly_reindex]
  have hloop : D₁.loopCount = D₂.loopCount := φ.loopCount_eq
  exact ⟨heig, hloop, by
    rw [energy_def, energy_def, heig, hloop, Fintype.card_congr φ.toEquiv]⟩
private noncomputable def isoInduceOfInj {U W : Type*} {D₁ : Digraph U} {D₂ : Digraph W}
    {S : Set U} (f : W → U) (hf : Function.Injective f) (hS : ∀ x, x ∈ S ↔ ∃ w, x = f w)
    (hadj : ∀ w₁ w₂, D₁.Adj (f w₁) (f w₂) ↔ D₂.Adj w₁ w₂) : (D₁.induce S).Iso D₂ := by
  classical
  let g : S → W := fun x ↦ ((hS x.1).mp x.2).choose
  have hg (x : S) : x.1 = f (g x) := ((hS x.1).mp x.2).choose_spec
  exact ⟨⟨g, fun w ↦ ⟨f w, (hS (f w)).mpr ⟨w, rfl⟩⟩, fun x ↦ Subtype.ext (hg x).symm,
    fun w ↦ hf (hg ⟨f w, (hS (f w)).mpr ⟨w, rfl⟩⟩).symm⟩, fun {x y} ↦ by
      simp only [Equiv.coe_fn_mk, Digraph.induce_adj]; rw [hg x, hg y, hadj]⟩

/-- The symmetrized complete digraph $\overleftrightarrow{K_2^+}$ on `Fin 2` with a single
self-loop at vertex `0`. -/
def exampleK2Plus : Digraph (Fin 2) :=
  toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))
theorem exampleK2Plus_def :
    exampleK2Plus = toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) := by rfl

/-- Directed 3-cycle `0 → 2 → 1 → 0` on `Fin 3` carrying self-loops at vertices `0` and `2`. -/
def exampleC3TwoLoops : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2)
theorem exampleC3TwoLoops_def :
    exampleC3TwoLoops = ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2)⟩ := by rfl
@[simp] theorem exampleC3TwoLoops_adj (u v : Fin 3) :
    exampleC3TwoLoops.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) := by rfl

private lemma loopCount_exampleK2Plus : exampleK2Plus.loopCount = 1 := by
  have hset : ({0} : Set (Fin 2)) = (({0} : Finset (Fin 2)) : Set (Fin 2)) := by simp
  rw [exampleK2Plus_def, hset, loopCount_toDigraphWithLoops]; rfl

/-- Complex eigenvalue multiset of $\overleftrightarrow{K_2^+}$:
$\{(1 + \sqrt{5}) / 2, (1 - \sqrt{5}) / 2\}$. -/
theorem eigenvaluesC_exampleK2Plus :
    eigenvaluesC exampleK2Plus =
      {(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ), (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)} := by
  classical
  have hcp : (exampleK2Plus.adjMatrix ℂ).charpoly = X ^ 2 - X - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Digraph.adjMatrix_apply,
      exampleK2Plus_def, toDigraphWithLoops_adj]; ring
  let r₁ : ℂ := ((1 + Real.sqrt 5) / 2 : ℝ); let r₂ : ℂ := ((1 - Real.sqrt 5) / 2 : ℝ)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : r₁ + r₂ = 1 := by dsimp [r₁, r₂]; push_cast; ring
  have hmul : r₁ * r₂ = -1 := by
    have hr : ((1 + Real.sqrt 5) / 2) * ((1 - Real.sqrt 5) / 2) = (-1 : ℝ) := by nlinarith [hsq5]
    dsimp [r₁, r₂]; rw [← Complex.ofReal_mul, hr]; simp
  have hprod : (({r₁, r₂} : Multiset ℂ).map fun a : ℂ ↦ X - C a).prod = X ^ 2 - X - 1 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    calc (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 2 - X - 1 := by rw [hsum, hmul, map_one, map_neg, map_one]; ring
  rw [eigenvaluesC_def, hcp, ← hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- The energy of $\overleftrightarrow{K_2^+}$ equals $\sqrt{5}$. -/
theorem energy_exampleK2Plus : energy exampleK2Plus = Real.sqrt 5 := by
  rw [energy_def, eigenvaluesC_exampleK2Plus, loopCount_exampleK2Plus]
  have ha1 : |(1 + Real.sqrt 5) / 2 - (1 : ℝ) / 2| = Real.sqrt 5 / 2 := by
    rw [show (1 + Real.sqrt 5) / 2 - (1 : ℝ) / 2 = Real.sqrt 5 / 2 by ring,
      abs_of_nonneg (by positivity)]
  have ha2 : |(1 - Real.sqrt 5) / 2 - (1 : ℝ) / 2| = Real.sqrt 5 / 2 := by
    rw [show (1 - Real.sqrt 5) / 2 - (1 : ℝ) / 2 = - (Real.sqrt 5 / 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    Complex.ofReal_re]; linarith

private lemma loopCount_exampleC3TwoLoops : exampleC3TwoLoops.loopCount = 2 := by
  classical
  have hset : selfLoopSet exampleC3TwoLoops = ({0, 2} : Finset (Fin 3)) := by
    ext v; fin_cases v <;> simp
  rw [loopCount_eq_card_selfLoopSet, hset]; decide
private lemma filter_exampleC3TwoLoops_card :
    ((eigenvaluesC exampleC3TwoLoops).filter fun z ↦ (3 : ℝ) / 5 < z.re).card = 1 := by
  classical
  have hcp : (exampleC3TwoLoops.adjMatrix ℂ).charpoly = X ^ 3 - 2 * X ^ 2 + X - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Digraph.adjMatrix_apply]; ring
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 2 * x ^ 2 + x - 1
  have hf_cont : Continuous f := by fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (f (7 / 4)) (f 2) := by
    simp only [Set.mem_Icc, f]; constructor <;> norm_num
  obtain ⟨α, ⟨hα_lo, _⟩, hα0⟩ :=
    intermediate_value_Icc (by norm_num : (7 / 4 : ℝ) ≤ 2) hf_cont.continuousOn hmem0
  have hα_eq : α ^ 3 - 2 * α ^ 2 + α = 1 := by dsimp [f] at hα0; linarith
  let d : ℝ := Real.sqrt (3 * α ^ 2 - 4 * α)
  have hd_sq : d ^ 2 = 3 * α ^ 2 - 4 * α := Real.sq_sqrt (by nlinarith)
  let z₀ : ℂ := (α : ℂ); let z₁ : ℂ := ⟨(2 - α) / 2, d / 2⟩
  let z₂ : ℂ := ⟨(2 - α) / 2, - (d / 2)⟩
  have hz_sum : z₁ + z₂ = ((2 - α : ℝ) : ℂ) := by apply Complex.ext <;> simp [z₁, z₂]
  have hz_mul : z₁ * z₂ = (((α - 1) ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [z₁, z₂, Complex.mul_re, Complex.ofReal_re]; nlinarith [hd_sq]
    · simp only [z₁, z₂, Complex.mul_im, Complex.ofReal_im]; ring
  have hc1 : z₀ + ((2 - α : ℝ) : ℂ) = 2 := by dsimp [z₀]; push_cast; ring
  have hc2 : z₀ * ((2 - α : ℝ) : ℂ) + (((α - 1) ^ 2 : ℝ) : ℂ) = 1 := by
    dsimp [z₀]; push_cast; ring
  have hc3 : z₀ * (((α - 1) ^ 2 : ℝ) : ℂ) = 1 := by
    have hr : α * (α - 1) ^ 2 = 1 := by nlinarith [hα_eq]
    dsimp [z₀]; rw [← Complex.ofReal_mul, hr]; simp
  have hprod : (({z₀, z₁, z₂} : Multiset ℂ).map fun a : ℂ ↦ X - C a).prod =
      X ^ 3 - 2 * X ^ 2 + X - 1 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    calc (X - C z₀) * ((X - C z₁) * (X - C z₂))
        = X ^ 3 - C (z₀ + (z₁ + z₂)) * X ^ 2 +
            C (z₀ * (z₁ + z₂) + z₁ * z₂) * X - C (z₀ * (z₁ * z₂)) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 3 - 2 * X ^ 2 + X - 1 := by
          rw [hz_sum, hz_mul, hc1, hc2, hc3, map_ofNat, map_one, one_mul]
  have heig : eigenvaluesC exampleC3TwoLoops = {z₀, z₁, z₂} := by
    rw [eigenvaluesC_def, hcp, ← hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [heig]; simp [Multiset.insert_eq_cons, show (3 : ℝ) / 5 < z₀.re by simp [z₀]; linarith,
    show z₁.re ≤ (3 : ℝ) / 5 by simp [z₁]; linarith,
    show z₂.re ≤ (3 : ℝ) / 5 by simp [z₂]; linarith]

/-- Strict strong-component energy subadditivity on
$D_S = \overleftrightarrow{K_2^+} \cup (\overrightarrow{C_3})_{S'}$:
`energy (exampleK2Plus.sum exampleC3TwoLoops) < energy exampleK2Plus + energy exampleC3TwoLoops`.
-/
theorem energy_exampleK2Plus_sum_exampleC3TwoLoops_lt :
    energy (exampleK2Plus.sum exampleC3TwoLoops) <
      energy exampleK2Plus + energy exampleC3TwoLoops := by
  classical
  let D := exampleK2Plus.sum exampleC3TwoLoops
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let C₁ : D.SCC := D.toSCC (Sum.inr 0); let C₂ : D.SCC := D.toSCC (Sum.inl 0)
  have hreach_inl (u : Fin 2) : D.toSCC (Sum.inl u) = C₂ := by
    fin_cases u
    · rfl
    · refine Digraph.toSCC_eq_iff.mpr ⟨ReflTransGen.single ?_, ReflTransGen.single ?_⟩ <;>
        simp [D, Digraph.sum_adj_inl_inl, exampleK2Plus_def, toDigraphWithLoops_adj]
  have hreach_inr (w : Fin 3) : D.toSCC (Sum.inr w) = C₁ := by
    have h02 : D.Adj (Sum.inr 0) (Sum.inr 2) := by simp [D, Digraph.sum_adj_inr_inr]
    have h21 : D.Adj (Sum.inr 2) (Sum.inr 1) := by simp [D, Digraph.sum_adj_inr_inr]
    have h10 : D.Adj (Sum.inr 1) (Sum.inr 0) := by simp [D, Digraph.sum_adj_inr_inr]
    fin_cases w
    · rfl
    · exact Digraph.toSCC_eq_iff.mpr ⟨ReflTransGen.single h10, (ReflTransGen.single h02).tail h21⟩
    · exact Digraph.toSCC_eq_iff.mpr ⟨(ReflTransGen.single h21).tail h10, ReflTransGen.single h02⟩
  have hC_ne : C₁ ≠ C₂ := by
    intro heq
    have hinl {x y : Fin 2 ⊕ Fin 3} (hxy : ReflTransGen D.Adj x y)
        (hx : ∃ a, x = Sum.inl a) : ∃ b, y = Sum.inl b := by
      induction hxy with
      | refl => exact hx
      | @tail p q _ hpq ih =>
        obtain ⟨b, rfl⟩ := ih; cases q with
        | inl b' => exact ⟨b', rfl⟩
        | inr _ => simp [D, Digraph.sum_adj_inl_inr] at hpq
    obtain ⟨b, hb⟩ := hinl (Digraph.toSCC_eq_iff.mp heq.symm).1 ⟨0, rfl⟩
    exact Sum.inl_ne_inr hb.symm
  let e : Fin 2 ≃ D.SCC := ⟨fun i ↦ if i = 0 then C₁ else C₂, fun C ↦ if C = C₁ then 0 else 1,
    fun i ↦ by fin_cases i <;> simp [hC_ne.symm],
    fun C ↦ by rcases D.toSCC_surjective C with ⟨u | w, rfl⟩ <;>
      simp [hreach_inl, hreach_inr, hC_ne.symm]⟩
  let iso₁ : (sccSubdigraph D C₁).Iso exampleC3TwoLoops :=
    isoInduceOfInj Sum.inr Sum.inr_injective
      (fun x ↦ by rcases x with u | w <;> simp [hreach_inl, hreach_inr, hC_ne.symm])
      (fun _ _ ↦ by simp [D, Digraph.sum_adj_inr_inr])
  let iso₂ : (sccSubdigraph D C₂).Iso exampleK2Plus :=
    isoInduceOfInj Sum.inl Sum.inl_injective
      (fun x ↦ by rcases x with u | w <;> simp [hreach_inl, hreach_inr, hC_ne])
      (fun _ _ ↦ by simp [D, Digraph.sum_adj_inl_inl])
  have ⟨heig₁, hσ₁, hE₁⟩ := invariants_of_iso iso₁
  have ⟨heig₂, hσ₂, hE₂⟩ := invariants_of_iso iso₂
  have hcard_D : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
  have hcard_C₁ : C₁.finset.card = 3 := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr iso₁.toEquiv).trans (Fintype.card_fin 3)
  have hcard_C₂ : C₂.finset.card = 2 := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr iso₂.toEquiv).trans (Fintype.card_fin 2)
  have hσ_C₁ : (sccSubdigraph D C₁).loopCount = 2 := hσ₁.trans loopCount_exampleC3TwoLoops
  have hσ_C₂ : (sccSubdigraph D C₂).loopCount = 1 := hσ₂.trans loopCount_exampleK2Plus
  have he0 : e 0 = C₁ := rfl; have he1 : e 1 = C₂ := rfl
  have hσ_D : D.loopCount = 3 := by
    rw [loopCount_eq_sum_scc D]; simp_rw [← sccSubdigraph_def]
    rw [← e.sum_comp (fun C ↦ (sccSubdigraph D C).loopCount), Fin.sum_univ_two, he0, he1,
      hσ_C₁, hσ_C₂]
  have hA₁ : sccGlobalPosCount D C₁ = 1 := by
    rw [sccGlobalPosCount_def, heig₁, hσ_D, hcard_D]; simpa using filter_exampleC3TwoLoops_card
  have hA₂ : sccGlobalPosCount D C₂ = 1 := by
    rw [sccGlobalPosCount_def, heig₂, hσ_D, hcard_D, eigenvaluesC_exampleK2Plus]
    have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp [Multiset.insert_eq_cons, show (3 : ℝ) / 5 < (1 + Real.sqrt 5) / 2 by linarith,
      show (1 - Real.sqrt 5) / 2 ≤ (3 : ℝ) / 5 by linarith]
  have hlt := energy_lt_sum_scc_of_weighted_globalPosCount_lt (D := D) e (l := 1)
    (fun i hi ↦ by
      rw [show i = 0 from Fin.ext (by omega), he0, loopDensity_def, sccLoopDensity_def,
        hσ_D, hcard_D, hσ_C₁, hcard_C₁]; norm_num)
    (fun i hi ↦ by
      rw [show i = 1 from Fin.ext (by have := i.2; omega), he1, loopDensity_def,
        sccLoopDensity_def, hσ_D, hcard_D, hσ_C₂, hcard_C₂]; norm_num)
    (by
      rw [show (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1) = {0} by decide,
        show (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ i.1) = {1} by decide,
        Finset.sum_singleton, Finset.sum_singleton, he0, he1]
      simp only [loopDensity_def, sccLoopDensity_def, hσ_D, hcard_D, hσ_C₁, hcard_C₁,
        hσ_C₂, hcard_C₂, hA₁, hA₂]; norm_num)
  rw [Fin.sum_univ_two, he0, he1, hE₁, hE₂, add_comm] at hlt; exact hlt

end StrictSubadditivityExample

end Papers.arxiv_2508_07004
