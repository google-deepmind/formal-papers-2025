module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.CountingBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Group 3 Forbidden Configurations (`a ≠ b` and `d, e, f` Not Pairwise Distinct)

This module formalizes Group 3 (Cases 3.1–3.7 and permutation symmetry among `(d, e, f)`) of
Proposition `\label{lem:NoForbidden}` in *Monochromatic products in random integer sets*
(`arXiv:2512.04916v2`, `main.tex:771--993`), proved under standard
Lean axioms.

## Main declarations

- **Group 3 predicates & multiplicity counter**: `isTailForbiddenGroup3`,
  `isTailForbiddenGroup3Core`, `countEqX`.
- **Cases 3.1–3.2**: `tendsto_zero_case3_1`, `tendsto_zero_case3_2`.
- **Canonical core (`d = e ≠ f`, `f ≠ 1`, Cases 3.3–3.7)**: `tendsto_zero_group3_core`.
- **Symmetry reductions & Group 3 master theorem**: `ForbiddenTuple.swapEF`,
  `ForbiddenTuple.swapDF`, `tendsto_zero_group3`.

## Source correspondence

Formalizes Group 3 (`\label{case:3.1}`--`\label{case:3.7}`, together with `(d, e, f)` permutation
symmetry on `main.tex:677--679, 771--993`) of Proposition `\label{lem:NoForbidden}` in
`main.tex` (`arXiv:2512.04916v2`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Group 3 predicates, multiplicity counter, and union-bound combinators -/

/-- Tail-supported forbidden configurations with `a ≠ b` and `d, e, f` not pairwise distinct. -/
def isTailForbiddenGroup3 (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ (M.d = M.e ∨ M.d = M.f ∨ M.e = M.f)

/-- Definitional equality for `isTailForbiddenGroup3`. -/
theorem isTailForbiddenGroup3_def (n : ℕ) (M : ForbiddenTuple) :
    isTailForbiddenGroup3 n M =
      (IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ (M.d = M.e ∨ M.d = M.f ∨ M.e = M.f)) := by rfl

/-- Characterization of `isTailForbiddenGroup3`. -/
@[simp, grind =]
theorem isTailForbiddenGroup3_iff {n : ℕ} {M : ForbiddenTuple} :
    isTailForbiddenGroup3 n M ↔
      IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ (M.d = M.e ∨ M.d = M.f ∨ M.e = M.f) := Iff.rfl

/-- Canonical core of non-distinct `(d, e, f)` tail forbidden configurations: `a ≠ b`, `d = e`,
`d ≠ f`, and `f ≠ 1`. -/
def isTailForbiddenGroup3Core (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d = M.e ∧ M.d ≠ M.f ∧ M.f ≠ 1

/-- Definitional equality for `isTailForbiddenGroup3Core`. -/
theorem isTailForbiddenGroup3Core_def (n : ℕ) (M : ForbiddenTuple) :
    isTailForbiddenGroup3Core n M =
      (IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d = M.e ∧ M.d ≠ M.f ∧ M.f ≠ 1) := by rfl

/-- Characterization of `isTailForbiddenGroup3Core`. -/
@[simp, grind =]
theorem isTailForbiddenGroup3Core_iff {n : ℕ} {M : ForbiddenTuple} :
    isTailForbiddenGroup3Core n M ↔
      IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d = M.e ∧ M.d ≠ M.f ∧ M.f ≠ 1 := Iff.rfl

/-- Number of occurrences of `v` among the six red factors `(x, y, z, u, v, w)` of `M`. -/
def countEqX (M : ForbiddenTuple) (v : ℕ) : ℕ :=
  #{i : Fin 6 | M.xSeq i = v}

/-- Definitional equality for `countEqX`. -/
theorem countEqX_def (M : ForbiddenTuple) (v : ℕ) :
    countEqX M v = #{i : Fin 6 | M.xSeq i = v} := by rfl

/-- `countEqX M v = 0` iff no entry of `M.xSeq` equals `v`. -/
@[simp, grind =]
theorem countEqX_eq_zero_iff {M : ForbiddenTuple} {v : ℕ} :
    countEqX M v = 0 ↔ ∀ i : Fin 6, M.xSeq i ≠ v := by
  rw [countEqX_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- `1 ≤ countEqX M v` iff at least one entry of `M.xSeq` equals `v`. -/
theorem one_le_countEqX_iff {M : ForbiddenTuple} {v : ℕ} :
    1 ≤ countEqX M v ↔ ∃ i : Fin 6, M.xSeq i = v := by
  rw [countEqX_def, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Finset.card_pos]
  simp [Finset.Nonempty]

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin6 {P : Fin 6 → Prop} :
    (∃ i : Fin 6, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 :=
  ⟨fun ⟨i, hi⟩ ↦ by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))),
   fun h ↦ by
    rcases h with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩⟩

private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ j : Fin 5, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma exists_fin5 {P : Fin 5 → Prop} :
    (∃ j : Fin 5, P j) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 :=
  ⟨fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hj)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hj))),
   fun h ↦ by
    rcases h with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩⟩

private def tailZero (p : ℕ → unitInterval) (P : ℕ → ForbiddenTuple → Prop) : Prop :=
  Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
    {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0)

private lemma tailZero_iff {p : ℕ → unitInterval} {P : ℕ → ForbiddenTuple → Prop} :
    tailZero p P ↔ Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := Iff.rfl

private lemma tendsto_finset_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    simpa only [zero_add] using (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma tailZero_of_false {p : ℕ → unitInterval} {P : ℕ → ForbiddenTuple → Prop}
    (hfalse : ∀ᶠ n : ℕ in atTop, ∀ M : ForbiddenTuple, ¬ P n M) : tailZero p P := by
  rw [tailZero_iff]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hfalse] with n hn
  have hempty : {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} = ∅ := by
    ext S; simp [hn]
  simp [hempty]

private lemma tailZero_of_map {p : ℕ → unitInterval} {P Q : ℕ → ForbiddenTuple → Prop}
    (hQ : tailZero p Q)
    (hmap : ∀ᶠ n : ℕ in atTop, ∀ M : ForbiddenTuple, P n M →
      ∃ M' : ForbiddenTuple, Q n M' ∧ M'.nonOneFinset = M.nonOneFinset) :
    tailZero p P := by
  rw [tailZero_iff] at hQ ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hQ
  filter_upwards [hmap] with n hn
  refine measureReal_mono fun S ⟨M, hPM, hMS⟩ ↦ ?_
  obtain ⟨M', hQM', heq⟩ := hn M hPM
  exact ⟨M', hQM', heq ▸ hMS⟩

private lemma tailZero_or {p : ℕ → unitInterval} {P P₁ P₂ : ℕ → ForbiddenTuple → Prop}
    (h1 : tailZero p P₁) (h2 : tailZero p P₂)
    (hor : ∀ᶠ n : ℕ in atTop, ∀ M : ForbiddenTuple, P n M → P₁ n M ∨ P₂ n M) :
    tailZero p P := by
  rw [tailZero_iff] at h1 h2 ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using h1.add h2)
  filter_upwards [hor] with n hn
  have hsub : {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ⊆
      {S : Set ℕ | ∃ M : ForbiddenTuple, P₁ n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
        {S : Set ℕ | ∃ M : ForbiddenTuple, P₂ n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} :=
    fun _ ⟨M, hPM, hMS⟩ ↦ (hn M hPM).imp (⟨M, ·, hMS⟩) (⟨M, ·, hMS⟩)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tailZero_of_c_mem {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    {P : ℕ → ForbiddenTuple → Prop} {C : ℕ → Finset ℕ}
    {B α : ℝ} (hB : 0 ≤ B) {k s₀ : ℕ} (hα : α ≤ (s₀ : ℝ) / 9) (hk : k + 11 < 100 * s₀)
    (hC : ∀ᶠ n : ℕ in atTop, (∀ c ∈ C n, c ≤ n) ∧
      (#(C n) : ℝ) ≤ B * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k ∧
      ∀ M, P n M → IsTailForbiddenTuple n M ∧ s₀ ≤ M.effectiveSize ∧ M.c ∈ C n) :
    tailZero p P := by
  classical
  rw [tailZero_iff]
  refine tendsto_tail_tuple_of_bound hp hB hα hk (ℱ := fun n ↦ tailForbiddenFilter n (P n)) ?_
  filter_upwards [hC] with n ⟨hCn, hCcard, hPM⟩
  refine ⟨fun M hM ↦ mem_tailForbiddenFilter.mpr ⟨(hPM M hM).1, hM⟩,
    fun M hM ↦ ⟨(mem_tailForbiddenFilter.mp hM).1.nonOneFinset_subset_Icc,
      (hPM M (mem_tailForbiddenFilter.mp hM).2).2.1⟩, ?_⟩
  have hfilt := card_tailForbiddenFilter_of_c_mem_le (n := n) (P := P n) (C n) hCn
    (fun M _ hM ↦ (hPM M hM).2.2)
  exact hfilt.trans ((mul_le_mul_of_nonneg_right hCcard (by positivity)).trans_eq
    (by rw [pow_add]; ring))

private def baseRaw (M : ForbiddenTuple) : Finset ℕ :=
  {M.x, M.y, M.z, M.d, M.e, M.f, M.u, M.v, M.w}

private lemma baseRaw_def (M : ForbiddenTuple) :
    baseRaw M = {M.x, M.y, M.z, M.d, M.e, M.f, M.u, M.v, M.w} := rfl

private lemma cdef_eq_insert_baseRaw (M : ForbiddenTuple) :
    ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) =
      insert M.c (baseRaw M) := by
  rw [baseRaw_def]; ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma allFinset_eq_insert_baseRaw (M : ForbiddenTuple) :
    M.allFinset = insert M.a (insert M.b (insert M.c (baseRaw M))) := by
  rw [ForbiddenTuple.allFinset_def, baseRaw_def]
  ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;>
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma mem_nonOne_of_ne1 (M : ForbiddenTuple) {k : ℕ} (hk : k ∈ M.allFinset) (hk1 : k ≠ 1) :
    k ∈ M.nonOneFinset :=
  ForbiddenTuple.mem_nonOneFinset.mpr ⟨hk, hk1⟩

private lemma xSeq_mem_allFinset (M : ForbiddenTuple) (i : Fin 6) : M.xSeq i ∈ M.allFinset := by
  revert i; rw [forall_fin6]; simp

private lemma xSeq_ne_abc {n : ℕ} {M : ForbiddenTuple} (h : IsTailForbiddenTuple n M) :
    ∀ i : Fin 6, M.xSeq i ≠ M.a ∧ M.xSeq i ≠ M.b ∧ M.xSeq i ≠ M.c := by
  have ha : ∀ k ∈ baseRaw M, M.a ≠ k := fun k hk e ↦ by
    rw [← e] at hk
    have hna := h.a_notMem
    rw [cdef_eq_insert_baseRaw] at hna
    exact hna (Finset.mem_insert_of_mem hk)
  have hb : ∀ k ∈ baseRaw M, M.b ≠ k := fun k hk e ↦ by
    rw [← e] at hk
    have hnb := h.b_notMem
    rw [cdef_eq_insert_baseRaw] at hnb
    exact hnb (Finset.mem_insert_of_mem hk)
  rw [forall_fin6]
  simp only [ForbiddenTuple.xSeq_zero, ForbiddenTuple.xSeq_one, ForbiddenTuple.xSeq_two,
    ForbiddenTuple.xSeq_three, ForbiddenTuple.xSeq_four, ForbiddenTuple.xSeq_five]
  exact ⟨⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.x_lt_c.ne⟩,
    ⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.y_lt_c.ne⟩,
    ⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.z_lt_c.ne⟩,
    ⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.u_lt_c.ne⟩,
    ⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.v_lt_c.ne⟩,
    ⟨(ha _ (by simp [baseRaw_def])).symm, (hb _ (by simp [baseRaw_def])).symm, h.w_lt_c.ne⟩⟩

private lemma card_insert_ab_of_sub_baseRaw {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) (hab : M.a ≠ M.b) {S : Finset ℕ}
    (hS : S ⊆ insert M.c (baseRaw M)) :
    #(insert M.a (insert M.b S)) = #S + 2 := by
  have ha : M.a ∉ insert M.b S := by
    simp only [Finset.mem_insert, hab, false_or]
    intro hm
    have hna := h.a_notMem
    rw [cdef_eq_insert_baseRaw] at hna
    exact hna (hS hm)
  have hb : M.b ∉ S := by
    intro hm
    have hnb := h.b_notMem
    rw [cdef_eq_insert_baseRaw] at hnb
    exact hnb (hS hm)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]

private lemma effectiveSize_eq_add_image_sdiff {ι : Type*} [Fintype ι]
    {M : ForbiddenTuple} {S : Finset ℕ} {seq : ι → ℕ}
    (hS1 : ∀ k ∈ S, k ≠ 1) (hall : M.allFinset = S ∪ Finset.univ.image seq)
    (hdisj : ∀ i : ι, seq i ∉ S) :
    M.effectiveSize = #S + #((Finset.univ.image seq) \ {1}) := by
  have h1 : S \ {1} = S :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr fun h ↦ hS1 1 h rfl)
  have hd : Disjoint S ((Finset.univ.image seq) \ {1}) :=
    Finset.disjoint_right.mpr fun _ hm hk ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1
      exact hdisj i hk
  rw [ForbiddenTuple.effectiveSize_def, ForbiddenTuple.nonOneFinset_def, hall,
    Finset.union_sdiff_distrib, h1, Finset.card_union_of_disjoint hd]

private lemma image_xSeq_eq (M : ForbiddenTuple) :
    Finset.univ.image M.xSeq = {M.x, M.y, M.z, M.u, M.v, M.w} := by
  ext k; simp [exists_fin6, eq_comm]

private lemma core_props {n : ℕ} {M : ForbiddenTuple} (hc : isTailForbiddenGroup3Core n M) :
    M.f ∈ M.nonOneFinset ∧ 2 ≤ M.f ∧ (n : ℝ) ^ (1 / 9 : ℝ) < (M.f : ℝ) ∧
      M.c = M.d ^ 2 * M.f ∧ ∏ i : Fin 6, M.xSeq i = M.d ^ 2 * M.f := by
  obtain ⟨h, -, hde, -, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  have hf_mem := mem_nonOne_of_ne1 M (by simp) hf1
  have hc_eq : M.c = M.d ^ 2 * M.f := by rw [h.c_eq_def, ← hde]; ring
  exact ⟨hf_mem, h.two_le_of_mem_nonOneFinset hf_mem, h.rpow_lt_of_mem_nonOneFinset hf_mem,
    hc_eq, by rw [M.prod_xSeq, ← h.c_eq_xyzuvw, hc_eq]⟩

private lemma core_card_abcdf {n : ℕ} {M : ForbiddenTuple} (hc : isTailForbiddenGroup3Core n M) :
    #({M.a, M.b, M.c, M.d, M.f} : Finset ℕ) = 5 ∧
      ({M.a, M.b, M.c, M.d, M.f} : Finset ℕ) ⊆ M.nonOneFinset ∧ 5 ≤ M.effectiveSize := by
  obtain ⟨h, hab, -, hdf, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  have hcard : #({M.a, M.b, M.c, M.d, M.f} : Finset ℕ) = 5 := by
    rw [card_insert_ab_of_sub_baseRaw h hab (by intro k hk; simp [baseRaw_def] at hk ⊢; tauto),
      Finset.card_insert_of_notMem (by simp [h.d_lt_c.ne', h.f_lt_c.ne']), Finset.card_pair hdf]
  have hsub : ({M.a, M.b, M.c, M.d, M.f} : Finset ℕ) ⊆ M.nonOneFinset := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact mem_nonOne_of_ne1 M (by simp) h.a_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.b_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.c_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.d_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) hf1
  exact ⟨hcard, hsub, ForbiddenTuple.effectiveSize_def M ▸ hcard ▸ Finset.card_le_card hsub⟩

/-! ### 2. Cases 3.1 (`d = e = f`) and 3.2 (`d = e`, `f = 1`) -/

/-- Tail forbidden configurations with `a ≠ b` and `d = e = f` appear with probability tending to
`0` as `n → ∞`. -/
theorem tendsto_zero_case3_1 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        (IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d = M.e ∧ M.e = M.f) ∧
          (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0) := by
  classical
  let C (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun c ↦ ∃ d : ℕ, c = d ^ 3
  refine tailZero_iff.mp (tailZero_of_c_mem hp zero_le_one (C := C) (B := 1) (α := 1 / 3)
    (k := 0) (s₀ := 4) (by norm_num) (by omega) (Eventually.of_forall fun n ↦ ⟨?_, ?_, ?_⟩))
  · exact fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  · simpa using card_cubes_Icc_le (C n) fun c hc ↦ Finset.mem_filter.mp hc
  · rintro M ⟨hTM, hab, hde, hef⟩
    exact ⟨hTM, hTM.four_le_effectiveSize_of_ne hab, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_c, hTM.c_le_n⟩,
        M.d, by rw [hTM.c_eq_def, ← hef, ← hde]; ring⟩⟩

private lemma five_le_effectiveSize_of_case3_2 {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) (hab : M.a ≠ M.b) (hde : M.d = M.e) (hf1 : M.f = 1) :
    5 ≤ M.effectiveSize := by
  have h4 := h.four_le_effectiveSize_of_ne hab
  suffices M.effectiveSize ≠ 4 by omega
  intro heff4
  have hsub : ({M.a, M.b, M.c, M.d} : Finset ℕ) ⊆ M.nonOneFinset := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact mem_nonOne_of_ne1 M (by simp) h.a_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.b_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.c_ne_one
    · exact mem_nonOne_of_ne1 M (by simp) h.d_ne_one
  have hcard4 : #({M.a, M.b, M.c, M.d} : Finset ℕ) = 4 := by
    rw [card_insert_ab_of_sub_baseRaw h hab (by intro k hk; simp [baseRaw_def] at hk ⊢; tauto),
      Finset.card_pair h.d_lt_c.ne']
  have heq_set := Finset.eq_of_subset_of_card_le hsub
    (by rw [← ForbiddenTuple.effectiveSize_def, heff4, hcard4])
  have hxSeq_eq_d : ∀ i : Fin 6, M.xSeq i ≠ 1 → M.xSeq i = M.d := fun i hi1 ↦ by
    have hmem : M.xSeq i ∈ ({M.a, M.b, M.c, M.d} : Finset ℕ) :=
      heq_set ▸ mem_nonOne_of_ne1 M (xSeq_mem_allFinset M i) hi1
    have hne := xSeq_ne_abc h i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact ((hmem.resolve_left hne.1).resolve_left hne.2.1).resolve_left hne.2.2
  have hx : M.x = M.d := by simpa using hxSeq_eq_d 0 (by simpa using h.x_ne_one)
  have hy : M.y = M.d := by simpa using hxSeq_eq_d 1 (by simpa using h.y_ne_one)
  have hu : M.u = M.d := by simpa using hxSeq_eq_d 3 (by simpa using h.u_ne_one)
  have hv : M.v = M.d := by simpa using hxSeq_eq_d 4 (by simpa using h.v_ne_one)
  have hc_d2 : M.c = M.d ^ 2 := by rw [h.c_eq_def, ← hde, hf1]; ring
  have hc_prod : M.c = M.d ^ 4 * (M.z * M.w) := by rw [h.c_eq_xyzuvw, hx, hy, hu, hv]; ring
  have hd2 := h.two_le_d
  have hd4 := Nat.le_mul_of_pos_right (M.d ^ 4) (Nat.mul_pos h.one_le_z h.one_le_w)
  have hgt : M.d ^ 2 < M.d ^ 4 := by
    calc
      M.d ^ 2 = M.d ^ 2 * 1 := (mul_one _).symm
      _ < M.d ^ 2 * M.d ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      _ = M.d ^ 4 := by ring
  omega

/-- Tail forbidden configurations with `a ≠ b`, `d = e`, and `f = 1` appear with probability
tending to `0` as `n → ∞`. -/
theorem tendsto_zero_case3_2 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        (IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d = M.e ∧ M.f = 1) ∧
          (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0) := by
  classical
  let C (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun c ↦ ∃ d : ℕ, c = d ^ 2
  refine tailZero_iff.mp (tailZero_of_c_mem hp zero_le_one (C := C) (B := 1) (α := 1 / 2)
    (k := 0) (s₀ := 5) (by norm_num) (by omega) (Eventually.of_forall fun n ↦ ⟨?_, ?_, ?_⟩))
  · exact fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  · simpa using card_squares_Icc_le (C n) fun c hc ↦ Finset.mem_filter.mp hc
  · rintro M ⟨hTM, hab, hde, hf1⟩
    exact ⟨hTM, five_le_effectiveSize_of_case3_2 hTM hab hde hf1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_c, hTM.c_le_n⟩,
        M.d, by rw [hTM.c_eq_def, ← hde, hf1]; ring⟩⟩

/-! ### 3. Tuple permutation helpers, red-factor symmetries, and Case 3.3 -/

private lemma isTailForbiddenTuple_of_perm {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) (M' : ForbiddenTuple)
    (hmult : M'.c = M'.a * M'.b ∧ M'.a * M'.b = M'.d * M'.e * M'.f ∧
      M'.a = M'.x * M'.y * M'.z ∧ M'.b = M'.u * M'.v * M'.w)
    (hc : M'.c = M.c) (hab : (M'.a = M.a ∧ M'.b = M.b) ∨ (M'.a = M.b ∧ M'.b = M.a))
    (hraw : baseRaw M' = baseRaw M)
    (hne1 : M'.d ≠ 1 ∧ M'.e ≠ 1 ∧ M'.x ≠ 1 ∧ M'.y ≠ 1 ∧ M'.u ≠ 1 ∧ M'.v ≠ 1) :
    IsTailForbiddenTuple n M' ∧ M'.nonOneFinset = M.nonOneFinset := by
  have hall : M'.allFinset = M.allFinset := by
    rw [allFinset_eq_insert_baseRaw, allFinset_eq_insert_baseRaw, hc, hraw]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Finset.insert_comm]
  have hno : M'.nonOneFinset = M.nonOneFinset := by
    rw [ForbiddenTuple.nonOneFinset_def, ForbiddenTuple.nonOneFinset_def, hall]
  have hbase : M'.baseSet = M.baseSet := by
    rw [ForbiddenTuple.baseSet_def, ForbiddenTuple.baseSet_def, ← baseRaw_def, ← baseRaw_def, hraw]
  have hmemS : ∀ {k : ℕ}, k ∈ M'.allFinset → k ≠ 1 →
      k ∈ (Finset.Icc 1 n : Set ℕ) ∩ {m : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (m : ℝ)} :=
    fun hk hk1 ↦ h.mem_tail_of_mem_nonOneFinset (hno ▸ mem_nonOne_of_ne1 M' hk hk1)
  have hcond1 : ∀ {k : ℕ}, k ∈ M'.allFinset →
      k ∈ (Finset.Icc 1 n : Set ℕ) ∩ {m : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (m : ℝ)} ∨ k = 1 :=
    fun {k} hk ↦ (eq_or_ne k 1).symm.imp_left (hmemS hk)
  obtain ⟨ha1, hb1⟩ : M'.a ≠ 1 ∧ M'.b ≠ 1 :=
    hab.elim (fun ⟨e1, e2⟩ ↦ ⟨e1 ▸ h.a_ne_one, e2 ▸ h.b_ne_one⟩)
      (fun ⟨e1, e2⟩ ↦ ⟨e1 ▸ h.b_ne_one, e2 ▸ h.a_ne_one⟩)
  obtain ⟨ha_not, hb_not⟩ : M'.a ∉ insert M'.c (baseRaw M') ∧ M'.b ∉ insert M'.c (baseRaw M') := by
    rw [hc, hraw, ← cdef_eq_insert_baseRaw]
    exact hab.elim (fun ⟨e1, e2⟩ ↦ ⟨e1 ▸ h.a_notMem, e2 ▸ h.b_notMem⟩)
      (fun ⟨e1, e2⟩ ↦ ⟨e1 ▸ h.b_notMem, e2 ▸ h.a_notMem⟩)
  refine ⟨isTailForbiddenTuple_iff.mpr (isForbiddenConfig_iff.mpr ⟨hmult, ?_, ?_, ?_⟩), hno⟩
  · exact ⟨hmemS (by simp) ha1, hmemS (by simp) hb1, hmemS (by simp) (hc ▸ h.c_ne_one),
      hmemS (by simp) hne1.1, hmemS (by simp) hne1.2.1, hmemS (by simp) hne1.2.2.1,
      hmemS (by simp) hne1.2.2.2.1, hmemS (by simp) hne1.2.2.2.2.1,
      hmemS (by simp) hne1.2.2.2.2.2, hcond1 (by simp), hcond1 (by simp), hcond1 (by simp)⟩
  · rw [cdef_eq_insert_baseRaw]; exact ⟨ha_not, hb_not⟩
  · rw [hbase]; exact ⟨h.disjoint_baseSet_prod2, h.disjoint_baseSet_prod3⟩

private lemma countEqX_of_equiv {M M' : ForbiddenTuple} (σ : Fin 6 ≃ Fin 6)
    (hseq : ∀ i : Fin 6, M'.xSeq i = M.xSeq (σ i)) (w : ℕ) :
    countEqX M' w = countEqX M w := by
  rw [countEqX_def, countEqX_def]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hseq i).symm.trans (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hseq _).trans ((congrArg M.xSeq (σ.apply_symm_apply j)).trans
        (Finset.mem_filter.mp hj).2)⟩, σ.apply_symm_apply j⟩)

private def swapAB (M : ForbiddenTuple) : ForbiddenTuple :=
  ⟨M.b, M.a, M.c, M.d, M.e, M.f, M.u, M.v, M.w, M.x, M.y, M.z⟩

private lemma swapAB_props {n : ℕ} {M : ForbiddenTuple} (hc : isTailForbiddenGroup3Core n M) :
    isTailForbiddenGroup3Core n (swapAB M) ∧
      (swapAB M).d = M.d ∧ (swapAB M).f = M.f ∧ (swapAB M).x = M.u ∧ (swapAB M).u = M.x ∧
      (swapAB M).nonOneFinset = M.nonOneFinset ∧
      ∀ w : ℕ, countEqX (swapAB M) w = countEqX M w := by
  obtain ⟨h, hab, hde, hdf, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  have hraw : baseRaw (swapAB M) = baseRaw M :=
    Finset.Subset.antisymm (fun k hk ↦ by simp [baseRaw_def, swapAB] at hk ⊢; tauto)
      (fun k hk ↦ by simp [baseRaw_def, swapAB] at hk ⊢; tauto)
  obtain ⟨hTM', hno⟩ := isTailForbiddenTuple_of_perm h (swapAB M)
    ⟨by dsimp [swapAB]; rw [h.c_eq_ab, mul_comm], by dsimp [swapAB]; rw [mul_comm, h.ab_eq_def],
      h.b_eq_uvw, h.a_eq_xyz⟩ rfl (Or.inr ⟨rfl, rfl⟩) hraw
    ⟨h.d_ne_one, h.e_ne_one, h.u_ne_one, h.v_ne_one, h.x_ne_one, h.y_ne_one⟩
  let σ : Fin 6 ≃ Fin 6 := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2],
    by rw [Function.LeftInverse, forall_fin6]; decide,
    by rw [Function.RightInverse, Function.LeftInverse, forall_fin6]; decide⟩
  exact ⟨isTailForbiddenGroup3Core_iff.mpr ⟨hTM', hab.symm, hde, hdf, hf1⟩,
    rfl, rfl, rfl, rfl, hno, countEqX_of_equiv σ (by rw [forall_fin6]; simp [σ, swapAB])⟩

private lemma exists_core_x_eq {n : ℕ} {M : ForbiddenTuple} (hc : isTailForbiddenGroup3Core n M)
    {v : ℕ} (hv1 : v ≠ 1) (hcnt : 1 ≤ countEqX M v) :
    ∃ M' : ForbiddenTuple,
      isTailForbiddenGroup3Core n M' ∧ M'.d = M.d ∧ M'.f = M.f ∧ M'.x = v ∧
        M'.nonOneFinset = M.nonOneFinset ∧ ∀ w : ℕ, countEqX M' w = countEqX M w := by
  have hxyz_step : ∀ {N : ForbiddenTuple}, isTailForbiddenGroup3Core n N →
      N.x = v ∨ N.y = v ∨ N.z = v →
      ∃ M', isTailForbiddenGroup3Core n M' ∧ M'.d = N.d ∧ M'.f = N.f ∧ M'.x = v ∧
        M'.nonOneFinset = N.nonOneFinset ∧ ∀ w, countEqX M' w = countEqX N w := by
    intro N hcN hor3
    obtain ⟨hN, hab, hde, hdf, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hcN
    rcases hor3 with hx | hy | hz
    · exact ⟨N, hcN, rfl, rfl, hx, rfl, fun _ ↦ rfl⟩
    · let M' : ForbiddenTuple := ⟨N.a, N.b, N.c, N.d, N.e, N.f, N.y, N.x, N.z, N.u, N.v, N.w⟩
      have hraw : baseRaw M' = baseRaw N :=
        Finset.Subset.antisymm (fun k hk ↦ by simp [baseRaw_def, M'] at hk ⊢; tauto)
          (fun k hk ↦ by simp [baseRaw_def, M'] at hk ⊢; tauto)
      obtain ⟨hTM', hno⟩ := isTailForbiddenTuple_of_perm hN M'
        ⟨hN.c_eq_ab, hN.ab_eq_def, by dsimp [M']; rw [hN.a_eq_xyz]; ring, hN.b_eq_uvw⟩
        rfl (Or.inl ⟨rfl, rfl⟩) hraw
        ⟨hN.d_ne_one, hN.e_ne_one, hN.y_ne_one, hN.x_ne_one, hN.u_ne_one, hN.v_ne_one⟩
      exact ⟨M', isTailForbiddenGroup3Core_iff.mpr ⟨hTM', hab, hde, hdf, hf1⟩, rfl, rfl, hy, hno,
        countEqX_of_equiv (Equiv.swap 0 1) (by rw [forall_fin6]; simp [M', Equiv.swap_apply_def])⟩
    · let M' : ForbiddenTuple := ⟨N.a, N.b, N.c, N.d, N.e, N.f, N.z, N.y, N.x, N.u, N.v, N.w⟩
      have hraw : baseRaw M' = baseRaw N :=
        Finset.Subset.antisymm (fun k hk ↦ by simp [baseRaw_def, M'] at hk ⊢; tauto)
          (fun k hk ↦ by simp [baseRaw_def, M'] at hk ⊢; tauto)
      obtain ⟨hTM', hno⟩ := isTailForbiddenTuple_of_perm hN M'
        ⟨hN.c_eq_ab, hN.ab_eq_def, by dsimp [M']; rw [hN.a_eq_xyz]; ring, hN.b_eq_uvw⟩
        rfl (Or.inl ⟨rfl, rfl⟩) hraw
        ⟨hN.d_ne_one, hN.e_ne_one, fun e ↦ hv1 (hz.symm.trans e),
          hN.y_ne_one, hN.u_ne_one, hN.v_ne_one⟩
      exact ⟨M', isTailForbiddenGroup3Core_iff.mpr ⟨hTM', hab, hde, hdf, hf1⟩, rfl, rfl, hz, hno,
        countEqX_of_equiv (Equiv.swap 0 2) (by rw [forall_fin6]; simp [M', Equiv.swap_apply_def])⟩
  have hor : (M.x = v ∨ M.y = v ∨ M.z = v) ∨ (M.u = v ∨ M.v = v ∨ M.w = v) := by
    have hex := one_le_countEqX_iff.mp hcnt
    rw [exists_fin6, ForbiddenTuple.xSeq_zero, ForbiddenTuple.xSeq_one, ForbiddenTuple.xSeq_two,
      ForbiddenTuple.xSeq_three, ForbiddenTuple.xSeq_four, ForbiddenTuple.xSeq_five] at hex
    tauto
  rcases hor with hleft | hright
  · exact hxyz_step hc hleft
  · obtain ⟨hc1, hd1, hf1, _, _, hno1, hcnt1⟩ := swapAB_props hc
    obtain ⟨M', hc2, hd2, hf2, hx2, hno2, hcnt2⟩ := hxyz_step hc1 hright
    exact ⟨M', hc2, hd2.trans hd1, hf2.trans hf1, hx2, hno2.trans hno1,
      fun w ↦ (hcnt2 w).trans (hcnt1 w)⟩

private lemma exists_core_u_eq {n : ℕ} {M : ForbiddenTuple} (hc : isTailForbiddenGroup3Core n M)
    {v : ℕ} (hv1 : v ≠ 1) (hcnt : 1 ≤ countEqX M v) :
    ∃ M' : ForbiddenTuple,
      isTailForbiddenGroup3Core n M' ∧ M'.d = M.d ∧ M'.f = M.f ∧ M'.u = v ∧
        M'.nonOneFinset = M.nonOneFinset ∧ ∀ w : ℕ, countEqX M' w = countEqX M w := by
  obtain ⟨M₁, hc₁, hd₁, hf₁, hx₁, hno₁, hcnt₁⟩ := exists_core_x_eq hc hv1 hcnt
  obtain ⟨hc₂, hd₂, hf₂, _, hu₂, hno₂, hcnt₂⟩ := swapAB_props hc₁
  exact ⟨swapAB M₁, hc₂, hd₂.trans hd₁, hf₂.trans hf₁, hu₂.trans hx₁,
    hno₂.trans hno₁, fun w ↦ (hcnt₂ w).trans (hcnt₁ w)⟩

private lemma tailZero_case3_3 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 0 ∧ countEqX M M.f = 0 := by
  rw [tailZero_iff]
  refine macro_tail_bound hp _ (Eventually.of_forall fun n M ⟨hc, hmd, hmf⟩ ↦ ?_)
  obtain ⟨h, -, hde, -, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  have heff := effectiveSize_eq_add_image_sdiff (S := {M.a, M.b, M.c, M.d, M.f}) (seq := M.xSeq)
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact h.a_ne_one
      · exact h.b_ne_one
      · exact h.c_ne_one
      · exact h.d_ne_one
      · exact hf1)
    (by
      rw [ForbiddenTuple.allFinset_def, image_xSeq_eq, ← hde]
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp)
    (fun i hm ↦ by
      have hne := xSeq_ne_abc h i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact ((((hm.resolve_left hne.1).resolve_left hne.2.1).resolve_left hne.2.2).resolve_left
        (countEqX_eq_zero_iff.mp hmd i)) |> (countEqX_eq_zero_iff.mp hmf i))
  rw [(core_card_abcdf hc).1, ← ForbiddenTuple.xDistinctNonOneCount_def] at heff
  have hle := M.xDistinctNonOneCount_le_xNonOneCount
  have h4 := h.four_le_xNonOneCount
  rw [heff, ForbiddenTuple.repCount_def]
  exact ⟨h, by omega⟩

/-! ### 4. Case 3.4 (`m_d = 0, m_f ≥ 1`) -/

private lemma tailZero_case3_4a_small {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 0 ∧ M.effectiveSize < 6 := by
  classical
  let C (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun c ↦
    ∃ q e : ℕ, 2 ≤ q ∧ 4 ≤ e ∧ c = q ^ e
  refine tailZero_of_c_mem hp (by positivity) (C := C) (B := 2) (α := 1 / 4) (k := 0) (s₀ := 5)
    (by norm_num) (by omega) ?_
  filter_upwards [eventually_card_perfectPow_ge_four_Icc_le] with n hC_bound
  refine ⟨fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
    by simpa using hC_bound (C n) fun c hc ↦ Finset.mem_filter.mp hc, ?_⟩
  rintro M ⟨hc, hmd, hlt6⟩
  obtain ⟨hTM, -⟩ := isTailForbiddenGroup3Core_iff.mp hc
  obtain ⟨hcard5, hsub5, h5_le⟩ := core_card_abcdf hc
  have heq5 := Finset.eq_of_subset_of_card_le hsub5
    (by rw [← ForbiddenTuple.effectiveSize_def]; omega)
  have hxSeq_eq_f : ∀ i : Fin 6, M.xSeq i ≠ 1 → M.xSeq i = M.f := fun i hi1 ↦ by
    have hmem : M.xSeq i ∈ ({M.a, M.b, M.c, M.d, M.f} : Finset ℕ) :=
      heq5 ▸ mem_nonOne_of_ne1 M (xSeq_mem_allFinset M i) hi1
    have hne := xSeq_ne_abc hTM i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact (((hmem.resolve_left hne.1).resolve_left hne.2.1).resolve_left hne.2.2).resolve_left
      (countEqX_eq_zero_iff.mp hmd i)
  have hx : M.x = M.f := by simpa using hxSeq_eq_f 0 (by simpa using hTM.x_ne_one)
  have hy : M.y = M.f := by simpa using hxSeq_eq_f 1 (by simpa using hTM.y_ne_one)
  have hu : M.u = M.f := by simpa using hxSeq_eq_f 3 (by simpa using hTM.u_ne_one)
  have hv : M.v = M.f := by simpa using hxSeq_eq_f 4 (by simpa using hTM.v_ne_one)
  have hz_or : M.z = 1 ∨ M.z = M.f :=
    (eq_or_ne M.z 1).imp_right fun hz1 ↦ by simpa using hxSeq_eq_f 2 (by simpa using hz1)
  have hw_or : M.w = 1 ∨ M.w = M.f :=
    (eq_or_ne M.w 1).imp_right fun hw1 ↦ by simpa using hxSeq_eq_f 5 (by simpa using hw1)
  have hf2 : 2 ≤ M.f := (core_props hc).2.1
  refine ⟨hTM, h5_le, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_c, hTM.c_le_n⟩, ?_⟩⟩
  rcases hz_or with hz1 | hzf <;> rcases hw_or with hw1 | hwf
  · exact ⟨M.f, 4, hf2, le_rfl, by rw [hTM.c_eq_xyzuvw, hx, hy, hz1, hu, hv, hw1]; ring⟩
  · exact ⟨M.f, 5, hf2, by omega, by rw [hTM.c_eq_xyzuvw, hx, hy, hz1, hu, hv, hwf]; ring⟩
  · exact ⟨M.f, 5, hf2, by omega, by rw [hTM.c_eq_xyzuvw, hx, hy, hzf, hu, hv, hw1]; ring⟩
  · exact ⟨M.f, 6, hf2, by omega, by rw [hTM.c_eq_xyzuvw, hx, hy, hzf, hu, hv, hwf]; ring⟩

private lemma tailZero_case3_4a_large {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ (n : ℝ) ^ (3 / 9 : ℝ) ≤ (M.d : ℝ) ∧
        6 ≤ M.effectiveSize := by
  classical
  let e2 : Fin 2 → ℕ := ![2, 1]
  let F_df (n : ℕ) : Finset (Fin 2 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 n).filter fun a ↦
      (∀ i, 2 ≤ e2 i → (n : ℝ) ^ (3 / 9 : ℝ) ≤ (a i : ℝ)) ∧ ∏ i : Fin 2, a i ^ e2 i ≤ n
  let C (n : ℕ) : Finset ℕ := (F_df n).image fun a ↦ ∏ i : Fin 2, a i ^ e2 i
  refine tailZero_of_c_mem hp zero_le_one (C := C) (B := 1) (α := 2 / 3) (k := 2) (s₀ := 6)
    (by norm_num) (by omega) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine ⟨fun c hc ↦ by
      obtain ⟨_, ha, rfl⟩ := Finset.mem_image.mp hc; exact (Finset.mem_filter.mp ha).2.2,
    ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have ht : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 9 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hF := card_tuples_pow_le (n := n) ht e2 fun i ↦ by fin_cases i <;> decide
    have hsum_e2 : ∑ i : Fin 2, e2 i = 3 := by decide
    have hpow_eq : (n : ℝ) * ((n : ℝ) ^ (3 / 9 : ℝ)) ^ (((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) =
        (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hn_pos.le]; nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    exact (Nat.cast_le.mpr Finset.card_image_le).trans
      (hF.trans_eq (by rw [hsum_e2, hpow_eq, one_mul]))
  · rintro M ⟨hc, hd_ge, h6⟩
    obtain ⟨hTM, -⟩ := isTailForbiddenGroup3Core_iff.mp hc
    let a : Fin 2 → ℕ := ![M.d, M.f]
    have hprod : ∏ i : Fin 2, a i ^ e2 i = M.c := by
      simp [Fin.prod_univ_two, a, e2, (core_props hc).2.2.2.1]
    refine ⟨hTM, h6, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, hprod ▸ hTM.c_le_n⟩, hprod⟩⟩
    · fin_cases i
      · exact Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_d, hTM.d_lt_c.le.trans hTM.c_le_n⟩
      · exact Finset.mem_Icc.mpr ⟨hTM.one_le_f, hTM.f_le_n⟩
    · intro i hi; fin_cases i
      · exact hd_ge
      · simp [e2] at hi

private lemma tailZero_case3_4b_norm {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 0 ∧
        (M.d : ℝ) < (n : ℝ) ^ (3 / 9 : ℝ) ∧ M.x = M.f := by
  classical
  rw [tailZero_iff]
  let amb (n : ℕ) : Finset (Σ d : ℕ, Fin 5 → ℕ) :=
    (Finset.Icc 1 ⌊(n : ℝ) ^ (3 / 9 : ℝ)⌋₊).sigma fun d ↦
      if d ^ 2 ≤ n then Fintype.piFinset (fun _ : Fin 5 ↦ (d ^ 2).divisors) else ∅
  let ℱ (n : ℕ) : Finset (Finset ℕ) :=
    ((amb n).image fun dp ↦ ({dp.2 2 * dp.2 3 * dp.2 4, dp.1, dp.2 2} : Finset ℕ)).filter
      fun A ↦ A ⊆ Finset.Icc 1 n ∧ 3 ≤ #A
  refine tendsto_tail_finset_of_bound hp (C := 1) zero_le_one (α := 3 / 9) (s₀ := 3) (k := 5)
    (by norm_num) (by omega) (ℱ := ℱ) (Eventually.of_forall fun n ↦ ⟨?_, ?_, ?_⟩)
  · rintro S ⟨M, ⟨hc, hmd, hd_lt, hxf⟩, hMS⟩
    obtain ⟨hTM, -⟩ := isTailForbiddenGroup3Core_iff.mp hc
    obtain ⟨_, hf2, -, hc_eq, _⟩ := core_props hc
    have hyzuvw_d2 : M.y * M.z * M.u * M.v * M.w = M.d ^ 2 := by
      refine Nat.mul_left_cancel (by omega : 0 < M.f) ?_
      calc
        M.f * (M.y * M.z * M.u * M.v * M.w) = M.x * M.y * M.z * M.u * M.v * M.w := by rw [hxf]; ring
        _ = M.f * M.d ^ 2 := (hTM.c_eq_xyzuvw.symm.trans hc_eq).trans (mul_comm _ _)
    have hd2_le_n : M.d ^ 2 ≤ n :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < M.f)).trans (hc_eq ▸ hTM.c_le_n)
    have hd2_ne0 : M.d ^ 2 ≠ 0 := by have := hTM.two_le_d; positivity
    let A : Finset ℕ := {M.b, M.d, M.u}
    have hA_sub_no : A ⊆ M.nonOneFinset := by
      intro k hk; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact mem_nonOne_of_ne1 M (by simp) hTM.b_ne_one
      · exact mem_nonOne_of_ne1 M (by simp) hTM.d_ne_one
      · exact mem_nonOne_of_ne1 M (by simp) hTM.u_ne_one
    have hdu : M.d ≠ M.u := by
      have h3 := countEqX_eq_zero_iff.mp hmd 3; rw [ForbiddenTuple.xSeq_three] at h3; exact h3.symm
    have hb_not : M.b ∉ ({M.d, M.u} : Finset ℕ) := by
      intro hm
      have hb := hTM.b_notMem
      rw [cdef_eq_insert_baseRaw] at hb
      apply hb; apply Finset.mem_insert_of_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hbd | hbu
      · rw [hbd]; simp [baseRaw_def]
      · rw [hbu]; simp [baseRaw_def]
    let p5 : Fin 5 → ℕ := ![M.y, M.z, M.u, M.v, M.w]
    have hp_mem : ⟨M.d, p5⟩ ∈ amb n := by
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_d,
        Nat.le_floor hd_lt.le⟩, ?_⟩
      simp only [hd2_le_n, ↓reduceIte]; rw [Fintype.mem_piFinset, forall_fin5]; simp only [p5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨Nat.mem_divisors.mpr ⟨⟨M.z * M.u * M.v * M.w, by rw [← hyzuvw_d2]; ring⟩, hd2_ne0⟩,
        Nat.mem_divisors.mpr ⟨⟨M.y * M.u * M.v * M.w, by rw [← hyzuvw_d2]; ring⟩, hd2_ne0⟩,
        Nat.mem_divisors.mpr ⟨⟨M.y * M.z * M.v * M.w, by rw [← hyzuvw_d2]; ring⟩, hd2_ne0⟩,
        Nat.mem_divisors.mpr ⟨⟨M.y * M.z * M.u * M.w, by rw [← hyzuvw_d2]; ring⟩, hd2_ne0⟩,
        Nat.mem_divisors.mpr ⟨⟨M.y * M.z * M.u * M.v, by rw [← hyzuvw_d2]; ring⟩, hd2_ne0⟩⟩
    exact ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨M.d, p5⟩, hp_mem, by simp [A, p5, hTM.b_eq_uvw]⟩,
          fun k hk ↦ hTM.mem_Icc_of_mem_nonOneFinset (hA_sub_no hk),
          by rw [Finset.card_insert_of_notMem hb_not, Finset.card_pair hdu]⟩,
      (Finset.coe_subset.mpr hA_sub_no).trans hMS⟩
  · exact fun _ hA ↦ ⟨Finset.coe_subset.mpr (Finset.mem_filter.mp hA).2.1,
      (Finset.mem_filter.mp hA).2.2⟩
  · have hamb_nat : #(amb n) ≤ ⌊(n : ℝ) ^ (3 / 9 : ℝ)⌋₊ * (maxDivisors n) ^ 5 := by
      calc
        #(amb n) ≤ ∑ _d ∈ Finset.Icc 1 ⌊(n : ℝ) ^ (3 / 9 : ℝ)⌋₊, (maxDivisors n) ^ 5 := by
          rw [Finset.card_sigma]; refine Finset.sum_le_sum fun d hd ↦ ?_
          split_ifs with hd2
          · simp only [Fintype.card_piFinset_const]
            exact Nat.pow_le_pow_left
              (card_divisors_le_maxDivisors (Nat.one_le_pow 2 d (Finset.mem_Icc.mp hd).1) hd2) 5
          · simp
        _ = ⌊(n : ℝ) ^ (3 / 9 : ℝ)⌋₊ * (maxDivisors n) ^ 5 := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    have hℱ_nat := (Finset.card_filter_le
      ((amb n).image fun dp ↦ ({dp.2 2 * dp.2 3 * dp.2 4, dp.1, dp.2 2} : Finset ℕ))
      (fun A : Finset ℕ ↦ A ⊆ Finset.Icc 1 n ∧ 3 ≤ #A)).trans
      (Finset.card_image_le.trans hamb_nat)
    exact (Nat.cast_le.mpr hℱ_nat).trans (by
      push_cast; rw [one_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))

private lemma tailZero_case3_4 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 0 ∧ 1 ≤ countEqX M M.f := by
  have h34a := tailZero_or (tailZero_case3_4a_large hp) (tailZero_case3_4a_small hp)
    (Eventually.of_forall fun _ M
      (h : isTailForbiddenGroup3Core _ M ∧ countEqX M M.d = 0 ∧
        (_ : ℝ) ^ (3 / 9 : ℝ) ≤ (M.d : ℝ)) ↦
      (le_or_gt 6 M.effectiveSize).imp (⟨h.1, h.2.2, ·⟩) (⟨h.1, h.2.1, ·⟩))
  have h34b : tailZero p fun n M ↦ isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 0 ∧
      1 ≤ countEqX M M.f ∧ (M.d : ℝ) < (n : ℝ) ^ (3 / 9 : ℝ) := by
    refine tailZero_of_map (tailZero_case3_4b_norm hp)
      (Eventually.of_forall fun n M ⟨hc, hmd, hmf, hd_lt⟩ ↦ ?_)
    obtain ⟨M', hc', hd', hf', hx', hno', hcnt'⟩ :=
      exists_core_x_eq hc (isTailForbiddenGroup3Core_iff.mp hc).2.2.2.2 hmf
    exact ⟨M', ⟨hc', by rw [hd', hcnt', hmd], by rwa [hd'], hx'.trans hf'.symm⟩, hno'⟩
  exact tailZero_or h34a h34b (Eventually.of_forall fun n M ⟨hc, hmd, hmf⟩ ↦
    (le_or_gt ((n : ℝ) ^ (3 / 9 : ℝ)) (M.d : ℝ)).imp (⟨hc, hmd, ·⟩) (⟨hc, hmd, hmf, ·⟩))

/-! ### 5. Case 3.5 (`m_d = 1, m_f = 0`) -/

private def fiveSeq (M : ForbiddenTuple) : Fin 5 → ℕ := ![M.x, M.y, M.z, M.v, M.w]

private lemma fiveSeq_def (M : ForbiddenTuple) : fiveSeq M = ![M.x, M.y, M.z, M.v, M.w] := rfl

private def case35ParamPred (q : ℕ × ℕ) (n : ℕ) (M : ForbiddenTuple) : Prop :=
  isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 1 ∧ countEqX M M.f = 0 ∧ M.u = M.d ∧
    #{j : Fin 5 | fiveSeq M j ≠ 1} = q.1 ∧ #((Finset.univ.image (fiveSeq M)) \ {1}) = q.2

private lemma case35ParamPred_iff {q : ℕ × ℕ} {n : ℕ} {M : ForbiddenTuple} :
    case35ParamPred q n M ↔
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 1 ∧ countEqX M M.f = 0 ∧ M.u = M.d ∧
        #{j : Fin 5 | fiveSeq M j ≠ 1} = q.1 ∧
        #((Finset.univ.image (fiveSeq M)) \ {1}) = q.2 := Iff.rfl

private lemma case35_effectiveSize_and_prod {n : ℕ} {M : ForbiddenTuple}
    (hc : isTailForbiddenGroup3Core n M) (hmd : countEqX M M.d = 1) (hmf : countEqX M M.f = 0)
    (hud : M.u = M.d) :
    ∏ j : Fin 5, fiveSeq M j = M.d * M.f ∧
      M.d * M.f ≤ ⌊(n : ℝ) ^ (8 / 9 : ℝ)⌋₊ ∧
      M.effectiveSize = 5 + #((Finset.univ.image (fiveSeq M)) \ {1}) ∧
      3 ≤ #{j : Fin 5 | fiveSeq M j ≠ 1} ∧
      #((Finset.univ.image (fiveSeq M)) \ {1}) ≤ #{j : Fin 5 | fiveSeq M j ≠ 1} ∧
      1 ≤ #((Finset.univ.image (fiveSeq M)) \ {1}) := by
  obtain ⟨h, -, hde, -, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  obtain ⟨_, _, _, hc_eq, _⟩ := core_props hc
  have hprod5 : ∏ j : Fin 5, fiveSeq M j = M.d * M.f := by
    refine Nat.mul_left_cancel (by have := h.two_le_d; omega : 0 < M.d) ?_
    rw [fiveSeq_def, Fin.prod_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      M.d * (M.x * M.y * M.z * M.v * M.w)
          = M.x * M.y * M.z * M.u * M.v * M.w := by rw [hud]; ring
      _ = M.d * (M.d * M.f) := (h.c_eq_xyzuvw.symm.trans hc_eq).trans (by ring)
  have hdf_le : M.d * M.f ≤ ⌊(n : ℝ) ^ (8 / 9 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h.one_le_n
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hn_pos (1 / 9 : ℝ))
    calc
      (n : ℝ) ^ (1 / 9 : ℝ) * ((M.d * M.f : ℕ) : ℝ)
          ≤ (M.d : ℝ) * ((M.d * M.f : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h.d_rpow_lt.le (Nat.cast_nonneg _)
      _ = (M.c : ℝ) := by rw [hc_eq]; push_cast; ring
      _ ≤ (n : ℝ) := Nat.cast_le.mpr h.c_le_n
      _ = (n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (8 / 9 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  let emb5 : Fin 5 → Fin 6 := ![0, 1, 2, 4, 5]
  have hemb_eq : ∀ j : Fin 5, M.xSeq (emb5 j) = fiveSeq M j := by
    rw [forall_fin5, fiveSeq_def]; simp [emb5]
  have h5_ne_d : ∀ j : Fin 5, fiveSeq M j ≠ M.d := fun j hj ↦ by
    have hne3 : emb5 j ≠ 3 := by fin_cases j <;> decide
    have hsub2 : ({3, emb5 j} : Finset (Fin 6)) ⊆
        Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i = M.d := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hi.elim (fun e ↦ e ▸ M.xSeq_three.trans hud) (fun e ↦ e ▸ (hemb_eq j).trans hj)⟩
    have h2 : 2 ≤ countEqX M M.d := by
      rw [countEqX_def]; exact (Finset.card_pair hne3.symm) ▸ Finset.card_le_card hsub2
    omega
  have himg5 : Finset.univ.image (fiveSeq M) = {M.x, M.y, M.z, M.v, M.w} := by
    ext k; simp [fiveSeq_def, exists_fin5, eq_comm]
  have heff := effectiveSize_eq_add_image_sdiff (S := {M.a, M.b, M.c, M.d, M.f}) (seq := fiveSeq M)
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact h.a_ne_one
      · exact h.b_ne_one
      · exact h.c_ne_one
      · exact h.d_ne_one
      · exact hf1)
    (by
      rw [ForbiddenTuple.allFinset_def, himg5, ← hde, hud]
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) <;> simp)
    (fun j hm ↦ by
      have hne := hemb_eq j ▸ xSeq_ne_abc h (emb5 j)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact ((((hm.resolve_left hne.1).resolve_left hne.2.1).resolve_left hne.2.2).resolve_left
        (h5_ne_d j)) |> (hemb_eq j ▸ countEqX_eq_zero_iff.mp hmf (emb5 j)))
  rw [(core_card_abcdf hc).1] at heff
  have hr1_ge3 : 3 ≤ #{j : Fin 5 | fiveSeq M j ≠ 1} := by
    have hsub3 : ({0, 1, 3} : Finset (Fin 5)) ⊆
        Finset.univ.filter fun j : Fin 5 ↦ fiveSeq M j ≠ 1 := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl
      · simpa [fiveSeq_def] using h.x_ne_one
      · simpa [fiveSeq_def] using h.y_ne_one
      · simpa [fiveSeq_def] using h.v_ne_one
    exact (by decide : #({0, 1, 3} : Finset (Fin 5)) = 3) ▸ Finset.card_le_card hsub3
  have hr2_le_r1 : #((Finset.univ.image (fiveSeq M)) \ {1}) ≤ #{j : Fin 5 | fiveSeq M j ≠ 1} := by
    refine (Finset.card_le_card
      (t := (Finset.univ.filter fun j : Fin 5 ↦ fiveSeq M j ≠ 1).image (fiveSeq M))
      fun k hk ↦ ?_).trans Finset.card_image_le
    obtain ⟨⟨j, -, rfl⟩, hk1⟩ := (Finset.mem_sdiff.mp hk).imp Finset.mem_image.mp id
    exact Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mp hk1⟩)
  exact ⟨hprod5, hdf_le, heff, hr1_ge3, hr2_le_r1,
    Finset.card_pos.mpr ⟨M.x, Finset.mem_sdiff.mpr
      ⟨himg5 ▸ by simp, Finset.notMem_singleton.mpr h.x_ne_one⟩⟩⟩

private lemma card_case35Param_le (n : ℕ) (hn : 1 ≤ n) (q : ℕ × ℕ) :
    (#(tailForbiddenFilter n fun M ↦ case35ParamPred q n M) : ℝ) ≤
      ((6 ^ 5 : ℕ) : ℝ) * (n : ℝ) ^ ((8 + (q.2 : ℝ) - (q.1 : ℝ)) / 9) *
        (maxDivisors n : ℝ) ^ (q.2 + 2) := by
  classical
  let N : ℕ := ⌊(n : ℝ) ^ (8 / 9 : ℝ)⌋₊
  let ℱ := tailForbiddenFilter n fun M ↦ case35ParamPred q n M
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNn : N ≤ n := (Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le h1n
    (by norm_num)).trans_eq (Real.rpow_one _))).trans_eq (Nat.floor_natCast n)
  let G5 := (Fintype.piFinset fun _ : Fin 5 ↦ Finset.Icc 1 n).filter fun g ↦
    (∀ j, g j = 1 ∨ (n : ℝ) ^ (1 / 9 : ℝ) ≤ (g j : ℝ)) ∧
    #{j : Fin 5 | g j ≠ 1} = q.1 ∧ #((Finset.univ.image g) \ {1}) = q.2 ∧ ∏ j : Fin 5, g j ≤ N
  let amb : Finset (Σ g : Fin 5 → ℕ, ℕ × ℕ) :=
    G5.sigma fun g ↦ (∏ j : Fin 5, g j).divisors ×ˢ (∏ j : Fin 5, g j).divisors
  let emb : ForbiddenTuple → Σ g : Fin 5 → ℕ, ℕ × ℕ := fun M ↦ ⟨fiveSeq M, (M.d, M.f)⟩
  have hmaps : Set.MapsTo emb (ℱ : Set ForbiddenTuple) (amb : Set (Σ g : Fin 5 → ℕ, ℕ × ℕ)) := by
    intro M hM
    obtain ⟨hTM, hP⟩ := mem_tailForbiddenFilter.mp hM
    obtain ⟨hc, hmd, hmf, hud, hr1, hr2⟩ := case35ParamPred_iff.mp hP
    obtain ⟨hprod5, hdf_le, -⟩ := case35_effectiveSize_and_prod hc hmd hmf hud
    have hdf0 : M.d * M.f ≠ 0 := by have := hTM.two_le_d; have := (core_props hc).2.1; positivity
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, hr1, hr2, hprod5.trans_le hdf_le⟩,
      Finset.mem_product.mpr ⟨hprod5 ▸ Nat.mem_divisors.mpr ⟨⟨M.f, rfl⟩, hdf0⟩,
        hprod5 ▸ Nat.mem_divisors.mpr ⟨⟨M.d, mul_comm _ _⟩, hdf0⟩⟩⟩
    · rw [Fintype.mem_piFinset, forall_fin5]; dsimp only [emb]; rw [fiveSeq_def]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_x, hTM.x_lt_c.le.trans hTM.c_le_n⟩,
        Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_y, hTM.y_lt_c.le.trans hTM.c_le_n⟩,
        Finset.mem_Icc.mpr ⟨hTM.one_le_z, hTM.z_le_n⟩,
        Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hTM.two_le_v, hTM.v_lt_c.le.trans hTM.c_le_n⟩,
        Finset.mem_Icc.mpr ⟨hTM.one_le_w, hTM.w_le_n⟩⟩
    · rw [forall_fin5]; dsimp only [emb]; rw [fiveSeq_def]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨Or.inr (hTM.rpow_lt_of_mem_nonOneFinset
          (mem_nonOne_of_ne1 M (by simp) hTM.x_ne_one)).le,
        Or.inr (hTM.rpow_lt_of_mem_nonOneFinset (mem_nonOne_of_ne1 M (by simp) hTM.y_ne_one)).le,
        hTM.z_cond.elim (fun h ↦ Or.inr h.2.le) Or.inl,
        Or.inr (hTM.rpow_lt_of_mem_nonOneFinset (mem_nonOne_of_ne1 M (by simp) hTM.v_ne_one)).le,
        hTM.w_cond.elim (fun h ↦ Or.inr h.2.le) Or.inl⟩
  have hinj : Set.InjOn emb (ℱ : Set ForbiddenTuple) := fun M₁ hM₁ M₂ hM₂ heq ↦ by
    obtain ⟨hT₁, hP₁⟩ := mem_tailForbiddenFilter.mp hM₁
    obtain ⟨hT₂, hP₂⟩ := mem_tailForbiddenFilter.mp hM₂
    obtain ⟨hc₁, -, -, hud₁, -⟩ := case35ParamPred_iff.mp hP₁
    obtain ⟨hc₂, -, -, hud₂, -⟩ := case35ParamPred_iff.mp hP₂
    have hseq : fiveSeq M₁ = fiveSeq M₂ := congrArg Sigma.fst heq
    have hdf : (M₁.d, M₁.f) = (M₂.d, M₂.f) := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hx : M₁.x = M₂.x := by simpa [fiveSeq_def] using congrFun hseq 0
    have hy : M₁.y = M₂.y := by simpa [fiveSeq_def] using congrFun hseq 1
    have hz : M₁.z = M₂.z := by simpa [fiveSeq_def] using congrFun hseq 2
    have hv : M₁.v = M₂.v := by simpa [fiveSeq_def] using congrFun hseq 3
    have hw : M₁.w = M₂.w := by simpa [fiveSeq_def] using congrFun hseq 4
    have hd : M₁.d = M₂.d := congrArg Prod.fst hdf
    have hf : M₁.f = M₂.f := congrArg Prod.snd hdf
    have he : M₁.e = M₂.e := (isTailForbiddenGroup3Core_iff.mp hc₁).2.2.1.symm.trans
      (hd.trans (isTailForbiddenGroup3Core_iff.mp hc₂).2.2.1)
    have hu : M₁.u = M₂.u := hud₁.trans (hd.trans hud₂.symm)
    have ha : M₁.a = M₂.a := by rw [hT₁.a_eq_xyz, hT₂.a_eq_xyz, hx, hy, hz]
    have hb : M₁.b = M₂.b := by rw [hT₁.b_eq_uvw, hT₂.b_eq_uvw, hu, hv, hw]
    have hc_eq : M₁.c = M₂.c := by rw [hT₁.c_eq_ab, hT₂.c_eq_ab, ha, hb]
    ext <;> assumption
  have hamb_nat : #amb ≤ #G5 * (maxDivisors n) ^ 2 := by
    calc
      #amb ≤ ∑ _g ∈ G5, (maxDivisors n) ^ 2 := by
        rw [Finset.card_sigma]; refine Finset.sum_le_sum fun g hg ↦ ?_
        rw [Finset.card_product, ← sq]
        obtain ⟨hg_icc, -, -, -, hg_prod⟩ := Finset.mem_filter.mp hg
        exact Nat.pow_le_pow_left (card_divisors_le_maxDivisors
          (Finset.one_le_prod fun j _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hg_icc j)).1)
          (hg_prod.trans hNn)) 2
      _ = #G5 * (maxDivisors n) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have ht1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Real.one_le_rpow h1n (by norm_num)
  have hG5 := card_fin_tuples_of_counts_le (m := 5) (n := n) (N := N) hNn ht1 q.1 q.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_rpow : (N : ℝ) ≤ (n : ℝ) ^ (8 / 9 : ℝ) := Nat.floor_le (by positivity)
  have hpow_eq : (n : ℝ) ^ (8 / 9 : ℝ) * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ ((q.2 : ℝ) - (q.1 : ℝ)) =
      (n : ℝ) ^ ((8 + (q.2 : ℝ) - (q.1 : ℝ)) / 9) := by
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  calc
    (#ℱ : ℝ) ≤ (#G5 : ℝ) * (maxDivisors n : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card_of_injOn emb hmaps hinj).trans hamb_nat
    _ ≤ ((((5 + 1 : ℕ) ^ 5 : ℕ) : ℝ) * (N : ℝ) *
          ((n : ℝ) ^ (1 / 9 : ℝ)) ^ ((q.2 : ℝ) - (q.1 : ℝ)) * (maxDivisors n : ℝ) ^ q.2) *
          (maxDivisors n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hG5 (by positivity)
    _ ≤ (((6 ^ 5 : ℕ) : ℝ) * (n : ℝ) ^ (8 / 9 : ℝ) *
          ((n : ℝ) ^ (1 / 9 : ℝ)) ^ ((q.2 : ℝ) - (q.1 : ℝ)) * (maxDivisors n : ℝ) ^ q.2) *
          (maxDivisors n : ℝ) ^ 2 := by
      rw [show (((5 + 1 : ℕ) ^ 5 : ℕ) : ℝ) = ((6 ^ 5 : ℕ) : ℝ) from rfl]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_rpow (by positivity))
          (by positivity)) (by positivity)) (by positivity)
    _ = ((6 ^ 5 : ℕ) : ℝ) * (n : ℝ) ^ ((8 + (q.2 : ℝ) - (q.1 : ℝ)) / 9) *
          (maxDivisors n : ℝ) ^ (q.2 + 2) := by rw [pow_add, ← hpow_eq]; ring

private lemma tailZero_case3_5 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 1 ∧ countEqX M M.f = 0 := by
  let P_norm (n : ℕ) (M : ForbiddenTuple) : Prop :=
    isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 1 ∧ countEqX M M.f = 0 ∧ M.u = M.d
  refine tailZero_of_map (Q := P_norm) ?_ (Eventually.of_forall fun n M ⟨hc, hmd, hmf⟩ ↦ by
    obtain ⟨M', hc', hd', hf', hu', hno', hcnt'⟩ :=
      exists_core_u_eq hc (isTailForbiddenGroup3Core_iff.mp hc).1.d_ne_one (by omega)
    exact ⟨M', ⟨hc', by rw [hd', hcnt', hmd], by rw [hf', hcnt', hmf], hu'.trans hd'.symm⟩, hno'⟩)
  rw [tailZero_iff]
  let params : Finset (ℕ × ℕ) := (Finset.Icc 3 5) ×ˢ (Finset.Icc 1 5)
  have hparam_tend : ∀ q ∈ params, Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0) := by
    intro q hq
    have hr1_ge3 : 3 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1
    refine tendsto_tail_tuple_of_bound hp (P := case35ParamPred q) (C := ((6 ^ 5 : ℕ) : ℝ))
      (by positivity) (α := (8 + (q.2 : ℝ) - (q.1 : ℝ)) / 9) (s₀ := 5 + q.2) (k := q.2 + 2)
      (by have : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hr1_ge3
          push_cast; linarith)
      (by omega) (ℱ := fun n ↦ tailForbiddenFilter n fun M ↦ case35ParamPred q n M) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine ⟨fun M hM ↦ mem_tailForbiddenFilter.mpr
        ⟨(isTailForbiddenGroup3Core_iff.mp (case35ParamPred_iff.mp hM).1).1, hM⟩,
      fun M hM ↦ ?_, card_case35Param_le n hn1 q⟩
    obtain ⟨hTM, hP⟩ := mem_tailForbiddenFilter.mp hM
    obtain ⟨hc, hmd, hmf, hud, _, hr2⟩ := case35ParamPred_iff.mp hP
    have heff := (case35_effectiveSize_and_prod hc hmd hmf hud).2.2.1
    exact ⟨hTM.nonOneFinset_subset_Icc, by omega⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_) (tendsto_finset_sum_zero' params hparam_tend)
  have hsub : {S : Set ℕ | ∃ M : ForbiddenTuple, P_norm n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ⊆
      ⋃ q ∈ params, {S : Set ℕ | ∃ M : ForbiddenTuple,
        case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} := by
    rintro S ⟨M, ⟨hc, hmd, hmf, hud⟩, hMS⟩
    obtain ⟨-, -, -, hr1_ge3, hr2_le_r1, hr2_ge1⟩ := case35_effectiveSize_and_prod hc hmd hmf hud
    have hr1_le5 : #{j : Fin 5 | fiveSeq M j ≠ 1} ≤ 5 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    let q0 : ℕ × ℕ := (#{j : Fin 5 | fiveSeq M j ≠ 1}, #((Finset.univ.image (fiveSeq M)) \ {1}))
    have hq0 : q0 ∈ params := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1_ge3, hr1_le5⟩,
        Finset.mem_Icc.mpr ⟨hr2_ge1, hr2_le_r1.trans hr1_le5⟩⟩
    exact Set.mem_iUnion.mpr ⟨q0, Set.mem_iUnion.mpr ⟨hq0,
      M, case35ParamPred_iff.mpr ⟨hc, hmd, hmf, hud, rfl, rfl⟩, hMS⟩⟩
  have hunion_le : (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      (⋃ q ∈ params, {S : Set ℕ | ∃ M : ForbiddenTuple,
        case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) ≤
      ∑ q ∈ params, (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} := by
    classical
    induction params using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      have hbi : (⋃ q ∈ Finset.cons a s ‹_›, {S : Set ℕ | ∃ M : ForbiddenTuple,
          case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) =
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            case35ParamPred a n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
            ⋃ q ∈ s, {S : Set ℕ | ∃ M : ForbiddenTuple,
              case35ParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} := by
        ext S; simp
      rw [hbi, Finset.sum_cons]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans hunion_le

/-! ### 6. Cases 3.6 (`m_d = 1, m_f ≥ 1`) and 3.7 (`m_d ≥ 2`) -/

private lemma four_nonOne_of_erase2_prod_mem_baseSet {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) {i₁ i₂ : Fin 6} (h12 : i₁ ≠ i₂) {t : ℕ}
    (ht : t ∈ M.baseSet) (hprod : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, M.xSeq i = t) :
    ∀ i ∈ (Finset.univ.erase i₁).erase i₂, M.xSeq i ≠ 1 := by
  let J : Finset (Fin 6) := (Finset.univ.erase i₁).erase i₂
  let J' : Finset (Fin 6) := J.filter fun i ↦ M.xSeq i ≠ 1
  have hJ_card : #J = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₁)]; simp
  have hprod_J' : ∏ i ∈ J', M.xSeq i = t := by
    rw [← hprod]
    change ∏ i ∈ J', M.xSeq i = ∏ i ∈ J, M.xSeq i
    refine Finset.prod_subset (Finset.filter_subset _ J) fun i hiJ hiJ' ↦ ?_
    simp only [J', Finset.mem_filter, hiJ, true_and, not_not] at hiJ'
    exact hiJ'
  have hmem_base : ∀ i ∈ J', M.xSeq i ∈ M.baseSet := fun i hi ↦ by
    have hall : ∀ k : Fin 6, M.xSeq k = M.x ∨ M.xSeq k = M.y ∨ M.xSeq k = M.z ∨
        M.xSeq k = M.d ∨ M.xSeq k = M.e ∨ M.xSeq k = M.f ∨
        M.xSeq k = M.u ∨ M.xSeq k = M.v ∨ M.xSeq k = M.w := by rw [forall_fin6]; simp
    exact ForbiddenTuple.mem_baseSet.mpr ⟨hall i, (Finset.mem_filter.mp hi).2⟩
  have hJ'_ge2 : 2 ≤ #J' := by
    let K : Finset (Fin 6) := {0, 1, 3, 4}
    have hK_sub : (K.erase i₁).erase i₂ ⊆ J' := fun i hi ↦ by
      obtain ⟨hi_ne2, hi_er1⟩ := Finset.mem_erase.mp hi
      obtain ⟨hi_ne1, hiK⟩ := Finset.mem_erase.mp hi_er1
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hi_ne2, Finset.mem_erase.mpr ⟨hi_ne1, Finset.mem_univ i⟩⟩, ?_⟩
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hiK
      rcases hiK with rfl | rfl | rfl | rfl
      · simpa using h.x_ne_one
      · simpa using h.y_ne_one
      · simpa using h.u_ne_one
      · simpa using h.v_ne_one
    have hK_card : #K = 4 := by decide
    have hc1 : #K - 1 ≤ #(K.erase i₁) := Finset.pred_card_le_card_erase
    have hc2 : #(K.erase i₁) - 1 ≤ #((K.erase i₁).erase i₂) := Finset.pred_card_le_card_erase
    have hc3 := Finset.card_le_card hK_sub
    omega
  have hJ'_le4 : #J' ≤ 4 := (Finset.card_filter_le _ _).trans_eq hJ_card
  have hJ'_ne2 : #J' ≠ 2 := fun h2 ↦ by
    obtain ⟨a, b, hab, hJ'_eq⟩ := Finset.card_eq_two.mp h2
    have ht_p2 : t ∈ finsetProd2 M.baseSet :=
      (by rw [← hprod_J', hJ'_eq, Finset.prod_pair hab] : M.xSeq a * M.xSeq b = t) ▸
        mul_mem_finsetProd2 (hmem_base a (by simp [hJ'_eq])) (hmem_base b (by simp [hJ'_eq]))
    exact Finset.disjoint_left.mp h.disjoint_baseSet_prod2 ht ht_p2
  have hJ'_ne3 : #J' ≠ 3 := fun h3 ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, hJ'_eq⟩ := Finset.card_eq_three.mp h3
    have habc_prod : M.xSeq a * M.xSeq b * M.xSeq c = t := by
      rw [← hprod_J', hJ'_eq, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc,
        ← mul_assoc]
    exact Finset.disjoint_left.mp h.disjoint_baseSet_prod3 ht (habc_prod ▸ mul_mem_finsetProd3
      (hmem_base a (by simp [hJ'_eq])) (hmem_base b (by simp [hJ'_eq]))
      (hmem_base c (by simp [hJ'_eq])))
  have heq : J' = J := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro i hi
  change i ∈ J at hi
  rw [← heq] at hi
  exact (Finset.mem_filter.mp hi).2

private lemma tailZero_case3_6 {p : ℕ → unitInterval} :
    tailZero p fun n M ↦
      isTailForbiddenGroup3Core n M ∧ countEqX M M.d = 1 ∧ 1 ≤ countEqX M M.f := by
  refine tailZero_of_false (Eventually.of_forall fun n M ⟨hc, hmd, hmf⟩ ↦ ?_)
  obtain ⟨h, -, -, hdf, _⟩ := isTailForbiddenGroup3Core_iff.mp hc
  obtain ⟨_, _, hf_rpow, hc_eq, hprod6⟩ := core_props hc
  obtain ⟨id_idx, hid⟩ := one_le_countEqX_iff.mp (by omega : 1 ≤ countEqX M M.d)
  obtain ⟨if_idx, hif⟩ := one_le_countEqX_iff.mp hmf
  have h12 : id_idx ≠ if_idx := fun heq ↦ hdf (hid ▸ heq ▸ hif)
  let J : Finset (Fin 6) := (Finset.univ.erase id_idx).erase if_idx
  have hif_mem : if_idx ∈ (Finset.univ : Finset (Fin 6)).erase id_idx :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ if_idx⟩
  have hJ_card : #J = 4 := by
    rw [Finset.card_erase_of_mem hif_mem, Finset.card_erase_of_mem (Finset.mem_univ id_idx)]; simp
  have hprod_d : ∏ i ∈ J, M.xSeq i = M.d := by
    refine Nat.mul_left_cancel
      (by have := h.two_le_d; have := (core_props hc).2.1; positivity : 0 < M.d * M.f) ?_
    calc
      (M.d * M.f) * ∏ i ∈ J, M.xSeq i
          = M.xSeq id_idx * (M.xSeq if_idx * ∏ i ∈ J, M.xSeq i) := by rw [hid, hif, mul_assoc]
      _ = ∏ i : Fin 6, M.xSeq i := by
        rw [Finset.mul_prod_erase _ _ hif_mem, Finset.mul_prod_erase _ _ (Finset.mem_univ id_idx)]
      _ = (M.d * M.f) * M.d := by rw [hprod6]; ring
  have hJ_ne1 := four_nonOne_of_erase2_prod_mem_baseSet h h12
    (ForbiddenTuple.mem_baseSet.mpr ⟨by simp, h.d_ne_one⟩) hprod_d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h.one_le_n
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #J)
  have hlt_i : ∀ i ∈ J, (n : ℝ) ^ (1 / 9 : ℝ) < (M.xSeq i : ℝ) := fun i hi ↦
    h.rpow_lt_of_mem_nonOneFinset (mem_nonOne_of_ne1 M (xSeq_mem_allFinset M i) (hJ_ne1 i hi))
  have hd_gt : (n : ℝ) ^ (4 / 9 : ℝ) < (M.d : ℝ) := by
    have her : insert i₀ (J.erase i₀) = J := Finset.insert_erase hi₀
    have hnot0 : i₀ ∉ J.erase i₀ := Finset.notMem_erase i₀ J
    have her3_card : #(J.erase i₀) = 3 := by rw [Finset.card_erase_of_mem hi₀, hJ_card]
    obtain ⟨j₁, j₂, j₃, h12', h13', h23', her3⟩ := Finset.card_eq_three.mp her3_card
    have hj₁ : j₁ ∈ J := Finset.mem_of_mem_erase (by rw [her3]; simp)
    have hj₂ : j₂ ∈ J := Finset.mem_of_mem_erase (by rw [her3]; simp)
    have hj₃ : j₃ ∈ J := Finset.mem_of_mem_erase (by rw [her3]; simp)
    have hJ_prod_eq : ∏ i ∈ J, (M.xSeq i : ℝ) =
        (M.xSeq i₀ : ℝ) * ((M.xSeq j₁ : ℝ) * ((M.xSeq j₂ : ℝ) * (M.xSeq j₃ : ℝ))) := by
      rw [← her, Finset.prod_insert (f := fun i : Fin 6 ↦ (M.xSeq i : ℝ)) hnot0, her3,
        Finset.prod_insert (f := fun i : Fin 6 ↦ (M.xSeq i : ℝ)) (by simp [h12', h13']),
        Finset.prod_pair (f := fun i : Fin 6 ↦ (M.xSeq i : ℝ)) h23']
    calc
      (n : ℝ) ^ (4 / 9 : ℝ)
          = (n : ℝ) ^ (1 / 9 : ℝ) * ((n : ℝ) ^ (1 / 9 : ℝ) *
              ((n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (1 / 9 : ℝ))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      _ < (M.xSeq i₀ : ℝ) * ((M.xSeq j₁ : ℝ) * ((M.xSeq j₂ : ℝ) * (M.xSeq j₃ : ℝ))) :=
            mul_lt_mul'' (hlt_i i₀ hi₀)
              (mul_lt_mul'' (hlt_i j₁ hj₁)
                (mul_lt_mul'' (hlt_i j₂ hj₂) (hlt_i j₃ hj₃) (by positivity) (by positivity))
                (by positivity) (by positivity))
              (by positivity) (by positivity)
      _ = (M.d : ℝ) := by rw [← hJ_prod_eq, ← Nat.cast_prod, hprod_d]
  have hd2_gt : (n : ℝ) ^ (8 / 9 : ℝ) < (M.d : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ (8 / 9 : ℝ) = ((n : ℝ) ^ (4 / 9 : ℝ)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
    exact sq_lt_sq' (by linarith [Real.rpow_nonneg hn_pos.le (4 / 9 : ℝ)]) hd_gt
  have hn_lt_c : (n : ℝ) < (M.c : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (8 / 9 : ℝ) * (n : ℝ) ^ (1 / 9 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      _ < (M.d : ℝ) ^ 2 * (M.f : ℝ) := mul_lt_mul'' hd2_gt hf_rpow (by positivity) (by positivity)
      _ = (M.c : ℝ) := by rw [hc_eq]; push_cast; ring
  exact hn_lt_c.not_ge (Nat.cast_le.mpr h.c_le_n)

private lemma tailZero_case3_7 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    tailZero p fun n M ↦ isTailForbiddenGroup3Core n M ∧ 2 ≤ countEqX M M.d := by
  rw [tailZero_iff]
  refine macro_tail_bound hp _ (Eventually.of_forall fun n M ⟨hc, hmd2⟩ ↦ ?_)
  obtain ⟨h, hab, hde, hdf, hf1⟩ := isTailForbiddenGroup3Core_iff.mp hc
  obtain ⟨_, _, _, _, hprod6⟩ := core_props hc
  rw [countEqX_def] at hmd2
  have h1lt : 1 < #{i : Fin 6 | M.xSeq i = M.d} := by omega
  obtain ⟨i₁, i₂, hi₁, hi₂, h12⟩ := Finset.one_lt_card_iff.mp h1lt
  have hx1 : M.xSeq i₁ = M.d := (Finset.mem_filter.mp hi₁).2
  have hx2 : M.xSeq i₂ = M.d := (Finset.mem_filter.mp hi₂).2
  let J : Finset (Fin 6) := (Finset.univ.erase i₁).erase i₂
  have hi₂_er : i₂ ∈ (Finset.univ : Finset (Fin 6)).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩
  have hJ_card : #J = 4 := by
    rw [Finset.card_erase_of_mem hi₂_er, Finset.card_erase_of_mem (Finset.mem_univ i₁)]; simp
  have hprod_f : ∏ i ∈ J, M.xSeq i = M.f := by
    refine Nat.mul_left_cancel (by have := h.two_le_d; positivity : 0 < M.d ^ 2) ?_
    calc
      M.d ^ 2 * ∏ i ∈ J, M.xSeq i
          = M.xSeq i₁ * (M.xSeq i₂ * ∏ i ∈ J, M.xSeq i) := by rw [hx1, hx2]; ring
      _ = ∏ i : Fin 6, M.xSeq i := by
        rw [Finset.mul_prod_erase _ _ hi₂_er, Finset.mul_prod_erase _ _ (Finset.mem_univ i₁)]
      _ = M.d ^ 2 * M.f := hprod6
  have hJ_ne1 := four_nonOne_of_erase2_prod_mem_baseSet h h12
    (ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hf1⟩) hprod_f
  have hall_ne1 : ∀ i : Fin 6, M.xSeq i ≠ 1 := fun i ↦ by
    by_cases h_i1 : i = i₁
    · exact h_i1 ▸ hx1.symm ▸ h.d_ne_one
    · by_cases h_i2 : i = i₂
      · exact h_i2 ▸ hx2.symm ▸ h.d_ne_one
      · exact hJ_ne1 i (Finset.mem_erase.mpr
          ⟨h_i2, Finset.mem_erase.mpr ⟨h_i1, Finset.mem_univ i⟩⟩)
  have hxNonOne_eq6 : M.xNonOneCount = 6 := by
    rw [ForbiddenTuple.xNonOneCount_def, Finset.filter_eq_self.mpr fun i _ ↦ hall_ne1 i]; simp
  have hall_ge2 : ∀ i : Fin 6, 2 ≤ M.xSeq i := fun i ↦
    h.two_le_of_mem_nonOneFinset (mem_nonOne_of_ne1 M (xSeq_mem_allFinset M i) (hall_ne1 i))
  have hxSeq_ne_f : ∀ i : Fin 6, M.xSeq i ≠ M.f := fun i ↦ by
    by_cases h_i1 : i = i₁
    · exact h_i1 ▸ hx1.symm ▸ hdf
    · by_cases h_i2 : i = i₂
      · exact h_i2 ▸ hx2.symm ▸ hdf
      · have hiJ : i ∈ J := Finset.mem_erase.mpr
          ⟨h_i2, Finset.mem_erase.mpr ⟨h_i1, Finset.mem_univ i⟩⟩
        have hrem_card : #(J.erase i) = 3 := by rw [Finset.card_erase_of_mem hiJ, hJ_card]
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < #(J.erase i))
        have hrem_ge2 : 2 ≤ ∏ j ∈ J.erase i, M.xSeq j :=
          (hall_ge2 j₀).trans (Finset.single_le_prod (fun j _ ↦ by have := hall_ge2 j; omega) hj₀)
        have hi_ge2 := hall_ge2 i
        have hmul_eq : M.xSeq i * ∏ j ∈ J.erase i, M.xSeq j = M.f := by
          rw [Finset.mul_prod_erase _ _ hiJ, hprod_f]
        exact ((by nlinarith : M.xSeq i < M.xSeq i * ∏ j ∈ J.erase i, M.xSeq j).trans_eq hmul_eq).ne
  have heff := effectiveSize_eq_add_image_sdiff (S := {M.a, M.b, M.c, M.f}) (seq := M.xSeq)
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact h.a_ne_one
      · exact h.b_ne_one
      · exact h.c_ne_one
      · exact hf1)
    (by
      rw [ForbiddenTuple.allFinset_def, image_xSeq_eq, ← hde]
      have hd_mem : M.d ∈ ({M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) := by
        rw [← image_xSeq_eq]; exact Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, hx1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          rcases hd_mem with h1 | h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp)
    (fun i hm ↦ by
      have hne := xSeq_ne_abc h i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hxSeq_ne_f i (((hm.resolve_left hne.1).resolve_left hne.2.1).resolve_left hne.2.2))
  have hcard4 : #({M.a, M.b, M.c, M.f} : Finset ℕ) = 4 := by
    rw [card_insert_ab_of_sub_baseRaw h hab (by intro k hk; simp [baseRaw_def] at hk ⊢; tauto),
      Finset.card_pair h.f_lt_c.ne']
  rw [hcard4, ← ForbiddenTuple.xDistinctNonOneCount_def] at heff
  have hle := M.xDistinctNonOneCount_le_xNonOneCount
  rw [heff, ForbiddenTuple.repCount_def, hxNonOne_eq6]
  exact ⟨h, by omega⟩

/-! ### 7. Core assembly, `(d, e, f)` symmetries, and master Group 3 theorem -/

/-- Canonical core Group 3 configurations (`a ≠ b`, `d = e`, `d ≠ f`, `f ≠ 1`) appear with
probability tending to `0` as `n → ∞`. -/
theorem tendsto_zero_group3_core {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        isTailForbiddenGroup3Core n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0) := by
  have hmd0 := tailZero_or (tailZero_case3_3 hp) (tailZero_case3_4 hp)
    (Eventually.of_forall fun _ M (h : isTailForbiddenGroup3Core _ M ∧ countEqX M M.d = 0) ↦
      (Nat.eq_zero_or_pos (countEqX M M.f)).imp (⟨h.1, h.2, ·⟩) (⟨h.1, h.2, ·⟩))
  have hmd1 := tailZero_or (tailZero_case3_5 hp) tailZero_case3_6
    (Eventually.of_forall fun _ M (h : isTailForbiddenGroup3Core _ M ∧ countEqX M M.d = 1) ↦
      (Nat.eq_zero_or_pos (countEqX M M.f)).imp (⟨h.1, h.2, ·⟩) (⟨h.1, h.2, ·⟩))
  have hmd01 := tailZero_or hmd0 hmd1
    (Eventually.of_forall fun _ M (h : isTailForbiddenGroup3Core _ M ∧ countEqX M M.d ≤ 1) ↦ by
      have h01 : countEqX M M.d = 0 ∨ countEqX M M.d = 1 := by omega
      exact h01.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩))
  exact tailZero_iff.mp (tailZero_or hmd01 (tailZero_case3_7 hp)
    (Eventually.of_forall fun _ M hc ↦
      (le_or_gt (countEqX M M.d) 1).imp (⟨hc, ·⟩) (fun _ ↦ ⟨hc, by omega⟩)))

/-- Swaps the `e` and `f` entries of a `ForbiddenTuple`. -/
def ForbiddenTuple.swapEF (M : ForbiddenTuple) : ForbiddenTuple :=
  ⟨M.a, M.b, M.c, M.d, M.f, M.e, M.x, M.y, M.z, M.u, M.v, M.w⟩

/-- Definitional equality for `ForbiddenTuple.swapEF`. -/
theorem ForbiddenTuple.swapEF_def (M : ForbiddenTuple) :
    M.swapEF = ⟨M.a, M.b, M.c, M.d, M.f, M.e, M.x, M.y, M.z, M.u, M.v, M.w⟩ := by rfl

/-- Swaps the `d` and `f` entries of a `ForbiddenTuple`. -/
def ForbiddenTuple.swapDF (M : ForbiddenTuple) : ForbiddenTuple :=
  ⟨M.a, M.b, M.c, M.f, M.e, M.d, M.x, M.y, M.z, M.u, M.v, M.w⟩

/-- Definitional equality for `ForbiddenTuple.swapDF`. -/
theorem ForbiddenTuple.swapDF_def (M : ForbiddenTuple) :
    M.swapDF = ⟨M.a, M.b, M.c, M.f, M.e, M.d, M.x, M.y, M.z, M.u, M.v, M.w⟩ := by rfl

private lemma baseRaw_swapEF (M : ForbiddenTuple) : baseRaw M.swapEF = baseRaw M :=
  Finset.Subset.antisymm
    (fun k hk ↦ by simp [baseRaw_def, ForbiddenTuple.swapEF_def] at hk ⊢; tauto)
    (fun k hk ↦ by simp [baseRaw_def, ForbiddenTuple.swapEF_def] at hk ⊢; tauto)

private lemma baseRaw_swapDF (M : ForbiddenTuple) : baseRaw M.swapDF = baseRaw M :=
  Finset.Subset.antisymm
    (fun k hk ↦ by simp [baseRaw_def, ForbiddenTuple.swapDF_def] at hk ⊢; tauto)
    (fun k hk ↦ by simp [baseRaw_def, ForbiddenTuple.swapDF_def] at hk ⊢; tauto)

/-- `ForbiddenTuple.swapEF` preserves `nonOneFinset`. -/
@[simp, grind =]
theorem ForbiddenTuple.nonOneFinset_swapEF (M : ForbiddenTuple) :
    M.swapEF.nonOneFinset = M.nonOneFinset := by
  rw [nonOneFinset_def, nonOneFinset_def, allFinset_eq_insert_baseRaw, allFinset_eq_insert_baseRaw,
    baseRaw_swapEF]; rfl

/-- `ForbiddenTuple.swapDF` preserves `nonOneFinset`. -/
@[simp, grind =]
theorem ForbiddenTuple.nonOneFinset_swapDF (M : ForbiddenTuple) :
    M.swapDF.nonOneFinset = M.nonOneFinset := by
  rw [nonOneFinset_def, nonOneFinset_def, allFinset_eq_insert_baseRaw, allFinset_eq_insert_baseRaw,
    baseRaw_swapDF]; rfl

/-- When `M.f ≠ 1`, `ForbiddenTuple.swapEF` preserves `IsTailForbiddenTuple n`. -/
theorem IsTailForbiddenTuple.swapEF {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) (hf1 : M.f ≠ 1) : IsTailForbiddenTuple n M.swapEF :=
  (isTailForbiddenTuple_of_perm h M.swapEF
    (by rw [ForbiddenTuple.swapEF_def]
        exact ⟨h.c_eq_ab, by rw [h.ab_eq_def]; ring, h.a_eq_xyz, h.b_eq_uvw⟩)
    rfl (Or.inl ⟨rfl, rfl⟩) (baseRaw_swapEF M)
    ⟨h.d_ne_one, hf1, h.x_ne_one, h.y_ne_one, h.u_ne_one, h.v_ne_one⟩).1

/-- When `M.f ≠ 1`, `ForbiddenTuple.swapDF` preserves `IsTailForbiddenTuple n`. -/
theorem IsTailForbiddenTuple.swapDF {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) (hf1 : M.f ≠ 1) : IsTailForbiddenTuple n M.swapDF :=
  (isTailForbiddenTuple_of_perm h M.swapDF
    (by rw [ForbiddenTuple.swapDF_def]
        exact ⟨h.c_eq_ab, by rw [h.ab_eq_def]; ring, h.a_eq_xyz, h.b_eq_uvw⟩)
    rfl (Or.inl ⟨rfl, rfl⟩) (baseRaw_swapDF M)
    ⟨hf1, h.e_ne_one, h.x_ne_one, h.y_ne_one, h.u_ne_one, h.v_ne_one⟩).1

/-- Master theorem: tail forbidden configurations with `a ≠ b` and `d, e, f` not pairwise
distinct appear in `[n]_{p(n)}` with probability tending to `0` as `n → ∞`. -/
theorem tendsto_zero_group3 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) atTop (𝓝 0) := by
  let P_rem (n : ℕ) (M : ForbiddenTuple) : Prop :=
    isTailForbiddenGroup3 n M ∧ ¬ (M.d = M.e ∧ M.e = M.f) ∧ ¬ (M.d = M.e ∧ M.f = 1)
  have hrem : tailZero p P_rem := by
    refine tailZero_of_map (tailZero_iff.mpr (tendsto_zero_group3_core hp))
      (Eventually.of_forall fun n M ⟨hg3, hnot31, hnot32⟩ ↦ ?_)
    obtain ⟨hTM, hab, hrep⟩ := isTailForbiddenGroup3_iff.mp hg3
    rcases hrep with hde | hdf | hef
    · exact ⟨M, isTailForbiddenGroup3Core_iff.mpr ⟨hTM, hab, hde,
        fun hdf ↦ hnot31 ⟨hde, hde.symm.trans hdf⟩, fun hf1 ↦ hnot32 ⟨hde, hf1⟩⟩, rfl⟩
    · have hde_ne : M.d ≠ M.e := fun hde ↦ hnot31 ⟨hde, hde.symm.trans hdf⟩
      refine ⟨M.swapEF, isTailForbiddenGroup3Core_iff.mpr
        ⟨hTM.swapEF (hdf ▸ hTM.d_ne_one), ?_⟩, M.nonOneFinset_swapEF⟩
      rw [ForbiddenTuple.swapEF_def]; exact ⟨hab, hdf, hde_ne, hTM.e_ne_one⟩
    · have hde_ne : M.d ≠ M.e := fun hde ↦ hnot31 ⟨hde, hef⟩
      refine ⟨M.swapDF, isTailForbiddenGroup3Core_iff.mpr
        ⟨hTM.swapDF (hef ▸ hTM.e_ne_one), ?_⟩, M.nonOneFinset_swapDF⟩
      rw [ForbiddenTuple.swapDF_def]
      exact ⟨hab, hef.symm, hef.symm.trans_ne hde_ne.symm, hTM.d_ne_one⟩
  have h32_or_rem := tailZero_or (tailZero_iff.mpr (tendsto_zero_case3_2 hp)) hrem
    (Eventually.of_forall fun _ M
      (h : isTailForbiddenGroup3 _ M ∧ ¬ (M.d = M.e ∧ M.e = M.f)) ↦ by
      by_cases h32 : M.d = M.e ∧ M.f = 1
      · obtain ⟨hTM, hab, _⟩ := isTailForbiddenGroup3_iff.mp h.1
        exact Or.inl ⟨hTM, hab, h32.1, h32.2⟩
      · exact Or.inr ⟨h.1, h.2, h32⟩)
  exact tailZero_iff.mp (tailZero_or (tailZero_iff.mpr (tendsto_zero_case3_1 hp)) h32_or_rem
    (Eventually.of_forall fun _ M hg3 ↦ by
      by_cases h31 : M.d = M.e ∧ M.e = M.f
      · obtain ⟨hTM, hab, _⟩ := isTailForbiddenGroup3_iff.mp hg3
        exact Or.inl ⟨hTM, hab, h31.1, h31.2⟩
      · exact Or.inr ⟨hg3, h31⟩))

end Papers.arxiv_2512_04916
