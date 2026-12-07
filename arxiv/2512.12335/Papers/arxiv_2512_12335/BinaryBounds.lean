module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Hulls of Free
   Linear Codes over a Non-Unital Ring", arXiv:2512.12335 (v2),
   https://arxiv.org/abs/2512.12335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.NonUnitalCode.Duality
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# General Binary Linear Code Distance and Hull Bounds

This module establishes the general binary weight-parity identities, Griesmer and
self-orthogonal distance upper bounds, dimension-`1` and codimension-`1` odd-length bounds,
dimension-`2` support-parity bounds, codimension-`2` bounds, and parity-check column
injectivity for binary linear codes `B : TauCeti.LinearCode (ZMod 2) (Fin n)`.

## Main declarations

- `hammingMinDist_le_of_griesmer_lt`: Griesmer distance upper bound for binary linear codes.
- `even_hammingNorm_of_dotProduct_self_eq_zero`, `hammingNorm_add_eq`,
  `dotProduct_eq_zero_iff_even_inter`, `hammingMinDist_le_of_selfOrth_griesmer`:
  binary weight-parity identities and self-orthogonal Griesmer sharpening.
- `hammingMinDist_le_pred_of_finrank_one_hullDim_one_odd`,
  `hammingMinDist_le_one_of_finrank_pred_hullDim_one_odd`:
  odd-length bounds for dimension `1` and codimension `1` with hull dimension `1`.
- `exists_basis_of_finrank_two_hullDim_one`, `hammingMinDist_le_of_finrank_two_hullDim_one`,
  `hammingMinDist_le_one_of_codim_two_hullDim_two_odd`,
  `hammingMinDist_le_one_of_codim_two_hullDim_one_even`:
  two-dimensional support-parity identities and codimension-`2` bounds.
- `parityCheckCol_ne_zero_and_injective`: nonzero distinct parity-check columns for distance
  at least `3`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_12335

private lemma ne_bot_of_finrank_pos {n : ℕ} {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hpos : 0 < Module.finrank (ZMod 2) B) : B ≠ ⊥ := by
  intro hbot
  subst hbot
  simp at hpos

private lemma exists_minWeight_mem {n : ℕ} {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hB : B ≠ ⊥) :
    ∃ c ∈ B, c ≠ 0 ∧ hammingNorm c = (B : Set (Fin n → ZMod 2)).hammingMinDist := by
  have hAdd : B.toAddSubgroup ≠ ⊥ := by
    intro h
    apply hB
    ext x
    have hx := SetLike.ext_iff.mp h x
    simpa using hx
  simpa using Set.exists_hammingNorm_eq_hammingMinDist hAdd

/-- Every nonzero element of `ZMod 2` equals `1`. -/
theorem eq_one_of_ne_zero_zmod2 {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma add_self_zmod2 {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  funext i
  exact h (x i)

/-- The sum of two distinct `ZMod 2`-valued functions is nonzero. -/
theorem add_ne_zero_of_ne_zmod2 {ι : Type*} {x y : ι → ZMod 2} (hxy : x ≠ y) :
    x + y ≠ 0 := by
  intro h
  apply hxy
  have h1 : x = x + (x + y) := by rw [h, add_zero]
  rw [h1, ← add_assoc, add_self_zmod2, zero_add]

private lemma zmod2_add_eq_zero_iff {ι : Type*} (x y : ι → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact add_ne_zero_of_ne_zmod2 hne h
  · rintro rfl
    exact add_self_zmod2 x

private lemma hammingNorm_single_one {n : ℕ} (i : Fin n) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1) = 1 := by
  classical
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      Pi.single (M := fun _ ↦ ZMod 2) i 1 j ≠ 0) = {i} := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [hammingNorm, hfilt, Finset.card_singleton]

private lemma dotProduct_single_one {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    x ⬝ᵥ Pi.single (M := fun _ ↦ ZMod 2) i 1 = x i := by
  simp [dotProduct, Pi.single_apply]

private lemma single_not_mem_of_two_le_dist {n : ℕ}
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdist : 2 ≤ (B : Set (Fin n → ZMod 2)).hammingMinDist) (i : Fin n) :
    Pi.single (M := fun _ ↦ ZMod 2) i 1 ∉ B := by
  intro hmem
  have hne : Pi.single (M := fun _ ↦ ZMod 2) i 1 ≠ 0 := by
    intro h0
    have := congr_fun h0 i
    simp at this
  have hle := Set.hammingMinDist_le_hammingNorm B.zero_mem hmem hne
  rw [hammingNorm_single_one] at hle
  omega

/-! ### Griesmer and Self-Orthogonal Parity Bounds -/

/-- If `n < griesmerBound 2 k (d + 1)`, then every `k`-dimensional binary linear code of length
`n` (with `k ≥ 1`) has minimum Hamming distance at most `d`. -/
theorem hammingMinDist_le_of_griesmer_lt {n k d : ℕ} (hk : 1 ≤ k)
    (hg : n < TauCeti.griesmerBound 2 k (d + 1))
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = k) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d := by
  by_contra hlt
  push Not at hlt
  have hB : B ≠ ⊥ := ne_bot_of_finrank_pos (by omega)
  have hgb := TauCeti.griesmerBound_le_card hB
  rw [ZMod.card, hdim, Fintype.card_fin] at hgb
  have hle : d + 1 ≤ (B : Set (Fin n → ZMod 2)).hammingMinDist := by omega
  have hmono := TauCeti.griesmerBound_mono_right hle 2 k
  omega

/-- A binary vector orthogonal to itself has even Hamming weight. -/
theorem even_hammingNorm_of_dotProduct_self_eq_zero {ι : Type*} [Fintype ι]
    {x : ι → ZMod 2} (hx : x ⬝ᵥ x = 0) : Even (hammingNorm x) := by
  rw [TauCeti.dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at hx
  exact even_iff_two_dvd.mpr hx

/-- Binary inclusion-exclusion formula for the Hamming weight of a sum. -/
theorem hammingNorm_add_eq {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x + y) + 2 * (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card =
      hammingNorm x + hammingNorm y :=
  TauCeti.hammingNorm_add_add_two_mul_card_support_inter x y

/-- Two binary vectors are orthogonal if and only if their supports intersect in an even number
of coordinates. -/
theorem dotProduct_eq_zero_iff_even_inter {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    x ⬝ᵥ y = 0 ↔ Even (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card := by
  rw [TauCeti.dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Self-orthogonal sharpening of the binary Griesmer bound: when `d` is even and
`n < griesmerBound 2 k (d + 2)`, a self-orthogonal `k`-dimensional binary code of length `n`
has minimum distance at most `d`. -/
theorem hammingMinDist_le_of_selfOrth_griesmer {n k d : ℕ} (hk : 1 ≤ k) (hd : Even d)
    (hg : n < TauCeti.griesmerBound 2 k (d + 2))
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = k) (hhull : B.hullDim = k) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d := by
  have hSO : B.IsSelfOrthogonal :=
    (Submodule.isSelfOrthogonal_iff_hullDim_eq_finrank B).mpr (hhull.trans hdim.symm)
  have hB : B ≠ ⊥ := ne_bot_of_finrank_pos (by omega)
  obtain ⟨c, hcB, -, hcw⟩ := exists_minWeight_mem hB
  have hev : Even (B : Set (Fin n → ZMod 2)).hammingMinDist := by
    rw [← hcw]
    exact even_hammingNorm_of_dotProduct_self_eq_zero
      ((Submodule.isSelfOrthogonal_iff.mp hSO) c hcB c hcB)
  have hle : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d + 1 :=
    hammingMinDist_le_of_griesmer_lt hk hg hdim
  rcases hd with ⟨a, rfl⟩
  rcases hev with ⟨b, hb⟩
  omega

/-! ### Dimension `1` and Codimension `1` Odd-Length Bounds -/

/-- A `1`-dimensional self-orthogonal binary code of odd length `n` has minimum distance at most
`n - 1`. -/
theorem hammingMinDist_le_pred_of_finrank_one_hullDim_one_odd {n : ℕ} (hn : Odd n)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = 1) (hhull : B.hullDim = 1) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ n - 1 := by
  have hSO : B.IsSelfOrthogonal :=
    (Submodule.isSelfOrthogonal_iff_hullDim_eq_finrank B).mpr (hhull.trans hdim.symm)
  have hB : B ≠ ⊥ := ne_bot_of_finrank_pos (by omega)
  obtain ⟨c, hcB, -, hcw⟩ := exists_minWeight_mem hB
  have hev : Even (B : Set (Fin n → ZMod 2)).hammingMinDist := by
    rw [← hcw]
    exact even_hammingNorm_of_dotProduct_self_eq_zero
      ((Submodule.isSelfOrthogonal_iff.mp hSO) c hcB c hcB)
  have hle : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ n := by
    simpa [Fintype.card_fin] using Set.hammingMinDist_le_card (C := (B : Set (Fin n → ZMod 2)))
  rcases hn with ⟨m, rfl⟩
  rcases hev with ⟨r, hr⟩
  omega

/-- A binary linear code of odd length `n`, dimension `n - 1`, and hull dimension `1` has
minimum distance at most `1`. -/
theorem hammingMinDist_le_one_of_finrank_pred_hullDim_one_odd {n : ℕ} (hn : Odd n)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = n - 1) (hhull : B.hullDim = 1) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hdual_dim : Module.finrank (ZMod 2) B.euclideanDual = 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim] at hsum
    rcases hn with ⟨m, rfl⟩
    omega
  have hhull_eq : B.euclideanHull = B.euclideanDual :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.euclideanHull_le_euclideanDual B)
      (by rw [← Submodule.hullDim_def, hhull, hdual_dim])
  have hne : B.euclideanHull ≠ ⊥ :=
    ne_bot_of_finrank_pos (by rw [← Submodule.hullDim_def, hhull]; omega)
  obtain ⟨h, hhH, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan : Submodule.span (ZMod 2) {h} = B.euclideanDual := by
    have hle : Submodule.span (ZMod 2) {h} ≤ B.euclideanDual := by
      rw [Submodule.span_singleton_le_iff_mem, ← hhull_eq]
      exact hhH
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hh0, hdual_dim])
  have hall : ∀ i : Fin n, h i ≠ 0 := by
    intro i hi
    have hmem : Pi.single (M := fun _ ↦ ZMod 2) i 1 ∈ B := by
      rw [← Submodule.euclideanDual_euclideanDual B, ← hspan, Submodule.mem_euclideanDual_span]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, dotProduct_single_one, hi]
    exact single_not_mem_of_two_le_dist hlt i hmem
  have hwt : hammingNorm h = n := by
    rw [hammingNorm, Finset.filter_true_of_mem (fun i _ ↦ hall i), Finset.card_univ,
      Fintype.card_fin]
  have hev : Even n := by
    rw [← hwt]
    have hhh : h ⬝ᵥ h = 0 :=
      (Submodule.isSelfOrthogonal_iff.mp (Submodule.isSelfOrthogonal_euclideanHull B)) h hhH h hhH
    exact even_hammingNorm_of_dotProduct_self_eq_zero hhh
  exact (Nat.not_even_iff_odd.mpr hn) hev

/-! ### Two-Dimensional Support Parity and Codimension-`2` Bounds -/

private lemma card_union_support_add_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    ((Finset.univ.filter fun i ↦ x i ≠ 0) ∪ (Finset.univ.filter fun i ↦ y i ≠ 0)).card +
      (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card =
      hammingNorm x + hammingNorm y := by
  have hinter : (Finset.univ.filter fun i ↦ x i ≠ 0) ∩ (Finset.univ.filter fun i ↦ y i ≠ 0) =
      Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0 := by
    ext i
    simp
  rw [← hinter, Finset.card_union_add_card_inter]
  rfl

private lemma union_support_eq_univ_of_span_dual {n : ℕ}
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdist : 2 ≤ (B : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n → ZMod 2}
    (hspan : Submodule.span (ZMod 2) ({x, y} : Set (Fin n → ZMod 2)) = B.euclideanDual) :
    (Finset.univ.filter fun i ↦ x i ≠ 0) ∪ (Finset.univ.filter fun i ↦ y i ≠ 0) =
      Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_contra hboth
  push Not at hboth
  have hmem : Pi.single (M := fun _ ↦ ZMod 2) i 1 ∈ B := by
    rw [← Submodule.euclideanDual_euclideanDual B, ← hspan, Submodule.mem_euclideanDual_span]
    intro z hz
    rcases hz with rfl | rfl
    · rw [dotProduct_single_one, hboth.1]
    · rw [dotProduct_single_one, hboth.2]
  exact single_not_mem_of_two_le_dist hdist i hmem

/-- A `2`-dimensional binary linear code `D` with `1`-dimensional Euclidean hull admits a basis
`{h, c}` with `h ∈ D.euclideanHull`, `h ⬝ᵥ h = 0`, `h ⬝ᵥ c = 0`, and `c ⬝ᵥ c = 1`. -/
theorem exists_basis_of_finrank_two_hullDim_one {n : ℕ}
    {D : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) D = 2) (hhull : D.hullDim = 1) :
    ∃ h c : Fin n → ZMod 2,
      h ∈ D ∧ c ∈ D ∧ h ≠ 0 ∧ c ≠ 0 ∧ c + h ≠ 0 ∧
      Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2)) = D ∧
      h ⬝ᵥ h = 0 ∧ h ⬝ᵥ c = 0 ∧ c ⬝ᵥ c = 1 := by
  have hne : D.euclideanHull ≠ ⊥ :=
    ne_bot_of_finrank_pos (by rw [← Submodule.hullDim_def, hhull]; omega)
  obtain ⟨h, hhH, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hhD : h ∈ D := Submodule.euclideanHull_le_self D hhH
  have hhDual : h ∈ D.euclideanDual := Submodule.euclideanHull_le_euclideanDual D hhH
  have hnotle : ¬ D ≤ D.euclideanHull := by
    intro hle
    have hge := Submodule.finrank_mono hle
    rw [← Submodule.hullDim_def, hhull, hdim] at hge
    omega
  obtain ⟨c, hcD, hcNotH⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hc0 : c ≠ 0 := fun h0 ↦ hcNotH (h0 ▸ D.euclideanHull.zero_mem)
  have hch0 : c + h ≠ 0 := by
    intro h0
    have hceqh : c = h := (zmod2_add_eq_zero_iff c h).mp h0
    exact hcNotH (hceqh ▸ hhH)
  have hspanH : Submodule.span (ZMod 2) {h} = D.euclideanHull := by
    have hle : Submodule.span (ZMod 2) {h} ≤ D.euclideanHull := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hhH
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hh0, ← Submodule.hullDim_def, hhull])
  have hspanD : Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2)) = D := by
    have hle : Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2)) ≤ D := by
      rw [Submodule.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact hhD
      · exact hcD
    have hlt : D.euclideanHull < Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2)) := by
      rw [← hspanH]
      refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
      intro heq
      have hcS : c ∈ Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2)) :=
        Submodule.subset_span (by simp)
      rw [← heq, hspanH] at hcS
      exact hcNotH hcS
    have hgt : 1 < Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2))) := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      rwa [← Submodule.hullDim_def, hhull] at h1
    have hle_dim : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ({h, c} : Set (Fin n → ZMod 2))) ≤ 2 :=
      (Submodule.finrank_mono hle).trans_eq hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hhh : h ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hhDual) h hhD
  have hhc : h ⬝ᵥ c = 0 := (Submodule.mem_euclideanDual'.mp hhDual) c hcD
  have hcc : c ⬝ᵥ c = 1 := by
    apply eq_one_of_ne_zero_zmod2
    intro hcc0
    have hcDual : c ∈ D.euclideanDual := by
      rw [← hspanD, Submodule.mem_euclideanDual_span]
      intro z hz
      rcases hz with rfl | rfl
      · exact hhc
      · exact hcc0
    exact hcNotH ((Submodule.mem_euclideanHull).mpr ⟨hcD, hcDual⟩)
  exact ⟨h, c, hhD, hcD, hh0, hc0, hch0, hspanD, hhh, hhc, hcc⟩

/-- Distance upper bounds for `2`-dimensional binary codes with `1`-dimensional hull at lengths
`4`, `6`, and `8`: `(n, d) ∈ {(4, 1), (6, 3), (8, 4)}`. -/
theorem hammingMinDist_le_of_finrank_two_hullDim_one {n d : ℕ}
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = 2) (hhull : B.hullDim = 1)
    (hnd : (n = 4 ∧ d = 1) ∨ (n = 6 ∧ d = 3) ∨ (n = 8 ∧ d = 4)) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d := by
  obtain ⟨h, c, hhB, hcB, hh0, hc0, hch0, -, hhh, hhc, hcc⟩ :=
    exists_basis_of_finrank_two_hullDim_one hdim hhull
  have hchB : c + h ∈ B := B.add_mem hcB hhB
  have hdh : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm h :=
    Set.hammingMinDist_le_hammingNorm B.zero_mem hhB hh0
  have hdc : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm c :=
    Set.hammingMinDist_le_hammingNorm B.zero_mem hcB hc0
  have hdch : (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm (c + h) :=
    Set.hammingMinDist_le_hammingNorm B.zero_mem hchB hch0
  have hev_h : Even (hammingNorm h) := even_hammingNorm_of_dotProduct_self_eq_zero hhh
  have hodd_c : Odd (hammingNorm c) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    rw [TauCeti.dotProduct_self_eq_hammingNorm] at hcc
    have h0 : (hammingNorm c : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff (hammingNorm c) 2).mpr (even_iff_two_dvd.mp hev)
    rw [h0] at hcc
    exact zero_ne_one hcc
  have hev_m : Even (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ h i ≠ 0).card := by
    rw [← dotProduct_eq_zero_iff_even_inter, dotProduct_comm]
    exact hhc
  have hadd := hammingNorm_add_eq c h
  have hunion := card_union_support_add_inter c h
  have hle_n : ((Finset.univ.filter fun i ↦ c i ≠ 0) ∪
      (Finset.univ.filter fun i ↦ h i ≠ 0)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      ((Finset.univ.filter fun i ↦ c i ≠ 0) ∪ (Finset.univ.filter fun i ↦ h i ≠ 0))
  rcases hev_h with ⟨u, hu⟩
  rcases hodd_c with ⟨v, hv⟩
  rcases hev_m with ⟨w, hw⟩
  rcases hnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A binary linear code of odd length `n ≥ 2`, dimension `n - 2`, and hull dimension `2` has
minimum distance at most `1`. -/
theorem hammingMinDist_le_one_of_codim_two_hullDim_two_odd {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = n - 2) (hhull : B.hullDim = 2) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set D := B.euclideanDual with hD_def
  have hDdim : Module.finrank (ZMod 2) D = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim, ← hD_def] at hsum
    omega
  have hDhull : D.hullDim = 2 := by
    rw [hD_def, Submodule.hullDim_euclideanDual, hhull]
  have hDSO : D.IsSelfOrthogonal :=
    (Submodule.isSelfOrthogonal_iff_hullDim_eq_finrank D).mpr (hDhull.trans hDdim.symm)
  let b : Module.Basis (Fin 2) (ZMod 2) D := Module.finBasisOfFinrankEq (ZMod 2) D hDdim
  let x : Fin n → ZMod 2 := b 0
  let y : Fin n → ZMod 2 := b 1
  have hspan : Submodule.span (ZMod 2) ({x, y} : Set (Fin n → ZMod 2)) = D := by
    have hle : Submodule.span (ZMod 2) ({x, y} : Set (Fin n → ZMod 2)) ≤ D := by
      rw [Submodule.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact (b 0).2
      · exact (b 1).2
    refine le_antisymm hle ?_
    intro z hz
    have hval : z = (b.repr ⟨z, hz⟩ 0) • x + (b.repr ⟨z, hz⟩ 1) • y := by
      have hcoe := (congr_arg Subtype.val (b.sum_repr ⟨z, hz⟩)).symm
      rw [Fin.sum_univ_two] at hcoe
      exact hcoe
    rw [hval]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have huniv := union_support_eq_univ_of_span_dual hlt hspan
  have hcard := card_union_support_add_inter x y
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  have hev_x : Even (hammingNorm x) :=
    even_hammingNorm_of_dotProduct_self_eq_zero
      ((Submodule.isSelfOrthogonal_iff.mp hDSO) x (b 0).2 x (b 0).2)
  have hev_y : Even (hammingNorm y) :=
    even_hammingNorm_of_dotProduct_self_eq_zero
      ((Submodule.isSelfOrthogonal_iff.mp hDSO) y (b 1).2 y (b 1).2)
  have hev_m : Even (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card :=
    (dotProduct_eq_zero_iff_even_inter x y).mp
      ((Submodule.isSelfOrthogonal_iff.mp hDSO) x (b 0).2 y (b 1).2)
  rcases hn with ⟨k, rfl⟩
  rcases hev_x with ⟨u, hu⟩
  rcases hev_y with ⟨v, hv⟩
  rcases hev_m with ⟨w, hw⟩
  omega

/-- A binary linear code of even length `n ≥ 2`, dimension `n - 2`, and hull dimension `1` has
minimum distance at most `1`. -/
theorem hammingMinDist_le_one_of_codim_two_hullDim_one_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = n - 2) (hhull : B.hullDim = 1) :
    (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set D := B.euclideanDual with hD_def
  have hDdim : Module.finrank (ZMod 2) D = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim, ← hD_def] at hsum
    omega
  have hDhull : D.hullDim = 1 := by
    rw [hD_def, Submodule.hullDim_euclideanDual, hhull]
  obtain ⟨h, c, -, -, -, -, -, hspan, hhh, hhc, hcc⟩ :=
    exists_basis_of_finrank_two_hullDim_one hDdim hDhull
  have huniv := union_support_eq_univ_of_span_dual hlt hspan
  have hcard := card_union_support_add_inter h c
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  have hev_h : Even (hammingNorm h) := even_hammingNorm_of_dotProduct_self_eq_zero hhh
  have hodd_c : Odd (hammingNorm c) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    rw [TauCeti.dotProduct_self_eq_hammingNorm] at hcc
    have h0 : (hammingNorm c : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff (hammingNorm c) 2).mpr (even_iff_two_dvd.mp hev)
    rw [h0] at hcc
    exact zero_ne_one hcc
  have hev_m : Even (Finset.univ.filter fun i ↦ h i ≠ 0 ∧ c i ≠ 0).card :=
    (dotProduct_eq_zero_iff_even_inter h c).mp hhc
  rcases hn with ⟨k, rfl⟩
  rcases hev_h with ⟨u, hu⟩
  rcases hodd_c with ⟨v, hv⟩
  rcases hev_m with ⟨w, hw⟩
  omega

/-! ### Parity-Check Column Injectivity -/

private lemma mem_of_basis_dual_dotProduct_zero {n m : ℕ}
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (b : Module.Basis (Fin m) (ZMod 2) B.euclideanDual)
    {x : Fin n → ZMod 2} (hx : ∀ r : Fin m, (b r : Fin n → ZMod 2) ⬝ᵥ x = 0) :
    x ∈ B := by
  rw [← Submodule.euclideanDual_euclideanDual B, Submodule.mem_euclideanDual]
  intro y hy
  have hval : y = ∑ r : Fin m, b.repr ⟨y, hy⟩ r • (b r : Fin n → ZMod 2) := by
    have hcoe := (congr_arg Subtype.val (b.sum_repr ⟨y, hy⟩)).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe
  rw [hval, sum_dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [smul_dotProduct, hx r, smul_zero]

/-- If a binary linear code `B` has minimum Hamming distance at least `3`, then the columns of
the parity-check matrix formed from any basis `b` of `B.euclideanDual` are nonzero and pairwise
distinct. -/
theorem parityCheckCol_ne_zero_and_injective {n m : ℕ}
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (b : Module.Basis (Fin m) (ZMod 2) B.euclideanDual)
    (hdist : 3 ≤ (B : Set (Fin n → ZMod 2)).hammingMinDist) :
    (∀ i : Fin n, (fun r : Fin m ↦ (b r : Fin n → ZMod 2) i) ≠ 0) ∧
    Function.Injective (fun i : Fin n ↦ fun r : Fin m ↦ (b r : Fin n → ZMod 2) i) := by
  constructor
  · intro i hi
    have hmem : Pi.single (M := fun _ ↦ ZMod 2) i 1 ∈ B := by
      refine mem_of_basis_dual_dotProduct_zero b fun r ↦ ?_
      rw [dotProduct_single_one]
      exact congr_fun hi r
    exact single_not_mem_of_two_le_dist (by omega) i hmem
  · intro i j hij
    by_contra hne
    let x : Fin n → ZMod 2 :=
      Pi.single (M := fun _ ↦ ZMod 2) i 1 + Pi.single (M := fun _ ↦ ZMod 2) j 1
    have hxB : x ∈ B := by
      refine mem_of_basis_dual_dotProduct_zero b fun r ↦ ?_
      have hr : (b r : Fin n → ZMod 2) i = (b r : Fin n → ZMod 2) j := congr_fun hij r
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one, hr]
      have h0 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h0 _
    have hx0 : x ≠ 0 := by
      intro h0
      have hi := congr_fun h0 i
      simp [x, hne] at hi
    have hwt : hammingNorm x ≤ 2 := by
      calc hammingNorm x
          ≤ hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1) +
            hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) j 1) :=
              TauCeti.hammingNorm_add_le _ _
        _ = 2 := by rw [hammingNorm_single_one, hammingNorm_single_one]
    have hle := Set.hammingMinDist_le_hammingNorm B.zero_mem hxB hx0
    omega

end Papers.arxiv_2512_12335
