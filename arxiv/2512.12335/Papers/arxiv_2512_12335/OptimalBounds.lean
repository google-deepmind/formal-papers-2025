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

public import Papers.arxiv_2512_12335.BinaryBounds
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Exceptional Binary Linear Code Bounds for Hull-Optimal Codes

This module proves the exceptional minimum-distance and forced-hull-dimension bounds for binary
linear codes `B : TauCeti.LinearCode (ZMod 2) (Fin n)` used in the optimality tables of Section 4
of Kushwaha and Prakash (`arXiv:2512.12335v2`), building on
`Papers.«arxiv-2512.12335».BinaryBounds` (which is re-exported).

## Main declarations

- `hammingMinDist_le_two_of_fin8_finrank5`,
  `hullDim_eq_three_of_fin7_finrank4_three_le_dist`,
  `hullDim_eq_two_of_fin6_finrank3_three_le_dist`,
  `hammingMinDist_le_two_of_fin7_finrank4_hullDim_ne_three`,
  `hammingMinDist_le_two_of_fin6_finrank3_hullDim_ne_two`:
  parity-check column pigeonhole and bijection bounds for codimension `3` and distance `≥ 3`.
- `four_dvd_hammingNorm_of_fin8_finrank4_four_le_dist`,
  `hullDim_eq_four_of_fin8_finrank4_four_le_dist`,
  `four_dvd_hammingNorm_of_fin7_finrank3_four_le_dist`,
  `hullDim_eq_three_of_fin7_finrank3_four_le_dist`,
  `hammingMinDist_le_three_of_fin8_finrank4_hullDim_ne_four`,
  `hammingMinDist_le_three_of_fin7_finrank3_hullDim_ne_three`:
  doubly-even restrictions and forced self-orthogonality for `[8, 4, ≥ 4]` and `[7, 3, ≥ 4]`.

All proofs use standard Lean axioms without enumeration over code spaces or generator matrices.
-/

public section

namespace Papers.arxiv_2512_12335

private lemma sum_mul_all_fin3_zmod2 (r s : Fin 3) :
    ∑ v : Fin 3 → ZMod 2, v r * v s = 0 := by
  revert r s
  decide

/-! ### Parity-Check Column Pigeonhole and Bijection Bounds -/

/-- Every `[8, 5]` binary linear code has minimum Hamming distance at most `2`. -/
theorem hammingMinDist_le_two_of_fin8_finrank5
    {B : TauCeti.LinearCode (ZMod 2) (Fin 8)}
    (hdim : Module.finrank (ZMod 2) B = 5) :
    (B : Set (Fin 8 → ZMod 2)).hammingMinDist ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have hdual_dim : Module.finrank (ZMod 2) B.euclideanDual = 3 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim] at hsum
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) B.euclideanDual hdual_dim
  obtain ⟨hne0, hinj⟩ := parityCheckCol_ne_zero_and_injective b hlt
  let f : Fin 8 → {v : Fin 3 → ZMod 2 // v ≠ 0} :=
    fun i ↦ ⟨fun r ↦ (b r : Fin 8 → ZMod 2) i, hne0 i⟩
  have hfinj : Function.Injective f := fun i j hij ↦ hinj (congr_arg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective f hfinj
  have hcard_cod : Fintype.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 := by decide
  rw [Fintype.card_fin, hcard_cod] at hcard
  omega

/-- Every `[7, 4, ≥ 3]` binary linear code has `3`-dimensional Euclidean hull (equivalently, its
dual is self-orthogonal). -/
theorem hullDim_eq_three_of_fin7_finrank4_three_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 7)}
    (hdim : Module.finrank (ZMod 2) B = 4)
    (hdist : 3 ≤ (B : Set (Fin 7 → ZMod 2)).hammingMinDist) :
    B.hullDim = 3 := by
  have hdual_dim : Module.finrank (ZMod 2) B.euclideanDual = 3 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim] at hsum
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) B.euclideanDual hdual_dim
  obtain ⟨hne0, hinj⟩ := parityCheckCol_ne_zero_and_injective b hdist
  let f : Fin 7 → {v : Fin 3 → ZMod 2 // v ≠ 0} :=
    fun i ↦ ⟨fun r ↦ (b r : Fin 7 → ZMod 2) i, hne0 i⟩
  have hfinj : Function.Injective f := fun i j hij ↦ hinj (congr_arg Subtype.val hij)
  have hcard_eq : Fintype.card (Fin 7) = Fintype.card {v : Fin 3 → ZMod 2 // v ≠ 0} := by
    decide
  let e : Fin 7 ≃ {v : Fin 3 → ZMod 2 // v ≠ 0} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
  have hbasis_orth : ∀ r s : Fin 3,
      (b r : Fin 7 → ZMod 2) ⬝ᵥ (b s : Fin 7 → ZMod 2) = 0 := by
    intro r s
    have hsum1 : (b r : Fin 7 → ZMod 2) ⬝ᵥ (b s : Fin 7 → ZMod 2) =
        ∑ v : {v : Fin 3 → ZMod 2 // v ≠ 0}, v.1 r * v.1 s := by
      simpa [dotProduct, e, f] using
        Fintype.sum_equiv e (fun i ↦ (b r : Fin 7 → ZMod 2) i * (b s : Fin 7 → ZMod 2) i)
          (fun v ↦ v.1 r * v.1 s) (fun _ ↦ rfl)
    rw [hsum1]
    have hsum2 : ∑ v : {v : Fin 3 → ZMod 2 // v ≠ 0}, v.1 r * v.1 s =
        ∑ v : Fin 3 → ZMod 2, v r * v s := by
      rw [← Finset.sum_subtype (Finset.univ.erase (0 : Fin 3 → ZMod 2))
        (by simp) (fun v ↦ v r * v s)]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
      simp
    rw [hsum2, sum_mul_all_fin3_zmod2]
  have hDSO : B.euclideanDual.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    intro x hx y hy
    have hx' : x = ∑ r : Fin 3, b.repr ⟨x, hx⟩ r • (b r : Fin 7 → ZMod 2) := by
      have hcoe := (congr_arg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe
    have hy' : y = ∑ s : Fin 3, b.repr ⟨y, hy⟩ s • (b s : Fin 7 → ZMod 2) := by
      have hcoe := (congr_arg Subtype.val (b.sum_repr ⟨y, hy⟩)).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe
    rw [hx', hy', sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ ↦ ?_)
    rw [dotProduct_smul, hbasis_orth r s, smul_zero]
  rw [← Submodule.hullDim_euclideanDual, hDSO.hullDim_eq_finrank, hdual_dim]

/-- Every `[6, 3, ≥ 3]` binary linear code has `2`-dimensional Euclidean hull. -/
theorem hullDim_eq_two_of_fin6_finrank3_three_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 6)}
    (hdim : Module.finrank (ZMod 2) B = 3)
    (hdist : 3 ≤ (B : Set (Fin 6 → ZMod 2)).hammingMinDist) :
    B.hullDim = 2 := by
  have hdual_dim : Module.finrank (ZMod 2) B.euclideanDual = 3 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hdim] at hsum
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) B.euclideanDual hdual_dim
  obtain ⟨hne0, hinj⟩ := parityCheckCol_ne_zero_and_injective b hdist
  let col : Fin 6 → Fin 3 → ZMod 2 := fun i r ↦ (b r : Fin 6 → ZMod 2) i
  have himg_sub : Finset.univ.image col ⊆ Finset.univ.erase (0 : Fin 3 → ZMod 2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact Finset.mem_erase.mpr ⟨hne0 i, Finset.mem_univ _⟩
  have hcard_img : (Finset.univ.image col).card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_erase : (Finset.univ.erase (0 : Fin 3 → ZMod 2)).card = 7 := by decide
  have hcard_sdiff :
      ((Finset.univ.erase (0 : Fin 3 → ZMod 2)) \ Finset.univ.image col).card = 1 := by
    rw [Finset.card_sdiff_of_subset himg_sub, hcard_erase, hcard_img]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hw_mem : w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 2)) \ Finset.univ.image col := by
    rw [hw_eq]
    simp
  have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_mem).1).1
  have himg_eq : Finset.univ.image col =
      (Finset.univ.erase (0 : Fin 3 → ZMod 2)).erase w := by
    ext v
    by_cases hvw : v = w
    · subst hvw
      simp [(Finset.mem_sdiff.mp hw_mem).2]
    · constructor
      · intro hv
        exact Finset.mem_erase.mpr ⟨hvw, himg_sub hv⟩
      · intro hv
        have hv1 := (Finset.mem_erase.mp hv).2
        by_contra hnot
        have hsd : v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 2)) \ Finset.univ.image col :=
          Finset.mem_sdiff.mpr ⟨hv1, hnot⟩
        rw [hw_eq, Finset.mem_singleton] at hsd
        exact hvw hsd
  have hgram : ∀ r s : Fin 3,
      (b r : Fin 6 → ZMod 2) ⬝ᵥ (b s : Fin 6 → ZMod 2) = w r * w s := by
    intro r s
    have h1 : (b r : Fin 6 → ZMod 2) ⬝ᵥ (b s : Fin 6 → ZMod 2) =
        ∑ v ∈ Finset.univ.image col, v r * v s := by
      rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
      rfl
    rw [h1, himg_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩),
      Finset.sum_erase_eq_sub (Finset.mem_univ 0), sum_mul_all_fin3_zmod2]
    have hneg : ∀ a : ZMod 2, (0 : ZMod 2) - 0 - a = a := by decide
    exact hneg (w r * w s)
  have hdot_repr : ∀ x y : B.euclideanDual,
      (x : Fin 6 → ZMod 2) ⬝ᵥ (y : Fin 6 → ZMod 2) =
        (b.repr x ⬝ᵥ w) * (b.repr y ⬝ᵥ w) := by
    intro x y
    have hx' : (x : Fin 6 → ZMod 2) = ∑ r : Fin 3, b.repr x r • (b r : Fin 6 → ZMod 2) := by
      have hcoe := (congr_arg Subtype.val (b.sum_repr x)).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe
    have hy' : (y : Fin 6 → ZMod 2) = ∑ s : Fin 3, b.repr y s • (b s : Fin 6 → ZMod 2) := by
      have hcoe := (congr_arg Subtype.val (b.sum_repr y)).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe
    conv_lhs => rw [hx', hy']
    rw [sum_dotProduct]
    simp_rw [smul_dotProduct, dotProduct_sum, dotProduct_smul, hgram, smul_eq_mul]
    simp only [dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  let ψ : B.euclideanDual →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ b.repr x ⬝ᵥ w
      map_add' := fun x y ↦ by simp [add_dotProduct]
      map_smul' := fun a x ↦ by simp [smul_dotProduct] }
  have hker_eq :
      (LinearMap.ker ψ).map B.euclideanDual.subtype = B.euclideanDual.euclideanHull := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_euclideanHull]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      refine ⟨x.2, ?_⟩
      rw [Submodule.mem_euclideanDual]
      intro y hy
      rw [dotProduct_comm, hdot_repr x ⟨y, hy⟩]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ψ] at hx0
      rw [hx0, zero_mul]
    · rintro ⟨hzD, hzOrth⟩
      refine ⟨⟨z, hzD⟩, ?_, rfl⟩
      obtain ⟨k, hwk⟩ := Function.ne_iff.mp hw0
      have hwk1 : w k = 1 := eq_one_of_ne_zero_zmod2 hwk
      have h0 := (Submodule.mem_euclideanDual.mp hzOrth) (b k : Fin 6 → ZMod 2) (b k).2
      rw [dotProduct_comm, hdot_repr ⟨z, hzD⟩ (b k)] at h0
      have hbk : b.repr (b k) ⬝ᵥ w = 1 := by
        simp [dotProduct, Finsupp.single_apply, hwk1]
      rw [hbk, mul_one] at h0
      exact h0
  have hψ_surj : Function.Surjective ψ := by
    obtain ⟨k, hwk⟩ := Function.ne_iff.mp hw0
    have hwk1 : w k = 1 := eq_one_of_ne_zero_zmod2 hwk
    intro a
    refine ⟨a • b k, ?_⟩
    simp [ψ, dotProduct, Finsupp.single_apply, hwk1]
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range ψ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ) = 2 := by
    have hnr := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrange_dim, hdual_dim] at hnr
    omega
  rw [← Submodule.hullDim_euclideanDual, Submodule.hullDim_def, ← hker_eq,
    Submodule.finrank_map_subtype_eq, hker_dim]

/-- Any `[7, 4]` binary code with hull dimension different from `3` has minimum distance at most
`2`. -/
theorem hammingMinDist_le_two_of_fin7_finrank4_hullDim_ne_three
    {B : TauCeti.LinearCode (ZMod 2) (Fin 7)}
    (hdim : Module.finrank (ZMod 2) B = 4) (hhull : B.hullDim ≠ 3) :
    (B : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 2 := by
  by_contra hlt
  push Not at hlt
  exact hhull (hullDim_eq_three_of_fin7_finrank4_three_le_dist hdim hlt)

/-- Any `[6, 3]` binary code with hull dimension different from `2` has minimum distance at most
`2`. -/
theorem hammingMinDist_le_two_of_fin6_finrank3_hullDim_ne_two
    {B : TauCeti.LinearCode (ZMod 2) (Fin 6)}
    (hdim : Module.finrank (ZMod 2) B = 3) (hhull : B.hullDim ≠ 2) :
    (B : Set (Fin 6 → ZMod 2)).hammingMinDist ≤ 2 := by
  by_contra hlt
  push Not at hlt
  exact hhull (hullDim_eq_two_of_fin6_finrank3_three_le_dist hdim hlt)

/-! ### Doubly-Even Restriction for `[8, 4, ≥ 4]` and `[7, 3, ≥ 4]` -/

private lemma hammingNorm_add_hammingNorm_add_eq {n : ℕ} (c x : Fin n → ZMod 2) :
    hammingNorm x + hammingNorm (x + c) =
      hammingNorm c + 2 * (Finset.univ.filter fun i ↦ c i = 0 ∧ x i ≠ 0).card := by
  have h1 := hammingNorm_add_eq x c
  have hpart : (Finset.univ.filter fun i ↦ x i ≠ 0).card =
      (Finset.univ.filter fun i ↦ c i = 0 ∧ x i ≠ 0).card +
      (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ c i ≠ 0).card := by
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ c i = 0 ∧ x i ≠ 0)
        (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ c i ≠ 0) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hnx : hammingNorm x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := rfl
  omega

private lemma four_dvd_hammingNorm_of_four_le_dist_and_codim_le_four {n k : ℕ}
    (hn : n ≤ 8) (hcodim : n ≤ k + 4) (hn6 : 6 ≤ n)
    {B : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) B = k)
    (hdist : 4 ≤ (B : Set (Fin n → ZMod 2)).hammingMinDist)
    {c : Fin n → ZMod 2} (hc : c ∈ B) :
    4 ∣ hammingNorm c := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have hclb : 4 ≤ hammingNorm c :=
    le_trans hdist (Set.hammingMinDist_le_hammingNorm B.zero_mem hc hc0)
  have hcub : hammingNorm c ≤ n := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := c)
  by_cases h48 : hammingNorm c = 4 ∨ hammingNorm c = 8
  · rcases h48 with h4 | h8 <;> omega
  have hw567 : hammingNorm c = 5 ∨ hammingNorm c = 6 ∨ hammingNorm c = 7 := by omega
  let Z := {i : Fin n // c i = 0}
  have hcardZ : Fintype.card Z = n - hammingNorm c := by
    have heq : Z ≃ ↥(TauCeti.zeroCoords c) :=
      Equiv.subtypeEquivRight fun i ↦ (TauCeti.mem_zeroCoords (c := c) (i := i)).symm
    rw [Fintype.card_congr heq, TauCeti.card_zeroCoords, Fintype.card_fin]
  let π : B →ₗ[ZMod 2] (Z → ZMod 2) :=
    { toFun := fun x j ↦ (x : Fin n → ZMod 2) j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : LinearMap.ker π ≤ Submodule.span (ZMod 2) {⟨c, hc⟩} := by
    intro x hx
    by_cases hx0 : (x : Fin n → ZMod 2) = 0
    · have : x = 0 := Subtype.ext hx0
      rw [this]
      exact Submodule.zero_mem _
    by_cases hxc : (x : Fin n → ZMod 2) = c
    · have : x = ⟨c, hc⟩ := Subtype.ext hxc
      rw [this]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hxc0 : (x : Fin n → ZMod 2) + c ≠ 0 := add_ne_zero_of_ne_zmod2 hxc
    have hzero : (Finset.univ.filter fun i ↦ c i = 0 ∧ (x : Fin n → ZMod 2) i ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hci
      have hpi := congr_fun (LinearMap.mem_ker.mp hx) ⟨i, hci.1⟩
      exact hci.2 hpi
    have hsum := hammingNorm_add_hammingNorm_add_eq c (x : Fin n → ZMod 2)
    rw [hzero, mul_zero, add_zero] at hsum
    have hlb1 : 4 ≤ hammingNorm (x : Fin n → ZMod 2) :=
      le_trans hdist (Set.hammingMinDist_le_hammingNorm B.zero_mem x.2 hx0)
    have hlb2 : 4 ≤ hammingNorm ((x : Fin n → ZMod 2) + c) :=
      le_trans hdist (Set.hammingMinDist_le_hammingNorm B.zero_mem (B.add_mem x.2 hc) hxc0)
    omega
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.ker π)
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({⟨c, hc⟩} : Set B)) :=
          Submodule.finrank_mono hker_le
      _ = 1 := finrank_span_singleton (fun h ↦ hc0 (congr_arg Subtype.val h))
  have hnr := LinearMap.finrank_range_add_finrank_ker π
  rw [hdim] at hnr
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π) ≤ Fintype.card Z := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range π)
  rcases hw567 with hw5 | hw6 | hw7
  · have hZpos : 0 < Fintype.card Z := by omega
    have hrange_eq : Module.finrank (ZMod 2) (LinearMap.range π) =
        Module.finrank (ZMod 2) (Z → ZMod 2) := by
      rw [Module.finrank_pi]
      omega
    have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrange_eq
    have : Nonempty Z := Fintype.card_pos_iff.mp hZpos
    let j0 : Z := Classical.arbitrary Z
    have hmem : Pi.single (M := fun _ ↦ ZMod 2) j0 1 ∈ LinearMap.range π := by
      rw [htop]
      trivial
    obtain ⟨x, hxπ⟩ := hmem
    have hx0 : (x : Fin n → ZMod 2) ≠ 0 := by
      intro h0
      have h1 := congr_fun hxπ j0
      simp [π, h0] at h1
    have hxc0 : (x : Fin n → ZMod 2) + c ≠ 0 := by
      intro h0
      have h1 : (x : Fin n → ZMod 2) j0.1 + c j0.1 = 0 := congr_fun h0 j0.1
      have h2 : (x : Fin n → ZMod 2) j0.1 = 1 := by
        simpa [π] using congr_fun hxπ j0
      rw [h2, j0.2, add_zero] at h1
      exact one_ne_zero h1
    have hfilt : (Finset.univ.filter fun i ↦ c i = 0 ∧ (x : Fin n → ZMod 2) i ≠ 0) = {j0.1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hci, hxi⟩
        have h2 := congr_fun hxπ ⟨i, hci⟩
        by_contra hne
        have hneZ : (⟨i, hci⟩ : Z) ≠ j0 := fun heq ↦ hne (congr_arg Subtype.val heq)
        have h2' : (x : Fin n → ZMod 2) i = 0 := by
          simpa [π, hneZ] using h2
        exact hxi h2'
      · rintro rfl
        refine ⟨j0.2, ?_⟩
        have h2 : (x : Fin n → ZMod 2) j0.1 = 1 := by
          simpa [π] using congr_fun hxπ j0
        rw [h2]
        exact one_ne_zero
    have hsum := hammingNorm_add_hammingNorm_add_eq c (x : Fin n → ZMod 2)
    rw [hfilt, Finset.card_singleton, hw5] at hsum
    have hlb1 : 4 ≤ hammingNorm (x : Fin n → ZMod 2) :=
      le_trans hdist (Set.hammingMinDist_le_hammingNorm B.zero_mem x.2 hx0)
    have hlb2 : 4 ≤ hammingNorm ((x : Fin n → ZMod 2) + c) :=
      le_trans hdist (Set.hammingMinDist_le_hammingNorm B.zero_mem (B.add_mem x.2 hc) hxc0)
    omega
  · omega
  · omega

/-- Every codeword of an `[8, 4, ≥ 4]` binary linear code has Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_of_fin8_finrank4_four_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 8)}
    (hdim : Module.finrank (ZMod 2) B = 4)
    (hdist : 4 ≤ (B : Set (Fin 8 → ZMod 2)).hammingMinDist)
    {c : Fin 8 → ZMod 2} (hc : c ∈ B) :
    4 ∣ hammingNorm c :=
  four_dvd_hammingNorm_of_four_le_dist_and_codim_le_four
    (by omega) (by omega) (by omega) hdim hdist hc

/-- Every `[8, 4, ≥ 4]` binary linear code is self-orthogonal (hence self-dual) and has hull
dimension `4`. -/
theorem hullDim_eq_four_of_fin8_finrank4_four_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 8)}
    (hdim : Module.finrank (ZMod 2) B = 4)
    (hdist : 4 ≤ (B : Set (Fin 8 → ZMod 2)).hammingMinDist) :
    B.hullDim = 4 := by
  have hDE : TauCeti.BinaryCode.IsDoublyEven B :=
    TauCeti.BinaryCode.isDoublyEven_iff.mpr fun _ hc ↦
      four_dvd_hammingNorm_of_fin8_finrank4_four_le_dist hdim hdist hc
  rw [hDE.isSelfOrthogonal.hullDim_eq_finrank, hdim]

/-- Every codeword of a `[7, 3, ≥ 4]` binary linear code has Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_of_fin7_finrank3_four_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 7)}
    (hdim : Module.finrank (ZMod 2) B = 3)
    (hdist : 4 ≤ (B : Set (Fin 7 → ZMod 2)).hammingMinDist)
    {c : Fin 7 → ZMod 2} (hc : c ∈ B) :
    4 ∣ hammingNorm c :=
  four_dvd_hammingNorm_of_four_le_dist_and_codim_le_four
    (by omega) (by omega) (by omega) hdim hdist hc

/-- Every `[7, 3, ≥ 4]` binary linear code is self-orthogonal and has hull dimension `3`. -/
theorem hullDim_eq_three_of_fin7_finrank3_four_le_dist
    {B : TauCeti.LinearCode (ZMod 2) (Fin 7)}
    (hdim : Module.finrank (ZMod 2) B = 3)
    (hdist : 4 ≤ (B : Set (Fin 7 → ZMod 2)).hammingMinDist) :
    B.hullDim = 3 := by
  have hDE : TauCeti.BinaryCode.IsDoublyEven B :=
    TauCeti.BinaryCode.isDoublyEven_iff.mpr fun _ hc ↦
      four_dvd_hammingNorm_of_fin7_finrank3_four_le_dist hdim hdist hc
  rw [hDE.isSelfOrthogonal.hullDim_eq_finrank, hdim]

/-- Any `[8, 4]` binary code with hull dimension different from `4` has minimum distance at most
`3`. -/
theorem hammingMinDist_le_three_of_fin8_finrank4_hullDim_ne_four
    {B : TauCeti.LinearCode (ZMod 2) (Fin 8)}
    (hdim : Module.finrank (ZMod 2) B = 4) (hhull : B.hullDim ≠ 4) :
    (B : Set (Fin 8 → ZMod 2)).hammingMinDist ≤ 3 := by
  by_contra hlt
  push Not at hlt
  exact hhull (hullDim_eq_four_of_fin8_finrank4_four_le_dist hdim hlt)

/-- Any `[7, 3]` binary code with hull dimension different from `3` has minimum distance at most
`3`. -/
theorem hammingMinDist_le_three_of_fin7_finrank3_hullDim_ne_three
    {B : TauCeti.LinearCode (ZMod 2) (Fin 7)}
    (hdim : Module.finrank (ZMod 2) B = 3) (hhull : B.hullDim ≠ 3) :
    (B : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 3 := by
  by_contra hlt
  push Not at hlt
  exact hhull (hullDim_eq_three_of_fin7_finrank3_four_le_dist hdim hlt)

end Papers.arxiv_2512_12335
