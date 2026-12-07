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

public import Papers.arxiv_2512_12335.Hulls

/-!
# Section 4: Classification and $l_i$-Optimal Free Codes (`arXiv:2512.12335v2`)

Formalizes the Section 4 theory (`L1109–L1165`) of Anup Kushwaha and Om Prakash, *Hulls of Free
Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`): permutation equivalence of free
$E$-codes (`\label{Thm5}`), dot-product and dual permutation invariance (`\label{Thm6}`,
`thm6_dotProduct_reindex`, `thm6_dual_reindex`, `thm6_free_dotProduct_and_dual`),
hull-rank invariance, $l_i$-optimal free codes (`\label{defn2}`), binary reduction via
`kappaLiftCode`, and finite generator-matrix verification lemmas on `Fin k → ZMod 2`.

## Source correspondence

* `Hulls_of_free_linear_codes_over_a_non-unital_ring.tex`,
  Section 4 (`L1109–L1165`), under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding
open InformationTheory.Coding.FineRingECode
open scoped Matrix

/-! ### Permutation Equivalence and Dual Invariance (`\label{Thm5}`, `\label{Thm6}`) -/

section PermutationAndDuality

/-- **Theorem (`\label{Thm5}`, L1117–L1119)**: two free `FineRingE`-linear codes are permutation
equivalent iff their binary residue codes are permutation equivalent. -/
theorem thm5_isPermutationEquivalent_iff_residueCode {ι κ : Type*}
    {C : FineRingECode ι} {D : FineRingECode κ} (hC : C.IsFree) (hD : D.IsFree) :
    C.IsPermutationEquivalent D ↔
      TauCeti.IsPermutationEquivalent C.residueCode D.residueCode :=
  hC.isPermutationEquivalent_iff_residueCode hD

/-- **Theorem (`\label{Thm6}`, part 1, L1125)**: coordinate reindexing along `e : κ ≃ ι`
preserves the Euclidean dot product on `FineRingE`. -/
theorem thm6_dotProduct_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (w z : ι → FineRingE) :
    (fun j ↦ w (e j)) ⬝ᵥ (fun j ↦ z (e j)) = w ⬝ᵥ z :=
  Equiv.sum_comp e fun i ↦ w i * z i

/-- **Theorem (`\label{Thm6}`, part 2, L1126)**: taking the two-sided Euclidean dual commutes
with coordinate reindexing along `e : κ ≃ ι`. -/
theorem thm6_dual_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (C : FineRingECode ι)
    (e : κ ≃ ι) :
    FineRingECode.reindex C.dual e = (FineRingECode.reindex C e).dual :=
  (FineRingECode.dual_reindex C e).symm

private theorem natCard_toZMod2Submodule_eq {n : ℕ} (D : FineRingECode (Fin n)) :
    Nat.card D.toZMod2Submodule = Nat.card D :=
  Nat.card_congr ⟨fun x ↦ ⟨x.1, mem_toZMod2Submodule.mp x.2⟩,
    fun x ↦ ⟨x.1, mem_toZMod2Submodule.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Theorem (`\label{Thm6}`, L1122–L1141)**: for a free `FineRingE`-linear `[n, k]`-code `C`
and a coordinate permutation `e : Equiv.Perm (Fin n)`, permuting coordinates preserves the
Euclidean dot product and commutes with taking the two-sided dual. -/
theorem thm6_free_dotProduct_and_dual {n : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (e : Equiv.Perm (Fin n)) :
    (∀ w z : Fin n → FineRingE,
      (fun j ↦ w (e j)) ⬝ᵥ (fun j ↦ z (e j)) = w ⬝ᵥ z) ∧
      FineRingECode.reindex C.dual e = (FineRingECode.reindex C e).dual := by
  refine ⟨fun w z ↦ thm6_dotProduct_reindex (e : Fin n ≃ Fin n) w z, ?_⟩
  have hle : FineRingECode.reindex C.dual e ≤ (FineRingECode.reindex C e).dual := by
    rw [le_def]; intro y hy; rw [SetLike.mem_coe, mem_dual_iff]
    have hw : (fun i ↦ y (e.symm i)) ∈ C.dual := mem_reindex_iff.mp hy
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hdot := thm6_dotProduct_reindex (e : Fin n ≃ Fin n)
        (fun i ↦ y (e.symm i)) (fun i ↦ z (e.symm i))
      simpa only [Equiv.symm_apply_apply] using
        hdot.trans ((mem_dual_iff.mp hw).1 _ (mem_reindex_iff.mp hz))
    · have hdot := thm6_dotProduct_reindex (e : Fin n ≃ Fin n)
        (fun i ↦ z (e.symm i)) (fun i ↦ y (e.symm i))
      simpa only [Equiv.symm_apply_apply] using
        hdot.trans ((mem_dual_iff.mp hw).2 _ (mem_reindex_iff.mp hz))
  have hfreeL := (isFree_reindex_iff C.dual e).mpr ((isFree_dual_iff C).mpr hC)
  have hfreeR := (isFree_dual_iff _).mpr ((isFree_reindex_iff C e).mpr hC)
  have hsumC := hC.codeRank_add_codeRank_dual
  have hsumR := ((isFree_reindex_iff C e).mpr hC).codeRank_add_codeRank_dual
  rw [Fintype.card_fin] at hsumC hsumR
  rw [codeRank_reindex] at hsumR
  have hrank : (FineRingECode.reindex C.dual e).codeRank =
      (FineRingECode.reindex C e).dual.codeRank := by rw [codeRank_reindex]; omega
  have hcardSub : Nat.card (FineRingECode.reindex C.dual e).toZMod2Submodule =
      Nat.card (FineRingECode.reindex C e).dual.toZMod2Submodule := by
    rw [natCard_toZMod2Submodule_eq, natCard_toZMod2Submodule_eq,
      hfreeL.natCard_eq, hfreeR.natCard_eq, hrank]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (FineRingECode.reindex C.dual e).toZMod2Submodule),
    Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (FineRingECode.reindex C e).dual.toZMod2Submodule), Nat.card_zmod] at hcardSub
  exact toZMod2Submodule_injective <| Submodule.eq_of_le_of_finrank_eq
    (fun x hx ↦ mem_toZMod2Submodule.mpr (hle (mem_toZMod2Submodule.mp hx)))
    (Nat.pow_right_injective (by decide : 1 < 2) hcardSub)

/-! ### Hull and Hull-Rank Invariance (`L1147–L1155`) -/

private theorem reindex_inf {ι κ : Type*} (C D : FineRingECode ι) (e : κ ≃ ι) :
    FineRingECode.reindex (C ⊓ D) e =
      FineRingECode.reindex C e ⊓ FineRingECode.reindex D e := by
  ext y; simp only [mem_carrier, mem_reindex_iff, mem_inf]

/-- **Unnumbered Theorem (proof step, L1152)**: `hull` commutes with coordinate reindexing. -/
theorem hull_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (C : FineRingECode ι) (e : κ ≃ ι) :
    FineRingECode.reindex (hull C) e = hull (FineRingECode.reindex C e) := by
  rw [hull_def, hull_def, reindex_inf, thm6_dual_reindex]

/-- Coordinate reindexing preserves the two-sided hull rank. -/
theorem hullRank_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (C : FineRingECode ι)
    (e : κ ≃ ι) :
    hullRank (FineRingECode.reindex C e) = hullRank C := by
  rw [hullRank_def, hullRank_def, ← hull_reindex, codeRank_reindex]

/-- **Unnumbered Theorem (`L1147–L1155`)**: permutation-equivalent `FineRingE`-linear codes
have identical hull ranks. -/
theorem hullRank_eq_of_isPermutationEquivalent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} (h : C.IsPermutationEquivalent D) :
    hullRank C = hullRank D := by
  rw [isPermutationEquivalent_def] at h
  obtain ⟨e, rfl⟩ := h
  exact hullRank_reindex D e

end PermutationAndDuality

/-! ### `$l_i$-Optimal Free Codes` and Binary Reduction (`\label{defn2}`, `L1159–L1164`) -/

section OptimalHullCodes

/-- **Definition (`\label{defn2}`, L1159–L1161)**: a `FineRingE`-linear code `C` is
`l`-optimal (`l_i`-optimal) if `C` is free with `hullRank C = l` and maximizes minimum Hamming
distance among all free codes of the same length, rank `C.codeRank`, and hull rank `l`. -/
def IsOptimalHullCode {ι : Type*} [Fintype ι] (C : FineRingECode ι) (l : ℕ) : Prop :=
  C.IsFree ∧ hullRank C = l ∧
    ∀ D : FineRingECode ι, D.IsFree → D.codeRank = C.codeRank → hullRank D = l →
      (D : Set (ι → FineRingE)).hammingMinDist ≤ (C : Set (ι → FineRingE)).hammingMinDist

/-- Definitional unfolding of `IsOptimalHullCode`. -/
theorem isOptimalHullCode_def {ι : Type*} [Fintype ι] (C : FineRingECode ι) (l : ℕ) :
    IsOptimalHullCode C l ↔ C.IsFree ∧ hullRank C = l ∧
      ∀ D : FineRingECode ι, D.IsFree → D.codeRank = C.codeRank → hullRank D = l →
        (D : Set (ι → FineRingE)).hammingMinDist ≤ (C : Set (ι → FineRingE)).hammingMinDist :=
  Iff.rfl

/-- Characterization of `IsOptimalHullCode` in terms of its defining conditions. -/
theorem isOptimalHullCode_iff {ι : Type*} [Fintype ι] (C : FineRingECode ι) (l : ℕ) :
    IsOptimalHullCode C l ↔ C.IsFree ∧ hullRank C = l ∧
      ∀ D : FineRingECode ι, D.IsFree → D.codeRank = C.codeRank → hullRank D = l →
        (D : Set (ι → FineRingE)).hammingMinDist ≤ (C : Set (ι → FineRingE)).hammingMinDist :=
  Iff.rfl

/-- An `l`-optimal code is free. -/
theorem IsOptimalHullCode.isFree {ι : Type*} [Fintype ι] {C : FineRingECode ι} {l : ℕ}
    (h : IsOptimalHullCode C l) : C.IsFree := ((isOptimalHullCode_def C l).mp h).1

/-- An `l`-optimal code has hull rank `l`. -/
theorem IsOptimalHullCode.hullRank_eq {ι : Type*} [Fintype ι] {C : FineRingECode ι} {l : ℕ}
    (h : IsOptimalHullCode C l) : hullRank C = l := ((isOptimalHullCode_def C l).mp h).2.1

/-- An `l`-optimal code maximizes minimum Hamming distance in its `(rank, hullRank)` class. -/
theorem IsOptimalHullCode.le_hammingMinDist {ι : Type*} [Fintype ι] {C : FineRingECode ι} {l : ℕ}
    (h : IsOptimalHullCode C l) {D : FineRingECode ι} (hD : D.IsFree)
    (hrank : D.codeRank = C.codeRank) (hhull : hullRank D = l) :
    (D : Set (ι → FineRingE)).hammingMinDist ≤ (C : Set (ι → FineRingE)).hammingMinDist :=
  ((isOptimalHullCode_def C l).mp h).2.2 D hD hrank hhull

/-- Coordinate reindexing preserves `l`-optimality. -/
theorem isOptimalHullCode_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : FineRingECode ι) (e : κ ≃ ι) (l : ℕ) :
    IsOptimalHullCode (FineRingECode.reindex C e) l ↔ IsOptimalHullCode C l := by
  rw [isOptimalHullCode_def, isOptimalHullCode_def, isFree_reindex_iff, hullRank_reindex,
    codeRank_reindex, hammingMinDist_reindex]
  refine ⟨fun ⟨hf, hh, hm⟩ ↦ ⟨hf, hh, fun D hD hr hd ↦ ?_⟩,
    fun ⟨hf, hh, hm⟩ ↦ ⟨hf, hh, fun D hD hr hd ↦ ?_⟩⟩
  · simpa [hammingMinDist_reindex] using hm (FineRingECode.reindex D e)
      ((isFree_reindex_iff D e).mpr hD) (by rwa [codeRank_reindex]) (by rwa [hullRank_reindex])
  · simpa [hammingMinDist_reindex] using hm (FineRingECode.reindex D e.symm)
      ((isFree_reindex_iff D e.symm).mpr hD)
      (by rwa [codeRank_reindex]) (by rwa [hullRank_reindex])

/-- `l`-optimality is preserved under permutation equivalence. -/
theorem IsOptimalHullCode.of_isPermutationEquivalent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} {l : ℕ}
    (hCD : C.IsPermutationEquivalent D) (hD : IsOptimalHullCode D l) :
    IsOptimalHullCode C l := by
  rw [isPermutationEquivalent_def] at hCD
  obtain ⟨e, rfl⟩ := hCD
  exact (isOptimalHullCode_reindex_iff D e l).mpr hD

/-- Canonical free `FineRingE`-linear lift `kappaLiftCode B` of a binary linear code `B`,
consisting of all `x` with `FineRingE.piVec x ∈ B` and `FineRingE.zetaPartVec x ∈ B`. -/
def kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) : FineRingECode ι where
  carrier := {x : ι → FineRingE | FineRingE.piVec x ∈ B ∧ FineRingE.zetaPartVec x ∈ B}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, FineRingE.piVec_add, FineRingE.zetaPartVec_add]
    exact ⟨B.add_mem hx.1 hy.1, B.add_mem hx.2 hy.2⟩
  left_mul_mem' a {x} hx := by
    have hpi : FineRingE.piVec (fun i ↦ a * x i) = a.res • FineRingE.piVec x := by funext i; simp
    have hzp : FineRingE.zetaPartVec (fun i ↦ a * x i) = a.tor • FineRingE.piVec x := by
      funext i; simp
    simp only [Set.mem_ofPred_eq, hpi, hzp]
    exact ⟨B.smul_mem a.res hx.1, B.smul_mem a.tor hx.1⟩

/-- Membership characterization for `kappaLiftCode B`. -/
@[simp] theorem mem_kappaLiftCode {ι : Type*} {B : TauCeti.LinearCode (ZMod 2) ι}
    {x : ι → FineRingE} :
    x ∈ kappaLiftCode B ↔ FineRingE.piVec x ∈ B ∧ FineRingE.zetaPartVec x ∈ B :=
  Iff.rfl

/-- Carrier set characterization for `kappaLiftCode B`. -/
theorem coe_kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B : Set (ι → FineRingE)) =
      {x : ι → FineRingE | FineRingE.piVec x ∈ B ∧ FineRingE.zetaPartVec x ∈ B} := by
  ext x; rw [SetLike.mem_coe, mem_kappaLiftCode, Set.mem_ofPred_eq]

/-- The residue code of `kappaLiftCode B` is `B`. -/
@[simp] theorem residueCode_kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B).residueCode = B := by
  ext u; rw [mem_residueCode]
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ (mem_kappaLiftCode.mp hx).1, fun hu ↦
    ⟨FineRingE.kappaVec u, mem_kappaLiftCode.mpr ⟨by simpa, by simp⟩, FineRingE.piVec_kappaVec u⟩⟩

/-- The torsion code of `kappaLiftCode B` is `B`. -/
@[simp] theorem torsionCode_kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B).torsionCode = B := by
  ext v; rw [mem_torsionCode, mem_kappaLiftCode]; simp

/-- Every `kappaLiftCode B` is free. -/
@[simp] theorem isFree_kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B).IsFree := by
  rw [isFree_def, residueCode_kappaLiftCode, torsionCode_kappaLiftCode]

/-- The rank of `kappaLiftCode B` equals `Module.finrank (ZMod 2) B`. -/
@[simp] theorem codeRank_kappaLiftCode {ι : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B).codeRank = Module.finrank (ZMod 2) B := by
  rw [codeRank_def, residueCode_kappaLiftCode]

/-- The hull rank of `kappaLiftCode B` equals `B.hullDim`. -/
@[simp] theorem hullRank_kappaLiftCode {ι : Type*} [Fintype ι]
    (B : TauCeti.LinearCode (ZMod 2) ι) :
    hullRank (kappaLiftCode B) = B.hullDim := by
  rw [thm3_hullRank_eq_hullDim (isFree_kappaLiftCode B), residueCode_kappaLiftCode]

/-- The minimum Hamming distance of `kappaLiftCode B` equals that of `B`. -/
@[simp] theorem hammingMinDist_kappaLiftCode {ι : Type*} [Fintype ι]
    (B : TauCeti.LinearCode (ZMod 2) ι) :
    ((kappaLiftCode B : FineRingECode ι) : Set (ι → FineRingE)).hammingMinDist =
      (B : Set (ι → ZMod 2)).hammingMinDist := by
  rw [(isFree_kappaLiftCode B).hammingMinDist_eq_residueCode, residueCode_kappaLiftCode]

/-- Every free code `C` equals `kappaLiftCode C.residueCode`. -/
theorem kappaLiftCode_residueCode_of_isFree {ι : Type*} {C : FineRingECode ι} (hC : C.IsFree) :
    kappaLiftCode C.residueCode = C := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp [(isFree_def C).mp hC]

/-- `kappaLiftCode G.generatedBy = FineRingECode.generatedBy (FineRingE.kappaMatrix G)`. -/
theorem kappaLiftCode_generatedBy {ρ ι : Type*} [Fintype ρ] (G : Matrix ρ ι (ZMod 2)) :
    kappaLiftCode G.generatedBy = FineRingECode.generatedBy (FineRingE.kappaMatrix G) := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- `kappaLiftCode` commutes with coordinate reindexing. -/
theorem kappaLiftCode_reindex {ι κ : Type*} (B : TauCeti.LinearCode (ZMod 2) ι) (e : κ ≃ ι) :
    FineRingECode.reindex (kappaLiftCode B) e = kappaLiftCode (TauCeti.reindex B e) := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_reindex, torsionCode_reindex]; simp

/-- `kappaLiftCode` commutes with taking the Euclidean dual. -/
theorem kappaLiftCode_dual {ι : Type*} [Fintype ι] (B : TauCeti.LinearCode (ZMod 2) ι) :
    (kappaLiftCode B).dual = kappaLiftCode B.euclideanDual := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_dual, torsionCode_dual]; simp

/-- `kappaLiftCode` commutes with taking the two-sided Euclidean hull. -/
theorem kappaLiftCode_hull {ι : Type*} [Fintype ι] (B : TauCeti.LinearCode (ZMod 2) ι) :
    hull (kappaLiftCode B) = kappaLiftCode B.euclideanHull := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_hull, torsionCode_hull]
  simp [Submodule.euclideanHull_def, inf_comm]

/-- The `kappa`-lift of `⊥` is `⊥`. -/
@[simp] theorem kappaLiftCode_bot {ι : Type*} :
    kappaLiftCode (⊥ : TauCeti.LinearCode (ZMod 2) ι) = ⊥ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- The `kappa`-lift of `⊤` is `⊤`. -/
@[simp] theorem kappaLiftCode_top {ι : Type*} :
    kappaLiftCode (⊤ : TauCeti.LinearCode (ZMod 2) ι) = ⊤ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- **Binary Reduction (`L1164`)**: `C` is `l`-optimal iff `C` is free,
`C.residueCode.hullDim = l`, and `C.residueCode` maximizes minimum distance among binary
`[n, C.codeRank]`-codes of hull dimension `l`. -/
theorem isOptimalHullCode_iff_binary {ι : Type*} [Fintype ι] (C : FineRingECode ι) (l : ℕ) :
    IsOptimalHullCode C l ↔
      C.IsFree ∧ C.residueCode.hullDim = l ∧
        ∀ B : TauCeti.LinearCode (ZMod 2) ι,
          Module.finrank (ZMod 2) B = C.codeRank → B.hullDim = l →
          (B : Set (ι → ZMod 2)).hammingMinDist ≤
            (C.residueCode : Set (ι → ZMod 2)).hammingMinDist := by
  rw [isOptimalHullCode_def]
  refine ⟨fun ⟨hCf, hCh, hmax⟩ ↦ ⟨hCf, by rwa [← thm3_hullRank_eq_hullDim hCf], fun B hd hh ↦ ?_⟩,
    fun ⟨hCf, hCh, hBmax⟩ ↦ ⟨hCf, by rwa [thm3_hullRank_eq_hullDim hCf], fun D hDf hd hh ↦ ?_⟩⟩
  · have hD := hmax (kappaLiftCode B) (isFree_kappaLiftCode B)
      (by rwa [codeRank_kappaLiftCode]) (by rwa [hullRank_kappaLiftCode])
    rwa [hammingMinDist_kappaLiftCode, hCf.hammingMinDist_eq_residueCode] at hD
  · have hB := hBmax D.residueCode (by rwa [← codeRank_def])
      (by rwa [← thm3_hullRank_eq_hullDim hDf])
    rwa [← hDf.hammingMinDist_eq_residueCode, ← hCf.hammingMinDist_eq_residueCode] at hB

/-- **Binary Optimality Lifting**: lifts a binary `[n, k, d]`-code `G.generatedBy` of hull
dimension `l` and optimal binary distance `d` to an `l`-optimal free code over `FineRingE`. -/
theorem isOptimalHullCode_of_binary_optimal {n k l d : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hdim : Module.finrank (ZMod 2) G.generatedBy = k)
    (hhull : G.generatedBy.hullDim = l)
    (hdist : (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d)
    (hub : ∀ B : TauCeti.LinearCode (ZMod 2) (Fin n),
      Module.finrank (ZMod 2) B = k → B.hullDim = l →
        (B : Set (Fin n → ZMod 2)).hammingMinDist ≤ d) :
    IsOptimalHullCode (FineRingECode.generatedBy (FineRingE.kappaMatrix G)) l := by
  rw [isOptimalHullCode_iff_binary]
  refine ⟨isFree_generatedBy_kappaMatrix G, by rwa [residueCode_generatedBy_kappaMatrix], ?_⟩
  intro B hBdim hBhull
  rw [codeRank_def, residueCode_generatedBy_kappaMatrix, hdim] at hBdim
  rw [residueCode_generatedBy_kappaMatrix, hdist]
  exact hub B hBdim hBhull

end OptimalHullCodes

/-! ### Finite Verification Lemmas for Small Binary Generator Matrices -/

section FiniteVerification

/-- Row linear independence for `G : Matrix (Fin k) (Fin n) (ZMod 2)` via nonzero message
check on `Fin k → ZMod 2`. -/
theorem linearIndependent_row_of_forall_vecMul {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (h : ∀ a : Fin k → ZMod 2, a ≠ 0 → a ᵥ* G ≠ 0) :
    LinearIndependent (ZMod 2) G.row := by
  rw [← Matrix.vecMul_injective_iff]
  intro a b hab
  dsimp only at hab
  by_contra hne
  exact h (a - b) (sub_ne_zero.mpr hne) (by rw [Matrix.sub_vecMul, hab, sub_self])

/-- Dimension of `G.generatedBy` for `G : Matrix (Fin k) (Fin n) (ZMod 2)` with linearly
independent rows. -/
theorem finrank_generatedBy_eq_of_linearIndependent {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hli : LinearIndependent (ZMod 2) G.row) :
    Module.finrank (ZMod 2) G.generatedBy = k := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) hli
  simpa [Fintype.card_fin] using hcard.symm

/-- Hull dimension of `G.generatedBy` via the cardinality of `{a | a ᵥ* (G * Gᵀ) = 0}`. -/
theorem hullDim_generatedBy_eq_of_card {n k l : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hli : LinearIndependent (ZMod 2) G.row)
    (hcard : (Finset.univ.filter fun a : Fin k → ZMod 2 ↦ a ᵥ* (G * Gᵀ) = 0).card = 2 ^ l) :
    G.generatedBy.hullDim = l := by
  have hpow : Nat.card G.generatedBy.euclideanHull = 2 ^ G.generatedBy.hullDim := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Submodule.hullDim_def]
  let eker : LinearMap.ker (G * Gᵀ).vecMulLinear ≃
      {a : Fin k → ZMod 2 // a ᵥ* (G * Gᵀ) = 0} :=
    { toFun := fun a ↦ ⟨a.1, (LinearMap.mem_ker.mp a.2 : (G * Gᵀ).vecMulLinear a.1 = 0)⟩
      invFun := fun a ↦ ⟨a.1, LinearMap.mem_ker.mpr a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnat := Nat.card_congr (Matrix.kerVecMulLinearMulTransposeEquivEuclideanHull hli).toEquiv
  rw [Nat.card_congr eker, Nat.card_eq_fintype_card, Fintype.card_subtype, hcard, hpow] at hnat
  exact (Nat.pow_right_injective (by decide : 1 < 2) hnat).symm

/-- Exact minimum Hamming distance of `G.generatedBy` via nonzero message vectors together
with a witness `a₀ ≠ 0` of weight `d`. -/
theorem hammingMinDist_generatedBy_eq_of_forall {n k d : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hli : LinearIndependent (ZMod 2) G.row)
    (a₀ : Fin k → ZMod 2) (ha₀ : a₀ ≠ 0) (hnorm : hammingNorm (a₀ ᵥ* G) = d)
    (hall : ∀ a : Fin k → ZMod 2, a ≠ 0 → d ≤ hammingNorm (a ᵥ* G)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  have hinj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr hli
  have hzero : (0 : Fin k → ZMod 2) ᵥ* G = 0 := Matrix.zero_vecMul G
  have hmem₀ : a₀ ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
  have hne₀ : a₀ ᵥ* G ≠ 0 := fun h0 ↦ ha₀ (hinj (h0.trans hzero.symm))
  have hle : (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist ≤ d :=
    (Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hmem₀ hne₀).trans hnorm.le
  have hAddNe : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne₀ (AddSubgroup.mem_bot.mp (hbot ▸ hmem₀))
  have hge : d ≤ (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist := by
    change d ≤ ((G.generatedBy.toAddSubgroup : AddSubgroup (Fin n → ZMod 2)) :
      Set (Fin n → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hAddNe]
    rintro x hx hx0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact hall a fun h0 ↦ hx0 (by rw [h0, hzero])
  exact le_antisymm hle hge

/-- Permutation equivalence of `FineRingECode.generatedBy (FineRingE.kappaMatrix G₁)` and
`FineRingECode.generatedBy (FineRingE.kappaMatrix G₂)` from `TauCeti.reindex G₂.generatedBy e =
G₁.generatedBy`. -/
theorem isPermutationEquivalent_generatedBy_kappaMatrix_of_reindex
    {ρ₁ ρ₂ ι κ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {G₁ : Matrix ρ₁ ι (ZMod 2)} {G₂ : Matrix ρ₂ κ (ZMod 2)}
    (e : ι ≃ κ) (h : TauCeti.reindex G₂.generatedBy e = G₁.generatedBy) :
    (FineRingECode.generatedBy (FineRingE.kappaMatrix G₁)).IsPermutationEquivalent
      (FineRingECode.generatedBy (FineRingE.kappaMatrix G₂)) := by
  rw [thm5_isPermutationEquivalent_iff_residueCode
    (isFree_generatedBy_kappaMatrix G₁) (isFree_generatedBy_kappaMatrix G₂),
    residueCode_generatedBy_kappaMatrix, residueCode_generatedBy_kappaMatrix, ← h]
  exact TauCeti.isPermutationEquivalent_reindex G₂.generatedBy e

private theorem reindex_generatedBy_eq_of_le {n k : ℕ}
    {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod 2)} (e : Fin n ≃ Fin n)
    (hli₁ : LinearIndependent (ZMod 2) G₁.row) (hli₂ : LinearIndependent (ZMod 2) G₂.row)
    (hle : G₁.generatedBy ≤ (G₂.submatrix id e).generatedBy) :
    TauCeti.reindex G₂.generatedBy e = G₁.generatedBy := by
  rw [TauCeti.reindex_def, ← Matrix.generatedBy_submatrix_equiv]
  have hfin : Module.finrank (ZMod 2) G₁.generatedBy =
      Module.finrank (ZMod 2) (G₂.submatrix id e).generatedBy := by
    rw [finrank_generatedBy_eq_of_linearIndependent G₁ hli₁,
      Matrix.generatedBy_submatrix_equiv, ← TauCeti.reindex_def, TauCeti.finrank_reindex,
      finrank_generatedBy_eq_of_linearIndependent G₂ hli₂]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Verifies `TauCeti.reindex G₂.generatedBy e = G₁.generatedBy` from `P * G₂.submatrix id e =
G₁` when both matrices have `k` linearly independent rows. -/
theorem reindex_generatedBy_eq_of_mul {n k : ℕ}
    {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod 2)} (e : Fin n ≃ Fin n)
    (P : Matrix (Fin k) (Fin k) (ZMod 2))
    (hli₁ : LinearIndependent (ZMod 2) G₁.row) (hli₂ : LinearIndependent (ZMod 2) G₂.row)
    (hP : P * G₂.submatrix id e = G₁) :
    TauCeti.reindex G₂.generatedBy e = G₁.generatedBy := by
  refine reindex_generatedBy_eq_of_le e hli₁ hli₂ (Matrix.generatedBy_le_iff.mpr fun r ↦ ?_)
  refine Matrix.mem_generatedBy_iff.mpr ⟨P.row r, funext fun c ↦ ?_⟩
  simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using congr_fun (congr_fun hP r) c

/-- Verifies `TauCeti.reindex G₂.generatedBy e = G₁.generatedBy` by checking every row of `G₁`
lies in `(G₂.submatrix id e).generatedBy`. -/
theorem reindex_generatedBy_eq_of_forall {n k : ℕ}
    {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod 2)} (e : Fin n ≃ Fin n)
    (hli₁ : LinearIndependent (ZMod 2) G₁.row) (hli₂ : LinearIndependent (ZMod 2) G₂.row)
    (hsub : ∀ r : Fin k, ∃ a : Fin k → ZMod 2, a ᵥ* (G₂.submatrix id e) = G₁.row r) :
    TauCeti.reindex G₂.generatedBy e = G₁.generatedBy :=
  reindex_generatedBy_eq_of_le e hli₁ hli₂
    (Matrix.generatedBy_le_iff.mpr fun r ↦ Matrix.mem_generatedBy_iff.mpr (hsub r))

/-- Exhaustion of universal quantification on `Fin 0 → α`. -/
theorem forall_fin_zero_vec {α : Type*} (P : (Fin 0 → α) → Prop) :
    (∀ a : Fin 0 → α, P a) ↔ P Fin.elim0 :=
  ⟨fun h ↦ h Fin.elim0, fun h a ↦ by rwa [Subsingleton.elim a Fin.elim0]⟩

/-- Inductive step splitting universal quantification on `Fin (k + 1) → α` along `Fin.cons`. -/
theorem forall_fin_succ_vec {k : ℕ} {α : Type*} (P : (Fin (k + 1) → α) → Prop) :
    (∀ a : Fin (k + 1) → α, P a) ↔ ∀ x : α, ∀ a : Fin k → α, P (Fin.cons x a) :=
  ⟨fun h x a ↦ h (Fin.cons x a), fun h a ↦ by rw [← Fin.cons_self_tail a]; exact h (a 0) _⟩

/-- Cardinality of a filtered subset of `Fin 0 → α`. -/
theorem card_filter_fin_zero_vec {α : Type*} [Fintype α]
    (P : (Fin 0 → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = if P Fin.elim0 then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim a Fin.elim0
  rw [huniv]
  by_cases h : P Fin.elim0 <;> simp [Finset.filter_singleton, h]

/-- Inductive step splitting `(Finset.univ.filter P).card` on `Fin (k + 1) → α` as a sum over
the head coordinate `x : α`. -/
theorem card_filter_fin_succ_vec {k : ℕ} {α : Type*} [Fintype α]
    (P : (Fin (k + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ x : α, (Finset.univ.filter fun a : Fin k → α ↦ P (Fin.cons x a)).card := by
  classical
  let e : {a : Fin (k + 1) → α // P a} ≃ (x : α) × {a : Fin k → α // P (Fin.cons x a)} :=
    { toFun := fun a ↦ ⟨a.1 0, ⟨Fin.tail a.1, by simpa [Fin.cons_self_tail] using a.2⟩⟩
      invFun := fun p ↦ ⟨Fin.cons p.1 p.2.1, p.2.2⟩
      left_inv := fun a ↦ Subtype.ext (Fin.cons_self_tail a.1)
      right_inv := fun ⟨x, ⟨a, ha⟩⟩ ↦ by
        dsimp only
        refine Sigma.ext (by simp) ?_
        exact (Subtype.heq_iff_coe_eq fun b ↦ by simp).mpr (by simp) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_subtype]

end FiniteVerification

end Papers.arxiv_2512_12335
