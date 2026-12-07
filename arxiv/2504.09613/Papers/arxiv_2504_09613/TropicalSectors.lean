module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.Defs

/-!
# Tropical Edge-Removal Sector Chains and Hepp Bound Expansion

Formalizes Step 1 transition probabilities and sector chain normalization from Sections 2.3 and
2.6 (`feynsamp.tex:148-168`, `feynsamp.tex:374`, `feynsamp.tex:1132-1163`) of
`feynsamp.tex` (`arXiv:2504.09613v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».remSubgraph`, `Papers.«arxiv-2504.09613».remEdgeSet`,
  `Papers.«arxiv-2504.09613».tropStepProb`, `Papers.«arxiv-2504.09613».sectorProb`.
- `Papers.«arxiv-2504.09613».sum_tropStepProb_eq_one`,
  `Papers.«arxiv-2504.09613».prod_tropStepProb_eq_sectorProb`,
  `Papers.«arxiv-2504.09613».heppBound_eq_sum_inv_prod_genDeg`,
  `Papers.«arxiv-2504.09613».sum_sectorProb_eq_one`.

## Source correspondence

- Section 2.3 (`feynsamp.tex:148-168`) and Appendix A (`feynsamp.tex:1132-1163`): edge-removal
  transition probabilities `p_γ(e)`, telescoping sector probabilities `sectorProb`, and the
  permutation-sum identity `J(G) = ∑_π ∏_k ω(γ_k)⁻¹`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09613

open Set
open scoped Graph

/-! ### Path Probabilities, Sector Chains, and `J(G) = ∑_π ∏ 1/ω(γ_k)` -/

section SectorChains

variable {α β : Type*} {G : Graph α β}

/-- Remaining edge finset after `k` edge removals along an ordering `π : Fin n ≃ E(G)`. -/
def remSubgraph [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) : Finset E(G) :=
  Finset.univ.filter fun e ↦ k.val ≤ (π.symm e).val

/-- Unfolding characterization of `remSubgraph`. -/
theorem remSubgraph_def [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    remSubgraph π k = Finset.univ.filter fun e ↦ k.val ≤ (π.symm e).val := by rw [remSubgraph]

/-- Membership characterization for `remSubgraph`. -/
@[simp]
theorem mem_remSubgraph_iff [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1))
    (e : E(G)) : e ∈ remSubgraph π k ↔ k.val ≤ (π.symm e).val := by
  simp only [remSubgraph_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Before any edge removals, `remSubgraph π 0 = Finset.univ`. -/
@[simp] theorem remSubgraph_zero [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) :
    remSubgraph π 0 = Finset.univ := by ext e; simp

/-- After all `n` edge removals, `remSubgraph π (Fin.last n) = ∅`. -/
@[simp] theorem remSubgraph_last [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) :
    remSubgraph π (Fin.last n) = ∅ := by
  ext e; simp only [mem_remSubgraph_iff, Fin.val_last, Finset.notMem_empty, iff_false, not_le]
  exact (π.symm e).isLt

/-- Removing the `i`-th edge along `π` erases `π i` from `remSubgraph π i.castSucc`. -/
theorem remSubgraph_succ [Fintype E(G)] [DecidableEq E(G)] {n : ℕ} (π : Fin n ≃ E(G))
    (i : Fin n) : remSubgraph π i.succ = (remSubgraph π i.castSucc).erase (π i) := by
  ext e; simp only [mem_remSubgraph_iff, Fin.val_succ, Finset.mem_erase, Fin.val_castSucc]
  refine ⟨fun h ↦ ⟨fun he ↦ by rw [he, Equiv.symm_apply_apply] at h; omega, Nat.le_of_succ_le h⟩,
    fun ⟨hne, hle⟩ ↦ ?_⟩
  have hv : (π.symm e).val ≠ i.val := fun h ↦ hne ((Equiv.symm_apply_eq π).mp (Fin.ext h))
  omega

/-- Cardinality of `remSubgraph π k` equals `n - k.val`. -/
theorem card_remSubgraph [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    (remSubgraph π k).card = n - k.val := by
  rw [← Nat.card_Ico k.val n]
  exact Finset.card_bij (fun e _ ↦ (π.symm e).val)
    (fun e he ↦ Finset.mem_Ico.mpr ⟨(mem_remSubgraph_iff π k e).mp he, (π.symm e).isLt⟩)
    (fun _ _ _ _ h ↦ π.symm.injective (Fin.ext h))
    (fun j hj ↦ ⟨π ⟨j, (Finset.mem_Ico.mp hj).2⟩,
      (mem_remSubgraph_iff π k _).mpr (by simpa using (Finset.mem_Ico.mp hj).1), by simp⟩)

/-- Remaining ambient edge subset in `β` after `k` edge removals along `π`. -/
def remEdgeSet [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) : Set β :=
  Subtype.val '' ((remSubgraph π k : Finset E(G)) : Set E(G))

/-- Unfolding characterization of `remEdgeSet`. -/
theorem remEdgeSet_def [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    remEdgeSet π k = Subtype.val '' ((remSubgraph π k : Finset E(G)) : Set E(G)) := by
  rw [remEdgeSet]

/-- Before any edge removals, `remEdgeSet π 0 = E(G)`. -/
@[simp] theorem remEdgeSet_zero [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) :
    remEdgeSet π 0 = E(G) := by
  rw [remEdgeSet_def, remSubgraph_zero, Finset.coe_univ, Set.image_univ, Subtype.range_coe]

/-- After all `n` edge removals, `remEdgeSet π (Fin.last n) = ∅`. -/
@[simp] theorem remEdgeSet_last [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) :
    remEdgeSet π (Fin.last n) = ∅ := by
  rw [remEdgeSet_def, remSubgraph_last, Finset.coe_empty, Set.image_empty]

/-- Stepwise removal identity for `remEdgeSet`. -/
theorem remEdgeSet_succ [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (i : Fin n) :
    remEdgeSet π i.succ = remEdgeSet π i.castSucc \ {(π i).1} := by
  classical rw [remEdgeSet_def, remEdgeSet_def, remSubgraph_succ, Finset.coe_erase,
    Set.image_sdiff Subtype.coe_injective, Set.image_singleton]

/-- `remEdgeSet π` is antitone in the step index `k`. -/
theorem remEdgeSet_anti [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) : Antitone (remEdgeSet π) :=
  fun k _ hkl _ ⟨e, he, hbe⟩ ↦ ⟨e, Finset.mem_coe.mpr ((mem_remSubgraph_iff π k e).mpr
    (le_trans hkl ((mem_remSubgraph_iff π _ e).mp (Finset.mem_coe.mp he)))), hbe⟩

/-- Every `remEdgeSet π k` is contained in `E(G)`. -/
theorem remEdgeSet_subset_edgeSet [Fintype E(G)] {n : ℕ} (π : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    remEdgeSet π k ⊆ E(G) := by rintro b ⟨e, _, rfl⟩; exact e.2

/-- Edge-removal transition probability `p_γ(e) = (J(γ \ e) / ω(γ \ e)) / J(γ)`. -/
noncomputable def tropStepProb (G : Graph α β) [DecidableEq E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Finset E(G)) (e : E(G)) : ℝ :=
  (heppBoundFinset G D ν P m (γ.erase e) /
      genDeg G D ν P m (Subtype.val '' ((γ.erase e : Finset E(G)) : Set E(G)))) /
    heppBoundFinset G D ν P m γ

/-- Unfolding characterization of `tropStepProb`. -/
theorem tropStepProb_def (G : Graph α β) [DecidableEq E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Finset E(G)) (e : E(G)) :
    tropStepProb G D ν P m γ e =
      (heppBoundFinset G D ν P m (γ.erase e) /
          genDeg G D ν P m (Subtype.val '' ((γ.erase e : Finset E(G)) : Set E(G)))) /
        heppBoundFinset G D ν P m γ := by rw [tropStepProb]

/-- Strict positivity of `tropStepProb G D ν P m γ e` when `e ∈ γ` and all nonempty proper
subsets `δ ⊂ γ` satisfy `ω(δ) > 0`. -/
theorem tropStepProb_pos (G : Graph α β) [DecidableEq E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {γ : Finset E(G)} {e : E(G)} (he : e ∈ γ)
    (hω : ∀ δ : Finset E(G), δ.Nonempty → δ ⊂ γ →
      0 < genDeg G D ν P m (Subtype.val '' (δ : Set E(G)))) :
    0 < tropStepProb G D ν P m γ e := by
  rw [tropStepProb_def]; have hss := Finset.erase_ssubset he
  refine div_pos (div_pos (heppBoundFinset_pos D ν P m (γ.erase e)
    fun δ hδne hδss ↦ hω δ hδne (hδss.trans hss)) ?_) (heppBoundFinset_pos D ν P m γ hω)
  rcases (γ.erase e).eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.coe_empty, Set.image_empty, genDeg_empty]; exact one_pos
  · exact hω (γ.erase e) hne hss

/-- Normalization of the edge-removal transition probabilities over `e ∈ γ`:
`∑ e ∈ γ, tropStepProb G D ν P m γ e = 1`. -/
theorem sum_tropStepProb_eq_one (G : Graph α β) [DecidableEq E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {γ : Finset E(G)} (hγ : γ.Nonempty)
    (hω : ∀ δ : Finset E(G), δ.Nonempty → δ ⊂ γ →
      0 < genDeg G D ν P m (Subtype.val '' (δ : Set E(G)))) :
    ∑ e ∈ γ, tropStepProb G D ν P m γ e = 1 := by
  simp_rw [tropStepProb_def, ← Finset.sum_div, ← heppBoundFinset_eq_sum D ν P m hγ]
  exact div_self (heppBoundFinset_pos D ν P m γ hω).ne'

/-- Sector weight `J(G)⁻¹ * ∏ k, ω(γ_{k+1})⁻¹` along an edge ordering `π : Fin n ≃ E(G)`. -/
noncomputable def sectorProb (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G)) : ℝ :=
  (heppBound G D ν P m)⁻¹ *
    ∏ i : Fin (n - 1), (genDeg G D ν P m (remEdgeSet π ⟨i.1 + 1, by omega⟩))⁻¹

/-- Unfolding characterization of `sectorProb`. -/
theorem sectorProb_def (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G)) :
    sectorProb G D ν P m π = (heppBound G D ν P m)⁻¹ *
      ∏ i : Fin (n - 1), (genDeg G D ν P m (remEdgeSet π ⟨i.1 + 1, by omega⟩))⁻¹ := by
  rw [sectorProb]

/-- Strict positivity of `sectorProb G D ν P m π` when every nonempty proper subgraph has
`ω(γ) > 0`. -/
theorem sectorProb_pos (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ} (π : Fin n ≃ E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    0 < sectorProb G D ν P m π := by
  rw [sectorProb_def]
  refine mul_pos (inv_pos.mpr (heppBound_pos G D ν P m hω)) (Finset.prod_pos fun i _ ↦ ?_)
  have hi : i.1 < n - 1 := i.isLt
  refine inv_pos.mpr (hω _ (by rw [← Finset.card_pos, card_remSubgraph]; dsimp; omega) fun h ↦ ?_)
  have hc := congrArg Finset.card h
  rw [card_remSubgraph, Finset.card_univ, ← Fintype.card_congr π, Fintype.card_fin] at hc
  dsimp only at hc; omega

/-- Telescoping product of `tropStepProb` along `π` equals `sectorProb`. -/
theorem prod_tropStepProb_eq_sectorProb (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)]
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {n : ℕ}
    (π : Fin n ≃ E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∏ i : Fin n, tropStepProb G D ν P m (remSubgraph π i.castSucc) (π i) =
      sectorProb G D ν P m π := by
  cases n with
  | zero =>
    have hE : (Finset.univ : Finset E(G)) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ, ← Fintype.card_congr π, Fintype.card_fin]
    simp [sectorProb_def, heppBound_def, hE]
  | succ m' =>
    let J := heppBoundFinset G D ν P m; let R := remSubgraph π
    have hJ_pos (k : Fin (m' + 2)) : 0 < J (R k) := heppBoundFinset_pos D ν P m (R k)
      fun δ hδne hδss ↦
        hω δ hδne (Finset.ssubset_univ_iff.mp (hδss.trans_le (Finset.subset_univ _)))
    have hprod : ∀ k (hk : k ≤ m' + 1),
        ∏ i : Fin k, (J (R ⟨i.1 + 1, by omega⟩) / J (R ⟨i.1, by omega⟩)) =
          J (R ⟨k, by omega⟩) / J (R 0) := by
      intro k hk; induction k with
      | zero => simp [(hJ_pos 0).ne']
      | succ k ih =>
        rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk)]; field_simp [(hJ_pos ⟨k, by omega⟩).ne']
    have htele : ∏ i : Fin (m' + 1), (J (R i.succ) / J (R i.castSucc)) =
        (heppBound G D ν P m)⁻¹ := by
      calc ∏ i : Fin (m' + 1), (J (R i.succ) / J (R i.castSucc))
        _ = ∏ i : Fin (m' + 1), (J (R ⟨i.1 + 1, by omega⟩) / J (R ⟨i.1, by omega⟩)) := rfl
        _ = J (R (Fin.last (m' + 1))) / J (R 0) := hprod (m' + 1) le_rfl
        _ = (heppBound G D ν P m)⁻¹ := by
          simp [J, R, remSubgraph_last, remSubgraph_zero, ← heppBound_def, one_div]
    have homega : ∏ i : Fin (m' + 1), (genDeg G D ν P m (remEdgeSet π i.succ))⁻¹ =
        ∏ i : Fin m', (genDeg G D ν P m (remEdgeSet π ⟨i.1 + 1, by omega⟩))⁻¹ := by
      rw [Fin.prod_univ_castSucc, show (Fin.last m').succ = Fin.last (m' + 1) from rfl,
        remEdgeSet_last, genDeg_empty, inv_one, mul_one]; rfl
    rw [sectorProb_def]
    change _ = (heppBound G D ν P m)⁻¹ *
      ∏ i : Fin m', (genDeg G D ν P m (remEdgeSet π ⟨i.1 + 1, by omega⟩))⁻¹
    rw [← htele, ← homega, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [tropStepProb_def, ← remSubgraph_succ, ← remEdgeSet_def]; dsimp only [J, R]; ring

private def finConsEquivOn {α β : Type*} {G : Graph α β} [DecidableEq E(G)]
    {γ : Finset E(G)} (m : ℕ) : (Fin (m + 1) ≃ γ) ≃ Σ e : γ, (Fin m ≃ ↑(γ.erase e.1)) where
  toFun π := ⟨π 0,
    { toFun := fun i ↦ ⟨(π i.succ).1, Finset.mem_erase.mpr
        ⟨fun h ↦ Fin.succ_ne_zero i (π.injective (Subtype.ext h)), (π i.succ).2⟩⟩
      invFun := fun x ↦ (π.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).pred fun h0 ↦
        (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val (by simpa using congrArg π h0))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext (by simp) }⟩
  invFun p :=
    { toFun := Fin.cases p.1 (fun i ↦ ⟨(p.2 i).1, Finset.mem_of_mem_erase (p.2 i).2⟩)
      invFun := fun x ↦ if hx : x = p.1 then 0
        else (p.2.symm ⟨x.1, Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), x.2⟩⟩).succ
      left_inv := fun i ↦ by
        induction i using Fin.cases with
        | zero => simp
        | succ j =>
          have hne : (⟨(p.2 j).1, Finset.mem_of_mem_erase (p.2 j).2⟩ : γ) ≠ p.1 := fun h ↦
            (Finset.mem_erase.mp (p.2 j).2).1 (congrArg Subtype.val h)
          simp [hne]
      right_inv := fun x ↦ by by_cases hx : x = p.1 <;> simp [hx] }
  left_inv π := by ext i; induction i using Fin.cases <;> rfl
  right_inv p := by ext <;> [rfl; (refine heq_of_eqRec_eq (by simp) ?_; ext i; simp)]

private theorem heppBoundFinset_eq_sum_inv_prod_genDeg (G : Graph α β) [DecidableEq E(G)]
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    ∀ (k : ℕ) (γ : Finset E(G)), γ.card = k → 1 ≤ k →
      heppBoundFinset G D ν P m γ = ∑ π : Fin k ≃ γ, ∏ i : Fin (k - 1),
        (genDeg G D ν P m (Subtype.val '' ((Finset.univ.filter fun e : γ ↦
          i.1 + 1 ≤ (π.symm e).val).image Subtype.val : Set E(G))))⁻¹ := by
  let ωF (S : Finset E(G)) : ℝ := genDeg G D ν P m (Subtype.val '' (S : Set E(G)))
  let tail {j : ℕ} {δ : Finset E(G)} (σ : Fin j ≃ δ) (t : ℕ) : Finset E(G) :=
    (Finset.univ.filter fun e : δ ↦ t ≤ (σ.symm e).val).image Subtype.val
  intro k; induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro γ hcard _; rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [heppBoundFinset_eq_sum D ν P m (Finset.singleton_nonempty e), Finset.sum_singleton,
        Finset.erase_singleton, heppBoundFinset_empty, Finset.coe_empty, Set.image_empty,
        genDeg_empty, div_one, Nat.succ_sub_one]
      have _ : Unique (Fin 1 ≃ ({e} : Finset E(G))) :=
        ⟨⟨⟨fun _ ↦ ⟨e, Finset.mem_singleton_self e⟩, fun _ ↦ 0, fun _ ↦ Fin.ext (by omega),
          fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Fintype.sum_unique]
    · rw [heppBoundFinset_eq_sum D ν P m (Finset.card_pos.mp (by omega)),
        ← Finset.sum_attach γ fun e ↦ heppBoundFinset G D ν P m (γ.erase e) / ωF (γ.erase e)]
      have hsub (e : γ) : heppBoundFinset G D ν P m (γ.erase e.1) / ωF (γ.erase e.1) =
          ∑ σ : Fin k ≃ ↑(γ.erase e.1), (ωF (γ.erase e.1))⁻¹ *
            ∏ i : Fin (k - 1), (ωF (tail σ (i.1 + 1)))⁻¹ := by
        rw [ih (γ.erase e.1) (by rw [Finset.card_erase_of_mem e.2, hcard]; omega)
          (Nat.pos_of_ne_zero hk0), div_eq_inv_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun e _ ↦ hsub e, ← Finset.univ_eq_attach,
        ← Fintype.sum_sigma (f := fun p : Σ e : γ, (Fin k ≃ ↑(γ.erase e.1)) ↦
          (ωF (γ.erase p.1.1))⁻¹ * ∏ i : Fin (k - 1), (ωF (tail p.2 (i.1 + 1)))⁻¹)]
      refine (Fintype.sum_equiv (finConsEquivOn (G := G) (γ := γ) k) _ _ fun π ↦ ?_).symm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      let p := finConsEquivOn (G := G) (γ := γ) r.succ π
      change (∏ i : Fin (r + 1), (ωF (tail π (i.1 + 1)))⁻¹) =
        (ωF (γ.erase p.1.1))⁻¹ * ∏ i : Fin r, (ωF (tail p.2 (i.1 + 1)))⁻¹
      rw [Fin.prod_univ_succ]; congr 1
      · refine congrArg (fun S ↦ (ωF S)⁻¹) (Finset.ext fun x ↦ ?_)
        simp only [tail, p, finConsEquivOn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
        exact ⟨fun ⟨a, h0, ha⟩ ↦ ⟨fun h ↦ by
            have h' : a = π 0 := Subtype.ext (ha ▸ h)
            rw [h', Equiv.symm_apply_apply] at h0; simp at h0, ha ▸ a.2⟩,
          fun ⟨hne, hx⟩ ↦ ⟨⟨x, hx⟩, Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hv ↦ hne <|
            congrArg Subtype.val ((Equiv.symm_apply_eq π).mp (Fin.ext hv : π.symm ⟨x, hx⟩ = 0))),
            rfl⟩⟩
      · refine Finset.prod_congr rfl fun i _ ↦ congrArg (fun S ↦ (ωF S)⁻¹) (Finset.ext fun x ↦ ?_)
        simp only [tail, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsnd (z : ↑(γ.erase p.1.1)) :
            (p.2.symm z).val + 1 = (π.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩).val :=
          congrArg Fin.val (Fin.succ_pred _ fun h0 ↦ (Finset.mem_erase.mp z.2).1
            (congrArg Subtype.val (by simpa [p, finConsEquivOn] using congrArg π h0)))
        refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun ⟨z, hz, hx⟩ ↦ ⟨⟨z.1, Finset.mem_of_mem_erase z.2⟩,
          by rw [Fin.val_succ, ← hsnd z]; exact Nat.succ_le_succ hz, hx⟩⟩
        rw [Fin.val_succ] at hy
        let z : ↑(γ.erase p.1.1) := ⟨y.1, Finset.mem_erase.mpr ⟨fun h ↦ by
          have h' : y = π 0 := Subtype.ext h
          rw [h', Equiv.symm_apply_apply] at hy; simp at hy, y.2⟩⟩
        have hz := hsnd z
        rw [show (⟨z.1, _⟩ : γ) = y from Subtype.ext rfl] at hz
        exact ⟨z, by omega, hx⟩

/-- Hepp-bound identity `J(G) = ∑_π ∏_k 1/ω(γ_k)` (`I^tr = J(G)`). -/
theorem heppBound_eq_sum_inv_prod_genDeg (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)]
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hE : 1 ≤ Fintype.card E(G)) :
    heppBound G D ν P m = ∑ π : Fin (Fintype.card E(G)) ≃ E(G),
      ∏ i : Fin (Fintype.card E(G) - 1),
        (genDeg G D ν P m (remEdgeSet π ⟨i.1 + 1, by omega⟩))⁻¹ := by
  classical
  rw [heppBound_def, heppBoundFinset_eq_sum_inv_prod_genDeg G D ν P m (Fintype.card E(G))
    Finset.univ Finset.card_univ hE]
  let eU : E(G) ≃ (Finset.univ : Finset E(G)) :=
    ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqPerm := Equiv.equivCongr (Equiv.refl (Fin (Fintype.card E(G)))) eU
  refine (Fintype.sum_equiv eqPerm _ _ fun π ↦ Finset.prod_congr rfl fun i _ ↦ ?_).symm
  rw [remEdgeSet_def]
  refine congrArg (fun s ↦ (genDeg G D ν P m (Subtype.val '' s))⁻¹) (congrArg SetLike.coe ?_)
  ext y; simp only [mem_remSubgraph_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun hle ↦ ⟨⟨y, Finset.mem_univ y⟩, by simpa [eqPerm, eU] using hle, rfl⟩,
    fun ⟨_, hle, hy⟩ ↦ by subst hy; simpa [eqPerm, eU] using hle⟩

/-- The sector probabilities `sectorProb G D ν P m π` sum to `1` over all edge orderings
`π : Fin |E(G)| ≃ E(G)`. -/
theorem sum_sectorProb_eq_one (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)] (D : ℕ)
    (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (hE : 1 ≤ Fintype.card E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∑ π : Fin (Fintype.card E(G)) ≃ E(G), sectorProb G D ν P m π = 1 := by
  simp_rw [sectorProb_def, ← Finset.mul_sum, ← heppBound_eq_sum_inv_prod_genDeg G D ν P m hE]
  exact inv_mul_cancel₀ (heppBound_pos G D ν P m hω).ne'

end SectorChains

end Papers.arxiv_2504_09613
