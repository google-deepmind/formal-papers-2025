module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.HEInEPlusLayers
public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.BarListOps
public import Papers.arxiv_2510_12723.HEPStackSlash

/-!
# Dyadic `E^+`-Expansion of Signed `E` (`prop:EinE+`, Section 5.2)

Formalizes Section 5.2 (`prop:EinE+`, `psymTM_draft7.tex` lines 1439–1520) of `arXiv:2510.12723v1`
inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms, building on
`HEInEPlusLayers.lean` and `BarListOps.lean`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Section 5.2: `E^+`-Expansion of `E` (`prop:EinE+`) -/

private noncomputable def firstNonFixedLayer? {d : ℕ} (C : DyadicCompSBTs d) :
    Option (Fin d) :=
  (List.finRange d).find? fun k ↦ !decide (strictStackOrSlash (C.layers k).2 = (C.layers k).2)

private theorem firstNonFixedLayer_some_spec {d : ℕ} {C : DyadicCompSBTs d} {k : Fin d}
    (hk : firstNonFixedLayer? C = some k) :
    strictStackOrSlash (C.layers k).2 ≠ (C.layers k).2 ∧
      ∀ j : Fin d, j < k → strictStackOrSlash (C.layers j).2 = (C.layers j).2 := by
  have hmem := List.find?_some hk
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hmem
  refine ⟨hmem, fun j hj ↦ ?_⟩
  by_contra hne
  have hjlt : j.1 < k.1 := hj
  obtain ⟨_, xs, ys, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hk
  have hxk : xs.length = k.1 := by
    have hget : (List.finRange d)[xs.length]'(by rw [hsplit]; simp) = k := by
      have : (xs ++ k :: ys)[xs.length]'(by simp) = k := by simp
      simp only [← hsplit] at this; exact this
    rw [List.getElem_finRange] at hget
    exact congrArg Fin.val hget
  have hjxs : j ∈ xs := by
    have hl : j.1 < (xs ++ k :: ys).length := by rw [← hsplit]; simp [j.isLt]
    have hget : (xs ++ k :: ys)[j.1]'hl = j := by
      have h1 : (List.finRange d)[j.1]'(by simp [j.isLt]) = j := by simp
      simp only [hsplit] at h1; exact h1
    rw [← hget, List.getElem_append_left (hxk ▸ hjlt)]
    exact List.getElem_mem _
  have hbad := hnone j hjxs
  simp [hne] at hbad

private theorem firstNonFixedLayer_none_iff {d : ℕ} (C : DyadicCompSBTs d) :
    firstNonFixedLayer? C = none ↔
      ∀ k : Fin d, strictStackOrSlash (C.layers k).2 = (C.layers k).2 := by
  rw [firstNonFixedLayer?, List.find?_eq_none]
  simp only [List.mem_finRange, Bool.not_eq_true', decide_eq_false_iff_not, not_not, true_implies]

private noncomputable def highestNonemptyLayer? {d : ℕ} (C : DyadicCompSBTs d) :
    Option (Fin d) :=
  ((List.finRange d).reverse).find? fun k ↦ decide (0 < (C.layers k).1)

private theorem highestNonemptyLayer_some_spec {d : ℕ} {C : DyadicCompSBTs d} {k : Fin d}
    (hk : highestNonemptyLayer? C = some k) :
    0 < (C.layers k).1 ∧ ∀ j : Fin d, k < j → (C.layers j).1 = 0 := by
  have hmem := List.find?_some hk
  simp only [decide_eq_true_eq] at hmem
  refine ⟨hmem, fun j hj ↦ ?_⟩
  by_contra hpos
  have hpos' : 0 < (C.layers j).1 := Nat.pos_of_ne_zero hpos
  obtain ⟨_, xs, ys, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hk
  have hrev_len : (List.finRange d).reverse.length = d := by simp
  have hidx (x : Fin d) : (List.finRange d).reverse[d - 1 - x.1]'(by rw [hrev_len]; omega) = x := by
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    ext; dsimp; omega
  have hxk : xs.length = d - 1 - k.1 := by
    have hlt : xs.length < (List.finRange d).reverse.length := by rw [hsplit]; simp
    have hget : (List.finRange d).reverse[xs.length]'hlt = k := by
      have : (xs ++ k :: ys)[xs.length]'(by simp) = k := by simp
      simp only [← hsplit] at this; exact this
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange] at hget
    have hv := congrArg Fin.val hget
    simp only [Fin.val_cast] at hv
    rw [hrev_len] at hlt; omega
  have hjlt : d - 1 - j.1 < xs.length := by rw [hxk]; omega
  have hjxs : j ∈ xs := by
    have hl : d - 1 - j.1 < (xs ++ k :: ys).length := by rw [← hsplit, hrev_len]; omega
    have hget : (xs ++ k :: ys)[d - 1 - j.1]'hl = j := by
      have h1 := hidx j; simp only [hsplit] at h1; exact h1
    rw [← hget, List.getElem_append_left hjlt]
    exact List.getElem_mem _
  have hbad := hnone j hjxs
  simp [hpos'] at hbad

private theorem highestNonemptyLayer_none_iff {d : ℕ} (C : DyadicCompSBTs d) :
    highestNonemptyLayer? C = none ↔ ∀ k : Fin d, (C.layers k).1 = 0 := by
  rw [highestNonemptyLayer?, List.find?_eq_none]
  simp only [List.mem_reverse, List.mem_finRange, decide_eq_true_eq, not_lt, Nat.le_zero,
    true_implies]

private noncomputable def updateTwoLayers {d : ℕ} (C : DyadicCompSBTs d)
    (k₁ k₂ : Fin d) (hk : k₁ ≠ k₂)
    (L₁ : Σ m : ℕ, CompSBT m) (L₂ : Σ m : ℕ, CompSBT m)
    (hsum : 2 ^ k₁.1 * L₁.1 + 2 ^ k₂.1 * L₂.1 =
      2 ^ k₁.1 * (C.layers k₁).1 + 2 ^ k₂.1 * (C.layers k₂).1) :
    DyadicCompSBTs d where
  layers j := if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j
  sum_deg := by
    have hsplit : ∀ f : Fin d → ℕ,
        (∑ j : Fin d, f j) = f k₁ + f k₂ +
          ∑ j ∈ (Finset.univ.erase k₁).erase k₂, f j := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₁)]
      have hk2mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase k₁) f hk2mem]; ring
    rw [hsplit fun j ↦ 2 ^ j.1 * (if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j).1]
    have h1 : (if k₁ = k₁ then L₁ else if k₁ = k₂ then L₂ else C.layers k₁) = L₁ := ite_eq_left rfl
    have h2 : (if k₂ = k₁ then L₁ else if k₂ = k₂ then L₂ else C.layers k₂) = L₂ := by
      rw [ite_eq_right hk.symm, ite_eq_left rfl]
    rw [h1, h2]
    have hrest : ∑ j ∈ (Finset.univ.erase k₁).erase k₂,
        2 ^ j.1 * (if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j).1 =
        ∑ j ∈ (Finset.univ.erase k₁).erase k₂, 2 ^ j.1 * (C.layers j).1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [ite_eq_right hj1, ite_eq_right hj2]
    rw [hrest, hsum, ← hsplit (fun j ↦ 2 ^ j.1 * (C.layers j).1), C.sum_deg]

private theorem dyadicCompSBTs_length_eq {d : ℕ} (L : DyadicCompSBTs d) :
    L.length = ∑ k : Fin d, (L.layers k).2.length := by rfl

private theorem dyadicCompSBTs_monom_eq {d : ℕ} (L : DyadicCompSBTs d) :
    L.monom = ∑ k : Fin d, (2 ^ k.1) • (L.layers k).2.monom := by rfl

private theorem updateTwoLayers_length {d : ℕ} (C : DyadicCompSBTs d)
    (k₁ k₂ : Fin d) (hk : k₁ ≠ k₂) (L₁ L₂ : Σ m : ℕ, CompSBT m) (hsum) :
    (updateTwoLayers C k₁ k₂ hk L₁ L₂ hsum).length +
      (C.layers k₁).2.length + (C.layers k₂).2.length =
      C.length + L₁.2.length + L₂.2.length := by
  have hsplit : ∀ f : Fin d → ℕ,
      (∑ j : Fin d, f j) = f k₁ + f k₂ +
        ∑ j ∈ (Finset.univ.erase k₁).erase k₂, f j := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₁)]
    have hk2mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase k₁) f hk2mem]; ring
  rw [dyadicCompSBTs_length_eq, dyadicCompSBTs_length_eq,
    hsplit fun j ↦ ((updateTwoLayers C k₁ k₂ hk L₁ L₂ hsum).layers j).2.length,
    hsplit (fun j ↦ (C.layers j).2.length)]
  dsimp only [updateTwoLayers]
  rw [ite_eq_left rfl, ite_eq_right hk.symm, ite_eq_left rfl]
  have hrest : ∑ j ∈ (Finset.univ.erase k₁).erase k₂,
      (if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j).2.length =
      ∑ j ∈ (Finset.univ.erase k₁).erase k₂, (C.layers j).2.length := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [ite_eq_right hj1, ite_eq_right hj2]
  rw [hrest]; omega

private theorem updateTwoLayers_monom {d : ℕ} (C : DyadicCompSBTs d)
    (k₁ k₂ : Fin d) (hk : k₁ ≠ k₂) (L₁ L₂ : Σ m : ℕ, CompSBT m) (hsum)
    (hm : (2 ^ k₁.1) • L₁.2.monom + (2 ^ k₂.1) • L₂.2.monom =
      (2 ^ k₁.1) • (C.layers k₁).2.monom + (2 ^ k₂.1) • (C.layers k₂).2.monom) :
    (updateTwoLayers C k₁ k₂ hk L₁ L₂ hsum).monom = C.monom := by
  have hsplit : ∀ f : Fin d → MonoExp,
      (∑ j : Fin d, f j) = f k₁ + f k₂ +
        ∑ j ∈ (Finset.univ.erase k₁).erase k₂, f j := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₁)]
    have hk2mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase k₁) f hk2mem]; abel
  rw [dyadicCompSBTs_monom_eq, dyadicCompSBTs_monom_eq,
    hsplit fun j ↦ (2 ^ j.1) • ((updateTwoLayers C k₁ k₂ hk L₁ L₂ hsum).layers j).2.monom,
    hsplit (fun j ↦ (2 ^ j.1) • (C.layers j).2.monom)]
  dsimp only [updateTwoLayers]
  rw [ite_eq_left rfl, ite_eq_right hk.symm, ite_eq_left rfl]
  have hrest : ∑ j ∈ (Finset.univ.erase k₁).erase k₂,
      (2 ^ j.1) • (if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j).2.monom =
      ∑ j ∈ (Finset.univ.erase k₁).erase k₂, (2 ^ j.1) • (C.layers j).2.monom := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [ite_eq_right hj1, ite_eq_right hj2]
  rw [hrest, hm]

private theorem layer_succ_lt_of_pair {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    {W : WBT (C.layers k).1} {B : Bar} (hc : 2 ≤ W.bars.count B) : k.1 + 1 < d := by
  have hlen := wbt_len_twice_le_of_count W hc
  have h2m : 2 ≤ (C.layers k).1 := by have := B.lenNat_pos; omega
  have h2k : 2 ^ k.1 * (C.layers k).1 ≤ d := calc
    2 ^ k.1 * (C.layers k).1 ≤ ∑ j : Fin d, 2 ^ j.1 * (C.layers j).1 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ 2 ^ j.1 * (C.layers j).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    _ = d := C.sum_deg
  have hpow : k.1 + 1 < 2 ^ (k.1 + 1) := Nat.lt_pow_self (by decide : 1 < 2)
  rw [Nat.pow_succ] at hpow
  exact lt_of_lt_of_le hpow ((Nat.mul_le_mul_left (2 ^ k.1) h2m).trans h2k)

private theorem two_pow_succ_smul (k : ℕ) (x : MonoExp) :
    (2 ^ (k + 1)) • x = (2 ^ k) • (2 • x) := by rw [Nat.pow_succ, mul_smul]

private theorem updateTwoLayers_layers {d : ℕ} (C : DyadicCompSBTs d)
    (k₁ k₂ : Fin d) (hk : k₁ ≠ k₂) (L₁ L₂ : Σ m : ℕ, CompSBT m) (hsum) (j : Fin d) :
    (updateTwoLayers C k₁ k₂ hk L₁ L₂ hsum).layers j =
      if j = k₁ then L₁ else if j = k₂ then L₂ else C.layers j := rfl

private def updateOneLayer {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (T' : CompSBT (C.layers k).1) : DyadicCompSBTs d where
  layers j := if j = k then ⟨(C.layers k).1, T'⟩ else C.layers j
  sum_deg := by
    have hcongr : (fun j : Fin d ↦
        2 ^ j.1 * (if j = k then (⟨(C.layers k).1, T'⟩ : Σ m : ℕ, CompSBT m)
          else C.layers j).1) = fun j : Fin d ↦ 2 ^ j.1 * (C.layers j).1 :=
      funext fun j ↦ by split_ifs with h <;> simp [h]
    rw [hcongr]; exact C.sum_deg

private theorem updateOneLayer_layers {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (T' : CompSBT (C.layers k).1) (j : Fin d) :
    (updateOneLayer C k T').layers j = if j = k then ⟨(C.layers k).1, T'⟩ else C.layers j := rfl

private theorem updateOneLayer_monom {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (T' : CompSBT (C.layers k).1) (hm : T'.monom = (C.layers k).2.monom) :
    (updateOneLayer C k T').monom = C.monom := by
  rw [dyadicCompSBTs_monom_eq, dyadicCompSBTs_monom_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = k
  · subst hj; rw [updateOneLayer_layers, ite_eq_left rfl]; exact congrArg ((2 ^ j.1) • ·) hm
  · rw [updateOneLayer_layers, ite_eq_right hj]

private theorem updateOneLayer_length_add {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (T' : CompSBT (C.layers k).1) :
    (updateOneLayer C k T').length + (C.layers k).2.length = C.length + T'.length := by
  rw [dyadicCompSBTs_length_eq, dyadicCompSBTs_length_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    updateOneLayer_layers, ite_eq_left rfl]
  have hrest : ∑ j ∈ Finset.univ.erase k, ((updateOneLayer C k T').layers j).2.length =
      ∑ j ∈ Finset.univ.erase k, (C.layers j).2.length :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [updateOneLayer_layers, ite_eq_right (Finset.mem_erase.mp hj).1]
  dsimp only; rw [hrest]; omega

private def layerToWBT {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2) (j : Fin d) :
    WBT (C.layers j).1 :=
  strictStackOrSlashFixedEquiv (C.layers j).1 ⟨(C.layers j).2, hfix j⟩

private noncomputable def wbtToLayer {m : ℕ} (W : WBT m) : Σ n : ℕ, CompSBT n :=
  ⟨m, ((strictStackOrSlashFixedEquiv m).symm W).1⟩

private theorem wbtToLayer_fst {m : ℕ} (W : WBT m) : (wbtToLayer W).1 = m := rfl

private theorem wbtToLayer_fixed {m : ℕ} (W : WBT m) :
    strictStackOrSlash (wbtToLayer W).2 = (wbtToLayer W).2 :=
  ((strictStackOrSlashFixedEquiv m).symm W).2

private theorem wbtToLayer_monom {m : ℕ} (W : WBT m) : (wbtToLayer W).2.monom = W.monom :=
  strictStackOrSlashFixedEquiv_symm_monom m W

private theorem wbtToLayer_length {m : ℕ} (W : WBT m) : (wbtToLayer W).2.length = W.numRows :=
  strictStackOrSlashFixedEquiv_symm_length m W

private theorem wbtToLayer_layerToWBT {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2) (j : Fin d) :
    wbtToLayer (layerToWBT C hfix j) = C.layers j := by
  have h : (strictStackOrSlashFixedEquiv (C.layers j).1).symm (layerToWBT C hfix j) =
      ⟨(C.layers j).2, hfix j⟩ := (strictStackOrSlashFixedEquiv _).symm_apply_apply _
  exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val h))

private theorem layerToWBT_wbtToLayer {m : ℕ} (W : WBT m) :
    strictStackOrSlashFixedEquiv m ⟨(wbtToLayer W).2, wbtToLayer_fixed W⟩ = W :=
  (strictStackOrSlashFixedEquiv m).apply_symm_apply W

private theorem layer_head_lt_sum {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k : Fin d) (hk0 : 0 < k.1) (hkpos : 0 < (C.layers k).1) :
    let W := layerToWBT C hfix k
    let hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
    let B := W.bars.head hne
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    let Wprev := layerToWBT C hfix k₀
    2 ^ k₀.1 * (wbtToLayer (wbtInsertTwice B Wprev)).1 +
        2 ^ k.1 * (wbtToLayer (wbtEraseHeadNodup W hne)).1 =
      2 ^ k₀.1 * (C.layers k₀).1 + 2 ^ k.1 * (C.layers k).1 := by
  intro W hne B k₀ Wprev
  rw [wbtToLayer_fst, wbtToLayer_fst]
  change 2 ^ k₀.1 * ((C.layers k₀).1 + 2 * B.lenNat) + 2 ^ k.1 * ((C.layers k).1 - B.lenNat) =
    2 ^ k₀.1 * (C.layers k₀).1 + 2 ^ k.1 * (C.layers k).1
  have hk_eq : 2 ^ k.1 = 2 ^ k₀.1 * 2 := by
    rw [show k.1 = k₀.1 + 1 by dsimp only [k₀]; omega, Nat.pow_succ]
  have hle : B.lenNat ≤ (C.layers k).1 := wbt_erase_head_nodup_len W _
  rw [hk_eq, Nat.mul_sub, Nat.mul_add]
  have hm : 2 ^ k₀.1 * (2 * B.lenNat) = 2 ^ k₀.1 * 2 * B.lenNat := by ring
  have hle2 : 2 ^ k₀.1 * 2 * B.lenNat ≤ 2 ^ k₀.1 * 2 * (C.layers k).1 := Nat.mul_le_mul_left _ hle
  omega

private theorem layer_pair_up_sum {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k : Fin d) {B : Bar} (hc : 2 ≤ (layerToWBT C hfix k).bars.count B) :
    let W := layerToWBT C hfix k
    let k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
    2 ^ k.1 * (wbtToLayer (wbtErasePair B W hc)).1 +
        2 ^ k₁.1 * (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁))).1 =
      2 ^ k.1 * (C.layers k).1 + 2 ^ k₁.1 * (C.layers k₁).1 := by
  intro W k₁
  rw [wbtToLayer_fst, wbtToLayer_fst]
  have hk_eq : 2 ^ k₁.1 = 2 ^ k.1 * 2 := by dsimp only [k₁]; rw [Nat.pow_succ]
  have hle : 2 * B.lenNat ≤ (C.layers k).1 := wbt_len_twice_le_of_count _ hc
  rw [hk_eq, Nat.mul_sub, Nat.mul_add]
  have hm : 2 ^ k.1 * 2 * B.lenNat = 2 ^ k.1 * (2 * B.lenNat) := by ring
  have hle2 : 2 ^ k.1 * (2 * B.lenNat) ≤ 2 ^ k.1 * (C.layers k).1 := Nat.mul_le_mul_left _ hle
  omega

private theorem layer_pair_down_sum {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k : Fin d) (hk0 : 0 < k.1) {U : Bar}
    (hc : 2 ≤ (layerToWBT C hfix
      ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars.count U) :
    let W := layerToWBT C hfix k
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    let Wprev := layerToWBT C hfix k₀
    2 ^ k₀.1 * (wbtToLayer (wbtErasePair U Wprev hc)).1 +
        2 ^ k.1 * (wbtToLayer (wbtInsert U W)).1 =
      2 ^ k₀.1 * (C.layers k₀).1 + 2 ^ k.1 * (C.layers k).1 := by
  intro W k₀ Wprev
  rw [wbtToLayer_fst, wbtToLayer_fst]
  have hk_eq : k.1 = k₀.1 + 1 := by dsimp only [k₀]; omega
  have hle : 2 * U.lenNat ≤ (C.layers k₀).1 := wbt_len_twice_le_of_count _ hc
  have hle2 : 2 ^ k₀.1 * (2 * U.lenNat) ≤ 2 ^ k₀.1 * (C.layers k₀).1 := Nat.mul_le_mul_left _ hle
  rw [hk_eq, Nat.pow_succ, Nat.mul_sub, Nat.mul_add]
  have hm : 2 ^ k₀.1 * 2 * U.lenNat = 2 ^ k₀.1 * (2 * U.lenNat) := by ring
  omega

private noncomputable def dyadicLayersInv {d : ℕ} (C : DyadicCompSBTs d) : DyadicCompSBTs d :=
  match _h1 : firstNonFixedLayer? C with
  | some k => updateOneLayer C k (strictStackOrSlash (C.layers k).2)
  | none =>
    have hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2 :=
      (firstNonFixedLayer_none_iff C).mp _h1
    match _h2 : highestNonemptyLayer? C with
    | none => C
    | some k =>
      let W := layerToWBT C hfix k
      match _hpair : firstAdjPair? W.bars with
      | some B =>
        have hc : 2 ≤ W.bars.count B := firstAdjPair_some_count_ge_two _hpair
        let k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
        have hne : k ≠ k₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [k₁] at this; omega
        updateTwoLayers C k k₁ hne (wbtToLayer (wbtErasePair B W hc))
          (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁))) (layer_pair_up_sum C hfix k hc)
      | none =>
        if hk0 : 0 < k.1 then
          have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec _h2).1
          have hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
          let B := W.bars.head hne
          let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
          have hkne : k₀ ≠ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [k₀] at this; omega
          let Wprev := layerToWBT C hfix k₀
          match _hprev : firstAdjPair? Wprev.bars with
          | none =>
            updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
              (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos)
          | some U =>
            if hBU : B ≤ U then
              updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
                (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos)
            else
              have hc : 2 ≤ Wprev.bars.count U := firstAdjPair_some_count_ge_two _hprev
              updateTwoLayers C k₀ k hkne (wbtToLayer (wbtErasePair U Wprev hc))
                (wbtToLayer (wbtInsert U W)) (layer_pair_down_sum C hfix k hk0 hc)
        else C

private theorem dyadicLayersInv_of_nonFixed {d : ℕ} (C : DyadicCompSBTs d) {k : Fin d}
    (h1 : firstNonFixedLayer? C = some k) :
    dyadicLayersInv C = updateOneLayer C k (strictStackOrSlash (C.layers k).2) := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k' h; rw [h1] at h; obtain rfl := Option.some.inj h; rfl
  · rename_i h; rw [h1] at h; cases h

private theorem dyadicLayersInv_of_fixed_none {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) (h2 : highestNonemptyLayer? C = none) :
    dyadicLayersInv C = C := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k h; rw [h1] at h; cases h
  · split
    · rfl
    · rename_i k h; rw [h2] at h; cases h

private theorem dyadicLayersInv_of_pair {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) {k : Fin d} (h2 : highestNonemptyLayer? C = some k)
    {B : Bar} (hpair : firstAdjPair? (layerToWBT C
      ((firstNonFixedLayer_none_iff C).mp h1) k).bars = some B) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1
    let W := layerToWBT C hfix k
    have hc : 2 ≤ W.bars.count B := firstAdjPair_some_count_ge_two hpair
    let k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
    have hne : k ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₁] at this; omega
    dyadicLayersInv C = updateTwoLayers C k k₁ hne (wbtToLayer (wbtErasePair B W hc))
      (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁))) (layer_pair_up_sum C hfix k hc) := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k' h; rw [h1] at h; cases h
  · split
    · rename_i h; rw [h2] at h; cases h
    · rename_i k' h2'; rw [h2] at h2'; obtain rfl := Option.some.inj h2'
      split
      · rename_i B' hpair'; rw [hpair] at hpair'; obtain rfl := Option.some.inj hpair'; rfl
      · rename_i hpair'; rw [hpair] at hpair'; cases hpair'

private theorem dyadicLayersInv_of_hk0_false {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) {k : Fin d} (h2 : highestNonemptyLayer? C = some k)
    (hpair : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars = none)
    (hk0 : ¬ 0 < k.1) : dyadicLayersInv C = C := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k' h; rw [h1] at h; cases h
  · split
    · rfl
    · rename_i k' h2'; rw [h2] at h2'; obtain rfl := Option.some.inj h2'
      split
      · rename_i B' hpair'; rw [hpair] at hpair'; cases hpair'
      · rw [dite_eq_right hk0]

private theorem dyadicLayersInv_of_head_insert {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) {k : Fin d} (h2 : highestNonemptyLayer? C = some k)
    (hpair : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars = none)
    (hk0 : 0 < k.1)
    (hmin : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
        ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = none ∨
      ∃ U, firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
          ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = some U ∧
        (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.head
          ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars_nonempty_of_pos
            (highestNonemptyLayer_some_spec h2).1) ≤ U) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1
    let W := layerToWBT C hfix k
    have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec h2).1
    have hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
    let B := W.bars.head hne
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    have hkne : k₀ ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₀] at this; omega
    let Wprev := layerToWBT C hfix k₀
    dyadicLayersInv C = updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
      (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos) := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k' h; rw [h1] at h; cases h
  · split
    · rename_i h; rw [h2] at h; cases h
    · rename_i k' h2'; rw [h2] at h2'; obtain rfl := Option.some.inj h2'
      split
      · rename_i B' hpair'; rw [hpair] at hpair'; cases hpair'
      · rw [dite_eq_left hk0]; split
        · rfl
        · rename_i U' hprev'
          rcases hmin with hnone | ⟨U, hU, hBU⟩
          · rw [hnone] at hprev'; cases hprev'
          · rw [hU] at hprev'; obtain rfl := Option.some.inj hprev'
            rw [dite_eq_left hBU]

private theorem dyadicLayersInv_of_prev_pair {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) {k : Fin d} (h2 : highestNonemptyLayer? C = some k)
    (hpair : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars = none)
    (hk0 : 0 < k.1) {U : Bar}
    (hprev : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
      ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = some U)
    (hnle : ¬ ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.head
      ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars_nonempty_of_pos
        (highestNonemptyLayer_some_spec h2).1) ≤ U)) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1
    let W := layerToWBT C hfix k
    have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec h2).1
    have _hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    have hkne : k₀ ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₀] at this; omega
    let Wprev := layerToWBT C hfix k₀
    have hc : 2 ≤ Wprev.bars.count U := firstAdjPair_some_count_ge_two hprev
    dyadicLayersInv C = updateTwoLayers C k₀ k hkne (wbtToLayer (wbtErasePair U Wprev hc))
      (wbtToLayer (wbtInsert U W)) (layer_pair_down_sum C hfix k hk0 hc) := by
  dsimp only [dyadicLayersInv]; split
  · rename_i k' h; rw [h1] at h; cases h
  · split
    · rename_i h; rw [h2] at h; cases h
    · rename_i k' h2'; rw [h2] at h2'; obtain rfl := Option.some.inj h2'
      split
      · rename_i B' hpair'; rw [hpair] at hpair'; cases hpair'
      · rw [dite_eq_left hk0]; split
        · rename_i hnone; rw [hprev] at hnone; cases hnone
        · rename_i U' hprev'; rw [hprev] at hprev'; obtain rfl := Option.some.inj hprev'
          rw [dite_eq_right hnle]

private theorem dyadicLayersInv_monom {d : ℕ} (C : DyadicCompSBTs d) :
    (dyadicLayersInv C).monom = C.monom := by
  dsimp only [dyadicLayersInv]; split
  · exact updateOneLayer_monom C _ _ (strictStackOrSlash_monom _)
  · rename_i h1
    have hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2 :=
      (firstNonFixedLayer_none_iff C).mp h1
    split
    · rfl
    · rename_i k h2
      set W := layerToWBT C hfix k
      have hW2 : W.monom = (C.layers k).2.monom := strictStackOrSlashFixedEquiv_monom _ _
      split
      · rename_i B hpair
        set hc := firstAdjPair_some_count_ge_two hpair
        set k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
        refine updateTwoLayers_monom C k k₁ _ _ _ _ ?_
        have hW1 : (layerToWBT C hfix k₁).monom = (C.layers k₁).2.monom :=
          strictStackOrSlashFixedEquiv_monom _ _
        rw [wbtToLayer_monom, wbtToLayer_monom, wbt_insert_monom,
          show k₁.1 = k.1 + 1 from rfl, smul_add, two_pow_succ_smul, ← hW2,
          ← wbt_erase_pair_monom B W hc, smul_add, ← hW1]; abel
      · split_ifs with hk0
        · set hkpos := (highestNonemptyLayer_some_spec h2).1
          set hne := W.bars_nonempty_of_pos hkpos; set B := W.bars.head hne
          set k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
          set Wprev := layerToWBT C hfix k₀
          have hk_eq : k.1 = k₀.1 + 1 := by dsimp only [k₀]; omega
          have hW1 : Wprev.monom = (C.layers k₀).2.monom := strictStackOrSlashFixedEquiv_monom _ _
          split
          · refine updateTwoLayers_monom C k₀ k _ _ _ _ ?_
            rw [wbtToLayer_monom, wbtToLayer_monom, wbt_insert_twice_monom, smul_add,
              ← two_pow_succ_smul k₀.1, ← hk_eq, ← hW2, ← wbt_erase_head_nodup_monom W hne,
              smul_add, hW1]; abel
          · split_ifs
            · refine updateTwoLayers_monom C k₀ k _ _ _ _ ?_
              rw [wbtToLayer_monom, wbtToLayer_monom, wbt_insert_twice_monom, smul_add,
                ← two_pow_succ_smul k₀.1, ← hk_eq, ← hW2, ← wbt_erase_head_nodup_monom W hne,
                smul_add, hW1]; abel
            · rename_i U hprev _
              refine updateTwoLayers_monom C k₀ k _ _ _ _ ?_
              have hpow : (2 ^ k.1) • (U.monom + W.monom) =
                  (2 ^ k₀.1) • (2 • U.monom) + (2 ^ k.1) • W.monom := by
                rw [smul_add, hk_eq, two_pow_succ_smul]
              rw [wbtToLayer_monom, wbtToLayer_monom, wbt_insert_monom, hpow, ← hW1,
                ← wbt_erase_pair_monom U Wprev (firstAdjPair_some_count_ge_two hprev), smul_add,
                hW2]; abel
        · rfl

private theorem updateOneLayer_firstNonFixed_eq {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (hfix_lt : ∀ j : Fin d, j < k → strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (T' : CompSBT (C.layers k).1) (hne' : strictStackOrSlash T' ≠ T') :
    firstNonFixedLayer? (updateOneLayer C k T') = some k := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by rw [updateOneLayer_layers, ite_eq_left rfl]; simp [hne'],
    (List.finRange d).take k.1, (List.finRange d).drop (k.1 + 1), ?_, ?_⟩
  · have hget : (List.finRange d)[k.1]'(by simp [k.isLt]) = k := by simp
    conv_lhs => rw [← List.take_append_drop k.1 (List.finRange d)]
    rw [List.drop_eq_getElem_cons (by simp [k.isLt]), hget]
  · intro j hj
    have hjlt : j < k := by
      rw [List.mem_iff_getElem] at hj; rcases hj with ⟨i, hi, rfl⟩
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hi
      simp [Fin.lt_def, hi.1]
    rw [updateOneLayer_layers, ite_eq_right (ne_of_lt hjlt), hfix_lt j hjlt]; simp

private theorem firstNonFixedLayer_updateTwoLayers {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k₁ k₂ : Fin d) (hk : k₁ ≠ k₂) {m₁ m₂ : ℕ} (W₁ : WBT m₁) (W₂ : WBT m₂) (hsum) :
    firstNonFixedLayer? (updateTwoLayers C k₁ k₂ hk (wbtToLayer W₁) (wbtToLayer W₂) hsum) =
      none := by
  rw [firstNonFixedLayer_none_iff]; intro j; rw [updateTwoLayers_layers]
  by_cases hj1 : j = k₁
  · rw [ite_eq_left hj1]; exact wbtToLayer_fixed W₁
  · rw [ite_eq_right hj1]
    by_cases hj2 : j = k₂
    · rw [ite_eq_left hj2]; exact wbtToLayer_fixed W₂
    · rw [ite_eq_right hj2]; exact hfix j

private theorem highestNonemptyLayer_eq_some {d : ℕ} (C : DyadicCompSBTs d) (k : Fin d)
    (hpos : 0 < (C.layers k).1) (hzero : ∀ j : Fin d, k < j → (C.layers j).1 = 0) :
    highestNonemptyLayer? C = some k := by
  rw [highestNonemptyLayer?, List.find?_eq_some_iff_append]
  have hlen : (List.finRange d).reverse.length = d := by simp
  have hidx : (List.finRange d).reverse[d - 1 - k.1]'(by rw [hlen]; omega) = k := by
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    ext; dsimp; omega
  refine ⟨by simp [hpos], (List.finRange d).reverse.take (d - 1 - k.1),
    (List.finRange d).reverse.drop (d - 1 - k.1 + 1), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (d - 1 - k.1) (List.finRange d).reverse]
    rw [List.drop_eq_getElem_cons (by rw [hlen]; omega), hidx]
  · intro j hj
    rw [List.mem_iff_getElem] at hj; rcases hj with ⟨i, hi, rfl⟩
    have hi_lt : i < d - 1 - k.1 ∧ i < (List.finRange d).reverse.length := by
      simpa only [List.length_take, lt_min_iff] using hi
    have hgt : k < (List.finRange d).reverse[i]'hi_lt.2 := by
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        Fin.lt_def, Fin.val_cast]
      omega
    have hz := hzero _ hgt
    rw [List.getElem_take]
    change (!decide (0 < (C.layers ((List.finRange d).reverse[i]'hi_lt.2)).1)) = true
    rw [hz]; simp

private theorem dyadicLayersInv_cast_layerToWBT {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k : Fin d) {m : ℕ} (W : WBT m) (hL : C.layers k = wbtToLayer W) :
    (layerToWBT C hfix k).bars = W.bars := by
  have hm : (C.layers k).1 = m := congrArg Sigma.fst hL; subst hm
  have hT : (C.layers k).2 = (wbtToLayer W).2 := eq_of_heq (Sigma.ext_iff.mp hL).2
  have hsub : (⟨(C.layers k).2, hfix k⟩ :
      {T : CompSBT (C.layers k).1 // strictStackOrSlash T = T}) =
      ⟨(wbtToLayer W).2, wbtToLayer_fixed W⟩ := Subtype.ext hT
  dsimp only [layerToWBT]; rw [hsub, layerToWBT_wbtToLayer]

private theorem wbtToLayer_eq_layer {d : ℕ} (C : DyadicCompSBTs d)
    (hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2)
    (k : Fin d) {m : ℕ} (W : WBT m) (hm : m = (C.layers k).1)
    (hb : W.bars = (layerToWBT C hfix k).bars) : wbtToLayer W = C.layers k := by
  rw [← wbtToLayer_layerToWBT C hfix k]; subst hm; rw [WBT.ext hb]

private theorem dyadicLayersInv_step_2a {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) (k : Fin d) (h2 : highestNonemptyLayer? C = some k)
    {B : Bar} (hpair : firstAdjPair? (layerToWBT C
      ((firstNonFixedLayer_none_iff C).mp h1) k).bars = some B) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1; let W := layerToWBT C hfix k
    have hc : 2 ≤ W.bars.count B := firstAdjPair_some_count_ge_two hpair
    let k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
    have hne : k ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₁] at this; omega
    dyadicLayersInv (updateTwoLayers C k k₁ hne (wbtToLayer (wbtErasePair B W hc))
      (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁))) (layer_pair_up_sum C hfix k hc)) = C := by
  intro hfix W hc k₁ hne
  set Wk' := wbtErasePair B W hc; set Wk₁ := layerToWBT C hfix k₁; set Wk₁' := wbtInsert B Wk₁
  set C' := updateTwoLayers C k k₁ hne (wbtToLayer Wk') (wbtToLayer Wk₁')
    (layer_pair_up_sum C hfix k hc)
  have h1' : firstNonFixedLayer? C' = none :=
    firstNonFixedLayer_updateTwoLayers C hfix k k₁ hne _ _ _
  have hfix' : ∀ j : Fin d, strictStackOrSlash (C'.layers j).2 = (C'.layers j).2 :=
    (firstNonFixedLayer_none_iff C').mp h1'
  have hk₁_empty : (C.layers k₁).1 = 0 :=
    (highestNonemptyLayer_some_spec h2).2 k₁ (by simp [Fin.lt_def, k₁])
  have hWk₁_nil : Wk₁.bars = [] := wbt_bars_eq_nil_of_zero hk₁_empty Wk₁
  have hk₁_pos : 0 < (C'.layers k₁).1 := by
    change ((updateTwoLayers C k k₁ hne (wbtToLayer Wk') (wbtToLayer Wk₁') _).layers k₁).1 > 0
    rw [updateTwoLayers_layers, ite_eq_right hne.symm, ite_eq_left rfl]
    change 0 < (C.layers k₁).1 + B.lenNat; have := B.lenNat_pos; omega
  have h2' : highestNonemptyLayer? C' = some k₁ := by
    refine highestNonemptyLayer_eq_some C' k₁ hk₁_pos fun j hj ↦ ?_
    have hj_gt_k : k < j := lt_trans (by simp [Fin.lt_def, k₁]) hj
    change ((updateTwoLayers C k k₁ hne (wbtToLayer Wk') (wbtToLayer Wk₁') _).layers j).1 = 0
    rw [updateTwoLayers_layers, ite_eq_right hj_gt_k.ne', ite_eq_right hj.ne']
    exact (highestNonemptyLayer_some_spec h2).2 j hj_gt_k
  have hWk₁'_bars : (layerToWBT C' hfix' k₁).bars = [B] := by
    have hL : C'.layers k₁ = wbtToLayer Wk₁' := by
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hne.symm, ite_eq_left rfl]
    rw [dyadicLayersInv_cast_layerToWBT C' hfix' k₁ Wk₁' hL]
    dsimp only [Wk₁']; rw [wbt_insert_bars, hWk₁_nil, insertSortedWeak_nil]
  have hpair' : firstAdjPair? (layerToWBT C' hfix' k₁).bars = none := by
    rw [hWk₁'_bars, firstAdjPair_singleton]
  have hk₁_gt0 : 0 < k₁.1 := by dsimp only [k₁]; omega
  set kprev : Fin d := ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k₁.1 1) k₁.isLt⟩
  have hk_eq : kprev = k := Fin.ext (by dsimp only [kprev, k₁]; omega)
  have hWk_bars : (layerToWBT C' hfix' kprev).bars = Wk'.bars := by
    rw [hk_eq]
    have hL : C'.layers k = wbtToLayer Wk' := by
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
    exact dyadicLayersInv_cast_layerToWBT C' hfix' k Wk' hL
  have hhead : (layerToWBT C' hfix' k₁).bars.head
      ((layerToWBT C' hfix' k₁).bars_nonempty_of_pos hk₁_pos) = B := by
    simp only [hWk₁'_bars, List.head_cons]
  have hfinish : ∀ hsum2 hne2,
      updateTwoLayers C' kprev k₁ hne2
        (wbtToLayer (wbtInsertTwice ((layerToWBT C' hfix' k₁).bars.head
          ((layerToWBT C' hfix' k₁).bars_nonempty_of_pos hk₁_pos)) (layerToWBT C' hfix' kprev)))
        (wbtToLayer (wbtEraseHeadNodup (layerToWBT C' hfix' k₁)
          ((layerToWBT C' hfix' k₁).bars_nonempty_of_pos hk₁_pos))) hsum2 = C := by
    intro hsum2 hne2; refine DyadicCompSBTs.ext_layer_fn fun j ↦ ?_; rw [updateTwoLayers_layers]
    by_cases hjk : j = k
    · rw [hjk, ite_eq_left hk_eq.symm]
      refine wbtToLayer_eq_layer C hfix k _ ?_ ?_
      · rw [hk_eq, hhead]
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
        change (C.layers k).1 - 2 * B.lenNat + 2 * B.lenNat = (C.layers k).1
        exact Nat.sub_add_cancel (wbt_len_twice_le_of_count W hc)
      · rw [wbt_insert_twice_bars, hWk_bars, hhead]; dsimp only [Wk']
        rw [wbt_erase_pair_bars]; exact insertSortedWeak_twice_erasePairOnce W.sorted hc
    · by_cases hjk1 : j = k₁
      · rw [hjk1, ite_eq_right (by rw [hk_eq]; exact hne.symm), ite_eq_left rfl]
        refine wbtToLayer_eq_layer C hfix k₁ _ ?_ ?_
        · rw [hhead]
          dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hne.symm, ite_eq_left rfl]
          change (C.layers k₁).1 + B.lenNat - B.lenNat = (C.layers k₁).1; omega
        · rw [wbt_erase_head_nodup_bars, hWk₁'_bars, List.tail_cons]; exact hWk₁_nil.symm
      · rw [ite_eq_right (hk_eq ▸ hjk), ite_eq_right hjk1]
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hjk, ite_eq_right hjk1]
  have hmin : firstAdjPair? (layerToWBT C' hfix' kprev).bars = none ∨
      ∃ U, firstAdjPair? (layerToWBT C' hfix' kprev).bars = some U ∧
        (layerToWBT C' hfix' k₁).bars.head
          ((layerToWBT C' hfix' k₁).bars_nonempty_of_pos hk₁_pos) ≤ U := by
    cases hprev' : firstAdjPair? (layerToWBT C' hfix' kprev).bars with
    | none => exact Or.inl rfl
    | some U =>
      refine Or.inr ⟨U, rfl, ?_⟩
      rw [hhead]; rw [hWk_bars] at hprev'
      have hU2 := firstAdjPair_some_count_ge_two hprev'
      have hUW : 2 ≤ W.bars.count U := if hUB : U = B then hUB ▸ hc else by
        dsimp only [Wk'] at hU2; rw [wbt_erase_pair_bars, erasePairOnce_count_of_ne hUB] at hU2
        exact hU2
      exact firstAdjPair_some_min_dup W.sorted hpair U hUW
  rw [dyadicLayersInv_of_head_insert C' h1' h2' hpair' hk₁_gt0 hmin]
  exact hfinish _ _

private theorem dyadicLayersInv_step_2bi_AB {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) (k : Fin d) (h2 : highestNonemptyLayer? C = some k)
    (hpair : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars = none)
    (hk0 : 0 < k.1)
    (hmin : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
        ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = none ∨
      ∃ U, firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
          ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = some U ∧
        (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.head
          ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars_nonempty_of_pos
            (highestNonemptyLayer_some_spec h2).1) ≤ U) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1; let W := layerToWBT C hfix k
    have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec h2).1
    have hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos; let B := W.bars.head hne
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    have hkne : k₀ ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₀] at this; omega
    let Wprev := layerToWBT C hfix k₀
    dyadicLayersInv (updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
      (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos)) = C := by
  intro hfix W hkpos hne B k₀ hkne Wprev
  set Wprev' := wbtInsertTwice B Wprev; set Wk' := wbtEraseHeadNodup W hne
  set C' := updateTwoLayers C k₀ k hkne (wbtToLayer Wprev') (wbtToLayer Wk')
    (layer_head_lt_sum C hfix k hk0 hkpos)
  have h1' := firstNonFixedLayer_updateTwoLayers C hfix k₀ k hkne Wprev' Wk'
    (layer_head_lt_sum C hfix k hk0 hkpos)
  have hfix' : ∀ j : Fin d, strictStackOrSlash (C'.layers j).2 = (C'.layers j).2 :=
    (firstNonFixedLayer_none_iff C').mp h1'
  have hWprev'_bars : (layerToWBT C' hfix' k₀).bars = Wprev'.bars :=
    dyadicLayersInv_cast_layerToWBT C' hfix' k₀ Wprev'
      (by dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl])
  have hWk'_bars : (layerToWBT C' hfix' k).bars = Wk'.bars :=
    dyadicLayersInv_cast_layerToWBT C' hfix' k Wk'
      (by dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl])
  have hpair_prev' : firstAdjPair? (layerToWBT C' hfix' k₀).bars = some B := by
    rw [hWprev'_bars]; dsimp only [Wprev']; rw [wbt_insert_twice_bars]
    exact wbt_insert_twice_firstAdjPair Wprev.sorted hmin
  by_cases htail : W.bars.tail = []
  · have hk_zero : (C'.layers k).1 = 0 := by
      have hs0 : (C.layers k).1 - B.lenNat = 0 := by
        have := Wk'.sum_len
        dsimp only [Wk'] at this
        rw [wbt_erase_head_nodup_bars, htail, List.map_nil, List.sum_nil] at this
        exact this.symm
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
      exact hs0
    have hk₀_pos : 0 < (C'.layers k₀).1 := by
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
      change 0 < (C.layers k₀).1 + 2 * B.lenNat; have := B.lenNat_pos; omega
    have h2' : highestNonemptyLayer? C' = some k₀ := by
      refine highestNonemptyLayer_eq_some C' k₀ hk₀_pos fun j hj ↦ ?_
      by_cases hjk : j = k
      · exact hjk ▸ hk_zero
      · have hj_gt_k : k < j := by simp only [Fin.lt_def, k₀] at hj ⊢; omega
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right (ne_of_gt hj), ite_eq_right hjk]
        exact (highestNonemptyLayer_some_spec h2).2 j hj_gt_k
    rw [dyadicLayersInv_of_pair C' h1' h2' hpair_prev']
    have hk₁_eq : (⟨k₀.1 + 1, layer_succ_lt_of_pair C' k₀
        (firstAdjPair_some_count_ge_two hpair_prev')⟩ : Fin d) = k :=
      Fin.ext (by dsimp only [k₀]; omega)
    refine DyadicCompSBTs.ext_layer_fn fun j ↦ ?_; rw [updateTwoLayers_layers]
    by_cases hjk₀ : j = k₀
    · rw [hjk₀, ite_eq_left rfl]; refine wbtToLayer_eq_layer C hfix k₀ _ ?_ ?_
      · dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
        change (C.layers k₀).1 + 2 * B.lenNat - 2 * B.lenNat = (C.layers k₀).1; omega
      · rw [wbt_erase_pair_bars, hWprev'_bars]; dsimp only [Wprev']; rw [wbt_insert_twice_bars]
        exact erasePairOnce_insertSortedWeak_twice B Wprev.bars
    · by_cases hjk : j = k
      · rw [hjk, ite_eq_right hkne.symm, ite_eq_left hk₁_eq.symm, hk₁_eq]
        refine wbtToLayer_eq_layer C hfix k _ ?_ ?_
        · rw [hk_zero, Nat.zero_add]
          have hcons := List.cons_head_tail hne; have hs := W.sum_len
          rw [← hcons, htail, List.map_singleton, List.sum_singleton] at hs; exact hs
        · have hLk : C'.layers k = wbtToLayer Wk' := by
            dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
          rw [wbt_insert_bars, dyadicLayersInv_cast_layerToWBT C' hfix' k Wk' hLk]
          dsimp only [Wk']; rw [wbt_erase_head_nodup_bars, htail, insertSortedWeak_nil]
          have hcons := List.cons_head_tail hne; rw [htail] at hcons; exact hcons
      · rw [ite_eq_right hjk₀, ite_eq_right (hk₁_eq ▸ hjk)]
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hjk₀, ite_eq_right hjk]
  · have hk_pos' : 0 < (C'.layers k).1 := by
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil W.bars.tail htail
      have hysum : 0 < (Wk'.bars.map Bar.lenNat).sum := by
        dsimp only [Wk']; rw [wbt_erase_head_nodup_bars]
        exact lt_of_lt_of_le y.lenNat_pos (List.le_sum_of_mem (List.mem_map_of_mem hy))
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
      change 0 < (C.layers k).1 - B.lenNat; rw [← Wk'.sum_len]; exact hysum
    have h2' : highestNonemptyLayer? C' = some k := by
      refine highestNonemptyLayer_eq_some C' k hk_pos' fun j hj ↦ ?_
      have hj0 : k₀ < j := lt_trans (by simp only [Fin.lt_def, k₀]; omega) hj
      dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hj0.ne', ite_eq_right hj.ne']
      exact (highestNonemptyLayer_some_spec h2).2 j hj
    have hW_nd : W.bars.Nodup := (firstAdjPair_none_iff_nodup W.bars W.sorted).mp hpair
    have hpair_k' : firstAdjPair? (layerToWBT C' hfix' k).bars = none := by
      refine (firstAdjPair_none_iff_nodup _ (layerToWBT C' hfix' k).sorted).mpr ?_
      rw [hWk'_bars]; exact wbt_erase_head_nodup_flag W hne hW_nd
    have hne' : (layerToWBT C' hfix' k).bars ≠ [] := by
      rw [hWk'_bars]; dsimp only [Wk']; rw [wbt_erase_head_nodup_bars]; exact htail
    have hhead_gt : B < (layerToWBT C' hfix' k).bars.head hne' := by
      have hmem : (layerToWBT C' hfix' k).bars.head hne' ∈ Wk'.bars :=
        hWk'_bars ▸ List.head_mem hne'
      dsimp only [Wk'] at hmem; rw [wbt_erase_head_nodup_bars] at hmem
      exact wbt_bars_head_lt_of_nodup W hne hW_nd hmem
    have hnle : ¬ ((layerToWBT C' hfix' k).bars.head hne' ≤ B) := not_le_of_gt hhead_gt
    rw [dyadicLayersInv_of_prev_pair C' h1' h2' hpair_k' hk0 hpair_prev' hnle]
    refine DyadicCompSBTs.ext_layer_fn fun j ↦ ?_; rw [updateTwoLayers_layers]
    by_cases hjk₀ : j = k₀
    · rw [hjk₀, ite_eq_left rfl]; refine wbtToLayer_eq_layer C hfix k₀ _ ?_ ?_
      · dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
        change (C.layers k₀).1 + 2 * B.lenNat - 2 * B.lenNat = (C.layers k₀).1; omega
      · rw [wbt_erase_pair_bars, hWprev'_bars]; dsimp only [Wprev']; rw [wbt_insert_twice_bars]
        exact erasePairOnce_insertSortedWeak_twice B Wprev.bars
    · by_cases hjk : j = k
      · rw [hjk, ite_eq_right hkne.symm, ite_eq_left rfl]
        refine wbtToLayer_eq_layer C hfix k _ ?_ ?_
        · dsimp only [C']
          rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
          change (C.layers k).1 - B.lenNat + B.lenNat = (C.layers k).1
          exact Nat.sub_add_cancel (wbt_erase_head_nodup_len W hne)
        · rw [wbt_insert_bars, hWk'_bars]; dsimp only [Wk']; rw [wbt_erase_head_nodup_bars]
          exact wbt_insert_head_erase_head W hne
      · rw [ite_eq_right hjk₀, ite_eq_right hjk]
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hjk₀, ite_eq_right hjk]

private theorem dyadicLayersInv_step_2bi_C {d : ℕ} (C : DyadicCompSBTs d)
    (h1 : firstNonFixedLayer? C = none) (k : Fin d) (h2 : highestNonemptyLayer? C = some k)
    (hpair : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars = none)
    (hk0 : 0 < k.1) {U : Bar}
    (hprev : firstAdjPair? (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1)
      ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars = some U)
    (hnle : ¬ ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.head
      ((layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars_nonempty_of_pos
        (highestNonemptyLayer_some_spec h2).1) ≤ U)) :
    let hfix := (firstNonFixedLayer_none_iff C).mp h1; let W := layerToWBT C hfix k
    have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec h2).1
    have _hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
    let k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
    have hkne : k₀ ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp only [k₀] at this; omega
    let Wprev := layerToWBT C hfix k₀
    have hc : 2 ≤ Wprev.bars.count U := firstAdjPair_some_count_ge_two hprev
    dyadicLayersInv (updateTwoLayers C k₀ k hkne (wbtToLayer (wbtErasePair U Wprev hc))
      (wbtToLayer (wbtInsert U W)) (layer_pair_down_sum C hfix k hk0 hc)) = C := by
  intro hfix W hkpos hne k₀ hkne Wprev hc
  set Wprev' := wbtErasePair U Wprev hc; set Wk' := wbtInsert U W
  set C' := updateTwoLayers C k₀ k hkne (wbtToLayer Wprev') (wbtToLayer Wk')
    (layer_pair_down_sum C hfix k hk0 hc)
  have h1' := firstNonFixedLayer_updateTwoLayers C hfix k₀ k hkne Wprev' Wk'
    (layer_pair_down_sum C hfix k hk0 hc)
  have hfix' : ∀ j : Fin d, strictStackOrSlash (C'.layers j).2 = (C'.layers j).2 :=
    (firstNonFixedLayer_none_iff C').mp h1'
  have hWprev'_bars : (layerToWBT C' hfix' k₀).bars = Wprev'.bars :=
    dyadicLayersInv_cast_layerToWBT C' hfix' k₀ Wprev'
      (by dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl])
  have hWk'_bars : (layerToWBT C' hfix' k).bars = Wk'.bars :=
    dyadicLayersInv_cast_layerToWBT C' hfix' k Wk'
      (by dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl])
  have hk_pos' : 0 < (C'.layers k).1 := by
    dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
    change 0 < (C.layers k).1 + U.lenNat; have := U.lenNat_pos; omega
  have h2' : highestNonemptyLayer? C' = some k := by
    refine highestNonemptyLayer_eq_some C' k hk_pos' fun j hj ↦ ?_
    have hj0 : k₀ < j := lt_trans (by simp only [Fin.lt_def, k₀]; omega) hj
    dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hj0.ne', ite_eq_right hj.ne']
    exact (highestNonemptyLayer_some_spec h2).2 j hj
  have hW_nd : W.bars.Nodup := (firstAdjPair_none_iff_nodup W.bars W.sorted).mp hpair
  have hUB : U < W.bars.head hne := lt_of_not_ge hnle
  have hpair_k' : firstAdjPair? (layerToWBT C' hfix' k).bars = none := by
    refine (firstAdjPair_none_iff_nodup _ (layerToWBT C' hfix' k).sorted).mpr ?_
    rw [hWk'_bars]; exact wbt_insert_head_lt_nodup W hne hW_nd hUB
  have hbars' : (layerToWBT C' hfix' k).bars = U :: W.bars :=
    hWk'_bars.trans (wbt_insert_head_lt_bars W hne hUB)
  have hne' : (layerToWBT C' hfix' k).bars ≠ [] := by rw [hbars']; simp
  have hhead' : (layerToWBT C' hfix' k).bars.head
      ((layerToWBT C' hfix' k).bars_nonempty_of_pos hk_pos') = U := by
    simp only [hbars', List.head_cons]
  have htail' : (layerToWBT C' hfix' k).bars.tail = W.bars := by simp only [hbars', List.tail_cons]
  have hfinish : ∀ hsum2,
      updateTwoLayers C' k₀ k hkne
        (wbtToLayer (wbtInsertTwice ((layerToWBT C' hfix' k).bars.head
          ((layerToWBT C' hfix' k).bars_nonempty_of_pos hk_pos')) (layerToWBT C' hfix' k₀)))
        (wbtToLayer (wbtEraseHeadNodup (layerToWBT C' hfix' k)
          ((layerToWBT C' hfix' k).bars_nonempty_of_pos hk_pos'))) hsum2 = C := by
    intro hsum2; refine DyadicCompSBTs.ext_layer_fn fun j ↦ ?_; rw [updateTwoLayers_layers]
    by_cases hjk₀ : j = k₀
    · rw [hjk₀, ite_eq_left rfl]; refine wbtToLayer_eq_layer C hfix k₀ _ ?_ ?_
      · rw [hhead']
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_left rfl]
        change (C.layers k₀).1 - 2 * U.lenNat + 2 * U.lenNat = (C.layers k₀).1
        exact Nat.sub_add_cancel (wbt_len_twice_le_of_count Wprev hc)
      · rw [wbt_insert_twice_bars, hhead', hWprev'_bars]; dsimp only [Wprev']
        rw [wbt_erase_pair_bars]; exact insertSortedWeak_twice_erasePairOnce Wprev.sorted hc
    · by_cases hjk : j = k
      · rw [hjk, ite_eq_right hkne.symm, ite_eq_left rfl]
        refine wbtToLayer_eq_layer C hfix k _ ?_ ?_
        · rw [hhead']
          dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hkne.symm, ite_eq_left rfl]
          change (C.layers k).1 + U.lenNat - U.lenNat = (C.layers k).1; omega
        · rw [wbt_erase_head_nodup_bars, htail']
      · rw [ite_eq_right hjk₀, ite_eq_right hjk]
        dsimp only [C']; rw [updateTwoLayers_layers, ite_eq_right hjk₀, ite_eq_right hjk]
  have hmin : firstAdjPair? (layerToWBT C' hfix' k₀).bars = none ∨
      ∃ V, firstAdjPair? (layerToWBT C' hfix' k₀).bars = some V ∧
        (layerToWBT C' hfix' k).bars.head
          ((layerToWBT C' hfix' k).bars_nonempty_of_pos hk_pos') ≤ V := by
    cases hprev' : firstAdjPair? (layerToWBT C' hfix' k₀).bars with
    | none => exact Or.inl rfl
    | some V =>
      refine Or.inr ⟨V, rfl, ?_⟩
      rw [hhead']; rw [hWprev'_bars] at hprev'
      have hV2 := firstAdjPair_some_count_ge_two hprev'
      have hVW : 2 ≤ Wprev.bars.count V := if hVU : V = U then hVU ▸ hc else by
        dsimp only [Wprev'] at hV2; rw [wbt_erase_pair_bars, erasePairOnce_count_of_ne hVU] at hV2
        exact hV2
      exact firstAdjPair_some_min_dup Wprev.sorted hprev V hVW
  rw [dyadicLayersInv_of_head_insert C' h1' h2' hpair_k' hk0 hmin]
  exact hfinish _

private theorem sigma_congrArg_snd {f : ∀ {m : ℕ}, CompSBT m → CompSBT m}
    {x y : Σ m : ℕ, CompSBT m} (h : x = y) :
    (⟨x.1, f x.2⟩ : Σ m : ℕ, CompSBT m) = ⟨y.1, f y.2⟩ := by subst h; rfl

private theorem dyadicLayersInv_involutive {d : ℕ} (C : DyadicCompSBTs d) :
    dyadicLayersInv (dyadicLayersInv C) = C := by
  cases h1 : firstNonFixedLayer? C with
  | some k =>
    have hspec := firstNonFixedLayer_some_spec h1
    have hne' : strictStackOrSlash (strictStackOrSlash (C.layers k).2) ≠
        strictStackOrSlash (C.layers k).2 := by
      rw [strictStackOrSlash_involutive]; exact hspec.1.symm
    have h1' := updateOneLayer_firstNonFixed_eq C k hspec.2 _ hne'
    rw [dyadicLayersInv_of_nonFixed C h1, dyadicLayersInv_of_nonFixed _ h1']
    refine DyadicCompSBTs.ext_layer_fn fun j ↦ ?_; rw [updateOneLayer_layers]
    by_cases hj : j = k
    · rw [hj, ite_eq_left rfl]
      have hL : (updateOneLayer C k (strictStackOrSlash (C.layers k).2)).layers k =
          ⟨(C.layers k).1, strictStackOrSlash (C.layers k).2⟩ := by
        rw [updateOneLayer_layers, ite_eq_left rfl]
      exact (sigma_congrArg_snd (f := @strictStackOrSlash) hL).trans
        (congrArg (Sigma.mk (C.layers k).1) (strictStackOrSlash_involutive _))
    · rw [ite_eq_right hj, updateOneLayer_layers, ite_eq_right hj]
  | none =>
    have hfix := (firstNonFixedLayer_none_iff C).mp h1
    cases h2 : highestNonemptyLayer? C with
    | none =>
      rw [dyadicLayersInv_of_fixed_none C h1 h2, dyadicLayersInv_of_fixed_none C h1 h2]
    | some k =>
      cases hpair : firstAdjPair? (layerToWBT C hfix k).bars with
      | some B =>
        rw [dyadicLayersInv_of_pair C h1 h2 hpair]
        exact dyadicLayersInv_step_2a C h1 k h2 hpair
      | none =>
        by_cases hk0 : 0 < k.1
        · cases hprev : firstAdjPair? (layerToWBT C hfix
              ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩).bars with
          | none =>
            rw [dyadicLayersInv_of_head_insert C h1 h2 hpair hk0 (Or.inl hprev)]
            exact dyadicLayersInv_step_2bi_AB C h1 k h2 hpair hk0 (Or.inl hprev)
          | some U =>
            by_cases hBU : (layerToWBT C hfix k).bars.head
                ((layerToWBT C hfix k).bars_nonempty_of_pos
                  (highestNonemptyLayer_some_spec h2).1) ≤ U
            · rw [dyadicLayersInv_of_head_insert C h1 h2 hpair hk0 (Or.inr ⟨U, hprev, hBU⟩)]
              exact dyadicLayersInv_step_2bi_AB C h1 k h2 hpair hk0 (Or.inr ⟨U, hprev, hBU⟩)
            · rw [dyadicLayersInv_of_prev_pair C h1 h2 hpair hk0 hprev hBU]
              exact dyadicLayersInv_step_2bi_C C h1 k h2 hpair hk0 hprev hBU
        · rw [dyadicLayersInv_of_hk0_false C h1 h2 hpair hk0,
            dyadicLayersInv_of_hk0_false C h1 h2 hpair hk0]

private theorem dyadicLayersInv_length_shift_or_fixed {d : ℕ} (C : DyadicCompSBTs d) :
    ((dyadicLayersInv C).length = C.length + 1 ∨ C.length = (dyadicLayersInv C).length + 1) ∨
      ∃ h1 : firstNonFixedLayer? C = none,
        ∀ k : Fin d, (0 < k.1 → (C.layers k).1 = 0) ∧
          (k.1 = 0 → (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.Nodup) := by
  by_cases h1 : firstNonFixedLayer? C = none
  swap
  · obtain ⟨k, h1'⟩ := Option.ne_none_iff_exists'.mp h1
    rw [dyadicLayersInv_of_nonFixed C h1']
    have hne := (firstNonFixedLayer_some_spec h1').1
    have hadd := updateOneLayer_length_add C k (strictStackOrSlash (C.layers k).2)
    rcases strictStackOrSlash_length_ne hne with hs | hs
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr (by omega))
  · have hfix : ∀ j : Fin d, strictStackOrSlash (C.layers j).2 = (C.layers j).2 :=
      (firstNonFixedLayer_none_iff C).mp h1
    cases h2 : highestNonemptyLayer? C with
    | none =>
      refine Or.inr ⟨h1, fun k ↦ ?_⟩
      have hk0 : (C.layers k).1 = 0 := (highestNonemptyLayer_none_iff C).mp h2 k
      exact ⟨fun _ ↦ hk0, fun _ ↦ by rw [wbt_bars_eq_nil_of_zero hk0]; exact List.nodup_nil⟩
    | some k =>
      set W := layerToWBT C hfix k
      have hWk_len : (C.layers k).2.length = W.numRows :=
        (strictStackOrSlashFixedEquiv_length_eq_numRows (C.layers k).1
          ⟨(C.layers k).2, hfix k⟩).symm
      cases hpair : firstAdjPair? W.bars with
      | some B =>
        rw [dyadicLayersInv_of_pair C h1 h2 hpair]
        set hc := firstAdjPair_some_count_ge_two hpair
        set k₁ : Fin d := ⟨k.1 + 1, layer_succ_lt_of_pair C k hc⟩
        have hne : k ≠ k₁ := fun h' ↦ by
          have := congrArg Fin.val h'; dsimp only [k₁] at this; omega
        have hWk₁_len : (C.layers k₁).2.length = (layerToWBT C hfix k₁).numRows :=
          (strictStackOrSlashFixedEquiv_length_eq_numRows (C.layers k₁).1
            ⟨(C.layers k₁).2, hfix k₁⟩).symm
        have hlen := updateTwoLayers_length C k k₁ hne
          (wbtToLayer (wbtErasePair B W hc))
          (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁))) (layer_pair_up_sum C hfix k hc)
        have h1r := wbt_erase_pair_numRows B W hc
        have h2r := wbt_insert_numRows B (layerToWBT C hfix k₁)
        rw [wbtToLayer_length, wbtToLayer_length] at hlen
        have hres : C.length = (updateTwoLayers C k k₁ hne (wbtToLayer (wbtErasePair B W hc))
            (wbtToLayer (wbtInsert B (layerToWBT C hfix k₁)))
            (layer_pair_up_sum C hfix k hc)).length + 1 := by omega
        exact Or.inl (Or.inr hres)
      | none =>
        by_cases hk0 : 0 < k.1
        · have hkpos : 0 < (C.layers k).1 := (highestNonemptyLayer_some_spec h2).1
          have hne : W.bars ≠ [] := W.bars_nonempty_of_pos hkpos
          set B := W.bars.head hne
          set k₀ : Fin d := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
          have hkne : k₀ ≠ k := fun h' ↦ by
            have := congrArg Fin.val h'; dsimp only [k₀] at this; omega
          set Wprev := layerToWBT C hfix k₀
          have hWprev_len : (C.layers k₀).2.length = Wprev.numRows :=
            (strictStackOrSlashFixedEquiv_length_eq_numRows (C.layers k₀).1
              ⟨(C.layers k₀).2, hfix k₀⟩).symm
          have hWhead : (wbtEraseHeadNodup W hne).numRows + 1 = W.numRows := by
            rw [WBT.numRows_apply, WBT.numRows_apply, wbt_erase_head_nodup_bars]
            rw [← List.cons_head_tail hne, List.length_cons]; simp
          cases hprev : firstAdjPair? Wprev.bars with
          | none =>
            rw [dyadicLayersInv_of_head_insert C h1 h2 hpair hk0 (Or.inl hprev)]
            have hlen := updateTwoLayers_length C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
              (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos)
            rw [wbtToLayer_length, wbtToLayer_length, wbt_insert_twice_numRows, hWprev_len,
              hWk_len] at hlen
            have hres : (updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
                (wbtToLayer (wbtEraseHeadNodup W hne))
                (layer_head_lt_sum C hfix k hk0 hkpos)).length = C.length + 1 := by omega
            exact Or.inl (Or.inl hres)
          | some U =>
            by_cases hBU : B ≤ U
            · rw [dyadicLayersInv_of_head_insert C h1 h2 hpair hk0 (Or.inr ⟨U, hprev, hBU⟩)]
              have hlen := updateTwoLayers_length C k₀ k hkne
                (wbtToLayer (wbtInsertTwice B Wprev))
                (wbtToLayer (wbtEraseHeadNodup W hne)) (layer_head_lt_sum C hfix k hk0 hkpos)
              rw [wbtToLayer_length, wbtToLayer_length, wbt_insert_twice_numRows, hWprev_len,
                hWk_len] at hlen
              have hres : (updateTwoLayers C k₀ k hkne (wbtToLayer (wbtInsertTwice B Wprev))
                  (wbtToLayer (wbtEraseHeadNodup W hne))
                  (layer_head_lt_sum C hfix k hk0 hkpos)).length = C.length + 1 := by omega
              exact Or.inl (Or.inl hres)
            · rw [dyadicLayersInv_of_prev_pair C h1 h2 hpair hk0 hprev hBU]
              set hc := firstAdjPair_some_count_ge_two hprev
              have hlen := updateTwoLayers_length C k₀ k hkne
                (wbtToLayer (wbtErasePair U Wprev hc)) (wbtToLayer (wbtInsert U W))
                (layer_pair_down_sum C hfix k hk0 hc)
              have h1r := wbt_erase_pair_numRows U Wprev hc
              have h2r := wbt_insert_numRows U W
              rw [wbtToLayer_length, wbtToLayer_length] at hlen
              have hres : C.length = (updateTwoLayers C k₀ k hkne
                  (wbtToLayer (wbtErasePair U Wprev hc)) (wbtToLayer (wbtInsert U W))
                  (layer_pair_down_sum C hfix k hk0 hc)).length + 1 := by omega
              exact Or.inl (Or.inr hres)
        · refine Or.inr ⟨h1, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
          · exact (highestNonemptyLayer_some_spec h2).2 j (by simp only [Fin.lt_def]; omega)
          · have hjk : j = k := Fin.ext (by omega); subst hjk
            exact (firstAdjPair_none_iff_nodup W.bars W.sorted).mp hpair

private theorem dyadicLayersInv_fixed_iff {d : ℕ} (C : DyadicCompSBTs d) :
    dyadicLayersInv C = C ↔
      ∃ h1 : firstNonFixedLayer? C = none,
        ∀ k : Fin d, (0 < k.1 → (C.layers k).1 = 0) ∧
          (k.1 = 0 → (layerToWBT C ((firstNonFixedLayer_none_iff C).mp h1) k).bars.Nodup) := by
  constructor
  · intro hfix_eq
    rcases dyadicLayersInv_length_shift_or_fixed C with (h1 | h2) | hex
    · have := congrArg DyadicCompSBTs.length hfix_eq; omega
    · have := congrArg DyadicCompSBTs.length hfix_eq; omega
    · exact hex
  · rintro ⟨h1, hall⟩
    cases h2 : highestNonemptyLayer? C with
    | none => exact dyadicLayersInv_of_fixed_none C h1 h2
    | some kmax =>
      have hkmax0 : ¬ 0 < kmax.1 := fun hgt ↦
        absurd ((hall kmax).1 hgt) (Nat.ne_of_gt (highestNonemptyLayer_some_spec h2).1)
      have hpair := (firstAdjPair_none_iff_nodup _ (layerToWBT C _ kmax).sorted).mpr
        ((hall kmax).2 (Nat.eq_zero_of_not_pos hkmax0))
      exact dyadicLayersInv_of_hk0_false C h1 h2 hpair hkmax0

private theorem dyadicLayersInv_length_ne {d : ℕ} {C : DyadicCompSBTs d}
    (h : dyadicLayersInv C ≠ C) :
    (dyadicLayersInv C).length = C.length + 1 ∨ C.length = (dyadicLayersInv C).length + 1 := by
  rcases dyadicLayersInv_length_shift_or_fixed C with hshift | hex
  · exact hshift
  · exact absurd ((dyadicLayersInv_fixed_iff C).mpr hex) h

private theorem dyadicLayersInv_neg_pow_length (R : Type*) [CommRing R] {d : ℕ}
    {C : DyadicCompSBTs d} (h : dyadicLayersInv C ≠ C) :
    (-1 : R) ^ (dyadicLayersInv C).length = - (-1 : R) ^ C.length := by
  rcases dyadicLayersInv_length_ne h with h1 | h2
  exacts [by rw [h1, pow_succ, mul_neg_one], by rw [h2, pow_succ, mul_neg_one, neg_neg]]

private theorem sigma_compSBT_zero_eq {x y : Σ m : ℕ, CompSBT m} (hx : x.1 = 0) (hy : y.1 = 0) :
    x = y := by
  rcases x with ⟨mx, Cx⟩; rcases y with ⟨my, Cy⟩; dsimp only at hx hy; subst hx; subst hy
  exact congrArg (Sigma.mk 0) (Subsingleton.elim Cx Cy)

private theorem dyadicLayers_fixed_deg0 {d : ℕ} (hd : 0 < d) (C : DyadicCompSBTs d)
    (hzero : ∀ k : Fin d, 0 < k.1 → (C.layers k).1 = 0) : (C.layers ⟨0, hd⟩).1 = d := by
  have hsum := C.sum_deg
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))] at hsum
  have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), 2 ^ j.1 * (C.layers j).1 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j (Nat.pos_of_ne_zero fun hz ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hz)), mul_zero]
  rw [hrest, add_zero, pow_zero, one_mul] at hsum; exact hsum

private noncomputable def dyadicLayersInvFixed_to (d : ℕ)
    (C : {C : DyadicCompSBTs d // dyadicLayersInv C = C}) : SBT d :=
  if hd : 0 < d then
    let hex := (dyadicLayersInv_fixed_iff C.1).mp C.2
    let k₀ : Fin d := ⟨0, hd⟩
    let hdeg := dyadicLayers_fixed_deg0 hd C.1 (fun k hk ↦ (hex.2 k).1 hk)
    let W₀ := (layerToWBT C.1 ((firstNonFixedLayer_none_iff C.1).mp hex.1) k₀).cast hdeg
    ⟨W₀, (WBT.isStrict_iff_nodup W₀).mpr (by rw [WBT.cast_bars]; exact (hex.2 k₀).2 rfl)⟩
  else SBT.empty.cast (Nat.eq_zero_of_not_pos hd).symm

private noncomputable def dyadicLayersInvFixed_inv (d : ℕ) (S : SBT d) :
    {C : DyadicCompSBTs d // dyadicLayersInv C = C} :=
  let C : DyadicCompSBTs d :=
    { layers := fun k ↦ if k.1 = 0 then wbtToLayer S.toWBT else ⟨0, CompSBT.empty⟩
      sum_deg := by
        by_cases hd : 0 < d
        · let k₀ : Fin d := ⟨0, hd⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
          have h0 : 2 ^ k₀.1 * (if k₀.1 = 0 then wbtToLayer S.toWBT else ⟨0, CompSBT.empty⟩).1 =
              d := by simp [k₀, wbtToLayer]
          have hrest : ∑ j ∈ Finset.univ.erase k₀,
              2 ^ j.1 * (if j.1 = 0 then wbtToLayer S.toWBT else ⟨0, CompSBT.empty⟩).1 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [ite_eq_right fun hz ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hz), mul_zero]
          rw [h0, hrest, add_zero]
        · obtain rfl := Nat.eq_zero_of_not_pos hd; simp }
  have h1 : firstNonFixedLayer? C = none := by
    rw [firstNonFixedLayer_none_iff]; intro k; dsimp only [C]
    by_cases hk : k.1 = 0
    · rw [ite_eq_left hk]; exact wbtToLayer_fixed S.toWBT
    · rw [ite_eq_right hk]; exact strictStackOrSlash_zero _
  have hfix := (firstNonFixedLayer_none_iff C).mp h1
  ⟨C, (dyadicLayersInv_fixed_iff C).mpr ⟨h1, fun k ↦ ⟨fun hk ↦ by
    dsimp only [C]; rw [ite_eq_right hk.ne'], fun hk ↦ by
    rw [dyadicLayersInv_cast_layerToWBT C hfix k S.toWBT (by dsimp only [C]; rw [ite_eq_left hk])]
    exact (WBT.isStrict_iff_nodup S.toWBT).mp S.strict⟩⟩⟩

private theorem dyadicLayersInvFixed_inv_layers (d : ℕ) (S : SBT d) (j : Fin d) :
    (dyadicLayersInvFixed_inv d S).1.layers j =
      if j.1 = 0 then wbtToLayer S.toWBT else ⟨0, CompSBT.empty⟩ := by rfl

private noncomputable def dyadicLayersInvFixedEquiv (d : ℕ) :
    {C : DyadicCompSBTs d // dyadicLayersInv C = C} ≃ SBT d where
  toFun := dyadicLayersInvFixed_to d
  invFun := dyadicLayersInvFixed_inv d
  left_inv C := by
    apply Subtype.ext; apply DyadicCompSBTs.ext_layer_fn; intro j
    rw [dyadicLayersInvFixed_inv_layers]
    have hall := ((dyadicLayersInv_fixed_iff C.1).mp C.2).2
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    by_cases hj : j.1 = 0
    · rw [ite_eq_left hj]; dsimp only [dyadicLayersInvFixed_to]; rw [dite_eq_left hd]
      refine wbtToLayer_eq_layer C.1
        ((firstNonFixedLayer_none_iff C.1).mp ((dyadicLayersInv_fixed_iff C.1).mp C.2).1)
        j _ ?_ ?_
      · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
        rw [hj0]; exact (dyadicLayers_fixed_deg0 hd C.1 fun k hk ↦ (hall k).1 hk).symm
      · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj; rw [hj0, SBT.toWBT, WBT.cast_bars]
    · rw [ite_eq_right hj]
      exact sigma_compSBT_zero_eq rfl ((hall j).1 (Nat.pos_of_ne_zero hj))
  right_inv S := by
    by_cases hd : 0 < d
    · apply SBT.ext; apply WBT.ext
      dsimp only [dyadicLayersInvFixed_to]; rw [dite_eq_left hd]; dsimp only; rw [WBT.cast_bars]
      exact dyadicLayersInv_cast_layerToWBT _ _ ⟨0, hd⟩ S.toWBT
        (by rw [dyadicLayersInvFixed_inv_layers, ite_eq_left rfl])
    · obtain rfl := Nat.eq_zero_of_not_pos hd; exact Subsingleton.elim _ _

private theorem dyadicLayersInvFixedEquiv_monom (d : ℕ)
    (C : {C : DyadicCompSBTs d // dyadicLayersInv C = C}) :
    (dyadicLayersInvFixedEquiv d C).monom = C.1.monom := by
  by_cases hd : 0 < d
  · dsimp only [dyadicLayersInvFixedEquiv, Equiv.coe_fn_mk, dyadicLayersInvFixed_to]
    rw [dite_eq_left hd]
    set k₀ : Fin d := ⟨0, hd⟩
    rw [SBT.monom_def, WBT.monom_cast, dyadicCompSBTs_monom_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrest : ∑ j ∈ Finset.univ.erase k₀, (2 ^ j.1) • (C.1.layers j).2.monom = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hdeg := (((dyadicLayersInv_fixed_iff C.1).mp C.2).2 j).1
          (Nat.pos_of_ne_zero fun hz ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hz))
        rw [monoDeg_eq_zero_iff.mp ((C.1.layers j).2.monoDeg_monom.trans hdeg), smul_zero]
    rw [hrest, add_zero, show (k₀.1 : ℕ) = 0 from rfl, pow_zero, one_smul]
    dsimp only [layerToWBT]
    exact strictStackOrSlashFixedEquiv_monom (C.1.layers ⟨0, hd⟩).1
      ⟨(C.1.layers ⟨0, hd⟩).2,
        (firstNonFixedLayer_none_iff C.1).mp ((dyadicLayersInv_fixed_iff C.1).mp C.2).1 ⟨0, hd⟩⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hd
    dsimp only [dyadicLayersInvFixedEquiv, Equiv.coe_fn_mk, dyadicLayersInvFixed_to]
    rw [dite_eq_right (Nat.not_lt_zero _), dyadicCompSBTs_monom_eq]; simp

private theorem dyadicLayersInvFixedEquiv_numRows (d : ℕ)
    (C : {C : DyadicCompSBTs d // dyadicLayersInv C = C}) :
    (dyadicLayersInvFixedEquiv d C).numRows = C.1.length := by
  by_cases hd : 0 < d
  · dsimp only [dyadicLayersInvFixedEquiv, Equiv.coe_fn_mk, dyadicLayersInvFixed_to]
    rw [dite_eq_left hd]
    set k₀ : Fin d := ⟨0, hd⟩
    rw [SBT.numRows_apply, WBT.cast_bars, ← WBT.numRows_apply, dyadicCompSBTs_length_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrest : ∑ j ∈ Finset.univ.erase k₀, (C.1.layers j).2.length = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        (C.1.layers j).2.length_eq_zero_iff.mpr ((((dyadicLayersInv_fixed_iff C.1).mp C.2).2 j).1
          (Nat.pos_of_ne_zero fun hz ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hz)))
    rw [hrest, add_zero]; dsimp only [layerToWBT]
    exact strictStackOrSlashFixedEquiv_length_eq_numRows (C.1.layers k₀).1 ⟨(C.1.layers k₀).2, _⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hd
    dsimp only [dyadicLayersInvFixedEquiv, Equiv.coe_fn_mk, dyadicLayersInvFixed_to]
    rw [dite_eq_right (Nat.not_lt_zero _), dyadicCompSBTs_length_eq]; simp

/-- Sign-reversing involution $\sigma^E_{E^+}$ on dyadic poly strict bar tableaux
`Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1` (`prop:EinE+`). -/
noncomputable def dyadicPsbtInv (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1 :=
  (dyadicCompEquiv d).symm (dyadicLayersInv (dyadicCompEquiv d p))

theorem dyadicPsbtInv_involutive (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    dyadicPsbtInv d (dyadicPsbtInv d p) = p := by
  simp [dyadicPsbtInv, dyadicLayersInv_involutive]

theorem dyadicPsbtInv_monom (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    (dyadicPsbtInv d p).2.monom = p.2.monom := by
  rw [dyadicPsbtInv, dyadicCompEquiv_symm_monom, dyadicLayersInv_monom, dyadicCompEquiv_monom]

theorem dyadicPsbtInv_neg_pow_length (R : Type*) [CommRing R] (d : ℕ)
    {p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1} (h : dyadicPsbtInv d p ≠ p) :
    (-1 : R) ^ (dyadicPsbtInv d p).1.1.length = - (-1 : R) ^ p.1.1.length := by
  have hne : dyadicLayersInv (dyadicCompEquiv d p) ≠ dyadicCompEquiv d p := fun heq ↦ by
    apply h; rw [dyadicPsbtInv, heq, Equiv.symm_apply_apply]
  rw [dyadicPsbtInv, dyadicCompEquiv_symm_length, ← dyadicCompEquiv_length d p]
  exact dyadicLayersInv_neg_pow_length R hne

/-- Fixed-point bijection between `{p // dyadicPsbtInv d p = p}` and `SBT d` (`prop:EinE+`). -/
noncomputable def dyadicPsbtInvFixedEquiv (d : ℕ) :
    {p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1 // dyadicPsbtInv d p = p} ≃ SBT d :=
  (Equiv.subtypeEquiv (dyadicCompEquiv d) fun p ↦ by
    rw [dyadicPsbtInv, Equiv.symm_apply_eq]).trans (dyadicLayersInvFixedEquiv d)

theorem dyadicPsbtInvFixedEquiv_monom (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1 // dyadicPsbtInv d p = p}) :
    (dyadicPsbtInvFixedEquiv d p).monom = p.1.2.monom := by
  dsimp only [dyadicPsbtInvFixedEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact (dyadicLayersInvFixedEquiv_monom d _).trans (dyadicCompEquiv_monom d p.1)

theorem dyadicPsbtInvFixedEquiv_sgn (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1 // dyadicPsbtInv d p = p}) :
    (dyadicPsbtInvFixedEquiv d p).sgn R = (-1 : R) ^ p.1.1.1.length := by
  dsimp only [dyadicPsbtInvFixedEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  rw [SBT.sgn_def, ← SBT.numRows_apply]
  have hp : dyadicLayersInv (dyadicCompEquiv d p.1) = dyadicCompEquiv d p.1 := by
    simpa [dyadicPsbtInv, Equiv.symm_apply_eq] using p.2
  exact congrArg ((-1 : R) ^ ·)
    ((dyadicLayersInvFixedEquiv_numRows d ⟨dyadicCompEquiv d p.1, hp⟩).trans
      (dyadicCompEquiv_length d p.1))

/-- **Proposition (`prop:EinE+`)**: for `d ≥ 0`,
`E_d = ∑_{δ ∈ PCom_dya(d)} (-1)^{ℓ(δ)} E^+_δ`. -/
theorem EGen_eq_sum_dyadic_EPlusGen (R : Type*) [CommRing R] (d : ℕ) :
    EGen R d = ∑ δ : {δ : PolyComp d // δ.IsDyadic},
      (-1 : R) ^ δ.1.length • evalComp (EPlusGen R) δ.1 :=
  (PSym.eq_of_fiber_involution_equiv (dyadicPsbtFiber d) (sbtFiber d)
    (fun _ _ ↦ mem_dyadicPsbtFiber_iff) (fun _ _ ↦ mem_sbtFiber_iff)
    (fun p ↦ (-1 : R) ^ p.1.1.length) (fun T ↦ T.sgn R)
    (coeff_sum_dyadic_evalComp_EPlusGen R d) (coeff_EGen_eq_sum_sbtFiber d)
    (dyadicPsbtInv d) (dyadicPsbtInv_involutive d) (dyadicPsbtInv_monom d)
    (fun _ h ↦ dyadicPsbtInv_neg_pow_length R d h)
    (dyadicPsbtInvFixedEquiv d) (dyadicPsbtInvFixedEquiv_monom d)
    (dyadicPsbtInvFixedEquiv_sgn R d)).symm

/-- Adams-scaled block form of `prop:EinE+`:
`E_{d^r} = ∑_{δ ∈ PCom_dya(d)} (-1)^{ℓ(δ)} E^+_{δ^r}`. -/
theorem evalBlock_EGen_eq_sum_dyadic_EPlusGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (EGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsDyadic},
      (-1 : R) ^ δ.1.length • evalComp (EPlusGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, EGen_eq_sum_dyadic_EPlusGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

end Papers.arxiv_2510_12723




