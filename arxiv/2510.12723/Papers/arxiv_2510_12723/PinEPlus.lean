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

public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.HEPMarked
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Singular Dyadic `E^+`-Expansion of `P` (`prop:PinE+`, Section 5.3) and Erratum #2

Formalizes Section 5.3 (`prop:PinE+`, `psymTM_draft7.tex`, lines 1527–1542) of
`arXiv:2510.12723v1` inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms,
together with the `d = 0` statement discrepancy (Erratum #2).

## Main declarations

- `Papers.arxiv_2510_12723.PGen_eq_sum_dyadicStar_lastSize_EPlusGen`: for `0 < d`,
  `P_d = ∑_{δ ∈ PCom*_dya(d)} (-1)^{ℓ(δ) - 1} L(δ) E^+_δ`.
- `Papers.arxiv_2510_12723.evalBlock_PGen_eq_sum_dyadicStar_lastSize_EPlusGen`: Adams-scaled
  block expansion `P_{d^r} = ∑_{δ ∈ PCom*_dya(d)} (-1)^{ℓ(δ) - 1} L(δ) E^+_{δ^r}`.
- `Papers.arxiv_2510_12723.sum_dyadicStar_lastSize_EPlusGen_zero`: the right-hand sum vanishes
  at `d = 0`.
- `Papers.arxiv_2510_12723.PGen_zero_ne_sum_dyadicStar_EPlusGen`: Erratum #2, showing that
  `prop:PinE+` fails at `d = 0` over any nontrivial commutative ring `R`.

## Source correspondence

Source file: `psymTM_draft7.tex` (`arXiv:2510.12723v1`):
- Section 5.3 (lines 1527–1542): Proposition `prop:PinE+`, proved by decomposing
  `PCom*_dya(d)` into dyadic multiplicity layers `2^k ∣ d`, applying the marked SBT involution
  `markedCompSbtInv` on each layer, and summing the alternating power-of-two weights over the
  tower of rectangular bar tableaux.

## Formalization notes

- Erratum #2 (`prop:PinE+` at `d = 0`): Proposition `prop:PinE+` in `psymTM_draft7.tex` (line
  1530) is stated for `d ≥ 0`, but `P_0 = 1` while `PCom*_dya(0)` is empty (singular dyadic
  polycompositions are nonempty by definition), so the right-hand sum equals `0 ≠ 1` over any
  nontrivial commutative ring `R`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries

/-! ### Private Dyadic Arithmetic, Fiber Scaling, and Alternating Tower Sums -/

private def twoPowPNat (k : ℕ) : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩

private theorem twoPowPNat_coe (k : ℕ) : (twoPowPNat k : ℕ) = 2 ^ k := rfl

private noncomputable def scaleFiber {α : Type*} (r : ℕ+) (fib : MonoExp → Finset α)
    (e : MonoExp) : Finset α :=
  if ∀ p ∈ e.support, (r : ℕ) ∣ e p then fib (e.mapRange (· / (r : ℕ)) (Nat.zero_div _)) else ∅

private theorem mem_scaleFiber_iff {α : Type*} {m : α → MonoExp} (r : ℕ+)
    (fib : MonoExp → Finset α) (hfib : ∀ a e, a ∈ fib e ↔ m a = e) (a : α) (e : MonoExp) :
    a ∈ scaleFiber r fib e ↔ (r : ℕ) • m a = e := by
  unfold scaleFiber; split_ifs with hdvd
  · rw [hfib]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]; ext p; exact if hp : p ∈ e.support then Nat.mul_div_cancel' (hdvd p hp) else by
        simp [Finsupp.notMem_support_iff.mp hp]
    · rw [← h]; ext p; simp [Nat.mul_div_cancel_left _ r.pos]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ hdvd fun p _ ↦ h ▸ dvd_mul_right (r : ℕ) (m a p)

private theorem coeff_adamsHom_eq_sum_scaleFiber {R α : Type*} [CommRing R] (r : ℕ+)
    {g : PSym R} (fib : MonoExp → Finset α) (w : α → R)
    (hg : ∀ e, g.1.coeff e = ∑ a ∈ fib e, w a) (e : MonoExp) :
    (adamsHom r g).1.coeff e = ∑ a ∈ scaleFiber r fib e, w a := by
  classical
  change (MvPowerSeries.expand (r : ℕ) r.ne_zero g.1).coeff e = _; unfold scaleFiber
  by_cases hdvd : ∀ p ∈ e.support, (r : ℕ) ∣ e p
  · rw [ite_eq_left hdvd]
    have hm : (r : ℕ) • e.mapRange (· / (r : ℕ)) (Nat.zero_div _) = e := Finsupp.ext fun p ↦
      Nat.mul_div_cancel' (if hp : p ∈ e.support then hdvd p hp else
        (Finsupp.notMem_support_iff.mp hp).symm ▸ dvd_zero _)
    conv_lhs => rw [← hm]
    rw [MvPowerSeries.coeff_expand_smul, hg]
  · rw [ite_eq_right hdvd, Finset.sum_empty]; push Not at hdvd
    rcases hdvd with ⟨_, _, hp⟩
    exact MvPowerSeries.coeff_expand_of_not_dvd _ r.ne_zero g.1 hp

private theorem pow_two_dvd_iff_le_factorization {n k : ℕ} (hn : 0 < n) :
    2 ^ k ∣ n ↔ k ≤ n.factorization 2 :=
  Nat.prime_two.pow_dvd_iff_le_factorization hn.ne'

private theorem sum_range_two_pow_add_one (x : ℕ) :
    (∑ z ∈ Finset.range x, 2 ^ z) + 1 = 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih => rw [Finset.sum_range_succ, pow_succ']; omega

private theorem neg_one_pow_dyadic_mul_sub_one (R : Type*) [CommRing R]
    {m y : ℕ} (hy : ¬ 2 ∣ y) :
    (-1 : R) ^ (2 ^ m * y - 1) = if m = 0 then 1 else -1 := by
  have hypos : 0 < y := Nat.pos_of_ne_zero fun h ↦ hy (h ▸ dvd_zero 2)
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ite_eq_left rfl, pow_zero, one_mul]
    have hmod : y % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hy (Nat.dvd_of_mod_eq_zero h)
    have heven : Even (y - 1) := ⟨(y - 1) / 2, by omega⟩
    exact heven.neg_one_pow
  · rw [ite_eq_right hm]
    have hm1 : 2 ∣ 2 ^ m := dvd_pow_self 2 hm
    have h2 : 2 ∣ 2 ^ m * y := dvd_mul_of_dvd_left hm1 y
    have hpos : 0 < 2 ^ m * y := Nat.mul_pos (Nat.two_pow_pos m) hypos
    rcases h2 with ⟨t, ht⟩
    have hodd : Odd (2 ^ m * y - 1) := ⟨t - 1, by omega⟩
    exact hodd.neg_one_pow

private theorem sum_range_dyadic_alternating (R : Type*) [CommRing R]
    (x : ℕ) {y : ℕ} (hy : ¬ 2 ∣ y) :
    (∑ z ∈ Finset.range (x + 1), (-1 : R) ^ (2 ^ (x - z) * y - 1) * (2 ^ z : R)) = 1 := by
  rw [Finset.sum_range_succ, Nat.sub_self, neg_one_pow_dyadic_mul_sub_one R hy,
    ite_eq_left rfl, one_mul]
  have hlt : ∑ z ∈ Finset.range x, (-1 : R) ^ (2 ^ (x - z) * y - 1) * (2 ^ z : R) =
      - ∑ z ∈ Finset.range x, (2 ^ z : R) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzx : x - z ≠ 0 := by have := Finset.mem_range.mp hz; omega
    rw [neg_one_pow_dyadic_mul_sub_one R hy, ite_eq_right hzx, neg_one_mul]
  rw [hlt]
  have hsum : ((∑ z ∈ Finset.range x, 2 ^ z : ℕ) : R) + 1 = ((2 ^ x : ℕ) : R) := by
    rw [← Nat.cast_one, ← Nat.cast_add, sum_range_two_pow_add_one]
  push_cast at hsum
  rw [← hsum]
  ring

/-! ### Private Layer Decomposition of `PCom*_dya(d)` via Adams Scaling -/

private theorem layerDivDvd {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1)) :
    2 ^ k.1 ∣ d :=
  (pow_two_dvd_iff_le_factorization hd).mpr (Nat.lt_succ_iff.mp k.2)

private theorem layerDegPos {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1)) :
    0 < d / 2 ^ k.1 :=
  Nat.div_pos (Nat.le_of_dvd hd (layerDivDvd hd k)) (Nat.two_pow_pos k.1)

private theorem layerMulEq {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1)) :
    (twoPowPNat k.1 : ℕ) * (d / 2 ^ k.1) = d :=
  Nat.mul_div_cancel' (layerDivDvd hd k)

private theorem pow_mul_sum_deg_eq_sum_size (c : ℕ) :
    ∀ (l : List PolyBlock), (∀ b ∈ l, (b.mult : ℕ) = c) →
      c * (l.map fun b ↦ (b.deg : ℕ)).sum = (l.map PolyBlock.size).sum
  | [], _ => by simp
  | b :: bs, h => by
    have hb := h b List.mem_cons_self
    have hbs := pow_mul_sum_deg_eq_sum_size c bs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, PolyBlock.size_def, hb]
    rw [Nat.mul_add, hbs]
    ring

private theorem sigma_composition_ext {ι : Type*} {m : ι → ℕ}
    {p₁ p₂ : Σ i : ι, Composition (m i)} (hi : p₁.1 = p₂.1)
    (hbl : p₁.2.blocks = p₂.2.blocks) : p₁ = p₂ := by
  rcases p₁ with ⟨i₁, α₁⟩; rcases p₂ with ⟨i₂, α₂⟩
  dsimp only at hi; subst hi; exact congrArg (Sigma.mk i₁) (Composition.ext hbl)

private def dyadicStarOfLayer {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (α : Composition (d / 2 ^ k.1)) : {δ : PolyComp d // δ.IsDyadicStar} :=
  ⟨((PolyComp.ofComposition α).adams (twoPowPNat k.1)).cast (layerMulEq hd k),
    (PolyComp.isDyadicStar_iff_exists_adams hd _).mpr
      ⟨twoPowPNat k.1, ⟨k.1, rfl⟩, d / 2 ^ k.1, layerMulEq hd k, α, rfl⟩⟩

private theorem dyadicStarOfLayer_blocks_length {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (α : Composition (d / 2 ^ k.1)) :
    (dyadicStarOfLayer hd k α).1.blocks.length = α.blocks.length := by
  simp [dyadicStarOfLayer, PolyComp.ofComposition_blocks]

private theorem dyadicStarOfLayer_blocks_getElem {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (α : Composition (d / 2 ^ k.1))
    {i : ℕ} (hi1 : i < (dyadicStarOfLayer hd k α).1.blocks.length) (hi2 : i < α.blocks.length) :
    (dyadicStarOfLayer hd k α).1.blocks[i]'hi1 =
      ⟨⟨α.blocks[i]'hi2, α.blocks_pos (List.getElem_mem hi2)⟩, twoPowPNat k.1⟩ := by
  simp [dyadicStarOfLayer, PolyComp.ofComposition_blocks]

private theorem dyadicStarOfLayer_length {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (α : Composition (d / 2 ^ k.1)) :
    (dyadicStarOfLayer hd k α).1.length = α.length := by
  simp [dyadicStarOfLayer]

private theorem dyadicStarOfLayer_lastSize {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (α : Composition (d / 2 ^ k.1)) :
    (dyadicStarOfLayer hd k α).1.lastSize =
      2 ^ k.1 * (PolyComp.ofComposition α).lastSize := by
  have hne0 : (PolyComp.ofComposition α).blocks ≠ [] :=
    (PolyComp.ofComposition α).blocks_nonempty_of_pos (layerDegPos hd k)
  have hne1 : (dyadicStarOfLayer hd k α).1.blocks ≠ [] := by
    simpa [dyadicStarOfLayer] using hne0
  rw [PolyComp.lastSize_eq_getLast _ hne1, PolyComp.lastSize_eq_getLast _ hne0]
  have hget : (dyadicStarOfLayer hd k α).1.blocks.getLast hne1 =
      ⟨((PolyComp.ofComposition α).blocks.getLast hne0).deg,
        twoPowPNat k.1 * ((PolyComp.ofComposition α).blocks.getLast hne0).mult⟩ := by
    simp only [dyadicStarOfLayer, PolyComp.cast_blocks, PolyComp.adams_blocks]
    exact List.getLast_map _
  rw [hget, polyBlock_size_eq, polyBlock_size_eq, PNat.mul_coe, twoPowPNat_coe]
  ring

private theorem evalComp_dyadicStarOfLayer (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (α : Composition (d / 2 ^ k.1)) :
    evalComp (EPlusGen R) (dyadicStarOfLayer hd k α).1 =
      adamsHom (twoPowPNat k.1) (evalComp (EPlusGen R) (PolyComp.ofComposition α)) := by
  rw [dyadicStarOfLayer, evalComp_cast, evalComp_adams]

private def layerOfDyadicStar {d : ℕ} (hd : 0 < d)
    (δ : {δ : PolyComp d // δ.IsDyadicStar}) :
    Σ k : Fin (d.factorization 2 + 1), Composition (d / 2 ^ k.1) :=
  have hne : δ.1.blocks ≠ [] := δ.2.1
  let b₀ := δ.1.blocks.head hne
  let k₀ := (b₀.mult : ℕ).factorization 2
  have hmult : ∀ b ∈ δ.1.blocks, (b.mult : ℕ) = 2 ^ k₀ := by
    rcases (PolyComp.isDyadicStar_iff_exists_pow.mp δ.2).2 with ⟨k, hk⟩
    have hb₀ : (b₀.mult : ℕ) = 2 ^ k := hk b₀ (List.head_mem hne)
    have hkeq : k₀ = k := by
      dsimp only [k₀]; rw [hb₀, Nat.factorization_pow_self Nat.prime_two]
    simpa [hkeq] using hk
  let m₀ : ℕ := (δ.1.blocks.map fun b : PolyBlock ↦ (b.deg : ℕ)).sum
  have hmul : 2 ^ k₀ * m₀ = d :=
    (pow_mul_sum_deg_eq_sum_size (2 ^ k₀) δ.1.blocks hmult).trans δ.1.sum_size
  have hklt : k₀ < d.factorization 2 + 1 :=
    Nat.lt_succ_of_le ((pow_two_dvd_iff_le_factorization hd).mp ⟨m₀, hmul.symm⟩)
  have hmeq : m₀ = d / 2 ^ k₀ :=
    Nat.eq_div_of_mul_eq_right (Nat.two_pow_pos k₀).ne' hmul
  ⟨⟨k₀, hklt⟩,
    { blocks := δ.1.blocks.map fun b : PolyBlock ↦ (b.deg : ℕ)
      blocks_pos := fun {a} ha ↦ by
        rw [List.mem_map] at ha; rcases ha with ⟨b, _, rfl⟩; exact b.deg.pos
      blocks_sum := by simpa [m₀] using hmeq }⟩

private def dyadicStarEquiv (d : ℕ) (hd : 0 < d) :
    (Σ k : Fin (d.factorization 2 + 1), Composition (d / 2 ^ k.1)) ≃
      {δ : PolyComp d // δ.IsDyadicStar} where
  toFun p := dyadicStarOfLayer hd p.1 p.2
  invFun δ := layerOfDyadicStar hd δ
  left_inv p := by
    rcases p with ⟨k, α⟩
    let δ := dyadicStarOfLayer hd k α
    have hne : δ.1.blocks ≠ [] := δ.1.blocks_nonempty_of_pos hd
    have hmult : ∀ b ∈ δ.1.blocks, (b.mult : ℕ) = 2 ^ k.1 := fun b hb ↦ by
      simp only [δ, dyadicStarOfLayer, PolyComp.cast_blocks, PolyComp.adams_blocks,
        List.mem_map] at hb
      rcases hb with ⟨b', hb', rfl⟩
      rw [PNat.mul_coe, PolyComp.ofComposition_isSquarefree α b' hb', PNat.one_coe, mul_one,
        twoPowPNat_coe]
    have hb0 : ((δ.1.blocks.head hne).mult : ℕ) = 2 ^ k.1 := hmult _ (List.head_mem hne)
    have hk_eq : (layerOfDyadicStar hd δ).1 = k := Fin.ext (by
      change ((δ.1.blocks.head hne).mult : ℕ).factorization 2 = k.1
      rw [hb0, Nat.factorization_pow_self Nat.prime_two])
    refine sigma_composition_ext hk_eq ?_
    change (δ.1.blocks.map fun b : PolyBlock ↦ (b.deg : ℕ)) = α.blocks
    refine List.ext_getElem (by
      rw [List.length_map, dyadicStarOfLayer_blocks_length]) fun i hi1 hi2 ↦ ?_
    have hi1' : i < δ.1.blocks.length := by simpa using hi1
    rw [List.getElem_map, dyadicStarOfLayer_blocks_getElem hd k α hi1' hi2]; rfl
  right_inv δ := by
    apply Subtype.ext; apply PolyComp.ext
    have hne : δ.1.blocks ≠ [] := δ.2.1
    let k₀ := ((δ.1.blocks.head hne).mult : ℕ).factorization 2
    have hmult : ∀ b ∈ δ.1.blocks, (b.mult : ℕ) = 2 ^ k₀ := by
      rcases (PolyComp.isDyadicStar_iff_exists_pow.mp δ.2).2 with ⟨k, hk⟩
      have hb0 : ((δ.1.blocks.head hne).mult : ℕ) = 2 ^ k := hk _ (List.head_mem hne)
      have hkeq : k₀ = k := by
        dsimp only [k₀]; rw [hb0, Nat.factorization_pow_self Nat.prime_two]
      simpa [hkeq] using hk
    have hlen : (dyadicStarOfLayer hd (layerOfDyadicStar hd δ).1
        (layerOfDyadicStar hd δ).2).1.blocks.length = δ.1.blocks.length :=
      (dyadicStarOfLayer_blocks_length hd _ _).trans (by simp [layerOfDyadicStar])
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hi2' : i < (layerOfDyadicStar hd δ).2.blocks.length := by
      simpa [layerOfDyadicStar] using hi2
    change (dyadicStarOfLayer hd (layerOfDyadicStar hd δ).1
      (layerOfDyadicStar hd δ).2).1.blocks[i]'hi1 = δ.1.blocks[i]'hi2
    rw [dyadicStarOfLayer_blocks_getElem hd _ _ hi1 hi2']
    apply PolyBlock.ext
    · apply PNat.eq; simp [layerOfDyadicStar]
    · apply PNat.eq; rw [twoPowPNat_coe]
      exact (hmult _ (List.getElem_mem hi2)).symm

/-! ### Private Scaling Tower of Marked Rectangular Bar Tableaux -/

private def mkMarkedRBT {d : ℕ} (B : Bar) (r : ℕ) (hr : 0 < r) (hsum : r * B.lenNat = d)
    (col : Fin B.lenNat) : MarkedRBT d :=
  let R : RBT d :=
    ⟨⟨List.replicate r B, List.pairwise_replicate.mpr (Or.inr le_rfl),
      by simpa [Bar.lenNat_apply] using hsum⟩,
      (WBT.isRect_iff _).mpr fun _ h₁ _ h₂ ↦
        (List.eq_of_mem_replicate h₁).trans (List.eq_of_mem_replicate h₂).symm⟩
  have hmb : R.markBound = B.lenNat := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [R, RBT.markBound_def, List.replicate_succ]
  ⟨R, ⟨col.1, by rw [hmb]; exact col.2⟩⟩

private theorem mkMarkedRBT_bars {d : ℕ} (B : Bar) (r : ℕ) (hr : 0 < r)
    (hsum : r * B.lenNat = d) (col : Fin B.lenNat) :
    (mkMarkedRBT B r hr hsum col).toRBT.toWBT.bars = List.replicate r B := rfl

private theorem mkMarkedRBT_numRows {d : ℕ} (B : Bar) (r : ℕ) (hr : 0 < r)
    (hsum : r * B.lenNat = d) (col : Fin B.lenNat) :
    (mkMarkedRBT B r hr hsum col).numRows = r := by
  simp [MarkedRBT.numRows_apply, mkMarkedRBT]

private theorem mkMarkedRBT_monom {d : ℕ} (B : Bar) (r : ℕ) (hr : 0 < r)
    (hsum : r * B.lenNat = d) (col : Fin B.lenNat) :
    (mkMarkedRBT B r hr hsum col).monom = r • B.monom := by
  rw [MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]
  simp [mkMarkedRBT]

private def rbtHeadBar {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) : Bar :=
  M.toRBT.toWBT.bars.head (M.toRBT.toWBT.bars_nonempty_of_pos hd)

private theorem rbt_bars_eq_replicate {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) :
    M.toRBT.toWBT.bars = List.replicate M.numRows (rbtHeadBar hd M) :=
  List.eq_replicate_iff.mpr ⟨M.numRows_apply.symm, fun x hx ↦
    (WBT.isRect_iff _).mp M.toRBT.isRect x hx _
      (List.head_mem (M.toRBT.toWBT.bars_nonempty_of_pos hd))⟩

private theorem rbt_numRows_pos {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) : 0 < M.numRows := by
  rw [MarkedRBT.numRows_apply]
  exact List.length_pos_iff_ne_nil.mpr (M.toRBT.toWBT.bars_nonempty_of_pos hd)

private theorem rbt_numRows_mul_len {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) :
    M.numRows * (rbtHeadBar hd M).lenNat = d := by
  have hs := M.toRBT.toWBT.sum_len
  rw [rbt_bars_eq_replicate hd M, List.map_replicate, List.sum_replicate, smul_eq_mul] at hs
  exact hs

private theorem rbt_mark_lt_headBar {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) :
    M.mark.1 < (rbtHeadBar hd M).lenNat := by
  have hbars := rbt_bars_eq_replicate hd M
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (rbt_numRows_pos hd M).ne'
  have hmb : M.toRBT.markBound = (rbtHeadBar hd M).lenNat := by
    rw [RBT.markBound_def, hbars, hm, List.replicate_succ]
  exact hmb ▸ M.mark.2

private theorem rbt_monom_eq_smul {d : ℕ} (hd : 0 < d) (M : MarkedRBT d) :
    M.monom = M.numRows • (rbtHeadBar hd M).monom := by
  rw [MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def, rbt_bars_eq_replicate hd M]
  simp

private def scaleMarkedRBT {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (M' : MarkedRBT (d / 2 ^ k.1)) : MarkedRBT d :=
  let hkpos := layerDegPos hd k
  let B := rbtHeadBar hkpos M'
  have hsum : (2 ^ k.1 * M'.numRows) * B.lenNat = d := by
    rw [mul_assoc, rbt_numRows_mul_len hkpos M']
    exact Nat.mul_div_cancel' (layerDivDvd hd k)
  mkMarkedRBT B (2 ^ k.1 * M'.numRows)
    (Nat.mul_pos (Nat.two_pow_pos k.1) (rbt_numRows_pos hkpos M')) hsum
    ⟨M'.mark.1, rbt_mark_lt_headBar hkpos M'⟩

private theorem scaleMarkedRBT_monom {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (M' : MarkedRBT (d / 2 ^ k.1)) :
    (scaleMarkedRBT hd k M').monom = 2 ^ k.1 • M'.monom := by
  rw [scaleMarkedRBT, mkMarkedRBT_monom, rbt_monom_eq_smul (layerDegPos hd k) M', mul_smul]

private def unscaleMarkedRBT {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (M : MarkedRBT d) (hkr : 2 ^ k.1 ∣ M.numRows) : MarkedRBT (d / 2 ^ k.1) :=
  let B := rbtHeadBar hd M
  have hrpos : 0 < M.numRows / 2 ^ k.1 :=
    Nat.div_pos (Nat.le_of_dvd (rbt_numRows_pos hd M) hkr) (Nat.two_pow_pos k.1)
  have hsum : (M.numRows / 2 ^ k.1) * B.lenNat = d / 2 ^ k.1 :=
    Nat.mul_left_cancel (Nat.two_pow_pos k.1) (by
      rw [← mul_assoc, Nat.mul_div_cancel' hkr, rbt_numRows_mul_len hd M,
        Nat.mul_div_cancel' (layerDivDvd hd k)])
  mkMarkedRBT B (M.numRows / 2 ^ k.1) hrpos hsum ⟨M.mark.1, rbt_mark_lt_headBar hd M⟩

private theorem unscaleMarkedRBT_numRows {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (M : MarkedRBT d) (hkr : 2 ^ k.1 ∣ M.numRows) :
    (unscaleMarkedRBT hd k M hkr).numRows = M.numRows / 2 ^ k.1 := by
  rw [unscaleMarkedRBT, mkMarkedRBT_numRows]

private theorem scaleMarkedRBT_unscale {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (M : MarkedRBT d) (hkr : 2 ^ k.1 ∣ M.numRows) :
    scaleMarkedRBT hd k (unscaleMarkedRBT hd k M hkr) = M := by
  have hkpos := layerDegPos hd k
  apply markedRBT_ext
  · rw [scaleMarkedRBT, mkMarkedRBT_bars, unscaleMarkedRBT_numRows, Nat.mul_div_cancel' hkr]
    have hhead : rbtHeadBar hkpos (unscaleMarkedRBT hd k M hkr) = rbtHeadBar hd M := by
      have hne := (unscaleMarkedRBT hd k M hkr).toRBT.toWBT.bars_nonempty_of_pos hkpos
      have hmem : rbtHeadBar hkpos (unscaleMarkedRBT hd k M hkr) ∈
          (unscaleMarkedRBT hd k M hkr).toRBT.toWBT.bars := List.head_mem hne
      change _ ∈ List.replicate (M.numRows / 2 ^ k.1) (rbtHeadBar hd M) at hmem
      exact List.eq_of_mem_replicate hmem
    rw [hhead, ← rbt_bars_eq_replicate hd M]
  · rfl

private theorem scaleMarkedRBT_eq_iff {d : ℕ} (hd : 0 < d) (k : Fin (d.factorization 2 + 1))
    (M' : MarkedRBT (d / 2 ^ k.1)) (M : MarkedRBT d) :
    scaleMarkedRBT hd k M' = M ↔ ∃ hkr : 2 ^ k.1 ∣ M.numRows, M' = unscaleMarkedRBT hd k M hkr := by
  constructor
  · intro heq
    have hbars : (scaleMarkedRBT hd k M').toRBT.toWBT.bars = M.toRBT.toWBT.bars :=
      congrArg (fun X : MarkedRBT d ↦ X.toRBT.toWBT.bars) heq
    rw [scaleMarkedRBT, mkMarkedRBT_bars, rbt_bars_eq_replicate hd M] at hbars
    have hlen : 2 ^ k.1 * M'.numRows = M.numRows := by
      simpa using congrArg List.length hbars
    have hkr : 2 ^ k.1 ∣ M.numRows := ⟨M'.numRows, hlen.symm⟩
    refine ⟨hkr, ?_⟩
    have hdiv : M'.numRows = M.numRows / 2 ^ k.1 :=
      Nat.eq_div_of_mul_eq_right (Nat.two_pow_pos k.1).ne' hlen
    have hB : rbtHeadBar (layerDegPos hd k) M' = rbtHeadBar hd M := by
      have hpos : 2 ^ k.1 * M'.numRows ≠ 0 := hlen ▸ (rbt_numRows_pos hd M).ne'
      have hmem : rbtHeadBar (layerDegPos hd k) M' ∈
          List.replicate M.numRows (rbtHeadBar hd M) := by
        rw [← hbars]; exact List.mem_replicate.mpr ⟨hpos, rfl⟩
      exact List.eq_of_mem_replicate hmem
    apply markedRBT_ext
    · rw [unscaleMarkedRBT, mkMarkedRBT_bars, ← hdiv, ← hB,
        ← rbt_bars_eq_replicate (layerDegPos hd k) M']
    · exact congrArg (fun X : MarkedRBT d ↦ X.mark.1) heq
  · rintro ⟨hkr, rfl⟩
    exact scaleMarkedRBT_unscale hd k M hkr

/-! ### Private Coefficient Transformation and Involution Reduction -/

private noncomputable def layerSbtFib {d : ℕ} (k : Fin (d.factorization 2 + 1)) (e : MonoExp) :
    Finset ((α : Composition (d / 2 ^ k.1)) × MarkedPSBT (PolyComp.ofComposition α)) :=
  (Finset.univ : Finset (Composition (d / 2 ^ k.1))).sigma fun α ↦
    scaleFiber (twoPowPNat k.1) (markedPsbtFiber (PolyComp.ofComposition α)) e

private theorem mem_layerSbtFib_iff {d : ℕ} (k : Fin (d.factorization 2 + 1))
    (x : (α : Composition (d / 2 ^ k.1)) × MarkedPSBT (PolyComp.ofComposition α)) (e : MonoExp) :
    x ∈ layerSbtFib k e ↔ 2 ^ k.1 • x.2.monom = e := by
  simp only [layerSbtFib, Finset.mem_sigma, Finset.mem_univ, true_and]
  exact mem_scaleFiber_iff (twoPowPNat k.1) (markedPsbtFiber (PolyComp.ofComposition x.1))
    (fun _ _ ↦ mem_markedPsbtFiber_iff) x.2 e

private theorem coeff_dyadicStar_sum_eq_layer_sum (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d)
    (e : MonoExp) :
    (∑ δ : {δ : PolyComp d // δ.IsDyadicStar},
        ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) •
          evalComp (EPlusGen R) δ.1).1.coeff e =
      ∑ k : Fin (d.factorization 2 + 1),
        ∑ x ∈ layerSbtFib k e, (-1 : R) ^ (x.1.length - 1) * (2 ^ k.1 : R) := by
  have hrew : (∑ δ : {δ : PolyComp d // δ.IsDyadicStar},
        ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (EPlusGen R) δ.1) =
      ∑ p : (Σ k : Fin (d.factorization 2 + 1), Composition (d / 2 ^ k.1)),
        ((-1 : R) ^ (p.2.length - 1) * (2 ^ p.1.1 : R)) •
          adamsHom (twoPowPNat p.1.1)
            (((PolyComp.ofComposition p.2).lastSize : R) •
              evalComp (EPlusGen R) (PolyComp.ofComposition p.2)) := by
    refine (Fintype.sum_equiv (dyadicStarEquiv d hd) _ _ fun p ↦ ?_).symm
    dsimp only [dyadicStarEquiv, Equiv.coe_fn_mk]
    rw [dyadicStarOfLayer_length, dyadicStarOfLayer_lastSize, evalComp_dyadicStarOfLayer]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    conv_lhs => rw [map_smul, ← mul_smul]
  rw [hrew, Fintype.sum_sigma, ← Subalgebra.val_apply (PSym R), map_sum, map_sum]
  simp_rw [map_sum, Subalgebra.val_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Composition (d / 2 ^ k.1)) :
      ((((-1 : R) ^ (α.length - 1) * (2 ^ k.1 : R)) •
        adamsHom (twoPowPNat k.1) (((PolyComp.ofComposition α).lastSize : R) •
          evalComp (EPlusGen R) (PolyComp.ofComposition α))).1).coeff e =
        ∑ _T ∈ scaleFiber (twoPowPNat k.1) (markedPsbtFiber (PolyComp.ofComposition α)) e,
          (-1 : R) ^ (α.length - 1) * (2 ^ k.1 : R) := by
    rw [SetLike.val_smul, MvPowerSeries.coeff_smul,
      coeff_adamsHom_eq_sum_scaleFiber (twoPowPNat k.1)
        (markedPsbtFiber (PolyComp.ofComposition α)) (fun T ↦ (T.wtStar : R))
        (coeff_lastSize_evalComp_EPlusGen_eq_sum_markedPsbtFiber (PolyComp.ofComposition α)) e,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [sqf_markedPsbt_wtStar_eq_one α T, Nat.cast_one, mul_one]
  simp_rw [hterm]
  rw [layerSbtFib, Finset.sum_sigma]

private theorem layer_sbt_sum_eq_rbt_sum (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d)
    (k : Fin (d.factorization 2 + 1)) (e : MonoExp) :
    ∑ x ∈ layerSbtFib k e, (-1 : R) ^ (x.1.length - 1) * (2 ^ k.1 : R) =
      ∑ M' ∈ scaleFiber (twoPowPNat k.1) (markedRbtFiber (d / 2 ^ k.1)) e,
        (-1 : R) ^ (M'.numRows - 1) * (2 ^ k.1 : R) := by
  classical
  let m := d / 2 ^ k.1
  let hm : 0 < m := layerDegPos hd k
  let σ := markedCompSbtInv m hm
  have hinv := sum_involution_fix (layerSbtFib k e)
    (fun x ↦ (-1 : R) ^ (x.1.length - 1) * (2 ^ k.1 : R)) σ
    (fun x hx ↦ (mem_layerSbtFib_iff k _ e).mpr (by
      dsimp only [σ]; rw [markedCompSbtInv_monom m hm x]
      exact (mem_layerSbtFib_iff k x e).mp hx))
    (fun x _ ↦ markedCompSbtInv_involutive m hm x)
    (fun x _ hne ↦ by
      rw [markedCompSbtInv_neg_pow_length_sub_one R m hm hne, neg_mul])
  rw [hinv]
  let φ := markedCompSbtInvFixedEquiv m hm
  refine Finset.sum_bij (fun x hx ↦ φ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_scaleFiber_iff (twoPowPNat k.1) (markedRbtFiber m) (fun _ _ ↦ mem_markedRbtFiber_iff),
      twoPowPNat_coe, markedCompSbtInv_fixed_equiv_monom]
    exact (mem_layerSbtFib_iff k x e).mp (Finset.mem_filter.mp hx).1
  · intro _ _ _ _ heq
    exact congrArg Subtype.val (φ.injective heq)
  · intro M' hM'
    refine ⟨(φ.symm M').1, Finset.mem_filter.mpr ⟨(mem_layerSbtFib_iff k _ e).mpr ?_,
      (φ.symm M').2⟩, φ.apply_symm_apply M'⟩
    rw [markedCompSbtInv_fixed_equiv_symm_monom]
    exact (mem_scaleFiber_iff (twoPowPNat k.1) (markedRbtFiber m)
      (fun _ _ ↦ mem_markedRbtFiber_iff) M' e).mp hM'
  · intro x hx
    rw [markedCompSbtInv_fixed_equiv_length_eq_numRows m hm ⟨x, (Finset.mem_filter.mp hx).2⟩]

private theorem rbt_tower_sum_eq_PGen (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d) (e : MonoExp) :
    (∑ k : Fin (d.factorization 2 + 1),
        ∑ M' ∈ scaleFiber (twoPowPNat k.1) (markedRbtFiber (d / 2 ^ k.1)) e,
          (-1 : R) ^ (M'.numRows - 1) * (2 ^ k.1 : R)) = (PGen R d).1.coeff e := by
  classical
  let sTotal : Finset (Σ k : Fin (d.factorization 2 + 1), MarkedRBT (d / 2 ^ k.1)) :=
    (Finset.univ : Finset (Fin (d.factorization 2 + 1))).sigma fun k ↦
      scaleFiber (twoPowPNat k.1) (markedRbtFiber (d / 2 ^ k.1)) e
  let proj : (Σ k : Fin (d.factorization 2 + 1), MarkedRBT (d / 2 ^ k.1)) → MarkedRBT d :=
    fun p ↦ scaleMarkedRBT hd p.1 p.2
  have hmem : ∀ p ∈ sTotal, proj p ∈ markedRbtFiber d e := fun p hp ↦ by
    rw [mem_markedRbtFiber_iff]; dsimp only [proj]; rw [scaleMarkedRBT_monom]
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    exact (mem_scaleFiber_iff (twoPowPNat p.1.1) (markedRbtFiber (d / 2 ^ p.1.1))
      (fun _ _ ↦ mem_markedRbtFiber_iff) p.2 e).mp hp2
  rw [Finset.sum_sigma', ← Finset.sum_fiberwise_of_maps_to hmem
    (fun p ↦ (-1 : R) ^ (p.2.numRows - 1) * (2 ^ p.1.1 : R)), coeff_PGen_eq_sum_markedRbtFiber]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  let r := M.numRows
  let x := r.factorization 2
  let y := ordCompl[2] r
  have hrpos : 0 < r := rbt_numRows_pos hd M
  have hyodd : ¬ 2 ∣ y := Nat.not_dvd_ordCompl Nat.prime_two hrpos.ne'
  have hxy : 2 ^ x * y = r := by
    simpa [x, y] using Nat.ordProj_mul_ordCompl_eq_self r 2
  have hxdvd : 2 ^ x ∣ d := dvd_trans ⟨y, hxy.symm⟩ ⟨(rbtHeadBar hd M).lenNat,
    (rbt_numRows_mul_len hd M).symm⟩
  have hxle : x ≤ d.factorization 2 := (pow_two_dvd_iff_le_factorization hd).mp hxdvd
  have hfib : (∑ p ∈ sTotal with proj p = M,
      (-1 : R) ^ (p.2.numRows - 1) * (2 ^ p.1.1 : R)) =
      ∑ z ∈ Finset.range (x + 1), (-1 : R) ^ (2 ^ (x - z) * y - 1) * (2 ^ z : R) := by
    refine (Finset.sum_bij (s := Finset.range (x + 1))
      (fun z hz ↦
        let kz : Fin (d.factorization 2 + 1) := ⟨z, by
          have := Finset.mem_range.mp hz; exact Nat.lt_succ_of_le (le_trans (by omega) hxle)⟩
        let hzr : 2 ^ z ∣ M.numRows :=
          dvd_trans (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)))
            ⟨y, hxy.symm⟩
        ⟨kz, unscaleMarkedRBT hd kz M hzr⟩) ?_ ?_ ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_filter, sTotal, Finset.mem_sigma, Finset.mem_univ, true_and, proj]
      let kz : Fin (d.factorization 2 + 1) := ⟨z, by
        have := Finset.mem_range.mp hz; exact Nat.lt_succ_of_le (le_trans (by omega) hxle)⟩
      let hzr : 2 ^ z ∣ M.numRows :=
        dvd_trans (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)))
          ⟨y, hxy.symm⟩
      have hpr := scaleMarkedRBT_unscale hd kz M hzr
      have hmon := scaleMarkedRBT_monom hd kz (unscaleMarkedRBT hd kz M hzr)
      dsimp only [kz] at hmon
      refine ⟨?_, hpr⟩
      rw [mem_scaleFiber_iff (twoPowPNat z) (markedRbtFiber (d / 2 ^ z))
        (fun _ _ ↦ mem_markedRbtFiber_iff), twoPowPNat_coe, ← hmon, hpr]
      exact mem_markedRbtFiber_iff.mp hM
    · intro z₁ _ z₂ _ heq
      exact congrArg (fun p : Σ k : Fin (d.factorization 2 + 1), MarkedRBT (d / 2 ^ k.1) ↦ p.1.1)
        heq
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hkr, hM'⟩ := (scaleMarkedRBT_eq_iff hd p.1 p.2 M).mp hp.2
      have hp1 : p.1.1 ≤ x := (pow_two_dvd_iff_le_factorization hrpos).mp hkr
      refine ⟨p.1.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hp1), ?_⟩
      exact Sigma.ext (Fin.ext rfl) (heq_of_eq hM'.symm)
    · intro z hz
      have hzx : z ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
      have hnum : M.numRows / 2 ^ z = 2 ^ (x - z) * y := by
        have hpow : 2 ^ x = 2 ^ z * 2 ^ (x - z) := by
          rw [← pow_add, Nat.add_sub_of_le hzx]
        change r / 2 ^ z = _
        rw [← hxy, hpow, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos z)]
      rw [unscaleMarkedRBT_numRows, hnum]
  rw [hfib, sum_range_dyadic_alternating R x hyodd]

/-! ### Section 5.3 (`prop:PinE+`) and Erratum #2 (`d = 0`) -/

/-- **Proposition (`prop:PinE+`)**: for every `d > 0` and commutative ring `R`,
`P_d = ∑_{δ ∈ PCom*_dya(d)} (-1)^{ℓ(δ) - 1} L(δ) E^+_δ`. -/
theorem PGen_eq_sum_dyadicStar_lastSize_EPlusGen (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d) :
    PGen R d = ∑ δ : {δ : PolyComp d // δ.IsDyadicStar},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (EPlusGen R) δ.1 := by
  symm; apply PSym.ext; intro e
  rw [coeff_dyadicStar_sum_eq_layer_sum R d hd e]
  simp_rw [layer_sbt_sum_eq_rbt_sum R hd]
  exact rbt_tower_sum_eq_PGen R d hd e

/-- Adams-scaled block form of `prop:PinE+` (used in `thm:PinE+`): for any block `b = d^r`
(`d = b.deg > 0`), `P_{d^r} = ∑_{δ ∈ PCom*_dya(d)} (-1)^{ℓ(δ) - 1} L(δ) E^+_{δ^r}`. -/
theorem evalBlock_PGen_eq_sum_dyadicStar_lastSize_EPlusGen (R : Type*) [CommRing R]
    (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsDyadicStar},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) •
        evalComp (EPlusGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, PGen_eq_sum_dyadicStar_lastSize_EPlusGen R (b.deg : ℕ) b.deg.pos, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- At `d = 0`, the singular dyadic `E^+`-expansion sum vanishes because
`{δ : PolyComp 0 // δ.IsDyadicStar}` is empty. -/
theorem sum_dyadicStar_lastSize_EPlusGen_zero (R : Type*) [CommRing R] :
    (∑ δ : {δ : PolyComp 0 // δ.IsDyadicStar},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (EPlusGen R) δ.1) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hδ : δ.1 = PolyComp.empty := Subsingleton.elim _ _
  exact absurd (hδ ▸ PolyComp.empty_blocks) δ.2.1

/-- Erratum #2: Proposition `prop:PinE+` fails at `d = 0` over any nontrivial commutative ring
`R` (`P_0 = 1`, whereas the right-hand sum over `PCom*_dya(0)` is empty and equals `0`). -/
theorem PGen_zero_ne_sum_dyadicStar_EPlusGen (R : Type*) [CommRing R] [Nontrivial R] :
    PGen R 0 ≠ ∑ δ : {δ : PolyComp 0 // δ.IsDyadicStar},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (EPlusGen R) δ.1 := by
  rw [PGen_zero, sum_dyadicStar_lastSize_EPlusGen_zero]
  intro h; have hc := congrArg (fun f : PSym R ↦ f.1.coeff 0) h; simp at hc

end Papers.arxiv_2510_12723
