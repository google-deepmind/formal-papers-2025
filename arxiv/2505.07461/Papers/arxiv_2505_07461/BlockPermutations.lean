/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.PontryaginDensity

/-!
# Binary Block Words, Cyclic Orbits, and Pontryagin Orbit-Sum Expansion

Formalizes binary block words (`BlockWord n`), permutation sets `P^{\{\bar{a}, n-a\}}`, cyclic
equivalence `\stackrel{\text{cyc}}{\sim}`, minimum-decimal canonical representatives, explicit
orbit examples in `D = 8` and `D = 12`, Table 1 orbit-cardinality multisets (`2 ≤ n ≤ 8`), and the
differential-form evaluation, permutation-set sum, and orbit-sum expansion of `\mathcal{P}_{2n}`.

## Main declarations

* `Papers.arxiv_2505_07461.BlockWord`, `Papers.arxiv_2505_07461.codeSet`,
  `Papers.arxiv_2505_07461.permSet`: binary block words (`false` = `dω`, `true` = `ω^2`),
  `E_n`, and `P^{\{\bar{a}, n-a\}}` of cardinality `\binom{n}{a}`.
* `Papers.arxiv_2505_07461.BlockCycEquiv`, `Papers.arxiv_2505_07461.cycOrbit`,
  `Papers.arxiv_2505_07461.canonBlockWord`, `Papers.arxiv_2505_07461.distinctPermSet`:
  cyclic equivalence, cyclic orbits, canonical representatives, and
  `S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}`.
* `Papers.arxiv_2505_07461.example_D8_a2`, `Papers.arxiv_2505_07461.example_D12_orbitCards`,
  and `Papers.arxiv_2505_07461.table1_D4` through `Papers.arxiv_2505_07461.table1_D16`:
  explicit `D = 8` and `D = 12` orbit checks and sector orbit-cardinality multisets (`2 ≤ n ≤ 8`).
* `Papers.arxiv_2505_07461.evalBlockWord`,
  `Papers.arxiv_2505_07461.pontryaginDensity_eq_sum_permSet`,
  `Papers.arxiv_2505_07461.pontryaginDensity_eq_orbitSum`:
  differential-form evaluation, cyclic invariance, permutation-set sum, and orbit-sum expansion of
  `\mathcal{P}_{2n}`.

## Source correspondence

* Section 2: binary block expansion of `R^n`,
  permutation sets, cyclic equivalence, distinct representatives, `D = 8, a = 2` example, and
  permutation-set / orbit-sum decompositions of `\mathcal{P}_{2n}`.
* Section 3 (`\label{eq:P2n_exp2}`, lines 390–396, line 434): `D = 12`
  cyclic-period examples (`3` and `6`), Table 1 orbit-cardinality multisets for `4 ≤ D ≤ 16`, and
  sector/row binomial sum identities.
* Appendix B (`\label{eq:code_E}`, Steps 1 and 3): binary encoding `E_n` (`0` = `dω`, `1` = `ω^2`)
  and minimum-decimal canonical orbit representatives.

## Formalization Notes

None.
-/

public section

open TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2505_07461

/-! ### 1. Binary Block Words, `E_n`, and Permutation Sets `P^{\{\bar{a}, n-a\}}` -/

/-- Binary block word of length `n`, encoding `false` (`0`) as `dω` and `true` (`1`) as `ω^2`. -/
abbrev BlockWord (n : ℕ) := Fin n → Bool

/-- Full set `E_n` of all `2^n` binary block words of length `n`. -/
def codeSet (n : ℕ) : Finset (BlockWord n) := Finset.univ

/-- Every binary block word of length `n` belongs to `codeSet n`. -/
@[simp] theorem mem_codeSet {n : ℕ} (w : BlockWord n) : w ∈ codeSet n := Finset.mem_univ w

/-- The full binary block set `E_n` has cardinality `2^n`. -/
theorem codeSet_card (n : ℕ) : (codeSet n).card = 2 ^ n := by simp [codeSet]

/-- Number of `dω` (`false`) blocks in `w : BlockWord n`. -/
def dwCount {n : ℕ} (w : BlockWord n) : ℕ := (Finset.univ.filter fun i : Fin n ↦ w i = false).card

/-- Definitional formula for `dwCount w`. -/
theorem dwCount_def {n : ℕ} (w : BlockWord n) :
    dwCount w = (Finset.univ.filter fun i : Fin n ↦ w i = false).card := by rfl

private def subsetToBlockWord {n : ℕ} (S : Finset (Fin n)) : BlockWord n := fun i ↦ decide (i ∉ S)

private theorem subsetToBlockWord_injective (n : ℕ) :
    Function.Injective (@subsetToBlockWord n) := by
  intro S₁ S₂ h; ext i; have hi := congrFun h i
  simp only [subsetToBlockWord, decide_eq_decide, not_iff_not] at hi; exact hi

/-- Permutation set `P^{\{\bar{a}, n-a\}}` of binary block words of length `n` containing `a`
copies of `dω` (`false`) and `n - a` copies of `ω^2` (`true`). -/
def permSet (n a : ℕ) : Finset (BlockWord n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).map
    ⟨subsetToBlockWord, subsetToBlockWord_injective n⟩

/-- The permutation set `P^{\{\bar{a}, n-a\}}` has cardinality `\binom{n}{a}`. -/
theorem permSet_card (n a : ℕ) : (permSet n a).card = Nat.choose n a := by simp [permSet]

/-- A block word belongs to `permSet n a` if and only if it contains exactly `a` `false` blocks. -/
@[simp] theorem mem_permSet_iff {n a : ℕ} {w : BlockWord n} : w ∈ permSet n a ↔ dwCount w = a := by
  simp only [permSet, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, fun hdw ↦ ⟨Finset.univ.filter fun i : Fin n ↦ w i = false, hdw,
    by ext i; simp [subsetToBlockWord]⟩⟩
  rintro ⟨S, hcard, rfl⟩; rw [dwCount, ← hcard]; congr 1; ext i; simp [subsetToBlockWord]

/-- Permutation sets `permSet n a` and `permSet n b` with `a ≠ b` are disjoint. -/
theorem permSet_disjoint {n a b : ℕ} (hab : a ≠ b) : Disjoint (permSet n a) (permSet n b) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦
    hab ((mem_permSet_iff.mp ha).symm.trans (mem_permSet_iff.mp hb))

/-- The disjoint union `\bigcup_{a=0}^n P^{\{\bar{a}, n-a\}}` equals `E_n`. -/
theorem biUnion_permSet_eq_codeSet (n : ℕ) :
    (Finset.range (n + 1)).biUnion (permSet n) = codeSet n := by
  ext w; simp only [codeSet, Finset.mem_univ, iff_true, Finset.mem_biUnion, Finset.mem_range,
    mem_permSet_iff]
  exact ⟨dwCount w, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp)), rfl⟩

/-! ### 2. Cyclic Equivalence, Orbits, Canonical Representatives, and `S_{\mathrm{dist}}` -/

/-- Cyclic left shift of `w : BlockWord n` by `k` positions. -/
def shiftBlockWord {n : ℕ} (k : ℕ) (w : BlockWord n) : BlockWord n :=
  fun i ↦ w ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

/-- Pointwise evaluation of `shiftBlockWord k w` at index `i : Fin n`. -/
theorem shiftBlockWord_apply {n : ℕ} (k : ℕ) (w : BlockWord n) (i : Fin n) :
    shiftBlockWord k w i = w ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := by rfl

/-- Shifting a block word by `0` positions acts as the identity. -/
@[simp] theorem shiftBlockWord_zero {n : ℕ} (w : BlockWord n) : shiftBlockWord 0 w = w := by
  ext i; simp [shiftBlockWord, Nat.mod_eq_of_lt i.2]

/-- Composition law for cyclic shifts of a block word. -/
theorem shiftBlockWord_shiftBlockWord {n : ℕ} (k₁ k₂ : ℕ) (w : BlockWord n) :
    shiftBlockWord k₂ (shiftBlockWord k₁ w) = shiftBlockWord (k₁ + k₂) w := by
  ext i; simp only [shiftBlockWord, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm k₂ k₁]

/-- Cyclic shift of a block word of length `n` depends only on `k % n`. -/
theorem shiftBlockWord_mod {n : ℕ} (k : ℕ) (w : BlockWord n) :
    shiftBlockWord (k % n) w = shiftBlockWord k w := by
  ext i; simp [shiftBlockWord, Nat.add_mod_mod]

private theorem shiftFin_mod_cancel (m k : ℕ) (i : Fin (m + 1)) :
    (i.1 + k + (m + 1 - k % (m + 1))) % (m + 1) = i.1 := by
  have hlt : k % (m + 1) < m + 1 := Nat.mod_lt k (by omega)
  have hdiv : (m + 1) * (k / (m + 1)) + k % (m + 1) = k := Nat.div_add_mod k (m + 1)
  have hmul : (k / (m + 1) + 1) * (m + 1) = (m + 1) * (k / (m + 1)) + (m + 1) := by
    rw [Nat.succ_mul, Nat.mul_comm]
  rw [show i.1 + k + (m + 1 - k % (m + 1)) = i.1 + (k / (m + 1) + 1) * (m + 1) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private def shiftFinEquiv (m k : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun i := ⟨(i.1 + k) % (m + 1), Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.1 + (m + 1 - k % (m + 1))) % (m + 1), Nat.mod_lt _ (by omega)⟩
  left_inv i := by ext; simp only [Nat.mod_add_mod]; exact shiftFin_mod_cancel m k i
  right_inv j := by
    ext; simp only [Nat.mod_add_mod]
    rw [show j.1 + (m + 1 - k % (m + 1)) + k = j.1 + k + (m + 1 - k % (m + 1)) by omega]
    exact shiftFin_mod_cancel m k j

/-- Cyclic block equivalence `\stackrel{\text{cyc}}{\sim}` relating two binary block words that
differ by a cyclic shift of their `2`-form blocks. -/
def BlockCycEquiv {n : ℕ} (w₁ w₂ : BlockWord n) : Prop :=
  ∃ k : Fin (n + 1), shiftBlockWord k.1 w₁ = w₂

/-- Definitional characterization of `BlockCycEquiv`. -/
theorem blockCycEquiv_def {n : ℕ} (w₁ w₂ : BlockWord n) :
    BlockCycEquiv w₁ w₂ ↔ ∃ k : Fin (n + 1), shiftBlockWord k.1 w₁ = w₂ := by rfl

/-- Characterization of `BlockCycEquiv` via arbitrary natural shift indices. -/
theorem blockCycEquiv_iff_exists_nat {n : ℕ} (w₁ w₂ : BlockWord n) :
    BlockCycEquiv w₁ w₂ ↔ ∃ k : ℕ, shiftBlockWord k w₁ = w₂ := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  cases n with
  | zero => exact ⟨⟨0, Nat.zero_lt_succ 0⟩, by ext i; exact i.elim0⟩
  | succ m =>
    exact ⟨⟨k % (m + 1), Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩,
      by rw [shiftBlockWord_mod, hk]⟩

/-- Reflexivity of cyclic equivalence on `BlockWord n`. -/
theorem blockCycEquiv_refl {n : ℕ} (w : BlockWord n) : BlockCycEquiv w w :=
  ⟨⟨0, Nat.zero_lt_succ n⟩, shiftBlockWord_zero w⟩

/-- Symmetry of cyclic equivalence on `BlockWord n`. -/
theorem blockCycEquiv_symm {n : ℕ} {w₁ w₂ : BlockWord n} (h : BlockCycEquiv w₁ w₂) :
    BlockCycEquiv w₂ w₁ := by
  rw [blockCycEquiv_iff_exists_nat] at h ⊢; rcases h with ⟨k, rfl⟩; cases n with
  | zero => exact ⟨0, by ext i; exact i.elim0⟩
  | succ m =>
    exact ⟨m + 1 - k % (m + 1), funext fun i ↦ congrArg w₁ ((shiftFinEquiv m k).right_inv i)⟩

/-- Transitivity of cyclic equivalence on `BlockWord n`. -/
theorem blockCycEquiv_trans {n : ℕ} {w₁ w₂ w₃ : BlockWord n}
    (h₁ : BlockCycEquiv w₁ w₂) (h₂ : BlockCycEquiv w₂ w₃) : BlockCycEquiv w₁ w₃ := by
  rw [blockCycEquiv_iff_exists_nat] at h₁ h₂ ⊢; rcases h₁ with ⟨k₁, rfl⟩; rcases h₂ with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, (shiftBlockWord_shiftBlockWord k₁ k₂ w₁).symm⟩

/-- Cyclic equivalence `\stackrel{\text{cyc}}{\sim}` is an equivalence relation on `BlockWord n`. -/
theorem blockCycEquiv_equivalence (n : ℕ) : Equivalence (@BlockCycEquiv n) where
  refl := blockCycEquiv_refl; symm := blockCycEquiv_symm; trans := blockCycEquiv_trans

/-- Cyclic equivalence class `[w]_{\mathrm{cyc}}` of a binary block word `w`. -/
def cycOrbit {n : ℕ} (w : BlockWord n) : Finset (BlockWord n) :=
  (Finset.range (n + 1)).image fun k ↦ shiftBlockWord k w

/-- Orbit cardinality `|[w]_{\mathrm{cyc}}|` of the cyclic equivalence class of `w`. -/
def cycOrbitCard {n : ℕ} (w : BlockWord n) : ℕ := (cycOrbit w).card

/-- Definitional formula for `cycOrbitCard w`. -/
theorem cycOrbitCard_def {n : ℕ} (w : BlockWord n) : cycOrbitCard w = (cycOrbit w).card := by rfl

/-- Membership in `cycOrbit w` holds if and only if `BlockCycEquiv w w'`. -/
@[simp] theorem mem_cycOrbit_iff {n : ℕ} {w w' : BlockWord n} :
    w' ∈ cycOrbit w ↔ BlockCycEquiv w w' := by
  simp only [cycOrbit, Finset.mem_image, Finset.mem_range, BlockCycEquiv]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, hk, h⟩⟩

/-- Cyclically equivalent block words have identical cyclic orbits. -/
theorem cycOrbit_eq_of_equiv {n : ℕ} {w₁ w₂ : BlockWord n} (h : BlockCycEquiv w₁ w₂) :
    cycOrbit w₁ = cycOrbit w₂ := by
  ext w; simp only [mem_cycOrbit_iff]
  exact ⟨blockCycEquiv_trans (blockCycEquiv_symm h), blockCycEquiv_trans h⟩

/-- Cyclic orbits of inequivalent block words are disjoint. -/
theorem cycOrbit_disjoint {n : ℕ} {w₁ w₂ : BlockWord n} (h : ¬ BlockCycEquiv w₁ w₂) :
    Disjoint (cycOrbit w₁) (cycOrbit w₂) :=
  Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    h (blockCycEquiv_trans (mem_cycOrbit_iff.mp hw₁) (blockCycEquiv_symm (mem_cycOrbit_iff.mp hw₂)))

/-- Cyclic shifts preserve the number of `dω` (`false`) blocks. -/
theorem dwCount_shiftBlockWord {n : ℕ} (k : ℕ) (w : BlockWord n) :
    dwCount (shiftBlockWord k w) = dwCount w := by
  cases n with
  | zero => exact congrArg dwCount (by ext i; exact i.elim0)
  | succ m =>
    let e := shiftFinEquiv m k
    exact Finset.card_bij (fun i _ ↦ e i)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        change w (e (e.symm j)) = false; rw [e.apply_symm_apply]; exact hj,
        e.apply_symm_apply j⟩)

/-- Permutation sets `permSet n a` are closed under cyclic equivalence. -/
theorem mem_permSet_of_equiv {n a : ℕ} {w₁ w₂ : BlockWord n}
    (h : BlockCycEquiv w₁ w₂) (hw₁ : w₁ ∈ permSet n a) : w₂ ∈ permSet n a := by
  rcases h with ⟨k, rfl⟩; rw [mem_permSet_iff] at hw₁ ⊢; rw [dwCount_shiftBlockWord, hw₁]

/-- Unsigned decimal integer value of an `n`-bit binary word (most-significant bit first). -/
def blockWordToNat {n : ℕ} (w : BlockWord n) : ℕ :=
  ∑ i : Fin n, if w i then 2 ^ (n - 1 - i.1) else 0

/-- Definitional formula for `blockWordToNat w`. -/
theorem blockWordToNat_def {n : ℕ} (w : BlockWord n) :
    blockWordToNat w = ∑ i : Fin n, if w i then 2 ^ (n - 1 - i.1) else 0 := by rfl

private theorem blockWordToNat_succ {n : ℕ} (w : BlockWord (n + 1)) :
    blockWordToNat w = (if w 0 then 2 ^ n else 0) + blockWordToNat (fun i : Fin n ↦ w i.succ) := by
  rw [blockWordToNat, Fin.sum_univ_succ, blockWordToNat]
  have hdeg : ∀ i : Fin n, n + 1 - 1 - i.succ.1 = n - 1 - i.1 := fun i ↦ by simp; omega
  simp_rw [hdeg]; simp

private theorem blockWordToNat_lt_two_pow : ∀ {n : ℕ} (w : BlockWord n), blockWordToNat w < 2 ^ n
  | 0, _ => by simp [blockWordToNat]
  | n + 1, w => by
    rw [blockWordToNat_succ, pow_succ']
    have h0 : (if w 0 then 2 ^ n else 0) ≤ 2 ^ n := by split_ifs <;> simp
    have ih := blockWordToNat_lt_two_pow (fun i : Fin n ↦ w i.succ); omega

/-- Binary-to-decimal evaluation `blockWordToNat` is injective on `BlockWord n`. -/
theorem blockWordToNat_injective : ∀ {n : ℕ}, Function.Injective (@blockWordToNat n)
  | 0, _, _, _ => by ext i; exact i.elim0
  | n + 1, w₁, w₂, h => by
    have h1 := h; rw [blockWordToNat_succ, blockWordToNat_succ] at h1
    have hlt1 := blockWordToNat_lt_two_pow (fun i : Fin n ↦ w₁ i.succ)
    have hlt2 := blockWordToNat_lt_two_pow (fun i : Fin n ↦ w₂ i.succ)
    have hb0 : w₁ 0 = w₂ 0 := by
      by_cases hw1 : w₁ 0 <;> by_cases hw2 : w₂ 0 <;> simp [hw1, hw2] at h1 ⊢ <;> omega
    have htail_eq : blockWordToNat (fun i : Fin n ↦ w₁ i.succ) =
        blockWordToNat (fun i : Fin n ↦ w₂ i.succ) := by
      rw [← hb0] at h1; by_cases hw1 : w₁ 0 <;> simp [hw1] at h1 <;> omega
    have htail := blockWordToNat_injective htail_eq
    ext i; exact Fin.cases hb0 (fun j ↦ congrFun htail j) i

private def bestShiftAux {n : ℕ} (w : BlockWord n) : ℕ → BlockWord n
  | 0 => w
  | k + 1 =>
    let prev := bestShiftAux w k; let cand := shiftBlockWord (k + 1) w
    if blockWordToNat cand < blockWordToNat prev then cand else prev

private theorem bestShiftAux_mem_cycOrbit {n : ℕ} (w : BlockWord n) :
    ∀ k ≤ n, bestShiftAux w k ∈ cycOrbit w
  | 0, _ => mem_cycOrbit_iff.mpr (blockCycEquiv_refl w)
  | k + 1, hk => by
    dsimp [bestShiftAux]; split_ifs
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    · exact bestShiftAux_mem_cycOrbit w k (Nat.le_of_succ_le hk)

private theorem blockWordToNat_bestShiftAux_le {n : ℕ} (w : BlockWord n) :
    ∀ m k, k ≤ m → blockWordToNat (bestShiftAux w m) ≤ blockWordToNat (shiftBlockWord k w)
  | 0, 0, _ => by simp [bestShiftAux]
  | m + 1, k, hk => by
    dsimp [bestShiftAux]; rcases Nat.of_le_succ hk with hle | rfl
    · split_ifs with hlt
      · exact (le_of_lt hlt).trans (blockWordToNat_bestShiftAux_le w m k hle)
      · exact blockWordToNat_bestShiftAux_le w m k hle
    · split_ifs with hlt; exacts [le_rfl, Nat.not_lt.mp hlt]

/-- Canonical minimum-decimal representative in the cyclic orbit of `w`. -/
def canonBlockWord {n : ℕ} (w : BlockWord n) : BlockWord n := bestShiftAux w n

/-- Every block word `w` is cyclically equivalent to `canonBlockWord w`. -/
theorem blockCycEquiv_canonBlockWord {n : ℕ} (w : BlockWord n) :
    BlockCycEquiv w (canonBlockWord w) :=
  mem_cycOrbit_iff.mp (bestShiftAux_mem_cycOrbit w n le_rfl)

/-- `canonBlockWord w` attains the minimum decimal value across `cycOrbit w`. -/
theorem blockWordToNat_canonBlockWord_le {n : ℕ} {w w' : BlockWord n} (hw' : w' ∈ cycOrbit w) :
    blockWordToNat (canonBlockWord w) ≤ blockWordToNat w' := by
  rcases Finset.mem_image.mp hw' with ⟨k, hk, rfl⟩
  exact blockWordToNat_bestShiftAux_le w n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- Cyclically equivalent block words map to the same canonical representative. -/
theorem canonBlockWord_eq_of_equiv {n : ℕ} {w₁ w₂ : BlockWord n} (h : BlockCycEquiv w₁ w₂) :
    canonBlockWord w₁ = canonBlockWord w₂ := by
  have horb := cycOrbit_eq_of_equiv h
  exact blockWordToNat_injective (le_antisymm
    (blockWordToNat_canonBlockWord_le (horb ▸ bestShiftAux_mem_cycOrbit w₂ n le_rfl))
    (blockWordToNat_canonBlockWord_le (horb.symm ▸ bestShiftAux_mem_cycOrbit w₁ n le_rfl)))

/-- Distinct permutation set `S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}` consisting of the canonical
minimum-decimal orbit representatives in `permSet n a`. -/
def distinctPermSet (n a : ℕ) : Finset (BlockWord n) := (permSet n a).image canonBlockWord

/-- Every element of `distinctPermSet n a` is fixed by `canonBlockWord`. -/
theorem canonBlockWord_eq_self_of_mem_distinctPermSet {n a : ℕ} {s : BlockWord n}
    (hs : s ∈ distinctPermSet n a) : canonBlockWord s = s := by
  rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
  exact (canonBlockWord_eq_of_equiv (blockCycEquiv_canonBlockWord w)).symm

/-- A block word belongs to `distinctPermSet n a` iff it has `a` `false` blocks and equals its own
canonical representative. -/
theorem mem_distinctPermSet_iff {n a : ℕ} {s : BlockWord n} :
    s ∈ distinctPermSet n a ↔ dwCount s = a ∧ canonBlockWord s = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨hdw, hcan⟩ ↦ Finset.mem_image.mpr ⟨s, mem_permSet_iff.mpr hdw, hcan⟩⟩
  rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
  exact ⟨mem_permSet_iff.mp (mem_permSet_of_equiv (blockCycEquiv_canonBlockWord w) hw),
    canonBlockWord_eq_self_of_mem_distinctPermSet hs⟩

/-- The cyclic orbits of `distinctPermSet n a` cover `permSet n a`. -/
theorem biUnion_distinctPermSet_cycOrbit (n a : ℕ) :
    (distinctPermSet n a).biUnion cycOrbit = permSet n a := by
  ext w; simp only [Finset.mem_biUnion, mem_cycOrbit_iff]
  refine ⟨fun ⟨s, hs, hsw⟩ ↦ ?_, fun hw ↦ ⟨canonBlockWord w, Finset.mem_image.mpr ⟨w, hw, rfl⟩,
    blockCycEquiv_symm (blockCycEquiv_canonBlockWord w)⟩⟩
  rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
  exact mem_permSet_of_equiv hsw (mem_permSet_of_equiv (blockCycEquiv_canonBlockWord v) hv)

private theorem pairwiseDisjoint_distinctPermSet_cycOrbit (n a : ℕ) :
    (distinctPermSet n a : Set (BlockWord n)).PairwiseDisjoint cycOrbit :=
  fun s₁ hs₁ s₂ hs₂ hne ↦ cycOrbit_disjoint fun heq ↦ hne (by
    rw [← canonBlockWord_eq_self_of_mem_distinctPermSet hs₁,
      ← canonBlockWord_eq_self_of_mem_distinctPermSet hs₂]
    exact canonBlockWord_eq_of_equiv heq)

/-- The cyclic orbit cardinalities across `S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}` sum to
`\binom{n}{a}`. -/
theorem sum_distinctPermSet_cycOrbitCard (n a : ℕ) :
    ∑ s ∈ distinctPermSet n a, cycOrbitCard s = Nat.choose n a := by
  have hcard := Finset.card_biUnion (pairwiseDisjoint_distinctPermSet_cycOrbit n a)
  rw [biUnion_distinctPermSet_cycOrbit, permSet_card] at hcard; exact hcard.symm

/-- Summing all cyclic orbit cardinalities across `0 ≤ a ≤ n` yields `2^n`. -/
theorem sum_range_sum_distinctPermSet_cycOrbitCard (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ s ∈ distinctPermSet n a, cycOrbitCard s = 2 ^ n := by
  simp_rw [sum_distinctPermSet_cycOrbitCard]; exact Nat.sum_range_choose n

/-! ### 3. Explicit Orbit Examples and Sector Orbit-Cardinality Multisets -/

/-- Multiset of cyclic orbit cardinalities across the distinct representatives in sector
`(\bar{a}, n - a)`. -/
def orbitCardMultiset (n a : ℕ) : Multiset ℕ := (distinctPermSet n a).val.map cycOrbitCard

/-- The cardinality of `distinctPermSet n a` equals the cardinality of `orbitCardMultiset n a`. -/
theorem distinctPermSet_card_eq_orbitCardMultiset_card (n a : ℕ) :
    (distinctPermSet n a).card = (orbitCardMultiset n a).card := by simp [orbitCardMultiset]

private def chooseBits : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]] | 0, _ + 1 => []
  | n + 1, 0 => (chooseBits n 0).map (true :: ·)
  | n + 1, a + 1 => (chooseBits n a).map (false :: ·) ++ (chooseBits n (a + 1)).map (true :: ·)

private def lexLt : List Bool → List Bool → Bool
  | [], _ | _, [] => false
  | a :: as, b :: bs => if a == b then lexLt as bs else !a

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 2 ^ l.length else 0) + bitsToNat l

private def rotateOne : List Bool → List Bool | [] => [] | b :: l => l ++ [b]

private def bestShiftList (l : List Bool) : ℕ → List Bool
  | 0 => l
  | k + 1 =>
    let prev := bestShiftList l k; let cand := l.rotate (k + 1)
    if bitsToNat cand < bitsToNat prev then cand else prev

private def canonBitsAux : ℕ → List Bool → List Bool → List Bool
  | 0, _, best => best
  | k + 1, cur, best =>
    let nxt := rotateOne cur; canonBitsAux k nxt (if lexLt nxt best then nxt else best)

private def orbitPeriodAux : ℕ → ℕ → List Bool → List Bool → ℕ
  | 0, step, _, _ => step
  | fuel + 1, step, target, cur =>
    let nxt := rotateOne cur
    if nxt == target then step else orbitPeriodAux fuel (step + 1) target nxt

private def insertDedupList (c : List Bool) (p : ℕ) : List (List Bool × ℕ) → List (List Bool × ℕ)
  | [] => [(c, p)]
  | q :: qs => if c == q.1 then q :: qs else q :: insertDedupList c p qs

/-- Computable list of cyclic orbit cardinalities in sector `(\bar{a}, n - a)`. -/
def table1OrbitList (n a : ℕ) : List ℕ :=
  ((chooseBits n a).foldl (fun acc l ↦
    let c := canonBitsAux n l l
    insertDedupList c (orbitPeriodAux (n - 1) 1 c c) acc) []).map Prod.snd

private theorem bitsToNat_lt_two_pow : ∀ (l : List Bool), bitsToNat l < 2 ^ l.length
  | [] => by simp [bitsToNat]
  | b :: l => by
    simp only [bitsToNat, List.length_cons, pow_succ']
    have h0 : (if b then 2 ^ l.length else 0) ≤ 2 ^ l.length := by split_ifs <;> simp
    have ih := bitsToNat_lt_two_pow l; omega

private theorem lexLt_iff_bitsToNat_lt :
    ∀ {l₁ l₂ : List Bool},
      l₁.length = l₂.length → (lexLt l₁ l₂ = true ↔ bitsToNat l₁ < bitsToNat l₂)
  | [], [], _ => by simp [lexLt, bitsToNat]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen; simp only [lexLt, bitsToNat, hlen]
    have h1 := bitsToNat_lt_two_pow as; have h2 := bitsToNat_lt_two_pow bs; rw [hlen] at h1
    cases a <;> cases b <;> simp [lexLt_iff_bitsToNat_lt hlen] <;> omega

private theorem canonBitsAux_eq (l : List Bool) :
    ∀ k m : ℕ, canonBitsAux k (l.rotate m) (bestShiftList l m) = bestShiftList l (m + k)
  | 0, m => by simp [canonBitsAux]
  | k + 1, m => by
    dsimp [canonBitsAux]
    have hrot : rotateOne (l.rotate m) = l.rotate (m + 1) := by
      have h1 : rotateOne (l.rotate m) = (l.rotate m).rotate 1 := by
        cases l.rotate m <;> simp [rotateOne]
      rw [h1, List.rotate_rotate]
    have hlen : (l.rotate (m + 1)).length = (bestShiftList l m).length := by
      rw [List.length_rotate]; clear hrot; induction m with
      | zero => simp [bestShiftList]
      | succ m ihm =>
        dsimp [bestShiftList]; split_ifs
        · simp
        · exact ihm
    simp only [hrot, lexLt_iff_bitsToNat_lt hlen]
    exact (canonBitsAux_eq l k (m + 1)).trans (by rw [Nat.add_assoc, Nat.add_comm 1 k])

private theorem mem_chooseBits_iff :
    ∀ {n a : ℕ} {l : List Bool}, l ∈ chooseBits n a ↔ l.length = n ∧ l.count false = a
  | 0, 0, [] | 0, 0, _ :: _ | 0, _ + 1, [] | 0, _ + 1, _ :: _ => by simp [chooseBits]
  | _ + 1, 0, [] | _ + 1, 0, false :: _ | _ + 1, _ + 1, [] => by simp [chooseBits]
  | _ + 1, 0, true :: _ | _ + 1, _ + 1, false :: _ | _ + 1, _ + 1, true :: _ => by
    simp [chooseBits, mem_chooseBits_iff]

private theorem chooseBits_nodup : ∀ (n a : ℕ), (chooseBits n a).Nodup
  | 0, 0 | 0, _ + 1 => by simp [chooseBits]
  | n + 1, 0 => (chooseBits_nodup n 0).map List.cons_injective
  | n + 1, a + 1 => by
    rw [chooseBits, List.nodup_append]
    refine ⟨(chooseBits_nodup n a).map List.cons_injective,
      (chooseBits_nodup n (a + 1)).map List.cons_injective, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_map] at hx hy; rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp

private theorem count_false_listOfFn : ∀ {n : ℕ} (w : BlockWord n),
    (List.ofFn w).count false = dwCount w
  | 0, _ => by simp [dwCount]
  | n + 1, w => by
    rw [List.ofFn_succ, List.count_cons, count_false_listOfFn (fun i : Fin n ↦ w i.succ)]
    simp only [dwCount, Finset.card_filter, Fin.sum_univ_succ, beq_iff_eq]
    by_cases h0 : w 0 = false
    · simp [h0]; omega
    · simp [h0]

private theorem listOfFn_shiftBlockWord {n : ℕ} (k : ℕ) (w : BlockWord n) :
    (List.ofFn w).rotate k = List.ofFn (shiftBlockWord k w) :=
  List.ext_getElem (by simp) (fun _ _ _ ↦ by simp [shiftBlockWord])

private theorem bitsToNat_listOfFn : ∀ {n : ℕ} (w : BlockWord n),
    bitsToNat (List.ofFn w) = blockWordToNat w
  | 0, _ => by simp [bitsToNat, blockWordToNat]
  | n + 1, w => by
    rw [List.ofFn_succ, bitsToNat, List.length_ofFn, blockWordToNat_succ,
      bitsToNat_listOfFn (fun i : Fin n ↦ w i.succ)]

private theorem bestShiftList_listOfFn {n : ℕ} (w : BlockWord n) :
    ∀ k : ℕ, bestShiftList (List.ofFn w) k = List.ofFn (bestShiftAux w k)
  | 0 => rfl
  | k + 1 => by
    dsimp [bestShiftList, bestShiftAux]
    rw [bestShiftList_listOfFn w k, listOfFn_shiftBlockWord, bitsToNat_listOfFn, bitsToNat_listOfFn]
    split_ifs <;> rfl

private theorem listOfFn_permSet_eq (n a : ℕ) :
    (permSet n a).val.map List.ofFn = (chooseBits n a : Multiset (List Bool)) := by
  rw [Multiset.Nodup.ext ((permSet n a).nodup.map List.ofFn_injective)
    (Multiset.coe_nodup.mpr (chooseBits_nodup n a))]
  intro l; simp only [Multiset.mem_map, Finset.mem_val, mem_permSet_iff, Multiset.mem_coe,
    mem_chooseBits_iff]
  refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ⟨hw_eq ▸ List.length_ofFn,
      by rw [← hw_eq, count_false_listOfFn]; exact hw⟩,
    fun ⟨hlen, hcnt⟩ ↦ ⟨fun i : Fin n ↦ l[i.1]'(hlen ▸ i.2), ?_,
      by subst hlen; exact List.ofFn_getElem⟩⟩
  have hof : List.ofFn (fun i : Fin n ↦ l[i.1]'(hlen ▸ i.2)) = l := by
    subst hlen; exact List.ofFn_getElem
  rw [← count_false_listOfFn, hof]; exact hcnt

private theorem orbitPeriodAux_spec (l : List Bool) :
    ∀ fuel step, step ≥ 1 → (∀ r, 1 ≤ r → r < step → l.rotate r ≠ l) →
      let p := orbitPeriodAux fuel step l (l.rotate (step - 1))
      step ≤ p ∧ p ≤ step + fuel ∧
        (p < step + fuel → l.rotate p = l) ∧ (∀ r, 1 ≤ r → r < p → l.rotate r ≠ l)
  | 0, step, _, hmin => ⟨le_rfl, le_rfl, fun h ↦ absurd h (lt_irrefl _), hmin⟩
  | fuel + 1, step, hstep, hmin => by
    dsimp only [orbitPeriodAux]
    have hrot : rotateOne (l.rotate (step - 1)) = l.rotate step := by
      have h1 : rotateOne (l.rotate (step - 1)) = (l.rotate (step - 1)).rotate 1 := by
        cases l.rotate (step - 1) <;> simp [rotateOne]
      rw [h1, List.rotate_rotate]; congr 1; omega
    rw [hrot]; split_ifs with heq
    · exact ⟨le_rfl, by omega, fun _ ↦ beq_iff_eq.mp heq, hmin⟩
    · have hmin' : ∀ r, 1 ≤ r → r < step + 1 → l.rotate r ≠ l := fun r hr1 hr2 ↦
        (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2)).elim (hmin r hr1)
          (fun h ↦ by subst h; exact fun h' ↦ heq (beq_iff_eq.mpr h'))
      have ih := orbitPeriodAux_spec l fuel (step + 1) (by omega) hmin'
      simp only [Nat.add_sub_cancel] at ih
      exact ⟨by omega, by omega, fun hlt ↦ ih.2.2.1 (by omega), ih.2.2.2⟩

private theorem orbitPeriodAux_listOfFn_eq_cycOrbitCard {n : ℕ} (s : BlockWord n) :
    orbitPeriodAux (n - 1) 1 (List.ofFn s) (List.ofFn s) = cycOrbitCard s := by
  cases n with
  | zero =>
    have h1 : cycOrbit s = {s} := by
      ext w; simp only [cycOrbit, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ ↦ by subst h; ext i; exact i.elim0,
        fun h ↦ ⟨0, Nat.zero_lt_one, by subst h; exact shiftBlockWord_zero _⟩⟩
    simp [orbitPeriodAux, cycOrbitCard, h1]
  | succ m =>
    have hspec := orbitPeriodAux_spec (List.ofFn s) m 1 le_rfl (fun _ h1 h2 ↦ by omega)
    simp only [Nat.sub_self, List.rotate_zero, Nat.add_sub_cancel] at hspec ⊢
    rcases hspec with ⟨hp1, hp2, hper, hmin⟩
    set p := orbitPeriodAux m 1 (List.ofFn s) (List.ofFn s); have hp0 : 0 < p := by omega
    have hshift_p : shiftBlockWord p s = s := by
      rcases Nat.eq_or_lt_of_le (show p ≤ m + 1 by omega) with hp_eq | hLt
      · rw [hp_eq, ← shiftBlockWord_mod, Nat.mod_self, shiftBlockWord_zero]
      · exact List.ofFn_injective ((listOfFn_shiftBlockWord p s).symm.trans (hper (by omega)))
    have horb_eq : cycOrbit s = (Finset.range p).image fun r ↦ shiftBlockWord r s := by
      ext w; simp only [cycOrbit, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨k, _, hk_eq⟩ ↦ ⟨k % p, Nat.mod_lt k hp0, ?_⟩, fun ⟨r, _, h⟩ ↦ ⟨r, by omega, h⟩⟩
      have hmul : ∀ q : ℕ, shiftBlockWord (p * q) s = s := fun q ↦ by
        induction q with | zero => simp | succ q ih =>
          rw [Nat.mul_succ, ← shiftBlockWord_shiftBlockWord, ih, hshift_p]
      rw [← hk_eq]; conv_rhs => rw [← Nat.div_add_mod k p, ← shiftBlockWord_shiftBlockWord, hmul]
    rw [cycOrbitCard, horb_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ hEq; simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrArg (shiftBlockWord (p - r₁)) hEq
      rw [shiftBlockWord_shiftBlockWord, shiftBlockWord_shiftBlockWord,
        show r₁ + (p - r₁) = p by omega, show r₂ + (p - r₁) = p + (r₂ - r₁) by omega,
        hshift_p, ← shiftBlockWord_shiftBlockWord, hshift_p] at h1
      exact hmin (r₂ - r₁) (by omega) (by omega) (by rw [listOfFn_shiftBlockWord, ← h1])
    · have h1 := congrArg (shiftBlockWord (p - r₂)) hEq
      rw [shiftBlockWord_shiftBlockWord, shiftBlockWord_shiftBlockWord,
        show r₁ + (p - r₂) = p + (r₁ - r₂) by omega, show r₂ + (p - r₂) = p by omega,
        hshift_p, ← shiftBlockWord_shiftBlockWord, hshift_p] at h1
      exact hmin (r₁ - r₂) (by omega) (by omega) (by rw [listOfFn_shiftBlockWord, h1])

private theorem insertDedupList_nodup (c : List Bool) (p : ℕ) (xs : List (List Bool × ℕ))
    (hxs : (xs.map Prod.fst).Nodup) : ((insertDedupList c p xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [insertDedupList]
  | cons q qs ih =>
    simp only [insertDedupList]; split_ifs with heq
    · exact hxs
    · rw [List.map_cons, List.nodup_cons] at hxs ⊢
      refine ⟨fun hm ↦ hxs.1 ?_, ih hxs.2⟩; clear ih hxs; induction qs with
      | nil => simp [insertDedupList] at hm; exact absurd (beq_iff_eq.mpr hm.symm) heq
      | cons r rs ihr =>
        simp only [insertDedupList] at hm; split_ifs at hm
        · exact hm
        · simp only [List.map_cons, List.mem_cons] at hm ⊢; exact hm.imp id ihr

private theorem mem_keys_insertDedupList (c : List Bool) (p : ℕ) (xs : List (List Bool × ℕ))
    (k : List Bool) : k ∈ (insertDedupList c p xs).map Prod.fst ↔ k = c ∨ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [insertDedupList]
  | cons q qs ih =>
    simp only [insertDedupList]; split_ifs with heq
    · simp [beq_iff_eq.mp heq]
    · simp only [List.map_cons, List.mem_cons, ih]; tauto

private theorem mem_insertDedupList_func (f : List Bool → ℕ) (c : List Bool) (p : ℕ)
    (hp : p = f c) (xs : List (List Bool × ℕ)) (hxs : ∀ q ∈ xs, q.2 = f q.1) :
    ∀ x ∈ insertDedupList c p xs, x.2 = f x.1 := by
  induction xs with
  | nil =>
    intro x hx; simp only [insertDedupList, List.mem_singleton] at hx; rcases hx with rfl; exact hp
  | cons q qs ih =>
    intro x hx; simp only [insertDedupList] at hx; split_ifs at hx
    · exact hxs x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hxs x (List.mem_cons_self ..)
      · exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) x hx

/-- Equivalence between the computable list `table1OrbitList n a` and `orbitCardMultiset n a`. -/
theorem multiset_table1OrbitList_eq (n a : ℕ) :
    (table1OrbitList n a : Multiset ℕ) = orbitCardMultiset n a := by
  have hcanon : ∀ l : List Bool, canonBitsAux n l l = bestShiftList l n := fun l ↦ by
    have h := canonBitsAux_eq l n 0; rwa [List.rotate_zero, bestShiftList, Nat.zero_add] at h
  let f : List Bool → ℕ := fun c ↦ orbitPeriodAux (n - 1) 1 c c
  let step : List (List Bool × ℕ) → List Bool → List (List Bool × ℕ) := fun acc l ↦
    let c := canonBitsAux n l l; insertDedupList c (f c) acc
  have hfold : ∀ (ls : List (List Bool)) (acc : List (List Bool × ℕ)),
      (acc.map Prod.fst).Nodup → (∀ q ∈ acc, q.2 = f q.1) →
      (((ls.foldl step acc).map Prod.fst).Nodup ∧ (∀ q ∈ ls.foldl step acc, q.2 = f q.1) ∧
        ∀ k : List Bool, k ∈ (ls.foldl step acc).map Prod.fst ↔
          k ∈ acc.map Prod.fst ∨ ∃ b ∈ ls, k = canonBitsAux n b b) := by
    intro ls; induction ls with
    | nil => intro acc hnd hfn; exact ⟨hnd, hfn, fun _ ↦ by simp⟩
    | cons l ls ih =>
      intro acc hnd hfn
      rcases ih (step acc l) (insertDedupList_nodup _ _ acc hnd)
        (mem_insertDedupList_func f _ _ rfl acc hfn) with ⟨hnd2, hfn2, hmem2⟩
      refine ⟨hnd2, hfn2, fun k ↦ ?_⟩
      rw [List.foldl_cons, hmem2]; dsimp only [step]; rw [mem_keys_insertDedupList]
      simp only [List.mem_cons]; refine ⟨?_, ?_⟩
      · rintro ((rfl | hm) | ⟨b, hb, rfl⟩)
        · exact Or.inr ⟨l, Or.inl rfl, rfl⟩
        · exact Or.inl hm
        · exact Or.inr ⟨b, Or.inr hb, rfl⟩
      · rintro (hm | ⟨b, rfl | hb, rfl⟩)
        · exact Or.inl (Or.inr hm)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨b, hb, rfl⟩
  rcases hfold (chooseBits n a) [] List.nodup_nil (fun _ h ↦ nomatch h) with ⟨hnd, hfn, hmem⟩
  generalize hres : (chooseBits n a).foldl step [] = res at hnd hfn hmem
  have hres_map : res.map Prod.snd = (res.map Prod.fst).map f := by
    clear hnd hmem hres; induction res with
    | nil => rfl
    | cons q qs ihq =>
      rw [List.map_cons, List.map_cons, List.map_cons, hfn q (List.mem_cons_self ..),
        ihq (fun x hx ↦ hfn x (List.mem_cons_of_mem _ hx))]
  have hkeys : ((res.map Prod.fst : List (List Bool)) : Multiset (List Bool)) =
      (distinctPermSet n a).val.map List.ofFn := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnd)
      ((distinctPermSet n a).nodup.map List.ofFn_injective)]
    intro k; rw [Multiset.mem_coe, hmem, Multiset.mem_map]; simp only [Finset.mem_val]
    refine ⟨?_, ?_⟩
    · rintro (hm | ⟨b, hb, rfl⟩)
      · simp at hm
      · have hmem' : b ∈ (chooseBits n a : Multiset (List Bool)) := Multiset.mem_coe.mpr hb
        rw [← listOfFn_permSet_eq] at hmem'; rcases Multiset.mem_map.mp hmem' with ⟨w, hw, rfl⟩
        exact ⟨canonBlockWord w, Finset.mem_image.mpr ⟨w, hw, rfl⟩,
          by rw [hcanon, bestShiftList_listOfFn]; rfl⟩
    · rintro ⟨s, hs, rfl⟩; rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      have hm : List.ofFn w ∈ (chooseBits n a : Multiset (List Bool)) := by
        rw [← listOfFn_permSet_eq]; exact Multiset.mem_map.mpr ⟨w, hw, rfl⟩
      exact Or.inr ⟨List.ofFn w, Multiset.mem_coe.mp hm,
        by rw [hcanon, bestShiftList_listOfFn]; rfl⟩
  have htbl : table1OrbitList n a = res.map Prod.snd := by unfold table1OrbitList; rw [hres]
  rw [htbl, hres_map, ← Multiset.map_coe, hkeys, Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ ↦ orbitPeriodAux_listOfFn_eq_cycOrbitCard s

private theorem orbEq {n a : ℕ} {m : Multiset ℕ}
    (h : (table1OrbitList n a : Multiset ℕ) = m := by decide) : orbitCardMultiset n a = m := by
  rw [← multiset_table1OrbitList_eq, h]

/-- Explicit `D = 8, a = 2` sector cardinalities and orbit-size multiset `{4, 2}`. -/
theorem example_D8_a2 :
    (permSet 4 2).card = 6 ∧ (distinctPermSet 4 2).card = 2 ∧
      orbitCardMultiset 4 2 = ({4, 2} : Multiset ℕ) := by
  have hm : orbitCardMultiset 4 2 = {4, 2} := orbEq
  refine ⟨by rw [permSet_card]; decide, ?_, hm⟩
  rw [distinctPermSet_card_eq_orbitCardMultiset_card, hm]; decide

/-- Explicit cyclic orbit cardinalities in `D = 12` (`n = 6`): the alternating block word
`(dω) ∧ ω^4 ∧ (dω) ∧ ω^4` (`![false, true, true, false, true, true]`) has cyclic orbit size `3`,
and `(dω)^2 ∧ ω^8` (`![false, false, true, true, true, true]`) has cyclic orbit size `6`. -/
theorem example_D12_orbitCards :
    cycOrbitCard ![false, true, true, false, true, true] = 3 ∧
      cycOrbitCard ![false, false, true, true, true, true] = 6 := by
  refine ⟨?_, ?_⟩ <;>
    (rw [← orbitPeriodAux_listOfFn_eq_cycOrbitCard]
     simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; decide)

/-- Sector orbit-cardinality multisets in dimension `D = 4` (`n = 2`, `0 ≤ a ≤ 2`). -/
theorem table1_D4 :
    orbitCardMultiset 2 0 = {1} ∧ orbitCardMultiset 2 1 = {2} ∧ orbitCardMultiset 2 2 = {1} :=
  ⟨orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 6` (`n = 3`, `0 ≤ a ≤ 3`). -/
theorem table1_D6 :
    orbitCardMultiset 3 0 = {1} ∧ orbitCardMultiset 3 1 = {3} ∧
      orbitCardMultiset 3 2 = {3} ∧ orbitCardMultiset 3 3 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 8` (`n = 4`, `0 ≤ a ≤ 4`). -/
theorem table1_D8 :
    orbitCardMultiset 4 0 = {1} ∧ orbitCardMultiset 4 1 = {4} ∧
      orbitCardMultiset 4 2 = {4, 2} ∧ orbitCardMultiset 4 3 = {4} ∧ orbitCardMultiset 4 4 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 10` (`n = 5`, `0 ≤ a ≤ 5`). -/
theorem table1_D10 :
    orbitCardMultiset 5 0 = {1} ∧ orbitCardMultiset 5 1 = {5} ∧ orbitCardMultiset 5 2 = {5, 5} ∧
      orbitCardMultiset 5 3 = {5, 5} ∧ orbitCardMultiset 5 4 = {5} ∧ orbitCardMultiset 5 5 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 12` (`n = 6`, `0 ≤ a ≤ 6`). -/
theorem table1_D12 :
    orbitCardMultiset 6 0 = {1} ∧ orbitCardMultiset 6 1 = {6} ∧
      orbitCardMultiset 6 2 = {6, 6, 3} ∧ orbitCardMultiset 6 3 = {6, 6, 6, 2} ∧
      orbitCardMultiset 6 4 = {6, 6, 3} ∧ orbitCardMultiset 6 5 = {6} ∧
      orbitCardMultiset 6 6 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 14` (`n = 7`, `0 ≤ a ≤ 7`). -/
theorem table1_D14 :
    orbitCardMultiset 7 0 = {1} ∧ orbitCardMultiset 7 1 = {7} ∧
      orbitCardMultiset 7 2 = {7, 7, 7} ∧ orbitCardMultiset 7 3 = {7, 7, 7, 7, 7} ∧
      orbitCardMultiset 7 4 = {7, 7, 7, 7, 7} ∧ orbitCardMultiset 7 5 = {7, 7, 7} ∧
      orbitCardMultiset 7 6 = {7} ∧ orbitCardMultiset 7 7 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq⟩

/-- Sector orbit-cardinality multisets in dimension `D = 16` (`n = 8`, `0 ≤ a ≤ 8`). -/
theorem table1_D16 :
    orbitCardMultiset 8 0 = {1} ∧ orbitCardMultiset 8 1 = {8} ∧
      orbitCardMultiset 8 2 = {8, 8, 8, 4} ∧ orbitCardMultiset 8 3 = {8, 8, 8, 8, 8, 8, 8} ∧
      orbitCardMultiset 8 4 = {8, 8, 8, 8, 8, 8, 8, 8, 4, 2} ∧
      orbitCardMultiset 8 5 = {8, 8, 8, 8, 8, 8, 8} ∧ orbitCardMultiset 8 6 = {8, 8, 8, 4} ∧
      orbitCardMultiset 8 7 = {8} ∧ orbitCardMultiset 8 8 = {1} :=
  ⟨orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq, orbEq⟩

/-! ### 4. Differential-Form Evaluation & Orbit-Sum Expansion of `\mathcal{P}_{2n}` -/

noncomputable section DifferentialForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Elementary `2`-form block in `R = dω + ω ∧ ω`, mapping `false` to `dω` and `true` to `ω ∧ ω`. -/
def blockAtomForm (conn : SmoothForm I M A 1) (b : Bool) : SmoothForm I M A 2 :=
  if b then formWedge conn conn else mextDerivₗ I 1 conn

/-- Evaluating `blockAtomForm` at `false` gives `dω`. -/
@[simp] theorem blockAtomForm_false (conn : SmoothForm I M A 1) :
    blockAtomForm conn false = mextDerivₗ I 1 conn := by rfl

/-- Evaluating `blockAtomForm` at `true` gives `ω ∧ ω`. -/
@[simp] theorem blockAtomForm_true (conn : SmoothForm I M A 1) :
    blockAtomForm conn true = formWedge conn conn := by rfl

/-- Un-traced `(2n)`-form wedge product `w 0 ∧ w 1 ∧ ⋯ ∧ w (n - 1)` of a binary block word. -/
def evalBlockWordRaw (conn : SmoothForm I M A 1) :
    ∀ {n : ℕ}, BlockWord n → SmoothForm I M A (2 * n)
  | 0, _ => constOneForm
  | n + 1, w =>
    castForm (show 2 * n + 2 = 2 * (n + 1) by omega)
      (formWedge (evalBlockWordRaw conn (fun i : Fin n ↦ w i.castSucc))
        (blockAtomForm conn (w (Fin.last n))))

/-- Evaluating an empty block word produces the constant `1` `0`-form. -/
@[simp] theorem evalBlockWordRaw_zero (conn : SmoothForm I M A 1) (w : BlockWord 0) :
    evalBlockWordRaw conn w = constOneForm := by rfl

/-- Recursive step for `evalBlockWordRaw` on `BlockWord (n + 1)`. -/
theorem evalBlockWordRaw_succ (conn : SmoothForm I M A 1) {n : ℕ} (w : BlockWord (n + 1)) :
    evalBlockWordRaw conn w = castForm (show 2 * n + 2 = 2 * (n + 1) by omega)
      (formWedge (evalBlockWordRaw conn (fun i : Fin n ↦ w i.castSucc))
        (blockAtomForm conn (w (Fin.last n)))) := by rfl

/-- Traced `(2n)`-form evaluation `\mathrm{Tr}(w_0 \wedge \dots \wedge w_{n-1})` of a block word. -/
def evalBlockWord (τ : CyclicTrace A) (conn : SmoothForm I M A 1) {n : ℕ}
    (w : BlockWord n) : SmoothForm I M ℝ (2 * n) := trForm τ (evalBlockWordRaw conn w)

/-- Definitional formula for `evalBlockWord`. -/
theorem evalBlockWord_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) {n : ℕ}
    (w : BlockWord n) : evalBlockWord τ conn w = trForm τ (evalBlockWordRaw conn w) := by rfl

private theorem sum_blockWord_succ {M' : Type*} [AddCommMonoid M'] {n : ℕ}
    (f : BlockWord (n + 1) → M') :
    ∑ w : BlockWord (n + 1), f w =
      ∑ w : BlockWord n, (f (Fin.snoc w false) + f (Fin.snoc w true)) := by
  rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm (fun w ↦ f w)
    (fun p : Bool × BlockWord n ↦ f (Fin.snoc p.2 p.1)) (fun w ↦ by simp),
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_bool, add_comm]

/-- Noncommutative binomial expansion of the `n`-th wedge power of curvature over `codeSet n`. -/
theorem formPow_curvatureForm_eq_sum (conn : SmoothForm I M A 1) :
    ∀ n : ℕ, formPow (curvatureForm conn) n = ∑ w ∈ codeSet n, evalBlockWordRaw conn w
  | 0 => by
    have hu : codeSet 0 = {fun i : Fin 0 ↦ i.elim0} := by
      ext w; simp only [codeSet, Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    rw [formPow_zero, hu, Finset.sum_singleton]; rfl
  | n + 1 => by
    have hcurv : curvatureForm conn = blockAtomForm conn false + blockAtomForm conn true :=
      curvatureForm_def conn
    rw [formPow_succ, formPow_curvatureForm_eq_sum conn n, hcurv, map_sum, LinearMap.sum_apply,
      codeSet, codeSet, sum_blockWord_succ (fun w ↦ evalBlockWordRaw conn w)]
    refine Finset.sum_congr rfl fun (w : BlockWord n) _ ↦ ?_
    simp only [formWedge_add_right, evalBlockWordRaw, Fin.snoc_castSucc, Fin.snoc_last,
      castForm_rfl]

private theorem trForm_finset_sum (τ : CyclicTrace A) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothForm I M A k) : trForm τ (∑ i ∈ s, f i) = ∑ i ∈ s, trForm τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Expansion of `\mathcal{P}_{2n}` over all `2^n` binary block words in `codeSet n`. -/
theorem pontryaginDensity_eq_sum_codeSet (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (n : ℕ) :
    pontryaginDensity τ conn n = ∑ w ∈ codeSet n, evalBlockWord τ conn w := by
  rw [pontryaginDensity_def, formPow_curvatureForm_eq_sum, trForm_finset_sum]; rfl

private theorem evalBlockWordRaw_cons (conn : SmoothForm I M A 1) :
    ∀ {m : ℕ} (w : BlockWord (m + 1)), evalBlockWordRaw conn w =
      castForm (show 2 + 2 * m = 2 * (m + 1) by omega)
        (formWedge (blockAtomForm conn (w 0)) (evalBlockWordRaw conn (fun i : Fin m ↦ w i.succ)))
  | 0, w => by
    have hw0 : w (Fin.last 0) = w 0 := rfl
    change castForm (show 2 * 0 + 2 = 2 * 1 by omega)
        (formWedge constOneForm (blockAtomForm conn (w (Fin.last 0)))) =
      castForm (show 2 + 2 * 0 = 2 * 1 by omega) (formWedge (blockAtomForm conn (w 0)) constOneForm)
    rw [hw0, formWedge_constOneForm_left, formWedge_constOneForm_right, castForm_rfl]
  | m + 1, w => by
    have h1 : evalBlockWordRaw conn w = castForm (show 2 * (m + 1) + 2 = 2 * (m + 1 + 1) by omega)
        (formWedge (evalBlockWordRaw conn (fun i : Fin (m + 1) ↦ w i.castSucc))
          (blockAtomForm conn (w (Fin.last (m + 1))))) := rfl
    have htail : evalBlockWordRaw conn (fun i : Fin (m + 1) ↦ w i.succ) =
        castForm (show 2 * m + 2 = 2 * (m + 1) by omega)
          (formWedge (evalBlockWordRaw conn (fun i : Fin m ↦ w i.succ.castSucc))
            (blockAtomForm conn (w (Fin.last (m + 1))))) := rfl
    rw [h1, evalBlockWordRaw_cons conn (fun i : Fin (m + 1) ↦ w i.castSucc), htail,
      formWedge_castForm_left, formWedge_castForm_right, ← formWedge_assoc,
      castForm_castForm, castForm_castForm]; rfl

private theorem evalBlockWord_shift_one (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    ∀ {n : ℕ} (w : BlockWord n), evalBlockWord τ conn (shiftBlockWord 1 w) = evalBlockWord τ conn w
  | 0, w => congrArg (evalBlockWord τ conn) (by ext i; exact i.elim0)
  | m + 1, w => by
    have hinit : (fun i : Fin m ↦ shiftBlockWord 1 w i.castSucc) = fun i : Fin m ↦ w i.succ := by
      ext i; simp only [shiftBlockWord, Fin.val_castSucc,
        Nat.mod_eq_of_lt (show i.1 + 1 < m + 1 by omega)]; rfl
    have hlast : shiftBlockWord 1 w (Fin.last m) = w 0 := by simp [shiftBlockWord]
    have hsh : evalBlockWordRaw conn (shiftBlockWord 1 w) =
        castForm (show 2 * m + 2 = 2 * (m + 1) by omega)
          (formWedge (evalBlockWordRaw conn (fun i : Fin m ↦ w i.succ))
            (blockAtomForm conn (w 0))) := by
      change castForm _ (formWedge _ _) = _; rw [hinit, hlast]
    rw [evalBlockWord, hsh, trForm_castForm, trForm_wedge_comm, evalBlockWord,
      evalBlockWordRaw_cons, trForm_castForm,
      show (-1 : ℝ) ^ ((2 * m) * 2) = 1 from Even.neg_one_pow ⟨2 * m, by ring⟩,
      one_smul, castForm_castForm]

/-- Cyclic invariance of traced block-word evaluation under `\stackrel{\text{cyc}}{\sim}`. -/
theorem evalBlockWord_eq_of_equiv (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} {w₁ w₂ : BlockWord n} (h : BlockCycEquiv w₁ w₂) :
    evalBlockWord τ conn w₁ = evalBlockWord τ conn w₂ := by
  rw [blockCycEquiv_iff_exists_nat] at h; rcases h with ⟨k, rfl⟩; induction k with
  | zero => rw [shiftBlockWord_zero]
  | succ k ih => rw [← shiftBlockWord_shiftBlockWord, evalBlockWord_shift_one, ih]

private theorem evalBlockWord_allTrue_eq_zero (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} (hn : 1 ≤ n) : evalBlockWord τ conn (fun _ : Fin n ↦ true) = 0 := by
  have hpow : ∀ m : ℕ, evalBlockWordRaw conn (fun _ : Fin m ↦ true) =
      castForm (show 1 * (2 * m) = 2 * m by omega) (formPow conn (2 * m)) := fun m ↦ by
    induction m with
    | zero => rw [evalBlockWordRaw, formPow_zero, castForm_rfl]
    | succ m ih =>
      have h1 : formPow conn (2 * (m + 1)) =
          castForm (show 1 * (2 * m + 1 + 1) = 1 * (2 * (m + 1)) by omega)
            (formPow conn (2 * m + 1 + 1)) := by
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        cases heq; exact (castForm_rfl _).symm
      have h2m : formPow conn (2 * (m + 1)) =
          castForm (show 1 * (2 * m) + (1 + 1) = 1 * (2 * (m + 1)) by omega)
            (formWedge (formPow conn (2 * m)) (formWedge conn conn)) := by
        rw [h1, formPow_succ, formPow_succ, ← formWedge_assoc, castForm_castForm]
      change castForm _ (formWedge (evalBlockWordRaw conn _) (formWedge conn conn)) = _
      rw [ih, h2m, formWedge_castForm_left, castForm_castForm, castForm_castForm]
  rw [evalBlockWord, hpow n, trForm_castForm,
    trForm_formPow_oneForm_even_eq_zero τ conn (by omega), castForm_zero]

/-- **Permutation-set decomposition of the Pontryagin density**: for `1 ≤ n`, the `a = 0` term
`\mathrm{Tr}(\omega^{2n})` vanishes and `\mathcal{P}_{2n}` decomposes over `P^{\{\bar{a}, n-a\}}`
for `1 ≤ a ≤ n`. -/
theorem pontryaginDensity_eq_sum_permSet (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} (hn : 1 ≤ n) :
    pontryaginDensity τ conn n =
      ∑ a ∈ Finset.Icc 1 n, ∑ w ∈ permSet n a, evalBlockWord τ conn w := by
  rw [pontryaginDensity_eq_sum_codeSet, ← biUnion_permSet_eq_codeSet,
    Finset.sum_biUnion (fun _ _ _ _ h ↦ permSet_disjoint h)]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hp0 : permSet n 0 = {fun _ : Fin n ↦ true} := by
    ext w; simp only [mem_permSet_iff, dwCount, Finset.mem_singleton, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Bool.not_eq_false]
    exact ⟨funext, congrFun⟩
  rw [hrange, Finset.sum_insert (by simp), hp0, Finset.sum_singleton,
    evalBlockWord_allTrue_eq_zero τ conn hn, zero_add]

/-- **Orbit-sum decomposition of the Pontryagin density**: for `1 ≤ n`,
`\mathcal{P}_{2n} = \sum_{a=1}^n \sum_{s \in S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}}
|[s]_{\mathrm{cyc}}|\, \mathrm{eval}(s)`. -/
theorem pontryaginDensity_eq_orbitSum (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} (hn : 1 ≤ n) :
    pontryaginDensity τ conn n =
      ∑ a ∈ Finset.Icc 1 n, ∑ s ∈ distinctPermSet n a,
        (cycOrbitCard s : ℝ) • evalBlockWord τ conn s := by
  rw [pontryaginDensity_eq_sum_permSet τ conn hn]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← biUnion_distinctPermSet_cycOrbit n a,
    Finset.sum_biUnion (pairwiseDisjoint_distinctPermSet_cycOrbit n a)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∀ w ∈ cycOrbit s, evalBlockWord τ conn w = evalBlockWord τ conn s :=
    fun w hw ↦ (evalBlockWord_eq_of_equiv τ conn (mem_cycOrbit_iff.mp hw)).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]; rfl

end DifferentialForms

end Papers.arxiv_2505_07461
