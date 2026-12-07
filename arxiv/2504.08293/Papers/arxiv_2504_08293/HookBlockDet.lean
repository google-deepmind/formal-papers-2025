module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hook-Partition Skew Determinants and Block-Determinant Bilinear Identity

For an arbitrary commutative ring `R` and arbitrary integer-indexed sequence `h : ℤ → R`, this
module develops:

1. **Padded sequence skew determinants and hook index sequences**: left-padding `padSeq`, hook
   sequences `hookSeq` and `hookColSeq`, the sequence-indexed skew determinant `seqSkewDet`,
   alternating permutation and left-padding invariance (`seqSkewDet_comp_perm_left`,
   `seqSkewDet_comp_perm_right`, `seqSkewDet_pad`), and the concrete Section 2 example
   `S_{1,3} = S_{0,2,4} = -S_{4,2,0} = -S_{3,1} = -S_{0,1,5,3}`.
2. **Jacobi--Trudi bridge to `TauCeti.diagramSchurPoly` and `TauCeti.schurPoly`**: connecting
   `seqSkewDet (TauCeti.hsymmInt ...)` to `YoungDiagram.betaNumber`, `TauCeti.diagramSchurPoly`,
   and `TauCeti.schurPoly`.
3. **Hook skew determinants and the `(2(n'+1)+m)` block matrix**: `seqSkewHook`, `xiHookSum`,
   `hookBlockMatrix`, `hookBlockDet`, the bilinear identity `xi_eq_hookBlockDet` and
   `xiHookSum_eq_hookBlockDet` (`\eqref{skewplu}`), and the first-`n'`-row Laplace reduction
   `hookBlockDet_succ_eq_sum` / `hookBlockDet_eq_sum_filter`.

## Main declarations

* `padSeq`, `hookSeq`, `hookColSeq`, `seqSkewDet`, `seqSkewHook`, `xiHookSum`
* `seqSkewDet_comp_perm_left`, `seqSkewDet_comp_perm_right`, `seqSkewDet_pad`,
  `schurSeq_example_13`
* `seqSkewDet_betaNumber_eq_diagramSchurPoly`, `seqSkewDet_eq_diagramSchurPoly_of_strictMono`,
  `seqSkewDet_betaNumber_eq_schurPoly`
* `seqSkewHook_eq_seqSkewDet_hookColSeq`, `seqSkewHook_eq_zero_of_le`
* `hookBlockMatrix`, `hookBlockDet`, `xi_eq_hookBlockDet`, `xiHookSum_eq_hookBlockDet`
* `seqTopMinor`, `seqBotMinor`, `canonTopMinor`, `canonBotMinor`, `hookBlockLowerPart`,
  `hookBlockLastPart`, `hookBlockDet_succ_eq_sum`, `hookBlockDet_eq_sum_filter`

## Source correspondence

* Section 2 and Section 3 (`sigma25-080.tex`, `arXiv:2504.08293v2`):
  - Alternating property and left-padding invariance of Schur functions (`line 128–131`) ->
    `padSeq`, `seqSkewDet`, `seqSkewDet_comp_perm_left`, `seqSkewDet_pad`, `schurSeq_example_13`.
  - Young diagram beta-number correspondence (`line 128`) ->
    `seqSkewDet_betaNumber_eq_diagramSchurPoly`, `seqSkewDet_eq_diagramSchurPoly_of_strictMono`.
  - Hook partition column sequences and skew determinants (`lines 159–172`, `210–234`) ->
    `hookSeq`, `hookColSeq`, `seqSkewHook`, `xiHookSum`.
  - Block-determinant identity `\eqref{skewplu}` (`lines 212–234`) ->
    `hookBlockMatrix`, `hookBlockDet`, `xi_eq_hookBlockDet`, `xiHookSum_eq_hookBlockDet`.
  - First-`(n-1)`-row Laplace reduction and column elimination (`lines 242–251`) ->
    `hookBlockDet_succ_eq_sum`, `hookBlockDet_eq_sum_filter`, `seqBotMinor_insertNth`,
    `seqBotMinor_hookColSeq_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open Finset

/-! ### 1. Padded sequence skew determinants and hook index sequences -/

section Sequences

/-- Bundle a strictly monotone map `Fin k → Fin N` as an order embedding. -/
abbrev finOrdEmb {k N : ℕ} (f : Fin k → Fin N) (hf : StrictMono f) : Fin k ↪o Fin N :=
  OrderEmbedding.ofStrictMono f hf

private theorem card_filter_lt_eq {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k).card = k := by
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hk]

theorem card_filter_ge_eq {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ k ≤ (i : ℕ)).card = N - k := by
  have hcompl : (Finset.univ.filter fun i : Fin N ↦ k ≤ (i : ℕ)) =
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k)ᶜ := by ext i; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_eq hk]

theorem orderEmb_eq_castLE {N k : ℕ} (H : Finset (Fin N)) (hH : H.card = k)
    (hk : k ≤ N) (hiff : ∀ i : Fin N, i ∈ H ↔ (i : ℕ) < k) (j : Fin k) :
    H.orderEmbOfFin hH j = Fin.castLE hk j := by
  have huniq := Finset.orderEmbOfFin_unique' hH
    (f := finOrdEmb (Fin.castLE hk) (fun _ _ hab ↦ hab)) fun t ↦ (hiff _).mpr t.isLt
  exact congrFun (congrArg DFunLike.coe huniq.symm) j

theorem orderEmb_eq_add {N k l : ℕ} (H : Finset (Fin N)) (hH : H.card = l)
    (hkl : k + l = N) (hiff : ∀ i : Fin N, i ∈ H ↔ k ≤ (i : ℕ)) (j : Fin l) :
    H.orderEmbOfFin hH j = ⟨k + j.val, by omega⟩ := by
  let f : Fin l → Fin N := fun t ↦ ⟨k + t.val, by omega⟩
  have hf : StrictMono f := fun _ _ hab ↦
    Fin.lt_def.mpr (by simp only [f]; exact Nat.add_lt_add_left (Fin.lt_def.mp hab) k)
  have huniq := Finset.orderEmbOfFin_unique' hH (f := finOrdEmb f hf)
    fun t ↦ (hiff _).mpr (by simp [finOrdEmb, f])
  exact congrFun (congrArg DFunLike.coe huniq.symm) j

theorem strictMono_eq_of_image_eq {k : ℕ} {f g : Fin k → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  let s : Finset ℕ := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  let ef : Fin k ↪o ℕ := ⟨⟨f, hf.injective⟩, hf.le_iff_le⟩
  let eg : Fin k ↪o ℕ := ⟨⟨g, hg.injective⟩, hg.le_iff_le⟩
  have h1 : ef = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique' hs fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have h2 : eg = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique' hs fun j ↦ by
      change g j ∈ Finset.univ.image f
      rw [him]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact funext fun j ↦ congrArg (fun (e : Fin k ↪o ℕ) ↦ e j) (h1.trans h2.symm)

theorem units_neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  obtain ⟨k, hk⟩ := h
  calc (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ a * ((-1 : ℤˣ) ^ b * (-1 : ℤˣ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤˣ) ^ (a + b) * (-1 : ℤˣ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤˣ) ^ b := by rw [hk, ← two_mul, pow_mul]; norm_num

/-- Left-pad a length-`p` sequence `s : Fin p → ℕ` to length `M` (`p ≤ M`) by
`(0, 1, ..., M - p - 1, s 0 + (M - p), ..., s (p - 1) + (M - p))`. -/
def padSeq {p : ℕ} (M : ℕ) (hp : p ≤ M) (s : Fin p → ℕ) : Fin M → ℕ :=
  fun i ↦
    if hi : (i : ℕ) < M - p then (i : ℕ)
    else s ⟨(i : ℕ) - (M - p), by omega⟩ + (M - p)

/-- Defining equation for `padSeq`. -/
theorem padSeq_def {p : ℕ} (M : ℕ) (hp : p ≤ M) (s : Fin p → ℕ) :
    padSeq M hp s = fun (i : Fin M) ↦
      if hi : (i : ℕ) < M - p then (i : ℕ)
      else s ⟨(i : ℕ) - (M - p), by omega⟩ + (M - p) := rfl

/-- Evaluation formula for `padSeq`. -/
@[simp, grind =]
theorem padSeq_apply {p : ℕ} (M : ℕ) (hp : p ≤ M) (s : Fin p → ℕ) (i : Fin M) :
    padSeq M hp s i =
      if hi : (i : ℕ) < M - p then (i : ℕ)
      else s ⟨(i : ℕ) - (M - p), by omega⟩ + (M - p) := rfl

@[simp]
theorem padSeq_self {p : ℕ} (s : Fin p → ℕ) : padSeq p le_rfl s = s := by
  ext i; simp [padSeq_apply]

@[simp]
theorem padSeq_elim0 (M : ℕ) : padSeq M (Nat.zero_le M) Fin.elim0 = Fin.val := by
  ext i; simp [padSeq_apply, i.isLt]

private theorem padSeq_congr_len {p M N : ℕ} (hMN : M = N) (hpM : p ≤ M) (hpN : p ≤ N)
    (s : Fin p → ℕ) (j : Fin N) :
    padSeq M hpM s ((finCongr hMN).symm j) = padSeq N hpN s j := by subst hMN; rfl

theorem padSeq_padSeq {p M N : ℕ} (hp : p ≤ M) (hM : M ≤ N) (s : Fin p → ℕ) :
    padSeq N hM (padSeq M hp s) = padSeq N (hp.trans hM) s := by
  ext i; rw [padSeq_apply, padSeq_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · rw [padSeq_apply]; split_ifs with h3 <;> simp only at h3 ⊢ <;> omega
  · rw [padSeq_apply]; split_ifs with h3
    · simp only at h3; omega
    · have hidx : (⟨(i : ℕ) - (N - M) - (M - p), by omega⟩ : Fin p) =
          ⟨(i : ℕ) - (N - p), by omega⟩ := Fin.ext (by simp only; omega)
      rw [hidx]; omega

/-- Hook sequence `(1, 2, ..., b, b + a)` of length `b + 1` representing `(a, 1^b)` (`1 ≤ a`). -/
def hookSeq (a b : ℕ) : Fin (b + 1) → ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin b ↦ (j : ℕ) + 1) (b + a)

/-- Defining equation for `hookSeq`. -/
theorem hookSeq_def (a b : ℕ) :
    hookSeq a b = Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin b ↦ (j : ℕ) + 1) (b + a) := rfl

/-- Evaluation formula for `hookSeq`. -/
@[simp, grind =]
theorem hookSeq_apply (a b : ℕ) (j : Fin (b + 1)) :
    hookSeq a b j = Fin.snoc (α := fun _ ↦ ℕ) (fun k : Fin b ↦ (k : ℕ) + 1) (b + a) j := rfl

theorem hookSeq_castSucc (a b : ℕ) (j : Fin b) : hookSeq a b j.castSucc = (j : ℕ) + 1 := by
  rw [hookSeq_apply, Fin.snoc_castSucc]

theorem hookSeq_last (a b : ℕ) : hookSeq a b (Fin.last b) = b + a := by
  rw [hookSeq_apply, Fin.snoc_last]

theorem hookSeq_pos {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (j : Fin (b + 1)) : 1 ≤ hookSeq a b j :=
  Fin.lastCases (by rw [hookSeq_last]; omega) (fun k ↦ by rw [hookSeq_castSucc]; omega) j

/-- Length-`n` column index sequence corresponding to empty (`a = 0`) or hook `(a, 1^b)`
(`1 ≤ a`, `b < n`): `(0, ..., n - b - 2, n - b, ..., n - 1, n - 1 + a)`. -/
def hookColSeq (n a b : ℕ) : Fin n → ℕ :=
  if a = 0 then Fin.val
  else fun j ↦
    if (j : ℕ) < n - 1 - b then (j : ℕ)
    else if (j : ℕ) < n - 1 then (j : ℕ) + 1
    else (n - 1) + a

/-- Defining equation for `hookColSeq`. -/
theorem hookColSeq_def (n a b : ℕ) :
    hookColSeq n a b =
      if a = 0 then Fin.val
      else fun (j : Fin n) ↦
        if (j : ℕ) < n - 1 - b then (j : ℕ)
        else if (j : ℕ) < n - 1 then (j : ℕ) + 1
        else (n - 1) + a := rfl

/-- Evaluation formula for `hookColSeq`. -/
@[simp, grind =]
theorem hookColSeq_apply (n a b : ℕ) (j : Fin n) :
    hookColSeq n a b j =
      if a = 0 then (j : ℕ)
      else if (j : ℕ) < n - 1 - b then (j : ℕ)
      else if (j : ℕ) < n - 1 then (j : ℕ) + 1
      else (n - 1) + a := by
  by_cases ha : a = 0 <;> simp [hookColSeq_def, ha]

@[simp]
theorem hookColSeq_zero_left (n b : ℕ) : hookColSeq n 0 b = Fin.val := by
  ext j; simp [hookColSeq_apply]

theorem padSeq_hookSeq_eq_hookColSeq {n a b : ℕ} (ha : 1 ≤ a) (hb : b < n) :
    padSeq n (by omega) (hookSeq a b) = hookColSeq n a b := by
  ext j
  rw [padSeq_apply, hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
  by_cases h1 : (j : ℕ) < n - (b + 1)
  · simp only [h1, dite_true, show (j : ℕ) < n - 1 - b from by omega, ite_true]
  · simp only [h1, dite_false, show ¬ (j : ℕ) < n - 1 - b from by omega, ite_false]
    by_cases h2 : (j : ℕ) < n - 1
    · rw [ite_eq_left h2]
      let k : Fin b := ⟨(j : ℕ) - (n - (b + 1)), by omega⟩
      have hk : (⟨(j : ℕ) - (n - (b + 1)), by omega⟩ : Fin (b + 1)) = k.castSucc := Fin.ext rfl
      rw [hk, hookSeq_castSucc]; simp only [k]; omega
    · rw [ite_eq_right h2]
      have hlast : (⟨(j : ℕ) - (n - (b + 1)), by omega⟩ : Fin (b + 1)) = Fin.last b :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hlast, hookSeq_last]; omega

theorem hookColSeq_strictMono {n a b : ℕ} : StrictMono (hookColSeq n a b) := by
  intro i j hij
  rw [hookColSeq_apply, hookColSeq_apply]
  have hlt : (i : ℕ) < (j : ℕ) := hij
  split_ifs <;> omega

theorem hookColSeq_eq_of_lt {k a₁ a₂ b : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    {t : Fin k} (ht : (t : ℕ) < k - 1) :
    hookColSeq k a₁ b t = hookColSeq k a₂ b t := by
  rw [hookColSeq_apply, hookColSeq_apply, ite_eq_right (by omega : a₁ ≠ 0),
    ite_eq_right (by omega : a₂ ≠ 0)]
  simp only [ht, ite_true]

theorem hookColSeq_castSucc_eq {n' a₁ a₂ b : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (j : Fin n') :
    hookColSeq (n' + 1) a₁ b j.castSucc = hookColSeq (n' + 1) a₂ b j.castSucc :=
  hookColSeq_eq_of_lt ha₁ ha₂ (by simp [Fin.val_castSucc])

theorem hookColSeq_last_val {k a b : ℕ} (ha : 1 ≤ a) {t : Fin k} (ht : (t : ℕ) = k - 1) :
    hookColSeq k a b t = (k - 1) + a := by
  rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0),
    ite_eq_right (by omega : ¬ (t : ℕ) < k - 1 - b), ite_eq_right (by omega : ¬ (t : ℕ) < k - 1)]

theorem hookColSeq_last {n' a b : ℕ} (ha : 1 ≤ a) :
    hookColSeq (n' + 1) a b (Fin.last n') = n' + a := by
  simpa using hookColSeq_last_val (k := n' + 1) (b := b) ha (t := Fin.last n') (by simp)

theorem mem_range_hookColSeq_lt_iff {n a b x : ℕ} (ha : 1 ≤ a) (hb : b < n) (hx : x < n) :
    x ∈ Set.range (hookColSeq n a b) ↔ x ≠ n - 1 - b := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]; split_ifs <;> omega
  · intro hne
    by_cases hlt : x < n - 1 - b
    · refine ⟨⟨x, hx⟩, ?_⟩
      rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0), ite_eq_left hlt]
    · refine ⟨⟨x - 1, by omega⟩, ?_⟩
      rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0),
        ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
      simp; omega

theorem hookColSeq_lt_of_lt {n a b : ℕ} (ha : 1 ≤ a) (hb : b < n) {j : Fin n}
    (hj : (j : ℕ) < n - 1) : hookColSeq n a b j < n := by
  rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]; split_ifs <;> omega

/-- Skew determinant `det (h (L'_i - R'_j))` for length-`p` sequence `L` and length-`q`
sequence `R`, left-padding the shorter sequence to length `max p q`. -/
noncomputable def seqSkewDet {R : Type*} [CommRing R] (h : ℤ → R) {p q : ℕ}
    (L : Fin p → ℕ) (Rseq : Fin q → ℕ) : R :=
  (Matrix.of fun i j : Fin (max p q) ↦
    h ((padSeq (max p q) (le_max_left p q) L i : ℤ) -
      (padSeq (max p q) (le_max_right p q) Rseq j : ℤ))).det

/-- Defining equation for `seqSkewDet`. -/
theorem seqSkewDet_def {R : Type*} [CommRing R] (h : ℤ → R) {p q : ℕ}
    (L : Fin p → ℕ) (Rseq : Fin q → ℕ) :
    seqSkewDet h L Rseq =
      (Matrix.of fun i j : Fin (max p q) ↦
        h ((padSeq (max p q) (le_max_left p q) L i : ℤ) -
          (padSeq (max p q) (le_max_right p q) Rseq j : ℤ))).det := rfl

theorem seqSkewDet_eq_det {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L Rseq : Fin p → ℕ) :
    seqSkewDet h L Rseq = (Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (Rseq j : ℤ))).det := by
  rw [seqSkewDet_def, ← Matrix.det_submatrix_equiv_self (finCongr (max_self p)).symm]
  congr 1; ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [padSeq_congr_len (max_self p) (le_max_left p p) le_rfl,
    padSeq_congr_len (max_self p) (le_max_right p p) le_rfl, padSeq_self, padSeq_self]

/-- Ordinary Schur determinant `S_L(h) = det (h (L_i - j))_{0 ≤ i, j < p}` as the `q = 0` case
of `seqSkewDet`. -/
theorem seqSkewDet_elim0_right {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) :
    seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) =
      (Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (j : ℕ))).det := by
  rw [seqSkewDet_def, ← Matrix.det_submatrix_equiv_self (finCongr (Nat.max_zero p)).symm]
  congr 1; ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [padSeq_congr_len (Nat.max_zero p) (le_max_left p 0) le_rfl,
    padSeq_congr_len (Nat.max_zero p) (le_max_right p 0) (Nat.zero_le p), padSeq_self,
    padSeq_elim0]

/-- Permuting the left sequence `L` scales `seqSkewDet` by `Equiv.Perm.sign σ`. -/
theorem seqSkewDet_comp_perm_left {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) (σ : Equiv.Perm (Fin p)) :
    seqSkewDet h (L ∘ σ) (Fin.elim0 : Fin 0 → ℕ) =
      Equiv.Perm.sign σ * seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) := by
  rw [seqSkewDet_elim0_right, seqSkewDet_elim0_right]
  have hmat : (Matrix.of fun i j : Fin p ↦ h ((L (σ i) : ℤ) - (j : ℕ))) =
      (Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (j : ℕ))).submatrix σ id := by
    ext i j; rfl
  change (Matrix.of fun i j : Fin p ↦ h ((L (σ i) : ℤ) - (j : ℕ))).det = _
  rw [hmat, Matrix.det_permute]

/-- Permuting equal-length sequences scales `seqSkewDet` by `Equiv.Perm.sign σ`. -/
theorem seqSkewDet_comp_perm_both {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L Rseq : Fin p → ℕ) (σ τ : Equiv.Perm (Fin p)) :
    seqSkewDet h (L ∘ σ) (Rseq ∘ τ) =
      Equiv.Perm.sign σ * Equiv.Perm.sign τ * seqSkewDet h L Rseq := by
  rw [seqSkewDet_eq_det, seqSkewDet_eq_det]
  have hmat : (Matrix.of fun i j : Fin p ↦ h ((L (σ i) : ℤ) - (Rseq (τ j) : ℤ))) =
      ((Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (Rseq j : ℤ))).submatrix σ id).submatrix
        id τ := by
    ext i j; rfl
  change (Matrix.of fun i j : Fin p ↦ h ((L (σ i) : ℤ) - (Rseq (τ j) : ℤ))).det = _
  rw [hmat, Matrix.det_permute', Matrix.det_permute]
  ring

/-- Repeating an entry in `L` forces `seqSkewDet h L Fin.elim0 = 0`. -/
theorem seqSkewDet_elim0_eq_zero_of_eq {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) (hL : L i = L j) :
    seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) = 0 := by
  rw [seqSkewDet_elim0_right]
  refine Matrix.det_zero_of_row_eq hij ?_
  ext c; simp [Matrix.of_apply, hL]

/-- Left-padding a single sequence `L` preserves `seqSkewDet h L Fin.elim0` whenever `h 0 = 1`
and `h k = 0` for all `k < 0` (`sigma25-080.tex`, line 128). -/
theorem seqSkewDet_pad_elim0 {R : Type*} [CommRing R] (h : ℤ → R)
    (hzero : h 0 = 1) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {p M : ℕ} (hp : p ≤ M) (L : Fin p → ℕ) :
    seqSkewDet h (padSeq M hp L) (Fin.elim0 : Fin 0 → ℕ) =
      seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) := by
  classical
  obtain ⟨d, hdm'⟩ := Nat.exists_eq_add_of_le hp
  have hdm : d + p = M := by omega
  let A : Matrix (Fin M) (Fin M) R :=
    Matrix.of fun i j : Fin M ↦ h ((padSeq M hp L i : ℤ) - (j : ℕ))
  let I : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < d)
  let J : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ d ≤ (j : ℕ))
  have hI : I.card = d := card_filter_lt_eq (by omega)
  have hJ : J.card = p := by rw [card_filter_ge_eq (N := M) (k := d) (by omega)]; omega
  have hzero_block : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 := by
    intro i hi j hj
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hiL : (i : ℕ) < M - p := by omega
    simp only [A, Matrix.of_apply, padSeq_apply, hiL, dite_true]
    exact hneg _ (by omega)
  rw [seqSkewDet_elim0_right, seqSkewDet_elim0_right]
  change A.det = (Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (j : ℕ))).det
  rw [Matrix.det_eq_complBlockDetProd_of_lt_of_le A I J hI hJ hdm
      (fun i ↦ by simp [I]) (fun j ↦ by simp [J]; omega) hzero_block,
    Matrix.complBlockDetProd_def]
  have hIc_emb : ∀ k : Fin p,
      Iᶜ.orderEmbOfFin (k := p) (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega) k =
        ⟨d + k.val, by omega⟩ := orderEmb_eq_add Iᶜ _ hdm (fun i ↦ by simp [I])
  have hJ_emb : ∀ k : Fin p, J.orderEmbOfFin hJ k = ⟨d + k.val, by omega⟩ :=
    orderEmb_eq_add J hJ hdm (fun j ↦ by simp [J])
  have hI_emb : ∀ k : Fin d, I.orderEmbOfFin hI k = Fin.castLE (by omega) k :=
    orderEmb_eq_castLE I hI (by omega) (fun i ↦ by simp [I])
  have hJc_emb : ∀ k : Fin d,
      Jᶜ.orderEmbOfFin (k := d) (by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega) k =
        Fin.castLE (by omega) k :=
    orderEmb_eq_castLE Jᶜ _ (by omega) (fun j ↦ by simp [J])
  have hbot :
      (A.submatrix (Iᶜ.orderEmbOfFin (k := p)
          (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega))
        (J.orderEmbOfFin hJ)).det =
        (Matrix.of fun i j : Fin p ↦ h ((L i : ℤ) - (j : ℕ))).det := by
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, hIc_emb, hJ_emb, A, Matrix.of_apply, padSeq_apply,
      show ¬ d + (i : ℕ) < M - p from by omega, dite_false]
    rw [show (⟨d + (i : ℕ) - (M - p), by omega⟩ : Fin p) = i from Fin.ext (by dsimp; omega)]
    congr 1; omega
  have htop :
      (A.submatrix (I.orderEmbOfFin hI)
        (Jᶜ.orderEmbOfFin (k := d)
          (by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega))).det = 1 := by
    let T : Matrix (Fin d) (Fin d) R := A.submatrix (I.orderEmbOfFin hI)
      (Jᶜ.orderEmbOfFin (k := d) (by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega))
    have htri : T.IsLowerTriangular := fun i j (hij : i < j) ↦ by
      simp only [T, Matrix.submatrix_apply, hI_emb, hJc_emb, Fin.val_castLE, A, Matrix.of_apply,
        padSeq_apply, show (i : ℕ) < M - p from by omega, dite_true]
      exact hneg _ (by have : (i : ℕ) < (j : ℕ) := hij; omega)
    rw [show (A.submatrix _ _).det = T.det from rfl, Matrix.det_of_isLowerTriangular T htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [T, Matrix.submatrix_apply, hI_emb, hJc_emb, Fin.val_castLE, A, Matrix.of_apply,
      padSeq_apply, show (i : ℕ) < M - p from by omega, dite_true, sub_self, hzero]
  rw [hbot, htop, mul_one]

/-- Concrete Section 2 example (`sigma25-080.tex`, line 130):
`S_{1,3} = S_{0,2,4} = -S_{4,2,0} = -S_{3,1} = -S_{0,1,5,3}`. -/
theorem schurSeq_example_13 {R : Type*} [CommRing R] (h : ℤ → R)
    (hzero : h 0 = 1) (hneg : ∀ k : ℤ, k < 0 → h k = 0) :
    seqSkewDet h ![1, 3] (Fin.elim0 : Fin 0 → ℕ) =
      seqSkewDet h ![0, 2, 4] (Fin.elim0 : Fin 0 → ℕ) ∧
    seqSkewDet h ![0, 2, 4] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![4, 2, 0] (Fin.elim0 : Fin 0 → ℕ) ∧
    -seqSkewDet h ![4, 2, 0] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![3, 1] (Fin.elim0 : Fin 0 → ℕ) ∧
    -seqSkewDet h ![3, 1] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![0, 1, 5, 3] (Fin.elim0 : Fin 0 → ℕ) := by
  have hpad1 : padSeq 3 (by omega) (![1, 3] : Fin 2 → ℕ) = ![0, 2, 4] := by
    ext j; fin_cases j <;> rfl
  have hpad2 : padSeq 4 (by omega) (![3, 1] : Fin 2 → ℕ) = ![0, 1, 5, 3] := by
    ext j; fin_cases j <;> rfl
  have h1 : seqSkewDet h ![1, 3] (Fin.elim0 : Fin 0 → ℕ) =
      seqSkewDet h ![0, 2, 4] (Fin.elim0 : Fin 0 → ℕ) := by
    rw [← hpad1, seqSkewDet_pad_elim0 h hzero hneg]
  have hperm3 : (![4, 2, 0] : Fin 3 → ℕ) = (![0, 2, 4] : Fin 3 → ℕ) ∘ Equiv.swap 0 2 := by
    ext j; fin_cases j <;> rfl
  have h2 : seqSkewDet h ![0, 2, 4] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![4, 2, 0] (Fin.elim0 : Fin 0 → ℕ) := by
    rw [hperm3, seqSkewDet_comp_perm_left, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    simp
  have hperm2 : (![3, 1] : Fin 2 → ℕ) = (![1, 3] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 := by
    ext j; fin_cases j <;> rfl
  have h3 : -seqSkewDet h ![4, 2, 0] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![3, 1] (Fin.elim0 : Fin 0 → ℕ) := by
    rw [← h2, ← h1, hperm2, seqSkewDet_comp_perm_left,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have h4 : -seqSkewDet h ![3, 1] (Fin.elim0 : Fin 0 → ℕ) =
      -seqSkewDet h ![0, 1, 5, 3] (Fin.elim0 : Fin 0 → ℕ) := by
    rw [← hpad2, seqSkewDet_pad_elim0 h hzero hneg]
  exact ⟨h1, h2, h3, h4⟩

/-! ### 2. Jacobi--Trudi bridge to `TauCeti.diagramSchurPoly` and `TauCeti.schurPoly` -/

/-- For any Young diagram `μ` with at most `r` rows (`μ.colLen 0 ≤ r`), evaluating `seqSkewDet`
on the reversed beta-numbers `L j = μ.betaNumber r (r - 1 - j)` and complete homogeneous
symmetric polynomials `TauCeti.hsymmInt (Fin N) R` yields `TauCeti.diagramSchurPoly N R μ`. -/
theorem seqSkewDet_betaNumber_eq_diagramSchurPoly (N : ℕ) (R : Type*) [CommRing R]
    (μ : YoungDiagram) {r : ℕ} (hr : μ.colLen 0 ≤ r) :
    seqSkewDet (TauCeti.hsymmInt (Fin N) R)
        (fun j : Fin r ↦ μ.betaNumber r (r - 1 - (j : ℕ))) (Fin.elim0 : Fin 0 → ℕ) =
      TauCeti.diagramSchurPoly N R μ := by
  rw [seqSkewDet_elim0_right, TauCeti.diagramSchurPoly_eq_det_hsymmInt N μ hr,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 2; ext i j
  rcases r with _ | r'
  · exact Fin.elim0 i
  have hi : (i : ℕ) ≤ r' := Nat.le_of_lt_succ i.isLt
  have hj : (j : ℕ) ≤ r' := Nat.le_of_lt_succ j.isLt
  have hrow : r' + 1 - 1 - (r' + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
  have h3 : r' + 1 - 1 - (i : ℕ) = r' - (i : ℕ) := by omega
  have h4 : r' + 1 - ((j : ℕ) + 1) = r' - (j : ℕ) := by omega
  have hci : ((r' - (i : ℕ) : ℕ) : ℤ) = (r' : ℤ) - (i : ℕ) := Nat.cast_sub hi
  have hcj : ((r' - (j : ℕ) : ℕ) : ℤ) = (r' : ℤ) - (j : ℕ) := Nat.cast_sub hj
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev,
    YoungDiagram.betaNumber_def, Nat.cast_add]
  rw [hrow, h3, h4, hci, hcj]
  congr 1
  ring_nf

/-- Every strictly increasing sequence `L : Fin r → ℕ` corresponds to a Young diagram `μ` with
at most `r` rows (`L j = μ.betaNumber r (r - 1 - j)`) such that `seqSkewDet` on
`TauCeti.hsymmInt (Fin N) R` equals `TauCeti.diagramSchurPoly N R μ`. -/
theorem seqSkewDet_eq_diagramSchurPoly_of_strictMono (N : ℕ) (R : Type*) [CommRing R]
    {r : ℕ} {L : Fin r → ℕ} (hL : StrictMono L) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧
      (∀ j : Fin r, L j = μ.betaNumber r (r - 1 - (j : ℕ))) ∧
      seqSkewDet (TauCeti.hsymmInt (Fin N) R) L (Fin.elim0 : Fin 0 → ℕ) =
        TauCeti.diagramSchurPoly N R μ := by
  rcases r with _ | r'
  · refine ⟨⊥, by simp, fun j ↦ Fin.elim0 j, ?_⟩
    rw [seqSkewDet_elim0_right, TauCeti.diagramSchurPoly_eq_det_hsymmInt N ⊥ (by simp)]
    congr 1; ext i; exact Fin.elim0 i
  let η : Fin (r' + 1) → ℕ := fun j ↦ L ⟨r' - (j : ℕ), by have := j.isLt; omega⟩
  have hη : StrictAnti η := fun a b hab ↦ by
    have ha : (a : ℕ) ≤ r' := Nat.le_of_lt_succ a.isLt
    have hb : (b : ℕ) ≤ r' := Nat.le_of_lt_succ b.isLt
    have hab' : (a : ℕ) < (b : ℕ) := hab
    exact hL (Fin.lt_def.mpr (by simp only; omega))
  obtain ⟨μ, hμr, hμη⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hη
  have hL_eq : ∀ j : Fin (r' + 1), L j = μ.betaNumber (r' + 1) (r' - (j : ℕ)) := fun j ↦ by
    have hj : (j : ℕ) ≤ r' := Nat.le_of_lt_succ j.isLt
    have h1 := hμη ⟨r' - (j : ℕ), by omega⟩
    have hidx : (⟨r' - (r' - (j : ℕ)), by omega⟩ : Fin (r' + 1)) = j := Fin.ext (by dsimp; omega)
    dsimp only [η] at h1
    rw [hidx] at h1
    exact h1.symm
  refine ⟨μ, hμr, hL_eq, ?_⟩
  have hfun : L = fun j : Fin (r' + 1) ↦ μ.betaNumber (r' + 1) (r' - (j : ℕ)) := funext hL_eq
  rw [hfun]
  exact seqSkewDet_betaNumber_eq_diagramSchurPoly N R μ hμr

/-- Partition version of `seqSkewDet_betaNumber_eq_diagramSchurPoly` in any finite alphabet `σ`. -/
theorem seqSkewDet_betaNumber_eq_schurPoly {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {m : ℕ} (μ : m.Partition) {r : ℕ} (hr : μ.parts.card ≤ r) :
    seqSkewDet (TauCeti.hsymmInt σ R)
        (fun j : Fin r ↦ (YoungDiagram.ofPartition μ).betaNumber r (r - 1 - (j : ℕ)))
        (Fin.elim0 : Fin 0 → ℕ) =
      TauCeti.schurPoly σ R μ := by
  rw [seqSkewDet_elim0_right, TauCeti.schurPoly_eq_det_hsymmInt μ hr,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 2; ext i j
  rcases r with _ | r'
  · exact Fin.elim0 i
  have hi : (i : ℕ) ≤ r' := Nat.le_of_lt_succ i.isLt
  have hj : (j : ℕ) ≤ r' := Nat.le_of_lt_succ j.isLt
  have hrow : r' + 1 - 1 - (r' + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
  have h3 : r' + 1 - 1 - (i : ℕ) = r' - (i : ℕ) := by omega
  have h4 : r' + 1 - ((j : ℕ) + 1) = r' - (j : ℕ) := by omega
  have hci : ((r' - (i : ℕ) : ℕ) : ℤ) = (r' : ℤ) - (i : ℕ) := Nat.cast_sub hi
  have hcj : ((r' - (j : ℕ) : ℕ) : ℤ) = (r' : ℤ) - (j : ℕ) := Nat.cast_sub hj
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev,
    YoungDiagram.betaNumber_def, Nat.cast_add]
  rw [hrow, h3, h4, hci, hcj]
  congr 1
  ring_nf

/-! ### 3. Hook skew determinants and alternating bilinear hook sums -/

/-- Skew determinant `S_{L / R}` where `R` is empty (`a = 0`) or hook `(a, 1^b)` (`1 ≤ a`). -/
noncomputable def seqSkewHook {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) (a b : ℕ) : R :=
  if a = 0 then seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) else seqSkewDet h L (hookSeq a b)

/-- Defining equation for `seqSkewHook`. -/
theorem seqSkewHook_def {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) (a b : ℕ) :
    seqSkewHook h L a b =
      if a = 0 then seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) else seqSkewDet h L (hookSeq a b) :=
  rfl

@[simp]
theorem seqSkewHook_zero {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ} (L : Fin p → ℕ) (b : ℕ) :
    seqSkewHook h L 0 b = seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) := by simp [seqSkewHook_def]

theorem seqSkewHook_of_ne_zero {R : Type*} [CommRing R] (h : ℤ → R) {p : ℕ}
    (L : Fin p → ℕ) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    seqSkewHook h L a b = seqSkewDet h L (hookSeq a b) := by rw [seqSkewHook_def, ite_eq_right ha]

theorem seqSkewHook_eq_seqSkewDet_hookColSeq {R : Type*} [CommRing R] (h : ℤ → R)
    {p : ℕ} (L : Fin p → ℕ) {a b : ℕ} (hcond : a = 0 ∨ b < p) :
    seqSkewHook h L a b = seqSkewDet h L (hookColSeq p a b) := by
  have heq_zero :
      seqSkewDet h L (Fin.elim0 : Fin 0 → ℕ) = seqSkewDet h L (Fin.val : Fin p → ℕ) := by
    rw [seqSkewDet_def, seqSkewDet_eq_det,
      ← Matrix.det_submatrix_equiv_self (finCongr (Nat.max_zero p)).symm]
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rw [padSeq_congr_len (Nat.max_zero p) (le_max_left p 0) le_rfl,
      padSeq_congr_len (Nat.max_zero p) (le_max_right p 0) (Nat.zero_le p), padSeq_self,
      padSeq_elim0]
  rcases hcond with rfl | hb
  · rw [seqSkewHook_zero, hookColSeq_zero_left, heq_zero]
  · by_cases ha : a = 0
    · subst ha; rw [seqSkewHook_zero, hookColSeq_zero_left, heq_zero]
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
      have hmax : max p (b + 1) = p := Nat.max_eq_left (by omega)
      rw [seqSkewHook_of_ne_zero h L ha b, seqSkewDet_def, seqSkewDet_eq_det,
        ← Matrix.det_submatrix_equiv_self (finCongr hmax).symm]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      rw [padSeq_congr_len hmax (le_max_left p (b + 1)) le_rfl,
        padSeq_congr_len hmax (le_max_right p (b + 1)) (by omega), padSeq_self,
        padSeq_hookSeq_eq_hookColSeq ha1 hb]

theorem seqSkewHook_eq_zero_of_le {R : Type*} [CommRing R] (h : ℤ → R)
    (hneg : ∀ k : ℤ, k < 0 → h k = 0) {p : ℕ} (L : Fin p → ℕ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : p ≤ b) :
    seqSkewHook h L a b = 0 := by
  rw [seqSkewHook_of_ne_zero h L (by omega) b, seqSkewDet_def]
  have hmax : max p (b + 1) = b + 1 := Nat.max_eq_right (by omega)
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j ↦ ?_
  simp only [Matrix.of_apply]
  have h0 : (0 : ℕ) < max p (b + 1) - p := by omega
  have hL0 : padSeq (max p (b + 1)) (le_max_left p (b + 1)) L ⟨0, by omega⟩ = 0 := by
    simp [padSeq_apply, h0]
  have hjR : padSeq (max p (b + 1)) (le_max_right p (b + 1)) (hookSeq a b) j =
      hookSeq a b (finCongr hmax j) := by
    have hsub : max p (b + 1) - (b + 1) = 0 := by omega
    simp only [padSeq_apply, hsub, Nat.not_lt_zero, dite_false, Nat.sub_zero, add_zero]; rfl
  rw [hL0, hjR]
  exact hneg _ (by have := hookSeq_pos ha b (finCongr hmax j); omega)

/-- The alternating bilinear skew-Schur sum `ξ(g₁, g₂)` for `K : Fin (n - 1) → ℕ` and
`L : Fin (n + m + 1) → ℕ`, with `g₁` encoded by `(a, b)` and `g₂` encoded by `(c, d)`. -/
noncomputable def xiHookSum {R : Type*} [CommRing R] (h : ℤ → R) {n m : ℕ}
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (a b c d : ℕ) : R :=
  ∑ i : Fin (n + m + 1),
    (-1 : R) ^ (i : ℕ) * seqSkewHook h (Fin.snoc K (L i)) a b *
      seqSkewHook h (L ∘ i.succAbove) c d

/-- Defining equation for `xiHookSum`. -/
theorem xiHookSum_def {R : Type*} [CommRing R] (h : ℤ → R) {n m : ℕ}
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (a b c d : ℕ) :
    xiHookSum h K L a b c d =
      ∑ i : Fin (n + m + 1),
        (-1 : R) ^ (i : ℕ) * seqSkewHook h (Fin.snoc K (L i)) a b *
          seqSkewHook h (L ∘ i.succAbove) c d := rfl

theorem xiHookSum_eq_zero_of_left_le {R : Type*} [CommRing R] (h : ℤ → R)
    (hneg : ∀ k : ℤ, k < 0 → h k = 0) {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : n ≤ b) (c d : ℕ) : xiHookSum h K L a b c d = 0 := by
  rw [xiHookSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [seqSkewHook_eq_zero_of_le h hneg (Fin.snoc K (L i)) ha (by omega), mul_zero, zero_mul]

theorem xiHookSum_eq_zero_of_right_le {R : Type*} [CommRing R] (h : ℤ → R)
    (hneg : ∀ k : ℤ, k < 0 → h k = 0) {n m : ℕ}
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (a b : ℕ)
    {c d : ℕ} (hc : 1 ≤ c) (hd : n + m ≤ d) : xiHookSum h K L a b c d = 0 := by
  rw [xiHookSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [seqSkewHook_eq_zero_of_le h hneg (L ∘ i.succAbove) hc hd, mul_zero]

end Sequences

/-! ### 4. The `(2 * (n' + 1) + m)` block matrix, bilinear identity, and Laplace reduction -/

section BlockMatrix

variable {R : Type*} [CommRing R]

/-- The `(2 * (n' + 1) + m) × (2 * (n' + 1) + m)` block matrix whose determinant computes the
alternating bilinear sum `ξ` for arbitrary column sequences `r : Fin (n' + 1) → ℕ` and
`w : Fin (n' + 1 + m) → ℕ`. -/
def hookBlockMatrix {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ) (L : Fin (n' + 1 + m + 1) → ℕ)
    (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    Matrix (Fin (2 * (n' + 1) + m)) (Fin (2 * (n' + 1) + m)) R :=
  Matrix.of fun (i j : Fin (2 * (n' + 1) + m)) ↦
    if hi : (i : ℕ) < n' then
      if hj : (j : ℕ) < n' + 1 then h ((K ⟨i.val, hi⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ)) else 0
    else
      if hj : (j : ℕ) < n' + 1 then
        h ((L ⟨i.val - n', by omega⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ))
      else h ((L ⟨i.val - n', by omega⟩ : ℤ) - (w ⟨j.val - (n' + 1), by omega⟩ : ℤ))

/-- Defining equation for `hookBlockMatrix`. -/
theorem hookBlockMatrix_def {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockMatrix h K L r w =
      Matrix.of fun (i j : Fin (2 * (n' + 1) + m)) ↦
        if hi : (i : ℕ) < n' then
          if hj : (j : ℕ) < n' + 1 then h ((K ⟨i.val, hi⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ)) else 0
        else
          if hj : (j : ℕ) < n' + 1 then
            h ((L ⟨i.val - n', by omega⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ))
          else h ((L ⟨i.val - n', by omega⟩ : ℤ) - (w ⟨j.val - (n' + 1), by omega⟩ : ℤ)) := rfl

/-- Evaluation formula for `hookBlockMatrix`. -/
@[simp, grind =]
theorem hookBlockMatrix_apply {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ)
    (i j : Fin (2 * (n' + 1) + m)) :
    hookBlockMatrix h K L r w i j =
      if hi : (i : ℕ) < n' then
        if hj : (j : ℕ) < n' + 1 then h ((K ⟨i.val, hi⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ)) else 0
      else
        if hj : (j : ℕ) < n' + 1 then
          h ((L ⟨i.val - n', by omega⟩ : ℤ) - (r ⟨j.val, hj⟩ : ℤ))
        else h ((L ⟨i.val - n', by omega⟩ : ℤ) - (w ⟨j.val - (n' + 1), by omega⟩ : ℤ)) := rfl

/-- Determinant of `hookBlockMatrix`. -/
noncomputable def hookBlockDet {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) : R :=
  (hookBlockMatrix h K L r w).det

/-- Defining equation for `hookBlockDet`. -/
theorem hookBlockDet_def {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockDet h K L r w = (hookBlockMatrix h K L r w).det := rfl

private lemma det_submatrix_finCongr {m k : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (hm : m = k) :
    (M.submatrix (finCongr hm.symm) (finCongr hm.symm)).det = M.det := by
  subst hm; simp

private lemma orderEmbOfFin_finCongr {α : Type*} [LinearOrder α]
    (s : Finset α) {m k : ℕ} {hm : s.card = m} {hk : s.card = k} (hmk : m = k) (j : Fin k) :
    s.orderEmbOfFin hm (finCongr hmk.symm j) = s.orderEmbOfFin hk j := by
  have h := Finset.orderEmbOfFin_unique' hk
    (f := OrderEmbedding.ofStrictMono (fun i ↦ s.orderEmbOfFin hm (finCongr hmk.symm i))
      (fun _ _ hab ↦ (s.orderEmbOfFin hm).strictMono (by simpa using hab)))
    (fun x ↦ Finset.orderEmbOfFin_mem s hm _)
  exact congrFun (congrArg DFunLike.coe h.symm) j

private lemma submatrix_orderEmbOfFin_finCongr {α : Type*} [LinearOrder α] {R : Type*}
    (A : Matrix α α R) (s t : Finset α) {m k : ℕ}
    {hm₁ : s.card = m} {hm₂ : t.card = m} {hk₁ : s.card = k} {hk₂ : t.card = k}
    (hmk : m = k) :
    (A.submatrix (s.orderEmbOfFin hm₁) (t.orderEmbOfFin hm₂)).submatrix
      (finCongr hmk.symm) (finCongr hmk.symm) =
    A.submatrix (s.orderEmbOfFin hk₁) (t.orderEmbOfFin hk₂) := by
  ext a b
  dsimp only [Matrix.submatrix_apply]
  rw [orderEmbOfFin_finCongr _ hmk, orderEmbOfFin_finCongr _ hmk]

/-- **Block-determinant bilinear identity** (`\eqref{skewplu}`) for arbitrary column sequences `r`
and `w` and arbitrary `h : ℤ → R`. -/
theorem xi_eq_hookBlockDet {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    ∑ i : Fin (n' + 1 + m + 1),
      (-1 : R) ^ (i : ℕ) * seqSkewDet h (Fin.snoc K (L i)) r *
        seqSkewDet h (L ∘ i.succAbove) w =
      hookBlockDet h K L r w := by
  classical
  let N := 2 * (n' + 1) + m
  let A := hookBlockMatrix h K L r w
  let H : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ n' + 1 ≤ (j : ℕ))
  let T : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ n' ≤ (i : ℕ))
  let embT : Fin (n' + 1 + m + 1) ↪o Fin N := finOrdEmb (fun t ↦ ⟨n' + t.val, by omega⟩)
    (fun a b hab ↦ Fin.lt_def.mpr (by have : (a : ℕ) < (b : ℕ) := hab; simp; omega))
  have hH : H.card = n' + 1 + m := by
    rw [card_filter_ge_eq (N := N) (k := n' + 1) (by dsimp [N]; omega)]; dsimp [N]; omega
  have hT : T.card = n' + 1 + m + 1 := by
    rw [card_filter_ge_eq (N := N) (k := n') (by dsimp [N]; omega)]; dsimp [N]; omega
  have hH_emb : ∀ t : Fin (n' + 1 + m), H.orderEmbOfFin hH t = ⟨n' + 1 + t.val, by omega⟩ :=
    orderEmb_eq_add H hH (by dsimp [N]; omega) (fun j ↦ by simp [H])
  have hHc_emb : ∀ j : Fin (n' + 1),
      Hᶜ.orderEmbOfFin (k := n' + 1) (by rw [Finset.card_compl, Fintype.card_fin, hH]; omega) j =
        Fin.castLE (by dsimp [N]; omega) j :=
    orderEmb_eq_castLE Hᶜ _ (by dsimp [N]; omega) (fun j ↦ by simp [H])
  have hzero : ∀ i ∉ T, ∀ j ∈ H, A i j = 0 := by
    intro i hi j hj
    simp only [T, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    simp only [A, hookBlockMatrix_apply, show (i : ℕ) < n' from by omega,
      show ¬ (j : ℕ) < n' + 1 from by omega, dite_true, dite_false]
  rw [hookBlockDet_def]
  change _ = A.det
  rw [Matrix.det_eq_neg_one_pow_columnMinorSum_of_forall_mem_iff_le A H hH
      (fun j ↦ by simp [H, N]; omega),
    Matrix.columnMinorSum_eq_sum_filter_subset A T H hH hzero]
  let sOfI (i : Fin (n' + 1 + m + 1)) : Set.powersetCard (Fin N) (n' + 1 + m) :=
    ⟨Finset.univ.image (fun k : Fin (n' + 1 + m) ↦ embT (i.succAbove k)),
      Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_image_of_injective _ (fun _ _ hab ↦
          Fin.succAbove_right_injective (embT.injective hab)), Finset.card_fin])⟩
  have hembT (t : Fin (n' + 1 + m + 1)) : embT t = ⟨n' + t.val, by omega⟩ := rfl
  have hsOfI_sub (i : Fin (n' + 1 + m + 1)) : (sOfI i).val ⊆ T := by
    intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; simp [T, hembT]
  have hsOfI_inj : Function.Injective sOfI := by
    intro i₁ i₂ h12
    have hmem : embT i₁ ∉ (sOfI i₁).val := by
      simp only [sOfI, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk ↦ Fin.succAbove_ne i₁ k (embT.injective hk)
    rw [h12] at hmem; by_contra hne
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    exact hmem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg embT hk⟩)
  rw [Finset.smul_sum]
  refine Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter (fun s : Set.powersetCard (Fin N) (n' + 1 + m) ↦ s.val ⊆ T))
    (f := fun i : Fin (n' + 1 + m + 1) ↦
      (-1 : R) ^ (i : ℕ) * seqSkewDet h (Fin.snoc K (L i)) r * seqSkewDet h (L ∘ i.succAbove) w)
    (fun (i : Fin (n' + 1 + m + 1)) _ ↦ sOfI i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsOfI_sub i⟩)
    (fun _ _ _ _ h12 ↦ hsOfI_inj h12) ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hcard_diff : (T \ s.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, hT, s.prop]; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_diff
    have hxT : x ∈ T := Finset.sdiff_subset (hx ▸ Finset.mem_singleton_self x)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
    let i : Fin (n' + 1 + m + 1) := ⟨x.val - n', by omega⟩
    have hxi : embT i = x := Fin.ext (by simp only [hembT, i]; omega)
    refine ⟨i, Finset.mem_univ _, Subtype.ext (Finset.eq_of_subset_of_card_le ?_
      (by rw [s.prop, (sOfI i).prop]))⟩
    intro y hy; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy; by_contra hys
    have hmem : embT (i.succAbove k) ∈ T \ s.val :=
      Finset.mem_sdiff.mpr ⟨by simp [T, hembT], hys⟩
    rw [hx, Finset.mem_singleton, ← hxi] at hmem
    exact Fin.succAbove_ne i k (embT.injective hmem)
  · intro i _
    let embS : Fin (n' + 1 + m) ↪o Fin N :=
      finOrdEmb (fun k ↦ embT (i.succAbove k)) (embT.strictMono.comp (Fin.strictMono_succAbove i))
    have hembS (k : Fin (n' + 1 + m)) : embS k = embT (i.succAbove k) := rfl
    have hS_emb : ∀ k, (sOfI i).val.orderEmbOfFin (sOfI i).prop k = embS k := fun k ↦
      congrFun (congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' (sOfI i).prop
        fun t ↦ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩).symm) k
    let fSc : Fin (n' + 1) → Fin N := fun j ↦
      if hj : (j : ℕ) < n' then ⟨j.val, by omega⟩ else embT i
    have hfSc : StrictMono fSc := fun j₁ j₂ hj ↦ by
      simp only [fSc, Fin.lt_def] at hj ⊢
      split_ifs <;> simp only [hembT] <;> omega
    have hSc_emb : ∀ j : Fin (n' + 1),
        (sOfI i).valᶜ.orderEmbOfFin (k := n' + 1)
          (by rw [Finset.card_compl, Fintype.card_fin, (sOfI i).prop]; omega) j =
          fSc j := fun j ↦ by
      refine congrFun (congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' _
        (f := finOrdEmb fSc hfSc) fun t ↦ ?_).symm) j
      have hfin_fSc : ∀ u : Fin (n' + 1), finOrdEmb fSc hfSc u = fSc u := fun _ ↦ rfl
      simp only [Finset.mem_compl, sOfI, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
        hfin_fSc, fSc]
      split_ifs with hj
      · exact fun k hk ↦ by
          have := congrArg Fin.val hk; simp [hembT] at this; omega
      · exact fun k hk ↦ Fin.succAbove_ne i k (embT.injective hk)
    have hbot_det :
        (A.submatrix ((sOfI i).val.orderEmbOfFin (sOfI i).prop) (H.orderEmbOfFin hH)).det =
          seqSkewDet h (L ∘ i.succAbove) w := by
      rw [seqSkewDet_eq_det]; congr 1; ext a b
      simp only [Matrix.submatrix_apply, hS_emb, hH_emb, A, hookBlockMatrix_apply,
        hembS, hembT, Matrix.of_apply, Function.comp_apply]
      have ha : ¬ n' + (i.succAbove a : ℕ) < n' := by omega
      have hb : ¬ n' + 1 + (b : ℕ) < n' + 1 := by omega
      simp only [ha, hb, dite_false]
      rw [show (⟨n' + (i.succAbove a : ℕ) - n', by omega⟩ : Fin (n' + 1 + m + 1)) =
            i.succAbove a from Fin.ext (by simp),
        show (⟨n' + 1 + (b : ℕ) - (n' + 1), by omega⟩ : Fin (n' + 1 + m)) = b from
          Fin.ext (by simp)]
    have htop_det :
        (A.submatrix
          ((sOfI i).valᶜ.orderEmbOfFin (k := N - (n' + 1 + m))
            (by rw [Finset.card_compl, Fintype.card_fin, (sOfI i).prop]))
          (Hᶜ.orderEmbOfFin (k := N - (n' + 1 + m))
            (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det =
          seqSkewDet h (Fin.snoc K (L i)) r := by
      rw [← det_submatrix_finCongr _ (show N - (n' + 1 + m) = n' + 1 by dsimp [N]; omega),
        submatrix_orderEmbOfFin_finCongr
          (hk₁ := by rw [Finset.card_compl, Fintype.card_fin, (sOfI i).prop]; omega)
          (hk₂ := by rw [Finset.card_compl, Fintype.card_fin, hH]; omega)
          (hmk := by dsimp [N]; omega),
        seqSkewDet_eq_det]
      congr 1; ext a b
      simp only [Matrix.submatrix_apply, hSc_emb, hHc_emb, A,
        hookBlockMatrix_apply, hembT, fSc, Matrix.of_apply, Fin.val_castLE]
      by_cases ha : (a : ℕ) < n'
      · simp only [ha, b.isLt, dite_true]
        conv_rhs => rw [show a = Fin.castSucc ⟨a.val, ha⟩ from Fin.ext rfl, Fin.snoc_castSucc]
      · simp only [ha, show ¬ n' + (i : ℕ) < n' from by omega, b.isLt, dite_false, dite_true]
        conv_rhs => rw [show a = Fin.last n' from Fin.ext (by simp; omega), Fin.snoc_last]
        rw [show (⟨n' + (i : ℕ) - n', by omega⟩ : Fin (n' + 1 + m + 1)) = i from Fin.ext (by simp)]
    rw [htop_det, hbot_det, smul_smul, mul_comm (seqSkewDet h (L ∘ i.succAbove) w),
      Set.powersetCard.sign_eq_neg_one_pow_sum]
    have hsum_s : ∑ x ∈ (sOfI i).val, (x : ℕ) =
        ∑ k : Fin (n' + 1 + m), (n' + (i.succAbove k : ℕ)) := by
      rw [show (sOfI i).val = Finset.univ.image (fun k : Fin (n' + 1 + m) ↦ embT (i.succAbove k))
        from rfl, Finset.sum_image fun _ _ _ _ hab ↦
          Fin.succAbove_right_injective (embT.injective hab)]
      simp [hembT]
    have hsum_compl := Fin.sum_univ_succAbove (fun t : Fin (n' + 1 + m + 1) ↦ n' + (t : ℕ)) i
    have hsum_all : ∑ t : Fin (n' + 1 + m + 1), (n' + (t : ℕ)) =
        (n' + 1 + m + 1) * n' + (∑ a : Fin (n' + 1 + m), (a : ℕ) + (n' + 1 + m)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
    have heven : Even ((n' + 1 + m) * (N - (n' + 1 + m)) +
        (∑ x ∈ (sOfI i).val, (x : ℕ) + ∑ a : Fin (n' + 1 + m), (a : ℕ)) + (i : ℕ)) := by
      rw [show N - (n' + 1 + m) = n' + 1 from by omega, hsum_s]
      have hmul : (n' + 1 + m) * (n' + 1) + (n' + 1 + m + 1) * n' + (n' + 1 + m) =
          2 * ((n' + 1 + m) * (n' + 1)) + n' := by ring
      exact ⟨(n' + 1 + m) * (n' + 1) + ∑ a : Fin (n' + 1 + m), (a : ℕ), by omega⟩
    rw [← pow_add, units_neg_one_pow_eq_of_even_add heven, Units.smul_def, zsmul_eq_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one, mul_assoc]

theorem xiHookSum_eq_hookBlockDet {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ}
    (hab : a = 0 ∨ b < n' + 1) (hcd : c = 0 ∨ d < n' + 1 + m) :
    xiHookSum (n := n' + 1) h K L a b c d =
      hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) := by
  rw [xiHookSum_def, ← xi_eq_hookBlockDet h K L
    (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqSkewHook_eq_seqSkewDet_hookColSeq h (Fin.snoc K (L i)) hab,
    seqSkewHook_eq_seqSkewDet_hookColSeq h (L ∘ i.succAbove) hcd]

/-- Top `n' × n'` minor obtained by removing column `q` from the left `n' + 1` columns. -/
noncomputable def seqTopMinor {n' : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (r : Fin (n' + 1) → ℕ) (q : Fin (n' + 1)) : R :=
  (Matrix.of fun (i j : Fin n') ↦ h ((K i : ℤ) - (r (q.succAbove j) : ℤ))).det

/-- Defining equation for `seqTopMinor`. -/
theorem seqTopMinor_def {n' : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (r : Fin (n' + 1) → ℕ) (q : Fin (n' + 1)) :
    seqTopMinor h K r q =
      (Matrix.of fun (i j : Fin n') ↦ h ((K i : ℤ) - (r (q.succAbove j) : ℤ))).det := rfl

/-- Bottom `(k + 1) × (k + 1)` minor obtained by prepending column `x` before `w : Fin k → ℕ`. -/
noncomputable def seqBotMinor {k : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ)
    (x : ℕ) (w : Fin k → ℕ) : R :=
  (Matrix.of fun (i j : Fin (k + 1)) ↦
    h ((L i : ℤ) - (Fin.cons (α := fun _ ↦ ℕ) (x : ℕ) w j : ℤ))).det

/-- Defining equation for `seqBotMinor`. -/
theorem seqBotMinor_def {k : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ) (x : ℕ) (w : Fin k → ℕ) :
    seqBotMinor h L x w =
      (Matrix.of fun (i j : Fin (k + 1)) ↦
        h ((L i : ℤ) - (Fin.cons (α := fun _ ↦ ℕ) (x : ℕ) w j : ℤ))).det := rfl

theorem seqBotMinor_eq_zero_of_mem_range {k : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ)
    {x : ℕ} {w : Fin k → ℕ} (hx : x ∈ Set.range w) : seqBotMinor h L x w = 0 := by
  obtain ⟨t, ht⟩ := hx
  rw [seqBotMinor_def]
  exact Matrix.det_zero_of_column_eq (i := (0 : Fin (k + 1))) (j := t.succ)
    (Fin.succ_ne_zero t).symm fun i ↦ by simp [Matrix.of_apply, ht]

theorem seqBotMinor_insertNth {k : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ)
    (p : Fin (k + 1)) (x : ℕ) (w : Fin k → ℕ) :
    seqBotMinor h L x w =
      (-1 : ℤˣ) ^ (p : ℕ) •
        (Matrix.of fun i j : Fin (k + 1) ↦
          h ((L i : ℤ) - (p.insertNth (α := fun _ ↦ ℕ) (x : ℕ) w j : ℤ))).det := by
  rw [seqBotMinor_def]
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦ h ((L i : ℤ) - (p.insertNth (α := fun _ ↦ ℕ) (x : ℕ) w j : ℤ))
  have hmat :
      Matrix.of (fun i j : Fin (k + 1) ↦
        h ((L i : ℤ) - (Fin.cons (α := fun _ ↦ ℕ) (x : ℕ) w j : ℤ))) =
        B.submatrix id p.cycleRange.symm := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]
    rw [Fin.insertNth_apply_cycleRange_symm]
  have hinv : p.cycleRange.symm = p.cycleRange⁻¹ := rfl
  rw [hmat, Matrix.det_permute', hinv, Equiv.Perm.sign_inv, Fin.sign_cycleRange,
    Units.smul_def, zsmul_eq_mul]

/-- Canonical top `n' × n'` minor for hook leg `b < n' + 1`. -/
noncomputable def canonTopMinor {n' : ℕ} (h : ℤ → R) (K : Fin n' → ℕ) (b : ℕ) : R :=
  seqTopMinor h K (hookColSeq (n' + 1) 1 b) (Fin.last n')

/-- Defining equation for `canonTopMinor`. -/
theorem canonTopMinor_def {n' : ℕ} (h : ℤ → R) (K : Fin n' → ℕ) (b : ℕ) :
    canonTopMinor h K b = seqTopMinor h K (hookColSeq (n' + 1) 1 b) (Fin.last n') := rfl

/-- Canonical bottom `(k + 1) × (k + 1)` minor with last column `(k - 1) + c`. -/
noncomputable def canonBotMinor {k : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ) (c : ℕ) : R :=
  (Matrix.of fun i j : Fin (k + 1) ↦
    h ((L i : ℤ) -
      (Fin.snoc (α := fun _ ↦ ℕ) (Fin.val : Fin k → ℕ) ((k - 1) + c : ℕ) j : ℤ))).det

theorem seqTopMinor_hookColSeq_last {n' a b : ℕ} (h : ℤ → R) (K : Fin n' → ℕ) (ha : 1 ≤ a) :
    seqTopMinor h K (hookColSeq (n' + 1) a b) (Fin.last n') = canonTopMinor h K b := by
  rw [canonTopMinor, seqTopMinor_def, seqTopMinor_def]; congr 1; ext i j
  simp only [Matrix.of_apply, Fin.succAbove_last]; rw [hookColSeq_castSucc_eq ha le_rfl j]

theorem insertNth_hookColSeq {k c d : ℕ} (hc : 1 ≤ c) (hd : d < k) :
    Fin.insertNth (α := fun _ ↦ ℕ) ⟨k - 1 - d, by omega⟩ (k - 1 - d : ℕ) (hookColSeq k c d) =
      Fin.snoc (α := fun _ ↦ ℕ) (Fin.val : Fin k → ℕ) ((k - 1) + c : ℕ) := by
  ext j; let p : Fin (k + 1) := ⟨k - 1 - d, by omega⟩
  change p.insertNth (α := fun _ ↦ ℕ) (k - 1 - d : ℕ) (hookColSeq k c d) j = _
  rcases lt_trichotomy j p with hlt | rfl | hgt
  · obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.mpr
      (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last p)))
    have htp : t.castSucc < p := ht ▸ hlt
    rw [← ht, Fin.snoc_castSucc, ← Fin.succAbove_of_castSucc_lt p t htp,
      Fin.insertNth_apply_succAbove, hookColSeq_apply, ite_eq_right (by omega : c ≠ 0),
      ite_eq_left (by simp only [Fin.lt_def, Fin.val_castSucc, p] at htp; omega)]
  · obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.mpr (show p ≠ Fin.last k from fun heq ↦ by
      have := congrArg Fin.val heq; simp [p] at this; omega)
    rw [Fin.insertNth_apply_same, ← ht, Fin.snoc_castSucc]
    have h1 := congrArg Fin.val ht; simp [p] at h1; omega
  · obtain ⟨t, ht⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le p) hgt))
    have htp : p ≤ t.castSucc := by rw [← ht] at hgt; exact Fin.le_castSucc_iff.mpr hgt
    by_cases hlast : (t : ℕ) = k - 1
    · have hsucc : t.succ = Fin.last k := Fin.ext (by simp [hlast]; omega)
      rw [← ht, hsucc, Fin.snoc_last, ← hsucc, ← Fin.succAbove_of_le_castSucc p t htp,
        Fin.insertNth_apply_succAbove, hookColSeq_last_val hc hlast]
    · have hne : t.succ ≠ Fin.last k := fun heq ↦ hlast (by
        have := congrArg Fin.val heq; simp at this; omega)
      obtain ⟨u, hu⟩ := Fin.exists_castSucc_eq.mpr hne
      rw [← ht, ← hu, Fin.snoc_castSucc, hu, ← Fin.succAbove_of_le_castSucc p t htp,
        Fin.insertNth_apply_succAbove, hookColSeq_apply, ite_eq_right (by omega : c ≠ 0),
        ite_eq_right (by simp only [Fin.le_def, Fin.val_castSucc, p] at htp; omega),
        ite_eq_left (by have := t.isLt; omega)]
      have h1 := congrArg Fin.val hu; simp at h1; omega

theorem seqBotMinor_hookColSeq_eq {k c d : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ)
    (hc : 1 ≤ c) (hd : d < k) :
    seqBotMinor h L (k - 1 - d) (hookColSeq k c d) =
      (-1 : ℤˣ) ^ (k - 1 - d) • canonBotMinor h L c := by
  let p : Fin (k + 1) := ⟨k - 1 - d, by omega⟩
  rw [seqBotMinor_insertNth h L p (k - 1 - d) (hookColSeq k c d),
    insertNth_hookColSeq hc hd, canonBotMinor]

theorem seqBotMinor_zero_eq {k c : ℕ} (h : ℤ → R) (L : Fin (k + 1) → ℕ) :
    seqBotMinor h L ((k - 1) + c) (hookColSeq k 0 0) = (-1 : ℤˣ) ^ k • canonBotMinor h L c := by
  rw [hookColSeq_zero_left, seqBotMinor_insertNth h L (Fin.last k) ((k - 1) + c) Fin.val,
    canonBotMinor, Fin.val_last]
  congr 2; ext i j; simp only [Matrix.of_apply]
  have hins :
      (Fin.last k).insertNth (α := fun _ ↦ ℕ) ((k - 1) + c : ℕ) (Fin.val : Fin k → ℕ) j =
      Fin.snoc (α := fun _ ↦ ℕ) (Fin.val : Fin k → ℕ) ((k - 1) + c : ℕ) j := by
    refine Fin.lastCases (by rw [Fin.insertNth_apply_same, Fin.snoc_last]) (fun t ↦ ?_) j
    rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove, Fin.succAbove_last, Fin.snoc_castSucc]
  rw [hins]

/-- First-`n'`-row Laplace expansion of `hookBlockDet` split into the lower `n'` column
deletions `hookBlockLowerPart` and the last column deletion `hookBlockLastPart`. -/
noncomputable def hookBlockLowerPart {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) : R :=
  ∑ q : Fin n',
    (-1 : ℤˣ) ^ (n' - (q : ℕ)) • (seqTopMinor h K r q.castSucc * seqBotMinor h L (r q.castSucc) w)

/-- Defining equation for `hookBlockLowerPart`. -/
theorem hookBlockLowerPart_def {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockLowerPart h K L r w =
      ∑ q : Fin n',
        (-1 : ℤˣ) ^ (n' - (q : ℕ)) •
          (seqTopMinor h K r q.castSucc * seqBotMinor h L (r q.castSucc) w) := rfl

/-- Contribution of deleting column `n'` in the first-`n'`-row Laplace expansion. -/
noncomputable def hookBlockLastPart {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) : R :=
  seqTopMinor h K r (Fin.last n') * seqBotMinor h L (r (Fin.last n')) w

/-- Defining equation for `hookBlockLastPart`. -/
theorem hookBlockLastPart_def {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockLastPart h K L r w =
      seqTopMinor h K r (Fin.last n') * seqBotMinor h L (r (Fin.last n')) w := rfl

theorem hookBlockDet_succ_eq_sum {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockDet h K L r w = hookBlockLowerPart h K L r w + hookBlockLastPart h K L r w := by
  classical
  let N := 2 * (n' + 1) + m
  let A := hookBlockMatrix h K L r w
  let H : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < n')
  let T : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < n' + 1)
  have hH : H.card = n' := card_filter_lt_eq (N := N) (k := n') (by dsimp [N]; omega)
  have hT : T.card = n' + 1 := card_filter_lt_eq (N := N) (k := n' + 1) (by dsimp [N]; omega)
  have hH_emb : ∀ i : Fin n', H.orderEmbOfFin hH i = Fin.castLE (by dsimp [N]; omega) i :=
    orderEmb_eq_castLE H hH (by dsimp [N]; omega) (fun i ↦ by simp [H])
  have hHc_emb : ∀ i : Fin (n' + 1 + m + 1),
      Hᶜ.orderEmbOfFin (k := n' + 1 + m + 1)
        (by rw [Finset.card_compl, Fintype.card_fin, hH]; omega) i = ⟨n' + i.val, by omega⟩ :=
    orderEmb_eq_add Hᶜ _ (by dsimp [N]; omega) (fun i ↦ by simp [H])
  have hzero : ∀ i ∈ H, ∀ j ∉ T, A i j = 0 := by
    intro i hi j hj
    simp only [H, T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
    simp only [A, hookBlockMatrix_apply, hi, show ¬ (j : ℕ) < n' + 1 from by omega, dite_true,
      dite_false]
  rw [hookBlockDet_def]
  change A.det = _
  rw [Matrix.det_eq_rowMinorSum_of_forall_mem_iff_lt A H hH (fun i ↦ by simp [H]),
    Matrix.rowMinorSum_eq_sum_filter_subset A T H hH hzero]
  let sOfQ (q : Fin (n' + 1)) : Set.powersetCard (Fin N) n' :=
    ⟨Finset.univ.image (fun j : Fin n' ↦ Fin.castLE (by dsimp [N]; omega) (q.succAbove j)),
      Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_image_of_injective _ (fun _ _ hab ↦
          Fin.succAbove_right_injective (Fin.castLE_injective (by dsimp [N]; omega) hab)),
          Finset.card_fin])⟩
  have hsOfQ_sub (q : Fin (n' + 1)) : (sOfQ q).val ⊆ T := by
    intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; simp [T]; omega
  have hsOfQ_inj : Function.Injective sOfQ := by
    intro q₁ q₂ h12
    have hmem : Fin.castLE (by dsimp [N]; omega) q₁ ∉ (sOfQ q₁).val := by
      simp only [sOfQ, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j hj ↦ Fin.succAbove_ne q₁ j (Fin.castLE_injective (by dsimp [N]; omega) hj)
    rw [h12] at hmem; by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    exact hmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg (Fin.castLE _) hj⟩)
  refine (Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter (fun s : Set.powersetCard (Fin N) n' ↦ s.val ⊆ T))
    (f := fun q : Fin (n' + 1) ↦
      (-1 : ℤˣ) ^ (n' - (q : ℕ)) • (seqTopMinor h K r q * seqBotMinor h L (r q) w))
    (fun (q : Fin (n' + 1)) _ ↦ sOfQ q)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsOfQ_sub q⟩)
    (fun _ _ _ _ h12 ↦ hsOfQ_inj h12) ?_ ?_).symm.trans ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hdiff : (T \ s.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, hT, s.prop]; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hxT : x ∈ T := Finset.sdiff_subset (hx ▸ Finset.mem_singleton_self x)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
    let q : Fin (n' + 1) := ⟨x.val, hxT⟩
    refine ⟨q, Finset.mem_univ _, Subtype.ext (Finset.eq_of_subset_of_card_le ?_
      (by rw [s.prop, (sOfQ q).prop]))⟩
    intro y hy; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; by_contra hys
    have hmem : Fin.castLE (by dsimp [N]; omega) (q.succAbove j) ∈ T \ s.val :=
      Finset.mem_sdiff.mpr ⟨by simp [T]; omega, hys⟩
    rw [hx, Finset.mem_singleton] at hmem
    exact Fin.succAbove_ne q j (Fin.castLE_injective (by dsimp [N]; omega) hmem)
  · intro q _
    let embS : Fin n' ↪o Fin N :=
      finOrdEmb (fun j ↦ Fin.castLE (by dsimp [N]; omega) (q.succAbove j))
        (fun _ _ hab ↦ Fin.lt_def.mpr (by simpa [Fin.succAbove_lt_succAbove_iff] using hab))
    have hembS (j : Fin n') : embS j = Fin.castLE (by dsimp [N]; omega) (q.succAbove j) := rfl
    have hS_emb : ∀ j, (sOfQ q).val.orderEmbOfFin (sOfQ q).prop j = embS j := fun j ↦
      congrFun (congrArg DFunLike.coe
        (Finset.orderEmbOfFin_unique' (sOfQ q).prop
          fun t ↦ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩).symm) j
    let fSc : Fin (n' + 1 + m + 1) → Fin N :=
      Fin.cases (Fin.castLE (by dsimp [N]; omega) q) (fun t ↦ ⟨n' + 1 + t.val, by omega⟩)
    have hfSc : StrictMono fSc := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b' => simp [fSc, Fin.lt_def]; omega
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b' =>
          simp only [fSc, Fin.cases_succ, Fin.lt_def]
          have : a' < b' := Fin.succ_lt_succ_iff.mp hab; omega
    have hSc_emb : ∀ j : Fin (n' + 1 + m + 1),
        (sOfQ q).valᶜ.orderEmbOfFin (k := n' + 1 + m + 1)
          (by rw [Finset.card_compl, Fintype.card_fin, (sOfQ q).prop]; omega)
          j = fSc j := fun j ↦ by
      refine congrFun (congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' _
        (f := finOrdEmb fSc hfSc) fun t ↦ ?_).symm) j
      have hfin_fSc : ∀ u : Fin (n' + 1 + m + 1), finOrdEmb fSc hfSc u = fSc u := fun _ ↦ rfl
      simp only [Finset.mem_compl, sOfQ, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
        hfin_fSc, fSc]
      refine Fin.cases (fun k hk ↦ Fin.succAbove_ne q k (Fin.castLE_injective _ hk))
        (fun t k hk ↦ by have := congrArg Fin.val hk; simp at this; omega) t
    have htop :
        (A.submatrix (H.orderEmbOfFin hH)
          ((sOfQ q).val.orderEmbOfFin (sOfQ q).prop)).det =
          seqTopMinor h K r q := by
      rw [seqTopMinor_def]; congr 1; ext i j
      simp only [Matrix.submatrix_apply, hH_emb, hS_emb, A, hookBlockMatrix_apply,
        hembS, Matrix.of_apply, Fin.val_castLE, i.isLt, (q.succAbove j).isLt, dite_true]
    have hbot :
        (A.submatrix
          (Hᶜ.orderEmbOfFin (k := N - n')
            (by rw [Finset.card_compl, Fintype.card_fin, hH]))
          ((sOfQ q).valᶜ.orderEmbOfFin (k := N - n')
            (by rw [Finset.card_compl, Fintype.card_fin, (sOfQ q).prop]))).det =
          seqBotMinor h L (r q) w := by
      rw [← det_submatrix_finCongr _ (show N - n' = n' + 1 + m + 1 by dsimp [N]; omega),
        submatrix_orderEmbOfFin_finCongr
          (hk₁ := by rw [Finset.card_compl, Fintype.card_fin, hH]; omega)
          (hk₂ := by rw [Finset.card_compl, Fintype.card_fin, (sOfQ q).prop]; omega)
          (hmk := by dsimp [N]; omega),
        seqBotMinor_def]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, hHc_emb, hSc_emb]
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · have hfSc0 : fSc 0 = Fin.castLE (by dsimp [N]; omega) q := rfl
        rw [hfSc0]
        simp only [A, hookBlockMatrix_apply, Matrix.of_apply, Fin.cons_zero, Fin.val_castLE,
          show ¬ n' + (i : ℕ) < n' from by omega, q.isLt, dite_false, dite_true]
        rw [show (⟨n' + (i : ℕ) - n', by omega⟩ : Fin (n' + 1 + m + 1)) = i from Fin.ext (by simp)]
      · have hfScS : fSc t.succ = ⟨n' + 1 + t.val, by omega⟩ := rfl
        rw [hfScS]
        simp only [A, hookBlockMatrix_apply, Matrix.of_apply, Fin.cons_succ,
          show ¬ n' + (i : ℕ) < n' from by omega,
          show ¬ n' + 1 + (t : ℕ) < n' + 1 from by omega, dite_false]
        rw [show (⟨n' + (i : ℕ) - n', by omega⟩ : Fin (n' + 1 + m + 1)) = i from Fin.ext (by simp),
          show (⟨n' + 1 + (t : ℕ) - (n' + 1), by omega⟩ : Fin (n' + 1 + m)) = t from
            Fin.ext (by simp)]
    rw [htop, Set.powersetCard.sign_eq_neg_one_pow_sum]
    congr 1
    · have hsum_s : ∑ x ∈ (sOfQ q).val, (x : ℕ) = ∑ j : Fin n', (q.succAbove j : ℕ) := by
        rw [show (sOfQ q).val = Finset.univ.image
            (fun j : Fin n' ↦ Fin.castLE (by dsimp [N]; omega) (q.succAbove j)) from rfl,
          Finset.sum_image fun _ _ _ _ hab ↦
            Fin.succAbove_right_injective (Fin.castLE_injective (by dsimp [N]; omega) hab)]
        simp
      have hsum_compl := Fin.sum_univ_succAbove (fun j : Fin (n' + 1) ↦ (j : ℕ)) q
      have hsum_all : ∑ j : Fin (n' + 1), (j : ℕ) = ∑ a : Fin n', (a : ℕ) + n' := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
      have heven : Even ((n' - (q : ℕ)) +
          (∑ x ∈ (sOfQ q).val, (x : ℕ) + ∑ a : Fin n', (a : ℕ))) := by
        rw [hsum_s]; have hqle : (q : ℕ) ≤ n' := Nat.le_of_lt_succ q.isLt
        exact ⟨(n' - (q : ℕ)) + ∑ a : Fin n', (a : ℕ), by omega⟩
      exact units_neg_one_pow_eq_of_even_add heven
    · exact congrArg (seqTopMinor h K r q * ·) hbot.symm
  · rw [Fin.sum_univ_castSucc (f := fun q : Fin (n' + 1) ↦
      (-1 : ℤˣ) ^ (n' - (q : ℕ)) • (seqTopMinor h K r q * seqBotMinor h L (r q) w))]
    simp [hookBlockLowerPart, hookBlockLastPart, Fin.val_castSucc, Fin.val_last]

theorem hookBlockDet_eq_sum_filter {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ) :
    hookBlockDet h K L r w =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (n' + 1) ↦ ∀ t : Fin (n' + 1 + m), r q ≠ w t),
        (-1 : ℤˣ) ^ (n' - (q : ℕ)) • (seqTopMinor h K r q * seqBotMinor h L (r q) w) := by
  rw [hookBlockDet_succ_eq_sum, hookBlockLowerPart, hookBlockLastPart]
  have hlast : seqTopMinor h K r (Fin.last n') * seqBotMinor h L (r (Fin.last n')) w =
      (-1 : ℤˣ) ^ (n' - (Fin.last n' : ℕ)) •
        (seqTopMinor h K r (Fin.last n') * seqBotMinor h L (r (Fin.last n')) w) := by simp
  rw [hlast, show (∑ q : Fin n', (-1 : ℤˣ) ^ (n' - (q : ℕ)) •
        (seqTopMinor h K r q.castSucc * seqBotMinor h L (r q.castSucc) w)) =
      ∑ q : Fin n', (-1 : ℤˣ) ^ (n' - (q.castSucc : ℕ)) •
        (seqTopMinor h K r q.castSucc * seqBotMinor h L (r q.castSucc) w) from rfl,
    ← Fin.sum_univ_castSucc (f := fun q : Fin (n' + 1) ↦
      (-1 : ℤˣ) ^ (n' - (q : ℕ)) • (seqTopMinor h K r q * seqBotMinor h L (r q) w))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hmem : r q ∈ Set.range w := by by_contra hnot; exact hq fun t ht ↦ hnot ⟨t, ht.symm⟩
  rw [seqBotMinor_eq_zero_of_mem_range h L hmem, mul_zero, smul_zero]

theorem hookBlockLowerPart_eq_zero_of_forall_mem_range {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) (r : Fin (n' + 1) → ℕ) (w : Fin (n' + 1 + m) → ℕ)
    (hrw : ∀ q : Fin n', r q.castSucc ∈ Set.range w) : hookBlockLowerPart h K L r w = 0 := by
  rw [hookBlockLowerPart]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [seqBotMinor_eq_zero_of_mem_range h L (hrw q), mul_zero, smul_zero]

end BlockMatrix

end Papers.arxiv_2504_08293
