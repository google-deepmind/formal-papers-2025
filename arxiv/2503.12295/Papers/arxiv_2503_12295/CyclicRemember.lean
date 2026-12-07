module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12295.CircuitEquivalence
public import Papers.arxiv_2503_12295.Defs

/-!
# Cyclic `BaseConv` Realization of `remember` in `O(N)` Sequence Length

Proves `prop: prim-remember` and `cor:remember:extended`
(`appendix/theorems/definitions.tex:437-446`, `arXiv:2503.12295v1`) via `CyclicBaseConvLayer`
(`cyclicConv`) with `O(r + n + m₂)` inner sequence length independent of depth `L` and without
any external `shiftUp` post-processing, for both causal (`BaseConvLayer`) and cyclic
(`CyclicBaseConvLayer`) subnetworks, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».exists_cyclicBaseConv_remember_oneLayer`: `4`-layer cyclic `BaseConv`
  implementation of 1-layer `rememberOneLayerFn` (`prop: prim-remember`) with inner sequence length
  `5 * (r + m₂) + 9 * n + 9 * s ≤ N'` and no external `shiftUp`.
* `Papers.«arxiv-2503.12295».exists_cyclicBaseConv_remember_extended`: `4 * L`-layer cyclic
  `BaseConv` implementation of `rememberMap N' (evalLayerSeq fs)` (`cor:remember:extended`) with
  `17 * (r + n + m₂) + 8 * n ≤ N'` independent of `L` and no external `shiftUp`.
* `Papers.«arxiv-2503.12295».exists_cyclicBaseConv_remember_extended_cyclic`: `4 * L`-layer cyclic
  `BaseConv` implementation of `rememberMap N' (evalCyclicLayerSeq fs)` (`cor:remember:extended`)
  with `17 * (r + n + m₂) + 8 * n ≤ N'` independent of `L` and no external `shiftUp`.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix
open scoped Matrix

private def onesMat (N D : ℕ) : Matrix (Fin N) (Fin D) ℝ := Matrix.of fun _ _ ↦ 1

private def placeBlock {M d' : ℕ} (off N' : ℕ) (u : Matrix (Fin M) (Fin d') ℝ) :
    Matrix (Fin N') (Fin d') ℝ :=
  Matrix.of fun i j ↦ if h : off ≤ i.1 ∧ i.1 < off + M then u ⟨i.1 - off, by omega⟩ j else 0

/-- Pads an `n × d'` bias matrix on the bottom with `s` rows of ones to form `[b₁; 1^{s × d'}]`. -/
def stackPadTopOne {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ) :
    Matrix (Fin (n + s)) (Fin d') ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1

theorem stackPadTopOne_def {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ) :
    stackPadTopOne (s := s) b₁ =
      Matrix.of fun i j ↦ if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1 := by rfl

@[simp, grind =] theorem stackPadTopOne_apply {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ)
    (i : Fin (n + s)) (j : Fin d') :
    stackPadTopOne (s := s) b₁ i j = if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1 := by rfl

/-- One-layer padded `BaseConv` map `([u W; 0] + [b₁; 1]) ⊙ (h * [u; 0] + [b₂; 0])`. -/
def rememberOneLayerFn {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) : Matrix (Fin (n + s)) (Fin d') ℝ :=
  Matrix.hadamard (zeroPadMat (u * W) + stackPadTopOne b₁)
    (acyclicConv h (zeroPadMat u) + zeroPadMat b₂)

theorem rememberOneLayerFn_def {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) : rememberOneLayerFn W h b₁ b₂ u =
      Matrix.hadamard (zeroPadMat (u * W) + stackPadTopOne b₁)
        (acyclicConv h (zeroPadMat u) + zeroPadMat b₂) := by rfl

@[simp, grind =] theorem rememberOneLayerFn_apply {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) (i : Fin (n + s)) (j : Fin d') :
    rememberOneLayerFn W h b₁ b₂ u i j =
      (zeroPadMat (u * W) i j + stackPadTopOne b₁ i j) *
        (acyclicConv h (zeroPadMat u) i j + zeroPadMat b₂ i j) := by rfl

private theorem pb_in {M d' off N' : ℕ} (u : Matrix (Fin M) (Fin d') ℝ) {i : Fin N'}
    {j : Fin d'} (h1 : off ≤ i.1) (h2 : i.1 < off + M) :
    placeBlock off N' u i j = u ⟨i.1 - off, by omega⟩ j := by simp [placeBlock, h1, h2]

private theorem pb_out {M d' off N' : ℕ} {u : Matrix (Fin M) (Fin d') ℝ} {i : Fin N'}
    {j : Fin d'} (h : i.1 < off ∨ off + M ≤ i.1) : placeBlock off N' u i j = 0 := by
  simp only [placeBlock, Matrix.of_apply]; rw [dite_eq_right (by omega)]

private theorem placeBlock_add {M d' : ℕ} (off N' : ℕ) (u v : Matrix (Fin M) (Fin d') ℝ) :
    placeBlock off N' (u + v) = placeBlock off N' u + placeBlock off N' v := by
  ext i j; simp only [placeBlock, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring

private theorem placeBlock_mul {M d₁ d₂ : ℕ} (off N' : ℕ) (u : Matrix (Fin M) (Fin d₁) ℝ)
    (W : Matrix (Fin d₁) (Fin d₂) ℝ) : placeBlock off N' u * W = placeBlock off N' (u * W) := by
  ext i j; simp only [Matrix.mul_apply, placeBlock, Matrix.of_apply]
  by_cases h : off ≤ i.1 ∧ i.1 < off + M <;> simp [h]

private theorem hadamard_ones_left {M d' : ℕ} (a : Matrix (Fin M) (Fin d') ℝ) :
    Matrix.hadamard (onesMat M d') a = a := by ext i j; simp [onesMat]

private theorem hadamard_ones_right {M d' : ℕ} (a : Matrix (Fin M) (Fin d') ℝ) :
    Matrix.hadamard a (onesMat M d') = a := by ext i j; simp [onesMat]

private theorem hadamard_placeBlock_disj {M₁ M₂ d' : ℕ} {off₁ off₂ N' : ℕ}
    (hdisj : off₁ + M₁ ≤ off₂ ∨ off₂ + M₂ ≤ off₁)
    (a : Matrix (Fin M₁) (Fin d') ℝ) (b : Matrix (Fin M₂) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock off₁ N' a) (placeBlock off₂ N' b) = 0 := by
  ext i j; simp only [Matrix.hadamard_apply, placeBlock, Matrix.of_apply, Matrix.zero_apply]
  by_cases h1 : off₁ ≤ i.1 ∧ i.1 < off₁ + M₁
  · rw [dite_eq_left h1, dite_eq_right (by omega), mul_zero]
  · rw [dite_eq_right h1, zero_mul]

private theorem hadamard_3disj {d' N' M₁ M₂ M₃ o₁ o₂ o₃ : ℕ}
    (h12 : o₁ + M₁ ≤ o₂) (h23 : o₂ + M₂ ≤ o₃)
    (a₁ : Matrix (Fin M₁) (Fin d') ℝ) (a₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (a₃ : Matrix (Fin M₃) (Fin d') ℝ) (b₁ : Matrix (Fin M₁) (Fin d') ℝ)
    (b₂ : Matrix (Fin M₂) (Fin d') ℝ) (b₃ : Matrix (Fin M₃) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock o₁ N' a₁ + placeBlock o₂ N' a₂ + placeBlock o₃ N' a₃)
        (placeBlock o₁ N' b₁ + placeBlock o₂ N' b₂ + placeBlock o₃ N' b₃) =
      placeBlock o₁ N' (Matrix.hadamard a₁ b₁) + placeBlock o₂ N' (Matrix.hadamard a₂ b₂) +
        placeBlock o₃ N' (Matrix.hadamard a₃ b₃) := by
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : o₁ ≤ i.1 ∧ i.1 < o₁ + M₁
  · simp [h1, show ¬ (o₂ ≤ i.1 ∧ i.1 < o₂ + M₂) by omega,
      show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega]
  · by_cases h2 : o₂ ≤ i.1 ∧ i.1 < o₂ + M₂
    · simp [h1, h2, show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega]
    · by_cases h3 : o₃ ≤ i.1 ∧ i.1 < o₃ + M₃ <;> simp [h1, h2, h3]

private theorem hadamard_4disj {d' N' M₁ M₂ M₃ M₄ o₁ o₂ o₃ o₄ : ℕ}
    (h12 : o₁ + M₁ ≤ o₂) (h23 : o₂ + M₂ ≤ o₃) (h34 : o₃ + M₃ ≤ o₄)
    (a₁ : Matrix (Fin M₁) (Fin d') ℝ) (a₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (a₃ : Matrix (Fin M₃) (Fin d') ℝ) (a₄ : Matrix (Fin M₄) (Fin d') ℝ)
    (b₁ : Matrix (Fin M₁) (Fin d') ℝ) (b₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (b₃ : Matrix (Fin M₃) (Fin d') ℝ) (b₄ : Matrix (Fin M₄) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock o₁ N' a₁ + placeBlock o₂ N' a₂ + placeBlock o₃ N' a₃ +
          placeBlock o₄ N' a₄)
        (placeBlock o₁ N' b₁ + placeBlock o₂ N' b₂ + placeBlock o₃ N' b₃ +
          placeBlock o₄ N' b₄) =
      placeBlock o₁ N' (Matrix.hadamard a₁ b₁) + placeBlock o₂ N' (Matrix.hadamard a₂ b₂) +
        placeBlock o₃ N' (Matrix.hadamard a₃ b₃) + placeBlock o₄ N' (Matrix.hadamard a₄ b₄) := by
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : o₁ ≤ i.1 ∧ i.1 < o₁ + M₁
  · simp [h1, show ¬ (o₂ ≤ i.1 ∧ i.1 < o₂ + M₂) by omega,
      show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega,
      show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
  · by_cases h2 : o₂ ≤ i.1 ∧ i.1 < o₂ + M₂
    · simp [h1, h2, show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega,
        show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
    · by_cases h3 : o₃ ≤ i.1 ∧ i.1 < o₃ + M₃
      · simp [h1, h2, h3, show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
      · by_cases h4 : o₄ ≤ i.1 ∧ i.1 < o₄ + M₄ <;> simp [h1, h2, h3, h4]

private theorem packRememberInput_eq_placeBlock {r n m₂ d' : ℕ} (s N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : packRememberInput s N' v₁ x v₂ =
      placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n + s) N' v₂ := by
  ext i j; simp only [packRememberInput_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : i.1 < r
  · rw [dite_eq_left h1, dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_right (by omega),
      dite_eq_right (by omega)]; simp
  · by_cases h2 : i.1 < r + n
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right (by omega), dite_eq_left ⟨by omega, h2⟩,
        dite_eq_right (by omega), zero_add, add_zero]
    · by_cases h3 : i.1 < r + n + s
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]; ring
      · by_cases h4 : i.1 < r + n + s + m₂
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨by omega, h4⟩,
            zero_add, zero_add]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; ring

private theorem packRememberOutput_eq_placeBlock {r M m₂ d' : ℕ} (N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin M) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : packRememberOutput N' v₁ fx v₂ =
      placeBlock 0 N' v₁ + placeBlock r N' fx + placeBlock (r + M) N' v₂ := by
  rw [← Nat.add_zero (r + M), ← packRememberInput_eq_placeBlock 0 N' v₁ fx v₂]
  ext i j; simp only [packRememberOutput_apply, packRememberInput_apply, Nat.add_zero]
  split_ifs <;> rfl

private theorem placeBlock_zeroPad_add_stackPadTopOne {n s d' : ℕ} (off N' : ℕ)
    (u b₁ : Matrix (Fin n) (Fin d') ℝ) :
    placeBlock off N' (u + b₁) + placeBlock (off + n) N' (onesMat s d') =
      placeBlock off N' (zeroPadMat (N' := n + s) (D' := d') u + stackPadTopOne (s := s) b₁) := by
  ext i j; simp only [Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : off ≤ i.1 ∧ i.1 < off + n
  · simp [h1, show ¬ (off + n ≤ i.1 ∧ i.1 < off + n + s) by omega,
      show off ≤ i.1 ∧ i.1 < off + (n + s) by omega, show i.1 - off < n by omega]
  · by_cases h2 : off + n ≤ i.1 ∧ i.1 < off + n + s
    · simp [h2, show off ≤ i.1 ∧ i.1 < off + (n + s) by omega,
        show ¬ (i.1 - off < n) by omega, onesMat]
    · simp [h1, h2, show ¬ (off ≤ i.1 ∧ i.1 < off + (n + s)) by omega]

private theorem cyclicConv_rowDelta_placeBlock_of_le {M d' : ℕ} {s off N' : ℕ}
    (hs : s < N') (hfit : s + off + M ≤ N') (u : Matrix (Fin M) (Fin d') ℝ) :
    cyclicConv (rowDelta s) (placeBlock off N' u) = placeBlock (s + off) N' u := by
  ext i j; rw [cyclicConv_rowDelta hs]
  by_cases hi : s ≤ i.1
  · have hmod : (i.1 + N' - s) % N' = i.1 - s := by
      rw [show i.1 + N' - s = (i.1 - s) + N' by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    have hidx : (⟨(i.1 + N' - s) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
        ⟨i.1 - s, by have := i.isLt; omega⟩ := Fin.ext hmod
    rw [hidx]; simp only [placeBlock, Matrix.of_apply]
    by_cases hm : off ≤ i.1 - s ∧ i.1 - s < off + M
    · rw [dite_eq_left hm, dite_eq_left ⟨by omega, by omega⟩]; congr 2; omega
    · rw [dite_eq_right hm, dite_eq_right (by omega)]
  · have hmod : (i.1 + N' - s) % N' = i.1 + N' - s := Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(i.1 + N' - s) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
        ⟨i.1 + N' - s, by omega⟩ := Fin.ext hmod
    rw [hidx]; simp only [placeBlock, Matrix.of_apply]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem cyclicConv_rowDelta_placeBlock_wrap {M d' : ℕ} {B off N' : ℕ}
    (hBpos : 0 < B) (h2B : 2 * B ≤ N') (hoffM : off + M ≤ B)
    (u : Matrix (Fin M) (Fin d') ℝ) :
    cyclicConv (rowDelta (N' - B)) (placeBlock (B + off) N' u) = placeBlock off N' u := by
  ext i j; rw [cyclicConv_rowDelta (by omega)]
  by_cases hi : i.1 < B
  · have hmod : (i.1 + N' - (N' - B)) % N' = i.1 + B := by
      rw [show i.1 + N' - (N' - B) = i.1 + B by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(i.1 + N' - (N' - B)) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
        ⟨i.1 + B, by omega⟩ := Fin.ext hmod
    rw [hidx]; simp only [placeBlock, Matrix.of_apply]
    by_cases hm : off ≤ i.1 ∧ i.1 < off + M
    · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left hm]; congr 2; omega
    · rw [dite_eq_right (by omega), dite_eq_right hm]
  · by_cases hwrap : i.1 + B < N'
    · have hmod : (i.1 + N' - (N' - B)) % N' = i.1 + B := by
        rw [show i.1 + N' - (N' - B) = i.1 + B by omega]
        exact Nat.mod_eq_of_lt hwrap
      have hidx : (⟨(i.1 + N' - (N' - B)) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
          ⟨i.1 + B, hwrap⟩ := Fin.ext hmod
      rw [hidx]; simp only [placeBlock, Matrix.of_apply]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    · have hmod : (i.1 + N' - (N' - B)) % N' = i.1 + B - N' := by
        rw [show i.1 + N' - (N' - B) = (i.1 + B - N') + N' by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
      have hidx : (⟨(i.1 + N' - (N' - B)) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
          ⟨i.1 + B - N', by have := i.isLt; omega⟩ := Fin.ext hmod
      rw [hidx]; simp only [placeBlock, Matrix.of_apply]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem cyclicConv_placeBlock_eq_acyclicConv {M₁ M₂ d' : ℕ} {S₁ S₂ N' : ℕ}
    (hfit : S₁ + M₁ + S₂ + M₂ ≤ N') (H : Matrix (Fin M₁) (Fin d') ℝ)
    (u : Matrix (Fin M₂) (Fin d') ℝ) :
    cyclicConv (placeBlock S₁ N' H) (placeBlock S₂ N' u) =
      acyclicConv (placeBlock S₁ N' H) (placeBlock S₂ N' u) := by
  ext i j
  rw [cyclicConv_apply, cyclicVecConv_apply, acyclicConv_apply, acyclicVecConv_apply]
  let emb : Fin (i.1 + 1) → Fin N' := fun k ↦ ⟨k.1, by have := k.isLt; have := i.isLt; omega⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; exact this)
  have hsub :
      (∑ k : Fin N', placeBlock S₁ N' H k j *
        placeBlock S₂ N' u ⟨(i.1 + N' - k.1) % N', Nat.mod_lt _ (by have := i.isLt; omega)⟩ j) =
      ∑ k ∈ Finset.univ.image emb, placeBlock S₁ N' H k j *
        placeBlock S₂ N' u ⟨(i.1 + N' - k.1) % N', Nat.mod_lt _ (by have := i.isLt; omega)⟩ j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    by_cases hki : k.1 ≤ i.1
    · exact (hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)).elim
    · by_cases h1 : S₁ ≤ k.1 ∧ k.1 < S₁ + M₁
      · have hlt : i.1 + N' - k.1 < N' := by have := i.isLt; omega
        have hmod : (i.1 + N' - k.1) % N' = i.1 + N' - k.1 := Nat.mod_eq_of_lt hlt
        rw [pb_out (i := ⟨(i.1 + N' - k.1) % N', _⟩) (by dsimp; rw [hmod]; omega), mul_zero]
      · rw [pb_out (i := k) (by omega), zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ hemb hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmod : (i.1 + N' - k.1) % N' = i.1 - k.1 := by
    have hk : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.isLt
    rw [show i.1 + N' - k.1 = (i.1 - k.1) + N' by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hidx : (⟨(i.1 + N' - k.1) % N', Nat.mod_lt _ (by have := i.isLt; omega)⟩ : Fin N') =
      ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := Fin.ext hmod
  rw [hidx]

private theorem acyclicConv_pb_in {n s d' S₁ S₂ N' : ℕ}
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (u : Matrix (Fin n) (Fin d') ℝ)
    {i : Fin N'} (j : Fin d') (hi1 : S₁ + S₂ ≤ i.1) (hi2 : i.1 < S₁ + S₂ + (n + s)) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) i j =
      acyclicConv h (zeroPadMat (N' := n + s) (D' := d') u)
        ⟨i.1 - (S₁ + S₂), by omega⟩ j := by
  let w : Fin (n + s) := ⟨i.1 - (S₁ + S₂), by omega⟩
  have hw : w.1 = i.1 - (S₁ + S₂) := rfl
  let emb : Fin (w.1 + 1) → Fin (i.1 + 1) := fun m ↦ ⟨S₁ + m.1, by have := m.isLt; omega⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; omega)
  rw [acyclicConv_apply, acyclicVecConv_apply, acyclicConv_apply, acyclicVecConv_apply]
  have hsub : (∑ k : Fin (i.1 + 1),
      placeBlock S₁ N' h ⟨k.1, by have := k.isLt; omega⟩ j *
        placeBlock S₂ N' u ⟨i.1 - k.1, by have := k.isLt; omega⟩ j) =
      ∑ k ∈ Finset.univ.image emb,
        placeBlock S₁ N' h ⟨k.1, by have := k.isLt; omega⟩ j *
          placeBlock S₂ N' u ⟨i.1 - k.1, by have := k.isLt; omega⟩ j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [placeBlock, Matrix.of_apply]
    by_cases h1 : S₁ ≤ k.1 ∧ k.1 < S₁ + (n + s)
    · by_cases h2 : S₂ ≤ i.1 - k.1 ∧ i.1 - k.1 < S₂ + n
      · exact (hk (Finset.mem_image.mpr ⟨⟨k.1 - S₁, by omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)).elim
      · rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hemb h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : m.1 ≤ w.1 := Nat.lt_succ_iff.mp m.isLt
  have he : (emb m).1 = S₁ + m.1 := rfl
  rw [pb_in h (by rw [he]; omega) (by rw [he]; omega),
    show h ⟨(emb m).1 - S₁, by rw [he]; omega⟩ j = h ⟨m.1, by omega⟩ j from
      congrArg (fun idx ↦ h idx j) (Fin.ext (by simp [he])), zeroPadMat_apply]
  by_cases h2 : w.1 - m.1 < n
  · rw [pb_in u (by dsimp [emb, w]; omega) (by dsimp [emb, w]; omega),
      dite_eq_left h2, dite_eq_left j.isLt]
    congr 1; exact congrArg₂ u (Fin.ext (by dsimp [emb, w]; omega)) (Fin.ext rfl)
  · rw [pb_out (by dsimp [emb, w]; omega), dite_eq_right h2, mul_zero]

private theorem acyclicConv_placeBlock_zeroPad {n s d' : ℕ} {S₁ S₂ N' : ℕ}
    (h : Matrix (Fin (n + s)) (Fin d') ℝ)
    (hh : ∀ (k : Fin (n + s)) (j : Fin d'), s < k.1 → h k j = 0)
    (u : Matrix (Fin n) (Fin d') ℝ) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) =
      placeBlock (S₁ + S₂) N' (acyclicConv h (zeroPadMat (N' := n + s) (D' := d') u)) := by
  ext i j; by_cases hi : S₁ + S₂ ≤ i.1 ∧ i.1 < S₁ + S₂ + (n + s)
  · rw [pb_in _ hi.1 hi.2]; exact acyclicConv_pb_in h u j hi.1 hi.2
  · rw [pb_out (by omega), acyclicConv_apply, acyclicVecConv_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [placeBlock, Matrix.of_apply]
    by_cases h1 : S₁ ≤ k.1 ∧ k.1 < S₁ + (n + s)
    · by_cases h2 : S₂ ≤ i.1 - k.1 ∧ i.1 - k.1 < S₂ + n
      · rw [dite_eq_left h1, hh ⟨k.1 - S₁, by omega⟩ j
          (by dsimp; have := k.isLt; have := i.isLt; omega), zero_mul]
      · rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]

private theorem acyclicConv_pb0 {M₁ M₂ d' S₁ S₂ N' : ℕ}
    (h : Matrix (Fin M₁) (Fin d') ℝ) (u : Matrix (Fin M₂) (Fin d') ℝ)
    (i : Fin N') (j : Fin d') (hi : i.1 < S₁ + S₂ ∨ S₁ + M₁ + S₂ + M₂ ≤ i.1) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) i j = 0 := by
  rw [acyclicConv_apply, acyclicVecConv_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [placeBlock, Matrix.of_apply]; split_ifs with h1 h2 <;> simp_all; omega

/-! ### 1. Cyclic 1-Layer `remember` (`prop: prim-remember`) -/

/-- `4`-layer cyclic `BaseConv` implementation of the 1-layer `remember` primitive
(`prop: prim-remember`) with inner sequence length `5 * (r + m₂) + 9 * n + 9 * s ≤ N'` and no
external `shiftUp`. -/
theorem exists_cyclicBaseConv_remember_oneLayer {r n m₂ s N' d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) (h : Matrix (Fin (n + s)) (Fin d') ℝ)
    (hh : ∀ (k : Fin (n + s)) (j : Fin d'), s < k.1 → h k j = 0)
    (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (hN' : 5 * (r + m₂) + 9 * n + 9 * s ≤ N') :
    ∃ (ls : Fin 4 → CyclicBaseConvLayer N' d'),
      ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
        evalCyclicLayerSeq ls (packRememberInput s N' v₁ x v₂) =
          rememberMap N' (rememberOneLayerFn W h b₁ b₂) v₁ x v₂ := by
  let M₀ := r + n + s + m₂
  let B₁ := M₀ + 2 * n + 2 * s
  let B₂ := 2 * M₀ + 2 * n + 2 * s
  let L₀ : CyclicBaseConvLayer N' d' := {
    W := W
    B₁ := placeBlock r N' b₁ + placeBlock (r + n) N' (onesMat s d') +
      placeBlock (B₁ + r) N' (onesMat n d') + placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')
    H := rowDelta B₁ + rowDelta B₂
    B₂ := placeBlock r N' (onesMat (n + s) d') }
  let L₁ : CyclicBaseConvLayer N' d' := {
    W := 1, B₁ := placeBlock (B₂ + r) N' (onesMat (n + s) d'), H := placeBlock M₀ N' h
    B₂ := placeBlock r N' (onesMat (n + s) d') + placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + r + n + s) N' (onesMat m₂ d') +
      placeBlock (B₂ + r) N' (zeroPadMat (N' := n + s) (D' := d') b₂) }
  let L₂ : CyclicBaseConvLayer N' d' := {
    W := 1, B₁ := 0, H := rowDelta B₂
    B₂ := placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r + n + s) N' (onesMat m₂ d') }
  let L₃ : CyclicBaseConvLayer N' d' := {
    W := 0, B₁ := placeBlock 0 N' (onesMat (r + (n + s) + m₂) d'),
    H := rowDelta (N' - B₂), B₂ := 0 }
  refine ⟨![L₀, L₁, L₂, L₃], fun v₁ x v₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M₀ with hM0 | hMpos
  · have hr0 : r = 0 := by omega
    have hn0 : n = 0 := by omega
    have hs0 : s = 0 := by omega
    have hm0 : m₂ = 0 := by omega
    subst hr0; subst hn0; subst hs0; subst hm0
    have hpz : ∀ (off : ℕ) (u : Matrix (Fin 0) (Fin d') ℝ), placeBlock off N' u = 0 :=
      fun off u ↦ by ext i j; exact pb_out (by omega)
    rw [evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ,
      evalCyclicLayerSeq_succ, evalCyclicLayerSeq_zero]
    change L₃.eval _ = _
    rw [CyclicBaseConvLayer.eval_def]
    dsimp only [L₃]
    simp only [Nat.add_zero, hpz, Matrix.mul_zero, Matrix.zero_hadamard,
      rememberMap_def, packRememberOutput_eq_placeBlock, add_zero]
  · have hB₂_lt : B₂ < N' := by omega
    let y₀ := packRememberInput s N' v₁ x v₂
    let g := zeroPadMat (N' := n + s) (D' := d') (x * W) + stackPadTopOne (s := s) b₁
    let z := acyclicConv h (zeroPadMat x) + zeroPadMat b₂
    have hy₀_blk : y₀ = placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n + s) N' v₂ :=
      packRememberInput_eq_placeBlock s N' v₁ x v₂
    have hy₁ : L₀.eval y₀ = placeBlock r N' g + placeBlock (B₁ + r) N' x +
        placeBlock B₂ N' v₁ + placeBlock (B₂ + r + n + s) N' v₂ := by
      let A₁ := placeBlock 0 N' (v₁ * W) + placeBlock (r + n + s) N' (v₂ * W)
      let A₂ := placeBlock r N' g + placeBlock (B₁ + r) N' (onesMat n d') +
        placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')
      let B_d := placeBlock B₁ N' v₁ + placeBlock (B₁ + r + n + s) N' v₂ + placeBlock (B₂ + r) N' x
      let B_l := placeBlock r N' (onesMat (n + s) d') + placeBlock (B₁ + r) N' x +
        placeBlock B₂ N' v₁ + placeBlock (B₂ + r + n + s) N' v₂
      have hL₀W : y₀ * L₀.W + L₀.B₁ = A₁ + A₂ := by
        dsimp only [L₀, A₁, A₂, g]
        rw [hy₀_blk, Matrix.add_mul, Matrix.add_mul, placeBlock_mul, placeBlock_mul, placeBlock_mul,
          ← placeBlock_zeroPad_add_stackPadTopOne r N' (x * W) b₁, placeBlock_add]; ac_rfl
      have hL₀H : cyclicConv L₀.H y₀ + L₀.B₂ = B_d + B_l := by
        dsimp only [L₀, B_d, B_l]
        rw [cyclicConv_add_left, hy₀_blk, cyclicConv_add_right, cyclicConv_add_right,
          cyclicConv_add_right, cyclicConv_add_right,
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
          Nat.add_zero, Nat.add_zero, show B₁ + (r + n + s) = B₁ + r + n + s by omega,
          show B₂ + (r + n + s) = B₂ + r + n + s by omega]; ac_rfl
      have h1 : Matrix.hadamard A₁ (B_d + B_l) = 0 := by
        dsimp only [A₁, B_d, B_l]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
        repeat rw [hadamard_placeBlock_disj (by omega)]
        simp
      have h2 : Matrix.hadamard A₂ B_d = 0 := by
        dsimp only [A₂, B_d]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
        repeat rw [hadamard_placeBlock_disj (by omega)]
        simp
      rw [CyclicBaseConvLayer.eval_def, hL₀W, hL₀H, Matrix.add_hadamard, h1, zero_add,
        Matrix.hadamard_add, h2, zero_add, hadamard_4disj (by omega) (by omega) (by omega),
        hadamard_ones_right, hadamard_ones_left, hadamard_ones_left, hadamard_ones_left]
    have hy₂ : L₁.eval (L₀.eval y₀) = placeBlock r N' g + placeBlock B₂ N' v₁ +
        placeBlock (B₂ + r) N' z + placeBlock (B₂ + r + n + s) N' v₂ := by
      rw [hy₁, CyclicBaseConvLayer.eval_def]
      dsimp only [L₁]
      rw [Matrix.mul_one, cyclicConv_add_right, cyclicConv_add_right, cyclicConv_add_right,
        cyclicConv_placeBlock_eq_acyclicConv (by omega),
        cyclicConv_placeBlock_eq_acyclicConv (by omega),
        cyclicConv_placeBlock_eq_acyclicConv (by omega),
        cyclicConv_placeBlock_eq_acyclicConv (by omega),
        acyclicConv_placeBlock_zeroPad h hh x, show M₀ + (B₁ + r) = B₂ + r by omega]
      ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply]
      have hpr : ∀ u : Matrix (Fin (n + s)) (Fin d') ℝ,
          ¬(r ≤ i.1 ∧ i.1 < r + (n + s)) → placeBlock r N' u i j = 0 :=
        fun _ h' ↦ pb_out (by omega)
      have hpx : ∀ u : Matrix (Fin n) (Fin d') ℝ,
          ¬(B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n) → placeBlock (B₁ + r) N' u i j = 0 :=
        fun _ h' ↦ pb_out (by omega)
      have hpv1 : ∀ u : Matrix (Fin r) (Fin d') ℝ,
          ¬(B₂ ≤ i.1 ∧ i.1 < B₂ + r) → placeBlock B₂ N' u i j = 0 :=
        fun _ h' ↦ pb_out (by omega)
      have hpv2 : ∀ u : Matrix (Fin m₂) (Fin d') ℝ,
          ¬(B₂ + r + n + s ≤ i.1 ∧ i.1 < B₂ + r + n + s + m₂) →
            placeBlock (B₂ + r + n + s) N' u i j = 0 :=
        fun _ h' ↦ pb_out (by omega)
      have hpout : ∀ u : Matrix (Fin (n + s)) (Fin d') ℝ,
          ¬(B₂ + r ≤ i.1 ∧ i.1 < B₂ + r + (n + s)) → placeBlock (B₂ + r) N' u i j = 0 :=
        fun _ h' ↦ pb_out (by omega)
      by_cases h1 : r ≤ i.1 ∧ i.1 < r + (n + s)
      · have hg0 := acyclicConv_pb0 (S₁ := M₀) (S₂ := r) h g i j (by omega)
        have hv10 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂) h v₁ i j (by omega)
        have hv20 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂ + r + n + s) h v₂ i j (by omega)
        simp only [hg0, hv10, hv20, pb_in g h1.1 h1.2, pb_in (onesMat (n + s) d') h1.1 h1.2,
          hpx _ (by omega), hpv1 _ (by omega), hpv2 _ (by omega), hpout _ (by omega)]
        simp [onesMat]
      · by_cases h2 : B₂ ≤ i.1 ∧ i.1 < B₂ + r
        · have hg0 := acyclicConv_pb0 (S₁ := M₀) (S₂ := r) h g i j (by omega)
          have hv10 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂) h v₁ i j (by omega)
          have hv20 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂ + r + n + s) h v₂ i j (by omega)
          simp only [hg0, hv10, hv20, pb_in v₁ h2.1 h2.2, pb_in (onesMat r d') h2.1 h2.2,
            hpr _ h1, hpx _ (by omega), hpv2 _ (by omega), hpout _ (by omega)]
          simp [onesMat]
        · by_cases h3 : B₂ + r ≤ i.1 ∧ i.1 < B₂ + r + (n + s)
          · have hg0 := acyclicConv_pb0 (S₁ := M₀) (S₂ := r) h g i j (by omega)
            have hv10 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂) h v₁ i j (by omega)
            have hv20 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂ + r + n + s) h v₂ i j (by omega)
            simp only [hg0, hv10, hv20, hpr _ h1, hpx _ (by omega), hpv1 _ h2,
              hpv2 _ (by omega), pb_in (onesMat (n + s) d') h3.1 h3.2,
              pb_in (acyclicConv h (zeroPadMat x)) h3.1 h3.2,
              pb_in (zeroPadMat (N' := n + s) (D' := d') b₂) h3.1 h3.2, pb_in z h3.1 h3.2]
            simp [onesMat, z]
          · by_cases h4 : B₂ + r + n + s ≤ i.1 ∧ i.1 < B₂ + r + n + s + m₂
            · have hg0 := acyclicConv_pb0 (S₁ := M₀) (S₂ := r) h g i j (by omega)
              have hv10 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂) h v₁ i j (by omega)
              have hv20 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂ + r + n + s) h v₂ i j (by omega)
              simp only [hg0, hv10, hv20, pb_in v₂ h4.1 h4.2, pb_in (onesMat m₂ d') h4.1 h4.2,
                hpr _ h1, hpx _ (by omega), hpv1 _ h2, hpout _ h3]
              simp [onesMat]
            · simp only [hpr _ h1, hpv1 _ h2, hpv2 _ h4, hpout _ h3, zero_add, add_zero]
              by_cases hx : B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n
              · have hg0 := acyclicConv_pb0 (S₁ := M₀) (S₂ := r) h g i j (by omega)
                have hv10 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂) h v₁ i j (by omega)
                have hv20 := acyclicConv_pb0 (S₁ := M₀) (S₂ := B₂ + r + n + s) h v₂ i j (by omega)
                rw [hg0, hv10, hv20]; ring
              · rw [hpx _ hx]; ring
    have hy₃ : L₂.eval (L₁.eval (L₀.eval y₀)) =
        placeBlock B₂ N' v₁ + placeBlock (B₂ + r) N' (rememberOneLayerFn W h b₁ b₂ x) +
          placeBlock (B₂ + r + n + s) N' v₂ := by
      let A_d := placeBlock r N' g
      let A_l := placeBlock B₂ N' v₁ + placeBlock (B₂ + r) N' z +
        placeBlock (B₂ + r + n + s) N' v₂
      let B_d := placeBlock (B₂ + B₂) N' v₁ + placeBlock (B₂ + B₂ + r) N' z +
        placeBlock (B₂ + B₂ + r + n + s) N' v₂
      let B_l := placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r) N' g +
        placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')
      have h1 : Matrix.hadamard A_d (B_d + B_l) = 0 := by
        dsimp only [A_d, B_d, B_l]; simp only [Matrix.hadamard_add]
        repeat rw [hadamard_placeBlock_disj (by omega)]
        simp
      have h2 : Matrix.hadamard A_l B_d = 0 := by
        dsimp only [A_l, B_d]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
        repeat rw [hadamard_placeBlock_disj (by omega)]
        simp
      rw [hy₂, CyclicBaseConvLayer.eval_def]; dsimp only [L₂]
      rw [Matrix.mul_one, add_zero, cyclicConv_add_right, cyclicConv_add_right,
        cyclicConv_add_right, cyclicConv_rowDelta_placeBlock_of_le hB₂_lt (by omega),
        cyclicConv_rowDelta_placeBlock_of_le hB₂_lt (by omega),
        cyclicConv_rowDelta_placeBlock_of_le hB₂_lt (by omega),
        cyclicConv_rowDelta_placeBlock_of_le hB₂_lt (by omega),
        show placeBlock r N' g + placeBlock B₂ N' v₁ + placeBlock (B₂ + r) N' z +
          placeBlock (B₂ + r + n + s) N' v₂ = A_d + A_l by dsimp only [A_d, A_l]; ac_rfl,
        show placeBlock (B₂ + r) N' g + placeBlock (B₂ + B₂) N' v₁ +
          placeBlock (B₂ + (B₂ + r)) N' z + placeBlock (B₂ + (B₂ + r + n + s)) N' v₂ +
          (placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')) =
          B_d + B_l by
          dsimp only [B_d, B_l]
          rw [show B₂ + (B₂ + r) = B₂ + B₂ + r by omega,
            show B₂ + (B₂ + r + n + s) = B₂ + B₂ + r + n + s by omega]
          ac_rfl,
        Matrix.add_hadamard, h1, zero_add, Matrix.hadamard_add, h2, zero_add,
        hadamard_3disj (by omega) (by omega), hadamard_ones_right, hadamard_ones_right,
        show Matrix.hadamard z g = rememberOneLayerFn W h b₁ b₂ x by
          dsimp only [rememberOneLayerFn, g, z]; exact Matrix.hadamard_comm _ _]
    rw [evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ,
      evalCyclicLayerSeq_succ, evalCyclicLayerSeq_zero]
    change L₃.eval (L₂.eval (L₁.eval (L₀.eval y₀))) = _
    rw [hy₃, CyclicBaseConvLayer.eval_def]; dsimp only [L₃]
    rw [Matrix.mul_zero, zero_add, add_zero, cyclicConv_add_right, cyclicConv_add_right,
      show placeBlock B₂ N' v₁ = placeBlock (B₂ + 0) N' v₁ from rfl,
      cyclicConv_rowDelta_placeBlock_wrap (by omega) (by omega) (by omega),
      cyclicConv_rowDelta_placeBlock_wrap (by omega) (by omega) (by omega),
      show B₂ + r + n + s = B₂ + (r + n + s) by omega,
      cyclicConv_rowDelta_placeBlock_wrap (by omega) (by omega) (by omega),
      show r + n + s = r + (n + s) by omega,
      hadamard_placeBlock_ones_left_sum,
      rememberMap_def, packRememberOutput_eq_placeBlock]
  where
    hadamard_placeBlock_ones_left_sum {r ns m₂ d' N' : ℕ}
        (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin ns) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
        Matrix.hadamard (placeBlock 0 N' (onesMat (r + ns + m₂) d'))
            (placeBlock 0 N' v₁ + placeBlock r N' fx + placeBlock (r + ns) N' v₂) =
          placeBlock 0 N' v₁ + placeBlock r N' fx + placeBlock (r + ns) N' v₂ := by
      ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply, placeBlock, Matrix.of_apply,
        onesMat]
      by_cases h1 : i.1 < r
      · simp [h1, show i.1 < r + ns + m₂ by omega, show ¬ (r ≤ i.1) by omega,
          show ¬ (r + ns ≤ i.1) by omega]
      · by_cases h2 : i.1 < r + ns
        · simp [h1, h2, show i.1 < r + ns + m₂ by omega, show r ≤ i.1 by omega,
            show ¬ (r + ns ≤ i.1) by omega]
        · by_cases h3 : i.1 < r + ns + m₂
          · simp [h1, h2, h3, show r + ns ≤ i.1 by omega]
          · simp [h1, h2, h3]

/-! ### 2. Cyclic Extended `remember` (`cor:remember:extended`) in `O(N)` Sequence Length -/

private def pack3Mat {r n m₂ d' : ℕ} (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (x : Matrix (Fin n) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    Matrix (Fin (r + n + m₂)) (Fin d') ℝ :=
  Matrix.of fun i j ↦ if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
    else if h2 : i.1 < r + n then x ⟨i.1 - r, by omega⟩ j else v₂ ⟨i.1 - (r + n), by omega⟩ j

private theorem placeBlock_pack3Mat {r n m₂ d' off N' : ℕ}
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : placeBlock off N' (pack3Mat v₁ x v₂) =
      placeBlock off N' v₁ + placeBlock (off + r) N' x + placeBlock (off + r + n) N' v₂ := by
  ext i j; simp only [Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : off ≤ i.1 ∧ i.1 < off + r
  · rw [dite_eq_left ⟨h1.1, by omega⟩, dite_eq_left h1, dite_eq_right (by omega),
      dite_eq_right (by omega), add_zero, add_zero]
    simp [pack3Mat, show i.1 - off < r by omega]
  · by_cases h2 : off + r ≤ i.1 ∧ i.1 < off + r + n
    · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_right h1, dite_eq_left h2,
        dite_eq_right (by omega), zero_add, add_zero]
      simp [pack3Mat, show ¬ i.1 - off < r by omega, show i.1 - off < r + n by omega]
      congr 2; omega
    · by_cases h3 : off + r + n ≤ i.1 ∧ i.1 < off + r + n + m₂
      · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_right h1, dite_eq_right h2,
          dite_eq_left h3, zero_add, zero_add]
        simp [pack3Mat, show ¬ i.1 - off < r by omega, show ¬ i.1 - off < r + n by omega]
        congr 2; omega
      · rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; ring

private def cExtL0 (r n m₂ N' d' : ℕ) (B₁ B₂ : ℕ)
    (W : Matrix (Fin d') (Fin d') ℝ) (b₁ : Matrix (Fin n) (Fin d') ℝ) :
    CyclicBaseConvLayer N' d' :=
  let M₀ := r + n + m₂
  { W := W
    B₁ := placeBlock r N' b₁ + placeBlock (B₁ + r) N' (onesMat n d') +
      placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + 5 * M₀ + n + r + n) N' (onesMat m₂ d')
    H := rowDelta B₁ + rowDelta B₂ + rowDelta (B₂ + 5 * M₀ + n)
    B₂ := placeBlock r N' (onesMat n d') }

private def cExtL1 (r n m₂ N' d' : ℕ) (B₂ : ℕ)
    (H : Matrix (Fin N') (Fin d') ℝ) (b₂ : Matrix (Fin n) (Fin d') ℝ) :
    CyclicBaseConvLayer N' d' :=
  let M₀ := r + n + m₂
  { W := 1, B₁ := placeBlock (B₂ + 2 * M₀ + r) N' (onesMat n d'), H := H
    B₂ := placeBlock r N' (onesMat n d') + placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + 5 * M₀ + n + r + n) N' (onesMat m₂ d') +
      placeBlock (B₂ + 2 * M₀ + r) N' b₂ }

private def cExtL2 (r n m₂ N' d' : ℕ) (B₂ : ℕ) : CyclicBaseConvLayer N' d' :=
  let M₀ := r + n + m₂
  { W := 1, B₁ := 0, H := rowDelta (B₂ + 2 * M₀)
    B₂ := placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + 5 * M₀ + n + r + n) N' (onesMat m₂ d') }

private def cExtL3 (r n m₂ N' d' : ℕ) (B₂ : ℕ) : CyclicBaseConvLayer N' d' :=
  let M₀ := r + n + m₂
  { W := 0
    B₁ := placeBlock 0 N' (onesMat M₀ d')
    H := rowDelta (N' - B₂) + rowDelta (N' - (B₂ + 2 * M₀)) + rowDelta (N' - (B₂ + 5 * M₀ + n))
    B₂ := 0 }

private theorem placeBlock_finZero {d' : ℕ} (off N' : ℕ) (u : Matrix (Fin 0) (Fin d') ℝ) :
    placeBlock off N' u = 0 := by
  ext i j; exact pb_out (by omega)

private theorem cExtL0_eval {r n m₂ N' d' : ℕ} {B₁ B₂ : ℕ}
    (hB₁ : r + n + m₂ ≤ B₁) (hB₂_ge : B₁ + (r + n + m₂) ≤ B₂)
    (hfit : B₂ + 6 * (r + n + m₂) + n ≤ N')
    (W : Matrix (Fin d') (Fin d') ℝ) (b₁ : Matrix (Fin n) (Fin d') ℝ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂
    (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).eval
        (placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n) N' v₂) =
      placeBlock r N' (x * W + b₁) + placeBlock (B₁ + r) N' x +
        placeBlock B₂ N' v₁ + placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂ := by
  intro M₀
  rcases Nat.eq_zero_or_pos M₀ with hM0 | hMpos
  · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ n = 0 ∧ m₂ = 0 := ⟨by omega, by omega, by omega⟩
    simp [CyclicBaseConvLayer.eval_def, cExtL0, placeBlock_finZero, cyclicConv_zero_right]
  · let y₀ := placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n) N' v₂
    let g := x * W + b₁
    let A₁ := placeBlock 0 N' (v₁ * W) + placeBlock (r + n) N' (v₂ * W)
    let A₂ := placeBlock r N' g + placeBlock (B₁ + r) N' (onesMat n d') +
      placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + 5 * M₀ + n + r + n) N' (onesMat m₂ d')
    let B_d := placeBlock B₁ N' v₁ + placeBlock (B₁ + r + n) N' v₂ +
      placeBlock (B₂ + r) N' x + placeBlock (B₂ + r + n) N' v₂ +
      placeBlock (B₂ + 5 * M₀ + n) N' v₁ + placeBlock (B₂ + 5 * M₀ + n + r) N' x
    let B_l := placeBlock r N' (onesMat n d') + placeBlock (B₁ + r) N' x +
      placeBlock B₂ N' v₁ + placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂
    have hW : y₀ * W + (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).B₁ = A₁ + A₂ := by
      dsimp only [cExtL0, y₀, g, A₁, A₂, M₀]
      rw [Matrix.add_mul, Matrix.add_mul, placeBlock_mul, placeBlock_mul, placeBlock_mul,
        placeBlock_add]; ac_rfl
    have hH : cyclicConv (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).H y₀ +
        (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).B₂ = B_d + B_l := by
      dsimp only [cExtL0, B_d, B_l, M₀]
      rw [show y₀ = placeBlock 0 N' (pack3Mat v₁ x v₂) from by
          dsimp only [y₀]; rw [placeBlock_pack3Mat, Nat.zero_add],
        cyclicConv_add_left, cyclicConv_add_left,
        cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
        cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
        cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
        Nat.add_zero, Nat.add_zero, Nat.add_zero,
        placeBlock_pack3Mat, placeBlock_pack3Mat, placeBlock_pack3Mat]
      ac_rfl
    have h1 : Matrix.hadamard A₁ (B_d + B_l) = 0 := by
      dsimp only [A₁, B_d, B_l]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    have h2 : Matrix.hadamard A₂ B_d = 0 := by
      dsimp only [A₂, B_d]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    rw [CyclicBaseConvLayer.eval_def]
    change Matrix.hadamard (y₀ * W + (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).B₁)
      (cyclicConv (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).H y₀ +
        (cExtL0 r n m₂ N' d' B₁ B₂ W b₁).B₂) = _
    rw [hW, hH, Matrix.add_hadamard, h1, zero_add, Matrix.hadamard_add, h2, zero_add,
      hadamard_4disj (by omega) (by omega) (by omega), hadamard_ones_right,
      hadamard_ones_left, hadamard_ones_left, hadamard_ones_left]

private theorem cExtL2_eval {r n m₂ N' d' : ℕ} {B₂ : ℕ}
    (hB₂ : 4 * (r + n + m₂) + n ≤ B₂) (hfit : 2 * B₂ + 8 * (r + n + m₂) + n ≤ N')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (g z : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂
    (cExtL2 r n m₂ N' d' B₂).eval
        (placeBlock r N' g + placeBlock B₂ N' v₁ + placeBlock (B₂ + 2 * M₀ + r) N' z +
          placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂) =
      placeBlock B₂ N' v₁ + placeBlock (B₂ + 2 * M₀ + r) N' (Matrix.hadamard g z) +
        placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂ := by
  intro M₀
  rcases Nat.eq_zero_or_pos M₀ with hM0 | hMpos
  · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ n = 0 ∧ m₂ = 0 := ⟨by omega, by omega, by omega⟩
    simp [CyclicBaseConvLayer.eval_def, cExtL2, placeBlock_finZero, cyclicConv_zero_right]
  · let A_d := placeBlock r N' g
    let A_l := placeBlock B₂ N' v₁ + placeBlock (B₂ + 2 * M₀ + r) N' z +
      placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂
    let B_d := placeBlock (B₂ + 2 * M₀ + B₂) N' v₁ +
      placeBlock (B₂ + 2 * M₀ + (B₂ + 2 * M₀ + r)) N' z +
      placeBlock (B₂ + 2 * M₀ + (B₂ + 5 * M₀ + n + r + n)) N' v₂
    let B_l := placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + 2 * M₀ + r) N' g +
      placeBlock (B₂ + 5 * M₀ + n + r + n) N' (onesMat m₂ d')
    have h1 : Matrix.hadamard A_d (B_d + B_l) = 0 := by
      dsimp only [A_d, B_d, B_l]; simp only [Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    have h2 : Matrix.hadamard A_l B_d = 0 := by
      dsimp only [A_l, B_d]; simp only [Matrix.add_hadamard, Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    rw [CyclicBaseConvLayer.eval_def]; dsimp only [cExtL2, M₀]
    rw [Matrix.mul_one, add_zero, cyclicConv_add_right, cyclicConv_add_right,
      cyclicConv_add_right,
      cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
      cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
      cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
      cyclicConv_rowDelta_placeBlock_of_le (by omega) (by omega),
      show placeBlock r N' g + placeBlock B₂ N' v₁ +
          placeBlock (B₂ + 2 * (r + n + m₂) + r) N' z +
          placeBlock (B₂ + 5 * (r + n + m₂) + n + r + n) N' v₂ = A_d + A_l by
        dsimp only [A_d, A_l, M₀]; ac_rfl,
      show placeBlock (B₂ + 2 * (r + n + m₂) + r) N' g +
          placeBlock (B₂ + 2 * (r + n + m₂) + B₂) N' v₁ +
          placeBlock (B₂ + 2 * (r + n + m₂) + (B₂ + 2 * (r + n + m₂) + r)) N' z +
          placeBlock (B₂ + 2 * (r + n + m₂) + (B₂ + 5 * (r + n + m₂) + n + r + n)) N' v₂ +
          (placeBlock B₂ N' (onesMat r d') +
            placeBlock (B₂ + 5 * (r + n + m₂) + n + r + n) N' (onesMat m₂ d')) = B_d + B_l by
        dsimp only [B_d, B_l, M₀]; ac_rfl,
      Matrix.add_hadamard, h1, zero_add, Matrix.hadamard_add, h2, zero_add,
      hadamard_3disj (by omega) (by omega), hadamard_ones_right, hadamard_ones_right,
      Matrix.hadamard_comm z g]

private theorem cExtL3_eval {r n m₂ N' d' : ℕ} {B₂ : ℕ}
    (hB₂ : r + n + m₂ ≤ B₂) (hfit : B₂ + 6 * (r + n + m₂) + n ≤ N')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂
    (cExtL3 r n m₂ N' d' B₂).eval
        (placeBlock B₂ N' v₁ + placeBlock (B₂ + 2 * M₀ + r) N' fx +
          placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂) =
      placeBlock 0 N' v₁ + placeBlock r N' fx + placeBlock (r + n) N' v₂ := by
  intro M₀
  rcases Nat.eq_zero_or_pos M₀ with hM0 | hMpos
  · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ n = 0 ∧ m₂ = 0 := ⟨by omega, by omega, by omega⟩
    simp [CyclicBaseConvLayer.eval_def, cExtL3, placeBlock_finZero, cyclicConv_zero_right]
  · have hlt1 : N' - B₂ < N' := by omega
    have hlt2 : N' - (B₂ + 2 * M₀) < N' := by omega
    have hlt3 : N' - (B₂ + 5 * M₀ + n) < N' := by omega
    ext i j
    rw [CyclicBaseConvLayer.eval_apply]; dsimp only [cExtL3]
    rw [Matrix.mul_zero, Matrix.zero_apply, zero_add, add_zero,
      cyclicConv_add_left, cyclicConv_add_left, Matrix.add_apply, Matrix.add_apply,
      cyclicConv_rowDelta hlt1, cyclicConv_rowDelta hlt2, cyclicConv_rowDelta hlt3]
    by_cases hi : i.1 < M₀
    · rw [pb_in (onesMat M₀ d') (Nat.zero_le _) (by simpa using hi)]
      simp only [onesMat, Matrix.of_apply, one_mul, Matrix.add_apply]
      have hmod1 : (i.1 + N' - (N' - B₂)) % N' = i.1 + B₂ := by
        rw [show i.1 + N' - (N' - B₂) = i.1 + B₂ by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (i.1 + N' - (N' - (B₂ + 2 * M₀))) % N' = i.1 + B₂ + 2 * M₀ := by
        rw [show i.1 + N' - (N' - (B₂ + 2 * M₀)) = i.1 + B₂ + 2 * M₀ by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hmod3 : (i.1 + N' - (N' - (B₂ + 5 * M₀ + n))) % N' = i.1 + B₂ + 5 * M₀ + n := by
        rw [show i.1 + N' - (N' - (B₂ + 5 * M₀ + n)) = i.1 + B₂ + 5 * M₀ + n by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [show (⟨(i.1 + N' - (N' - B₂)) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
          ⟨i.1 + B₂, by omega⟩ from Fin.ext hmod1,
        show (⟨(i.1 + N' - (N' - (B₂ + 2 * M₀))) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
          ⟨i.1 + B₂ + 2 * M₀, by omega⟩ from Fin.ext hmod2,
        show (⟨(i.1 + N' - (N' - (B₂ + 5 * M₀ + n))) % N', Nat.mod_lt _ (by omega)⟩ : Fin N') =
          ⟨i.1 + B₂ + 5 * M₀ + n, by omega⟩ from Fin.ext hmod3]
      simp only [placeBlock, Matrix.of_apply]
      by_cases h1 : i.1 < r
      · simp [h1, show ¬ (r ≤ i.1) by omega, show ¬ (r + n ≤ i.1) by omega,
          show B₂ ≤ i.1 + B₂ by omega, show i.1 + B₂ < B₂ + r by omega,
          show ¬ (B₂ + 2 * M₀ + r ≤ i.1 + B₂) by omega,
          show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂) by omega,
          show ¬ (i.1 + B₂ + 2 * M₀ < B₂ + r) by omega,
          show ¬ (B₂ + 2 * M₀ + r ≤ i.1 + B₂ + 2 * M₀) by omega,
          show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 2 * M₀) by omega,
          show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + r) by omega,
          show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + 2 * M₀ + r + n) by omega,
          show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 5 * M₀ + n) by omega]
      · by_cases h2 : i.1 < r + n
        · suffices fx ⟨i.1 + B₂ + 2 * M₀ - (B₂ + 2 * M₀ + r), by omega⟩ j =
              fx ⟨i.1 - r, by omega⟩ j by
            simpa [h1, h2, show r ≤ i.1 by omega, show ¬ (r + n ≤ i.1) by omega,
              show ¬ (i.1 + B₂ < B₂ + r) by omega,
              show ¬ (B₂ + 2 * M₀ + r ≤ i.1 + B₂) by omega,
              show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂) by omega,
              show ¬ (i.1 + B₂ + 2 * M₀ < B₂ + r) by omega,
              show B₂ + 2 * M₀ + r ≤ i.1 + B₂ + 2 * M₀ by omega,
              show i.1 + B₂ + 2 * M₀ < B₂ + 2 * M₀ + r + n by omega,
              show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 2 * M₀) by omega,
              show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + r) by omega,
              show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + 2 * M₀ + r + n) by omega,
              show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 5 * M₀ + n) by omega]
          exact congrArg (fun idx ↦ fx idx j) (Fin.ext (by dsimp; omega))
        · suffices v₂ ⟨i.1 + B₂ + 5 * M₀ + n - (B₂ + 5 * M₀ + n + r + n), by omega⟩ j =
              v₂ ⟨i.1 - (r + n), by omega⟩ j by
            simpa [h1, h2, show r + n ≤ i.1 by omega, show ¬ (i.1 + B₂ < B₂ + r) by omega,
              show ¬ (B₂ + 2 * M₀ + r ≤ i.1 + B₂) by omega,
              show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂) by omega,
              show ¬ (i.1 + B₂ + 2 * M₀ < B₂ + r) by omega,
              show ¬ (i.1 + B₂ + 2 * M₀ < B₂ + 2 * M₀ + r + n) by omega,
              show ¬ (B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 2 * M₀) by omega,
              show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + r) by omega,
              show ¬ (i.1 + B₂ + 5 * M₀ + n < B₂ + 2 * M₀ + r + n) by omega,
              show B₂ + 5 * M₀ + n + r + n ≤ i.1 + B₂ + 5 * M₀ + n by omega,
              show i.1 + B₂ + 5 * M₀ + n < B₂ + 5 * M₀ + n + r + n + m₂ by omega,
              show i.1 < r + n + m₂ by omega]
          exact congrArg (fun idx ↦ v₂ idx j) (Fin.ext (by dsimp; omega))
    · simp only [Matrix.add_apply]
      rw [pb_out (i := i) (M := M₀) (off := 0) (by omega), zero_mul,
        pb_out (i := i) (M := r) (off := 0) (by omega),
        pb_out (i := i) (M := n) (off := r) (by omega),
        pb_out (i := i) (M := m₂) (off := r + n) (by omega), zero_add, zero_add]

private theorem evalCyclicLayerSeq_cast {N D ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (ls : Fin ℓ₂ → CyclicBaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq (fun i ↦ ls (Fin.cast h i)) u = evalCyclicLayerSeq ls u := by
  subst h; rfl

private theorem cExtL1_baseConv_eval {r n m₂ N' d' : ℕ}
    (hN' : 17 * (r + n + m₂) + 8 * n ≤ N') (L : BaseConvLayer n d')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (g x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂
    let B₁ := 3 * M₀ + n
    let S_H := 3 * M₀ + 3 * n
    let B₂ := 4 * M₀ + 4 * n
    (cExtL1 r n m₂ N' d' B₂ (placeBlock S_H N' L.H) L.B₂).eval
        (placeBlock r N' g + placeBlock (B₁ + r) N' x + placeBlock B₂ N' v₁ +
          placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂) =
      placeBlock r N' g + placeBlock B₂ N' v₁ +
        placeBlock (B₂ + 2 * M₀ + r) N' (acyclicConv L.H x + L.B₂) +
        placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂
  have hS_x : S_H + (B₁ + r) = B₂ + 2 * M₀ + r := by omega
  rw [CyclicBaseConvLayer.eval_def]; dsimp only [cExtL1]
  rw [show B₂ + 2 * (r + n + m₂) + r = B₂ + 2 * M₀ + r by omega,
    show B₂ + 5 * (r + n + m₂) + n + r + n = B₂ + 5 * M₀ + n + r + n by omega,
    Matrix.mul_one, cyclicConv_add_right, cyclicConv_add_right, cyclicConv_add_right,
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega)]
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply]
  have hpr : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(r ≤ i.1 ∧ i.1 < r + n) → placeBlock r N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpx : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n) → placeBlock (B₁ + r) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpv1 : ∀ u : Matrix (Fin r) (Fin d') ℝ,
      ¬(B₂ ≤ i.1 ∧ i.1 < B₂ + r) → placeBlock B₂ N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpv2 : ∀ u : Matrix (Fin m₂) (Fin d') ℝ,
      ¬(B₂ + 5 * M₀ + n + r + n ≤ i.1 ∧ i.1 < B₂ + 5 * M₀ + n + r + n + m₂) →
        placeBlock (B₂ + 5 * M₀ + n + r + n) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpout : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(B₂ + 2 * M₀ + r ≤ i.1 ∧ i.1 < B₂ + 2 * M₀ + r + n) →
        placeBlock (B₂ + 2 * M₀ + r) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  by_cases h3 : B₂ + 2 * M₀ + r ≤ i.1 ∧ i.1 < B₂ + 2 * M₀ + r + n
  · have hconv_x : acyclicConv (placeBlock S_H N' L.H) (placeBlock (B₁ + r) N' x) i j =
        acyclicConv L.H x ⟨i.1 - (B₂ + 2 * M₀ + r), by omega⟩ j := by
      have hzp : zeroPadMat (N' := n + 0) (D' := d') x = x := by
        ext a b; simp [zeroPadMat_apply, b.isLt]
      have h1 := acyclicConv_pb_in (S₁ := S_H) (S₂ := B₁ + r) (s := 0) (N' := N') L.H x
        (i := i) j (by omega) (by omega)
      rw [h1, hzp]; exact congrArg (fun idx ↦ acyclicConv L.H x idx j)
        (Fin.ext (by dsimp; rw [hS_x]))
    have hg0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
    have hv10 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
    have hv20 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
    simp only [hg0, hconv_x, hv10, hv20, hpr _ (by omega), hpx _ (by omega),
      hpv1 _ (by omega), hpv2 _ (by omega), pb_in (onesMat n d') h3.1 h3.2,
      pb_in L.B₂ h3.1 h3.2, pb_in (acyclicConv L.H x + L.B₂) h3.1 h3.2]
    simp [onesMat]
  · by_cases h1 : r ≤ i.1 ∧ i.1 < r + n
    · have hg0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
      have hx0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
      have hv10 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
      have hv20 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
      simp only [hg0, hx0, hv10, hv20, pb_in g h1.1 h1.2, pb_in (onesMat n d') h1.1 h1.2,
        hpx _ (by omega), hpv1 _ (by omega), hpv2 _ (by omega), hpout _ h3]
      simp [onesMat]
    · by_cases h2 : B₂ ≤ i.1 ∧ i.1 < B₂ + r
      · have hg0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
        have hx0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
        have hv10 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
        have hv20 :=
          acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
        simp only [hg0, hx0, hv10, hv20, pb_in v₁ h2.1 h2.2, pb_in (onesMat r d') h2.1 h2.2,
          hpr _ h1, hpx _ (by omega), hpv2 _ (by omega), hpout _ h3]
        simp [onesMat]
      · by_cases h4 : B₂ + 5 * M₀ + n + r + n ≤ i.1 ∧ i.1 < B₂ + 5 * M₀ + n + r + n + m₂
        · have hg0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
          have hx0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
          have hv10 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
          have hv20 :=
            acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
          simp only [hg0, hx0, hv10, hv20, pb_in v₂ h4.1 h4.2, pb_in (onesMat m₂ d') h4.1 h4.2,
            hpr _ h1, hpx _ (by omega), hpv1 _ h2, hpout _ h3]
          simp [onesMat]
        · simp only [hpr _ h1, hpv1 _ h2, hpv2 _ h4, hpout _ h3, zero_add, add_zero]
          by_cases hx : B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n
          · have hg0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
            have hx0 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
            have hv10 := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
            have hv20 :=
              acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
            rw [hg0, hx0, hv10, hv20]; ring
          · rw [hpx _ hx]; ring

/-- `4 * L`-layer cyclic `BaseConv` implementation of the extended `remember` primitive for an
`L`-layer causal `BaseConv` subnetwork `evalLayerSeq fs` (`cor:remember:extended`), with inner
sequence length `N' ≥ 17 * (r + n + m₂) + 8 * n` independent of `L` and no external `shiftUp`. -/
theorem exists_cyclicBaseConv_remember_extended {r n m₂ L N' d' : ℕ}
    (fs : Fin L → BaseConvLayer n d')
    (hN' : 17 * (r + n + m₂) + 8 * n ≤ N') :
    ∃ (ls : Fin (4 * L) → CyclicBaseConvLayer N' d'),
      ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
        evalCyclicLayerSeq ls (packRememberInput 0 N' v₁ x v₂) =
          rememberMap N' (s := 0) (evalLayerSeq fs) v₁ x v₂ := by
  induction L with
  | zero =>
      refine ⟨Fin.elim0, fun v₁ x v₂ ↦ ?_⟩
      simp only [evalCyclicLayerSeq_zero, rememberMap_def, evalLayerSeq_zero,
        packRememberInput_eq_placeBlock, packRememberOutput_eq_placeBlock, Nat.add_zero]
  | succ L ih =>
      obtain ⟨ls_tail, hls_tail⟩ := ih (fun i ↦ fs i.succ)
      let M₀ := r + n + m₂
      let B₁ := 3 * M₀ + n
      let S_H := 3 * M₀ + 3 * n
      let B₂ := 4 * M₀ + 4 * n
      let step : Fin 4 → CyclicBaseConvLayer N' d' :=
        ![cExtL0 r n m₂ N' d' B₁ B₂ (fs 0).W (fs 0).B₁,
          cExtL1 r n m₂ N' d' B₂ (placeBlock S_H N' (fs 0).H) (fs 0).B₂,
          cExtL2 r n m₂ N' d' B₂,
          cExtL3 r n m₂ N' d' B₂]
      refine ⟨fun i ↦ Fin.append step ls_tail (Fin.cast (by ring) i), fun v₁ x v₂ ↦ ?_⟩
      have hstep : evalCyclicLayerSeq step
          (placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n) N' v₂) =
          placeBlock 0 N' v₁ + placeBlock r N' ((fs 0).eval x) + placeBlock (r + n) N' v₂ := by
        rw [evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ,
          evalCyclicLayerSeq_succ, evalCyclicLayerSeq_zero]
        change (cExtL3 r n m₂ N' d' B₂).eval ((cExtL2 r n m₂ N' d' B₂).eval
          ((cExtL1 r n m₂ N' d' B₂ (placeBlock S_H N' (fs 0).H) (fs 0).B₂).eval
            ((cExtL0 r n m₂ N' d' B₁ B₂ (fs 0).W (fs 0).B₁).eval _))) = _
        rw [cExtL0_eval (by omega) (by omega) (by omega), cExtL1_baseConv_eval hN',
          cExtL2_eval (by omega) (by omega), cExtL3_eval (by omega) (by omega),
          ← BaseConvLayer.eval_def]
      rw [evalCyclicLayerSeq_cast (by ring), evalCyclicLayerSeq_append,
        packRememberInput_eq_placeBlock, Nat.add_zero, hstep,
        ← Nat.add_zero (r + n), ← packRememberInput_eq_placeBlock 0 N' v₁ ((fs 0).eval x) v₂,
        hls_tail v₁ ((fs 0).eval x) v₂, rememberMap_def, rememberMap_def, ← evalLayerSeq_succ]

private theorem acyclicConv_pb_wrap_cyclic {n d' S_H B₁ Z_off r N' : ℕ}
    (H : Matrix (Fin n) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    {i : Fin N'} (j : Fin d') (hn : n ≤ S_H) (hS_x : S_H + (B₁ + r) = Z_off)
    (hi1 : Z_off ≤ i.1) (hi2 : i.1 < Z_off + n) :
    acyclicConv (placeBlock (S_H - n) N' H) (placeBlock (B₁ + r) N' x) i j +
        acyclicConv (placeBlock S_H N' H) (placeBlock (B₁ + r) N' x) i j =
      cyclicConv H x ⟨i.1 - Z_off, by omega⟩ j := by
  let p : Fin n := ⟨i.1 - Z_off, by omega⟩
  have hp : p.1 = i.1 - Z_off := rfl
  have hzp : zeroPadMat (N' := n + 0) (D' := d') x = x := by
    ext a b; simp [zeroPadMat_apply, b.isLt]
  have h1 : acyclicConv (placeBlock S_H N' H) (placeBlock (B₁ + r) N' x) i j =
      acyclicConv H x p j := by
    have h := acyclicConv_pb_in (S₁ := S_H) (S₂ := B₁ + r) (s := 0) H x j
      (by rw [hS_x]; exact hi1) (by rw [hS_x]; exact hi2)
    rw [h, hzp]; exact congrArg (fun idx ↦ acyclicConv H x idx j)
      (Fin.ext (by dsimp; rw [hp, hS_x]))
  have h2 : acyclicConv (placeBlock (S_H - n) N' H) (placeBlock (B₁ + r) N' x) i j =
      ∑ k : Fin n, if p.1 < k.1 then
        H k j * x ⟨(p.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩ j else 0 := by
    rw [acyclicConv_apply, acyclicVecConv_apply]
    let emb : Fin n → Fin (i.1 + 1) := fun k ↦ ⟨(S_H - n) + k.1, by have := k.isLt; omega⟩
    have hemb : Function.Injective emb := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; omega)
    have hsub :
        (∑ k : Fin (i.1 + 1),
          placeBlock (S_H - n) N' H ⟨k.1, by have := k.isLt; omega⟩ j *
            placeBlock (B₁ + r) N' x ⟨i.1 - k.1, by have := k.isLt; omega⟩ j) =
        ∑ k ∈ Finset.univ.image emb,
          placeBlock (S_H - n) N' H ⟨k.1, by have := k.isLt; omega⟩ j *
            placeBlock (B₁ + r) N' x ⟨i.1 - k.1, by have := k.isLt; omega⟩ j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [placeBlock, Matrix.of_apply]
      by_cases h1k : S_H - n ≤ k.1 ∧ k.1 < (S_H - n) + n
      · exact (hk (Finset.mem_image.mpr ⟨⟨k.1 - (S_H - n), by omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)).elim
      · rw [dite_eq_right h1k, zero_mul]
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ hemb hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_bd : S_H - n ≤ (emb k).1 ∧ (emb k).1 < S_H - n + n := ⟨by dsimp [emb]; omega,
      by dsimp [emb]; have := k.isLt; omega⟩
    have hpb_H : placeBlock (S_H - n) N' H ⟨(emb k).1, by have := k.isLt; omega⟩ j = H k j := by
      simp only [placeBlock, Matrix.of_apply, hk_bd.1, hk_bd.2, and_self, ↓reduceDIte]
      exact congrArg (fun idx ↦ H idx j) (Fin.ext (by dsimp [emb]; omega))
    rw [hpb_H]
    by_cases hpk : p.1 < k.1
    · simp only [hpk, ↓reduceIte]
      have hx_in : B₁ + r ≤ i.1 - (emb k).1 ∧ i.1 - (emb k).1 < B₁ + r + n := by
        dsimp [emb] at *; omega
      rw [pb_in x hx_in.1 hx_in.2]
      have hmod : (p.1 + n - k.1) % n = i.1 - (emb k).1 - (B₁ + r) := by
        have hlt : p.1 + n - k.1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt]; dsimp [emb]; omega
      congr 1; exact congrArg₂ x (Fin.ext hmod.symm) rfl
    · simp only [hpk, ↓reduceIte]
      have hx_out : i.1 - (emb k).1 < B₁ + r ∨ B₁ + r + n ≤ i.1 - (emb k).1 := by
        dsimp [emb] at *; omega
      rw [pb_out hx_out, mul_zero]
  rw [h2, h1, acyclicConv_apply, acyclicVecConv_apply, cyclicConv_apply, cyclicVecConv_apply]
  have h1' : (∑ k : Fin (p.1 + 1), H ⟨k.1, by have := k.isLt; omega⟩ j *
        x ⟨p.1 - k.1, by have := k.isLt; omega⟩ j) =
      ∑ k : Fin n, if k.1 ≤ p.1 then
        H k j * x ⟨(p.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩ j else 0 := by
    let emb : Fin (p.1 + 1) → Fin n := fun k ↦ ⟨k.1, by have := k.isLt; omega⟩
    have hemb : Function.Injective emb := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; exact this)
    have hsub :
        (∑ k : Fin n, if k.1 ≤ p.1 then
          H k j * x ⟨(p.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩ j else 0) =
        ∑ k ∈ Finset.univ.image emb, if k.1 ≤ p.1 then
          H k j * x ⟨(p.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩ j else 0 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      by_cases hkp : k.1 ≤ p.1
      · exact (hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)).elim
      · simp only [hkp, ↓reduceIte]
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ hemb hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 ≤ p.1 := Nat.lt_succ_iff.mp k.isLt
    simp only [emb, hk, ↓reduceIte]
    have hmod : (p.1 + n - k.1) % n = p.1 - k.1 := by
      rw [show p.1 + n - k.1 = (p.1 - k.1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    congr 1; exact congrArg₂ x (Fin.ext hmod.symm) rfl
  rw [h1', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hpk : p.1 < k.1
  · simp only [hpk, ↓reduceIte, show ¬ (k.1 ≤ p.1) by omega, add_zero]
    rfl
  · simp only [hpk, ↓reduceIte, show k.1 ≤ p.1 by omega, zero_add]
    rfl

private theorem cExtL1_cyclicBaseConv_eval {r n m₂ N' d' : ℕ}
    (hN' : 17 * (r + n + m₂) + 8 * n ≤ N') (L : CyclicBaseConvLayer n d')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (g x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂
    let B₁ := 3 * M₀ + n
    let S_H := 3 * M₀ + 3 * n
    let B₂ := 4 * M₀ + 4 * n
    (cExtL1 r n m₂ N' d' B₂
        (placeBlock (S_H - n) N' L.H + placeBlock S_H N' L.H) L.B₂).eval
        (placeBlock r N' g + placeBlock (B₁ + r) N' x + placeBlock B₂ N' v₁ +
          placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂) =
      placeBlock r N' g + placeBlock B₂ N' v₁ +
        placeBlock (B₂ + 2 * M₀ + r) N' (cyclicConv L.H x + L.B₂) +
        placeBlock (B₂ + 5 * M₀ + n + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂
  have hS_x : S_H + (B₁ + r) = B₂ + 2 * M₀ + r := by omega
  rw [CyclicBaseConvLayer.eval_def]; dsimp only [cExtL1]
  rw [show B₂ + 2 * (r + n + m₂) + r = B₂ + 2 * M₀ + r by omega,
    show B₂ + 5 * (r + n + m₂) + n + r + n = B₂ + 5 * M₀ + n + r + n by omega,
    Matrix.mul_one, cyclicConv_add_left,
    cyclicConv_add_right, cyclicConv_add_right, cyclicConv_add_right,
    cyclicConv_add_right, cyclicConv_add_right, cyclicConv_add_right,
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega),
    cyclicConv_placeBlock_eq_acyclicConv (by omega)]
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply]
  have hpr : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(r ≤ i.1 ∧ i.1 < r + n) → placeBlock r N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpx : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n) → placeBlock (B₁ + r) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpv1 : ∀ u : Matrix (Fin r) (Fin d') ℝ,
      ¬(B₂ ≤ i.1 ∧ i.1 < B₂ + r) → placeBlock B₂ N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpv2 : ∀ u : Matrix (Fin m₂) (Fin d') ℝ,
      ¬(B₂ + 5 * M₀ + n + r + n ≤ i.1 ∧ i.1 < B₂ + 5 * M₀ + n + r + n + m₂) →
        placeBlock (B₂ + 5 * M₀ + n + r + n) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  have hpout : ∀ u : Matrix (Fin n) (Fin d') ℝ,
      ¬(B₂ + 2 * M₀ + r ≤ i.1 ∧ i.1 < B₂ + 2 * M₀ + r + n) →
        placeBlock (B₂ + 2 * M₀ + r) N' u i j = 0 :=
    fun _ h ↦ pb_out (by omega)
  by_cases h3 : B₂ + 2 * M₀ + r ≤ i.1 ∧ i.1 < B₂ + 2 * M₀ + r + n
  · have hconv_x := acyclicConv_pb_wrap_cyclic L.H x j (by omega) hS_x h3.1 h3.2
    have hg0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := r) L.H g i j (by omega)
    have hg0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
    have hv10a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂) L.H v₁ i j (by omega)
    have hv10b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
    have hv20a :=
      acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
    have hv20b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
    simp only [hg0a, hg0b, hv10a, hv10b, hv20a, hv20b, hpr _ (by omega), hpx _ (by omega),
      hpv1 _ (by omega), hpv2 _ (by omega), pb_in (onesMat n d') h3.1 h3.2,
      pb_in L.B₂ h3.1 h3.2, pb_in (cyclicConv L.H x + L.B₂) h3.1 h3.2]
    simp only [onesMat, Matrix.of_apply, zero_add, add_zero, one_mul, Matrix.add_apply]
    linear_combination hconv_x
  · by_cases h1 : r ≤ i.1 ∧ i.1 < r + n
    · have hg0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := r) L.H g i j (by omega)
      have hg0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
      have hx0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₁ + r) L.H x i j (by omega)
      have hx0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
      have hv10a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂) L.H v₁ i j (by omega)
      have hv10b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
      have hv20a :=
        acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
      have hv20b :=
        acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
      simp only [hg0a, hg0b, hx0a, hx0b, hv10a, hv10b, hv20a, hv20b,
        pb_in g h1.1 h1.2, pb_in (onesMat n d') h1.1 h1.2,
        hpx _ (by omega), hpv1 _ (by omega), hpv2 _ (by omega), hpout _ h3]
      simp [onesMat]
    · by_cases h2 : B₂ ≤ i.1 ∧ i.1 < B₂ + r
      · have hg0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := r) L.H g i j (by omega)
        have hg0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
        have hx0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₁ + r) L.H x i j (by omega)
        have hx0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
        have hv10a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂) L.H v₁ i j (by omega)
        have hv10b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
        have hv20a :=
          acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
        have hv20b :=
          acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
        simp only [hg0a, hg0b, hx0a, hx0b, hv10a, hv10b, hv20a, hv20b,
          pb_in v₁ h2.1 h2.2, pb_in (onesMat r d') h2.1 h2.2,
          hpr _ h1, hpx _ (by omega), hpv2 _ (by omega), hpout _ h3]
        simp [onesMat]
      · by_cases h4 : B₂ + 5 * M₀ + n + r + n ≤ i.1 ∧ i.1 < B₂ + 5 * M₀ + n + r + n + m₂
        · have hg0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := r) L.H g i j (by omega)
          have hg0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
          have hx0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₁ + r) L.H x i j (by omega)
          have hx0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
          have hv10a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂) L.H v₁ i j (by omega)
          have hv10b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
          have hv20a :=
            acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
          have hv20b :=
            acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
          simp only [hg0a, hg0b, hx0a, hx0b, hv10a, hv10b, hv20a, hv20b,
            pb_in v₂ h4.1 h4.2, pb_in (onesMat m₂ d') h4.1 h4.2,
            hpr _ h1, hpx _ (by omega), hpv1 _ h2, hpout _ h3]
          simp [onesMat]
        · simp only [hpr _ h1, hpv1 _ h2, hpv2 _ h4, hpout _ h3, zero_add, add_zero]
          by_cases hx : B₁ + r ≤ i.1 ∧ i.1 < B₁ + r + n
          · have hg0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := r) L.H g i j (by omega)
            have hg0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := r) L.H g i j (by omega)
            have hx0a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₁ + r) L.H x i j (by omega)
            have hx0b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₁ + r) L.H x i j (by omega)
            have hv10a := acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂) L.H v₁ i j (by omega)
            have hv10b := acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂) L.H v₁ i j (by omega)
            have hv20a :=
              acyclicConv_pb0 (S₁ := S_H - n) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
            have hv20b :=
              acyclicConv_pb0 (S₁ := S_H) (S₂ := B₂ + 5 * M₀ + n + r + n) L.H v₂ i j (by omega)
            rw [hg0a, hg0b, hx0a, hx0b, hv10a, hv10b, hv20a, hv20b]; ring
          · rw [hpx _ hx]; ring

/-- `4 * L`-layer cyclic `BaseConv` implementation of the extended `remember` primitive for an
`L`-layer cyclic `BaseConv` subnetwork `evalCyclicLayerSeq fs` (`cor:remember:extended`), with
inner sequence length `N' ≥ 17 * (r + n + m₂) + 8 * n` independent of `L` and no external
`shiftUp`. -/
theorem exists_cyclicBaseConv_remember_extended_cyclic {r n m₂ L N' d' : ℕ}
    (fs : Fin L → CyclicBaseConvLayer n d')
    (hN' : 17 * (r + n + m₂) + 8 * n ≤ N') :
    ∃ (ls : Fin (4 * L) → CyclicBaseConvLayer N' d'),
      ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
        evalCyclicLayerSeq ls (packRememberInput 0 N' v₁ x v₂) =
          rememberMap N' (s := 0) (evalCyclicLayerSeq fs) v₁ x v₂ := by
  induction L with
  | zero =>
      refine ⟨Fin.elim0, fun v₁ x v₂ ↦ ?_⟩
      simp only [evalCyclicLayerSeq_zero, rememberMap_def,
        packRememberInput_eq_placeBlock, packRememberOutput_eq_placeBlock, Nat.add_zero]
  | succ L ih =>
      obtain ⟨ls_tail, hls_tail⟩ := ih (fun i ↦ fs i.succ)
      let M₀ := r + n + m₂
      let B₁ := 3 * M₀ + n
      let S_H := 3 * M₀ + 3 * n
      let B₂ := 4 * M₀ + 4 * n
      let step : Fin 4 → CyclicBaseConvLayer N' d' :=
        ![cExtL0 r n m₂ N' d' B₁ B₂ (fs 0).W (fs 0).B₁,
          cExtL1 r n m₂ N' d' B₂
            (placeBlock (S_H - n) N' (fs 0).H + placeBlock S_H N' (fs 0).H) (fs 0).B₂,
          cExtL2 r n m₂ N' d' B₂,
          cExtL3 r n m₂ N' d' B₂]
      refine ⟨fun i ↦ Fin.append step ls_tail (Fin.cast (by ring) i), fun v₁ x v₂ ↦ ?_⟩
      have hstep : evalCyclicLayerSeq step
          (placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n) N' v₂) =
          placeBlock 0 N' v₁ + placeBlock r N' ((fs 0).eval x) + placeBlock (r + n) N' v₂ := by
        rw [evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ, evalCyclicLayerSeq_succ,
          evalCyclicLayerSeq_succ, evalCyclicLayerSeq_zero]
        change (cExtL3 r n m₂ N' d' B₂).eval ((cExtL2 r n m₂ N' d' B₂).eval
          ((cExtL1 r n m₂ N' d' B₂
              (placeBlock (S_H - n) N' (fs 0).H + placeBlock S_H N' (fs 0).H) (fs 0).B₂).eval
            ((cExtL0 r n m₂ N' d' B₁ B₂ (fs 0).W (fs 0).B₁).eval _))) = _
        rw [cExtL0_eval (by omega) (by omega) (by omega), cExtL1_cyclicBaseConv_eval hN',
          cExtL2_eval (by omega) (by omega), cExtL3_eval (by omega) (by omega),
          ← CyclicBaseConvLayer.eval_def]
      rw [evalCyclicLayerSeq_cast (by ring), evalCyclicLayerSeq_append,
        packRememberInput_eq_placeBlock, Nat.add_zero, hstep,
        ← Nat.add_zero (r + n), ← packRememberInput_eq_placeBlock 0 N' v₁ ((fs 0).eval x) v₂,
        hls_tail v₁ ((fs 0).eval x) v₂, rememberMap_def, rememberMap_def,
        ← evalCyclicLayerSeq_succ]

end Papers.arxiv_2503_12295
