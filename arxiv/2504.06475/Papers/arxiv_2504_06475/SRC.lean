module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixQR
public import Papers.arxiv_2504_06475.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Successive Randomized Compression: Algorithm 1 and Right-Canonical Form (`arXiv:2504.06475v2`)

Formalizes Algorithm 1 (`alg:rand-MPO--MPS`, Section 3) of Camaño–Epperly–Tropp (*Successive
randomized compression: A randomized algorithm for the compressed MPO-MPS product*,
`arXiv:2504.06475v2`) under standard Lean axioms:

1. **Rank-agnostic thin QR factorization** (`thinQ`, `thinR`) built on
   `Matrix.exists_unitary_mul_isUpperTriangularRect` and
   `Matrix.exists_unitary_mul_isUpperTriangular`.
2. **Algorithm 1 (`alg:rand-MPO--MPS`)** (`srcSuffixRank`, `srcRank`, `srcPrefixSketch`,
   `srcSuffixEnv`, `srcUnfoldingSketch`, `srcRFactor`, `srcCompress`) and unconditional
   right-canonical form (`isRightCanonical_srcCompress`). Note: in `alg:rand-MPO--MPS`, line 8
   (`report.tex:658`) prints `ψ^{(n)}(c,e)` where the free index is `a` as in line 15.
3. **MPO prefix/suffix coordinate invariance** (`mpoPrefixMat_eq_of_eq_lt`,
   `mpoSuffixMat_eq_of_eq_ge`) for the contraction analysis in `SRCContraction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Matrix
open Matrix

/-! ### 1. Rank-Agnostic Thin QR Factorization -/

section ThinQR

private lemma exists_thinQR {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    ∃ (Q : Matrix (Fin M) (Fin (min M P)) ℂ) (R : Matrix (Fin (min M P)) (Fin P) ℂ),
      Qᴴ * Q = 1 ∧ R.IsUpperTriangularRect ∧ Y = Q * R := by
  by_cases hPM : P ≤ M
  · obtain ⟨U, hU, R₀, hR₀, _, hY⟩ := Matrix.exists_unitary_mul_isUpperTriangularRect hPM Y
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    let e : Fin P ≃ Fin (min M P) := finCongr (Nat.min_eq_right hPM).symm
    let Q : Matrix (Fin M) (Fin (min M P)) ℂ := (U.submatrix id (Fin.castLE hPM)).reindex
      (Equiv.refl _) e
    let R : Matrix (Fin (min M P)) (Fin P) ℂ := (R₀.submatrix (Fin.castLE hPM) id).reindex
      e (Equiv.refl _)
    refine ⟨Q, R, ?_, ?_, ?_⟩
    · ext i j
      have hsub := congrFun (congrFun hUU (Fin.castLE hPM (e.symm i))) (Fin.castLE hPM (e.symm j))
      simpa [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.symm.injective.eq_iff] using hsub
    · intro i j hij
      exact hR₀ hij
    · ext r c
      have hYr : Y r c = (U * R₀) r c := congrFun (congrFun hY r) c
      rw [hYr, Matrix.mul_apply, Matrix.mul_apply,
        ← Fintype.sum_equiv e (fun k : Fin P ↦ U r (Fin.castLE hPM k) * R₀ (Fin.castLE hPM k) c)
          (fun j : Fin (min M P) ↦ Q r j * R j c) (fun k ↦ by
            simp [Q, R, Matrix.reindex_apply, Matrix.submatrix_apply])]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ k.1 < P)]
      have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ k.1 < P), U r k * R₀ k c) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkge : ¬ k.1 < P := (Finset.mem_filter.mp hk).2
          have h0 : R₀ k c = 0 := hR₀ (lt_of_lt_of_le c.2 (not_lt.mp hkge))
          simp [h0]
      rw [hzero, add_zero]
      refine (Finset.sum_bij (fun k _ ↦ Fin.castLE hPM k) (fun k _ ↦ by simp [k.2])
        (fun a _ b _ h ↦ Fin.castLE_injective hPM h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ rfl)).symm
  · have hMP : M ≤ P := le_of_not_ge hPM
    let Ysq : Matrix (Fin M) (Fin M) ℂ := Y.submatrix id (Fin.castLE hMP)
    obtain ⟨U, hU, Rsq, hRsq, _, hYsq⟩ := Matrix.exists_unitary_mul_isUpperTriangular Ysq
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hUU' : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    let e : Fin M ≃ Fin (min M P) := finCongr (Nat.min_eq_left hMP).symm
    let Q : Matrix (Fin M) (Fin (min M P)) ℂ := U.reindex (Equiv.refl _) e
    let R : Matrix (Fin (min M P)) (Fin P) ℂ := (Uᴴ * Y).reindex e (Equiv.refl _)
    refine ⟨Q, R, ?_, ?_, ?_⟩
    · ext i j
      have hsub := congrFun (congrFun hUU (e.symm i)) (e.symm j)
      simpa [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.symm.injective.eq_iff] using hsub
    · intro i j hij
      have hjM : j.1 < M := lt_trans hij (e.symm i).2
      have heq : (Uᴴ * Y) (e.symm i) j = (Uᴴ * Ysq) (e.symm i) ⟨j.1, hjM⟩ := by
        simp [Ysq, Matrix.mul_apply]
      have hUR : Uᴴ * Ysq = Rsq := by
        rw [hYsq, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      change (Uᴴ * Y) (e.symm i) j = 0
      rw [heq, hUR]
      exact hRsq hij
    · ext r c
      have hmul : (Q * R) r c = ((U * Uᴴ) * Y) r c := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
        exact Fintype.sum_equiv e.symm (fun k ↦ Q r k * R k c)
          (fun k ↦ U r k * (Uᴴ * Y) k c) fun k ↦ by
            simp [Q, R, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hmul, hUU', Matrix.one_mul]

/-- The orthonormal `Q` factor of a rank-agnostic thin QR factorization of
`Y : Matrix (Fin M) (Fin P) ℂ`. -/
def thinQ {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) : Matrix (Fin M) (Fin (min M P)) ℂ :=
  (exists_thinQR Y).choose

/-- The rectangular upper-triangular `R` factor of a rank-agnostic thin QR factorization of
`Y : Matrix (Fin M) (Fin P) ℂ`. -/
def thinR {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) : Matrix (Fin (min M P)) (Fin P) ℂ :=
  (exists_thinQR Y).choose_spec.choose

/-- `thinQ Y` has orthonormal columns (`(thinQ Y)ᴴ * thinQ Y = 1`). -/
theorem thinQ_conjTranspose_mul_self {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    (thinQ Y)ᴴ * thinQ Y = 1 :=
  (exists_thinQR Y).choose_spec.choose_spec.1

/-- `thinR Y` is rectangular upper triangular. -/
theorem thinR_isUpperTriangularRect {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    (thinR Y).IsUpperTriangularRect :=
  (exists_thinQR Y).choose_spec.choose_spec.2.1

/-- Factorization identity `Y = thinQ Y * thinR Y`. -/
theorem thinQR_eq {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    Y = thinQ Y * thinR Y :=
  (exists_thinQR Y).choose_spec.choose_spec.2.2

/-- The column space of `Y` is contained in the column space of `thinQ Y`. -/
theorem range_le_range_thinQ {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    LinearMap.range Y.toEuclideanLin ≤ LinearMap.range (thinQ Y).toEuclideanLin := by
  conv_lhs => rw [thinQR_eq Y, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]
  exact LinearMap.range_comp_le_range _ _

/-- `Matrix.colProj (thinQ Y) = thinQ Y * (thinQ Y)ᴴ`. -/
theorem colProj_thinQ {M P : ℕ} (Y : Matrix (Fin M) (Fin P) ℂ) :
    Matrix.colProj (thinQ Y) = thinQ Y * (thinQ Y)ᴴ :=
  colProj_eq_mul_conjTranspose_of_orthonormalCols (thinQ_conjTranspose_mul_self Y)

end ThinQR

/-! ### 2. Bond-Dimension Profile and Algorithm 1 (`alg:rand-MPO--MPS`) -/

section Algorithm1

/-- Suffix bond-dimension sequence at distance `m` from the right boundary in Algorithm 1:
`1` at `m = 0` and `min (d * srcSuffixRank d χBar m) χBar` at step `m + 1`. -/
def srcSuffixRank (d χBar : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => min (d * srcSuffixRank d χBar m) χBar

/-- Base case `m = 0` of `srcSuffixRank`. -/
@[simp]
theorem srcSuffixRank_zero (d χBar : ℕ) : srcSuffixRank d χBar 0 = 1 := by rfl

/-- Step equation of `srcSuffixRank`. -/
@[simp]
theorem srcSuffixRank_succ (d χBar m : ℕ) :
    srcSuffixRank d χBar (m + 1) = min (d * srcSuffixRank d χBar m) χBar := by rfl

/-- Bond-dimension profile `r : Fin (n + 1) → ℕ` produced by Algorithm 1 (`alg:rand-MPO--MPS`),
with boundary ranks `1` and interior bond ranks capped by `χBar` and `d^(n - k)`. -/
def srcRank (d χBar n : ℕ) (k : Fin (n + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = n then 1 else srcSuffixRank d χBar (n - k.1)

/-- Left boundary bond rank of `srcRank` is `1`. -/
@[simp]
theorem srcRank_zero (d χBar n : ℕ) : srcRank d χBar n 0 = 1 := by
  simp [srcRank]

/-- Right boundary bond rank of `srcRank` is `1`. -/
@[simp]
theorem srcRank_last (d χBar n : ℕ) : srcRank d χBar n (Fin.last n) = 1 := by
  simp [srcRank]

instance instNeZeroSrcRankZero (d χBar n : ℕ) : NeZero (srcRank d χBar n 0) :=
  ⟨by simp⟩

instance instNeZeroSrcRankLast (d χBar n : ℕ) : NeZero (srcRank d χBar n (Fin.last n)) :=
  ⟨by simp⟩

/-- Every nonzero cut `0 < k ≤ n` satisfies `srcRank d χBar n k = srcSuffixRank d χBar (n - k)`. -/
theorem srcRank_eq_srcSuffixRank {d χBar n : ℕ} {k : Fin (n + 1)} (hk : 0 < k.1) :
    srcRank d χBar n k = srcSuffixRank d χBar (n - k.1) := by
  by_cases hkn : k.1 = n
  · simp [srcRank, hkn]
  · simp [srcRank, hk.ne', hkn]

/-- Interior bond ranks of `srcRank` satisfy `srcRank d χBar n k ≤ χBar`. -/
theorem srcRank_interior_le (d χBar n : ℕ) (k : Fin (n + 1)) (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n) :
    srcRank d χBar n k ≤ χBar := by
  simp only [srcRank, hk0, hkn, or_self, ↓reduceIte]
  have hm : 1 ≤ n - k.1 := Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkn)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k.1 ≠ 0)
  rw [hm', srcSuffixRank_succ]
  exact min_le_right _ _

/-- At every interior site `j : Fin n` (`0 < j.1`), the left bond dimension equals
`min (d * srcRank d χBar n j.succ) χBar`. -/
theorem srcRank_interior_eq (d χBar : ℕ) {n : ℕ} (j : Fin n) (hj : 0 < j.1) :
    srcRank d χBar n j.castSucc = min (d * srcRank d χBar n j.succ) χBar := by
  have hjc : 0 < j.castSucc.1 := hj
  have hjs : 0 < j.succ.1 := Nat.succ_pos j.1
  rw [srcRank_eq_srcSuffixRank hjc, srcRank_eq_srcSuffixRank hjs]
  have hsub : n - j.castSucc.1 = (n - j.succ.1) + 1 := by
    change n - j.1 = (n - (j.1 + 1)) + 1
    omega
  rw [hsub, srcSuffixRank_succ]

/-- Forward left-to-right Khatri–Rao prefix sketch tensors `C^{(k)}(a, b, c)`
(`report.tex:649-652`). Base `k = 0` represents the boundary identity `δ_{b,0} δ_{c,0}`. -/
def srcPrefixSketch {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) :
    (k : ℕ) → (hk : k ≤ n - 1) →
      Fin χBar → Fin (D ⟨k, by omega⟩) → Fin (χ ⟨k, by omega⟩) → ℂ
  | 0, _, _, b, c => if b.1 = 0 ∧ c.1 = 0 then 1 else 0
  | k + 1, hk, a, b, c =>
      ∑ b₀ : Fin (D ⟨k, by omega⟩), ∑ c₀ : Fin (χ ⟨k, by omega⟩),
        ∑ s : Fin d, ∑ t : Fin d,
          srcPrefixSketch H ψ Ω k (Nat.le_of_succ_le hk) a b₀ c₀ *
            Ω ⟨k, hk⟩ s a * H.cores ⟨k, by omega⟩ b₀ s t b * ψ.cores ⟨k, by omega⟩ c₀ t c

/-- Base case `k = 0` of `srcPrefixSketch`. -/
@[simp]
theorem srcPrefixSketch_zero {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ) (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (h₀ : 0 ≤ n - 1) (a : Fin χBar)
    (b : Fin (D ⟨0, Nat.zero_lt_succ n⟩)) (c : Fin (χ ⟨0, Nat.zero_lt_succ n⟩)) :
    srcPrefixSketch H ψ Ω 0 h₀ a b c = if b.1 = 0 ∧ c.1 = 0 then 1 else 0 := by rfl

/-- Step equation `k + 1` of `srcPrefixSketch`. -/
@[simp]
theorem srcPrefixSketch_succ {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ) (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (k : ℕ) (hk : k + 1 ≤ n - 1) (a : Fin χBar)
    (b : Fin (D ⟨k + 1, by omega⟩)) (c : Fin (χ ⟨k + 1, by omega⟩)) :
    srcPrefixSketch H ψ Ω (k + 1) hk a b c =
      ∑ b₀ : Fin (D ⟨k, by omega⟩), ∑ c₀ : Fin (χ ⟨k, by omega⟩),
        ∑ s : Fin d, ∑ t : Fin d,
          srcPrefixSketch H ψ Ω k (Nat.le_of_succ_le hk) a b₀ c₀ *
            Ω ⟨k, hk⟩ s a * H.cores ⟨k, by omega⟩ b₀ s t b * ψ.cores ⟨k, by omega⟩ c₀ t c := by
  rfl

/-- Contraction forming the unfolding matrix `Y^{(j)}` at site `j` from the prefix sketch
`C^{(j)}` and an arbitrary suffix environment `Snext`. -/
def srcUnfoldingOfEnv {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (j : Fin n)
    (Snext : Fin (χ j.succ) → Fin (D j.succ) → Fin (srcRank d χBar n j.succ) → ℂ) :
    Matrix (Fin (d * srcRank d χBar n j.succ)) (Fin χBar) ℂ :=
  Matrix.of fun rowIdx a ↦
    let (s, β) := finProdFinEquiv.symm rowIdx
    ∑ d₀ : Fin (D j.castSucc), ∑ e₀ : Fin (χ j.castSucc),
      ∑ f₀ : Fin (D j.succ), ∑ t : Fin d, ∑ h₀ : Fin (χ j.succ),
        srcPrefixSketch H ψ Ω j.1 (by omega) a d₀ e₀ *
          H.cores j d₀ s t f₀ * ψ.cores j e₀ t h₀ * Snext h₀ f₀ β

/-- Entrywise evaluation of `srcUnfoldingOfEnv`. -/
@[simp]
theorem srcUnfoldingOfEnv_apply {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (j : Fin n)
    (Snext : Fin (χ j.succ) → Fin (D j.succ) → Fin (srcRank d χBar n j.succ) → ℂ)
    (rowIdx : Fin (d * srcRank d χBar n j.succ)) (a : Fin χBar) :
    srcUnfoldingOfEnv H ψ Ω j Snext rowIdx a =
      let (s, β) := finProdFinEquiv.symm rowIdx
      ∑ d₀ : Fin (D j.castSucc), ∑ e₀ : Fin (χ j.castSucc),
        ∑ f₀ : Fin (D j.succ), ∑ t : Fin d, ∑ h₀ : Fin (χ j.succ),
          srcPrefixSketch H ψ Ω j.1 (by omega) a d₀ e₀ *
            H.cores j d₀ s t f₀ * ψ.cores j e₀ t h₀ * Snext h₀ f₀ β := by rfl

/-- Right-to-left suffix environment tensors `S^{(k)}(a, b, c)` in Algorithm 1
(`report.tex:658,665`), indexed by cut `k` (`0 < k ≤ n`), with base `k = n` giving the
boundary identity `δ_{a,0} δ_{b,0}`. -/
def srcSuffixEnv {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) :
    Fin (χ ⟨k, Nat.lt_succ_of_le hkn⟩) →
      Fin (D ⟨k, Nat.lt_succ_of_le hkn⟩) →
      Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hkn⟩) → ℂ :=
  if hlt : k < n then
    let j : Fin n := ⟨k, hlt⟩
    let Snext := srcSuffixEnv H ψ Ω (k + 1) (Nat.succ_pos k) hlt
    let Q := thinQ (srcUnfoldingOfEnv H ψ Ω j Snext)
    fun a b c ↦
      let α := Fin.cast (srcRank_interior_eq d χBar j hk0) c
      ∑ s : Fin d, ∑ e : Fin (srcRank d χBar n j.succ),
        ∑ f : Fin (D j.succ), ∑ t : Fin d, ∑ h : Fin (χ j.succ),
          star (Q (finProdFinEquiv (s, e)) α) *
            H.cores j b s t f * ψ.cores j a t h * Snext h f e
  else
    fun a b _ ↦ if a.1 = 0 ∧ b.1 = 0 then 1 else 0
termination_by n - k
decreasing_by omega

/-- Base case `k = n` of `srcSuffixEnv` (`1 ≤ n`). -/
@[simp]
theorem srcSuffixEnv_last {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (hn : 0 < n)
    (H : MPO n d D) (ψ : MPS n d χ) (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (a : Fin (χ (Fin.last n))) (b : Fin (D (Fin.last n)))
    (c : Fin (srcRank d χBar n (Fin.last n))) :
    srcSuffixEnv H ψ Ω n hn le_rfl a b c = if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
  rw [srcSuffixEnv]; simp

/-- Unfolding sketch matrix `Y^{(j)}` at site `j : Fin n` (`0 < j.1`) in Algorithm 1
(`report.tex:655,662`), viewed as a `(d · r_{j+1}) × χBar` matrix. -/
def srcUnfoldingSketch {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (j : Fin n) :
    Matrix (Fin (d * srcRank d χBar n j.succ)) (Fin χBar) ℂ :=
  srcUnfoldingOfEnv H ψ Ω j (srcSuffixEnv H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2)

/-- Definitional unfolding of `srcUnfoldingSketch`. -/
theorem srcUnfoldingSketch_def {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (j : Fin n) :
    srcUnfoldingSketch H ψ Ω j =
      srcUnfoldingOfEnv H ψ Ω j (srcSuffixEnv H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2) := by rfl

/-- Recursive step `0 < k < n` of `srcSuffixEnv` expressed via `thinQ (srcUnfoldingSketch ...)`. -/
theorem srcSuffixEnv_step {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ) (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    {k : ℕ} (hk0 : 0 < k) (hlt : k < n)
    (a : Fin (χ ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hlt.le⟩)) :
    srcSuffixEnv H ψ Ω k hk0 hlt.le a b c =
      let j : Fin n := ⟨k, hlt⟩
      let Q := thinQ (srcUnfoldingSketch H ψ Ω j)
      let α := Fin.cast (srcRank_interior_eq d χBar j hk0) c
      ∑ s : Fin d, ∑ e : Fin (srcRank d χBar n j.succ),
        ∑ f : Fin (D j.succ), ∑ t : Fin d, ∑ h : Fin (χ j.succ),
          star (Q (finProdFinEquiv (s, e)) α) * H.cores j b s t f * ψ.cores j a t h *
            srcSuffixEnv H ψ Ω (k + 1) (Nat.succ_pos k) hlt h f e := by
  conv_lhs => rw [srcSuffixEnv]
  simp only [hlt, ↓reduceDIte, srcUnfoldingSketch]

/-- Triangular factor `R^{(j)}` from the QR factorization `Y^{(j)} = η^{(j)} · R^{(j)}` at site
`j : Fin n` (`0 < j.1`, `report.tex:656,663`). -/
def srcRFactor {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (j : Fin n) (hj : 0 < j.1) :
    Matrix (Fin (srcRank d χBar n j.castSucc)) (Fin χBar) ℂ :=
  (thinR (srcUnfoldingSketch H ψ Ω j)).submatrix
    (Fin.cast (srcRank_interior_eq d χBar j hj)) id

/-- Output MPS `η = srcCompress H ψ χBar Ω` of Algorithm 1 (`alg:rand-MPO--MPS`,
`report.tex:640-672`). -/
def srcCompress {n d : ℕ} (χBar : ℕ) {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) :
    MPS n d (srcRank d χBar n) where
  cores j α s β :=
    if hj : 0 < j.1 then
      thinQ (srcUnfoldingSketch H ψ Ω j) (finProdFinEquiv (s, β))
        (Fin.cast (srcRank_interior_eq d χBar j hj) α)
    else
      have hj0 : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
      ∑ f₀ : Fin (D j.succ), ∑ t : Fin d, ∑ h₀ : Fin (χ j.succ),
        H.cores j ⟨0, by rw [hj0]; exact NeZero.pos (D 0)⟩ s t f₀ *
          ψ.cores j ⟨0, by rw [hj0]; exact NeZero.pos (χ 0)⟩ t h₀ *
          srcSuffixEnv H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2 h₀ f₀ β

/-- Evaluation of `srcCompress` core at an interior site `0 < j.1`. -/
@[simp]
theorem srcCompress_cores_pos {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    {j : Fin n} (hj : 0 < j.1)
    (α : Fin (srcRank d χBar n j.castSucc)) (s : Fin d)
    (β : Fin (srcRank d χBar n j.succ)) :
    (srcCompress χBar H ψ Ω).cores j α s β =
      thinQ (srcUnfoldingSketch H ψ Ω j) (finProdFinEquiv (s, β))
        (Fin.cast (srcRank_interior_eq d χBar j hj) α) := by
  simp [srcCompress, hj]

/-- Evaluation of `srcCompress` core at the left boundary site `j = 0`. -/
@[simp]
theorem srcCompress_cores_zero {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (hn : 0 < n) (α : Fin (srcRank d χBar n 0)) (s : Fin d)
    (β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩)) :
    (srcCompress χBar H ψ Ω).cores ⟨0, hn⟩ α s β =
      ∑ f₀ : Fin (D ⟨1, Nat.succ_lt_succ hn⟩), ∑ t : Fin d,
        ∑ h₀ : Fin (χ ⟨1, Nat.succ_lt_succ hn⟩),
          H.cores ⟨0, hn⟩ ⟨0, NeZero.pos (D 0)⟩ s t f₀ *
            ψ.cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ 0)⟩ t h₀ *
            srcSuffixEnv H ψ Ω 1 Nat.zero_lt_one hn h₀ f₀ β := by
  simp [srcCompress]

/-- Algorithm 1 (`srcCompress`) unconditionally outputs an MPS in right-canonical form
(`IsRightCanonical`). -/
theorem isRightCanonical_srcCompress {n d : ℕ} (χBar : ℕ) {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) :
    IsRightCanonical (srcCompress χBar H ψ Ω) := by
  rw [isRightCanonical_def]
  intro j hj
  ext α₁ α₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, TensorTrain.coreRightMat_apply,
    srcCompress_cores_pos H ψ Ω hj, Matrix.one_apply]
  let Q := thinQ (srcUnfoldingSketch H ψ Ω j)
  let α₁' := Fin.cast (srcRank_interior_eq d χBar j hj) α₁
  let α₂' := Fin.cast (srcRank_interior_eq d χBar j hj) α₂
  have hsum : (∑ s : Fin d, ∑ β : Fin (srcRank d χBar n j.succ),
      Q (finProdFinEquiv (s, β)) α₁' * star (Q (finProdFinEquiv (s, β)) α₂')) =
      (Qᴴ * Q) α₂' α₁' := by
    rw [Matrix.mul_apply, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hsum, thinQ_conjTranspose_mul_self, Matrix.one_apply]
  by_cases h : α₁ = α₂
  · subst h; simp [α₁', α₂']
  · have hcast : α₂' ≠ α₁' := fun heq ↦
      h (Fin.ext (by simpa [α₁', α₂'] using congrArg Fin.val heq)).symm
    simp [h, hcast]

end Algorithm1

/-! ### 3. MPO Prefix and Suffix Coordinate Invariance -/

section MPOInvariance

variable {n d : ℕ} {D : Fin (n + 1) → ℕ}

/-- `H.prefixMat k` depends only on coordinates `q < k`. -/
theorem mpoPrefixMat_eq_of_eq_lt (H : MPO n d D) (k : ℕ) (hk : k ≤ n)
    {s₁ s₂ t₁ t₂ : Fin n → Fin d} (hs : ∀ q : Fin n, q.1 < k → s₁ q = s₂ q)
    (ht : ∀ q : Fin n, q.1 < k → t₁ q = t₂ q) :
    H.prefixMat k hk s₁ t₁ = H.prefixMat k hk s₂ t₂ := by
  induction k with
  | zero =>
    rw [TensorTrain.TTOperator.prefixMat_zero, TensorTrain.TTOperator.prefixMat_zero]
  | succ k ih =>
    rw [TensorTrain.TTOperator.prefixMat_succ, TensorTrain.TTOperator.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (fun q hq ↦ hs q (Nat.lt_succ_of_lt hq))
        (fun q hq ↦ ht q (Nat.lt_succ_of_lt hq)),
      hs ⟨k, hk⟩ (Nat.lt_succ_self k), ht ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- `H.suffixMat k` depends only on coordinates `q ≥ k`. -/
theorem mpoSuffixMat_eq_of_eq_ge (H : MPO n d D) (k : ℕ) (hk : k ≤ n)
    {s₁ s₂ t₁ t₂ : Fin n → Fin d} (hs : ∀ q : Fin n, k ≤ q.1 → s₁ q = s₂ q)
    (ht : ∀ q : Fin n, k ≤ q.1 → t₁ q = t₂ q) :
    H.suffixMat k hk s₁ t₁ = H.suffixMat k hk s₂ t₂ := by
  have hgen : ∀ (m k : ℕ) (hk : k ≤ n), n - k = m →
      (∀ q : Fin n, k ≤ q.1 → s₁ q = s₂ q) →
      (∀ q : Fin n, k ≤ q.1 → t₁ q = t₂ q) →
      H.suffixMat k hk s₁ t₁ = H.suffixMat k hk s₂ t₂ := by
    intro m
    induction m with
    | zero =>
      intro k hk hm _ _
      have hkn : k = n := by omega
      subst hkn
      simp
    | succ m ih =>
      intro k hk hm hs' ht'
      have hlt : k < n := by omega
      rw [H.suffixMat_eq_slice_mul k hlt s₁ t₁, H.suffixMat_eq_slice_mul k hlt s₂ t₂,
        hs' ⟨k, hlt⟩ le_rfl, ht' ⟨k, hlt⟩ le_rfl,
        ih (k + 1) hlt (by omega) (fun q hq ↦ hs' q (Nat.le_of_succ_le hq))
          (fun q hq ↦ ht' q (Nat.le_of_succ_le hq))]
  exact hgen (n - k) k hk rfl hs ht

end MPOInvariance

end Papers.arxiv_2504_06475

end

end
