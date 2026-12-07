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

public import Papers.arxiv_2504_06475.SRCExact
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Successive Randomized Compression for Linear Combinations (`arXiv:2504.06475v2`, Section 3.6)

Formalizes the Section 3.6 extension (`report.tex:706-718`) of Algorithm 1 for compressing a
linear combination of MPO–MPS products `∑ i : Fin t, α i * H i |ψ i⟩` (`mpoMpsLinearCombo`)
under standard Lean axioms:

1. **Linear-combination SRC algorithm** (`srcLinearComboSuffixEnv`, `srcLinearComboUnfolding`,
   `srcLinearCombo`) and unconditional right-canonical form (`isRightCanonical_srcLinearCombo`).
2. **Contraction identities and exact recovery** (`srcLinearComboSuffixEnv_eq_tail_mul`,
   `srcLinearComboUnfolding_eq`, `srcLinearCombo_eval_eq_tailProj`, `srcLinearCombo_exact_real`,
   `srcLinearCombo_exact_complex` for `0 < n`). Note: `report.tex:711` prints `\alpha` without
   subscript `i` in the display equation, whereas `report.tex:714,716` write `\alpha_i`.
3. **Concrete non-vacuity witness** (`exists_fin_three_src_and_linearCombo_witness`) on `n = 3`,
   `d = 2`, `χBar = 2`, `t = 2` with rank-2 unfolding (`|000⟩ + i |111⟩`), deterministic exact
   recovery, and almost-sure exact recovery under real and complex Khatri–Rao Gaussian ensembles.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Matrix
open Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability TensorTrain

/-! ### 1. Section 3.6 Linear-Combination SRC Algorithm -/

section LinearComboAlgorithm

/-- Linear combination `∑ i, α i * (H i |ψ i⟩)` of `t` MPO–MPS products on `n` sites with
physical dimension `d` (Section 3.6, `report.tex:711`). -/
def mpoMpsLinearCombo {n d t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i)) : (Fin n → Fin d) → ℂ :=
  fun s ↦ ∑ i : Fin t, α i * mpoApplyMPS (H i) (ψ i) s

/-- Definitional unfolding of `mpoMpsLinearCombo`. -/
theorem mpoMpsLinearCombo_def {n d t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i)) :
    mpoMpsLinearCombo α H ψ = fun s ↦ ∑ i : Fin t, α i * mpoApplyMPS (H i) (ψ i) s := by rfl

/-- Entrywise evaluation of `mpoMpsLinearCombo`. -/
@[simp]
theorem mpoMpsLinearCombo_apply {n d t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i)) (s : Fin n → Fin d) :
    mpoMpsLinearCombo α H ψ s = ∑ i : Fin t, α i * mpoApplyMPS (H i) (ψ i) s := by rfl

/-- Unfolding linearity for `mpoMpsLinearCombo`. -/
theorem suffixPrefixUnfolding_mpoMpsLinearCombo {n d t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i)) (k : ℕ) (hk : k ≤ n) :
    suffixPrefixUnfolding k hk (mpoMpsLinearCombo α H ψ) =
      ∑ i : Fin t, α i • suffixPrefixUnfolding k hk (mpoApplyMPS (H i) (ψ i)) := by
  ext row col
  simp [mpoMpsLinearCombo_apply, Matrix.sum_apply, smul_eq_mul]

/-- Right-to-left suffix environment tensors `S_i^{(k)}` maintained jointly across all `t`
summands in the Section 3.6 linear-combination extension (`report.tex:714-715`). -/
def srcLinearComboSuffixEnv {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) :
    ∀ i : Fin t,
      Fin (χ i ⟨k, Nat.lt_succ_of_le hkn⟩) →
      Fin (D i ⟨k, Nat.lt_succ_of_le hkn⟩) →
      Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hkn⟩) → ℂ :=
  if hlt : k < n then
    let j : Fin n := ⟨k, hlt⟩
    let Snext := srcLinearComboSuffixEnv α H ψ Ω (k + 1) (Nat.succ_pos k) hlt
    let Y := ∑ i : Fin t, α i • srcUnfoldingOfEnv (H i) (ψ i) Ω j (Snext i)
    let Q := thinQ Y
    fun i a b c ↦
      let c' := Fin.cast (srcRank_interior_eq d χBar j hk0) c
      ∑ s : Fin d, ∑ e : Fin (srcRank d χBar n j.succ),
        ∑ f : Fin (D i j.succ), ∑ r : Fin d, ∑ h : Fin (χ i j.succ),
          star (Q (finProdFinEquiv (s, e)) c') *
            (H i).cores j b s r f * (ψ i).cores j a r h * Snext i h f e
  else
    fun _ a b _ ↦ if a.1 = 0 ∧ b.1 = 0 then 1 else 0
termination_by n - k
decreasing_by omega

/-- Base case `k = n` of `srcLinearComboSuffixEnv` (`1 ≤ n`). -/
@[simp]
theorem srcLinearComboSuffixEnv_last {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)] (hn : 0 < n)
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (i : Fin t)
    (a : Fin (χ i (Fin.last n))) (b : Fin (D i (Fin.last n)))
    (c : Fin (srcRank d χBar n (Fin.last n))) :
    srcLinearComboSuffixEnv α H ψ Ω n hn le_rfl i a b c =
      if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
  rw [srcLinearComboSuffixEnv]
  simp

/-- Combined global unfolding matrix `Y^{(j)} = ∑ i, α i • Y_i^{(j)}` in Section 3.6
(`report.tex:714`). -/
def srcLinearComboUnfolding {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (j : Fin n) :
    Matrix (Fin (d * srcRank d χBar n j.succ)) (Fin χBar) ℂ :=
  ∑ i : Fin t,
    α i • srcUnfoldingOfEnv (H i) (ψ i) Ω j
      (srcLinearComboSuffixEnv α H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2 i)

/-- Definitional unfolding of `srcLinearComboUnfolding`. -/
theorem srcLinearComboUnfolding_def {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (j : Fin n) :
    srcLinearComboUnfolding α H ψ Ω j =
      ∑ i : Fin t,
        α i • srcUnfoldingOfEnv (H i) (ψ i) Ω j
          (srcLinearComboSuffixEnv α H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2 i) := by rfl

/-- Recursive step `0 < k < n` of `srcLinearComboSuffixEnv`. -/
theorem srcLinearComboSuffixEnv_step {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    {k : ℕ} (hk0 : 0 < k) (hlt : k < n) (i : Fin t)
    (a : Fin (χ i ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (b : Fin (D i ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hlt.le⟩)) :
    srcLinearComboSuffixEnv α H ψ Ω k hk0 hlt.le i a b c =
      let j : Fin n := ⟨k, hlt⟩
      let Q := thinQ (srcLinearComboUnfolding α H ψ Ω j)
      let c' := Fin.cast (srcRank_interior_eq d χBar j hk0) c
      ∑ s : Fin d, ∑ e : Fin (srcRank d χBar n j.succ),
        ∑ f : Fin (D i j.succ), ∑ r : Fin d, ∑ h : Fin (χ i j.succ),
          star (Q (finProdFinEquiv (s, e)) c') * (H i).cores j b s r f * (ψ i).cores j a r h *
            srcLinearComboSuffixEnv α H ψ Ω (k + 1) (Nat.succ_pos k) hlt i h f e := by
  conv_lhs => rw [srcLinearComboSuffixEnv]
  simp only [hlt, ↓reduceDIte, srcLinearComboUnfolding]

/-- Output MPS `η = srcLinearCombo χBar α H ψ Ω` produced by the Section 3.6 linear-combination
extension of SRC (`report.tex:706-718`). -/
def srcLinearCombo {n d : ℕ} (χBar : ℕ) {t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) :
    MPS n d (srcRank d χBar n) where
  cores j c s β :=
    if hj : 0 < j.1 then
      thinQ (srcLinearComboUnfolding α H ψ Ω j) (finProdFinEquiv (s, β))
        (Fin.cast (srcRank_interior_eq d χBar j hj) c)
    else
      have hj0 : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
      ∑ i : Fin t, α i *
        ∑ f₀ : Fin (D i j.succ), ∑ r : Fin d, ∑ h₀ : Fin (χ i j.succ),
          (H i).cores j ⟨0, by rw [hj0]; exact NeZero.pos (D i 0)⟩ s r f₀ *
            (ψ i).cores j ⟨0, by rw [hj0]; exact NeZero.pos (χ i 0)⟩ r h₀ *
            srcLinearComboSuffixEnv α H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2 i h₀ f₀ β

/-- Evaluation of `srcLinearCombo` core at an interior site `0 < j.1`. -/
@[simp]
theorem srcLinearCombo_cores_pos {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    {j : Fin n} (hj : 0 < j.1)
    (c : Fin (srcRank d χBar n j.castSucc)) (s : Fin d)
    (β : Fin (srcRank d χBar n j.succ)) :
    (srcLinearCombo χBar α H ψ Ω).cores j c s β =
      thinQ (srcLinearComboUnfolding α H ψ Ω j) (finProdFinEquiv (s, β))
        (Fin.cast (srcRank_interior_eq d χBar j hj) c) := by
  simp [srcLinearCombo, hj]

/-- Evaluation of `srcLinearCombo` core at the left boundary site `j = 0`. -/
@[simp]
theorem srcLinearCombo_cores_zero {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (hn : 0 < n) (c : Fin (srcRank d χBar n 0)) (s : Fin d)
    (β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩)) :
    (srcLinearCombo χBar α H ψ Ω).cores ⟨0, hn⟩ c s β =
      ∑ i : Fin t, α i *
        ∑ f₀ : Fin (D i ⟨1, Nat.succ_lt_succ hn⟩), ∑ r : Fin d,
          ∑ h₀ : Fin (χ i ⟨1, Nat.succ_lt_succ hn⟩),
            (H i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (D i 0)⟩ s r f₀ *
              (ψ i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ i 0)⟩ r h₀ *
              srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i h₀ f₀ β := by
  simp [srcLinearCombo]

/-- The linear-combination algorithm `srcLinearCombo` unconditionally outputs an MPS in
right-canonical form (`IsRightCanonical`). -/
theorem isRightCanonical_srcLinearCombo {n d : ℕ} (χBar : ℕ) {t : ℕ}
    {D χ : Fin t → Fin (n + 1) → ℕ} [∀ i, NeZero (D i 0)] [∀ i, NeZero (χ i 0)]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) :
    IsRightCanonical (srcLinearCombo χBar α H ψ Ω) := by
  rw [isRightCanonical_def]
  intro j hj
  ext c₁ c₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, TensorTrain.coreRightMat_apply,
    srcLinearCombo_cores_pos α H ψ Ω hj, Matrix.one_apply]
  let Q := thinQ (srcLinearComboUnfolding α H ψ Ω j)
  let c₁' := Fin.cast (srcRank_interior_eq d χBar j hj) c₁
  let c₂' := Fin.cast (srcRank_interior_eq d χBar j hj) c₂
  have hsum : (∑ s : Fin d, ∑ β : Fin (srcRank d χBar n j.succ),
      Q (finProdFinEquiv (s, β)) c₁' * star (Q (finProdFinEquiv (s, β)) c₂')) =
      (Qᴴ * Q) c₂' c₁' := by
    rw [Matrix.mul_apply, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hsum, thinQ_conjTranspose_mul_self, Matrix.one_apply]
  by_cases h : c₁ = c₂
  · subst h; simp [c₁', c₂']
  · have hcast : c₂' ≠ c₁' := fun heq ↦
      h (Fin.ext (by simpa [c₁', c₂'] using congrArg Fin.val heq)).symm
    simp [h, hcast]

end LinearComboAlgorithm

/-! ### 2. Contraction Identities and Exact Recovery for Linear Combinations -/

section LinearComboExact

/-- Exact contraction identity for `srcLinearComboSuffixEnv`: for `η = srcLinearCombo ...`,
`0 < k ≤ n`, and each summand `i : Fin t`, `srcLinearComboSuffixEnv α H ψ Ω k hk0 hk i a b c`
equals `((mpsTailMat η hd k hk)ᴴ * mpoMpsSuffix (H i) (ψ i) hd k hk) c (b, a)`. -/
theorem srcLinearComboSuffixEnv_eq_tail_mul {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ n) (i : Fin t)
    (a : Fin (χ i ⟨k, Nat.lt_succ_of_le hk⟩))
    (b : Fin (D i ⟨k, Nat.lt_succ_of_le hk⟩))
    (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hk⟩)) :
    srcLinearComboSuffixEnv α H ψ Ω k hk0 hk i a b c =
      ((mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd k hk)ᴴ *
        mpoMpsSuffix (H i) (ψ i) hd k hk) c (b, a) := by
  have hgen : ∀ (m k : ℕ) (hk0 : 0 < k) (hk : k ≤ n), n - k = m →
      ∀ (a : Fin (χ i ⟨k, Nat.lt_succ_of_le hk⟩))
        (b : Fin (D i ⟨k, Nat.lt_succ_of_le hk⟩))
        (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hk⟩)),
      srcLinearComboSuffixEnv α H ψ Ω k hk0 hk i a b c =
        ((mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd k hk)ᴴ *
          mpoMpsSuffix (H i) (ψ i) hd k hk) c (b, a) := by
    intro m
    induction m with
    | zero =>
      intro k hk0 hk hm a b c
      have hkn : k = n := by omega
      subst k
      have hn : 0 < n := hk0
      have hc2 : c.1 < srcRank d χBar n (Fin.last n) := c.2
      rw [srcRank_last] at hc2
      have hc0 : c = ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ :=
        Fin.ext (Nat.lt_one_iff.mp hc2)
      rw [hc0]
      change srcLinearComboSuffixEnv α H ψ Ω n hn le_rfl i a b
          ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ = _
      rw [srcLinearComboSuffixEnv_last hn, Matrix.mul_apply]
      have hsub : Subsingleton (Fin (n - n) → Fin d) :=
        ⟨fun x y ↦ funext fun q ↦ Fin.elim0 (by simpa using q)⟩
      let row₀ : Fin (n - n) → Fin d := fun q ↦ Fin.elim0 (by simpa using q)
      rw [Finset.sum_eq_single row₀ (fun r _ hne ↦ absurd (Subsingleton.elim r row₀) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [Matrix.conjTranspose_apply, mpsTailMat_last, mpoMpsSuffix_apply,
        ite_true, star_one, one_mul]
      rw [Finset.sum_eq_single row₀ (fun r _ hne ↦ absurd (Subsingleton.elim r row₀) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [TTOperator.suffixMat_last, TTDecomposition.suffixMat_last, Matrix.one_apply]
      have ha : (a = ⟨0, NeZero.pos (χ i (Fin.last n))⟩) ↔ a.1 = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
      have hb : (b = ⟨0, NeZero.pos (D i (Fin.last n))⟩) ↔ b.1 = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0 <;> simp [ha, hb, ha0, hb0]
    | succ m ih =>
      intro k hk0 hk hm a b c
      have hlt : k < n := by omega
      let j : Fin n := ⟨k, hlt⟩
      rw [srcLinearComboSuffixEnv_step α H ψ Ω hk0 hlt i a b c]
      refine srcSuffixEnv_step_eq_tail_mul (H i) (ψ i) hd hk0 hlt
        (thinQ (srcLinearComboUnfolding α H ψ Ω j))
        (mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd (k + 1) hlt)
        (mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd k hlt.le) ?_
        (fun h f e ↦ srcLinearComboSuffixEnv α H ψ Ω (k + 1) (Nat.succ_pos k) hlt i h f e)
        (fun h f e ↦ ih (k + 1) (Nat.succ_pos k) hlt (by omega) h f e) a b c
      rw [mpsTailMat_eq_tailStepIsometry_mul (srcLinearCombo χBar α H ψ Ω) hd hlt]
      congr 1
      ext idx γ
      obtain ⟨⟨s, β⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Equiv.symm_apply_apply,
        Fin.cast_refl]
      exact srcLinearCombo_cores_pos α H ψ Ω (j := j) hk0 γ s β
  exact hgen (n - k) k hk0 hk rfl a b c

/-- Exact matrix characterization of `srcLinearComboUnfolding`:
`srcLinearComboUnfolding α H ψ Ω j = (tailStepIsometry j.2 E_{j+1})ᴴ * T_j * Ω_{< j}`
where `T = mpoMpsLinearCombo α H ψ`. -/
theorem srcLinearComboUnfolding_eq {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) (j : Fin n) :
    srcLinearComboUnfolding α H ψ Ω j =
      (tailStepIsometry j.2
          (mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd (j.1 + 1) j.2))ᴴ *
        suffixPrefixUnfolding j.1 j.2.le (mpoMpsLinearCombo α H ψ) *
        khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2) := by
  let E₁ := mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd (j.1 + 1) j.2
  let U := tailStepIsometry j.2 E₁
  let Ωp := khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)
  rw [srcLinearComboUnfolding_def]
  have hterm : ∀ i : Fin t,
      srcUnfoldingOfEnv (H i) (ψ i) Ω j
          (srcLinearComboSuffixEnv α H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2 i) =
        Uᴴ * suffixPrefixUnfolding j.1 j.2.le (mpoApplyMPS (H i) (ψ i)) * Ωp := fun i ↦
    srcUnfoldingOfEnv_eq_of_suffixEnv_eq (H i) (ψ i) Ω hd j E₁ _
      (fun h₀ f₀ β ↦
        srcLinearComboSuffixEnv_eq_tail_mul α H ψ Ω hd (Nat.succ_pos j.1) j.2 i h₀ f₀ β)
  simp_rw [hterm, suffixPrefixUnfolding_mpoMpsLinearCombo, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  dsimp only [U, E₁, Ωp]

/-- Exact output identity for `srcLinearCombo` when `0 < n` and `0 < d`. -/
theorem srcLinearCombo_eval_eq_tailProj {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hn : 0 < n) (hd : 0 < d)
    (q : Fin n → Fin d) :
    (srcLinearCombo χBar α H ψ Ω).eval q =
      let E₁ := mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd 1 hn
      (E₁ * E₁ᴴ * suffixPrefixUnfolding 1 hn (mpoMpsLinearCombo α H ψ))
        (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) (fun _ ↦ q ⟨0, hn⟩) := by
  let η := srcLinearCombo χBar α H ψ Ω
  let E₁ := mpsTailMat η hd 1 hn
  rw [TTDecomposition.eval_eq_prefixMat_mul_suffixMat η 1 hn q, Matrix.mul_apply]
  have h0 : ∀ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
      η.prefixMat 1 hn q ⟨0, NeZero.pos (srcRank d χBar n 0)⟩ β =
        ∑ i : Fin t, α i *
          ∑ f₀ : Fin (D i ⟨1, Nat.succ_lt_succ hn⟩), ∑ r : Fin d,
            ∑ h₀ : Fin (χ i ⟨1, Nat.succ_lt_succ hn⟩),
              (H i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (D i 0)⟩ (q ⟨0, hn⟩) r f₀ *
                (ψ i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ i 0)⟩ r h₀ *
                srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i h₀ f₀ β := fun β ↦ by
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
      TTDecomposition.slice_apply]
    change η.cores ⟨0, hn⟩ ⟨0, NeZero.pos (srcRank d χBar n 0)⟩ (q ⟨0, hn⟩) β = _
    exact srcLinearCombo_cores_zero α H ψ Ω hn ⟨0, NeZero.pos (srcRank d χBar n 0)⟩
      (q ⟨0, hn⟩) β
  have hsuf : ∀ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
      η.suffixMat 1 hn q β ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ =
        E₁ (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) β := fun β ↦ by
    dsimp only [E₁]
    rw [mpsTailMat_apply]
    have heq := TTDecomposition.suffixMat_eq_of_eq_ge η 1 hn
      (i := q) (j := padSuffix hn d hd fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩)
      fun k hk ↦ by simp [padSuffix_apply_ge hn hd _ hk, Nat.add_sub_of_le hk]
    exact congrFun (congrFun heq β) ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩
  simp_rw [h0, hsuf, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin t,
      (∑ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
          α i * (∑ f₀ : Fin (D i ⟨1, Nat.succ_lt_succ hn⟩), ∑ r : Fin d,
            ∑ h₀ : Fin (χ i ⟨1, Nat.succ_lt_succ hn⟩),
              (H i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (D i 0)⟩ (q ⟨0, hn⟩) r f₀ *
                (ψ i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ i 0)⟩ r h₀ *
                srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i h₀ f₀ β) *
            E₁ (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) β) =
        α i * (E₁ * E₁ᴴ * suffixPrefixUnfolding 1 hn (mpoApplyMPS (H i) (ψ i)))
          (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) (fun _ ↦ q ⟨0, hn⟩) := fun i ↦ by
    have hmul : ∀ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
        α i * (∑ f₀ : Fin (D i ⟨1, Nat.succ_lt_succ hn⟩), ∑ r : Fin d,
          ∑ h₀ : Fin (χ i ⟨1, Nat.succ_lt_succ hn⟩),
            (H i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (D i 0)⟩ (q ⟨0, hn⟩) r f₀ *
              (ψ i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ i 0)⟩ r h₀ *
              srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i h₀ f₀ β) *
          E₁ (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) β =
        α i * ((∑ f₀ : Fin (D i ⟨1, Nat.succ_lt_succ hn⟩), ∑ r : Fin d,
          ∑ h₀ : Fin (χ i ⟨1, Nat.succ_lt_succ hn⟩),
            (H i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (D i 0)⟩ (q ⟨0, hn⟩) r f₀ *
              (ψ i).cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ i 0)⟩ r h₀ *
              srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i h₀ f₀ β) *
          E₁ (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩) β) := fun β ↦ mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact firstCore_contraction_eq_tailProj (H i) (ψ i) hd hn E₁
      (srcLinearComboSuffixEnv α H ψ Ω 1 Nat.zero_lt_one hn i)
      (fun h₀ f₀ β ↦
        srcLinearComboSuffixEnv_eq_tail_mul α H ψ Ω hd Nat.zero_lt_one hn i h₀ f₀ β)
      (q ⟨0, hn⟩) (fun k : Fin (n - 1) ↦ q ⟨1 + k.1, by omega⟩)
  simp_rw [hterm, suffixPrefixUnfolding_mpoMpsLinearCombo, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [E₁, η]

/-- Deterministic tail-projector invariant for the Section 3.6 linear-combination algorithm. -/
theorem tailProj_eq_of_srcLinearComboScheme {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d)
    (hexact : ∀ j : Fin n, 0 < j.1 →
      randomizedQB (unfoldingBaseMat (mpoMpsLinearCombo α H ψ) j.1 j.2.le)
        (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
        unfoldingBaseMat (mpoMpsLinearCombo α H ψ) j.1 j.2.le)
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) :
    let E := mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd k hk
    E * Eᴴ * suffixPrefixUnfolding k hk (mpoMpsLinearCombo α H ψ) =
      suffixPrefixUnfolding k hk (mpoMpsLinearCombo α H ψ) := by
  let T := mpoMpsLinearCombo α H ψ
  have hgen : ∀ (m k : ℕ) (hk0 : 0 < k) (hk : k ≤ n), n - k = m →
      let E := mpsTailMat (srcLinearCombo χBar α H ψ Ω) hd k hk
      E * Eᴴ * suffixPrefixUnfolding k hk T = suffixPrefixUnfolding k hk T := by
    intro m
    induction m with
    | zero =>
      intro k hk0 hk hm E
      have hkn : k = n := by omega
      subst k
      dsimp only [E]
      rw [mpsTailMat_last_mul_conjTranspose, Matrix.one_mul]
    | succ m ih =>
      intro k hk0 hk hm
      have hlt : k < n := by omega
      let j : Fin n := ⟨k, hlt⟩
      let η := srcLinearCombo χBar α H ψ Ω
      let E_next := mpsTailMat η hd (k + 1) hlt
      let U := tailStepIsometry hlt E_next
      let Ω_pref := khatriRaoPrefix Ω k (Nat.le_pred_of_lt hlt)
      have hE_iso : E_nextᴴ * E_next = 1 :=
        mpsTailMat_conjTranspose_mul_self_of_isRightCanonical (srcRank_last d χBar n) η
          (isRightCanonical_srcLinearCombo χBar α H ψ Ω) hd (Nat.succ_pos k) hlt
      have hE_proj : E_next * E_nextᴴ * suffixPrefixUnfolding (k + 1) hlt T =
          suffixPrefixUnfolding (k + 1) hlt T :=
        ih (k + 1) (Nat.succ_pos k) hlt (by omega)
      have hstep := tailProj_step_of_qb_base T hlt E_next hE_iso hE_proj χBar
        Ω_pref (hexact j hk0) (srcRank_interior_eq d χBar j hk0)
      have hE_eq : mpsTailMat η hd k hlt.le =
          U * (thinQ (Uᴴ * suffixPrefixUnfolding k hlt.le T * Ω_pref)).submatrix id
            (Fin.cast (srcRank_interior_eq d χBar j hk0)) := by
        rw [mpsTailMat_eq_tailStepIsometry_mul η hd hlt]
        congr 1
        rw [← srcLinearComboUnfolding_eq α H ψ Ω hd j]
        ext idx γ
        obtain ⟨⟨s, β⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Equiv.symm_apply_apply,
          Fin.cast_refl]
        exact srcLinearCombo_cores_pos α H ψ Ω (j := j) hk0 γ s β
      dsimp only
      rw [hE_eq]
      exact hstep
  exact hgen (n - k) k hk0 hk rfl

/-- Deterministic exact recovery for `srcLinearCombo` when `0 < n`, `0 < d`, and Khatri–Rao
randomized QB recovers `unfoldingBaseMat (mpoMpsLinearCombo α H ψ) j.1 _` at every interior
cut `0 < j.1`. -/
theorem srcLinearCombo_eval_eq_of_baseExact {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hn : 0 < n) (hd : 0 < d)
    (hexact : ∀ j : Fin n, 0 < j.1 →
      randomizedQB (unfoldingBaseMat (mpoMpsLinearCombo α H ψ) j.1 j.2.le)
        (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
        unfoldingBaseMat (mpoMpsLinearCombo α H ψ) j.1 j.2.le) :
    (srcLinearCombo χBar α H ψ Ω).eval = mpoMpsLinearCombo α H ψ := by
  funext q
  rw [srcLinearCombo_eval_eq_tailProj α H ψ Ω hn hd q]
  have htp := tailProj_eq_of_srcLinearComboScheme α H ψ Ω hd hexact Nat.zero_lt_one hn
  dsimp only at htp ⊢
  rw [htp, suffixPrefixUnfolding_apply]
  congr 1
  funext r
  simp only [splitIndex_symm_apply]
  by_cases hr : r.1 < 1
  · have hr0 : r = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hr)
    simp [hr0]
  · have hrge : 1 ≤ r.1 := Nat.le_of_not_lt hr
    simp only [hr, ↓reduceDIte]
    exact congrArg q (Fin.ext (by dsimp; omega))

private lemma ae_unfoldingBaseMat_of_admits_real {n d χBar : ℕ} {T : (Fin n → Fin d) → ℂ}
    (hadm : AdmitsMPSWithBondDim χBar T) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      ∀ j : Fin n, 0 < j.1 →
        randomizedQB (unfoldingBaseMat T j.1 j.2.le)
          (khatriRaoPrefix (fun k ↦ (Ω k).map Complex.ofReal) j.1 (Nat.le_pred_of_lt j.2)) =
          unfoldingBaseMat T j.1 j.2.le := by
  rw [MeasureTheory.ae_all_iff]
  intro j
  by_cases hj : 0 < j.1
  · have hrank : (unfoldingBaseMat T j.1 j.2.le).rank ≤ χBar :=
      rank_unfoldingBaseMat_le hadm hj j.2
    have hqb := khatriRaoQB_exact_real_uniform (unfoldingBaseMat T j.1 j.2.le) hrank
    let emb : Fin j.1 ↪ Fin (n - 1) := Fin.castLEEmb (Nat.le_pred_of_lt j.2)
    have hmp : MeasurePreserving
        (fun (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℝ) (i : Fin j.1) ↦ Ω (emb i))
        (khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar)
        (khatriRaoRealGaussianLaw (fun _ : Fin j.1 ↦ d) χBar) := by
      rw [khatriRaoRealGaussianLaw_def, khatriRaoRealGaussianLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (n - 1) ↦ TauCeti.Probability.stdGaussianMatrix d χBar) emb
    have hae := hmp.quasiMeasurePreserving.ae hqb
    have hkr : ∀ Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℝ,
        khatriRaoPrefix (fun k ↦ (Ω k).map Complex.ofReal) j.1 (Nat.le_pred_of_lt j.2) =
          Matrix.piKhatriRao fun i ↦ (Ω (emb i)).map Complex.ofReal := fun Ω ↦ by
      ext col a
      simp only [khatriRaoPrefix_apply, Matrix.map_apply, Matrix.piKhatriRao_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    filter_upwards [hae] with Ω hΩ _
    simpa [hkr Ω] using hΩ
  · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj

private lemma ae_unfoldingBaseMat_of_admits_complex {n d χBar : ℕ} {T : (Fin n → Fin d) → ℂ}
    (hadm : AdmitsMPSWithBondDim χBar T) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      ∀ j : Fin n, 0 < j.1 →
        randomizedQB (unfoldingBaseMat T j.1 j.2.le)
          (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
          unfoldingBaseMat T j.1 j.2.le := by
  rw [MeasureTheory.ae_all_iff]
  intro j
  by_cases hj : 0 < j.1
  · have hrank : (unfoldingBaseMat T j.1 j.2.le).rank ≤ χBar :=
      rank_unfoldingBaseMat_le hadm hj j.2
    have hqb := khatriRaoQB_exact_complex_uniform (unfoldingBaseMat T j.1 j.2.le) hrank
    let emb : Fin j.1 ↪ Fin (n - 1) := Fin.castLEEmb (Nat.le_pred_of_lt j.2)
    have hmp : MeasurePreserving
        (fun (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (i : Fin j.1) ↦ Ω (emb i))
        (khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar)
        (khatriRaoComplexGaussianLaw (fun _ : Fin j.1 ↦ d) χBar) := by
      rw [khatriRaoComplexGaussianLaw_def, khatriRaoComplexGaussianLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (n - 1) ↦ ProbabilityTheory.stdComplexGaussianMatrix d χBar) emb
    have hae := hmp.quasiMeasurePreserving.ae hqb
    have hkr : ∀ Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ,
        khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2) =
          Matrix.piKhatriRao fun i ↦ Ω (emb i) := fun Ω ↦ by
      ext col a
      simp only [khatriRaoPrefix_apply, Matrix.piKhatriRao_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    filter_upwards [hae] with Ω hΩ _
    simpa [hkr Ω] using hΩ
  · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj

/-- **Section 3.6 Exact Recovery (real Gaussian case)**: for `0 < n`, if the target linear
combination `mpoMpsLinearCombo α H ψ` admits an MPS representation of bond dimension at most
`χBar`, then `srcLinearCombo` recovers it exactly with probability one under the real
Khatri–Rao Gaussian ensemble. -/
theorem srcLinearCombo_exact_real {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (hn : 0 < n) (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (hadm : AdmitsMPSWithBondDim χBar (mpoMpsLinearCombo α H ψ)) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      (srcLinearCombo χBar α H ψ (fun j ↦ (Ω j).map Complex.ofReal)).eval =
        mpoMpsLinearCombo α H ψ := by
  by_cases hd : 0 < d
  · filter_upwards [ae_unfoldingBaseMat_of_admits_real hadm] with Ω hΩ
    exact srcLinearCombo_eval_eq_of_baseExact α H ψ _ hn hd hΩ
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    exact Filter.Eventually.of_forall fun _ ↦ funext fun q ↦ Fin.elim0 (q ⟨0, hn⟩)

/-- **Section 3.6 Exact Recovery (complex Gaussian case)**: for `0 < n`, if the target linear
combination `mpoMpsLinearCombo α H ψ` admits an MPS representation of bond dimension at most
`χBar`, then `srcLinearCombo` recovers it exactly with probability one under the complex
Khatri–Rao Gaussian ensemble. -/
theorem srcLinearCombo_exact_complex {n d χBar t : ℕ} {D χ : Fin t → Fin (n + 1) → ℕ}
    [∀ i, NeZero (D i 0)] [∀ i, NeZero (D i (Fin.last n))]
    [∀ i, NeZero (χ i 0)] [∀ i, NeZero (χ i (Fin.last n))]
    (hn : 0 < n) (α : Fin t → ℂ) (H : ∀ i : Fin t, MPO n d (D i))
    (ψ : ∀ i : Fin t, MPS n d (χ i))
    (hadm : AdmitsMPSWithBondDim χBar (mpoMpsLinearCombo α H ψ)) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      (srcLinearCombo χBar α H ψ Ω).eval = mpoMpsLinearCombo α H ψ := by
  by_cases hd : 0 < d
  · filter_upwards [ae_unfoldingBaseMat_of_admits_complex hadm] with Ω hΩ
    exact srcLinearCombo_eval_eq_of_baseExact α H ψ Ω hn hd hΩ
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    exact Filter.Eventually.of_forall fun _ ↦ funext fun q ↦ Fin.elim0 (q ⟨0, hn⟩)

end LinearComboExact

/-! ### 3. Concrete Multi-Site Rank-2 Non-Vacuity Witness (`n = 3, d = 2, χBar = 2, t = 2`) -/

section NonVacuityWitness

private abbrev ghzRank : Fin 4 → ℕ :=
  fun k ↦ (if k.1 = 0 ∨ k.1 = 3 then 0 else 1) + 1

private def basisMPS3 (v : Fin 2) : MPS 3 2 (fun _ ↦ 1) where
  cores _ _ s _ := if s = v then 1 else 0

private def onesMPS3 : MPS 3 2 (fun _ ↦ 1) where
  cores _ _ _ _ := 1

private abbrev idMPO3 : MPO 3 2 (fun _ ↦ 1) :=
  TTOperator.idOp 3 (fun _ ↦ 2) ℂ

private def ghzMPS3 : MPS 3 2 ghzRank where
  cores j a s b :=
    if j.1 = 0 then (if s.1 = b.1 then 1 else 0)
    else if j.1 = 1 then (if a.1 = s.1 ∧ s.1 = b.1 then 1 else 0)
    else (if a.1 = s.1 then (if s.1 = 0 then 1 else Complex.I) else 0)

private def exactMPO3 : MPO 3 2 ghzRank where
  cores j a s r b := if s = r then ghzMPS3.cores j a s b else 0

private def ghzTarget3 : (Fin 3 → Fin 2) → ℂ :=
  fun s ↦ (if s = (fun _ ↦ 0) then 1 else 0) + Complex.I * (if s = (fun _ ↦ 1) then 1 else 0)

private lemma basisMPS3_eval (v : Fin 2) (s : Fin 3 → Fin 2) :
    (basisMPS3 v).eval s = if s = (fun _ ↦ v) then 1 else 0 := by
  have h1 : ∀ t : Fin 3 → Fin 2, (basisMPS3 v).eval t =
      (if t 0 = v then (1 : ℂ) else 0) * (if t 1 = v then 1 else 0) *
        (if t 2 = v then 1 else 0) := fun t ↦ by
    rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul]
    simp only [Matrix.mul_apply, Fintype.sum_unique, TTDecomposition.slice_apply, basisMPS3]
    rfl
  rw [h1 s]
  by_cases h : s = (fun _ ↦ v)
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    fin_cases j <;> simp_all

private lemma idMPO3_eval (s t : Fin 3 → Fin 2) :
    idMPO3.eval s t = if s = t then 1 else 0 :=
  TTOperator.eval_idOp s t

private lemma onesMPS3_eval (t : Fin 3 → Fin 2) : onesMPS3.eval t = 1 := by
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul]
  simp [Matrix.mul_apply, TTDecomposition.slice_apply, onesMPS3]

private lemma ghzMPS3_eval (s : Fin 3 → Fin 2) : ghzMPS3.eval s = ghzTarget3 s := by
  have h1 : ∀ a : Fin (ghzRank 1),
      ghzMPS3.prefixMat 1 (by decide) s ⟨0, by decide⟩ a =
        if (s 0).1 = a.1 then 1 else 0 := fun a ↦ by
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, TTDecomposition.prefixMat_zero,
      Finset.sum_eq_single ⟨0, by decide⟩
        (fun x _ hx ↦ by
          rw [Matrix.one_apply]
          split_ifs with heq
          · exact absurd (Fin.ext (congrArg Fin.val heq).symm) hx
          · simp)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Matrix.one_apply_eq, one_mul, TTDecomposition.slice_apply]
    simp [ghzMPS3]
  have h2 : ∀ b : Fin (ghzRank 2),
      ghzMPS3.prefixMat 2 (by decide) s ⟨0, by decide⟩ b =
        if (s 0).1 = b.1 ∧ (s 1).1 = b.1 then 1 else 0 := fun b ↦ by
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    simp_rw [h1, TTDecomposition.slice_apply, ghzMPS3]
    refine (Finset.sum_eq_single ⟨(s 0).1, (s 0).2⟩
      (fun x _ hx ↦ by
        have hne : (s 0).1 ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    by_cases hs0 : (s 0).1 = b.1 <;> by_cases hs1 : (s 1).1 = b.1 <;> simp_all
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
  simp_rw [h2, TTDecomposition.slice_apply, ghzMPS3]
  have h01 : (fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ (fun _ ↦ (1 : Fin 2)) := fun h ↦
    zero_ne_one (congrFun h 0)
  by_cases hs0 : s = (fun _ ↦ 0)
  · subst hs0
    rw [Finset.sum_eq_single ⟨0, by decide⟩
      (fun x _ hx ↦ by
        have hne : (0 : ℕ) ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [ghzTarget3, h01]
  · by_cases hs1 : s = (fun _ ↦ 1)
    · subst hs1
      rw [Finset.sum_eq_single ⟨1, by decide⟩
        (fun x _ hx ↦ by
          have hne : (1 : ℕ) ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ghzTarget3, h01.symm]
    · simp only [ghzTarget3, hs0, hs1, ite_false, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx0 : (s 0).1 = x.1 ∧ (s 1).1 = x.1
      · by_cases hx2 : x.1 = (s 2).1
        · have heq01 : s 0 = s 1 := Fin.ext (hx0.1.trans hx0.2.symm)
          have heq02 : s 0 = s 2 := Fin.ext (hx0.1.trans hx2)
          have hfin2 : s 0 = 0 ∨ s 0 = 1 := by generalize s 0 = y; fin_cases y <;> simp
          rcases hfin2 with hv | hv
          · exact absurd (funext fun j ↦ by fin_cases j <;> simp [← heq01, ← heq02, hv]) hs0
          · exact absurd (funext fun j ↦ by fin_cases j <;> simp [← heq01, ← heq02, hv]) hs1
        · simp [hx2]
      · simp [hx0]

private lemma exactMPO3_apply_ones : mpoApplyMPS exactMPO3 onesMPS3 = ghzTarget3 := by
  funext s
  rw [mpoApplyMPS_apply]
  have hev : ∀ t : Fin 3 → Fin 2, exactMPO3.eval s t = if s = t then ghzMPS3.eval s else 0 :=
    fun t ↦ by
      by_cases h : s = t
      · subst h
        have hprefix : ∀ (k : ℕ) (hk : k ≤ 3),
            exactMPO3.prefixMat k hk s s = TTDecomposition.prefixMat ghzMPS3 k hk s := by
          intro k hk
          induction k with
          | zero => rw [TTOperator.prefixMat_zero, TTDecomposition.prefixMat_zero]
          | succ k ih =>
            rw [TTOperator.prefixMat_succ, TTDecomposition.prefixMat_succ,
              ih (Nat.le_of_succ_le hk)]
            congr 1
            ext a b
            simp [exactMPO3]
        simp only [ite_true, TTOperator.eval_def, TTDecomposition.eval_def]
        exact congrFun (congrFun (hprefix 3 le_rfl) ⟨0, NeZero.pos (ghzRank 0)⟩)
          ⟨0, NeZero.pos (ghzRank (Fin.last 3))⟩
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        have hzero : ∀ (k : ℕ) (hk : k ≤ 3), j.1 < k → exactMPO3.prefixMat k hk s t = 0 := by
          intro k hk hjk
          induction k with
          | zero => omega
          | succ k ih =>
            rw [TTOperator.prefixMat_succ]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
            · rw [ih (Nat.le_of_succ_le hk) hlt, Matrix.zero_mul]
            · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
              have hne_k : s ⟨k, hk⟩ ≠ t ⟨k, hk⟩ := by rwa [← hj_eq]
              have hslice_k : exactMPO3.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (t ⟨k, hk⟩) = 0 := by
                ext a b; simp [exactMPO3, hne_k]
              rw [hslice_k, Matrix.mul_zero]
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h, TTOperator.eval_def,
          hzero 3 le_rfl j.2]
        rfl
  simp_rw [hev, onesMPS3_eval, mul_one]
  rw [Finset.sum_eq_single s (fun t _ hne ↦ by simp [hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp [ghzMPS3_eval]

private lemma linearCombo_ghz_eq :
    mpoMpsLinearCombo ![1, Complex.I] (fun _ : Fin 2 ↦ idMPO3)
        ![basisMPS3 0, basisMPS3 1] = ghzTarget3 := by
  funext s
  simp only [mpoMpsLinearCombo_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mpoApplyMPS_apply, idMPO3_eval,
    basisMPS3_eval, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single s (fun t _ hne ↦ by simp [hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  rw [Finset.sum_eq_single s (fun t _ hne ↦ by simp [hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp [ghzTarget3]

private lemma khatriRao_ones_exact_on_ghz {k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2) :
    let Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    randomizedQB (unfoldingBaseMat ghzTarget3 k (Nat.le_succ_of_le hk))
        (khatriRaoPrefix (n := 3) Ω k hk) =
      unfoldingBaseMat ghzTarget3 k (Nat.le_succ_of_le hk) := by
  intro Ω
  let X : Matrix (Fin 2) (Fin k → Fin 2) ℂ :=
    Matrix.of fun c col ↦ if col = (fun _ ↦ c) then 1 else 0
  refine randomizedQB_eq_self_of_exists_factor ⟨X, ?_⟩
  have hcol0 : ∀ (col : Fin k → Fin 2), col ≠ (fun _ ↦ 0) → col ≠ (fun _ ↦ 1) →
      ∀ α : Fin (suffixPrefixUnfolding k (Nat.le_succ_of_le hk) ghzTarget3).rank,
        unfoldingBaseMat ghzTarget3 k (Nat.le_succ_of_le hk) α col = 0 := fun col h0 h1 α ↦ by
    rw [unfoldingBaseMat_def, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun row _ ↦ ?_
    have hT0 : suffixPrefixUnfolding k (Nat.le_succ_of_le hk) ghzTarget3 row col = 0 := by
      rw [suffixPrefixUnfolding_apply, ghzTarget3]
      have hne0 : (splitIndex 3 k (Nat.le_succ_of_le hk)).symm (col, row) ≠
          (fun _ ↦ 0) := fun heq ↦
        h0 (funext fun q ↦ by
          have hq := congrFun heq ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_succ_of_le hk)⟩
          simpa [q.2] using hq)
      have hne1 : (splitIndex 3 k (Nat.le_succ_of_le hk)).symm (col, row) ≠
          (fun _ ↦ 1) := fun heq ↦
        h1 (funext fun q ↦ by
          have hq := congrFun heq ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_succ_of_le hk)⟩
          simpa [q.2] using hq)
      simp [hne0, hne1]
    rw [hT0, mul_zero]
  have hΩk : ∀ col₁ : Fin k → Fin 2, ∀ c : Fin 2,
      khatriRaoPrefix (n := 3) Ω k hk col₁ c = if col₁ = (fun _ ↦ c) then 1 else 0 :=
    fun col₁ c ↦ by
      rw [khatriRaoPrefix_apply]
      by_cases h : col₁ = (fun _ ↦ c)
      · subst h; simp [Ω]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ω, hj])
  ext α col
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases h0 : col = (fun _ ↦ 0)
  · subst h0
    have hdiag : ∀ col₁ : Fin k → Fin 2,
        (khatriRaoPrefix (n := 3) Ω k hk * X) col₁ (fun _ ↦ 0) =
          if col₁ = (fun _ ↦ 0) then 1 else 0 := fun col₁ ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (fun _ : Fin k ↦ (0 : Fin 2)) ≠ (fun _ ↦ (1 : Fin 2)) := fun h ↦
        zero_ne_one (congrFun h ⟨0, hk0⟩)
      simp only [X, Matrix.of_apply, ite_true, h01, ite_false, mul_one, mul_zero, add_zero, hΩk]
    simp_rw [hdiag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · by_cases h1 : col = (fun _ ↦ 1)
    · subst h1
      have hdiag : ∀ col₁ : Fin k → Fin 2,
          (khatriRaoPrefix (n := 3) Ω k hk * X) col₁ (fun _ ↦ 1) =
            if col₁ = (fun _ ↦ 1) then 1 else 0 := fun col₁ ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : (fun _ : Fin k ↦ (1 : Fin 2)) ≠ (fun _ ↦ (0 : Fin 2)) := fun h ↦
          zero_ne_one (congrFun h ⟨0, hk0⟩).symm
        simp only [X, Matrix.of_apply, ite_true, h10, ite_false, mul_one, mul_zero, zero_add, hΩk]
      simp_rw [hdiag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [hcol0 col h0 h1 α]
      refine (Finset.sum_eq_zero fun col₁ _ ↦ ?_).symm
      have hX0 : (khatriRaoPrefix (n := 3) Ω k hk * X) col₁ col = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [X, h0, h1]
      rw [hX0, mul_zero]

/-- Concrete `n = 3, d = 2, χBar = 2, t = 2` non-vacuity witness for Theorem 3 (`srcCompress`)
and Section 3.6 (`srcLinearCombo`) with rank-2 unfolding (`|000⟩ + i |111⟩`), deterministic
exactness, right-canonical form, and almost-sure exactness under real and complex Khatri–Rao
Gaussian ensembles. -/
theorem exists_fin_three_src_and_linearCombo_witness :
    ∃ (H : MPO 3 2 (fun k ↦ (if k.1 = 0 ∨ k.1 = 3 then 0 else 1) + 1))
      (ψ : MPS 3 2 (fun _ ↦ 1)) (α : Fin 2 → ℂ) (Hs : Fin 2 → MPO 3 2 (fun _ ↦ 1))
      (ψs : Fin 2 → MPS 3 2 (fun _ ↦ 1)) (Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      mpoApplyMPS H ψ ≠ 0 ∧
      mpoApplyMPS H ψ = mpoMpsLinearCombo α Hs ψs ∧
      (suffixPrefixUnfolding 1 (by decide) (mpoApplyMPS H ψ)).rank = 2 ∧
      AdmitsMPSWithBondDim 2 (mpoApplyMPS H ψ) ∧
      IsRightCanonical (srcCompress 2 H ψ (fun j ↦ (Ω₀ j).map Complex.ofReal)) ∧
      IsRightCanonical (srcLinearCombo 2 α Hs ψs (fun j ↦ (Ω₀ j).map Complex.ofReal)) ∧
      (srcCompress 2 H ψ (fun j ↦ (Ω₀ j).map Complex.ofReal)).eval = mpoApplyMPS H ψ ∧
      (srcLinearCombo 2 α Hs ψs (fun j ↦ (Ω₀ j).map Complex.ofReal)).eval =
        mpoMpsLinearCombo α Hs ψs ∧
      (∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
        (srcCompress 2 H ψ (fun j ↦ (Ω j).map Complex.ofReal)).eval = mpoApplyMPS H ψ) ∧
      (∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
        (srcCompress 2 H ψ Ω).eval = mpoApplyMPS H ψ) ∧
      (∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
        (srcLinearCombo 2 α Hs ψs (fun j ↦ (Ω j).map Complex.ofReal)).eval =
          mpoMpsLinearCombo α Hs ψs) ∧
      (∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
        (srcLinearCombo 2 α Hs ψs Ω).eval = mpoMpsLinearCombo α Hs ψs) := by
  let α : Fin 2 → ℂ := ![1, Complex.I]
  let Hs : Fin 2 → MPO 3 2 (fun _ ↦ 1) := fun _ ↦ idMPO3
  let ψs : Fin 2 → MPS 3 2 (fun _ ↦ 1) := ![basisMPS3 0, basisMPS3 1]
  let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hne : ghzTarget3 ≠ 0 := fun h ↦ by
    have h0 := congrFun h (fun _ ↦ 0)
    have h01 : (fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ (fun _ ↦ (1 : Fin 2)) := fun h' ↦
      zero_ne_one (congrFun h' 0)
    simp [ghzTarget3, h01] at h0
  have hadm : AdmitsMPSWithBondDim 2 ghzTarget3 := by
    rw [admitsMPSWithBondDim_def]
    refine ⟨ghzRank, rfl, rfl, fun k hk0 hk3 ↦ ?_, ghzMPS3, ?_⟩
    · fin_cases k <;> simp_all
    · intro _ _; exact funext ghzMPS3_eval
  have hrank : (suffixPrefixUnfolding 1 (by decide) ghzTarget3).rank = 2 := by
    let A := suffixPrefixUnfolding 1 (by decide) ghzTarget3
    have hle : A.rank ≤ 2 := le_trans A.rank_le_card_width (by simp)
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      A.submatrix (fun r : Fin 2 ↦ fun _ ↦ r) (fun c : Fin 2 ↦ fun _ ↦ c)
    have hMdiag : M = Matrix.diagonal ![1, Complex.I] := by
      have h01 : (fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ (fun _ ↦ (1 : Fin 2)) := fun h' ↦
        zero_ne_one (congrFun h' 0)
      have h00 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (0 : Fin 2), fun _ ↦ (0 : Fin 2)) = (fun _ ↦ 0) := by
        funext q; simp only [splitIndex_symm_apply]; split_ifs <;> rfl
      have h11 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (1 : Fin 2), fun _ ↦ (1 : Fin 2)) = (fun _ ↦ 1) := by
        funext q; simp only [splitIndex_symm_apply]; split_ifs <;> rfl
      have h10_0 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (1 : Fin 2), fun _ ↦ (0 : Fin 2)) ≠ (fun _ ↦ 0) := fun h ↦ by
        have hq := congrFun h 0
        simp only [splitIndex_symm_apply, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte] at hq
        exact zero_ne_one hq.symm
      have h10_1 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (1 : Fin 2), fun _ ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
        have hq := congrFun h 1
        simp only [splitIndex_symm_apply, Fin.val_one, Nat.lt_irrefl, ↓reduceDIte] at hq
        exact zero_ne_one hq
      have h01_0 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2)) ≠ (fun _ ↦ 0) := fun h ↦ by
        have hq := congrFun h 1
        simp only [splitIndex_symm_apply, Fin.val_one, Nat.lt_irrefl, ↓reduceDIte] at hq
        exact zero_ne_one hq.symm
      have h01_1 : (splitIndex 3 1 (by decide : 1 ≤ 3)).symm
          (fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
        have hq := congrFun h 0
        simp only [splitIndex_symm_apply, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte] at hq
        exact zero_ne_one hq
      ext r c
      fin_cases r <;> fin_cases c
      · simp [M, A, ghzTarget3, h00, h01]
      · simp [M, A, ghzTarget3, h10_0, h10_1]
      · simp [M, A, ghzTarget3, h01_0, h01_1]
      · simp [M, A, ghzTarget3, h11, h01.symm]
    have hdet : M.det ≠ 0 := by
      rw [hMdiag, Matrix.det_diagonal]
      simp [Complex.I_ne_zero]
    have hli : LinearIndependent ℂ Mᵀ.row := by
      rw [Matrix.row_transpose]
      exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hMrank : M.rank = 2 := by
      rw [← Matrix.rank_transpose]
      simpa using hli.rank_matrix
    have hge : 2 ≤ A.rank := calc
      2 = M.rank := hMrank.symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A _ _
    exact le_antisymm hle hge
  have hΩ1 :
      (fun j : Fin 2 ↦ (Ω₀ j).map Complex.ofReal) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun _ ↦ by
      ext i j
      simp only [Ω₀, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
  have hexact_base : ∀ j : Fin 3, 0 < j.1 →
      randomizedQB (unfoldingBaseMat ghzTarget3 j.1 j.2.le)
        (khatriRaoPrefix (fun k ↦ (Ω₀ k).map Complex.ofReal) j.1 (Nat.le_pred_of_lt j.2)) =
        unfoldingBaseMat ghzTarget3 j.1 j.2.le := fun j hj ↦ by
    rw [hΩ1]
    exact khatriRao_ones_exact_on_ghz hj (Nat.le_pred_of_lt j.2)
  have hsrc0 : (srcCompress 2 exactMPO3 onesMPS3
      (fun j ↦ (Ω₀ j).map Complex.ofReal)).eval = mpoApplyMPS exactMPO3 onesMPS3 :=
    srcCompress_eval_eq_of_baseExact exactMPO3 onesMPS3 _ (by decide) (by decide)
      (by rw [exactMPO3_apply_ones]; exact hexact_base)
  have hlin0 : (srcLinearCombo 2 α Hs ψs
      (fun j ↦ (Ω₀ j).map Complex.ofReal)).eval = mpoMpsLinearCombo α Hs ψs :=
    srcLinearCombo_eval_eq_of_baseExact α Hs ψs _ (by decide) (by decide)
      (by rw [linearCombo_ghz_eq]; exact hexact_base)
  exact ⟨exactMPO3, onesMPS3, α, Hs, ψs, Ω₀,
    exactMPO3_apply_ones.symm ▸ hne,
    exactMPO3_apply_ones.trans linearCombo_ghz_eq.symm,
    exactMPO3_apply_ones.symm ▸ hrank,
    exactMPO3_apply_ones.symm ▸ hadm,
    isRightCanonical_srcCompress 2 exactMPO3 onesMPS3 _,
    isRightCanonical_srcLinearCombo 2 α Hs ψs _,
    hsrc0, hlin0,
    srcCompress_exact_real exactMPO3 onesMPS3 (exactMPO3_apply_ones.symm ▸ hadm),
    srcCompress_exact_complex exactMPO3 onesMPS3 (exactMPO3_apply_ones.symm ▸ hadm),
    srcLinearCombo_exact_real (by decide) α Hs ψs (linearCombo_ghz_eq.symm ▸ hadm),
    srcLinearCombo_exact_complex (by decide) α Hs ψs (linearCombo_ghz_eq.symm ▸ hadm)⟩

end NonVacuityWitness

end Papers.arxiv_2504_06475

end

end
