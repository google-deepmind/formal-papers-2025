module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Morphism
public import Papers.arxiv_2510_21477.JordanSl2

/-!
# Jenkins–Nakano Odd Nilpotent Orbit Representative Data and Matrices

Shared definitions and entry-level API for the Jenkins–Nakano matrix representatives `e`
(equation (4)) and their even nilpotent squares `E = e ^ 2 = diag(E₁, E₂)` (equation (5)) in
Sections 3 and 4 of Junseo Ko, *Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in
$\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.JenkinsNakanoData`: combinatorial parameters `(t, k, r₁, r₂, s,
  colBlock, rowBlock)` of a Jenkins–Nakano representative in $\mathfrak{gl}(m|n)$.
- `Papers.arxiv_2510_21477.jnUpper`, `Papers.arxiv_2510_21477.jnLower`,
  `Papers.arxiv_2510_21477.jnMatrix`: the odd nilpotent matrix $e$ of equation (4).
- `Papers.arxiv_2510_21477.jnE1`, `Papers.arxiv_2510_21477.jnE2`,
  `Papers.arxiv_2510_21477.jnE`: the even nilpotent square $E = e^2$ of equation (5).
- `Papers.arxiv_2510_21477.JenkinsNakanoData.IsOddBlockType`: the disjoint-union + `s = 0`
  condition appearing in Lemmas 5, 6, 7, and 8.

## Source correspondence

- `main.tex` (Section 3.1, lines 350–393;
  Section 3.2, lines 398–430).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix

section JenkinsNakanoData

/-- Combinatorial data indexing a Jenkins–Nakano odd nilpotent orbit representative in
$\mathfrak{gl}(m|n)$ (equation (4), `main.tex` lines 352–393): `t` Jordan blocks of sizes
`k 0 ≥ k 1 ≥ ... ≥ k (t - 1) ≥ 1` summing to `r`, `r₁` distinct column-selected blocks
`colBlock : Fin r₁ ↪ Fin t`, `r₂` distinct row-selected blocks `rowBlock : Fin r₂ ↪ Fin t`,
and `s` size-2 blocks `I_s`, with `r + r₁ + s ≤ m` and `r + r₂ + s ≤ n`. -/
structure JenkinsNakanoData (m n : ℕ) where
  /-- Number of Jordan blocks $J_1, \ldots, J_t$. -/
  t : ℕ
  /-- Sizes $k_1 \ge \cdots \ge k_t \ge 1$ of the Jordan blocks $J_1, \ldots, J_t$. -/
  k : Fin t → ℕ
  /-- Positivity of every Jordan block size $k_i \ge 1$. -/
  hk_pos : ∀ i, 0 < k i
  /-- Descending order $k_1 \ge k_2 \ge \cdots \ge k_t$. -/
  hk_anti : Antitone k
  /-- Number of columns $r_1$ of $C_{r_1}$. -/
  r₁ : ℕ
  /-- Number of rows $r_2$ of $R_{r_2}$. -/
  r₂ : ℕ
  /-- Size $s$ of the identity block $I_s$ in $e^-$. -/
  s : ℕ
  /-- Distinct blocks $J_{i_p}$ receiving the $p$-th column of $C_{r_1}$. -/
  colBlock : Fin r₁ ↪ Fin t
  /-- Distinct blocks $J_{j_q}$ receiving the $q$-th row of $R_{r_2}$. -/
  rowBlock : Fin r₂ ↪ Fin t
  /-- Row/column fit in the even space $\mathbb{C}^m$: $r + r_1 + s \le m$. -/
  hm : (∑ i, k i) + r₁ + s ≤ m
  /-- Row/column fit in the odd space $\mathbb{C}^n$: $r + r_2 + s \le n$. -/
  hn : (∑ i, k i) + r₂ + s ≤ n

namespace JenkinsNakanoData

variable {m n : ℕ} (d : JenkinsNakanoData m n)

/-- Total size $r = \sum_{i=1}^t k_i$ of the upper-left Jordan-block submatrix. -/
@[expose] def r : ℕ := ∑ i : Fin d.t, d.k i

/-- Explicit sum formula for `d.r`. -/
theorem r_def : d.r = ∑ i : Fin d.t, d.k i := rfl

/-- Equivalence between sigma block coordinates `(i, j)` (`i : Fin d.t`, `j : Fin (d.k i)`) and
linear indices `Fin d.r`. -/
def sigmaEquiv : (Σ i : Fin d.t, Fin (d.k i)) ≃ Fin d.r :=
  finSigmaFinEquiv

/-- Underlying `ℕ` value of `d.sigmaEquiv p`. -/
theorem sigmaEquiv_apply_val (p : Σ i : Fin d.t, Fin (d.k i)) :
    (d.sigmaEquiv p).1 = (finSigmaFinEquiv p).1 := by
  rfl

/-- The row index $i_p$ (0-indexed: last coordinate of block `colBlock p`) for the $p$-th column
of $C_{r_1}$. -/
def iCol (p : Fin d.r₁) : Fin d.r :=
  d.sigmaEquiv ⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1, Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩

/-- The column index $j_q$ (0-indexed: first coordinate of block `rowBlock q`) for the $q$-th row
of $R_{r_2}$. -/
def jRow (q : Fin d.r₂) : Fin d.r :=
  d.sigmaEquiv ⟨d.rowBlock q, ⟨0, d.hk_pos _⟩⟩

/-- `r` bound in `m`. -/
theorem r_le_m : d.r ≤ m := by
  have := d.hm; dsimp only [r]; omega

/-- `r` bound in `n`. -/
theorem r_le_n : d.r ≤ n := by
  have := d.hn; dsimp only [r]; omega

/-- `r + r₁ ≤ m`. -/
theorem r_add_r₁_le_m : d.r + d.r₁ ≤ m := by
  have := d.hm; dsimp only [r]; omega

/-- `r + r₂ ≤ n`. -/
theorem r_add_r₂_le_n : d.r + d.r₂ ≤ n := by
  have := d.hn; dsimp only [r]; omega

/-- `sigmaEquiv.symm (iCol p)` is the last coordinate of block `colBlock p`. -/
@[simp]
theorem sigmaEquiv_symm_iCol (p : Fin d.r₁) :
    d.sigmaEquiv.symm (d.iCol p) =
      ⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1, Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩ :=
  d.sigmaEquiv.symm_apply_apply _

/-- `sigmaEquiv.symm (jRow q)` is the first coordinate of block `rowBlock q`. -/
@[simp]
theorem sigmaEquiv_symm_jRow (q : Fin d.r₂) :
    d.sigmaEquiv.symm (d.jRow q) = ⟨d.rowBlock q, ⟨0, d.hk_pos _⟩⟩ :=
  d.sigmaEquiv.symm_apply_apply _

/-- Distinct columns of $C_{r_1}$ hit distinct rows $i_p$. -/
theorem iCol_injective : Function.Injective d.iCol := fun p₁ p₂ h ↦ by
  have h1 := congrArg (fun x ↦ (d.sigmaEquiv.symm x).1) h
  simp only [sigmaEquiv_symm_iCol] at h1
  exact d.colBlock.injective h1

/-- Distinct rows of $R_{r_2}$ hit distinct columns $j_q$. -/
theorem jRow_injective : Function.Injective d.jRow := fun q₁ q₂ h ↦ by
  have h1 := congrArg (fun x ↦ (d.sigmaEquiv.symm x).1) h
  simp only [sigmaEquiv_symm_jRow] at h1
  exact d.rowBlock.injective h1

/-- Predicate that block `i` is selected by $C_{r_1}$ (`i ∈ Set.range d.colBlock`). -/
@[expose] def IsColBlock (i : Fin d.t) : Prop := i ∈ Set.range d.colBlock

/-- Unfolded characterization of `IsColBlock`. -/
theorem isColBlock_iff (i : Fin d.t) : d.IsColBlock i ↔ i ∈ Set.range d.colBlock := Iff.rfl

/-- Predicate that block `i` is selected by $R_{r_2}$ (`i ∈ Set.range d.rowBlock`). -/
@[expose] def IsRowBlock (i : Fin d.t) : Prop := i ∈ Set.range d.rowBlock

/-- Unfolded characterization of `IsRowBlock`. -/
theorem isRowBlock_iff (i : Fin d.t) : d.IsRowBlock i ↔ i ∈ Set.range d.rowBlock := Iff.rfl

/-- The disjoint-union + `s = 0` condition of Lemmas 5, 6, 7, and 8:
$\{J_1, \ldots, J_t\} = \{J_{i_1}, \ldots, J_{i_{r_1}}\} \sqcup \{J_{j_1}, \ldots, J_{j_{r_2}}\}$
and $s = 0$. -/
@[expose] def IsOddBlockType : Prop :=
  (∀ i : Fin d.t, (d.IsColBlock i ∧ ¬ d.IsRowBlock i) ∨ (¬ d.IsColBlock i ∧ d.IsRowBlock i)) ∧
    d.s = 0

/-- Unfolded characterization of `IsOddBlockType`. -/
theorem isOddBlockType_iff :
    d.IsOddBlockType ↔
      (∀ i : Fin d.t, (i ∈ Set.range d.colBlock ∧ i ∉ Set.range d.rowBlock) ∨
        (i ∉ Set.range d.colBlock ∧ i ∈ Set.range d.rowBlock)) ∧ d.s = 0 := Iff.rfl

/-- Under `IsOddBlockType`, `r₁ + r₂ = t`. -/
theorem r₁_add_r₂_eq_t_of_isOddBlockType (hd : d.IsOddBlockType) : d.r₁ + d.r₂ = d.t := by
  classical
  let s₁ : Finset (Fin d.t) := Finset.univ.image d.colBlock
  let s₂ : Finset (Fin d.t) := Finset.univ.image d.rowBlock
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [s₁, s₂, Finset.mem_image, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hd.1 i with ⟨_, hnr⟩ | ⟨hnc, _⟩
    · exact hnr hi₂
    · exact hnc hi₁
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, s₁, s₂,
      Finset.mem_image, true_and]
    rcases hd.1 i with ⟨hc, _⟩ | ⟨_, hr⟩
    · exact Or.inl hc
    · exact Or.inr hr
  have hc₁ : s₁.card = d.r₁ := by
    rw [Finset.card_image_of_injective _ d.colBlock.injective, Finset.card_fin]
  have hc₂ : s₂.card = d.r₂ := by
    rw [Finset.card_image_of_injective _ d.rowBlock.injective, Finset.card_fin]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_fin, hc₁, hc₂] at htot
  exact htot.symm

end JenkinsNakanoData

end JenkinsNakanoData

section JenkinsNakanoMatrices

variable (K : Type*) [Semiring K] {m n : ℕ} (d : JenkinsNakanoData m n)

/-- Upper-right `m × n` block $e^+$ of equation (4): $I_r$ in the top-left $r \times r$ corner
and zeros elsewhere. -/
def jnUpper : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun a b ↦ if a.1 < d.r ∧ a.1 = b.1 then 1 else 0

/-- Entry formula for `jnUpper K d`. -/
@[simp]
theorem jnUpper_apply (a : Fin m) (b : Fin n) :
    jnUpper K d a b = if a.1 < d.r ∧ a.1 = b.1 then 1 else 0 := by
  rfl

/-- Lower-left `n × m` block $e^-$ of equation (4): block-diagonal Jordan blocks $J_1, \ldots, J_t$,
right extension $C_{r_1}$, bottom extension $R_{r_2}$, and lower-right identity block $I_s$. -/
def jnLower : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun a b ↦
    if ha : a.1 < d.r then
      if hb : b.1 < d.r then
        Matrix.blockDiagonal' (fun i ↦ jordanBlockMatrix K (d.k i))
          (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
      else if hb1 : b.1 < d.r + d.r₁ then
        if ⟨a.1, ha⟩ = d.iCol ⟨b.1 - d.r, by omega⟩ then 1 else 0
      else 0
    else if ha2 : a.1 < d.r + d.r₂ then
      if hb : b.1 < d.r then
        if ⟨b.1, hb⟩ = d.jRow ⟨a.1 - d.r, by omega⟩ then 1 else 0
      else 0
    else if a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
        a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁) then
      1
    else 0

/-- Entry formula for `jnLower K d`. -/
theorem jnLower_apply (a : Fin n) (b : Fin m) :
    jnLower K d a b =
      if ha : a.1 < d.r then
        if hb : b.1 < d.r then
          Matrix.blockDiagonal' (fun i ↦ jordanBlockMatrix K (d.k i))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
        else if hb1 : b.1 < d.r + d.r₁ then
          if ⟨a.1, ha⟩ = d.iCol ⟨b.1 - d.r, by omega⟩ then 1 else 0
        else 0
      else if ha2 : a.1 < d.r + d.r₂ then
        if hb : b.1 < d.r then
          if ⟨b.1, hb⟩ = d.jRow ⟨a.1 - d.r, by omega⟩ then 1 else 0
        else 0
      else if a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
          a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁) then
        1
      else 0 := by
  rfl

/-- The Jenkins–Nakano odd nilpotent representative $e \in \mathfrak{gl}(m|n)$ of equation (4). -/
def jnMatrix : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks 0 (jnUpper K d) (jnLower K d) 0

/-- Unfolded block form of `jnMatrix K d`. -/
@[simp]
theorem jnMatrix_def :
    jnMatrix K d = Matrix.fromBlocks 0 (jnUpper K d) (jnLower K d) 0 := by
  rfl

/-- `jnMatrix K d` is an odd element of $\mathfrak{gl}(m|n)$. -/
theorem jnMatrix_mem_odd {R : Type*} [CommRing R] (d : JenkinsNakanoData m n) :
    jnMatrix R d ∈ blockMatrixGrading R (Fin m) (Fin n) 1 := by
  rw [jnMatrix_def, mem_blockMatrixGrading_one_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Upper-left even block $E_1 = e^+ e^- \in \mathrm{Mat}_{m \times m}(K)$ of equation (5). -/
def jnE1 : Matrix (Fin m) (Fin m) K :=
  jnUpper K d * jnLower K d

/-- Lower-right even block $E_2 = e^- e^+ \in \mathrm{Mat}_{n \times n}(K)$ of equation (5). -/
def jnE2 : Matrix (Fin n) (Fin n) K :=
  jnLower K d * jnUpper K d

/-- Even nilpotent square $E = e^2 = \mathrm{diag}(E_1, E_2) \in \mathfrak{gl}(m|n)_{\bar{0}}$
of equation (5). -/
def jnE : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks (jnE1 K d) 0 0 (jnE2 K d)

/-- `jnMatrix K d * jnMatrix K d = jnE K d`. -/
theorem jnMatrix_mul_self : jnMatrix K d * jnMatrix K d = jnE K d := by
  simp [jnMatrix, jnE, jnE1, jnE2, Matrix.fromBlocks_multiply]

/-- `jnMatrix K d ^ 2 = jnE K d`. -/
theorem jnMatrix_sq : jnMatrix K d ^ 2 = jnE K d := by
  rw [sq, jnMatrix_mul_self]

/-- `jnE K d` is an even element of $\mathfrak{gl}(m|n)$. -/
theorem jnE_mem_even {R : Type*} [CommRing R] (d : JenkinsNakanoData m n) :
    jnE R d ∈ blockMatrixGrading R (Fin m) (Fin n) 0 := by
  rw [jnE, mem_blockMatrixGrading_zero_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Entry formula for $E_1 = e^+ e^-$ (equation (5)): Jordan blocks $J_1, \ldots, J_t$ in the
top-left $r \times r$ corner, $C_{r_1}$ in columns $r, \ldots, r + r_1 - 1$, and zeros elsewhere. -/
theorem jnE1_apply (a b : Fin m) :
    jnE1 K d a b =
      if ha : a.1 < d.r then
        if hb : b.1 < d.r then
          Matrix.blockDiagonal' (fun i ↦ jordanBlockMatrix K (d.k i))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
        else if hb1 : b.1 < d.r + d.r₁ then
          if ⟨a.1, ha⟩ = d.iCol ⟨b.1 - d.r, by omega⟩ then 1 else 0
        else 0
      else 0 := by
  rw [jnE1, Matrix.mul_apply]
  by_cases ha : a.1 < d.r
  · have han : a.1 < n := lt_of_lt_of_le ha d.r_le_n
    let c₀ : Fin n := ⟨a.1, han⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [jnUpper_apply, c₀, ha, true_and, ↓reduceIte, one_mul, jnLower_apply, ↓reduceDIte]
    · intro c _ hc
      have hne : a.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
      simp [jnUpper_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ c₀) h
  · simp only [ha, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [jnUpper_apply, ha]

/-- Entry formula for $E_2 = e^- e^+$ (equation (5)): Jordan blocks $J_1, \ldots, J_t$ in the
top-left $r \times r$ corner, $R_{r_2}$ in rows $r, \ldots, r + r_2 - 1$, and zeros elsewhere. -/
theorem jnE2_apply (a b : Fin n) :
    jnE2 K d a b =
      if hb : b.1 < d.r then
        if ha : a.1 < d.r then
          Matrix.blockDiagonal' (fun i ↦ jordanBlockMatrix K (d.k i))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
        else if ha2 : a.1 < d.r + d.r₂ then
          if ⟨b.1, hb⟩ = d.jRow ⟨a.1 - d.r, by omega⟩ then 1 else 0
        else 0
      else 0 := by
  rw [jnE2, Matrix.mul_apply]
  by_cases hb : b.1 < d.r
  · have hbm : b.1 < m := lt_of_lt_of_le hb d.r_le_m
    let c₀ : Fin m := ⟨b.1, hbm⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [jnUpper_apply, c₀, hb, and_self, ↓reduceIte, mul_one, jnLower_apply, ↓reduceDIte]
      by_cases ha : a.1 < d.r
      · simp only [ha, ↓reduceDIte]
      · simp only [ha, ↓reduceDIte]
        by_cases ha2 : a.1 < d.r + d.r₂
        · simp only [ha2, ↓reduceDIte]
        · simp only [ha2, ↓reduceDIte]
          have hnot : ¬ (a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
              a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁)) := by omega
          simp only [hnot, ↓reduceIte]
    · intro c _ hc
      have hne : c.1 ≠ b.1 := fun h ↦ hc (Fin.ext h)
      simp [jnUpper_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ c₀) h
  · simp only [hb, ↓reduceDIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot : ¬ (c.1 < d.r ∧ c.1 = b.1) := fun h ↦ hb (h.2 ▸ h.1)
    simp [jnUpper_apply, hnot]

/-- `jnE1 K d` has zero trace. -/
theorem jnE1_trace : (jnE1 K d).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.diag_apply, jnE1_apply]
  split_ifs with ha
  · rw [Matrix.blockDiagonal'_apply_eq]
    simp
  · rfl

/-- `jnE2 K d` has zero trace. -/
theorem jnE2_trace : (jnE2 K d).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.diag_apply, jnE2_apply]
  split_ifs with ha
  · rw [Matrix.blockDiagonal'_apply_eq]
    simp
  · rfl

/-- `jnE1 R d` lies in $\mathfrak{sl}_m(R)$. -/
theorem jnE1_mem_sl {R : Type*} [CommRing R] (d : JenkinsNakanoData m n) :
    jnE1 R d ∈ LieAlgebra.SpecialLinear.sl (Fin m) R :=
  (LieAlgebra.SpecialLinear.mem_sl_iff).mpr (jnE1_trace R d)

/-- `jnE2 R d` lies in $\mathfrak{sl}_n(R)$. -/
theorem jnE2_mem_sl {R : Type*} [CommRing R] (d : JenkinsNakanoData m n) :
    jnE2 R d ∈ LieAlgebra.SpecialLinear.sl (Fin n) R :=
  (LieAlgebra.SpecialLinear.mem_sl_iff).mpr (jnE2_trace R d)

private lemma cast_fin_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

/-- `jnE1 K d` is nilpotent (`jnE1 ^ (d.r + 1) = 0`). -/
theorem jnE1_pow_eq_zero : jnE1 K d ^ (d.r + 1) = 0 := by
  have hstep : ∀ k (a b : Fin m),
      (jnE1 K d ^ k) a b ≠ 0 →
        k = 0 ∨
          (∃ ha : a.1 < d.r,
            (∃ hb : b.1 < d.r,
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 ∧
                (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 + k = (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1) ∨
            (∃ (hb1 : d.r ≤ b.1 ∧ b.1 < d.r + d.r₁),
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = d.colBlock ⟨b.1 - d.r, by omega⟩ ∧
                (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 + k =
                  d.k (d.colBlock ⟨b.1 - d.r, by omega⟩))) := by
    intro k
    induction k with
    | zero => intro a b _; exact Or.inl rfl
    | succ k ih =>
      intro a b hab
      right
      rw [pow_succ, Matrix.mul_apply] at hab
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      have hc1 : (jnE1 K d ^ k) a c ≠ 0 := left_ne_zero_of_mul hc
      have hc2 : jnE1 K d c b ≠ 0 := right_ne_zero_of_mul hc
      rw [jnE1_apply] at hc2
      by_cases hcr : c.1 < d.r
      · simp only [hcr, ↓reduceDIte] at hc2
        rcases ih a c hc1 with rfl | ⟨ha, hrec⟩
        · rw [pow_zero, Matrix.one_apply] at hc1
          have hac : a = c := by by_contra h; simp [h] at hc1
          subst hac
          refine ⟨hcr, ?_⟩
          by_cases hbr : b.1 < d.r
          · left; refine ⟨hbr, ?_⟩
            simp only [hbr, ↓reduceDIte, Matrix.blockDiagonal'_apply] at hc2
            split_ifs at hc2 with hblk
            · rw [jordanBlockMatrix_apply] at hc2
              split_ifs at hc2 with hstep1
              · rw [cast_fin_val (congrArg d.k hblk.symm)] at hstep1
                exact ⟨hblk, by omega⟩
              · exact absurd rfl hc2
            · exact absurd rfl hc2
          · right
            simp only [hbr, ↓reduceDIte] at hc2
            by_cases hb1 : b.1 < d.r + d.r₁
            · simp only [hb1, ↓reduceDIte] at hc2
              have heq : (⟨a.1, hcr⟩ : Fin d.r) = d.iCol ⟨b.1 - d.r, by omega⟩ := by
                by_contra h; simp [h] at hc2
              refine ⟨⟨by omega, hb1⟩, ?_, ?_⟩
              · rw [heq, JenkinsNakanoData.sigmaEquiv_symm_iCol]
              · rw [heq, JenkinsNakanoData.sigmaEquiv_symm_iCol]
                have := d.hk_pos (d.colBlock ⟨b.1 - d.r, by omega⟩)
                dsimp only; omega
            · simp only [hb1, ↓reduceDIte] at hc2; exact absurd rfl hc2
        · rcases hrec with ⟨hcr', hblk, hidx⟩ | ⟨⟨hge, _⟩, _⟩
          · refine ⟨ha, ?_⟩
            by_cases hbr : b.1 < d.r
            · left; refine ⟨hbr, ?_⟩
              simp only [hbr, ↓reduceDIte, Matrix.blockDiagonal'_apply] at hc2
              split_ifs at hc2 with hblk2
              · rw [jordanBlockMatrix_apply] at hc2
                split_ifs at hc2 with hstep1
                · rw [cast_fin_val (congrArg d.k hblk2.symm)] at hstep1
                  exact ⟨hblk.trans hblk2, by omega⟩
                · exact absurd rfl hc2
              · exact absurd rfl hc2
            · right
              simp only [hbr, ↓reduceDIte] at hc2
              by_cases hb1 : b.1 < d.r + d.r₁
              · simp only [hb1, ↓reduceDIte] at hc2
                have heq : (⟨c.1, hcr⟩ : Fin d.r) = d.iCol ⟨b.1 - d.r, by omega⟩ := by
                  by_contra h; simp [h] at hc2
                have hblk2 : (d.sigmaEquiv.symm ⟨c.1, hcr⟩).1 =
                    d.colBlock ⟨b.1 - d.r, by omega⟩ := by
                  rw [heq, JenkinsNakanoData.sigmaEquiv_symm_iCol]
                have hpos2 : (d.sigmaEquiv.symm ⟨c.1, hcr⟩).2.1 =
                    d.k (d.colBlock ⟨b.1 - d.r, by omega⟩) - 1 := by
                  rw [heq, JenkinsNakanoData.sigmaEquiv_symm_iCol]
                have hkp := d.hk_pos (d.colBlock ⟨b.1 - d.r, by omega⟩)
                refine ⟨⟨by omega, hb1⟩, hblk.trans hblk2, by omega⟩
              · simp only [hb1, ↓reduceDIte] at hc2; exact absurd rfl hc2
          · exfalso; omega
      · simp only [hcr, ↓reduceDIte] at hc2; exact absurd rfl hc2
  ext a b
  rw [Matrix.zero_apply]
  by_contra hab
  rcases hstep (d.r + 1) a b hab with h0 | ⟨ha, hrec⟩
  · omega
  · rcases hrec with ⟨hb, _, hidx⟩ | ⟨_, _, hidx⟩
    · have hlt := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt
      have hle : d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 ≤ d.r :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d.k j)) (Finset.mem_univ _)
      omega
    · have hle : d.k (d.colBlock ⟨b.1 - d.r, by omega⟩) ≤ d.r :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d.k j)) (Finset.mem_univ _)
      omega

/-- `jnE1 K d` is nilpotent. -/
theorem jnE1_isNilpotent : IsNilpotent (jnE1 K d) :=
  ⟨d.r + 1, jnE1_pow_eq_zero K d⟩

/-- `jnMatrix K d` is nilpotent (`(jnMatrix K d) ^ (2 * d.r + 4) = 0`). -/
theorem jnMatrix_isNilpotent : IsNilpotent (jnMatrix K d) := by
  refine ⟨2 * (d.r + 2), ?_⟩
  have h1 : jnE1 K d ^ (d.r + 1) = 0 := jnE1_pow_eq_zero K d
  have hE1 : jnE1 K d ^ (d.r + 2) = 0 := by rw [pow_succ, h1, zero_mul]
  have hE2 : jnE2 K d ^ (d.r + 2) = 0 := by
    have hshift : ∀ k : ℕ, jnE2 K d ^ (k + 1) = jnLower K d * jnE1 K d ^ k * jnUpper K d := by
      intro k
      induction k with
      | zero => simp [jnE2]
      | succ k ih =>
        calc jnE2 K d ^ (k + 2) = jnE2 K d ^ (k + 1) * jnE2 K d := pow_succ _ _
          _ = (jnLower K d * jnE1 K d ^ k * jnUpper K d) * (jnLower K d * jnUpper K d) := by
              rw [ih, jnE2]
          _ = jnLower K d * (jnE1 K d ^ k * (jnUpper K d * jnLower K d)) * jnUpper K d := by
              simp [Matrix.mul_assoc]
          _ = jnLower K d * jnE1 K d ^ (k + 1) * jnUpper K d := by rw [← jnE1, ← pow_succ]
    rw [hshift (d.r + 1), h1, Matrix.mul_zero, Matrix.zero_mul]
  have hpow : ∀ k : ℕ, jnE K d ^ k = Matrix.fromBlocks (jnE1 K d ^ k) 0 0 (jnE2 K d ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [Matrix.fromBlocks_one]
    | succ k ih =>
      rw [pow_succ, ih, jnE, Matrix.fromBlocks_multiply]
      simp [pow_succ]
  rw [pow_mul, jnMatrix_sq, hpow (d.r + 2), hE1, hE2, Matrix.fromBlocks_zero]

/-- `jnE2 K d` is nilpotent. -/
theorem jnE2_isNilpotent : IsNilpotent (jnE2 K d) := by
  refine ⟨d.r + 2, ?_⟩
  have hshift : ∀ k : ℕ, jnE2 K d ^ (k + 1) = jnLower K d * jnE1 K d ^ k * jnUpper K d := by
    intro k
    induction k with
    | zero => simp [jnE2]
    | succ k ih =>
      calc jnE2 K d ^ (k + 2) = jnE2 K d ^ (k + 1) * jnE2 K d := pow_succ _ _
        _ = (jnLower K d * jnE1 K d ^ k * jnUpper K d) * (jnLower K d * jnUpper K d) := by
            rw [ih, jnE2]
        _ = jnLower K d * (jnE1 K d ^ k * (jnUpper K d * jnLower K d)) * jnUpper K d := by
            simp [Matrix.mul_assoc]
        _ = jnLower K d * jnE1 K d ^ (k + 1) * jnUpper K d := by rw [← jnE1, ← pow_succ]
  rw [hshift (d.r + 1), jnE1_pow_eq_zero K d, Matrix.mul_zero, Matrix.zero_mul]

/-- If `d.t = 0` and `d.s = 0`, then `jnMatrix K d = 0`. -/
theorem jnMatrix_eq_zero_of_t_zero_of_s_zero (ht : d.t = 0) (hs : d.s = 0) :
    jnMatrix K d = 0 := by
  have hr : d.r = 0 := by
    dsimp only [JenkinsNakanoData.r]
    rw [Finset.sum_eq_zero]
    intro i; exact Fin.elim0 (ht ▸ i)
  have hr₁ : d.r₁ = 0 := by
    by_contra h
    exact Fin.elim0 (ht ▸ d.colBlock ⟨0, Nat.pos_of_ne_zero h⟩)
  have hr₂ : d.r₂ = 0 := by
    by_contra h
    exact Fin.elim0 (ht ▸ d.rowBlock ⟨0, Nat.pos_of_ne_zero h⟩)
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · simp [jnMatrix]
  · simp [jnMatrix, jnUpper_apply, hr]
  · simp [jnMatrix, jnLower_apply, hr, hr₁, hr₂, hs]
  · simp [jnMatrix]

/-- Under `IsOddBlockType`, if `jnMatrix K d ≠ 0` (over a nontrivial semiring), then `0 < d.t`
and `jnE K d ≠ 0` (so `E = e^2` is nonzero). -/
theorem jnE_ne_zero_of_isOddBlockType_of_ne_zero [Nontrivial K]
    (hd : d.IsOddBlockType) (hne : jnMatrix K d ≠ 0) :
    0 < d.t ∧ jnE K d ≠ 0 := by
  have ht : 0 < d.t := by
    by_contra h
    have ht0 : d.t = 0 := by omega
    exact hne (jnMatrix_eq_zero_of_t_zero_of_s_zero K d ht0 hd.2)
  refine ⟨ht, ?_⟩
  have hsum : d.r₁ + d.r₂ = d.t := d.r₁_add_r₂_eq_t_of_isOddBlockType hd
  intro hE0
  by_cases hr₁ : 0 < d.r₁
  · let p : Fin d.r₁ := ⟨0, hr₁⟩
    let a : Fin m := ⟨(d.iCol p).1, lt_of_lt_of_le (d.iCol p).isLt d.r_le_m⟩
    let b : Fin m := ⟨d.r + 0, by have := d.r_add_r₁_le_m; omega⟩
    have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inl a) (Sum.inl b)) hE0
    simp only [jnE, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply] at hval
    rw [jnE1_apply] at hval
    have ha : a.1 < d.r := (d.iCol p).isLt
    have hb : ¬ b.1 < d.r := by simp [b]
    have hb1 : b.1 < d.r + d.r₁ := by simp [b, hr₁]
    simp only [ha, hb, hb1, ↓reduceDIte] at hval
    have hp : (⟨b.1 - d.r, by omega⟩ : Fin d.r₁) = p := Fin.ext (by simp [b, p])
    have ha' : (⟨a.1, ha⟩ : Fin d.r) = d.iCol p := Fin.ext rfl
    rw [hp, ha'] at hval
    simp at hval
  · have hr₂ : 0 < d.r₂ := by omega
    let q : Fin d.r₂ := ⟨0, hr₂⟩
    let a : Fin n := ⟨d.r + 0, by have := d.r_add_r₂_le_n; omega⟩
    let b : Fin n := ⟨(d.jRow q).1, lt_of_lt_of_le (d.jRow q).isLt d.r_le_n⟩
    have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inr a) (Sum.inr b)) hE0
    simp only [jnE, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] at hval
    rw [jnE2_apply] at hval
    have hb : b.1 < d.r := (d.jRow q).isLt
    have ha : ¬ a.1 < d.r := by simp [a]
    have ha2 : a.1 < d.r + d.r₂ := by simp [a, hr₂]
    simp only [hb, ha, ha2, ↓reduceDIte] at hval
    have hq : (⟨a.1 - d.r, by omega⟩ : Fin d.r₂) = q := Fin.ext (by simp [a, q])
    have hb' : (⟨b.1, hb⟩ : Fin d.r) = d.jRow q := Fin.ext rfl
    rw [hq, hb'] at hval
    simp at hval

end JenkinsNakanoMatrices

end Papers.arxiv_2510_21477
