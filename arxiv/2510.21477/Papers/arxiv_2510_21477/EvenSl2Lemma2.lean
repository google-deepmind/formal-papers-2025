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

public import Papers.arxiv_2510_21477.JenkinsNakanoDefs

/-!
# Explicit $\mathfrak{sl}_2$-Triple for the Upper Block $E_1$ (Lemma 2)

Formalization of Lemma 2 in Section 3.2 of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.jnH1D`, `Papers.arxiv_2510_21477.jnH1I`,
  `Papers.arxiv_2510_21477.jnH1`, `Papers.arxiv_2510_21477.jnF1Block`,
  `Papers.arxiv_2510_21477.jnF1`: semisimple and nilnegative partners $(H_1, F_1)$ for $E_1$.
- `Papers.arxiv_2510_21477.jnF1Block_recurrence`,
  `Papers.arxiv_2510_21477.lemma2_bracket_he`,
  `Papers.arxiv_2510_21477.lemma2_bracket_hf`,
  `Papers.arxiv_2510_21477.lemma2_bracket_ef`,
  `Papers.arxiv_2510_21477.lemma2_isSl2Triple`,
  `Papers.arxiv_2510_21477.lemma2_isSl2Triple_of_ne_zero`: Lemma 2.

## Source correspondence

- `main.tex` (Section 3.2, lines 450–650).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra LieAlgebra Matrix

section PrivateHelpers

private lemma cast_fin_val' {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

private lemma diagonal_commutator_apply {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]
    (v : α → K) (M : Matrix α α K) (a b : α) :
    (Matrix.diagonal v * M - M * Matrix.diagonal v) a b = (v a - v b) * M a b := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

private lemma blockDiagonal'_apply_of_eq_fst {t : ℕ} {k : Fin t → ℕ} {K : Type*} [Zero K]
    (B : ∀ i : Fin t, Matrix (Fin (k i)) (Fin (k i)) K)
    (x y : Σ i : Fin t, Fin (k i)) :
    Matrix.blockDiagonal' B x y =
      if h : x.1 = y.1 then B y.1 (cast (congrArg Fin (congrArg k h)) x.2) y.2 else 0 := by
  rcases x with ⟨i, r⟩; rcases y with ⟨j, c⟩
  simp only [Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

private def subdiagMat {K : Type*} [Zero K] (k : ℕ) (w : ℕ → K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun r c ↦ if r.1 = c.1 + 1 then w c.1 else 0

private lemma jordan_subdiag_commutator {K : Type*} [CommRing K] (k : ℕ) (w : ℕ → K)
    (r c : Fin k) :
    (jordanBlockMatrix K k * subdiagMat k w - subdiagMat k w * jordanBlockMatrix K k) r c =
      if r = c then
        (if r.1 + 1 < k then w r.1 else 0) - (if 0 < r.1 then w (r.1 - 1) else 0)
      else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ u : Fin k, jordanBlockMatrix K k r u * subdiagMat k w u c) =
      if r = c then (if r.1 + 1 < k then w r.1 else 0) else 0 := by
    by_cases hr : r.1 + 1 < k
    · let u₀ : Fin k := ⟨r.1 + 1, hr⟩
      rw [Finset.sum_eq_single u₀]
      · simp only [jordanBlockMatrix_apply, subdiagMat, Matrix.of_apply,
          show r.1 + 1 = u₀.1 from rfl, ↓reduceIte, one_mul]
        by_cases hrc : r = c
        · subst hrc; simp [u₀, hr]
        · simp [hrc, show u₀.1 ≠ c.1 + 1 from fun h ↦ hrc (Fin.ext (by dsimp [u₀] at h; omega))]
      · intro u _ hu
        rw [jordanBlockMatrix_apply]; simp [show r.1 + 1 ≠ u.1 from fun h ↦ hu (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ u₀) h
    · simp only [hr, ↓reduceIte, ite_self]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [jordanBlockMatrix_apply]; simp [show r.1 + 1 ≠ u.1 by omega]
  have h2 : (∑ u : Fin k, subdiagMat k w r u * jordanBlockMatrix K k u c) =
      if r = c then (if 0 < r.1 then w (r.1 - 1) else 0) else 0 := by
    by_cases hc : 0 < c.1
    · let u₀ : Fin k := ⟨c.1 - 1, by omega⟩
      rw [Finset.sum_eq_single u₀]
      · have huc : u₀.1 + 1 = c.1 := by dsimp [u₀]; omega
        simp only [jordanBlockMatrix_apply, subdiagMat, Matrix.of_apply, huc, ↓reduceIte, mul_one]
        by_cases hrc : r = c
        · subst hrc; simp [hc, u₀]
        · simp [hrc, show r.1 ≠ c.1 from fun h ↦ hrc (Fin.ext h)]
      · intro u _ hu
        rw [jordanBlockMatrix_apply]
        simp [show u.1 + 1 ≠ c.1 from fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ u₀) h
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        rw [jordanBlockMatrix_apply]; simp [show u.1 + 1 ≠ c.1 by omega]]
      by_cases hrc : r = c
      · subst hrc; simp [hc]
      · simp [hrc]
  rw [h1, h2]; split_ifs <;> simp

private def embedBlock {K : Type*} [Zero K] {m n N : ℕ} (d : JenkinsNakanoData m n)
    (B : ∀ i : Fin d.t, Matrix (Fin (d.k i)) (Fin (d.k i)) K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun a b ↦
    if ha : a.1 < d.r then
      if hb : b.1 < d.r then
        Matrix.blockDiagonal' B (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
      else 0
    else 0

private lemma embedBlock_mul {K : Type*} [Semiring K] {m n N : ℕ} (d : JenkinsNakanoData m n)
    (hN : d.r ≤ N) (A B : ∀ i : Fin d.t, Matrix (Fin (d.k i)) (Fin (d.k i)) K) :
    embedBlock (N := N) d A * embedBlock (N := N) d B =
      embedBlock (N := N) d (fun i ↦ A i * B i) := by
  ext a b
  rw [Matrix.mul_apply]; simp only [embedBlock, Matrix.of_apply]
  by_cases ha : a.1 < d.r <;> by_cases hb : b.1 < d.r
  · simp only [ha, hb, ↓reduceDIte]
    have hsub : (∑ c : Fin N,
        (if hc : c.1 < d.r then
            Matrix.blockDiagonal' A (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨c.1, hc⟩)
          else 0) *
        (if hc : c.1 < d.r then
            Matrix.blockDiagonal' B (d.sigmaEquiv.symm ⟨c.1, hc⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
          else 0)) =
      ∑ c : Fin d.r,
        Matrix.blockDiagonal' A (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm c) *
          Matrix.blockDiagonal' B (d.sigmaEquiv.symm c) (d.sigmaEquiv.symm ⟨b.1, hb⟩) := by
      let S : Finset (Fin N) := Finset.univ.image (Fin.castLE hN)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hN h)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Fin.val_castLE, c.isLt, ↓reduceDIte]
      · intro c _ hcS
        have hnot : ¬ c.1 < d.r := fun hlt ↦ hcS <| Finset.mem_image.mpr
          ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
    rw [hsub, ← d.sigmaEquiv.sum_comp]
    have hmul := congrArg (fun M ↦ M (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩))
      (Matrix.blockDiagonal'_mul A B)
    simpa only [Equiv.symm_apply_apply, Matrix.mul_apply] using hmul.symm
  · simp only [ha, hb, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by split_ifs <;> simp
  · simp only [ha, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by simp
  · simp only [ha, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by simp

private lemma embedBlock_sub {K : Type*} [Ring K] {m n N : ℕ} (d : JenkinsNakanoData m n)
    (A B : ∀ i : Fin d.t, Matrix (Fin (d.k i)) (Fin (d.k i)) K) :
    embedBlock (N := N) d A - embedBlock (N := N) d B =
      embedBlock (N := N) d (fun i ↦ A i - B i) := by
  ext a b
  simp only [Matrix.sub_apply, embedBlock, Matrix.of_apply]
  by_cases ha : a.1 < d.r <;> by_cases hb : b.1 < d.r
  · simp only [ha, hb, ↓reduceDIte, Matrix.blockDiagonal'_apply]
    split_ifs <;> simp
  all_goals simp [ha, hb]

end PrivateHelpers

section Lemma2

variable (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)

/-- Diagonal entries of $H_1^D$ in Lemma 2 (equation (6)): $D_{k_i}$ on block $i$,
$d_p = -(k_{i_p} + 1)$ on indices $r \le a < r + r_1$, and $0$ otherwise. -/
def jnH1DDiag (a : Fin m) : K :=
  if ha : a.1 < d.r then
    let ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
    (d.k ij.1 : K) - 1 - 2 * (ij.2.1 : K)
  else if ha1 : a.1 < d.r + d.r₁ then
    -((d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K) + 1)
  else 0

/-- Diagonal entries of $H_1^I$ in Lemma 2 (equation (6)): $1$ on column-selected blocks
(`∃ p, d.colBlock p = i`) and on indices $r \le a < r + r_1$, and $0$ otherwise. -/
def jnH1IDiag (a : Fin m) : K :=
  if ha : a.1 < d.r then
    if ∃ p : Fin d.r₁, d.colBlock p = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 then 1 else 0
  else if a.1 < d.r + d.r₁ then 1
  else 0

/-- Unfolding lemma for `jnH1DDiag`. -/
theorem jnH1DDiag_apply (a : Fin m) :
    jnH1DDiag K d a =
      if ha : a.1 < d.r then
        let ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
        (d.k ij.1 : K) - 1 - 2 * (ij.2.1 : K)
      else if ha1 : a.1 < d.r + d.r₁ then
        -((d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K) + 1)
      else 0 := by rfl

/-- Unfolding lemma for `jnH1IDiag`. -/
theorem jnH1IDiag_apply (a : Fin m) :
    jnH1IDiag K d a =
      if ha : a.1 < d.r then
        if ∃ p : Fin d.r₁, d.colBlock p = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 then 1 else 0
      else if a.1 < d.r + d.r₁ then 1
      else 0 := by rfl

/-- First summand $H_1^D$ of $H_1$ in Lemma 2 (equation (6)). -/
def jnH1D : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal (jnH1DDiag K d)

/-- Second summand $H_1^I$ of $H_1$ in Lemma 2 (equation (6)). -/
def jnH1I : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal (jnH1IDiag K d)

/-- Semisimple element $H_1 = H_1^D + H_1^I \in \mathfrak{sl}_m(K)$ of Lemma 2 (equation (6)). -/
def jnH1 : Matrix (Fin m) (Fin m) K :=
  jnH1D K d + jnH1I K d

/-- Definitional sum form of `jnH1 K d`. -/
theorem jnH1_def : jnH1 K d = jnH1D K d + jnH1I K d := by rfl

/-- Entry formula for `jnH1D K d`. -/
@[simp]
theorem jnH1D_apply (a b : Fin m) :
    jnH1D K d a b = if a = b then jnH1DDiag K d a else 0 := by
  exact Matrix.diagonal_apply (jnH1DDiag K d) a b

/-- Entry formula for `jnH1I K d`. -/
@[simp]
theorem jnH1I_apply (a b : Fin m) :
    jnH1I K d a b = if a = b then jnH1IDiag K d a else 0 := by
  exact Matrix.diagonal_apply (jnH1IDiag K d) a b

/-- Entry formula for `jnH1 K d`. -/
@[simp]
theorem jnH1_apply (a b : Fin m) :
    jnH1 K d a b = if a = b then jnH1DDiag K d a + jnH1IDiag K d a else 0 := by
  simp only [jnH1, Matrix.add_apply, jnH1D_apply, jnH1I_apply]
  split_ifs <;> simp

/-- Subdiagonal block $\tilde{J}_i$ of $F_1$ in Lemma 2. -/
def jnF1Block (i : Fin d.t) : Matrix (Fin (d.k i)) (Fin (d.k i)) K :=
  Matrix.of fun r c ↦
    if r.1 = c.1 + 1 then
      if ∃ p : Fin d.r₁, d.colBlock p = i then ((c.1 + 1 : ℕ) : K) * ((d.k i - c.1 : ℕ) : K)
      else ((c.1 + 1 : ℕ) : K) * ((d.k i - 1 - c.1 : ℕ) : K)
    else 0

/-- Entry formula for `jnF1Block K d i`. -/
@[simp]
theorem jnF1Block_apply (i : Fin d.t) (r c : Fin (d.k i)) :
    jnF1Block K d i r c =
      if r.1 = c.1 + 1 then
        if ∃ p : Fin d.r₁, d.colBlock p = i then ((c.1 + 1 : ℕ) : K) * ((d.k i - c.1 : ℕ) : K)
        else ((c.1 + 1 : ℕ) : K) * ((d.k i - 1 - c.1 : ℕ) : K)
      else 0 := by rfl

/-- Inductive recurrence characterizing the subdiagonal entries $a_\alpha^i$ of $\tilde{J}_i$
in Lemma 2 (`main.tex` lines 503–514). -/
theorem jnF1Block_recurrence (i : Fin d.t) :
    (∀ h1 : 1 < d.k i,
      jnF1Block K d i ⟨1, h1⟩ ⟨0, Nat.zero_lt_of_lt h1⟩ =
        if ∃ p : Fin d.r₁, d.colBlock p = i then (d.k i : K) else (d.k i : K) - 1) ∧
    (∀ (α : ℕ) (hα : 1 ≤ α) (hα1 : α + 1 < d.k i),
      jnF1Block K d i ⟨α + 1, hα1⟩ ⟨α, Nat.lt_of_succ_lt hα1⟩ -
          jnF1Block K d i ⟨α, Nat.lt_of_succ_lt hα1⟩ ⟨α - 1, by omega⟩ =
        if ∃ p : Fin d.r₁, d.colBlock p = i then
          diagSl2HBlock K (d.k i) ⟨α, Nat.lt_of_succ_lt hα1⟩ ⟨α, Nat.lt_of_succ_lt hα1⟩ + 1
        else
          diagSl2HBlock K (d.k i) ⟨α, Nat.lt_of_succ_lt hα1⟩ ⟨α, Nat.lt_of_succ_lt hα1⟩) := by
  refine ⟨fun h1 ↦ ?_, fun α hα hα1 ↦ ?_⟩
  · simp only [jnF1Block_apply, ↓reduceIte, zero_add, Nat.sub_zero, Nat.cast_one, one_mul]
    split_ifs
    · rfl
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
  · have hα_eq : α - 1 + 1 = α := by omega
    simp only [jnF1Block_apply, diagSl2HBlock_apply, hα_eq, ↓reduceIte]
    split_ifs
    · rw [Nat.cast_sub (by omega : α ≤ d.k i), Nat.cast_sub (by omega : α - 1 ≤ d.k i),
        Nat.cast_sub hα]
      push_cast; ring
    · rw [Nat.cast_sub (by omega : α ≤ d.k i - 1), Nat.cast_sub (by omega : α - 1 ≤ d.k i - 1),
        Nat.cast_sub (by omega : 1 ≤ d.k i), Nat.cast_sub hα]
      push_cast; ring

/-- Nilnegative element $F_1 \in \mathfrak{sl}_m(K)$ of Lemma 2. -/
def jnF1 : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b ↦
    if hb : b.1 < d.r then
      if ha : a.1 < d.r then
        Matrix.blockDiagonal' (fun i ↦ jnF1Block K d i)
          (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
      else if ha1 : a.1 < d.r + d.r₁ then
        if ⟨b.1, hb⟩ = d.iCol ⟨a.1 - d.r, by omega⟩ then
          (d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K)
        else 0
      else 0
    else 0

/-- Entry formula for `jnF1 K d`. -/
theorem jnF1_apply (a b : Fin m) :
    jnF1 K d a b =
      if hb : b.1 < d.r then
        if ha : a.1 < d.r then
          Matrix.blockDiagonal' (fun i ↦ jnF1Block K d i)
            (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
        else if ha1 : a.1 < d.r + d.r₁ then
          if ⟨b.1, hb⟩ = d.iCol ⟨a.1 - d.r, by omega⟩ then
            (d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K)
          else 0
        else 0
      else 0 := by rfl

private lemma jnH1_eq_diagonal :
    jnH1 K d = Matrix.diagonal (fun a ↦ jnH1DDiag K d a + jnH1IDiag K d a) := by
  ext a b; simp [Matrix.diagonal_apply]

/-- Lemma 2 commutator identity $[H_1, E_1] = 2 E_1$. -/
theorem lemma2_bracket_he :
    jnH1 K d * jnE1 K d - jnE1 K d * jnH1 K d = (2 : K) • jnE1 K d := by
  ext a b
  rw [jnH1_eq_diagonal, diagonal_commutator_apply, Matrix.smul_apply, smul_eq_mul, jnE1_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte]
    by_cases hb : b.1 < d.r
    · simp only [hb, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
      by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
      · simp only [hblk, ↓reduceDIte, jordanBlockMatrix_apply]
        by_cases hstep : (cast (congrArg Fin (congrArg d.k hblk))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2).1 + 1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1
        · simp only [hstep, ↓reduceIte]; rw [cast_fin_val' (congrArg d.k hblk)] at hstep
          simp only [jnH1DDiag_apply, jnH1IDiag_apply, ha, hb, ↓reduceDIte, hblk, ← hstep]
          push_cast; ring
        · simp [hstep]
      · simp [hblk]
    · simp only [hb, ↓reduceDIte]
      by_cases hb1 : b.1 < d.r + d.r₁
      · simp only [hb1, ↓reduceDIte]
        by_cases hcol : (⟨a.1, ha⟩ : Fin d.r) = d.iCol ⟨b.1 - d.r, by omega⟩
        · simp only [hcol, ↓reduceIte]
          have hsym : d.sigmaEquiv.symm ⟨a.1, ha⟩ = ⟨d.colBlock ⟨b.1 - d.r, by omega⟩,
              ⟨d.k (d.colBlock ⟨b.1 - d.r, by omega⟩) - 1,
                Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩ := by
            rw [hcol, JenkinsNakanoData.sigmaEquiv_symm_iCol]
          have hfst := congrArg Sigma.fst hsym
          have hsnd := congrArg (fun x : Σ i : Fin d.t, Fin (d.k i) ↦ x.2.1) hsym
          have his : ∃ p' : Fin d.r₁, d.colBlock p' = d.colBlock ⟨b.1 - d.r, by omega⟩ :=
            ⟨⟨b.1 - d.r, by omega⟩, rfl⟩
          simp only [jnH1DDiag_apply, jnH1IDiag_apply, ha, hb, hb1, ↓reduceDIte, hfst, hsnd,
            his, ↓reduceIte]
          rw [Nat.cast_sub (d.hk_pos _)]; push_cast; ring
        · simp [hcol]
      · simp [hb1]
  · simp [ha]

/-- Lemma 2 commutator identity $[H_1, F_1] = -2 F_1$. -/
theorem lemma2_bracket_hf :
    jnH1 K d * jnF1 K d - jnF1 K d * jnH1 K d = -((2 : K) • jnF1 K d) := by
  ext a b
  rw [jnH1_eq_diagonal, diagonal_commutator_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, jnF1_apply]
  by_cases hb : b.1 < d.r
  · simp only [hb, ↓reduceDIte]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
      by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
      · simp only [hblk, ↓reduceDIte, jnF1Block_apply]
        by_cases hstep : (cast (congrArg Fin (congrArg d.k hblk))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1 + 1
        · simp only [hstep, ↓reduceIte]; rw [cast_fin_val' (congrArg d.k hblk)] at hstep
          simp only [jnH1DDiag_apply, jnH1IDiag_apply, ha, hb, ↓reduceDIte, hblk, hstep]
          push_cast; ring
        · simp [hstep]
      · simp [hblk]
    · simp only [ha, ↓reduceDIte]
      by_cases ha1 : a.1 < d.r + d.r₁
      · simp only [ha1, ↓reduceDIte]
        by_cases hcol : (⟨b.1, hb⟩ : Fin d.r) = d.iCol ⟨a.1 - d.r, by omega⟩
        · simp only [hcol, ↓reduceIte]
          have hsym : d.sigmaEquiv.symm ⟨b.1, hb⟩ = ⟨d.colBlock ⟨a.1 - d.r, by omega⟩,
              ⟨d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) - 1,
                Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩ := by
            rw [hcol, JenkinsNakanoData.sigmaEquiv_symm_iCol]
          have hfst := congrArg Sigma.fst hsym
          have hsnd := congrArg (fun x : Σ i : Fin d.t, Fin (d.k i) ↦ x.2.1) hsym
          have his : ∃ p' : Fin d.r₁, d.colBlock p' = d.colBlock ⟨a.1 - d.r, by omega⟩ :=
            ⟨⟨a.1 - d.r, by omega⟩, rfl⟩
          simp only [jnH1DDiag_apply, jnH1IDiag_apply, ha, ha1, hb, ↓reduceDIte, hfst, hsnd,
            his, ↓reduceIte]
          rw [Nat.cast_sub (d.hk_pos _)]; push_cast; ring
        · simp [hcol]
      · simp [ha1]
  · simp [hb]

private def jnE1C : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b ↦
    if ha : a.1 < d.r then
      if hb : b.1 < d.r then 0
      else if hb1 : b.1 < d.r + d.r₁ then
        if ⟨a.1, ha⟩ = d.iCol ⟨b.1 - d.r, by omega⟩ then 1 else 0
      else 0
    else 0

private def jnF1C : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b ↦
    if hb : b.1 < d.r then
      if ha : a.1 < d.r then 0
      else if ha1 : a.1 < d.r + d.r₁ then
        if ⟨b.1, hb⟩ = d.iCol ⟨a.1 - d.r, by omega⟩ then
          (d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K)
        else 0
      else 0
    else 0

private lemma jnE1_eq_add :
    jnE1 K d = embedBlock (N := m) d (fun i ↦ jordanBlockMatrix K (d.k i)) + jnE1C K d := by
  ext a b; rw [Matrix.add_apply, jnE1_apply]; simp only [embedBlock, jnE1C, Matrix.of_apply]
  by_cases ha : a.1 < d.r <;> by_cases hb : b.1 < d.r <;> by_cases hb1 : b.1 < d.r + d.r₁ <;>
    simp [ha, hb, hb1]

private lemma jnF1_eq_add :
    jnF1 K d = embedBlock (N := m) d (fun i ↦ jnF1Block K d i) + jnF1C K d := by
  ext a b; rw [Matrix.add_apply, jnF1_apply]; simp only [embedBlock, jnF1C, Matrix.of_apply]
  by_cases hb : b.1 < d.r <;> by_cases ha : a.1 < d.r <;> by_cases ha1 : a.1 < d.r + d.r₁ <;>
    simp [ha, hb, ha1]

private lemma jnF1Block_bracket_ef (i : Fin d.t) (r c : Fin (d.k i)) :
    (jordanBlockMatrix K (d.k i) * jnF1Block K d i -
        jnF1Block K d i * jordanBlockMatrix K (d.k i)) r c =
      if r = c then
        ((d.k i : K) - 1 - 2 * (r.1 : K)) + (if ∃ p, d.colBlock p = i then 1 else 0) -
          (if (∃ p, d.colBlock p = i) ∧ r.1 = d.k i - 1 then (d.k i : K) else 0)
      else 0 := by
  have heq : jnF1Block K d i = subdiagMat (d.k i) (fun u ↦
      if ∃ p : Fin d.r₁, d.colBlock p = i then ((u + 1 : ℕ) : K) * ((d.k i - u : ℕ) : K)
      else ((u + 1 : ℕ) : K) * ((d.k i - 1 - u : ℕ) : K)) := by ext; rfl
  rw [heq, jordan_subdiag_commutator]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]; have hlt := r.isLt
    by_cases his : ∃ p, d.colBlock p = i
    · have hA : (if r.1 + 1 < d.k i then
          (if ∃ p, d.colBlock p = i then ((r.1 + 1 : ℕ) : K) * ((d.k i - r.1 : ℕ) : K)
            else ((r.1 + 1 : ℕ) : K) * ((d.k i - 1 - r.1 : ℕ) : K)) else 0) =
          ((r.1 : K) + 1) * ((d.k i : K) - (r.1 : K)) -
            (if r.1 = d.k i - 1 then (d.k i : K) else 0) := by
        simp only [his, ↓reduceIte]
        by_cases h1 : r.1 + 1 < d.k i
        · simp only [h1, show r.1 ≠ d.k i - 1 by omega, ↓reduceIte,
            Nat.cast_sub (by omega : r.1 ≤ d.k i)]; push_cast; ring
        · have hke : (d.k i : K) = (r.1 : K) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast (R := K)) (by omega : d.k i = r.1 + 1)
          simp only [h1, ↓reduceIte]
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by omega) hne, hke]; ring
      have hB : (if 0 < r.1 then
          (if ∃ p, d.colBlock p = i then
            ((r.1 - 1 + 1 : ℕ) : K) * ((d.k i - (r.1 - 1) : ℕ) : K)
          else ((r.1 - 1 + 1 : ℕ) : K) * ((d.k i - 1 - (r.1 - 1) : ℕ) : K)) else 0) =
          (r.1 : K) * ((d.k i : K) - (r.1 : K) + 1) := by
        simp only [his, ↓reduceIte]
        by_cases h0 : 0 < r.1
        · simp only [h0, ↓reduceIte, show r.1 - 1 + 1 = r.1 by omega,
            Nat.cast_sub (by omega : r.1 - 1 ≤ d.k i), Nat.cast_sub (by omega : 1 ≤ r.1)]
          push_cast; ring
        · simp only [h0, ↓reduceIte]; rw [show r.1 = 0 by omega]; simp
      rw [hA, hB]; simp only [his, true_and, ↓reduceIte]; ring
    · have hA : (if r.1 + 1 < d.k i then
          (if ∃ p, d.colBlock p = i then ((r.1 + 1 : ℕ) : K) * ((d.k i - r.1 : ℕ) : K)
            else ((r.1 + 1 : ℕ) : K) * ((d.k i - 1 - r.1 : ℕ) : K)) else 0) =
          ((r.1 : K) + 1) * ((d.k i : K) - 1 - (r.1 : K)) := by
        simp only [his, ↓reduceIte]
        by_cases h1 : r.1 + 1 < d.k i
        · simp only [h1, ↓reduceIte, Nat.cast_sub (by omega : r.1 ≤ d.k i - 1),
            Nat.cast_sub (by omega : 1 ≤ d.k i)]; push_cast; ring
        · have hke : (d.k i : K) = (r.1 : K) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast (R := K)) (by omega : d.k i = r.1 + 1)
          simp only [h1, ↓reduceIte]; rw [hke]; ring
      have hB : (if 0 < r.1 then
          (if ∃ p, d.colBlock p = i then
            ((r.1 - 1 + 1 : ℕ) : K) * ((d.k i - (r.1 - 1) : ℕ) : K)
          else ((r.1 - 1 + 1 : ℕ) : K) * ((d.k i - 1 - (r.1 - 1) : ℕ) : K)) else 0) =
          (r.1 : K) * ((d.k i : K) - (r.1 : K)) := by
        simp only [his, ↓reduceIte]
        by_cases h0 : 0 < r.1
        · simp only [h0, ↓reduceIte, show r.1 - 1 + 1 = r.1 by omega,
            show d.k i - 1 - (r.1 - 1) = d.k i - r.1 by omega,
            Nat.cast_sub (by omega : r.1 ≤ d.k i)]
        · simp only [h0, ↓reduceIte]; rw [show r.1 = 0 by omega]; simp
      rw [hA, hB]; simp only [his, false_and, ↓reduceIte]; ring
  · simp [hrc]

/-- Lemma 2 commutator identity $[E_1, F_1] = H_1$. -/
theorem lemma2_bracket_ef :
    jnE1 K d * jnF1 K d - jnF1 K d * jnE1 K d = jnH1 K d := by
  let EJ := embedBlock (N := m) d (fun i ↦ jordanBlockMatrix K (d.k i))
  let FJ := embedBlock (N := m) d (fun i ↦ jnF1Block K d i)
  have h1 : EJ * jnF1C K d = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : c.1 < d.r <;> simp [EJ, embedBlock, jnF1C, hc]
  have h2 : jnE1C K d * FJ = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : c.1 < d.r <;> simp [FJ, embedBlock, jnE1C, hc]
  have h3 : FJ * jnE1C K d = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases ha : a.1 < d.r <;> by_cases hc : c.1 < d.r
    · by_cases hb : b.1 < d.r
      · simp [FJ, embedBlock, jnE1C, ha, hc, hb]
      · by_cases hb1 : b.1 < d.r + d.r₁
        · by_cases hcol : (⟨c.1, hc⟩ : Fin d.r) = d.iCol ⟨b.1 - d.r, by omega⟩
          · simp only [FJ, embedBlock, jnE1C, Matrix.of_apply, ha, hc, hb, hb1, ↓reduceDIte]
            rw [hcol]
            simp only [↓reduceIte, mul_one, blockDiagonal'_apply_of_eq_fst,
              JenkinsNakanoData.sigmaEquiv_symm_iCol]
            split_ifs with hblk
            · simp only [jnF1Block_apply]
              rw [cast_fin_val' (congrArg d.k hblk)]
              have hlt := (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt
              have hkp := d.hk_pos (d.colBlock ⟨b.1 - d.r, by omega⟩)
              have hkeq := congrArg d.k hblk
              exact ite_eq_right_iff.mpr fun _ ↦ by omega
            · rfl
          · simp [FJ, embedBlock, jnE1C, ha, hc, hb, hb1, hcol]
        · simp [FJ, embedBlock, jnE1C, ha, hc, hb, hb1]
    all_goals simp [FJ, embedBlock, jnE1C, ha, hc]
  have h4 : jnF1C K d * EJ = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 < d.r <;> by_cases hb : b.1 < d.r
    · by_cases ha : a.1 < d.r
      · simp [EJ, embedBlock, jnF1C, ha, hc, hb]
      · by_cases ha1 : a.1 < d.r + d.r₁
        · by_cases hcol : (⟨c.1, hc⟩ : Fin d.r) = d.iCol ⟨a.1 - d.r, by omega⟩
          · simp only [EJ, embedBlock, jnF1C, Matrix.of_apply, hc, hb, ha, ha1, ↓reduceDIte]
            rw [hcol]
            simp only [↓reduceIte, blockDiagonal'_apply_of_eq_fst,
              JenkinsNakanoData.sigmaEquiv_symm_iCol]
            split_ifs with hblk
            · simp only [jordanBlockMatrix_apply]
              rw [cast_fin_val' (congrArg d.k hblk)]; dsimp only
              have hlt := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt
              have hkp := d.hk_pos (d.colBlock ⟨a.1 - d.r, by omega⟩)
              have hkeq := congrArg d.k hblk
              rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]
            · exact mul_zero _
          · simp [EJ, embedBlock, jnF1C, ha, ha1, hc, hb, hcol]
        · simp [EJ, embedBlock, jnF1C, ha, ha1, hc, hb]
    all_goals simp [EJ, embedBlock, jnF1C, hc, hb]
  have hexp : jnE1 K d * jnF1 K d - jnF1 K d * jnE1 K d =
      (EJ * FJ - FJ * EJ) + jnE1C K d * jnF1C K d - jnF1C K d * jnE1C K d := by
    rw [jnE1_eq_add, jnF1_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4]; abel
  have hCC : ∀ a b : Fin m, (jnE1C K d * jnF1C K d) a b =
      if ha : a.1 < d.r then
        if a = b ∧ (∃ p : Fin d.r₁, d.colBlock p = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1) ∧
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 = d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 then
          (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 : K)
        else 0
      else 0 := by
    intro a b; rw [Matrix.mul_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]; set ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
      by_cases hcond : (∃ p : Fin d.r₁, d.colBlock p = ij.1) ∧ ij.2.1 = d.k ij.1 - 1
      · obtain ⟨⟨p, hp⟩, hlast⟩ := hcond
        have ha_ic : (⟨a.1, ha⟩ : Fin d.r) = d.iCol p := by
          apply d.sigmaEquiv.symm.injective; rw [JenkinsNakanoData.sigmaEquiv_symm_iCol]
          rcases hsym_a : d.sigmaEquiv.symm ⟨a.1, ha⟩ with ⟨i, j⟩
          have hij : ij = ⟨i, j⟩ := hsym_a
          rw [hij] at hp hlast; dsimp only at hp hlast
          subst hp; exact Sigma.ext rfl (heq_of_eq (Fin.ext hlast))
        let c₀ : Fin m := ⟨d.r + p.1,
          lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩
        have hc₀_nr : ¬ c₀.1 < d.r := by simp [c₀]
        have hc₀_r1 : c₀.1 < d.r + d.r₁ := by simp [c₀]
        have hc₀_p : (⟨c₀.1 - d.r, by omega⟩ : Fin d.r₁) = p := Fin.ext (by simp [c₀])
        rw [Finset.sum_eq_single c₀]
        · simp only [jnE1C, jnF1C, Matrix.of_apply, ha, hc₀_nr, hc₀_r1, ↓reduceDIte,
            hc₀_p, ha_ic, ↓reduceIte, one_mul]
          by_cases hab : a = b
          · subst hab; have his : ∃ p' : Fin d.r₁, d.colBlock p' = ij.1 := ⟨p, hp⟩
            simp [ha, ha_ic, his, hlast, hp]
          · simp only [hab, false_and, ↓reduceIte]
            by_cases hb : b.1 < d.r
            · simp only [hb, ↓reduceDIte]; refine ite_eq_right_iff.mpr fun hbc ↦ absurd ?_ hab
              have hval : a.1 = b.1 := congrArg (Fin.val (n := d.r)) (ha_ic.trans hbc.symm)
              exact Fin.ext hval
            · simp [hb]
        · intro c _ hc
          by_cases hcr : c.1 < d.r
          · simp [jnE1C, ha, hcr]
          · by_cases hcr1 : c.1 < d.r + d.r₁
            · simp only [jnE1C, Matrix.of_apply, ha, hcr, hcr1, ↓reduceDIte]
              by_cases hcol : (⟨a.1, ha⟩ : Fin d.r) = d.iCol ⟨c.1 - d.r, by omega⟩
              · exfalso
                have hval := congrArg Fin.val (d.iCol_injective (ha_ic.symm.trans hcol))
                exact hc (Fin.ext (by dsimp [c₀]; dsimp at hval; omega))
              · simp [hcol]
            · simp [jnE1C, ha, hcr, hcr1]
        · exact fun h ↦ absurd (Finset.mem_univ c₀) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcond]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hcr : c.1 < d.r
        · simp [jnE1C, ha, hcr]
        · by_cases hcr1 : c.1 < d.r + d.r₁
          · by_cases hcol : (⟨a.1, ha⟩ : Fin d.r) = d.iCol ⟨c.1 - d.r, by omega⟩
            · exfalso
              have hsym : ij = ⟨d.colBlock ⟨c.1 - d.r, by omega⟩,
                  ⟨d.k (d.colBlock ⟨c.1 - d.r, by omega⟩) - 1,
                    Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩ := by
                change d.sigmaEquiv.symm ⟨a.1, ha⟩ = _
                rw [hcol, JenkinsNakanoData.sigmaEquiv_symm_iCol]
              have h1' : d.colBlock ⟨c.1 - d.r, by omega⟩ = ij.1 := (congrArg Sigma.fst hsym).symm
              have h2' : ij.2.1 = d.k ij.1 - 1 := by
                have hs := congrArg (fun x : Σ i : Fin d.t, Fin (d.k i) ↦ x.2.1) hsym
                dsimp only at hs; rw [hs, h1']
              exact hcond ⟨⟨⟨c.1 - d.r, by omega⟩, h1'⟩, h2'⟩
            · simp [jnE1C, ha, hcr, hcr1, hcol]
          · simp [jnE1C, ha, hcr, hcr1]
    · simp only [ha, ↓reduceDIte]; exact Finset.sum_eq_zero fun c _ ↦ by simp [jnE1C, ha]
  have hCC' : ∀ a b : Fin m, (jnF1C K d * jnE1C K d) a b =
      if ha : a.1 < d.r then 0
      else if ha1 : a.1 < d.r + d.r₁ then
        if a = b then (d.k (d.colBlock ⟨a.1 - d.r, by omega⟩) : K) else 0
      else 0 := by
    intro a b; rw [Matrix.mul_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]; exact Finset.sum_eq_zero fun c _ ↦ by
        by_cases hcr : c.1 < d.r <;> simp [jnF1C, ha, hcr]
    · simp only [ha, ↓reduceDIte]
      by_cases ha1 : a.1 < d.r + d.r₁
      · simp only [ha1, ↓reduceDIte]
        let p : Fin d.r₁ := ⟨a.1 - d.r, by omega⟩
        let c₀ : Fin m := ⟨(d.iCol p).1, lt_of_lt_of_le (d.iCol p).isLt d.r_le_m⟩
        have hc₀_r : c₀.1 < d.r := (d.iCol p).isLt
        have hc₀_ic : (⟨c₀.1, hc₀_r⟩ : Fin d.r) = d.iCol p := Fin.ext rfl
        rw [Finset.sum_eq_single c₀]
        · simp only [jnF1C, jnE1C, Matrix.of_apply, hc₀_r, ha, ha1, ↓reduceDIte, hc₀_ic]
          dsimp only [p]
          simp only [↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp [ha, ha1]
          · simp only [hab, ↓reduceIte]
            by_cases hb : b.1 < d.r
            · simp [hb]
            · by_cases hb1 : b.1 < d.r + d.r₁
              · simp only [hb, hb1, ↓reduceDIte]
                by_cases hcol : d.iCol ⟨a.1 - d.r, by omega⟩ = d.iCol ⟨b.1 - d.r, by omega⟩
                · exfalso; have hval := congrArg Fin.val (d.iCol_injective hcol)
                  dsimp at hval; exact hab (Fin.ext (by omega))
                · simp [hcol]
              · simp [hb, hb1]
        · intro c _ hc
          by_cases hcr : c.1 < d.r
          · simp only [jnF1C, Matrix.of_apply, hcr, ha, ha1, ↓reduceDIte]
            by_cases hcol : (⟨c.1, hcr⟩ : Fin d.r) = d.iCol ⟨a.1 - d.r, by omega⟩
            · have hval : c.1 = c₀.1 := congrArg (Fin.val (n := d.r)) hcol
              exact absurd (Fin.ext hval) hc
            · simp [hcol]
          · simp [jnF1C, hcr]
        · exact fun h ↦ absurd (Finset.mem_univ c₀) h
      · simp only [ha1, ↓reduceDIte]; exact Finset.sum_eq_zero fun c _ ↦ by
          by_cases hcr : c.1 < d.r <;> simp [jnF1C, ha, ha1, hcr]
  rw [hexp, embedBlock_mul d d.r_le_m, embedBlock_mul d d.r_le_m, embedBlock_sub]
  ext a b; rw [Matrix.sub_apply, Matrix.add_apply, hCC, hCC', jnH1_apply]
  simp only [embedBlock, Matrix.of_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte, sub_zero]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, true_and, blockDiagonal'_apply_of_eq_fst, jnF1Block_bracket_ef,
        jnH1DDiag_apply, jnH1IDiag_apply, ha, ↓reduceDIte]
      have hcast : cast (congrArg Fin (congrArg d.k rfl)) (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 =
          (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 := rfl
      rw [hcast]; simp only [↓reduceIte]; ring
    · simp only [hab, false_and, ↓reduceIte, add_zero]
      by_cases hb : b.1 < d.r
      · simp only [hb, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
        by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
        · simp only [hblk, ↓reduceDIte, jnF1Block_bracket_ef]
          refine ite_eq_right_iff.mpr fun hrc ↦ ?_
          have hsnd : (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 ≍ (d.sigmaEquiv.symm ⟨b.1, hb⟩).2 := by
            rw [← hrc]; exact (cast_heq _ _).symm
          have hval : a.1 = b.1 := congrArg (Fin.val (n := d.r))
            (d.sigmaEquiv.symm.injective (Sigma.ext hblk hsnd))
          exact absurd (Fin.ext hval) hab
        · simp [hblk]
      · simp [hb]
  · simp only [ha, ↓reduceDIte, add_zero, zero_sub]
    by_cases ha1 : a.1 < d.r + d.r₁
    · simp only [ha1, ↓reduceDIte]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, jnH1DDiag_apply, jnH1IDiag_apply, ha, ha1, ↓reduceDIte]
        ring
      · simp [hab]
    · by_cases hab : a = b
      · subst hab; simp [jnH1DDiag_apply, jnH1IDiag_apply, ha, ha1]
      · simp [hab, ha1]

/-- `jnH1 K d` has zero trace. -/
theorem jnH1_trace : (jnH1 K d).trace = 0 := by
  rw [← lemma2_bracket_ef K d, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `jnH1 K d` lies in $\mathfrak{sl}_m(K)$. -/
theorem jnH1_mem_sl : jnH1 K d ∈ SpecialLinear.sl (Fin m) K :=
  (SpecialLinear.mem_sl_iff).mpr (jnH1_trace K d)

/-- `jnF1 K d` has zero trace. -/
theorem jnF1_trace : (jnF1 K d).trace = 0 := by
  rw [Matrix.trace]; refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Matrix.diag_apply, jnF1_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst, jnF1Block_apply]
    have hcast : cast (congrArg Fin (congrArg d.k rfl)) (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 =
        (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 := rfl
    rw [hcast]; simp
  · simp [ha]

/-- `jnF1 K d` lies in $\mathfrak{sl}_m(K)$. -/
theorem jnF1_mem_sl : jnF1 K d ∈ SpecialLinear.sl (Fin m) K :=
  (SpecialLinear.mem_sl_iff).mpr (jnF1_trace K d)

/-- Over a characteristic-zero commutative ring, `jnE1 K d ≠ 0` implies `jnH1 K d ≠ 0`. -/
theorem jnH1_ne_zero_of_jnE1_ne_zero [CharZero K] (hE1 : jnE1 K d ≠ 0) :
    jnH1 K d ≠ 0 := by
  intro hH1
  have hcond : (∃ i : Fin d.t, 2 ≤ d.k i) ∨ 0 < d.r₁ := by
    by_contra hnot; push Not at hnot; apply hE1; ext a b; rw [jnE1_apply, Matrix.zero_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      by_cases hb : b.1 < d.r
      · simp only [hb, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
        by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
        · simp only [hblk, ↓reduceDIte, jordanBlockMatrix_apply,
            cast_fin_val' (congrArg d.k hblk)]
          have := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt
          have := hnot.1 (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
          exact ite_eq_right_iff.mpr fun _ ↦ by omega
        · simp [hblk]
      · simp [hb, show ¬ b.1 < d.r + d.r₁ by omega]
    · simp [ha]
  rcases hcond with ⟨i, hi⟩ | hr₁
  · let a_r : Fin d.r := d.sigmaEquiv ⟨i, ⟨0, by omega⟩⟩
    let a : Fin m := ⟨a_r.1, lt_of_lt_of_le a_r.isLt d.r_le_m⟩
    have hval := congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M a a) hH1
    have har : a.1 < d.r := a_r.isLt
    have has : d.sigmaEquiv.symm ⟨a.1, har⟩ = ⟨i, ⟨0, by omega⟩⟩ :=
      d.sigmaEquiv.symm_apply_apply _
    have hfst := congrArg Sigma.fst has
    have hsnd := congrArg (fun x : Σ j : Fin d.t, Fin (d.k j) ↦ x.2.1) has
    simp only [jnH1_apply, ↓reduceIte, Matrix.zero_apply, jnH1DDiag_apply, jnH1IDiag_apply,
      har, ↓reduceDIte, hfst, hsnd, Nat.cast_zero, mul_zero, sub_zero] at hval
    split_ifs at hval
    · have : d.k i = 0 := Nat.cast_eq_zero.mp (by linear_combination hval)
      omega
    · have : d.k i = 1 := Nat.cast_injective (show (d.k i : K) = ((1 : ℕ) : K) by
        simp only [Nat.cast_one]; linear_combination hval)
      omega
  · let a : Fin m := ⟨d.r, lt_of_lt_of_le (by omega) d.r_add_r₁_le_m⟩
    have hval := congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M a a) hH1
    simp only [jnH1_apply, ↓reduceIte, Matrix.zero_apply, jnH1DDiag_apply, jnH1IDiag_apply,
      show ¬ a.1 < d.r by simp [a], show a.1 < d.r + d.r₁ by simp [a, hr₁], ↓reduceDIte] at hval
    have := d.hk_pos (d.colBlock ⟨a.1 - d.r, by dsimp [a]; omega⟩)
    have : d.k (d.colBlock ⟨a.1 - d.r, by dsimp [a]; omega⟩) = 0 :=
      Nat.cast_eq_zero.mp (by linear_combination -hval)
    omega

/-- **Lemma 2** (`main.tex`, lines 450–650):
Whenever `jnH1 K d ≠ 0`, `(jnH1 K d, jnE1 K d, jnF1 K d)` forms an `IsSl2Triple` in
$\mathfrak{sl}_m(K)$. -/
theorem lemma2_isSl2Triple (hH1 : jnH1 K d ≠ 0) :
    IsSl2Triple
      (⟨jnH1 K d, jnH1_mem_sl K d⟩ : SpecialLinear.sl (Fin m) K)
      ⟨jnE1 K d, jnE1_mem_sl d⟩
      ⟨jnF1 K d, jnF1_mem_sl K d⟩ where
  h_ne_zero h := hH1 (congrArg Subtype.val h)
  lie_e_f := Subtype.ext (lemma2_bracket_ef K d)
  lie_h_e_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, lemma2_bracket_he, ← Nat.cast_smul_eq_nsmul K 2]; rfl
  lie_h_f_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, lemma2_bracket_hf, ← Nat.cast_smul_eq_nsmul K 2]; rfl

/-- Corollary of Lemma 2 over `[CharZero K]`: any nonzero `jnE1 K d` extends to the explicit
`IsSl2Triple` `(jnH1 K d, jnE1 K d, jnF1 K d)` in $\mathfrak{sl}_m(K)$. -/
theorem lemma2_isSl2Triple_of_ne_zero [CharZero K] (hE1 : jnE1 K d ≠ 0) :
    IsSl2Triple
      (⟨jnH1 K d, jnH1_mem_sl K d⟩ : SpecialLinear.sl (Fin m) K)
      ⟨jnE1 K d, jnE1_mem_sl d⟩
      ⟨jnF1 K d, jnF1_mem_sl K d⟩ :=
  lemma2_isSl2Triple K d (jnH1_ne_zero_of_jnE1_ne_zero K d hE1)

end Lemma2

end Papers.arxiv_2510_21477
