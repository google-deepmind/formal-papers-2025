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

public import Papers.arxiv_2510_21477.EvenSl2Lemma2

/-!
# Explicit $\mathfrak{sl}_2$-Triple for the Even Square $E = e^2$ (Lemma 3 & Proposition 2)

Formalization of Lemma 3 and Proposition 2 in Section 3.2 of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2` (re-exporting
Lemma 2 from `EvenSl2Lemma2`).

## Main declarations

- `Papers.arxiv_2510_21477.jnH2D`, `Papers.arxiv_2510_21477.jnH2I`,
  `Papers.arxiv_2510_21477.jnH2`, `Papers.arxiv_2510_21477.jnF2Block`,
  `Papers.arxiv_2510_21477.jnF2`: semisimple and nilnegative partners $(H_2, F_2)$ for $E_2$.
- `Papers.arxiv_2510_21477.jnF2Block_recurrence`,
  `Papers.arxiv_2510_21477.lemma3_bracket_he`,
  `Papers.arxiv_2510_21477.lemma3_bracket_hf`,
  `Papers.arxiv_2510_21477.lemma3_bracket_ef`,
  `Papers.arxiv_2510_21477.lemma3_isSl2Triple`: Lemma 3.
- `Papers.arxiv_2510_21477.jnHD`, `Papers.arxiv_2510_21477.jnHI`,
  `Papers.arxiv_2510_21477.jnH`, `Papers.arxiv_2510_21477.jnF`,
  `Papers.arxiv_2510_21477.prop2_bracket_he`,
  `Papers.arxiv_2510_21477.prop2_bracket_hf`,
  `Papers.arxiv_2510_21477.prop2_bracket_ef`,
  `Papers.arxiv_2510_21477.prop2_superbracket_he`,
  `Papers.arxiv_2510_21477.prop2_superbracket_hf`,
  `Papers.arxiv_2510_21477.prop2_superbracket_ef`,
  `Papers.arxiv_2510_21477.jnH_ne_zero_of_jnE_ne_zero`,
  `Papers.arxiv_2510_21477.prop2_isSl2Triple`: Proposition 2.

## Source correspondence

- `main.tex` (Section 3.2, lines 654–796).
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

section Lemma3

variable (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)

/-- Diagonal entries of $H_2^D$ in Lemma 3: $D_{k_i}$ on block $i$,
$d'_q = k_{j_q} + 1$ on indices $r \le a < r + r_2$, and $0$ otherwise. -/
def jnH2DDiag (a : Fin n) : K :=
  if ha : a.1 < d.r then
    let ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
    (d.k ij.1 : K) - 1 - 2 * (ij.2.1 : K)
  else if ha2 : a.1 < d.r + d.r₂ then
    (d.k (d.rowBlock ⟨a.1 - d.r, by omega⟩) : K) + 1
  else 0

/-- Diagonal entries of $H_2^I$ in Lemma 3: $1$ on row-selected blocks (`∃ q, d.rowBlock q = j`)
and on indices $r \le a < r + r_2$, and $0$ otherwise. -/
def jnH2IDiag (a : Fin n) : K :=
  if ha : a.1 < d.r then
    if ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 then 1 else 0
  else if a.1 < d.r + d.r₂ then 1
  else 0

/-- Unfolding lemma for `jnH2DDiag`. -/
theorem jnH2DDiag_apply (a : Fin n) :
    jnH2DDiag K d a =
      if ha : a.1 < d.r then
        let ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
        (d.k ij.1 : K) - 1 - 2 * (ij.2.1 : K)
      else if ha2 : a.1 < d.r + d.r₂ then
        (d.k (d.rowBlock ⟨a.1 - d.r, by omega⟩) : K) + 1
      else 0 := by rfl

/-- Unfolding lemma for `jnH2IDiag`. -/
theorem jnH2IDiag_apply (a : Fin n) :
    jnH2IDiag K d a =
      if ha : a.1 < d.r then
        if ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 then 1 else 0
      else if a.1 < d.r + d.r₂ then 1
      else 0 := by rfl

/-- First summand $H_2^D$ of $H_2$ in Lemma 3. -/
def jnH2D : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (jnH2DDiag K d)

/-- Second summand $H_2^I$ of $H_2$ in Lemma 3. -/
def jnH2I : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (jnH2IDiag K d)

/-- Semisimple element $H_2 = H_2^D - H_2^I \in \mathfrak{sl}_n(K)$ of Lemma 3. -/
def jnH2 : Matrix (Fin n) (Fin n) K :=
  jnH2D K d - jnH2I K d

/-- Definitional difference form of `jnH2 K d`. -/
theorem jnH2_def : jnH2 K d = jnH2D K d - jnH2I K d := by rfl

/-- Entry formula for `jnH2D K d`. -/
@[simp]
theorem jnH2D_apply (a b : Fin n) :
    jnH2D K d a b = if a = b then jnH2DDiag K d a else 0 := by
  exact Matrix.diagonal_apply (jnH2DDiag K d) a b

/-- Entry formula for `jnH2I K d`. -/
@[simp]
theorem jnH2I_apply (a b : Fin n) :
    jnH2I K d a b = if a = b then jnH2IDiag K d a else 0 := by
  exact Matrix.diagonal_apply (jnH2IDiag K d) a b

/-- Entry formula for `jnH2 K d`. -/
@[simp]
theorem jnH2_apply (a b : Fin n) :
    jnH2 K d a b = if a = b then jnH2DDiag K d a - jnH2IDiag K d a else 0 := by
  simp only [jnH2, Matrix.sub_apply, jnH2D_apply, jnH2I_apply]
  split_ifs <;> simp

/-- Subdiagonal block $\bar{J}_j$ of $F_2$ in Lemma 3. -/
def jnF2Block (j : Fin d.t) : Matrix (Fin (d.k j)) (Fin (d.k j)) K :=
  Matrix.of fun r c ↦
    if r.1 = c.1 + 1 then
      if ∃ q : Fin d.r₂, d.rowBlock q = j then ((c.1 + 2 : ℕ) : K) * ((d.k j - 1 - c.1 : ℕ) : K)
      else ((c.1 + 1 : ℕ) : K) * ((d.k j - 1 - c.1 : ℕ) : K)
    else 0

/-- Entry formula for `jnF2Block K d j`. -/
@[simp]
theorem jnF2Block_apply (j : Fin d.t) (r c : Fin (d.k j)) :
    jnF2Block K d j r c =
      if r.1 = c.1 + 1 then
        if ∃ q : Fin d.r₂, d.rowBlock q = j then ((c.1 + 2 : ℕ) : K) * ((d.k j - 1 - c.1 : ℕ) : K)
        else ((c.1 + 1 : ℕ) : K) * ((d.k j - 1 - c.1 : ℕ) : K)
      else 0 := by rfl

/-- Inductive recurrence characterizing the subdiagonal entries $b_\beta^j$ of $\bar{J}_j$
in Lemma 3 (`main.tex` lines 707–718). -/
theorem jnF2Block_recurrence (j : Fin d.t) :
    (∀ h1 : 1 < d.k j,
      jnF2Block K d j ⟨d.k j - 1, by omega⟩ ⟨d.k j - 2, by omega⟩ =
        if ∃ q : Fin d.r₂, d.rowBlock q = j then (d.k j : K) else (d.k j : K) - 1) ∧
    (∀ (β : ℕ) (hβ : 2 ≤ β) (hβk : β < d.k j),
      jnF2Block K d j ⟨d.k j - β, by omega⟩ ⟨d.k j - β - 1, by omega⟩ -
          jnF2Block K d j ⟨d.k j + 1 - β, by omega⟩ ⟨d.k j - β, by omega⟩ =
        if ∃ q : Fin d.r₂, d.rowBlock q = j then
          diagSl2HBlock K (d.k j) ⟨β - 1, by omega⟩ ⟨β - 1, by omega⟩ + 1
        else
          -diagSl2HBlock K (d.k j) ⟨d.k j - β, by omega⟩ ⟨d.k j - β, by omega⟩) := by
  refine ⟨fun h1 ↦ ?_, fun β hβ hβk ↦ ?_⟩
  · have hcond1 : d.k j - 2 + 1 = d.k j - 1 := by omega
    simp only [jnF2Block_apply, hcond1, ↓reduceIte,
      show d.k j - 1 - (d.k j - 2) = 1 by omega, Nat.cast_one, mul_one]
    split_ifs
    · rw [show d.k j - 2 + 2 = d.k j by omega]
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
  · have hc1 : d.k j - β - 1 + 1 = d.k j - β := by omega
    have hc2 : d.k j - β + 1 = d.k j + 1 - β := by omega
    simp only [jnF2Block_apply, diagSl2HBlock_apply, hc1, hc2, ↓reduceIte]
    split_ifs
    · rw [show d.k j - β - 1 + 2 = d.k j + 1 - β by omega,
        show d.k j - 1 - (d.k j - β - 1) = β by omega,
        show d.k j - β + 2 = d.k j + 2 - β by omega,
        show d.k j - 1 - (d.k j - β) = β - 1 by omega,
        Nat.cast_sub (by omega : β ≤ d.k j + 1), Nat.cast_sub (by omega : β ≤ d.k j + 2),
        Nat.cast_sub (by omega : 1 ≤ β)]
      push_cast; ring
    · rw [show d.k j - 1 - (d.k j - β - 1) = β by omega,
        show d.k j - 1 - (d.k j - β) = β - 1 by omega,
        Nat.cast_sub (by omega : β ≤ d.k j),
        Nat.cast_sub (by omega : β ≤ d.k j + 1),
        Nat.cast_sub (by omega : 1 ≤ β)]
      push_cast; ring

/-- Nilnegative element $F_2 \in \mathfrak{sl}_n(K)$ of Lemma 3. -/
def jnF2 : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b ↦
    if ha : a.1 < d.r then
      if hb : b.1 < d.r then
        Matrix.blockDiagonal' (fun j ↦ jnF2Block K d j)
          (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
      else if hb2 : b.1 < d.r + d.r₂ then
        if ⟨a.1, ha⟩ = d.jRow ⟨b.1 - d.r, by omega⟩ then
          (d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) : K)
        else 0
      else 0
    else 0

/-- Entry formula for `jnF2 K d`. -/
theorem jnF2_apply (a b : Fin n) :
    jnF2 K d a b =
      if ha : a.1 < d.r then
        if hb : b.1 < d.r then
          Matrix.blockDiagonal' (fun j ↦ jnF2Block K d j)
            (d.sigmaEquiv.symm ⟨a.1, ha⟩) (d.sigmaEquiv.symm ⟨b.1, hb⟩)
        else if hb2 : b.1 < d.r + d.r₂ then
          if ⟨a.1, ha⟩ = d.jRow ⟨b.1 - d.r, by omega⟩ then
            (d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) : K)
          else 0
        else 0
      else 0 := by rfl

private lemma jnH2_eq_diagonal :
    jnH2 K d = Matrix.diagonal (fun a ↦ jnH2DDiag K d a - jnH2IDiag K d a) := by
  ext a b; simp [Matrix.diagonal_apply]

/-- Lemma 3 commutator identity $[H_2, E_2] = 2 E_2$. -/
theorem lemma3_bracket_he :
    jnH2 K d * jnE2 K d - jnE2 K d * jnH2 K d = (2 : K) • jnE2 K d := by
  ext a b
  rw [jnH2_eq_diagonal, diagonal_commutator_apply, Matrix.smul_apply, smul_eq_mul, jnE2_apply]
  by_cases hb : b.1 < d.r
  · simp only [hb, ↓reduceDIte]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
      by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
      · simp only [hblk, ↓reduceDIte, jordanBlockMatrix_apply]
        by_cases hstep : (cast (congrArg Fin (congrArg d.k hblk))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2).1 + 1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1
        · simp only [hstep, ↓reduceIte]
          rw [cast_fin_val' (congrArg d.k hblk)] at hstep
          simp only [jnH2DDiag_apply, jnH2IDiag_apply, ha, hb, ↓reduceDIte, hblk, ← hstep]
          push_cast; ring
        · simp [hstep]
      · simp [hblk]
    · simp only [ha, ↓reduceDIte]
      by_cases ha2 : a.1 < d.r + d.r₂
      · simp only [ha2, ↓reduceDIte]
        by_cases hrow : (⟨b.1, hb⟩ : Fin d.r) = d.jRow ⟨a.1 - d.r, by omega⟩
        · simp only [hrow, ↓reduceIte]
          have hsym : d.sigmaEquiv.symm ⟨b.1, hb⟩ =
              ⟨d.rowBlock ⟨a.1 - d.r, by omega⟩, ⟨0, d.hk_pos _⟩⟩ := by
            rw [hrow, JenkinsNakanoData.sigmaEquiv_symm_jRow]
          have hfst := congrArg Sigma.fst hsym
          have hsnd := congrArg (fun x : Σ j : Fin d.t, Fin (d.k j) ↦ x.2.1) hsym
          have his : ∃ q' : Fin d.r₂, d.rowBlock q' = d.rowBlock ⟨a.1 - d.r, by omega⟩ :=
            ⟨⟨a.1 - d.r, by omega⟩, rfl⟩
          simp only [jnH2DDiag_apply, jnH2IDiag_apply, ha, ha2, hb, ↓reduceDIte, hfst, hsnd,
            his, ↓reduceIte, Nat.cast_zero]
          ring
        · simp [hrow]
      · simp [ha2]
  · simp [hb]

/-- Lemma 3 commutator identity $[H_2, F_2] = -2 F_2$. -/
theorem lemma3_bracket_hf :
    jnH2 K d * jnF2 K d - jnF2 K d * jnH2 K d = -((2 : K) • jnF2 K d) := by
  ext a b
  rw [jnH2_eq_diagonal, diagonal_commutator_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, jnF2_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte]
    by_cases hb : b.1 < d.r
    · simp only [hb, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
      by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
      · simp only [hblk, ↓reduceDIte, jnF2Block_apply]
        by_cases hstep : (cast (congrArg Fin (congrArg d.k hblk))
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1 + 1
        · simp only [hstep, ↓reduceIte]
          rw [cast_fin_val' (congrArg d.k hblk)] at hstep
          simp only [jnH2DDiag_apply, jnH2IDiag_apply, ha, hb, ↓reduceDIte, hblk, hstep]
          push_cast; ring
        · simp [hstep]
      · simp [hblk]
    · simp only [hb, ↓reduceDIte]
      by_cases hb2 : b.1 < d.r + d.r₂
      · simp only [hb2, ↓reduceDIte]
        by_cases hrow : (⟨a.1, ha⟩ : Fin d.r) = d.jRow ⟨b.1 - d.r, by omega⟩
        · simp only [hrow, ↓reduceIte]
          have hsym : d.sigmaEquiv.symm ⟨a.1, ha⟩ =
              ⟨d.rowBlock ⟨b.1 - d.r, by omega⟩, ⟨0, d.hk_pos _⟩⟩ := by
            rw [hrow, JenkinsNakanoData.sigmaEquiv_symm_jRow]
          have hfst := congrArg Sigma.fst hsym
          have hsnd := congrArg (fun x : Σ j : Fin d.t, Fin (d.k j) ↦ x.2.1) hsym
          have his : ∃ q' : Fin d.r₂, d.rowBlock q' = d.rowBlock ⟨b.1 - d.r, by omega⟩ :=
            ⟨⟨b.1 - d.r, by omega⟩, rfl⟩
          simp only [jnH2DDiag_apply, jnH2IDiag_apply, ha, hb, hb2, ↓reduceDIte, hfst, hsnd,
            his, ↓reduceIte, Nat.cast_zero]
          ring
        · simp [hrow]
      · simp [hb2]
  · simp [ha]

private def jnE2R : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b ↦
    if hb : b.1 < d.r then
      if ha : a.1 < d.r then 0
      else if ha2 : a.1 < d.r + d.r₂ then
        if ⟨b.1, hb⟩ = d.jRow ⟨a.1 - d.r, by omega⟩ then 1 else 0
      else 0
    else 0

private def jnF2R : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b ↦
    if ha : a.1 < d.r then
      if hb : b.1 < d.r then 0
      else if hb2 : b.1 < d.r + d.r₂ then
        if ⟨a.1, ha⟩ = d.jRow ⟨b.1 - d.r, by omega⟩ then
          (d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) : K)
        else 0
      else 0
    else 0

private lemma jnE2_eq_add :
    jnE2 K d = embedBlock (N := n) d (fun j ↦ jordanBlockMatrix K (d.k j)) + jnE2R K d := by
  ext a b; rw [Matrix.add_apply, jnE2_apply]
  simp only [embedBlock, jnE2R, Matrix.of_apply]
  by_cases hb : b.1 < d.r <;> by_cases ha : a.1 < d.r <;> by_cases ha2 : a.1 < d.r + d.r₂ <;>
    simp [ha, hb, ha2]

private lemma jnF2_eq_add :
    jnF2 K d = embedBlock (N := n) d (fun j ↦ jnF2Block K d j) + jnF2R K d := by
  ext a b; rw [Matrix.add_apply, jnF2_apply]
  simp only [embedBlock, jnF2R, Matrix.of_apply]
  by_cases ha : a.1 < d.r <;> by_cases hb : b.1 < d.r <;> by_cases hb2 : b.1 < d.r + d.r₂ <;>
    simp [ha, hb, hb2]

private lemma jnF2Block_bracket_ef (j : Fin d.t) (r c : Fin (d.k j)) :
    (jordanBlockMatrix K (d.k j) * jnF2Block K d j -
        jnF2Block K d j * jordanBlockMatrix K (d.k j)) r c =
      if r = c then
        ((d.k j : K) - 1 - 2 * (r.1 : K)) - (if ∃ q, d.rowBlock q = j then 1 else 0) +
          (if (∃ q, d.rowBlock q = j) ∧ r.1 = 0 then (d.k j : K) else 0)
      else 0 := by
  have heq : jnF2Block K d j = subdiagMat (d.k j) (fun u ↦
      if ∃ q : Fin d.r₂, d.rowBlock q = j then ((u + 2 : ℕ) : K) * ((d.k j - 1 - u : ℕ) : K)
      else ((u + 1 : ℕ) : K) * ((d.k j - 1 - u : ℕ) : K)) := by
    ext u v; rfl
  rw [heq, jordan_subdiag_commutator]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]
    have hlt := r.isLt
    by_cases his : ∃ q, d.rowBlock q = j
    · have hA : (if r.1 + 1 < d.k j then
          (if ∃ q, d.rowBlock q = j then ((r.1 + 2 : ℕ) : K) * ((d.k j - 1 - r.1 : ℕ) : K)
            else ((r.1 + 1 : ℕ) : K) * ((d.k j - 1 - r.1 : ℕ) : K)) else 0) =
          ((r.1 : K) + 2) * ((d.k j : K) - 1 - (r.1 : K)) := by
        simp only [his, ↓reduceIte]
        by_cases h1 : r.1 + 1 < d.k j
        · simp only [h1, ↓reduceIte, Nat.cast_sub (by omega : r.1 ≤ d.k j - 1),
            Nat.cast_sub (by omega : 1 ≤ d.k j)]
          push_cast; ring
        · have hke : (d.k j : K) = (r.1 : K) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast (R := K)) (by omega : d.k j = r.1 + 1)
          simp only [h1, ↓reduceIte]; rw [hke]; ring
      have hB : (if 0 < r.1 then
          (if ∃ q, d.rowBlock q = j then
            ((r.1 - 1 + 2 : ℕ) : K) * ((d.k j - 1 - (r.1 - 1) : ℕ) : K)
          else ((r.1 - 1 + 1 : ℕ) : K) * ((d.k j - 1 - (r.1 - 1) : ℕ) : K)) else 0) =
          ((r.1 : K) + 1) * ((d.k j : K) - (r.1 : K)) -
            (if r.1 = 0 then (d.k j : K) else 0) := by
        simp only [his, ↓reduceIte]
        by_cases h0 : 0 < r.1
        · have h0' : r.1 ≠ 0 := by omega
          simp only [h0, h0', ↓reduceIte, show r.1 - 1 + 2 = r.1 + 1 by omega,
            show d.k j - 1 - (r.1 - 1) = d.k j - r.1 by omega,
            Nat.cast_sub (by omega : r.1 ≤ d.k j)]
          push_cast; ring
        · simp only [h0, ↓reduceIte]
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by omega) hne, show r.1 = 0 by omega]; simp
      rw [hA, hB]; simp only [his, true_and, ↓reduceIte]; ring
    · have hA : (if r.1 + 1 < d.k j then
          (if ∃ q, d.rowBlock q = j then ((r.1 + 2 : ℕ) : K) * ((d.k j - 1 - r.1 : ℕ) : K)
            else ((r.1 + 1 : ℕ) : K) * ((d.k j - 1 - r.1 : ℕ) : K)) else 0) =
          ((r.1 : K) + 1) * ((d.k j : K) - 1 - (r.1 : K)) := by
        simp only [his, ↓reduceIte]
        by_cases h1 : r.1 + 1 < d.k j
        · simp only [h1, ↓reduceIte, Nat.cast_sub (by omega : r.1 ≤ d.k j - 1),
            Nat.cast_sub (by omega : 1 ≤ d.k j)]
          push_cast; ring
        · have hke : (d.k j : K) = (r.1 : K) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast (R := K)) (by omega : d.k j = r.1 + 1)
          simp only [h1, ↓reduceIte]; rw [hke]; ring
      have hB : (if 0 < r.1 then
          (if ∃ q, d.rowBlock q = j then
            ((r.1 - 1 + 2 : ℕ) : K) * ((d.k j - 1 - (r.1 - 1) : ℕ) : K)
          else ((r.1 - 1 + 1 : ℕ) : K) * ((d.k j - 1 - (r.1 - 1) : ℕ) : K)) else 0) =
          (r.1 : K) * ((d.k j : K) - (r.1 : K)) := by
        simp only [his, ↓reduceIte]
        by_cases h0 : 0 < r.1
        · simp only [h0, ↓reduceIte, show r.1 - 1 + 1 = r.1 by omega,
            show d.k j - 1 - (r.1 - 1) = d.k j - r.1 by omega,
            Nat.cast_sub (by omega : r.1 ≤ d.k j)]
        · simp only [h0, ↓reduceIte]; rw [show r.1 = 0 by omega]; simp
      rw [hA, hB]; simp only [his, false_and, ↓reduceIte]; ring
  · simp [hrc]

/-- Lemma 3 commutator identity $[E_2, F_2] = H_2$. -/
theorem lemma3_bracket_ef :
    jnE2 K d * jnF2 K d - jnF2 K d * jnE2 K d = jnH2 K d := by
  let EJ := embedBlock (N := n) d (fun j ↦ jordanBlockMatrix K (d.k j))
  let FJ := embedBlock (N := n) d (fun j ↦ jnF2Block K d j)
  have h1 : FJ * jnE2R K d = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : c.1 < d.r <;> simp [FJ, embedBlock, jnE2R, hc]
  have h2 : jnF2R K d * EJ = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : c.1 < d.r <;> simp [EJ, embedBlock, jnF2R, hc]
  have h3 : EJ * jnF2R K d = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases ha : a.1 < d.r <;> by_cases hc : c.1 < d.r
    · by_cases hb : b.1 < d.r
      · simp [EJ, embedBlock, jnF2R, ha, hc, hb]
      · by_cases hb2 : b.1 < d.r + d.r₂
        · by_cases hrow : (⟨c.1, hc⟩ : Fin d.r) = d.jRow ⟨b.1 - d.r, by omega⟩
          · simp only [EJ, embedBlock, jnF2R, Matrix.of_apply, ha, hc, hb, hb2, ↓reduceDIte]
            rw [hrow]
            simp only [↓reduceIte, blockDiagonal'_apply_of_eq_fst,
              JenkinsNakanoData.sigmaEquiv_symm_jRow]
            split_ifs with hblk
            · simp only [jordanBlockMatrix_apply]
              rw [cast_fin_val' (congrArg d.k hblk)]
              rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_mul]
            · exact zero_mul _
          · simp [EJ, embedBlock, jnF2R, ha, hc, hb, hb2, hrow]
        · simp [EJ, embedBlock, jnF2R, ha, hc, hb, hb2]
    all_goals simp [EJ, embedBlock, jnF2R, ha, hc]
  have h4 : jnE2R K d * FJ = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 < d.r <;> by_cases hb : b.1 < d.r
    · by_cases ha : a.1 < d.r
      · simp [FJ, embedBlock, jnE2R, ha, hc, hb]
      · by_cases ha2 : a.1 < d.r + d.r₂
        · by_cases hrow : (⟨c.1, hc⟩ : Fin d.r) = d.jRow ⟨a.1 - d.r, by omega⟩
          · simp only [FJ, embedBlock, jnE2R, Matrix.of_apply, ha, ha2, hc, hb, ↓reduceDIte]
            rw [hrow]
            simp only [↓reduceIte, one_mul, blockDiagonal'_apply_of_eq_fst,
              JenkinsNakanoData.sigmaEquiv_symm_jRow]
            split_ifs with hblk
            · simp only [jnF2Block_apply]
              rw [cast_fin_val' (congrArg d.k hblk)]; dsimp only
              exact ite_eq_right_iff.mpr fun _ ↦ by omega
            · rfl
          · simp [FJ, embedBlock, jnE2R, ha, ha2, hc, hb, hrow]
        · simp [FJ, embedBlock, jnE2R, ha, ha2, hc, hb]
    all_goals simp [FJ, embedBlock, jnE2R, hc, hb]
  have hexp : jnE2 K d * jnF2 K d - jnF2 K d * jnE2 K d =
      (EJ * FJ - FJ * EJ) + jnE2R K d * jnF2R K d - jnF2R K d * jnE2R K d := by
    rw [jnE2_eq_add, jnF2_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4]
    abel
  have hRR : ∀ a b : Fin n, (jnE2R K d * jnF2R K d) a b =
      if ha : a.1 < d.r then 0
      else if ha2 : a.1 < d.r + d.r₂ then
        if a = b then (d.k (d.rowBlock ⟨a.1 - d.r, by omega⟩) : K) else 0
      else 0 := by
    intro a b; rw [Matrix.mul_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c _ ↦ by
        by_cases hcr : c.1 < d.r <;> simp [jnE2R, ha, hcr]
    · simp only [ha, ↓reduceDIte]
      by_cases ha2 : a.1 < d.r + d.r₂
      · simp only [ha2, ↓reduceDIte]
        let q : Fin d.r₂ := ⟨a.1 - d.r, by omega⟩
        let c₀ : Fin n := ⟨(d.jRow q).1, lt_of_lt_of_le (d.jRow q).isLt d.r_le_n⟩
        have hc₀_r : c₀.1 < d.r := (d.jRow q).isLt
        have hc₀_jr : (⟨c₀.1, hc₀_r⟩ : Fin d.r) = d.jRow q := Fin.ext rfl
        rw [Finset.sum_eq_single c₀]
        · simp only [jnE2R, jnF2R, Matrix.of_apply, hc₀_r, ha, ha2, ↓reduceDIte, hc₀_jr]
          dsimp only [q]
          simp only [↓reduceIte, one_mul]
          by_cases hab : a = b
          · subst hab; simp [ha, ha2]
          · simp only [hab, ↓reduceIte]
            by_cases hb : b.1 < d.r
            · simp [hb]
            · by_cases hb2 : b.1 < d.r + d.r₂
              · simp only [hb, hb2, ↓reduceDIte]
                by_cases hrow : d.jRow ⟨a.1 - d.r, by omega⟩ = d.jRow ⟨b.1 - d.r, by omega⟩
                · exfalso
                  have hval := congrArg Fin.val (d.jRow_injective hrow)
                  dsimp at hval; exact hab (Fin.ext (by omega))
                · simp [hrow]
              · simp [hb, hb2]
        · intro c _ hc
          by_cases hcr : c.1 < d.r
          · simp only [jnE2R, Matrix.of_apply, hcr, ha, ha2, ↓reduceDIte]
            by_cases hrow : (⟨c.1, hcr⟩ : Fin d.r) = d.jRow ⟨a.1 - d.r, by omega⟩
            · have hval : c.1 = c₀.1 := congrArg (Fin.val (n := d.r)) hrow
              exact absurd (Fin.ext hval) hc
            · simp [hrow]
          · simp [jnE2R, hcr]
        · exact fun h ↦ absurd (Finset.mem_univ c₀) h
      · simp only [ha2, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ by
          by_cases hcr : c.1 < d.r <;> simp [jnE2R, ha, ha2, hcr]
  have hRR' : ∀ a b : Fin n, (jnF2R K d * jnE2R K d) a b =
      if ha : a.1 < d.r then
        if a = b ∧ (∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1) ∧
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 = 0 then
          (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 : K)
        else 0
      else 0 := by
    intro a b; rw [Matrix.mul_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      set ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
      by_cases hcond : (∃ q : Fin d.r₂, d.rowBlock q = ij.1) ∧ ij.2.1 = 0
      · obtain ⟨⟨q, hq⟩, hz⟩ := hcond
        have ha_jr : (⟨a.1, ha⟩ : Fin d.r) = d.jRow q := by
          apply d.sigmaEquiv.symm.injective; rw [JenkinsNakanoData.sigmaEquiv_symm_jRow]
          rcases hsym_a : d.sigmaEquiv.symm ⟨a.1, ha⟩ with ⟨i, j⟩
          have hij : ij = ⟨i, j⟩ := hsym_a
          rw [hij] at hq hz; dsimp only at hq hz
          subst hq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hz))
        let c₀ : Fin n := ⟨d.r + q.1,
          lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩
        have hc₀_nr : ¬ c₀.1 < d.r := by simp [c₀]
        have hc₀_r2 : c₀.1 < d.r + d.r₂ := by simp [c₀]
        have hc₀_q : (⟨c₀.1 - d.r, by omega⟩ : Fin d.r₂) = q := Fin.ext (by simp [c₀])
        rw [Finset.sum_eq_single c₀]
        · simp only [jnF2R, jnE2R, Matrix.of_apply, ha, hc₀_nr, hc₀_r2, ↓reduceDIte, hc₀_q,
            ha_jr, ↓reduceIte]
          by_cases hab : a = b
          · subst hab
            have his : ∃ q' : Fin d.r₂, d.rowBlock q' = ij.1 := ⟨q, hq⟩
            simp [ha, ha_jr, his, hz, hq]
          · simp only [hab, false_and, ↓reduceIte]
            by_cases hb : b.1 < d.r
            · simp only [hb, ↓reduceDIte]
              by_cases hbr : (⟨b.1, hb⟩ : Fin d.r) = d.jRow q
              · have hval : a.1 = b.1 := congrArg (Fin.val (n := d.r)) (ha_jr.trans hbr.symm)
                exact absurd (Fin.ext hval) hab
              · simp [hbr]
            · simp [hb]
        · intro c _ hc
          by_cases hcr : c.1 < d.r
          · simp [jnF2R, ha, hcr]
          · by_cases hcr2 : c.1 < d.r + d.r₂
            · simp only [jnF2R, Matrix.of_apply, ha, hcr, hcr2, ↓reduceDIte]
              by_cases hrow : (⟨a.1, ha⟩ : Fin d.r) = d.jRow ⟨c.1 - d.r, by omega⟩
              · exfalso
                have hval := congrArg Fin.val (d.jRow_injective (ha_jr.symm.trans hrow))
                exact hc (Fin.ext (by dsimp [c₀]; dsimp at hval; omega))
              · simp [hrow]
            · simp [jnF2R, ha, hcr, hcr2]
        · exact fun h ↦ absurd (Finset.mem_univ c₀) h
      · have hzero : (if a = b ∧ (∃ q, d.rowBlock q = ij.1) ∧ ij.2.1 = 0 then
            (d.k ij.1 : K) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcond
        rw [hzero]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hcr : c.1 < d.r
        · simp [jnF2R, ha, hcr]
        · by_cases hcr2 : c.1 < d.r + d.r₂
          · by_cases hrow : (⟨a.1, ha⟩ : Fin d.r) = d.jRow ⟨c.1 - d.r, by omega⟩
            · exfalso
              have hsym : ij = ⟨d.rowBlock ⟨c.1 - d.r, by omega⟩, ⟨0, d.hk_pos _⟩⟩ := by
                change d.sigmaEquiv.symm ⟨a.1, ha⟩ = _
                rw [hrow, JenkinsNakanoData.sigmaEquiv_symm_jRow]
              have h1' : d.rowBlock ⟨c.1 - d.r, by omega⟩ = ij.1 := (congrArg Sigma.fst hsym).symm
              have h2' : ij.2.1 = 0 :=
                congrArg (fun x : Σ i : Fin d.t, Fin (d.k i) ↦ x.2.1) hsym
              exact hcond ⟨⟨⟨c.1 - d.r, by omega⟩, h1'⟩, h2'⟩
            · simp [jnF2R, ha, hcr, hcr2, hrow]
          · simp [jnF2R, ha, hcr, hcr2]
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [jnF2R, ha]
  rw [hexp, embedBlock_mul d d.r_le_n, embedBlock_mul d d.r_le_n, embedBlock_sub]
  ext a b
  rw [Matrix.sub_apply, Matrix.add_apply, hRR, hRR', jnH2_apply]
  simp only [embedBlock, Matrix.of_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte, add_zero]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, true_and, blockDiagonal'_apply_of_eq_fst, jnF2Block_bracket_ef,
        jnH2DDiag_apply, jnH2IDiag_apply, ha, ↓reduceDIte]
      have hcast : cast (congrArg Fin (congrArg d.k rfl)) (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 =
          (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 := rfl
      rw [hcast]; simp only [↓reduceIte]; ring
    · simp only [hab, false_and, ↓reduceIte, sub_zero]
      by_cases hb : b.1 < d.r
      · simp only [hb, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
        by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
        · simp only [hblk, ↓reduceDIte, jnF2Block_bracket_ef]
          refine ite_eq_right_iff.mpr fun hrc ↦ ?_
          have hsnd : (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 ≍ (d.sigmaEquiv.symm ⟨b.1, hb⟩).2 := by
            rw [← hrc]; exact (cast_heq _ _).symm
          have hxy : d.sigmaEquiv.symm ⟨a.1, ha⟩ = d.sigmaEquiv.symm ⟨b.1, hb⟩ :=
            Sigma.ext hblk hsnd
          have hfin := d.sigmaEquiv.symm.injective hxy
          have hval : a.1 = b.1 := congrArg (Fin.val (n := d.r)) hfin
          exact absurd (Fin.ext hval) hab
        · simp [hblk]
      · simp [hb]
  · simp only [ha, ↓reduceDIte, zero_add, sub_zero]
    by_cases ha2 : a.1 < d.r + d.r₂
    · simp only [ha2, ↓reduceDIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, jnH2DDiag_apply, jnH2IDiag_apply, ha, ha2, ↓reduceDIte]
        ring
      · simp [hab]
    · by_cases hab : a = b
      · subst hab; simp [jnH2DDiag_apply, jnH2IDiag_apply, ha, ha2]
      · simp [hab, ha2]

/-- `jnH2 K d` has zero trace. -/
theorem jnH2_trace : (jnH2 K d).trace = 0 := by
  rw [← lemma3_bracket_ef K d, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `jnH2 K d` lies in $\mathfrak{sl}_n(K)$. -/
theorem jnH2_mem_sl : jnH2 K d ∈ SpecialLinear.sl (Fin n) K :=
  (SpecialLinear.mem_sl_iff).mpr (jnH2_trace K d)

/-- `jnF2 K d` has zero trace. -/
theorem jnF2_trace : (jnF2 K d).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.diag_apply, jnF2_apply]
  by_cases ha : a.1 < d.r
  · simp only [ha, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst, jnF2Block_apply]
    have hcast : cast (congrArg Fin (congrArg d.k rfl)) (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 =
        (d.sigmaEquiv.symm ⟨a.1, ha⟩).2 := rfl
    rw [hcast]; simp
  · simp [ha]

/-- `jnF2 K d` lies in $\mathfrak{sl}_n(K)$. -/
theorem jnF2_mem_sl : jnF2 K d ∈ SpecialLinear.sl (Fin n) K :=
  (SpecialLinear.mem_sl_iff).mpr (jnF2_trace K d)

/-- Over a characteristic-zero commutative ring, `jnE2 K d ≠ 0` implies `jnH2 K d ≠ 0`. -/
theorem jnH2_ne_zero_of_jnE2_ne_zero [CharZero K] (hE2 : jnE2 K d ≠ 0) :
    jnH2 K d ≠ 0 := by
  intro hH2
  have hcond : (∃ i : Fin d.t, 2 ≤ d.k i) ∨ 0 < d.r₂ := by
    by_contra hnot; push Not at hnot; apply hE2; ext a b
    rw [jnE2_apply, Matrix.zero_apply]
    by_cases hb : b.1 < d.r
    · simp only [hb, ↓reduceDIte]
      by_cases ha : a.1 < d.r
      · simp only [ha, ↓reduceDIte, blockDiagonal'_apply_of_eq_fst]
        by_cases hblk : (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 = (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
        · simp only [hblk, ↓reduceDIte, jordanBlockMatrix_apply,
            cast_fin_val' (congrArg d.k hblk)]
          have := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt
          have := hnot.1 (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
          exact ite_eq_right_iff.mpr fun _ ↦ by omega
        · simp [hblk]
      · have ha2 : ¬ a.1 < d.r + d.r₂ := by omega
        simp [ha, ha2]
    · simp [hb]
  rcases hcond with ⟨i, hi⟩ | hr₂
  · let a_r : Fin d.r := d.sigmaEquiv ⟨i, ⟨d.k i - 1, by omega⟩⟩
    let a : Fin n := ⟨a_r.1, lt_of_lt_of_le a_r.isLt d.r_le_n⟩
    have hval := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M a a) hH2
    have har : a.1 < d.r := a_r.isLt
    have has : d.sigmaEquiv.symm ⟨a.1, har⟩ = ⟨i, ⟨d.k i - 1, by omega⟩⟩ :=
      d.sigmaEquiv.symm_apply_apply _
    have hfst := congrArg Sigma.fst has
    have hsnd := congrArg (fun x : Σ j : Fin d.t, Fin (d.k j) ↦ x.2.1) has
    simp only [jnH2_apply, ↓reduceIte, Matrix.zero_apply, jnH2DDiag_apply, jnH2IDiag_apply,
      har, ↓reduceDIte, hfst, hsnd] at hval
    rw [Nat.cast_sub (by omega : 1 ≤ d.k i)] at hval
    split_ifs at hval
    · have : d.k i = 0 := Nat.cast_eq_zero.mp (by linear_combination -hval)
      omega
    · have : d.k i = 1 := Nat.cast_injective (show (d.k i : K) = ((1 : ℕ) : K) by
        simp only [Nat.cast_one]; linear_combination -hval)
      omega
  · let a : Fin n := ⟨d.r, lt_of_lt_of_le (by omega) d.r_add_r₂_le_n⟩
    have hval := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M a a) hH2
    have har : ¬ a.1 < d.r := by simp [a]
    have ha2 : a.1 < d.r + d.r₂ := by simp [a, hr₂]
    simp only [jnH2_apply, ↓reduceIte, Matrix.zero_apply, jnH2DDiag_apply, jnH2IDiag_apply,
      har, ha2, ↓reduceDIte] at hval
    have hpos := d.hk_pos (d.rowBlock ⟨a.1 - d.r, by dsimp [a]; omega⟩)
    have : d.k (d.rowBlock ⟨a.1 - d.r, by dsimp [a]; omega⟩) = 0 :=
      Nat.cast_eq_zero.mp (by linear_combination hval)
    omega

/-- **Lemma 3** (`main.tex`, lines 654–721):
Whenever `jnH2 K d ≠ 0`, `(jnH2 K d, jnE2 K d, jnF2 K d)` forms an `IsSl2Triple` in
$\mathfrak{sl}_n(K)$. -/
theorem lemma3_isSl2Triple (hH2 : jnH2 K d ≠ 0) :
    IsSl2Triple
      (⟨jnH2 K d, jnH2_mem_sl K d⟩ : SpecialLinear.sl (Fin n) K)
      ⟨jnE2 K d, jnE2_mem_sl d⟩
      ⟨jnF2 K d, jnF2_mem_sl K d⟩ where
  h_ne_zero h := hH2 (congrArg Subtype.val h)
  lie_e_f := Subtype.ext (lemma3_bracket_ef K d)
  lie_h_e_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, lemma3_bracket_he, ← Nat.cast_smul_eq_nsmul K 2]; rfl
  lie_h_f_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, lemma3_bracket_hf, ← Nat.cast_smul_eq_nsmul K 2]; rfl

/-- Corollary of Lemma 3 over `[CharZero K]`: any nonzero `jnE2 K d` extends to the explicit
`IsSl2Triple` `(jnH2 K d, jnE2 K d, jnF2 K d)` in $\mathfrak{sl}_n(K)$. -/
theorem lemma3_isSl2Triple_of_ne_zero [CharZero K] (hE2 : jnE2 K d ≠ 0) :
    IsSl2Triple
      (⟨jnH2 K d, jnH2_mem_sl K d⟩ : SpecialLinear.sl (Fin n) K)
      ⟨jnE2 K d, jnE2_mem_sl d⟩
      ⟨jnF2 K d, jnF2_mem_sl K d⟩ :=
  lemma3_isSl2Triple K d (jnH2_ne_zero_of_jnE2_ne_zero K d hE2)

end Lemma3

section Proposition2

variable (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)

/-- First summand $H_D = \mathrm{diag}(H_1^D, H_2^D)$ of $H$ in Proposition 2 (equation (8)). -/
def jnHD : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks (jnH1D K d) 0 0 (jnH2D K d)

/-- Second summand $H_I = \mathrm{diag}(H_1^I, -H_2^I)$ of $H$ in Proposition 2 (equation (8)). -/
def jnHI : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks (jnH1I K d) 0 0 (-jnH2I K d)

/-- Even semisimple partner $H = \mathrm{diag}(H_1, H_2) \in \mathfrak{gl}(m|n)_{\bar{0}}$ of
Proposition 2 (equation (8)). -/
def jnH : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks (jnH1 K d) 0 0 (jnH2 K d)

/-- Even nilnegative partner $F = \mathrm{diag}(F_1, F_2) \in \mathfrak{gl}(m|n)_{\bar{0}}$ of
Proposition 2 (equation (8)). -/
def jnF : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  Matrix.fromBlocks (jnF1 K d) 0 0 (jnF2 K d)

/-- Block-matrix definition of `jnHD K d`. -/
theorem jnHD_def : jnHD K d = Matrix.fromBlocks (jnH1D K d) 0 0 (jnH2D K d) := by rfl

/-- Block-matrix definition of `jnHI K d`. -/
theorem jnHI_def : jnHI K d = Matrix.fromBlocks (jnH1I K d) 0 0 (-jnH2I K d) := by rfl

/-- Block-matrix definition of `jnH K d`. -/
theorem jnH_def : jnH K d = Matrix.fromBlocks (jnH1 K d) 0 0 (jnH2 K d) := by rfl

/-- Block-matrix definition of `jnF K d`. -/
theorem jnF_def : jnF K d = Matrix.fromBlocks (jnF1 K d) 0 0 (jnF2 K d) := by rfl

/-- Block-matrix form $E = \mathrm{diag}(E_1, E_2)$ recovered from `jnMatrix_mul_self`. -/
theorem jnE_eq_fromBlocks : jnE K d = Matrix.fromBlocks (jnE1 K d) 0 0 (jnE2 K d) := by
  have h1 : jnUpper K d * jnLower K d = jnE1 K d := by
    ext a b; rw [Matrix.mul_apply, jnE1_apply]
    by_cases ha : a.1 < d.r
    · let c₀ : Fin n := ⟨a.1, lt_of_lt_of_le ha d.r_le_n⟩
      rw [Finset.sum_eq_single c₀]
      · simp only [jnUpper_apply, c₀, ha, true_and, ↓reduceIte, one_mul, jnLower_apply, ↓reduceDIte]
      · intro c _ hc; simp [jnUpper_apply, show a.1 ≠ c.1 from fun h ↦ hc (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ c₀) h
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [jnUpper_apply, ha]
  have h2 : jnLower K d * jnUpper K d = jnE2 K d := by
    ext a b; rw [Matrix.mul_apply, jnE2_apply]
    by_cases hb : b.1 < d.r
    · let c₀ : Fin m := ⟨b.1, lt_of_lt_of_le hb d.r_le_m⟩
      rw [Finset.sum_eq_single c₀]
      · simp only [jnUpper_apply, c₀, hb, and_self, ↓reduceIte, mul_one, jnLower_apply, ↓reduceDIte]
        by_cases ha : a.1 < d.r
        · simp [ha]
        · by_cases ha2 : a.1 < d.r + d.r₂
          · simp [ha, ha2]
          · have hnot : ¬ (a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
                a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁)) := by omega
            simp [ha, ha2, hnot]
      · intro c _ hc; simp [jnUpper_apply, show c.1 ≠ b.1 from fun h ↦ hc (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ c₀) h
    · simp only [hb, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : ¬ (c.1 < d.r ∧ c.1 = b.1) := fun h ↦ hb (h.2 ▸ h.1)
      simp [jnUpper_apply, hnot]
  rw [← jnMatrix_mul_self, jnMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]

private lemma fromBlocks_sub_eq {α β R : Type*} [Sub R]
    (A₁ : Matrix α α R) (B₁ : Matrix α β R) (C₁ : Matrix β α R) (D₁ : Matrix β β R)
    (A₂ : Matrix α α R) (B₂ : Matrix α β R) (C₂ : Matrix β α R) (D₂ : Matrix β β R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

/-- Equation (8) decomposition $H = H_D + H_I$. -/
theorem jnH_eq_jnHD_add_jnHI : jnH K d = jnHD K d + jnHI K d := by
  ext (a | a) (b | b) <;> simp [jnH_def, jnHD_def, jnHI_def, jnH1_def, jnH2_def, sub_eq_add_neg]

/-- `jnH K d` is an even element of $\mathfrak{gl}(m|n)$. -/
theorem jnH_mem_even : jnH K d ∈ blockMatrixGrading K (Fin m) (Fin n) 0 := by
  rw [jnH_def, mem_blockMatrixGrading_fromBlocks_zero_iff]
  exact ⟨rfl, rfl⟩

/-- `jnF K d` is an even element of $\mathfrak{gl}(m|n)$. -/
theorem jnF_mem_even : jnF K d ∈ blockMatrixGrading K (Fin m) (Fin n) 0 := by
  rw [jnF_def, mem_blockMatrixGrading_fromBlocks_zero_iff]
  exact ⟨rfl, rfl⟩

/-- Proposition 2 commutator identity $[H, E] = 2 E$. -/
theorem prop2_bracket_he :
    jnH K d * jnE K d - jnE K d * jnH K d = (2 : K) • jnE K d := by
  rw [jnH_def, jnE_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    fromBlocks_sub_eq, Matrix.fromBlocks_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, smul_zero,
    lemma2_bracket_he, lemma3_bracket_he]

/-- Proposition 2 commutator identity $[H, F] = -2 F$. -/
theorem prop2_bracket_hf :
    jnH K d * jnF K d - jnF K d * jnH K d = -((2 : K) • jnF K d) := by
  rw [jnH_def, jnF_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    fromBlocks_sub_eq, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, smul_zero, neg_zero,
    lemma2_bracket_hf, lemma3_bracket_hf]

/-- Proposition 2 commutator identity $[E, F] = H$. -/
theorem prop2_bracket_ef :
    jnE K d * jnF K d - jnF K d * jnE K d = jnH K d := by
  rw [jnE_eq_fromBlocks, jnF_def, jnH_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    fromBlocks_sub_eq]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero,
    lemma2_bracket_ef, lemma3_bracket_ef]

/-- Lie superbracket version of $[H, E] = 2 E$ in $\mathfrak{gl}(m|n)$. -/
theorem prop2_superbracket_he :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnH K d) (jnE K d) =
      (2 : K) • jnE K d := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnH_mem_even K d) (jnE_mem_even d),
    supercommutator_zero_left, prop2_bracket_he]

/-- Lie superbracket version of $[H, F] = -2 F$ in $\mathfrak{gl}(m|n)$. -/
theorem prop2_superbracket_hf :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnH K d) (jnF K d) =
      -((2 : K) • jnF K d) := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnH_mem_even K d) (jnF_mem_even K d),
    supercommutator_zero_left, prop2_bracket_hf]

/-- Lie superbracket version of $[E, F] = H$ in $\mathfrak{gl}(m|n)$. -/
theorem prop2_superbracket_ef :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnE K d) (jnF K d) =
      jnH K d := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnE_mem_even d) (jnF_mem_even K d),
    supercommutator_zero_left, prop2_bracket_ef]

/-- Over a characteristic-zero commutative ring, `jnE K d ≠ 0` implies `jnH K d ≠ 0`. -/
theorem jnH_ne_zero_of_jnE_ne_zero [CharZero K] (hE : jnE K d ≠ 0) :
    jnH K d ≠ 0 := by
  intro hH
  have hH1 : jnH1 K d = 0 := by
    ext a b
    have := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inl a) (Sum.inl b)) hH
    simpa [jnH_def] using this
  have hH2 : jnH2 K d = 0 := by
    ext a b
    have := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inr a) (Sum.inr b)) hH
    simpa [jnH_def] using this
  have hE1 : jnE1 K d = 0 := by
    by_contra h; exact jnH1_ne_zero_of_jnE1_ne_zero K d h hH1
  have hE2 : jnE2 K d = 0 := by
    by_contra h; exact jnH2_ne_zero_of_jnE2_ne_zero K d h hH2
  exact hE (by rw [jnE_eq_fromBlocks, hE1, hE2, Matrix.fromBlocks_zero])

/-- **Proposition 2** (`main.tex`, lines 724–796):
Whenever `jnH K d ≠ 0`, `(jnH K d, jnE K d, jnF K d)` forms an `IsSl2Triple` in the even Lie
algebra `gradedAlgebraEvenLieAlgebra (blockMatrixGrading K (Fin m) (Fin n))`. -/
theorem prop2_isSl2Triple (hH : jnH K d ≠ 0) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
    IsSl2Triple
      (⟨jnH K d, jnH_mem_even K d⟩ : ↥(blockMatrixGrading K (Fin m) (Fin n) 0))
      ⟨jnE K d, jnE_mem_even d⟩
      ⟨jnF K d, jnF_mem_even K d⟩ := by
  let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
  refine
    { h_ne_zero := fun h ↦ hH (congrArg Subtype.val h)
      lie_e_f := Subtype.ext (prop2_superbracket_ef K d)
      lie_h_e_nsmul := Subtype.ext ?_
      lie_h_f_nsmul := Subtype.ext ?_ }
  · change (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnH K d) (jnE K d) =
      (2 : ℕ) • jnE K d
    rw [prop2_superbracket_he, ← Nat.cast_smul_eq_nsmul K 2]; rfl
  · change (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnH K d) (jnF K d) =
      -((2 : ℕ) • jnF K d)
    rw [prop2_superbracket_hf, ← Nat.cast_smul_eq_nsmul K 2]; rfl

/-- Corollary of Proposition 2 over `[CharZero K]`: any nonzero `jnE K d` extends to the explicit
`IsSl2Triple` `(jnH K d, jnE K d, jnF K d)` in the even Lie algebra of $\mathfrak{gl}(m|n)$. -/
theorem prop2_isSl2Triple_of_ne_zero [CharZero K] (hE : jnE K d ≠ 0) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
    IsSl2Triple
      (⟨jnH K d, jnH_mem_even K d⟩ : ↥(blockMatrixGrading K (Fin m) (Fin n) 0))
      ⟨jnE K d, jnE_mem_even d⟩
      ⟨jnF K d, jnF_mem_even K d⟩ :=
  prop2_isSl2Triple K d (jnH_ne_zero_of_jnE_ne_zero K d hE)

end Proposition2

end Papers.arxiv_2510_21477
