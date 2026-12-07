module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.HittingFormula

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Recovery-Complete Generator Matrices and Three-Strand Construction

Formalizes Definition 1, invariance under column repetition, shared linear-span
and finite-field primitive-element helpers, and Claim 2 (`G_3(x)`) from Section 4 (`Record-Low
Random-Access Expectation`) and Section 4.1 of Boruchovsky et al., "Making It to First: The Random
Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_12274.weightTwoColSet`,
  `Papers.arxiv_2501_12274.IsRecoveryComplete`: Definition 1 characterizing
  matrices whose weight-two edge columns span pairs on collisions and vertex basis vectors on
  simple cycles, together with preservation under identity-column repetition.
* `Papers.arxiv_2501_12274.single_pair_mem_span_of_det_ne_zero`,
  `Papers.arxiv_2501_12274.single_mem_span_of_matrix_det_ne_zero`,
  `Papers.arxiv_2501_12274.units_pow_ne_pow_of_zmod_ne`: shared span and finite-field
  primitive-unit helpers for weight-two column blocks.
* `Papers.arxiv_2501_12274.g3ColEquiv`,
  `Papers.arxiv_2501_12274.g3Matrix`,
  `Papers.arxiv_2501_12274.isRecoveryComplete_g3Matrix`: Claim 2 (`k = 3` sum-free exponent
  construction).
-/

public section

namespace Papers.arxiv_2501_12274

open Finset

/-! ### Definition 1: Recovery completeness and column-repetition invariance -/

/-- Set of column indices of `G` whose nonzero support is `{i, j}` (when `i ≠ j`). -/
def weightTwoColSet {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i j : Fin k) : Set (Fin n) :=
  {c | G i c ≠ 0 ∧ G j c ≠ 0 ∧ ∀ r, r ≠ i → r ≠ j → G r c = 0}

theorem weightTwoColSet_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i j : Fin k) :
    weightTwoColSet G i j =
      {c | G i c ≠ 0 ∧ G j c ≠ 0 ∧ ∀ r, r ≠ i → r ≠ j → G r c = 0} := by
  rfl

@[simp]
theorem mem_weightTwoColSet {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {i j : Fin k} {c : Fin n} :
    c ∈ weightTwoColSet G i j ↔
      G i c ≠ 0 ∧ G j c ≠ 0 ∧ ∀ r, r ≠ i → r ≠ j → G r c = 0 := by
  rfl

theorem weightTwoColSet_symm {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i j : Fin k) :
    weightTwoColSet G i j = weightTwoColSet G j i := by
  ext c
  simp only [mem_weightTwoColSet]
  tauto

/-- Definition 1: a `k × n` matrix `G` is recovery complete if it has full row
rank `k`, any two distinct columns on `{i, j}` span `e_i` and `e_j`, and any cycle of length
`3 ≤ m ≤ k` choosing one column per edge spans all cycle basis vectors. -/
structure IsRecoveryComplete {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop where
  rank_eq : G.rank = k
  pair_recovers : ∀ {i j : Fin k}, i ≠ j → ∀ {c₁ c₂ : Fin n}, c₁ ≠ c₂ →
    c₁ ∈ weightTwoColSet G i j → c₂ ∈ weightTwoColSet G i j →
    (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F {G.col c₁, G.col c₂} ∧
    (Pi.single j (1 : F) : Fin k → F) ∈ Submodule.span F {G.col c₁, G.col c₂}
  cycle_recovers : ∀ {m : ℕ}, 3 ≤ m → m ≤ k → ∀ (v : Fin m → Fin k), Function.Injective v →
    ∀ (c : Fin m → Fin n),
      (∀ t : Fin m, c t ∈ weightTwoColSet G (v t)
        (v ⟨(t.1 + 1) % m, Nat.mod_lt _ (Fin.pos t)⟩)) →
      ∀ t : Fin m,
        (Pi.single (v t) (1 : F) : Fin k → F) ∈
          Submodule.span F (Set.range fun s : Fin m ↦ G.col (c s))

theorem isRecoveryComplete_iff {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    IsRecoveryComplete G ↔
      G.rank = k ∧
      (∀ {i j : Fin k}, i ≠ j → ∀ {c₁ c₂ : Fin n}, c₁ ≠ c₂ →
        c₁ ∈ weightTwoColSet G i j → c₂ ∈ weightTwoColSet G i j →
        (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F {G.col c₁, G.col c₂} ∧
        (Pi.single j (1 : F) : Fin k → F) ∈ Submodule.span F {G.col c₁, G.col c₂}) ∧
      (∀ {m : ℕ}, 3 ≤ m → m ≤ k → ∀ (v : Fin m → Fin k), Function.Injective v →
        ∀ (c : Fin m → Fin n),
          (∀ t : Fin m, c t ∈ weightTwoColSet G (v t)
            (v ⟨(t.1 + 1) % m, Nat.mod_lt _ (Fin.pos t)⟩)) →
          ∀ t : Fin m,
            (Pi.single (v t) (1 : F) : Fin k → F) ∈
              Submodule.span F (Set.range fun s : Fin m ↦ G.col (c s))) :=
  ⟨fun h ↦ ⟨h.rank_eq, h.pair_recovers, h.cycle_recovers⟩, fun ⟨hr, hp, hc⟩ ↦ ⟨hr, hp, hc⟩⟩

private lemma rank_eq_of_col_subset {F : Type*} [Field F] {k n₁ n₂ : ℕ}
    {G : Matrix (Fin k) (Fin n₁) F} {G' : Matrix (Fin k) (Fin n₂) F}
    (hG : G.rank = k) (hsub : Set.range G.col ⊆ Set.range G'.col) : G'.rank = k := by
  have hspan : Submodule.span F (Set.range G.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hG, Module.finrank_fin_fun]
  have hspan' : Submodule.span F (Set.range G'.col) = ⊤ :=
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono hsub)
  rw [Matrix.rank_eq_finrank_span_cols, hspan', finrank_top, Module.finrank_fin_fun]

/-- Recovery completeness is preserved under any column embedding whose newly added columns have
weight at most `1`. -/
theorem isRecoveryComplete_of_colEmbed {F : Type*} [Field F] {k n₁ n₂ : ℕ}
    {G : Matrix (Fin k) (Fin n₁) F} {G' : Matrix (Fin k) (Fin n₂) F}
    (f : Fin n₁ ↪ Fin n₂) (hf_col : ∀ j : Fin n₁, G'.col (f j) = G.col j)
    (hwt : ∀ c : Fin n₂, c ∉ Set.range f →
      ∀ i j : Fin k, i ≠ j → G' i c = 0 ∨ G' j c = 0)
    (hrc : IsRecoveryComplete G) :
    IsRecoveryComplete G' := by
  have hpull : ∀ {i j : Fin k} {c : Fin n₂}, i ≠ j → c ∈ weightTwoColSet G' i j →
      ∃ c₀ : Fin n₁, f c₀ = c ∧ c₀ ∈ weightTwoColSet G i j := by
    intro i j c hij hc
    rw [mem_weightTwoColSet] at hc
    by_cases hmem : c ∈ Set.range f
    · obtain ⟨c₀, rfl⟩ := hmem
      refine ⟨c₀, rfl, ?_⟩
      rw [mem_weightTwoColSet]
      have hcol : ∀ r, G' r (f c₀) = G r c₀ := fun r ↦ by
        simpa [Matrix.col_apply] using congrFun (hf_col c₀) r
      simpa [hcol] using hc
    · exfalso
      rcases hwt c hmem i j hij with h0 | h0
      · exact hc.1 h0
      · exact hc.2.1 h0
  refine ⟨?_, ?_, ?_⟩
  · refine rank_eq_of_col_subset hrc.rank_eq ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, hf_col j⟩
  · intro i j hij c₁ c₂ hne hc₁ hc₂
    obtain ⟨a₁, rfl, ha₁⟩ := hpull hij hc₁
    obtain ⟨a₂, rfl, ha₂⟩ := hpull hij hc₂
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg f h)
    simpa [hf_col a₁, hf_col a₂] using hrc.pair_recovers hij ha_ne ha₁ ha₂
  · intro m hm hmk v hv c hc t
    have hnext_ne : ∀ s : Fin m, v s ≠ v ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩ := by
      intro s heq
      have hs := Fin.ext_iff.mp (hv heq)
      dsimp at hs
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt s.2) with htop | hlt
      · have : 0 = s.1 := by simpa [show s.1 + 1 = m by omega] using hs.symm
        omega
      · rw [Nat.mod_eq_of_lt hlt] at hs
        omega
    choose c₀ hc₀_eq hc₀_mem using fun s : Fin m ↦ hpull (hnext_ne s) (hc s)
    have hcol_eq : (fun s : Fin m ↦ G'.col (c s)) = fun s : Fin m ↦ G.col (c₀ s) := by
      funext s
      rw [← hc₀_eq s, hf_col (c₀ s)]
    rw [hcol_eq]
    exact hrc.cycle_recovers hm hmk v hv c₀ hc₀_mem t

/-- Appending copies of standard basis vectors `Pi.single (tgt j) 1` preserves
`IsRecoveryComplete`. -/
theorem isRecoveryComplete_append_single {F : Type*} [Field F] {k n m : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (tgt : Fin m → Fin k)
    (hrc : IsRecoveryComplete G) :
    IsRecoveryComplete
      (Matrix.of fun r (c : Fin (n + m)) ↦ match finSumFinEquiv.symm c with
        | Sum.inl j => G r j
        | Sum.inr j => if r = tgt j then 1 else 0) := by
  let G' : Matrix (Fin k) (Fin (n + m)) F :=
    Matrix.of fun r c ↦ match finSumFinEquiv.symm c with
      | Sum.inl j => G r j
      | Sum.inr j => if r = tgt j then 1 else 0
  let f : Fin n ↪ Fin (n + m) :=
    ⟨fun j ↦ finSumFinEquiv (Sum.inl j), fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩
  refine isRecoveryComplete_of_colEmbed (G := G) (G' := G') f
    (fun j ↦ ?_) (fun c hc i j hij ↦ ?_) hrc
  · ext r
    simp [G', f, Matrix.col_apply]
  · cases hsym : finSumFinEquiv.symm c with
    | inl a =>
      exfalso
      apply hc
      exact ⟨a, finSumFinEquiv.symm.injective (by simpa [f] using hsym.symm)⟩
    | inr b =>
      simp only [G', Matrix.of_apply, hsym]
      by_cases hi : i = tgt b
      · right
        have hj : j ≠ tgt b := fun hj ↦ hij (hi.trans hj.symm)
        simp [hj]
      · left
        simp [hi]

/-! ### Shared span and primitive-unit helpers for weight-two columns -/

/-- Two vectors supported on `{i, j}` with `i ≠ j` and nonzero `2 × 2` determinant span both
standard basis vectors `Pi.single i 1` and `Pi.single j 1`. -/
theorem single_pair_mem_span_of_det_ne_zero {F : Type*} [Field F] {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) {v₁ v₂ : Fin k → F}
    (hv₁ : ∀ r, r ≠ i → r ≠ j → v₁ r = 0)
    (hv₂ : ∀ r, r ≠ i → r ≠ j → v₂ r = 0)
    (hdet : v₁ i * v₂ j - v₂ i * v₁ j ≠ 0) :
    (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F {v₁, v₂} ∧
    (Pi.single j (1 : F) : Fin k → F) ∈ Submodule.span F {v₁, v₂} := by
  have hv₁_span : v₁ ∈ Submodule.span F {v₁, v₂} :=
    Submodule.subset_span (Set.mem_insert v₁ _)
  have hv₂_span : v₂ ∈ Submodule.span F {v₁, v₂} :=
    Submodule.subset_span (Set.mem_insert_of_mem v₁ rfl)
  let d : F := v₁ i * v₂ j - v₂ i * v₁ j
  have hi_eq : (Pi.single i (1 : F) : Fin k → F) =
      (d⁻¹ * v₂ j) • v₁ + (-(d⁻¹ * v₁ j)) • v₂ := by
    ext r
    by_cases hri : r = i
    · subst hri
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
      field_simp [hdet]
      ring
    · by_cases hrj : r = j
      · subst hrj
        simp only [Pi.single_eq_of_ne hij.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [Pi.single_eq_of_ne hri, hv₁ r hri hrj, hv₂ r hri hrj]
  have hj_eq : (Pi.single j (1 : F) : Fin k → F) =
      (-(d⁻¹ * v₂ i)) • v₁ + (d⁻¹ * v₁ i) • v₂ := by
    ext r
    by_cases hrj : r = j
    · subst hrj
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
      field_simp [hdet]
      ring
    · by_cases hri : r = i
      · subst hri
        simp only [Pi.single_eq_of_ne hij, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [Pi.single_eq_of_ne hrj, hv₁ r hri hrj, hv₂ r hri hrj]
  exact ⟨hi_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁_span)
      (Submodule.smul_mem _ _ hv₂_span),
    hj_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁_span)
      (Submodule.smul_mem _ _ hv₂_span)⟩

/-- If `m` vectors supported on `Set.range v` (with `v` injective) form an invertible `m × m`
minor, then every standard basis vector `Pi.single (v t) 1` lies in their span. -/
theorem single_mem_span_of_matrix_det_ne_zero {F : Type*} [Field F] {k m : ℕ}
    {v : Fin m → Fin k} (hv : Function.Injective v) {cols : Fin m → (Fin k → F)}
    (hsupp : ∀ s : Fin m, ∀ r : Fin k, r ∉ Set.range v → cols s r = 0)
    (hdet : (Matrix.of fun r s : Fin m ↦ cols s (v r)).det ≠ 0) (t : Fin m) :
    (Pi.single (v t) (1 : F) : Fin k → F) ∈ Submodule.span F (Set.range cols) := by
  let M : Matrix (Fin m) (Fin m) F := Matrix.of fun r s ↦ cols s (v r)
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hcol_repr : ∀ s : Fin m,
      cols s = ∑ r : Fin m, M r s • (Pi.single (v r) (1 : F) : Fin k → F) := by
    intro s
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ Set.range v
    · obtain ⟨r₀, rfl⟩ := hi
      rw [Finset.sum_eq_single r₀]
      · simp [M]
      · intro r _ hr
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hr (hv h.symm)), smul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ r₀))
    · rw [hsupp s i hi]
      symm
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hi ⟨r, h.symm⟩), smul_zero]
  have hlin : (Pi.single (v t) (1 : F) : Fin k → F) = ∑ s : Fin m, (M⁻¹ s t) • cols s := by
    calc
      (Pi.single (v t) (1 : F) : Fin k → F)
          = ∑ r : Fin m, (1 : Matrix (Fin m) (Fin m) F) r t •
              (Pi.single (v r) (1 : F) : Fin k → F) := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro r _ hr
              simp [Matrix.one_apply_ne hr]
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ t))
      _ = ∑ r : Fin m, (∑ s : Fin m, M r s * M⁻¹ s t) •
            (Pi.single (v r) (1 : F) : Fin k → F) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← Matrix.mul_apply, hmul]
      _ = ∑ r : Fin m, ∑ s : Fin m, (M⁻¹ s t * M r s) •
            (Pi.single (v r) (1 : F) : Fin k → F) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
      _ = ∑ s : Fin m, ∑ r : Fin m, (M⁻¹ s t) • (M r s •
            (Pi.single (v r) (1 : F) : Fin k → F)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun r _ ↦ (smul_smul _ _ _).symm
      _ = ∑ s : Fin m, (M⁻¹ s t) • cols s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.smul_sum, ← hcol_repr s]
  rw [hlin]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Distinct residues modulo `|F| - 1` yield distinct powers of a primitive unit `β : Fˣ`. -/
theorem units_pow_ne_pow_of_zmod_ne {F : Type*} [Field F] [Fintype F]
    {β : Fˣ} (hβ : orderOf β = Fintype.card F - 1) {a b : ℕ}
    (hne : (a : ZMod (Fintype.card F - 1)) ≠ (b : ZMod (Fintype.card F - 1))) :
    (β : F) ^ a ≠ (β : F) ^ b := by
  intro heq
  apply hne
  have hu : β ^ a = β ^ b := Units.ext (by simpa [Units.val_pow_eq_pow_val] using heq)
  rw [pow_eq_pow_iff_modEq, hβ] at hu
  exact (ZMod.natCast_eq_natCast_iff a b (Fintype.card F - 1)).mpr hu

/-! ### Claim 2: Three-strand recovery-complete construction `G_3(x)` -/

/-- Canonical column equivalence `Fin 3 ⊕ (Fin 3 × Fin x) ≃ Fin (3 + 3 * x)` for `g3Matrix`. -/
def g3ColEquiv (x : ℕ) : Fin 3 ⊕ (Fin 3 × Fin x) ≃ Fin (3 + 3 * x) :=
  ((Equiv.refl (Fin 3)).sumCongr finProdFinEquiv).trans finSumFinEquiv

theorem g3ColEquiv_def (x : ℕ) :
    g3ColEquiv x = ((Equiv.refl (Fin 3)).sumCongr finProdFinEquiv).trans finSumFinEquiv := by
  rfl

theorem g3ColEquiv_inj {x : ℕ} {a b : Fin 3 ⊕ (Fin 3 × Fin x)} :
    g3ColEquiv x a = g3ColEquiv x b ↔ a = b :=
  (g3ColEquiv x).injective.eq_iff

/-- Explicit `3 × (3 + 3 * x)` generator matrix `G_3(x)` from Section 4.1 (`main.tex:532`). -/
def g3Matrix {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) : Matrix (Fin 3) (Fin (3 + 3 * x)) F :=
  Matrix.of fun r c ↦ match (g3ColEquiv x).symm c with
    | Sum.inl j => if r = j then 1 else 0
    | Sum.inr (0, s) => if r = 0 then 1 else if r = 1 then β ^ exps 0 s else 0
    | Sum.inr (1, s) => if r = 0 then 1 else if r = 2 then β ^ exps 1 s else 0
    | Sum.inr (2, s) => if r = 1 then 1 else if r = 2 then β ^ exps 2 s else 0

theorem g3Matrix_def {F : Type*} [Field F] (β : F) {x : ℕ} (exps : Fin 3 → Fin x → ℕ) :
    g3Matrix β exps = Matrix.of fun r c ↦ match (g3ColEquiv x).symm c with
      | Sum.inl j => if r = j then 1 else 0
      | Sum.inr (0, s) => if r = 0 then 1 else if r = 1 then β ^ exps 0 s else 0
      | Sum.inr (1, s) => if r = 0 then 1 else if r = 2 then β ^ exps 1 s else 0
      | Sum.inr (2, s) => if r = 1 then 1 else if r = 2 then β ^ exps 2 s else 0 := by
  rfl

@[simp]
theorem g3Matrix_apply_inl {F : Type*} [Field F] (β : F) {x : ℕ} (exps : Fin 3 → Fin x → ℕ)
    (r j : Fin 3) :
    g3Matrix β exps r (g3ColEquiv x (Sum.inl j)) = if r = j then 1 else 0 := by
  simp [g3Matrix_def]

@[simp]
theorem g3Matrix_apply_inr_zero {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) (r : Fin 3) (s : Fin x) :
    g3Matrix β exps r (g3ColEquiv x (Sum.inr (0, s))) =
      if r = 0 then 1 else if r = 1 then β ^ exps 0 s else 0 := by
  simp [g3Matrix_def]

@[simp]
theorem g3Matrix_apply_inr_one {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) (r : Fin 3) (s : Fin x) :
    g3Matrix β exps r (g3ColEquiv x (Sum.inr (1, s))) =
      if r = 0 then 1 else if r = 2 then β ^ exps 1 s else 0 := by
  simp [g3Matrix_def]

@[simp]
theorem g3Matrix_apply_inr_two {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) (r : Fin 3) (s : Fin x) :
    g3Matrix β exps r (g3ColEquiv x (Sum.inr (2, s))) =
      if r = 1 then 1 else if r = 2 then β ^ exps 2 s else 0 := by
  simp [g3Matrix_def]

private lemma g3Matrix_col_inl {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) (j : Fin 3) :
    (g3Matrix β exps).col (g3ColEquiv x (Sum.inl j)) = Pi.single j 1 := by
  ext r
  simp [Matrix.col_apply, Pi.single_apply, eq_comm]

private lemma g3Matrix_mem_weightTwoColSet_elim {F : Type*} [Field F] (β : F) {x : ℕ}
    (exps : Fin 3 → Fin x → ℕ) {i j : Fin 3} (hij : i ≠ j) {c : Fin (3 + 3 * x)}
    (hc : c ∈ weightTwoColSet (g3Matrix β exps) i j) :
    ∃ (p : Fin 3) (s : Fin x), c = g3ColEquiv x (Sum.inr (p, s)) ∧
      ((p = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) ∨
       (p = 1 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) ∨
       (p = 2 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))) := by
  rw [mem_weightTwoColSet] at hc
  rcases hc with ⟨hci, hcj, _⟩
  obtain ⟨a, rfl⟩ := (g3ColEquiv x).surjective c
  cases a with
  | inl b =>
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases b <;> simp at hij hci hcj
  | inr ps =>
    rcases ps with ⟨p, s⟩
    refine ⟨p, s, rfl, ?_⟩
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all

/-- Claim 2: Over a finite field `F` of characteristic `2`, if `β : Fˣ` is a primitive element and
`exps` injects into a sum-free subset of `ZMod (Fintype.card F - 1)`, then `g3Matrix (β : F) exps`
is recovery complete. -/
theorem isRecoveryComplete_g3Matrix {F : Type*} [Field F] [Fintype F]
    (hchar : CharP F 2) (β : Fˣ) (hβ : orderOf β = Fintype.card F - 1)
    {x : ℕ} (exps : Fin 3 → Fin x → ℕ)
    (hexps_inj : Function.Injective fun p : Fin 3 × Fin x ↦
      (exps p.1 p.2 : ZMod (Fintype.card F - 1)))
    (hsumfree : ∀ r ∈ Set.range (fun p : Fin 3 × Fin x ↦
        (exps p.1 p.2 : ZMod (Fintype.card F - 1))),
      ∀ l ∈ Set.range (fun p : Fin 3 × Fin x ↦
        (exps p.1 p.2 : ZMod (Fintype.card F - 1))),
      ∀ s ∈ Set.range (fun p : Fin 3 × Fin x ↦
        (exps p.1 p.2 : ZMod (Fintype.card F - 1))),
      r ≠ l → r ≠ s → l ≠ s → s ≠ r + l) :
    IsRecoveryComplete (g3Matrix (β : F) exps) := by
  have : CharP F 2 := hchar
  refine ⟨?_, ?_, ?_⟩
  · have hspan : Submodule.span F (Set.range (g3Matrix (β : F) exps).col) = ⊤ := by
      refine eq_top_iff.mpr fun v _ ↦ ?_
      have hsingle : ∀ j : Fin 3,
          (Pi.single j (1 : F) : Fin 3 → F) ∈
            Submodule.span F (Set.range (g3Matrix (β : F) exps).col) := fun j ↦ by
        rw [← g3Matrix_col_inl (β : F) exps j]
        exact Submodule.subset_span ⟨_, rfl⟩
      have hv : v = ∑ j : Fin 3, v j • (Pi.single j (1 : F) : Fin 3 → F) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hsingle j)
    rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]
  · intro i j hij c₁ c₂ hne hc₁ hc₂
    obtain ⟨p₁, s₁, rfl, hp₁⟩ := g3Matrix_mem_weightTwoColSet_elim (β : F) exps hij hc₁
    obtain ⟨p₂, s₂, rfl, hp₂⟩ := g3Matrix_mem_weightTwoColSet_elim (β : F) exps hij hc₂
    have hp_eq : p₁ = p₂ := by
      rcases hp₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases hp₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        first
        | rfl
        | (exfalso
           rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
             rcases h2 with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
             simp at h21 h22)
    subst hp_eq
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (by simp [h])
    have hexp_ne : (exps p₁ s₁ : ZMod (Fintype.card F - 1)) ≠
        (exps p₁ s₂ : ZMod (Fintype.card F - 1)) :=
      fun h ↦ hs_ne (Prod.mk.inj (hexps_inj h)).2
    have hpow_ne : (β : F) ^ exps p₁ s₁ ≠ (β : F) ^ exps p₁ s₂ :=
      units_pow_ne_pow_of_zmod_ne hβ hexp_ne
    have hc₁' := hc₁
    have hc₂' := hc₂
    rw [mem_weightTwoColSet] at hc₁' hc₂'
    refine single_pair_mem_span_of_det_ne_zero hij
      (fun r hri hrj ↦ hc₁'.2.2 r hri hrj) (fun r hri hrj ↦ hc₂'.2.2 r hri hrj) ?_
    rcases hp₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      solve
      | simp [Matrix.col_apply, sub_eq_zero, hpow_ne]
      | simp [Matrix.col_apply, sub_eq_zero, hpow_ne.symm]
  · intro m hm hmk v hv c hc t
    obtain rfl : m = 3 := by omega
    let next : Fin 3 → Fin 3 := fun s ↦ ⟨(s.1 + 1) % 3, Nat.mod_lt _ (Fin.pos s)⟩
    have hnext_ne : ∀ s : Fin 3, v s ≠ v (next s) := by
      intro s heq
      have := hv heq
      fin_cases s <;> simp [next] at this
    choose p s hc_eq hp_supp using fun a : Fin 3 ↦
      g3Matrix_mem_weightTwoColSet_elim (β : F) exps (hnext_ne a) (hc a)
    have hp_inj : Function.Injective p := by
      intro a b hab
      have hsupp_a := hp_supp a
      have hsupp_b := hp_supp b
      rw [hab] at hsupp_a
      have hset : (v a = v b ∧ v (next a) = v (next b)) ∨
          (v a = v (next b) ∧ v (next a) = v b) := by
        rcases hsupp_a with ⟨hpa, ha⟩ | ⟨hpa, ha⟩ | ⟨hpa, ha⟩ <;>
          rcases hsupp_b with ⟨hpb, hb⟩ | ⟨hpb, hb⟩ | ⟨hpb, hb⟩ <;>
          first
          | (exfalso; simp [hpa] at hpb; done)
          | (rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
             rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
             first
             | exact Or.inl ⟨ha1.trans hb1.symm, ha2.trans hb2.symm⟩
             | exact Or.inr ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩)
      rcases hset with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv h1
      · exfalso
        have ha := hv h1
        have hb := hv h2
        fin_cases a <;> fin_cases b <;> simp [next] at ha hb
    have hp_surj : Function.Surjective p := Finite.injective_iff_surjective.mp hp_inj
    obtain ⟨t₀, ht₀⟩ := hp_surj 0
    obtain ⟨t₁, ht₁⟩ := hp_surj 1
    obtain ⟨t₂, ht₂⟩ := hp_surj 2
    let cols : Fin 3 → (Fin 3 → F) := fun j ↦ match j with
      | 0 => (g3Matrix (β : F) exps).col (c t₀)
      | 1 => (g3Matrix (β : F) exps).col (c t₁)
      | 2 => (g3Matrix (β : F) exps).col (c t₂)
    have hcols_sub :
        Set.range cols ⊆ Set.range fun a : Fin 3 ↦ (g3Matrix (β : F) exps).col (c a) := by
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> exact ⟨_, rfl⟩
    have hdet : (Matrix.of fun r j : Fin 3 ↦ cols j r).det ≠ 0 := by
      let e₀ := exps 0 (s t₀)
      let e₁ := exps 1 (s t₁)
      let e₂ := exps 2 (s t₂)
      have hc₀ : c t₀ = g3ColEquiv x (Sum.inr (0, s t₀)) := by rw [hc_eq t₀, ht₀]
      have hc₁ : c t₁ = g3ColEquiv x (Sum.inr (1, s t₁)) := by rw [hc_eq t₁, ht₁]
      have hc₂ : c t₂ = g3ColEquiv x (Sum.inr (2, s t₂)) := by rw [hc_eq t₂, ht₂]
      have hdet_eq : (Matrix.of fun r j : Fin 3 ↦ cols j r).det =
          (β : F) ^ e₁ + (β : F) ^ (e₀ + e₂) := by
        rw [Matrix.det_fin_three]
        simp only [cols, Matrix.of_apply, Matrix.col_apply, hc₀, hc₁, hc₂,
          g3Matrix_apply_inr_zero, g3Matrix_apply_inr_one, g3Matrix_apply_inr_two]
        have hneg : ∀ z : F, -z = z := CharTwo.neg_eq
        simp [e₀, e₁, e₂, pow_add, sub_eq_add_neg, hneg]
      rw [hdet_eq]
      have h01 : (e₀ : ZMod (Fintype.card F - 1)) ≠ (e₁ : ZMod (Fintype.card F - 1)) := by
        intro heq
        have h := @hexps_inj (0, s t₀) (1, s t₁) heq
        simp at h
      have h02 : (e₀ : ZMod (Fintype.card F - 1)) ≠ (e₂ : ZMod (Fintype.card F - 1)) := by
        intro heq
        have h := @hexps_inj (0, s t₀) (2, s t₂) heq
        simp at h
      have h12 : (e₁ : ZMod (Fintype.card F - 1)) ≠ (e₂ : ZMod (Fintype.card F - 1)) := by
        intro heq
        have h := @hexps_inj (1, s t₁) (2, s t₂) heq
        simp at h
      have hne_mod : (e₁ : ZMod (Fintype.card F - 1)) ≠
          ((e₀ + e₂ : ℕ) : ZMod (Fintype.card F - 1)) := by
        rw [Nat.cast_add]
        exact hsumfree _ ⟨(0, s t₀), rfl⟩ _ ⟨(2, s t₂), rfl⟩ _ ⟨(1, s t₁), rfl⟩
          h02 h01 h12.symm
      rw [ne_eq, CharTwo.add_eq_zero]
      exact units_pow_ne_pow_of_zmod_ne hβ hne_mod
    have hsingle : ∀ r : Fin 3,
        (Pi.single r (1 : F) : Fin 3 → F) ∈ Submodule.span F (Set.range cols) := fun r ↦ by
      simpa using single_mem_span_of_matrix_det_ne_zero (v := id) Function.injective_id
        (cols := cols) (fun _ _ hr₀ ↦ False.elim (hr₀ ⟨_, rfl⟩)) hdet r
    exact Submodule.span_mono hcols_sub (hsingle (v t))

end Papers.arxiv_2501_12274
