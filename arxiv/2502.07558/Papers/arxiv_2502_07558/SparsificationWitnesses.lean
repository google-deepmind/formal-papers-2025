module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07558.Sparsification
public import Papers.arxiv_2502_07558.SparsificationTheorem

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counterexamples and Witness Complex for Simplicial Sparsification (Section 3)

Counterexamples for the two discrepancies in Theorem 3.1 of `arXiv:2502.07558v2`
(`ex_article.tex`, line 267) together with a concrete non-vacuity witness on `fig2Complex`
(Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of Simplicial Complexes via
Local Densities of States*) under standard Lean axioms:

1. **Path complexes & statement counterexamples**: `pathComplex`, `mem_pathComplex_iff`,
   `counterexample_sparsify_without_eps_le_one` (necessity of `ε ≤ 1` on `P_5`), and
   `counterexample_sparsify_log_bound` (insufficiency of `q ≥ 9 C² m_k log(m_k / ε²)` for every
   `C > 0` on `P_n`).
2. **Non-vacuity witnesses on `fig2Complex`**: `fig2Complex_sparsification_witness` (`k = 1`,
   `m_1 = 7`, `m_2 = 2`, unit weights) and `fig2Complex_simplicial_sparsification_nonvacuous`
   (joint inhabitation of `simplicial_sparsification_intrinsic`).

## Main declarations

- `Papers.«arxiv-2502.07558».pathComplex`, `Papers.«arxiv-2502.07558».mem_pathComplex_iff`
- `Papers.«arxiv-2502.07558».counterexample_sparsify_without_eps_le_one`,
  `Papers.«arxiv-2502.07558».counterexample_sparsify_log_bound`
- `Papers.«arxiv-2502.07558».fig2Complex_sparsification_witness`,
  `Papers.«arxiv-2502.07558».fig2Complex_simplicial_sparsification_nonvacuous`

## Source correspondence

- `ex_article.tex`: Section 3 (`\label{sec:sparse}`), Theorem 3.1
  (`\label{thm:sparsify}`, line 267); Figure 2 (`\label{fig:orientation}`).

## Formalization notes

- In Theorem 3.1 (`ex_article.tex`, line 267), `ε ≤ 1` is omitted and the sample size is written
  `q ≥ 9 C² m_k log(m_k / ε²)` instead of `q ≥ 9 C² (m_k / ε²) log m_k`. Both discrepancies are
  witnessed by `counterexample_sparsify_without_eps_le_one` and
  `counterexample_sparsify_log_bound`; see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell instFiniteFaceSparsifiedComplex

private lemma rank_pos_of_ne_zero {n : Type*} [Fintype n] {L : Matrix n n ℝ}
    (hL : L ≠ 0) : 0 < L.rank := by
  classical
  rw [Nat.pos_iff_ne_zero]; intro hr0; apply hL; apply Matrix.toEuclideanLin.injective
  rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hr0

private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (u x : n → ℝ) :
    x ⬝ᵥ Matrix.vecMulVec u u *ᵥ x = (x ⬝ᵥ u) * (x ⬝ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 1. Path Complexes and Counterexamples for Theorem 3.1 Discrepancies -/

section Counterexamples

/-- The `n`-vertex path simplicial complex `P_n` on `Fin n`: vertices `{v}` and adjacent edges
`{i, i + 1}` for `i + 1 < n`. -/
def pathComplex (n : ℕ) : AbstractSimplicialComplex (Fin n) where
  faces := {σ : Finset (Fin n) |
    (∃ v : Fin n, σ = {v}) ∨
    (∃ (i : ℕ) (hi : i + 1 < n), σ = {⟨i, by omega⟩, ⟨i + 1, hi⟩})}
  isRelLowerSet_faces := by
    rintro σ (⟨v, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨Finset.singleton_nonempty v, fun τ hτ hne ↦
        Or.inl ⟨v, (Finset.subset_singleton_iff.mp hτ).resolve_left hne.ne_empty⟩⟩
    · refine ⟨Finset.insert_nonempty _ _, fun τ hτ hne ↦ ?_⟩
      by_cases h0 : (⟨i, by omega⟩ : Fin n) ∈ τ
      · by_cases h1 : (⟨i + 1, hi⟩ : Fin n) ∈ τ
        · exact Or.inr ⟨i, hi, Finset.Subset.antisymm hτ fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption⟩
        · exact Or.inl ⟨⟨i, by omega⟩, Finset.Subset.antisymm (fun x hx ↦ by
            have hx' := hτ hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
            exact hx'.resolve_right fun heq ↦ h1 (heq ▸ hx))
            (Finset.singleton_subset_iff.mpr h0)⟩
      · obtain ⟨x, hx⟩ := hne
        have hx1 : x = ⟨i + 1, hi⟩ := by
          have hx' := hτ hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          exact hx'.resolve_left fun heq ↦ h0 (heq ▸ hx)
        exact Or.inl ⟨⟨i + 1, hi⟩, Finset.Subset.antisymm (fun y hy ↦ by
            have hy' := hτ hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
            exact hy'.resolve_left fun heq ↦ h0 (heq ▸ hy))
          (Finset.singleton_subset_iff.mpr (hx1 ▸ hx))⟩
  singleton_mem v := Or.inl ⟨v, rfl⟩

/-- Membership characterization for `pathComplex n`. -/
@[simp, grind =]
theorem mem_pathComplex_iff (n : ℕ) (σ : Finset (Fin n)) :
    σ ∈ pathComplex n ↔
      (∃ v : Fin n, σ = {v}) ∨
      (∃ (i : ℕ) (hi : i + 1 < n), σ = {⟨i, by omega⟩, ⟨i + 1, hi⟩}) := by rfl

private def pathEdge (n : ℕ) (i : Fin (n - 1)) : (pathComplex n).RealizationCell 1 :=
  ⟨⟨{⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩},
    (mem_pathComplex_iff n _).mpr (Or.inr ⟨i.1, by omega, rfl⟩)⟩, by
    rw [Finset.card_pair]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩

private lemma pathEdge_injective (n : ℕ) : Function.Injective (pathEdge n) := fun i j h ↦ by
  have hval := congrArg (fun c ↦ c.1.1) h; dsimp only [pathEdge] at hval
  have h1 : (⟨i.1, by omega⟩ : Fin n) ∈
      ({⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩} : Finset (Fin n)) :=
    hval ▸ Finset.mem_insert_self _ _
  have h2 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈
      ({⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩} : Finset (Fin n)) :=
    hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
  exact Fin.ext (by omega)

private lemma pathEdge_surjective (n : ℕ) : Function.Surjective (pathEdge n) := fun c ↦ by
  rcases (mem_pathComplex_iff n c.1.1).mp c.1.2 with ⟨v, hv⟩ | ⟨i, hi, hc⟩
  · exfalso; have := c.2; rw [hv, Finset.card_singleton] at this; omega
  · exact ⟨⟨i, by omega⟩, AbstractSimplicialComplex.RealizationCell.ext hc.symm⟩

private lemma faceCount_pathComplex_zero (n : ℕ) : (pathComplex n).faceCount 0 = n := by
  rw [← card_realizationCell_eq_faceCount]
  have e : (pathComplex n).RealizationCell 0 ≃ Fin n :=
    { toFun := fun c ↦ c.vertexEmbedding 0
      invFun := fun v ↦ AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) v
      left_inv := fun c ↦ c.eq_vertex.symm
      right_inv := fun v ↦ AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex v 0 }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma faceCount_pathComplex_one (n : ℕ) : (pathComplex n).faceCount 1 = n - 1 := by
  rw [← card_realizationCell_eq_faceCount,
    ← Fintype.card_congr
      (Equiv.ofBijective (pathEdge n) ⟨pathEdge_injective n, pathEdge_surjective n⟩),
    Fintype.card_fin]

private lemma pathEdge_boundary (n : ℕ) (v : Fin n) (i : Fin (n - 1)) :
    boundaryMatrix (pathComplex n) 0
      (AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) v) (pathEdge n i) =
      (if v.1 = i.1 + 1 then (1 : ℝ) else 0) - (if v.1 = i.1 then 1 else 0) := by
  let e := pathEdge n i
  have hv01 : e.vertexEmbedding 0 = ⟨i.1, by omega⟩ ∧
      e.vertexEmbedding 1 = ⟨i.1 + 1, by omega⟩ := by
    have hm0 :
        e.vertexEmbedding 0 ∈ ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin n)) :=
      e.vertexEmbedding_mem 0
    have hm1 :
        e.vertexEmbedding 1 ∈ ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin n)) :=
      e.vertexEmbedding_mem 1
    have hlt : (e.vertexEmbedding 0 : ℕ) < e.vertexEmbedding 1 :=
      e.strictMono_vertexEmbedding (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1 ⊢
    omega
  have hf0 : e.face 0 =
      AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) ⟨i.1 + 1, by omega⟩ := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hv01.1,
      AbstractSimplicialComplex.RealizationCell.vertex_val]
    have hne : (⟨i.1, by omega⟩ : Fin n) ∉ ({⟨i.1 + 1, by omega⟩} : Finset (Fin n)) := by
      simp [Fin.ext_iff]
    exact Finset.erase_insert hne
  have hf1 : e.face 1 =
      AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) ⟨i.1, by omega⟩ := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hv01.2,
      AbstractSimplicialComplex.RealizationCell.vertex_val]
    have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ∉ ({⟨i.1, by omega⟩} : Finset (Fin n)) := by
      simp [Fin.ext_iff]
    dsimp only [e, pathEdge]
    rw [Finset.pair_comm]
    exact Finset.erase_insert hne
  have hveq : ∀ a b : Fin n,
      AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) a =
        AbstractSimplicialComplex.RealizationCell.vertex (pathComplex n) b ↔ a.1 = b.1 :=
    fun a b ↦ ⟨fun h ↦ by
      simpa only [AbstractSimplicialComplex.RealizationCell.vertex_val,
        Finset.singleton_inj, Fin.ext_iff] using congrArg (fun c ↦ c.1.1) h,
      fun h ↦ by rw [Fin.ext h]⟩
  change boundaryMatrix (pathComplex n) 0 _ e = _
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Fin.sum_univ_two, hf0, hf1]
  simp only [hveq, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, eq_comm]; ring

private lemma pathComplex_gerSamplingProb {n : ℕ} (_hn : 2 ≤ n)
    (e : (pathComplex n).RealizationCell 1) :
    gerSamplingProb (pathComplex n) (pathComplex n).unitSimplicialWeight 0 e =
      1 / ((n - 1 : ℕ) : ℝ) := by
  let K := pathComplex n
  let w := K.unitSimplicialWeight
  have hB_inj : Function.Injective (boundaryMatrix K 0).toLin' := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hmul : ∀ v : Fin n,
        ∑ i : Fin (n - 1),
          ((if v.1 = i.1 + 1 then (1 : ℝ) else 0) - (if v.1 = i.1 then 1 else 0)) *
            x (pathEdge n i) = 0 := fun v ↦ by
      have hv := congrFun hx (AbstractSimplicialComplex.RealizationCell.vertex K v)
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hv
      let pe := Equiv.ofBijective (pathEdge n) ⟨pathEdge_injective n, pathEdge_surjective n⟩
      exact (Fintype.sum_equiv pe _ _ fun i ↦ by rw [← pathEdge_boundary]; rfl).trans hv
    have hxi : ∀ k : ℕ, ∀ hk : k < n - 1, x (pathEdge n ⟨k, hk⟩) = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro hk; have h0 := hmul ⟨0, by omega⟩
        rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin (n - 1))] at h0
        · dsimp only at h0
          norm_num at h0
          exact h0
        · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0, Ne.symm hi0]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      | succ m ih =>
        intro hk; have hm := hmul ⟨m + 1, by omega⟩
        have hsub : ∀ i : Fin (n - 1),
            ((if m + 1 = i.1 + 1 then (1 : ℝ) else 0) - (if m + 1 = i.1 then 1 else 0)) *
              x (pathEdge n i) =
            (if i = ⟨m, by omega⟩ then x (pathEdge n i) else 0) -
            (if i = ⟨m + 1, hk⟩ then x (pathEdge n i) else 0) := fun i ↦ by
          have h1 : (m + 1 = i.1 + 1) ↔ (i = ⟨m, by omega⟩) := by simp [Fin.ext_iff]; omega
          have h2 : (m + 1 = i.1) ↔ (i = ⟨m + 1, hk⟩) := by simp [Fin.ext_iff]; omega
          simp only [h1, h2]; split_ifs <;> ring
        dsimp only at hm; simp_rw [hsub] at hm; rw [Finset.sum_sub_distrib] at hm
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
        linarith [ih (by omega)]
    funext c; obtain ⟨i, rfl⟩ := pathEdge_surjective n c; exact hxi i.1 i.2
  have hrank : (weightedUpLaplacian K w 0).rank = n - 1 := by
    rw [weightedUpLaplacian_def, weightedBoundaryMatrix_unitSimplicialWeight,
      Matrix.rank_self_mul_transpose]
    change Module.finrank ℝ (LinearMap.range (boundaryMatrix K 0).toLin') = n - 1
    rw [LinearMap.finrank_range_of_inj hB_inj, Module.finrank_pi,
      card_realizationCell_eq_faceCount, faceCount_pathComplex_one]
  have hsum : ∑ c : K.RealizationCell 1, weightedGER K w 0 c = ((n - 1 : ℕ) : ℝ) := by
    rw [sum_weightedGER_eq_rank, hrank]
  have hger_one : ∀ c : K.RealizationCell 1, weightedGER K w 0 c = 1 := fun c ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun d _ ↦ weightedGER_le_one K w 0 d)
      ⟨c, Finset.mem_univ c, lt_of_le_of_ne (weightedGER_le_one K w 0 c) hne⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_realizationCell_eq_faceCount, faceCount_pathComplex_one] at hlt; linarith
  rw [gerSamplingProb_def, hger_one e, hsum]

private lemma pathComplex_quadForm_step {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    let K := pathComplex n
    let w := K.unitSimplicialWeight
    let x : K.RealizationCell 0 → ℝ := fun u ↦ if (u.vertexEmbedding 0).1 ≤ i.1 then 1 else 0
    x ⬝ᵥ weightedUpLaplacian K w 0 *ᵥ x = 1 ∧
      ∀ {q : ℕ}, 0 < q → ∀ (T : Fin q → K.RealizationCell 1),
        x ⬝ᵥ sampledUpLaplacian K w 0 (gerSamplingProb K w 0) q T *ᵥ x =
          ((Finset.univ.filter fun j : Fin q ↦ T j = pathEdge n i).card : ℝ) *
            ((n - 1 : ℕ) : ℝ) / (q : ℝ) := by
  intro K w x
  have hBtx : ∀ e : K.RealizationCell 1,
      ((boundaryMatrix K 0)ᵀ *ᵥ x) e = if e = pathEdge n i then -1 else 0 := fun e ↦ by
    obtain ⟨j, rfl⟩ := pathEdge_surjective n e
    have hsum : ((boundaryMatrix K 0)ᵀ *ᵥ x) (pathEdge n j) =
        ∑ v : Fin n,
          ((if v.1 = j.1 + 1 then (1 : ℝ) else 0) - (if v.1 = j.1 then 1 else 0)) *
            (if v.1 ≤ i.1 then 1 else 0) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      let ev : Fin n ≃ K.RealizationCell 0 :=
        { toFun := fun v ↦ AbstractSimplicialComplex.RealizationCell.vertex K v
          invFun := fun u ↦ u.vertexEmbedding 0
          left_inv := fun v ↦ AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex v 0
          right_inv := fun u ↦ u.eq_vertex.symm }
      rw [← Fintype.sum_equiv ev _ _ fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp only [ev, Equiv.coe_fn_mk, x,
          AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]
        rw [pathEdge_boundary]
    rw [hsum]
    have hterm : ∀ v : Fin n,
        ((if v.1 = j.1 + 1 then (1 : ℝ) else 0) - (if v.1 = j.1 then 1 else 0)) *
          (if v.1 ≤ i.1 then (1 : ℝ) else 0) =
        (if v = ⟨j.1 + 1, by omega⟩ then (if v.1 ≤ i.1 then 1 else 0) else 0) -
        (if v = ⟨j.1, by omega⟩ then (if v.1 ≤ i.1 then 1 else 0) else 0) := fun v ↦ by
      have h1 : (v.1 = j.1 + 1) ↔ (v = ⟨j.1 + 1, by omega⟩) := by simp [Fin.ext_iff]
      have h2 : (v.1 = j.1) ↔ (v = ⟨j.1, by omega⟩) := by simp [Fin.ext_iff]
      simp only [h1, h2]; split_ifs <;> ring
    simp_rw [hterm]; rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [(pathEdge_injective n).eq_iff, Fin.ext_iff]
    split_ifs <;> first | (norm_num; done) | omega
  constructor
  · rw [weightedUpLaplacian_def, weightedBoundaryMatrix_unitSimplicialWeight,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, hBtx]
    rw [Finset.sum_eq_single (pathEdge n i)]
    · simp
    · intro e _ he; simp [he]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro q hq T
    rw [sampledUpLaplacian_eq_sum_draws, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ j : Fin q,
        x ⬝ᵥ ((w 1 (T j) / ((q : ℝ) * gerSamplingProb K w 0 (T j))) •
          Matrix.vecMulVec (((weightDiagMatrix K w 0)⁻¹ * boundaryMatrix K 0)ᵀ (T j))
            (((weightDiagMatrix K w 0)⁻¹ * boundaryMatrix K 0)ᵀ (T j))) *ᵥ x =
        if T j = pathEdge n i then ((n - 1 : ℕ) : ℝ) / (q : ℝ) else 0 := fun j ↦ by
      rw [weightDiagMatrix_unitSimplicialWeight, inv_one, Matrix.one_mul, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec,
        show x ⬝ᵥ (boundaryMatrix K 0)ᵀ (T j) = ((boundaryMatrix K 0)ᵀ *ᵥ x) (T j) by
          rw [dotProduct_comm]; rfl,
        hBtx (T j), pathComplex_gerSamplingProb hn (T j), show w 1 (T j) = 1 from rfl]
      split_ifs
      · have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
        field_simp [hn1, hqne]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_div_assoc]

/-- **Counterexample 1 (necessity of `ε ≤ 1` in Theorem 3.1)**: on the 5-vertex path
complex `P_5` (`m_0 = 5`, unit weights, `k = 0`) with `ε = √5 > 1 / √5` and `q = 1`, the paper's
bound `9 C² m_0 log(m_0 / ε²) = 0 ≤ 1` holds for every `C : ℝ`, yet NO 1-edge sample `T` yields
an `ε`-spectral sparsifier (hence success probability is `0 < 1 / 2`). -/
theorem counterexample_sparsify_without_eps_le_one :
    let K := pathComplex 5
    let w := K.unitSimplicialWeight
    let ε := Real.sqrt 5
    K.IsPositiveSimplicialWeight w ∧
      K.faceCount 0 = 5 ∧
      0 < 1 / Real.sqrt (K.faceCount 0 : ℝ) ∧
      1 / Real.sqrt (K.faceCount 0 : ℝ) < ε ∧
      (∀ C : ℝ, 9 * C ^ 2 * (K.faceCount 0 : ℝ) *
        Real.log ((K.faceCount 0 : ℝ) / ε ^ 2) ≤ (1 : ℕ)) ∧
      ∀ T : Fin 1 → K.RealizationCell 1,
        ¬ IsSpectrallyClose ε
            (sampledUpLaplacian K w 0 (gerSamplingProb K w 0) 1 T)
            (weightedUpLaplacian K w 0) := by
  intro K w ε
  have hm0 : K.faceCount 0 = 5 := faceCount_pathComplex_zero 5
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨K.isPositiveSimplicialWeight_unitSimplicialWeight,
    hm0, by rw [hm0]; positivity,
    by rw [hm0]; exact ((div_lt_one hsqrt5_pos).mpr hsqrt5_gt1).trans hsqrt5_gt1,
    fun C ↦ by rw [hm0, show ε ^ 2 = 5 from Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num,
    fun T hclose ↦ ?_⟩
  obtain ⟨i, hi⟩ := pathEdge_surjective 5 (T 0)
  obtain ⟨hL, hS⟩ := pathComplex_quadForm_step (n := 5) (by norm_num) i
  have hhi := (quadForm_bounds_of_isSpectrallyClose hclose
    (fun u ↦ if (u.vertexEmbedding 0).1 ≤ i.1 then 1 else 0)).2
  rw [hL, mul_one, hS (by norm_num) T] at hhi
  have hcard : (Finset.univ.filter fun j : Fin 1 ↦ T j = pathEdge 5 i).card = 1 := by
    have heq : (Finset.univ.filter fun j : Fin 1 ↦ T j = pathEdge 5 i) = Finset.univ := by
      ext j; rw [Finset.mem_filter, Fin.eq_zero j]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hi.symm⟩⟩
    rw [heq, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hhi; norm_num at hhi
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma set_count_eq_biUnion {α : Type*} [DecidableEq α] (a₀ : α) (q c : ℕ) :
    {ω : Fin q → α | (Finset.univ.filter fun j : Fin q ↦ ω j = a₀).card = c} =
      ⋃ A ∈ (Finset.univ : Finset (Fin q)).powersetCard c,
        Set.univ.pi fun j : Fin q ↦ if j ∈ A then ({a₀} : Set α) else ({a₀}ᶜ : Set α) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Set.mem_univ_pi]
  refine ⟨fun hc ↦ ⟨Finset.univ.filter fun j ↦ ω j = a₀, hc, fun j ↦ by
    by_cases hj : ω j = a₀ <;> simp [hj]⟩, fun ⟨A, hAcard, hA⟩ ↦ ?_⟩
  rw [← hAcard]; congr 1; ext j
  have hj := hA j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hmem : j ∈ A
  · simp only [hmem, ↓reduceIte, Set.mem_singleton_iff] at hj; exact ⟨fun _ ↦ hmem, fun _ ↦ hj⟩
  · simp only [hmem, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hj
    exact ⟨fun h ↦ absurd h hj, fun h ↦ absurd h hmem⟩

private lemma binomial_mass_pi {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ0 : Measure α} [IsProbabilityMeasure μ0] (a₀ : α) (q c : ℕ) :
    (Measure.pi fun _ : Fin q ↦ μ0).real
        {ω : Fin q → α | (Finset.univ.filter fun j : Fin q ↦ ω j = a₀).card = c} =
      (q.choose c : ℝ) * (μ0.real {a₀}) ^ c * (1 - μ0.real {a₀}) ^ (q - c) := by
  let P : Measure (Fin q → α) := Measure.pi fun _ : Fin q ↦ μ0
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let F : Finset (Fin q) → Set (Fin q → α) :=
    fun A ↦ Set.univ.pi fun j : Fin q ↦ if j ∈ A then ({a₀} : Set α) else ({a₀}ᶜ : Set α)
  have hF_meas : ∀ A : Finset (Fin q), MeasurableSet (F A) := fun A ↦
    MeasurableSet.univ_pi fun j ↦ by
      split_ifs
      · exact measurableSet_singleton a₀
      · exact (measurableSet_singleton a₀).compl
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin q)).powersetCard c) : Set (Finset (Fin q))) F :=
    fun A _ B _ hAB ↦ Set.disjoint_left.mpr fun ω hA hB ↦ hAB (by
      ext j; have hAj := hA j (Set.mem_univ j); have hBj := hB j (Set.mem_univ j)
      by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B
      · exact iff_of_true hjA hjB
      · simp only [hjA, ↓reduceIte, Set.mem_singleton_iff] at hAj
        simp only [hjB, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hBj
        exact ⟨fun _ ↦ False.elim (hBj hAj), fun h ↦ absurd h hjB⟩
      · simp only [hjA, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hAj
        simp only [hjB, ↓reduceIte, Set.mem_singleton_iff] at hBj
        exact ⟨fun h ↦ absurd h hjA, fun _ ↦ False.elim (hAj hBj)⟩
      · exact iff_of_false hjA hjB)
  have hreal_F : ∀ A ∈ (Finset.univ : Finset (Fin q)).powersetCard c,
      P.real (F A) = (μ0.real {a₀}) ^ c * (1 - μ0.real {a₀}) ^ (q - c) := fun A hA ↦ by
    have hAcard : A.card = c := (Finset.mem_powersetCard.mp hA).2
    have hcompl : (μ0 ({a₀}ᶜ : Set α)).toReal = 1 - μ0.real {a₀} :=
      probReal_compl_eq_one_sub (measurableSet_singleton a₀)
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl A]
    have h1 : ∏ j ∈ A, (μ0 (if j ∈ A then {a₀} else {a₀}ᶜ)).toReal = (μ0.real {a₀}) ^ c := by
      calc ∏ j ∈ A, (μ0 (if j ∈ A then {a₀} else {a₀}ᶜ)).toReal
          = ∏ _j ∈ A, μ0.real {a₀} :=
            Finset.prod_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte]; rfl
        _ = (μ0.real {a₀}) ^ c := by rw [Finset.prod_const, hAcard]
    have h2 : ∏ j ∈ Aᶜ, (μ0 (if j ∈ A then {a₀} else {a₀}ᶜ)).toReal =
        (1 - μ0.real {a₀}) ^ (q - c) := by
      calc ∏ j ∈ Aᶜ, (μ0 (if j ∈ A then {a₀} else {a₀}ᶜ)).toReal
          = ∏ _j ∈ Aᶜ, (1 - μ0.real {a₀}) :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hnot : j ∉ A := Finset.mem_compl.mp hj
              simp only [hnot, ↓reduceIte, hcompl]
        _ = (1 - μ0.real {a₀}) ^ (q - c) := by
            rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, hAcard]
    rw [h1, h2]
  rw [set_count_eq_biUnion, MeasureTheory.measureReal_biUnion_finset hdisj (fun A _ ↦ hF_meas A),
    Finset.sum_congr rfl hreal_F, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma choose_sq_le_two_mul_adj {q c : ℕ} (hc : 2 ≤ c) (hd : 3 ≤ q - c) :
    (q.choose c) ^ 2 ≤ 2 * (q.choose (c - 1) * q.choose (c + 1)) := by
  have h1 : c * q.choose c = (q - c + 1) * q.choose (c - 1) := by
    have := Nat.choose_succ_right_eq q (c - 1)
    rw [show c - 1 + 1 = c by omega, show q - (c - 1) = q - c + 1 by omega] at this; linarith
  have h2 : (c + 1) * q.choose (c + 1) = (q - c) * q.choose c := by
    have := Nat.choose_succ_right_eq q c; linarith
  have hprod : (c + 1) * (q - c + 1) * (q.choose (c - 1) * q.choose (c + 1)) =
      c * (q - c) * (q.choose c) ^ 2 := by
    calc (c + 1) * (q - c + 1) * (q.choose (c - 1) * q.choose (c + 1))
        = ((q - c + 1) * q.choose (c - 1)) * ((c + 1) * q.choose (c + 1)) := by ring
      _ = (c * q.choose c) * ((q - c) * q.choose c) := by rw [← h1, h2]
      _ = c * (q - c) * (q.choose c) ^ 2 := by ring
  have hcoeff : (c + 1) * (q - c + 1) ≤ 2 * (c * (q - c)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left (by
    calc (c + 1) * (q - c + 1) * (q.choose c) ^ 2
        ≤ 2 * (c * (q - c)) * (q.choose c) ^ 2 := Nat.mul_le_mul_right _ hcoeff
      _ = 2 * (c * (q - c) * (q.choose c) ^ 2) := by ring
      _ = 2 * ((c + 1) * (q - c + 1) * (q.choose (c - 1) * q.choose (c + 1))) := by rw [← hprod]
      _ = (c + 1) * (q - c + 1) * (2 * (q.choose (c - 1) * q.choose (c + 1))) := by ring)
    (by positivity)

private lemma binomial_mass_lt_half {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ0 : Measure α} [IsProbabilityMeasure μ0] (a₀ : α)
    {q c₀ : ℕ} (hc₀ : 2 ≤ c₀) (hd : 3 ≤ q - c₀) :
    (Measure.pi fun _ : Fin q ↦ μ0).real
      {ω : Fin q → α | (Finset.univ.filter fun j : Fin q ↦ ω j = a₀).card = c₀} < 1 / 2 := by
  let P : Measure (Fin q → α) := Measure.pi fun _ : Fin q ↦ μ0
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let N : (Fin q → α) → ℕ := fun ω ↦ (Finset.univ.filter fun j : Fin q ↦ ω j = a₀).card
  have hmeas : ∀ c : ℕ, MeasurableSet {ω | N ω = c} := fun c ↦ by
    rw [show {ω | N ω = c} = _ from set_count_eq_biUnion a₀ q c]
    exact Finset.measurableSet_biUnion _ fun A _ ↦ MeasurableSet.univ_pi fun j ↦ by
      split_ifs
      · exact measurableSet_singleton a₀
      · exact (measurableSet_singleton a₀).compl
  let a_lo := P.real {ω | N ω = c₀ - 1}
  let a_0 := P.real {ω | N ω = c₀}
  let a_hi := P.real {ω | N ω = c₀ + 1}
  have hsum : a_lo + a_0 + a_hi ≤ 1 := by
    have hd1 : Disjoint {ω | N ω = c₀ - 1} {ω | N ω = c₀} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hd2 : Disjoint ({ω | N ω = c₀ - 1} ∪ {ω | N ω = c₀}) {ω | N ω = c₀ + 1} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega
    calc a_lo + a_0 + a_hi
        = P.real ({ω | N ω = c₀ - 1} ∪ {ω | N ω = c₀}) + P.real {ω | N ω = c₀ + 1} := by
          simp only [a_lo, a_0, a_hi]; rw [measureReal_union hd1 (hmeas c₀)]
      _ = P.real (({ω | N ω = c₀ - 1} ∪ {ω | N ω = c₀}) ∪ {ω | N ω = c₀ + 1}) :=
          (measureReal_union hd2 (hmeas (c₀ + 1))).symm
      _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have hsq : a_0 ^ 2 ≤ 2 * (a_lo * a_hi) := by
    let p := μ0.real {a₀}
    have hnat : ((q.choose c₀ : ℝ)) ^ 2 ≤
        2 * ((q.choose (c₀ - 1) : ℝ) * (q.choose (c₀ + 1) : ℝ)) := by
      exact_mod_cast choose_sq_le_two_mul_adj hc₀ hd
    have hpow_p : p ^ (c₀ - 1) * p ^ (c₀ + 1) = (p ^ c₀) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hpow_1p : (1 - p) ^ (q - (c₀ - 1)) * (1 - p) ^ (q - (c₀ + 1)) =
        ((1 - p) ^ (q - c₀)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
    simp only [a_0, a_lo, a_hi, P, N, binomial_mass_pi a₀ q]
    have hlhs : ((q.choose c₀ : ℝ) * p ^ c₀ * (1 - p) ^ (q - c₀)) ^ 2 =
        ((q.choose c₀ : ℝ)) ^ 2 * ((p ^ c₀) ^ 2 * ((1 - p) ^ (q - c₀)) ^ 2) := by ring
    have hrhs : 2 * ((q.choose (c₀ - 1) : ℝ) * p ^ (c₀ - 1) * (1 - p) ^ (q - (c₀ - 1)) *
          ((q.choose (c₀ + 1) : ℝ) * p ^ (c₀ + 1) * (1 - p) ^ (q - (c₀ + 1)))) =
        2 * ((q.choose (c₀ - 1) : ℝ) * (q.choose (c₀ + 1) : ℝ)) *
          ((p ^ c₀) ^ 2 * ((1 - p) ^ (q - c₀)) ^ 2) := by
      calc _ = 2 * ((q.choose (c₀ - 1) : ℝ) * (q.choose (c₀ + 1) : ℝ)) *
              ((p ^ (c₀ - 1) * p ^ (c₀ + 1)) *
                ((1 - p) ^ (q - (c₀ - 1)) * (1 - p) ^ (q - (c₀ + 1)))) := by ring
        _ = _ := by rw [hpow_p, hpow_1p]
    rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_right hnat (by positivity)
  by_contra hge; push Not at hge
  have ha : 0 ≤ a_lo := measureReal_nonneg
  have hb : 0 ≤ a_0 := measureReal_nonneg
  have hc : 0 ≤ a_hi := measureReal_nonneg
  nlinarith [sq_nonneg (a_lo - a_hi)]

/-- **Counterexample 2 (insufficiency of `q ≥ 9 C² m_k log(m_k / ε²)` in Theorem 3.1)**:
for EVERY absolute constant `C > 0`, there exist a finite path complex `P_n` (`m_0 = n`, unit
weights), `ε ∈ (1 / √n, 1]`, a sample size `q ≥ 9 C² m_0 log(m_0 / ε²)`, and i.i.d. GER draws `S`
for which the spectral-sparsification event has probability strictly less than `1 / 2`. -/
theorem counterexample_sparsify_log_bound (C : ℝ) (hC : 0 < C) :
    ∃ (n : ℕ) (_ : 4 ≤ n) (ε : ℝ) (q : ℕ)
      (_ : MeasurableSpace ((pathComplex n).RealizationCell 1))
      (_ : MeasurableSingletonClass ((pathComplex n).RealizationCell 1))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Fin q → Ω → (pathComplex n).RealizationCell 1),
      let K := pathComplex n
      let w := K.unitSimplicialWeight
      K.IsPositiveSimplicialWeight w ∧
        K.faceCount 0 = n ∧
        1 / Real.sqrt (K.faceCount 0 : ℝ) < ε ∧
        ε ≤ 1 ∧
        9 * C ^ 2 * (K.faceCount 0 : ℝ) *
          Real.log ((K.faceCount 0 : ℝ) / ε ^ 2) ≤ (q : ℝ) ∧
        IsProbabilityMeasure P ∧
        iIndepFun S P ∧
        (∀ j, Measurable (S j)) ∧
        (∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb K w 0 σ) ∧
        P.real {ω | IsSpectrallyClose ε
          (sampledUpLaplacian K w 0 (gerSamplingProb K w 0) q (fun j ↦ S j ω))
          (weightedUpLaplacian K w 0)} < 1 / 2 := by
  let m : ℕ := Nat.ceil (1000 * C ^ 2) + Nat.ceil (Real.exp (1 / (27 * C ^ 2) + 1)) + 10
  have hm10 : 10 ≤ m := by omega
  have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hm2_ge : (100 : ℝ) ≤ (m : ℝ) ^ 2 :=
    (by norm_num : (100 : ℝ) = 10 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hm10R 2)
  have hm_ge_C : 1000 * C ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ m))
  have hm_gt_exp : Real.exp (1 / (27 * C ^ 2) + 1) < (m : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : _ < m))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let n : ℕ := m ^ 4
  have hn16 : 16 ≤ n := by have := Nat.pow_le_pow_left hm10 4; omega
  have hsqrt_n : Real.sqrt (n : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (n : ℝ) = ((m : ℝ) ^ 2) ^ 2 by push_cast [n]; ring, Real.sqrt_sq (by positivity)]
  let ε : ℝ := 2 / Real.sqrt (n : ℝ)
  have hε_eq : ε = 2 / (m : ℝ) ^ 2 := by simp only [ε, hsqrt_n]
  have hε_lo : 1 / Real.sqrt (n : ℝ) < ε :=
    div_lt_div_of_pos_right (by norm_num) (by rw [hsqrt_n]; positivity)
  have hε_hi : ε ≤ 1 := by rw [hε_eq, div_le_one (by positivity)]; linarith
  have hn_div_eps2 : (n : ℝ) / ε ^ 2 = (m : ℝ) ^ 8 / 4 := by
    rw [hε_eq, show (n : ℝ) = (m : ℝ) ^ 4 by push_cast [n]; rfl]
    field_simp [hm_pos.ne']; ring
  let R : ℝ := 9 * C ^ 2 * (n : ℝ) * Real.log ((n : ℝ) / ε ^ 2)
  have hlog_gt : 6 * (1 / (27 * C ^ 2) + 1) < Real.log ((n : ℝ) / ε ^ 2) := by
    rw [hn_div_eps2]
    have hlogm := (Real.lt_log_iff_exp_lt hm_pos).mpr hm_gt_exp
    have hpow : (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 8 / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc (m : ℝ) ^ 6 * 4 ≤ (m : ℝ) ^ 6 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (m : ℝ) ^ 8 := by ring
    calc 6 * (1 / (27 * C ^ 2) + 1) < 6 * Real.log (m : ℝ) := by linarith
      _ = Real.log ((m : ℝ) ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log ((m : ℝ) ^ 8 / 4) := Real.log_le_log (by positivity) hpow
  have hlog_le : Real.log ((n : ℝ) / ε ^ 2) ≤ 8 * (m : ℝ) := by
    rw [hn_div_eps2]
    calc Real.log ((m : ℝ) ^ 8 / 4) ≤ Real.log ((m : ℝ) ^ (8 : ℕ)) :=
          Real.log_le_log (by positivity) (by linarith [pow_nonneg hm_pos.le 8])
      _ = 8 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hR_ge : 2 * ((n - 1 : ℕ) : ℝ) ≤ R := by
    have hcoeff : 2 ≤ 9 * C ^ 2 * Real.log ((n : ℝ) / ε ^ 2) := by
      have h1 : 9 * C ^ 2 * (6 * (1 / (27 * C ^ 2) + 1)) = 2 + 54 * C ^ 2 := by
        field_simp [hC.ne']; ring
      linarith [mul_lt_mul_of_pos_left hlog_gt (by positivity : (0 : ℝ) < 9 * C ^ 2), sq_nonneg C]
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    calc 2 * ((n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by linarith
      _ ≤ (9 * C ^ 2 * Real.log ((n : ℝ) / ε ^ 2)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
      _ = R := by simp only [R]; ring
  let q : ℕ := Nat.ceil R
  have hq_ge_R : R ≤ (q : ℝ) := Nat.le_ceil R
  have hq_lt_R : (q : ℝ) < R + 1 :=
    Nat.ceil_lt_add_one (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := (q : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hμ_ge_2 : 2 ≤ μ := (le_div_iff₀ hn1_pos).mpr (hR_ge.trans hq_ge_R)
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) (hR_ge.trans hq_ge_R)
    exact_mod_cast this
  have hεμ_lt : ε * μ < 1 / 2 := by
    have hn_div : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 :=
      (div_le_iff₀ hn1_pos).mpr (by exact_mod_cast (by omega : n ≤ 2 * (n - 1)))
    have h1_div : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn1_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n - 1))
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε ^ 2) := by
      have hpos : 0 < 6 * (1 / (27 * C ^ 2) + 1) := by positivity
      linarith
    have hμ_lt : μ < 144 * C ^ 2 * (m : ℝ) + 1 := by
      calc μ < (R + 1) / ((n - 1 : ℕ) : ℝ) := div_lt_div_of_pos_right hq_lt_R hn1_pos
        _ = 9 * C ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * Real.log ((n : ℝ) / ε ^ 2) +
              1 / ((n - 1 : ℕ) : ℝ) := by simp only [R]; ring
        _ ≤ 9 * C ^ 2 * 2 * (8 * (m : ℝ)) + 1 := by
            have : 9 * C ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * Real.log ((n : ℝ) / ε ^ 2) ≤
                9 * C ^ 2 * 2 * (8 * (m : ℝ)) := by gcongr
            linarith
        _ = 144 * C ^ 2 * (m : ℝ) + 1 := by ring
    have hterm1 : 288 * C ^ 2 / (m : ℝ) ≤ 288 / 1000 :=
      (div_le_iff₀ hm_pos).mpr (by
        linarith [mul_le_mul_of_nonneg_left hm_ge_C (by norm_num : (0 : ℝ) ≤ 288 / 1000)])
    have hterm2 : 2 / (m : ℝ) ^ 2 ≤ 2 / 100 := by gcongr
    calc ε * μ < (2 / (m : ℝ) ^ 2) * (144 * C ^ 2 * (m : ℝ) + 1) := by
            rw [hε_eq]; exact mul_lt_mul_of_pos_left hμ_lt (by positivity)
      _ = 288 * C ^ 2 / (m : ℝ) + 2 / (m : ℝ) ^ 2 := by field_simp [hm_pos.ne']; ring
      _ ≤ 288 / 1000 + 2 / 100 := by linarith
      _ < 1 / 2 := by norm_num
  let K := pathComplex n
  let w := K.unitSimplicialWeight
  let mCell : MeasurableSpace (K.RealizationCell 1) := ⊤
  have : MeasurableSingletonClass (K.RealizationCell 1) := inferInstance
  have hL_ne : weightedUpLaplacian K w 0 ≠ 0 := fun h0 ↦ by
    have hstep := (pathComplex_quadForm_step (n := n) (by omega) ⟨0, by omega⟩).1
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hstep; norm_num at hstep
  let μ0 := gerMarginalMeasure K w 0 hL_ne
  have : IsProbabilityMeasure μ0 := isProbabilityMeasure_gerMarginalMeasure K w 0 hL_ne
  let P : Measure (Fin q → K.RealizationCell 1) := Measure.pi fun _ : Fin q ↦ μ0
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hm0 : K.faceCount 0 = n := faceCount_pathComplex_zero n
  refine ⟨n, by omega, ε, q, mCell, inferInstance, Fin q → K.RealizationCell 1, inferInstance, P,
    fun j ω ↦ ω j, K.isPositiveSimplicialWeight_unitSimplicialWeight,
    hm0, by rwa [hm0], hε_hi, by rw [hm0]; exact hq_ge_R, inferInstance,
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable,
    fun j ↦ measurable_pi_apply j,
    fun j σ ↦ by rw [measurePi_coord_real, gerMarginalMeasure_real_singleton], ?_⟩
  let e₀ : K.RealizationCell 1 := pathEdge n ⟨0, by omega⟩
  let N : (Fin q → K.RealizationCell 1) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun j : Fin q ↦ ω j = e₀).card
  let E : Set (Fin q → K.RealizationCell 1) :=
    {ω | IsSpectrallyClose ε
      (sampledUpLaplacian K w 0 (gerSamplingProb K w 0) q (fun j ↦ ω j))
      (weightedUpLaplacian K w 0)}
  change P.real E < 1 / 2
  have hE_interval : ∀ ω ∈ E, (1 - ε) * μ ≤ (N ω : ℝ) ∧ (N ω : ℝ) ≤ (1 + ε) * μ := fun ω hω ↦ by
    obtain ⟨hL1, hS1⟩ := pathComplex_quadForm_step (n := n) (by omega) ⟨0, by omega⟩
    obtain ⟨hlo, hhi⟩ := quadForm_bounds_of_isSpectrallyClose hω
      (fun u ↦ if (u.vertexEmbedding 0).1 ≤ 0 then 1 else 0)
    rw [hL1, mul_one, hS1 hq_pos (fun j ↦ ω j)] at hlo hhi
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hrew : (N ω : ℝ) * ((n - 1 : ℕ) : ℝ) / (q : ℝ) = (N ω : ℝ) / μ := by
      simp only [N, e₀, μ]; field_simp [hqR.ne', hn1_pos.ne']
    rw [hrew] at hlo hhi
    exact ⟨(le_div_iff₀ (by linarith)).mp hlo, (div_le_iff₀ (by linarith)).mp hhi⟩
  by_cases hEmpty : E = ∅
  · rw [hEmpty, measureReal_empty]; norm_num
  · obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    let c₀ : ℕ := N ω₀
    have hc₀_bounds := hE_interval ω₀ hω₀
    have hE_sub : E ⊆ {ω | N ω = c₀} := fun ω hω ↦ by
      have hω_bounds := hE_interval ω hω
      have h1 : N ω < c₀ + 1 := by exact_mod_cast (by linarith : (N ω : ℝ) < (c₀ : ℝ) + 1)
      have h2 : c₀ < N ω + 1 := by exact_mod_cast (by linarith : (c₀ : ℝ) < (N ω : ℝ) + 1)
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp h1) (Nat.lt_succ_iff.mp h2)
    have hc₀_ge2 : 2 ≤ c₀ := by
      have : 1 < c₀ := by exact_mod_cast (by linarith : (1 : ℝ) < (c₀ : ℝ))
      omega
    have hq_sub_ge3 : 3 ≤ q - c₀ := by
      have hn1_ge15 : (15 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ n - 1)
      have hq_eq : (q : ℝ) = μ * ((n - 1 : ℕ) : ℝ) := by
        simp only [μ]; exact (div_mul_cancel₀ _ hn1_pos.ne').symm
      have h15μ : 15 * μ ≤ (q : ℝ) := by
        rw [hq_eq, mul_comm 15 μ]; exact mul_le_mul_of_nonneg_left hn1_ge15 (by linarith)
      have hleR : ((c₀ + 3 : ℕ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
      have hle : c₀ + 3 ≤ q := by exact_mod_cast hleR
      omega
    exact lt_of_le_of_lt (measureReal_mono hE_sub)
      (binomial_mass_lt_half (μ0 := μ0) e₀ hc₀_ge2 hq_sub_ge3)

end Counterexamples

/-! ### 2. Concrete Non-Vacuity Witness on `fig2Complex` -/

section Fig2SparsificationWitness

private lemma fig2Complex_weightedUpLaplacian_one_ne_zero :
    weightedUpLaplacian fig2Complex fig2Complex.unitSimplicialWeight 1 ≠ 0 := by
  obtain ⟨t₁, e₁₂, _, hb_e12_t1⟩ :
      ∃ (t₁ : fig2Complex.RealizationCell 2) (e₁₂ : fig2Complex.RealizationCell 1),
        t₁.1.1 = ({0, 1, 2} : Finset (Fin 5)) ∧ boundaryMatrix fig2Complex 1 e₁₂ t₁ = 1 :=
    ⟨_, _, rfl, boundaryMatrix_fig2Complex_triangle1.1⟩
  have hB_eq : weightedBoundaryMatrix fig2Complex fig2Complex.unitSimplicialWeight 1 =
      boundaryMatrix fig2Complex 1 :=
    weightedBoundaryMatrix_unitSimplicialWeight fig2Complex 1
  intro h0
  have hdiag :
      (weightedUpLaplacian fig2Complex fig2Complex.unitSimplicialWeight 1) e₁₂ e₁₂ = 0 := by
    rw [h0]; rfl
  rw [weightedUpLaplacian_def, hB_eq, Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply] at hdiag
  have hpos : 0 < ∑ σ : fig2Complex.RealizationCell 2,
      boundaryMatrix fig2Complex 1 e₁₂ σ * boundaryMatrix fig2Complex 1 e₁₂ σ :=
    Finset.sum_pos' (fun σ _ ↦ mul_self_nonneg _)
      ⟨t₁, Finset.mem_univ t₁, by rw [hb_e12_t1]; norm_num⟩
  linarith

/-- Concrete non-vacuity witness on `fig2Complex` (`k = 1`, `m_1 = 7`, `m_2 = 2`, unit weights):
the weighted `1`-up-Laplacian is nonzero, `gerSamplingProb` sums to `1`, and a 1-triangle
sparsification sample `T` selecting `{0, 1, 2}` preserves all vertices and edges (`m_0 = 5`,
`m_1 = 7`), reduces the triangle count to at most `1`, and satisfies the intrinsic subcomplex
Laplacian bridge. -/
theorem fig2Complex_sparsification_witness :
    let w := fig2Complex.unitSimplicialWeight
    ∃ T : Fin 1 → fig2Complex.RealizationCell 2,
      (T 0).1.1 = ({0, 1, 2} : Finset (Fin 5)) ∧
      fig2Complex.IsPositiveSimplicialWeight w ∧
      weightedUpLaplacian fig2Complex w 1 ≠ 0 ∧
      ∑ σ : fig2Complex.RealizationCell 2, gerSamplingProb fig2Complex w 1 σ = 1 ∧
      (sparsifiedComplex fig2Complex 1 T).faceCount 0 = 5 ∧
      (sparsifiedComplex fig2Complex 1 T).faceCount 1 = 7 ∧
      (sparsifiedComplex fig2Complex 1 T).faceCount 2 ≤ 1 ∧
      ∀ τ₁ τ₂ : (sparsifiedComplex fig2Complex 1 T).RealizationCell 1,
        weightedUpLaplacian (sparsifiedComplex fig2Complex 1 T)
          (sparsifiedSimplexWeight fig2Complex w 1 (gerSamplingProb fig2Complex w 1) 1 T) 1
          τ₁ τ₂ =
        sampledUpLaplacian fig2Complex w 1 (gerSamplingProb fig2Complex w 1) 1 T
          (sparsifiedCellEquiv fig2Complex 1 T le_rfl τ₁)
          (sparsifiedCellEquiv fig2Complex 1 T le_rfl τ₂) := by
  intro w
  obtain ⟨t₁, e₁₂, ht₁_val, hb_e12_t1⟩ :
      ∃ (t₁ : fig2Complex.RealizationCell 2) (e₁₂ : fig2Complex.RealizationCell 1),
        t₁.1.1 = ({0, 1, 2} : Finset (Fin 5)) ∧ boundaryMatrix fig2Complex 1 e₁₂ t₁ = 1 :=
    ⟨_, _, rfl, boundaryMatrix_fig2Complex_triangle1.1⟩
  have hw : fig2Complex.IsPositiveSimplicialWeight w :=
    fig2Complex.isPositiveSimplicialWeight_unitSimplicialWeight
  have hB_eq : weightedBoundaryMatrix fig2Complex w 1 = boundaryMatrix fig2Complex 1 :=
    weightedBoundaryMatrix_unitSimplicialWeight fig2Complex 1
  have hL_ne : weightedUpLaplacian fig2Complex w 1 ≠ 0 :=
    fig2Complex_weightedUpLaplacian_one_ne_zero
  have hp_t1 : 0 < gerSamplingProb fig2Complex w 1 t₁ := by
    rw [gerSamplingProb_def]
    have hden_pos : 0 < ∑ τ : fig2Complex.RealizationCell 2, weightedGER fig2Complex w 1 τ := by
      rw [sum_weightedGER_eq_rank, Nat.cast_pos]; exact rank_pos_of_ne_zero hL_ne
    have hger_pos : 0 < weightedGER fig2Complex w 1 t₁ := by
      refine lt_of_le_of_ne (weightedGER_nonneg fig2Complex w 1 t₁) fun hger0 ↦ ?_
      let B := weightedBoundaryMatrix fig2Complex w 1
      let P := B.pinv * B
      have hger0' : P t₁ t₁ = 0 := by
        dsimp only [P, B]
        rw [← transpose_mul_pinv_mul_self_mul, ← weightedUpLaplacian_def, ← weightedGER_def]
        exact hger0.symm
      have hP_sq : P * P = P := by
        dsimp only [P]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, Matrix.mul_pinv_mul_self]
      have hPT : Pᵀ = P := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.isHermitian_pinv_mul B).eq
      have hcol0 : ∀ σ : fig2Complex.RealizationCell 2, P σ t₁ = 0 := fun σ ↦ by
        have hsq : ∑ ρ : fig2Complex.RealizationCell 2, P ρ t₁ * P ρ t₁ = 0 := by
          have h1 : (Pᵀ * P) t₁ t₁ = 0 := by
            rw [hPT, hP_sq]; exact hger0'
          simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h1
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun ρ _ ↦ mul_self_nonneg (P ρ t₁))).mp hsq σ (Finset.mem_univ σ))
      have hzero : B e₁₂ t₁ = 0 := by
        have hBP : B * P = B := by
          dsimp only [P]; rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
        rw [← hBP, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun σ _ ↦ by rw [hcol0 σ, mul_zero]
      rw [show B = weightedBoundaryMatrix fig2Complex w 1 from rfl, hB_eq, hb_e12_t1] at hzero
      norm_num at hzero
    exact div_pos hger_pos hden_pos
  refine ⟨fun _ ↦ t₁, ht₁_val, hw, hL_ne, sum_gerSamplingProb_eq_one fig2Complex 1 hL_ne,
    by rw [faceCount_sparsifiedComplex_of_le fig2Complex 1 _ (by omega)]
       exact faceCount_fig2Complex.1,
    by rw [faceCount_sparsifiedComplex_of_le fig2Complex 1 _ le_rfl]
       exact faceCount_fig2Complex.2.1,
    (faceCount_sparsifiedComplex_succ_le fig2Complex 1 _).trans (min_le_left _ _),
    fun τ₁ τ₂ ↦ weightedUpLaplacian_sparsifiedComplex fig2Complex 1
      (gerSamplingProb fig2Complex w 1) 1 (fun _ ↦ t₁) hw (fun _ ↦ hp_t1) τ₁ τ₂⟩

/-- **Joint non-vacuity witness for Theorem 3.1 (`simplicial_sparsification_intrinsic`)**: on
`fig2Complex` (`k = 1`, `m_1 = 7`, unit weights, `ε = 1 / 2`, `q = 7100`), all hypotheses of
`simplicial_sparsification_intrinsic` hold jointly over `exists_iid_ger_sample` and yield the
intrinsic subcomplex sparsification event with probability at least `1 / 2`. -/
theorem fig2Complex_simplicial_sparsification_nonvacuous :
    let w := fig2Complex.unitSimplicialWeight
    ∃ (_ : MeasurableSpace (fig2Complex.RealizationCell 2))
      (_ : MeasurableSingletonClass (fig2Complex.RealizationCell 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Fin 7100 → Ω → fig2Complex.RealizationCell 2),
      fig2Complex.IsPositiveSimplicialWeight w ∧
      1 / Real.sqrt (fig2Complex.faceCount 1 : ℝ) < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (1 : ℝ) ∧
      9 * (2 : ℝ) ^ 2 * ((fig2Complex.faceCount 1 : ℝ) / (1 / 2 : ℝ) ^ 2) *
        Real.log (fig2Complex.faceCount 1 : ℝ) ≤ (7100 : ℕ) ∧
      IsProbabilityMeasure P ∧
      iIndepFun S P ∧
      (∀ j, Measurable (S j)) ∧
      (∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb fig2Complex w 1 σ) ∧
      (1 / 2 : ℝ) ≤
        P.real {ω |
          let T := fun j ↦ S j ω
          let L := sparsifiedComplex fig2Complex 1 T
          let wL :=
            sparsifiedSimplexWeight fig2Complex w 1 (gerSamplingProb fig2Complex w 1) 7100 T
          L.IsPositiveSimplicialWeight wL ∧
            (∀ i ≤ 1, L.faceCount i = fig2Complex.faceCount i) ∧
            L.faceCount 2 ≤ min 7100 (fig2Complex.faceCount 2) ∧
            IsSpectrallyClose (1 / 2)
              (Matrix.reindex (sparsifiedCellEquiv fig2Complex 1 T le_rfl)
                (sparsifiedCellEquiv fig2Complex 1 T le_rfl) (weightedUpLaplacian L wL 1))
              (weightedUpLaplacian fig2Complex w 1) ∧
            (∀ (i : ℕ) (hi : i < 1) (τ₁ τ₂ : L.RealizationCell i),
              weightedHodgeLaplacian L wL i τ₁ τ₂ =
                weightedHodgeLaplacian fig2Complex w i
                  (sparsifiedCellEquiv fig2Complex 1 T hi.le τ₁)
                  (sparsifiedCellEquiv fig2Complex 1 T hi.le τ₂))} := by
  intro w
  let mCell : MeasurableSpace (fig2Complex.RealizationCell 2) := ⊤
  have : MeasurableSingletonClass (fig2Complex.RealizationCell 2) := inferInstance
  have hw : fig2Complex.IsPositiveSimplicialWeight w :=
    fig2Complex.isPositiveSimplicialWeight_unitSimplicialWeight
  have hL_ne : weightedUpLaplacian fig2Complex w 1 ≠ 0 :=
    fig2Complex_weightedUpLaplacian_one_ne_zero
  have hm1 : fig2Complex.faceCount 1 = 7 := faceCount_fig2Complex.2.1
  have hε_lo : 1 / Real.sqrt (fig2Complex.faceCount 1 : ℝ) < (1 / 2 : ℝ) := by
    rw [hm1, Nat.cast_ofNat]
    have hsqrt_gt : (2 : ℝ) < Real.sqrt 7 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [one_div_lt (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have hε_hi : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq :
      9 * (2 : ℝ) ^ 2 * ((fig2Complex.faceCount 1 : ℝ) / (1 / 2 : ℝ) ^ 2) *
        Real.log (fig2Complex.faceCount 1 : ℝ) ≤ (7100 : ℕ) := by
    rw [hm1, Nat.cast_ofNat]
    have hlog7 : Real.log (7 : ℝ) ≤ 6 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)).trans_eq (by norm_num)
    norm_num at *; nlinarith
  obtain ⟨Ω, _, P, S, hP, hindep, hmeas, hdist⟩ :=
    exists_iid_ger_sample fig2Complex w 1 hL_ne 7100
  have : IsProbabilityMeasure P := hP
  exact ⟨mCell, inferInstance, Ω, inferInstance, P, S, hw, hε_lo, hε_hi, hq, hP, hindep, hmeas,
    hdist, simplicial_sparsification_intrinsic fig2Complex hw 1 hε_lo hε_hi hq hindep hmeas
      (fun _ ↦ hdist)⟩

end Fig2SparsificationWitness

end Papers.arxiv_2502_07558
