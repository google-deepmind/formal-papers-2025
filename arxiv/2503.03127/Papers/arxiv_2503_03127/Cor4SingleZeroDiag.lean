module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye, Yisheng Song, "Positive Definiteness
   of $4$th Order $3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$",
   arXiv:2503.03127 (v1), https://arxiv.org/abs/2503.03127v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03127.Basic
import Papers.arxiv_2503_03127.Cor4Augment
import Papers.arxiv_2503_03127.Cor4ProdNonzero
import Papers.arxiv_2503_03127.Cor4Refutations
import Papers.arxiv_2503_03127.Cor4Sufficiency
import Papers.arxiv_2503_03127.ZeroPlusEdges

/-!
# Single-Zero-Diagonal Symmetric Tensors (`cor4`)

Formalization of Corollary `\label{cor4}` from Li Ye and Yisheng Song (`arXiv:2503.03127`,
`main.tex`, lines 2546--2641), characterizing positive
semidefiniteness for symmetric `{-1, 0, 1}` tensors `T ∈ \mathcal{E}_{4,3}` having one zero
diagonal entry (`t_{iiii} = 0`) and two unit diagonal entries (`t_{jjjj} = t_{kkkk} = 1`).

## Main declarations

* `Papers.arxiv_2503_03127.cor4`: positive-semidefiniteness iff criterion.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 2546--2641):
  - `\label{cor4}` -> `cor4`

## Formalization Notes

Two omissions in the literal `\label{cor4}` statement (`main.tex`, lines 2546--2583) are repaired
(with formal counterexamples in `Cor4Counterexamples.lean`):

1. Clause `(a_4)` (`line 2554`) is quantified over distinct `(a, b, c) : Fin 3`, matching
   `\label{th3.1}`.
2. Clause `(i)` is added for the single-nonzero-edge case `t_{ijjj} = ±1`, `t_{ikkk} = t_{jjjk} =
   t_{jkkk} = 0`, covering both `(i_1)` zero mixed entries with `t_{iijj} = 1` and `(i_2)`
   `t_{ijkk} = ±1`, `t_{iijk} = t_{ijjk} = 0`, `t_{0011} = t_{1122} = t_{0022} = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

private lemma swap12_reindex (T : CubicTensor 4 3 ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T.reindex (permFin3 i j k hij hjk hik)).reindex (Equiv.swap 1 2) =
      T.reindex (permFin3 i k j hik hjk.symm hij) := by
  ext idx; simp only [CubicTensor.reindex_apply]; congr 1; funext a
  change permFin3 i j k hij hjk hik (Equiv.swap (1 : Fin 3) 2 (idx a)) =
    permFin3 i k j hik hjk.symm hij (idx a)
  generalize idx a = y; fin_cases y <;> rfl

private lemma fin3_distinct_ordered {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma addDiag0_apply_distinct {U : CubicTensor 4 3 ℝ} {a b c d : Fin 3}
    (u v : Fin 4) (huv : ![a, b, c, d] u ≠ ![a, b, c, d] v) :
    addDiag0 U ![a, b, c, d] = U ![a, b, c, d] :=
  addDiag0_apply_ne fun h ↦ huv (by rw [h u, h v])

private lemma perm_four'' {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (idx jdx : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 4)) (h : idx ∘ π = jdx) : U jdx = U idx := by
  rw [← h]; exact hU π idx

private lemma symm_swap01 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) (a b c d : Fin 3) :
    U ![b, a, c, d] = U ![a, b, c, d] :=
  perm_four'' hU _ _ (Equiv.swap 0 1) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma addDiag0_swap12_eval (U : CubicTensor 4 3 ℝ) (a b c d : Fin 3) :
    addDiag0 U ![a, b, c, d] =
      addDiag0 (U.reindex (Equiv.swap 1 2))
        ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] := by
  rw [addDiag0_reindex_of_zero U (by decide), reindex_four_apply]
  congr 1; funext k; fin_cases k <;> simp [Equiv.swap_apply_self]

private lemma swap12_val0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
private lemma swap12_val1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
private lemma swap12_val2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl

private lemma ad_0001 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 0, 1] = U ![0, 0, 0, 1] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0002 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 0, 2] = U ![0, 0, 0, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0111 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 1, 1] = U ![0, 1, 1, 1] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_0222 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 2, 2, 2] = U ![0, 2, 2, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_1112 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 1, 2] = U ![1, 1, 1, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_1222 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 2, 2, 2] = U ![1, 2, 2, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_1000 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 0, 0, 0] = U ![1, 0, 0, 0] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_2000 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 0, 0, 0] = U ![2, 0, 0, 0] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_1110 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 1, 0] = U ![1, 1, 1, 0] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_2220 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 2, 2, 0] = U ![2, 2, 2, 0] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_2111 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 1, 1, 1] = U ![2, 1, 1, 1] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_2221 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 2, 2, 1] = U ![2, 2, 2, 1] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0011 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 1, 1] = U ![0, 0, 1, 1] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0022 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 2, 2] = U ![0, 0, 2, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_1122 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 2, 2] = U ![1, 1, 2, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_1100 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 0, 0] = U ![1, 1, 0, 0] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_2200 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 2, 0, 0] = U ![2, 2, 0, 0] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_2211 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 2, 1, 1] = U ![2, 2, 1, 1] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0012 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 1, 2] = U ![0, 0, 1, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0112 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 1, 2] = U ![0, 1, 1, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_0122 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 2, 2] = U ![0, 1, 2, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_1002 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 0, 0, 2] = U ![1, 0, 0, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_1102 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 0, 2] = U ![1, 1, 0, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_1022 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 0, 2, 2] = U ![1, 0, 2, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_2100 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 1, 0, 0] = U ![2, 1, 0, 0] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_2110 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 1, 1, 0] = U ![2, 1, 1, 0] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_2210 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![2, 2, 1, 0] = U ![2, 2, 1, 0] :=
  addDiag0_apply_distinct 0 2 (by decide)

private lemma m102_m0 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![1, 0, 0, 2] = U ![0, 0, 1, 2] :=
  perm_four'' hU ![0, 0, 1, 2] ![1, 0, 0, 2] (Equiv.swap 0 2)
    (funext fun x ↦ by fin_cases x <;> rfl)

private lemma m102_m1 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![1, 1, 0, 2] = U ![0, 1, 1, 2] :=
  perm_four'' hU ![0, 1, 1, 2] ![1, 1, 0, 2] (Equiv.swap 0 2)
    (funext fun x ↦ by fin_cases x <;> rfl)

private lemma m102_m2 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![1, 0, 2, 2] = U ![0, 1, 2, 2] :=
  symm_swap01 hU 0 1 2 2

private lemma m210_m1 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![2, 1, 1, 0] = U ![0, 1, 1, 2] :=
  perm_four'' hU ![0, 1, 1, 2] ![2, 1, 1, 0] (Equiv.swap 0 3)
    (funext fun x ↦ by fin_cases x <;> rfl)

private lemma m210_m2 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![2, 2, 1, 0] = U ![0, 1, 2, 2] :=
  perm_four'' hU ![0, 1, 2, 2] ![2, 2, 1, 0]
    (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma m210_m0_alt {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    U ![2, 1, 0, 0] = U ![0, 0, 1, 2] :=
  perm_four'' hU ![0, 0, 1, 2] ![2, 1, 0, 0]
    (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma nec_zero_th3_1 {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (hc1 : Th3_1Condition (addDiag0 U)) : Cor4Body U 0 1 2 := by
  have hs1 := addDiag0_isSymmetric hU
  rcases hc1 with ⟨hedge0, hsub⟩
  have e10 : U ![0, 1, 1, 1] = 0 := by
    rw [← ad_0111 U, symm_ijjj hs1 0 1]; exact hedge0 1 0 (by decide)
  have e12 : U ![1, 1, 1, 2] = 0 := by
    rw [← ad_1112 U]; exact hedge0 1 2 (by decide)
  have e20 : U ![0, 2, 2, 2] = 0 := by
    rw [← ad_0222 U, symm_ijjj hs1 0 2]; exact hedge0 2 0 (by decide)
  have e21 : U ![1, 2, 2, 2] = 0 := by
    rw [← ad_1222 U, symm_ijjj hs1 1 2]; exact hedge0 2 1 (by decide)
  refine (cor4Body_iff U 0 1 2).mpr (Or.inl ⟨e10, e12, e20, e21, ?_⟩)
  simp only [ad_0012, ad_0112, ad_0122, ad_0011, ad_0022, ad_1122] at hsub
  rcases hsub with ⟨m0, m1, m2, p01, p02, p12⟩ | ⟨m0, m1, m2, hp⟩ | ⟨hm, p01, p02, p12⟩ |
      ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac, pbc⟩
  · exact Or.inl ⟨m0, m1, m2, p01, p12, p02⟩
  · refine Or.inr (Or.inl ⟨m0, m1, m2, ?_, ?_, ?_⟩)
    · have h0 := hp 0 1 (by decide); rwa [ad_0011] at h0
    · have h0 := hp 1 2 (by decide); rwa [ad_1122] at h0
    · have h0 := hp 0 2 (by decide); rwa [ad_0022] at h0
  · have hnm : (U ![0, 0, 1, 2] = -1 ∧ U ![0, 1, 1, 2] = -1 ∧ U ![0, 1, 2, 2] = 1) ∨
        (U ![0, 0, 1, 2] = -1 ∧ U ![0, 1, 1, 2] = 1 ∧ U ![0, 1, 2, 2] = -1) ∨
        (U ![0, 0, 1, 2] = 1 ∧ U ![0, 1, 1, 2] = -1 ∧ U ![0, 1, 2, 2] = -1) := by
      rcases hm with h' | h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
    exact Or.inr (Or.inr (Or.inl ⟨hnm, p01, p12, p02⟩))
  · rw [addDiag0_apply_distinct 0 2 hab] at ma
    rw [addDiag0_apply_distinct 0 1 hab] at mb
    rw [addDiag0_apply_distinct 0 2 hac] at mc
    rw [addDiag0_apply_distinct 0 2 hab] at pab
    rw [addDiag0_apply_distinct 0 2 hac] at pac
    rw [addDiag0_apply_distinct 0 2 hbc] at pbc
    exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac, pbc⟩))

private lemma nec_zero_th3_8_ordered {U : CubicTensor 4 3 ℝ} (hU : InSetE U)
    (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (hpall : ∀ a b : Fin 3, a ≠ b → addDiag0 U ![a, a, b, b] = 1)
    (h8 : (addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
        addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![0, 0, 0, 1] = 0 ∧
        addDiag0 U ![1, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        (addDiag0 U ![0, 1, 1, 1] = 1 ∨ addDiag0 U ![0, 1, 1, 1] = -1) ∧
        (addDiag0 U ![1, 2, 2, 2] = 1 ∨ addDiag0 U ![1, 2, 2, 2] = -1) ∧
        (addDiag0 U ![0, 0, 0, 2] = 1 ∨ addDiag0 U ![0, 0, 0, 2] = -1)) ∨
      (addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![1, 1, 1, 2] = 0 ∧
        addDiag0 U ![0, 0, 0, 2] = 0 ∧
        (addDiag0 U ![0, 1, 1, 1] = 1 ∨ addDiag0 U ![0, 1, 1, 1] = -1) ∧
        (addDiag0 U ![1, 2, 2, 2] = 1 ∨ addDiag0 U ![1, 2, 2, 2] = -1) ∧
        (addDiag0 U ![0, 2, 2, 2] = 1 ∨ addDiag0 U ![0, 2, 2, 2] = -1) ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] * addDiag0 U ![0, 1, 1, 1] =
              addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 2, 2, 2] * addDiag0 U ![0, 2, 2, 2] ∧
            (addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 2, 2, 2] * addDiag0 U ![0, 2, 2, 2] = 1 ∨
              addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 2, 2, 2] *
                addDiag0 U ![0, 2, 2, 2] = -1)) ∨
         (addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 2, 2, 2] * addDiag0 U ![0, 2, 2, 2] = 1 ∧
            -(addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![1, 2, 2, 2]) = 1 ∧
            -(addDiag0 U ![0, 1, 1, 2] * addDiag0 U ![0, 2, 2, 2]) = 1 ∧
            addDiag0 U ![0, 1, 2, 2] = 0)))) : Cor4Body U 0 1 2 := by
  have p01 : U ![0, 0, 1, 1] = 1 := by rw [← ad_0011 U]; exact hpall 0 1 (by decide)
  have p02 : U ![0, 0, 2, 2] = 1 := by rw [← ad_0022 U]; exact hpall 0 2 (by decide)
  have p12 : U ![1, 1, 2, 2] = 1 := by rw [← ad_1122 U]; exact hpall 1 2 (by decide)
  simp only [ad_0001, ad_0002, ad_0111, ad_0222, ad_1112, ad_1222,
    ad_0012, ad_0112, ad_0122] at h8
  rcases h8 with ⟨_, _, _, _, _, _, _, _, e02⟩ | ⟨_, e12, _, e10, e21, e20, hsub⟩
  · exfalso; rcases e02 with h | h <;> linarith
  · rcases hsub with ⟨m0, m1, heq, hpm⟩ | ⟨hprod, hm0, hm1, hm2⟩
    · rw [← heq] at hpm
      exact (cor4Body_iff U 0 1 2).mpr
        (Or.inr (Or.inl ⟨e12, p01, p12, p02, m0, m1, heq.symm, hpm.symm⟩))
    · exfalso
      exact cor4_refute_8b2 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10.symm e20.symm e12 hprod hm0 hm1 hm2
        p01 p02 p12

private lemma nec_zero_th3_9_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0)
    (hs1 : addDiag0 U ![1, 1, 1, 2] + addDiag0 U ![1, 2, 2, 2] = 0)
    {P1 P2 : Prop}
    (h9 : ((addDiag0 U ![1, 1, 1, 0] = -1 ∨ addDiag0 U ![1, 1, 1, 0] = 1) ∧
        (addDiag0 U ![0, 2, 2, 2] = -1 ∨ addDiag0 U ![0, 2, 2, 2] = 1) ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] = 0 ∧
            (addDiag0 U ![1, 1, 2, 2] = 0 ∨ addDiag0 U ![1, 1, 2, 2] = 1) ∧
            addDiag0 U ![1, 1, 0, 0] = 1 ∧ addDiag0 U ![0, 0, 2, 2] = 1) ∨
         ((addDiag0 U ![1, 0, 0, 2] = -1 ∨ addDiag0 U ![1, 0, 0, 2] = 1) ∧
            addDiag0 U ![1, 1, 0, 2] = 0 ∧ addDiag0 U ![1, 0, 2, 2] = 0 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1) ∨
         (addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1 ∧
            -(addDiag0 U ![1, 1, 1, 0] * addDiag0 U ![0, 2, 2, 2] *
              addDiag0 U ![1, 0, 0, 2]) = 1 ∧
            ((addDiag0 U ![1, 1, 0, 2] * addDiag0 U ![0, 2, 2, 2] = -1 ∧
                addDiag0 U ![1, 0, 2, 2] = 0) ∨
             (addDiag0 U ![1, 0, 2, 2] * addDiag0 U ![1, 1, 1, 0] = -1 ∧
                addDiag0 U ![1, 1, 0, 2] = 0))))) ∨
      ((addDiag0 U ![1, 1, 1, 0] = -1 ∨ addDiag0 U ![1, 1, 1, 0] = 1) ∧
        (addDiag0 U ![0, 0, 0, 2] = -1 ∨ addDiag0 U ![0, 0, 0, 2] = 1) ∧ P1) ∨
      ((addDiag0 U ![1, 0, 0, 0] = -1 ∨ addDiag0 U ![1, 0, 0, 0] = 1) ∧
        (addDiag0 U ![0, 0, 0, 2] = -1 ∨ addDiag0 U ![0, 0, 0, 2] = 1) ∧ P2)) :
    Cor4Body U 0 1 2 := by
  have hs := hU.isSymmetric
  simp only [ad_1112, ad_1222] at hs1
  simp only [ad_1110, ad_0222, ad_0012, ad_0112, ad_0122, ad_1122, ad_1100, ad_0022,
    ad_1002, ad_1102, ad_1022, ad_0011, ad_0002, ad_1000] at h9
  have e12 : U ![1, 1, 1, 2] = 0 :=
    sq_eq_zero_iff.mp (by linear_combination U ![1, 1, 1, 2] * hs1 - he12_prod)
  have e21 : U ![1, 2, 2, 2] = 0 := by linarith
  rcases h9 with ⟨e10, e20, hsub⟩ | ⟨_, he02, _⟩ | ⟨he01, _⟩
  · rw [← symm_ijjj hs 0 1] at e10
    refine (cor4Body_iff U 0 1 2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e10, e20, e12, e21, ?_⟩)))))
    rcases hsub with ⟨z0, z1, z2, p12, p01, p02⟩ | ⟨m0, m1, m2, p01, p12, p02⟩ |
        ⟨p01, p12, p02, hm0, ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩⟩
    · rw [symm_iijj hs 0 1] at p01
      exact Or.inl ⟨z0, z1, z2, p12, p01, p02⟩
    · rw [m102_m0 hs] at m0; rw [m102_m1 hs] at m1; rw [m102_m2 hs] at m2
      have hpm : U ![0, 0, 1, 2] * U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = -1 ∨
          U ![0, 0, 1, 2] * U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = 1 := by
        rcases e10 with a | a <;> rcases e20 with b | b <;> rcases m0 with m | m <;>
          rw [a, b, m] <;> norm_num
      rcases hpm with hneg | hpos
      · exact False.elim (cor4_refute_9a2_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e20 e12 e21
          hneg m1 m2 p01 p02 p12)
      · exact Or.inr ⟨m2, m1, hpos, p01, p12, p02⟩
    · rw [← symm_ijjj hs 0 1, m102_m0 hs] at hm0; rw [m102_m1 hs] at hm1
      rw [m102_m2 hs] at hm2
      exfalso; exact cor4_refute_9a3_1_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e20 e12 e21 hm0 hm1
        hm2 p01 p02 p12
    · rw [← symm_ijjj hs 0 1, m102_m0 hs] at hm0
      rw [← symm_ijjj hs 0 1, m102_m2 hs] at hm2; rw [m102_m1 hs] at hm1
      exfalso; exact cor4_refute_9a3_2_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e20 e12 e21 hm0 hm2
        hm1 p01 p02 p12
  · exfalso; rw [ue02] at he02; rcases he02 with h | h <;> norm_num at h
  · exfalso; rw [symm_ijjj hs 1 0, ue01] at he01; rcases he01 with h | h <;> norm_num at h

private lemma nec_zero_th3_9_012 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0)
    (hs2 : addDiag0 U ![0, 0, 0, 2] + addDiag0 U ![0, 2, 2, 2] = 0)
    {P1 P2 : Prop}
    (h9 : ((addDiag0 U ![0, 0, 0, 1] = -1 ∨ addDiag0 U ![0, 0, 0, 1] = 1) ∧ P1) ∨
      ((addDiag0 U ![0, 0, 0, 1] = -1 ∨ addDiag0 U ![0, 0, 0, 1] = 1) ∧ P2) ∨
      ((addDiag0 U ![0, 1, 1, 1] = -1 ∨ addDiag0 U ![0, 1, 1, 1] = 1) ∧
        (addDiag0 U ![1, 1, 1, 2] = -1 ∨ addDiag0 U ![1, 1, 1, 2] = 1) ∧
        addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 1, 1, 2] * addDiag0 U ![0, 1, 1, 2] = 1 ∧
        ((addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![0, 1, 2, 2] = 1 ∧
            addDiag0 U ![1, 1, 1, 2] * addDiag0 U ![0, 0, 1, 2] = 1 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1) ∨
         (addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1) ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1)))) :
    Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  have hs := hU.isSymmetric
  simp only [ad_0002, ad_0222] at hs2
  simp only [ad_0001, ad_0111, ad_1112, ad_0112, ad_0122, ad_0012,
    ad_0011, ad_1122, ad_0022] at h9
  have e20 : U ![0, 2, 2, 2] = 0 := by rw [ue02, zero_add] at hs2; exact hs2
  rcases h9 with ⟨e01, _⟩ | ⟨e01, _⟩ | ⟨e10, e12, hprod, hsub⟩
  · exfalso; rw [ue01] at e01; rcases e01 with h | h <;> norm_num at h
  · exfalso; rw [ue01] at e01; rcases e01 with h | h <;> norm_num at h
  · have e21 : U ![1, 2, 2, 2] = 0 := by rcases e12 with h | h <;> rw [h] at he12_prod <;> linarith
    rcases hsub with ⟨hm2, hm0, p01, p12, p02⟩ | ⟨m0, m2, p02, p01, p12⟩
    · exfalso; exact cor4_refute_9c1 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e12 e20 e21 hprod hm2 hm0
        p01 p02 p12
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      refine (cor4Body_iff V 0 1 2).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [rV]; exact e20,
        by simp only [rV, swap12_val1, swap12_val2]; rw [← symm_ijjj hs 1 2]; exact e21,
        by rw [rV]; exact e10,
        by simp only [rV, swap12_val1, swap12_val2]; rw [symm_ijjj hs 2 1]; exact e12, ?_,
        by rw [rV]; exact p01,
        by simp only [rV, swap12_val1, swap12_val2]; rw [symm_iijj hs 1 2]; exact p12,
        by simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [symm_iijk hs 0 1 2]; exact m0,
        by simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [← symm_ikjj hs 0 2 1]
           exact m2,
        by rw [rV]; exact p02⟩))))
      simp only [rV, swap12_val0, swap12_val1, swap12_val2]
      rw [symm_ijjj hs 2 1, symm_ikjj hs 0 1 2]; exact hprod

private lemma nec_zero_th3_9_210 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0)
    (hs1 : addDiag0 U ![2, 2, 2, 0] + addDiag0 U ![2, 0, 0, 0] = 0)
    {P1 : Prop}
    (h9 : ((addDiag0 U ![2, 2, 2, 1] = -1 ∨ addDiag0 U ![2, 2, 2, 1] = 1) ∧
        (addDiag0 U ![1, 0, 0, 0] = -1 ∨ addDiag0 U ![1, 0, 0, 0] = 1) ∧ P1) ∨
      ((addDiag0 U ![2, 2, 2, 1] = -1 ∨ addDiag0 U ![2, 2, 2, 1] = 1) ∧
        (addDiag0 U ![1, 1, 1, 0] = -1 ∨ addDiag0 U ![1, 1, 1, 0] = 1) ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] = 0 ∧
            (addDiag0 U ![2, 2, 0, 0] = 0 ∨ addDiag0 U ![2, 2, 0, 0] = 1) ∧
            addDiag0 U ![2, 2, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 0, 0] = 1) ∨
         ((addDiag0 U ![2, 1, 0, 0] = -1 ∨ addDiag0 U ![2, 1, 0, 0] = 1) ∧
            addDiag0 U ![2, 2, 1, 0] = 0 ∧ addDiag0 U ![2, 1, 1, 0] = 0 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1) ∨
         (addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1 ∧
            -(addDiag0 U ![2, 2, 2, 1] * addDiag0 U ![1, 1, 1, 0] *
              addDiag0 U ![2, 1, 1, 0]) = 1 ∧
            -(addDiag0 U ![2, 1, 0, 0] * addDiag0 U ![2, 2, 2, 1]) = 1 ∧
            addDiag0 U ![2, 2, 1, 0] = 0))) ∨
      ((addDiag0 U ![2, 1, 1, 1] = -1 ∨ addDiag0 U ![2, 1, 1, 1] = 1) ∧
        (addDiag0 U ![1, 1, 1, 0] = -1 ∨ addDiag0 U ![1, 1, 1, 0] = 1) ∧
        addDiag0 U ![2, 1, 1, 1] * addDiag0 U ![1, 1, 1, 0] * addDiag0 U ![2, 1, 1, 0] = 1 ∧
        ((addDiag0 U ![2, 1, 1, 1] * addDiag0 U ![2, 1, 0, 0] = 1 ∧
            addDiag0 U ![1, 1, 1, 0] * addDiag0 U ![2, 2, 1, 0] = 1 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1) ∨
         (addDiag0 U ![2, 2, 1, 0] = 0 ∧ addDiag0 U ![2, 1, 0, 0] = 0 ∧
            (addDiag0 U ![2, 2, 0, 0] = 0 ∨ addDiag0 U ![2, 2, 0, 0] = 1) ∧
            addDiag0 U ![2, 2, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 0, 0] = 1)))) :
    Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  have hs := hU.isSymmetric
  simp only [ad_2220, ad_2000] at hs1
  simp only [ad_2221, ad_1000, ad_1110, ad_0012, ad_0112, ad_0122, ad_2200, ad_2211,
    ad_1100, ad_2100, ad_2210, ad_2110, ad_0011, ad_1122, ad_0022, ad_2111] at h9
  have e20 : U ![0, 2, 2, 2] = 0 := by
    rw [← symm_ijjj hs 0 2, symm_ijjj hs 2 0, ue02, add_zero] at hs1; exact hs1
  rcases h9 with ⟨_, he01, _⟩ | ⟨e21, e10, hsub⟩ | ⟨e12, e10, hprod, hsub⟩
  · exfalso; rw [symm_ijjj hs 1 0, ue01] at he01; rcases he01 with h | h <;> norm_num at h
  · rw [← symm_ijjj hs 1 2] at e21; rw [← symm_ijjj hs 0 1] at e10
    have e12 : U ![1, 1, 1, 2] = 0 := by rcases e21 with h | h <;> rw [h] at he12_prod <;> linarith
    rcases hsub with ⟨m0, m1, m2, p02, p12, p01⟩ | ⟨m0, m2, m1, d0, d1, d2⟩ |
        ⟨d0, d1, d2, hm1, hm0, hm2⟩
    · rw [symm_iijj hs 0 2] at p02; rw [symm_iijj hs 1 2] at p12; rw [symm_iijj hs 0 1] at p01
      exact Or.inl ((cor4Body_iff U 0 1 2).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e10, e21, e20, e12, m0, m1,
          m2, p02, p01, p12⟩)))))))
    · rw [m210_m0_alt hs] at m0; rw [m210_m2 hs] at m2; rw [m210_m1 hs] at m1
      exfalso
      exact cor4_refute_9b2_210 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e21 e20 e12 m0 m1 m2 d0 d2 d1
    · rw [← symm_ijjj hs 1 2, ← symm_ijjj hs 0 1, m210_m1 hs,
        mul_comm (U ![1, 2, 2, 2])] at hm1
      rw [m210_m0_alt hs, ← symm_ijjj hs 1 2] at hm0; rw [m210_m2 hs] at hm2
      exfalso
      exact cor4_refute_9b3_210 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e21 e20 e12 hm1 hm0 hm2 d0 d2 d1
  · rw [symm_ijjj hs 2 1] at e12; rw [← symm_ijjj hs 0 1] at e10
    rw [symm_ijjj hs 2 1, ← symm_ijjj hs 0 1, m210_m1 hs] at hprod
    have e21 : U ![1, 2, 2, 2] = 0 := by rcases e12 with h | h <;> rw [h] at he12_prod <;> linarith
    rcases hsub with ⟨hm0, hm2, p01, p12, p02⟩ | ⟨m2, m0, p02, p12, p01⟩
    · rw [symm_ijjj hs 2 1, m210_m0_alt hs] at hm0
      rw [← symm_ijjj hs 0 1, m210_m2 hs] at hm2
      exfalso
      exact cor4_refute_9c1 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e12 e20 e21
        (by convert hprod using 1; ring) hm2 hm0 p01 p02 p12
    · rw [m210_m2 hs] at m2; rw [m210_m0_alt hs] at m0
      rw [symm_iijj hs 0 2] at p02; rw [symm_iijj hs 1 2] at p12; rw [symm_iijj hs 0 1] at p01
      set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      refine Or.inr ((cor4Body_iff V 0 1 2).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [rV]; exact e20,
          by simp only [rV, swap12_val1, swap12_val2]; rw [← symm_ijjj hs 1 2]; exact e21,
          by rw [rV]; exact e10,
          by simp only [rV, swap12_val1, swap12_val2]; rw [symm_ijjj hs 2 1]; exact e12, ?_,
          by rw [rV]; exact p01,
          by simp only [rV, swap12_val1, swap12_val2]; rw [symm_iijj hs 1 2]; exact p12,
          by simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [symm_iijk hs 0 1 2]
             exact m0,
          by simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [← symm_ikjj hs 0 2 1]
             exact m2,
          by rw [rV]; exact p02⟩)))))
      simp only [rV, swap12_val0, swap12_val1, swap12_val2]
      rw [symm_ijjj hs 2 1, symm_ikjj hs 0 1 2]; convert hprod using 1; ring

private lemma nec_zero_th3_10_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0)
    (hs02 : addDiag0 U ![0, 0, 0, 2] + addDiag0 U ![0, 2, 2, 2] = 0)
    (hs12 : addDiag0 U ![1, 1, 1, 2] + addDiag0 U ![1, 2, 2, 2] = 0)
    (he10 : addDiag0 U ![1, 1, 1, 0] = -1 ∨ addDiag0 U ![1, 1, 1, 0] = 1)
    (h10 : (addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
        addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![1, 1, 0, 0] = 1 ∧
        (addDiag0 U ![1, 1, 2, 2] = 0 ∨ addDiag0 U ![1, 1, 2, 2] = 1) ∧
        (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1)) ∨
      (addDiag0 U ![1, 0, 2, 2] = 0 ∧
        addDiag0 U ![1, 1, 0, 2] * addDiag0 U ![1, 0, 0, 2] * addDiag0 U ![1, 1, 1, 0] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      ((addDiag0 U ![1, 0, 2, 2] = -1 ∨ addDiag0 U ![1, 0, 2, 2] = 1) ∧
        addDiag0 U ![1, 1, 0, 2] = 0 ∧ addDiag0 U ![1, 0, 0, 2] = 0 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      (addDiag0 U ![1, 1, 0, 2] = 0 ∧ addDiag0 U ![1, 0, 2, 2] = 0 ∧
        (addDiag0 U ![1, 0, 0, 2] = -1 ∨ addDiag0 U ![1, 0, 0, 2] = 1) ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1)) :
    Cor4Body U 0 1 2 := by
  have hs := hU.isSymmetric
  simp only [ad_0002, ad_0222, ad_1112, ad_1222, ad_1110] at hs02 hs12 he10
  simp only [ad_0012, ad_0112, ad_0122, ad_1100, ad_1122, ad_0022,
    ad_1022, ad_1102, ad_1002, ad_0011, ad_1110] at h10
  rw [← symm_ijjj hs 0 1] at he10
  have e20 : U ![0, 2, 2, 2] = 0 := by rw [ue02, zero_add] at hs02; exact hs02
  have e12 : U ![1, 1, 1, 2] = 0 :=
    sq_eq_zero_iff.mp (by linear_combination U ![1, 1, 1, 2] * hs12 - he12_prod)
  have e21 : U ![1, 2, 2, 2] = 0 := by linarith
  refine (cor4Body_iff U 0 1 2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨he10, e20, e12, e21, ?_⟩))))))))
  rcases h10 with ⟨m0, m1, m2, p01, p12, p02⟩ | ⟨m2, hprod, p01, p12, p02⟩ |
      ⟨m2, m1, m0, p01, p12, p02⟩ | ⟨m1, m2, m0, p01, p12, p02⟩
  · rw [symm_iijj hs 0 1] at p01
    exact Or.inl ⟨m0, m1, m2, p01, p02, p12⟩
  · rw [m102_m2 hs] at m2
    rw [m102_m1 hs, m102_m0 hs, ← symm_ijjj hs 0 1] at hprod
    exact False.elim (cor4_refute_10b_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 he10 e20 e12 e21
      m2 hprod p01 p02 p12)
  · rw [m102_m2 hs] at m2; rw [m102_m1 hs] at m1; rw [m102_m0 hs] at m0
    exact Or.inr ⟨m0, m1, m2, p01, p12, p02⟩
  · rw [m102_m1 hs] at m1; rw [m102_m2 hs] at m2; rw [m102_m0 hs] at m0
    exact False.elim (cor4_refute_10d_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 he10 e20 e12 e21
      m1 m2 m0 p01 p02 p12)

private lemma nec_zero_th3_10_210 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0)
    (hs10 : addDiag0 U ![1, 1, 1, 0] + addDiag0 U ![1, 0, 0, 0] = 0)
    (hs20 : addDiag0 U ![2, 2, 2, 0] + addDiag0 U ![2, 0, 0, 0] = 0)
    (he21 : addDiag0 U ![2, 2, 2, 1] = -1 ∨ addDiag0 U ![2, 2, 2, 1] = 1)
    (h10 : (addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
        addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![2, 2, 1, 1] = 1 ∧
        (addDiag0 U ![2, 2, 0, 0] = 0 ∨ addDiag0 U ![2, 2, 0, 0] = 1) ∧
        (addDiag0 U ![1, 1, 0, 0] = 0 ∨ addDiag0 U ![1, 1, 0, 0] = 1)) ∨
      (addDiag0 U ![2, 1, 0, 0] = 0 ∧
        addDiag0 U ![2, 2, 1, 0] * addDiag0 U ![2, 1, 1, 0] * addDiag0 U ![2, 2, 2, 1] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      ((addDiag0 U ![2, 1, 0, 0] = -1 ∨ addDiag0 U ![2, 1, 0, 0] = 1) ∧
        addDiag0 U ![2, 2, 1, 0] = 0 ∧ addDiag0 U ![2, 1, 1, 0] = 0 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      (addDiag0 U ![2, 2, 1, 0] = 0 ∧ addDiag0 U ![2, 1, 0, 0] = 0 ∧
        (addDiag0 U ![2, 1, 1, 0] = -1 ∨ addDiag0 U ![2, 1, 1, 0] = 1) ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1)) :
    Cor4Body U 0 1 2 := by
  have hs := hU.isSymmetric
  simp only [ad_1110, ad_1000, ad_2220, ad_2000, ad_2221] at hs10 hs20 he21
  simp only [ad_0012, ad_0112, ad_0122, ad_2211, ad_2200, ad_1100,
    ad_2100, ad_2210, ad_2110, ad_0011, ad_1122, ad_0022, ad_2221] at h10
  rw [← symm_ijjj hs 1 2] at he21
  have e10 : U ![0, 1, 1, 1] = 0 := by
    rw [← symm_ijjj hs 0 1, symm_ijjj hs 1 0, ue01, add_zero] at hs10; exact hs10
  have e20 : U ![0, 2, 2, 2] = 0 := by
    rw [← symm_ijjj hs 0 2, symm_ijjj hs 2 0, ue02, add_zero] at hs20; exact hs20
  have e12 : U ![1, 1, 1, 2] = 0 := by rcases he21 with h | h <;> rw [h] at he12_prod <;> linarith
  refine (cor4Body_iff U 0 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨he21, e10, e12, e20, ?_⟩)))
  rcases h10 with ⟨m0, m1, m2, p12, p02, p01⟩ | ⟨m0, hprod, p01, p12, p02⟩ |
      ⟨m0, m2, m1, p01, p12, p02⟩ | ⟨m2, m0, m1, p01, p12, p02⟩
  · rw [symm_iijj hs 1 2] at p12; rw [symm_iijj hs 0 2] at p02; rw [symm_iijj hs 0 1] at p01
    exact Or.inl ⟨m0, m1, m2, p12, p02, p01⟩
  · rw [m210_m0_alt hs] at m0
    rw [m210_m2 hs, m210_m1 hs, ← symm_ijjj hs 1 2] at hprod
    exact False.elim (cor4_refute_10b_210 hU hUpsd hu0 hu1 hu2 ue01 ue02 he21 e10 e20 e12
      m0 hprod p01 p02 p12)
  · rw [m210_m0_alt hs] at m0; rw [m210_m2 hs] at m2; rw [m210_m1 hs] at m1
    exact Or.inr (Or.inl ⟨m0, m2, m1, p01, p12, p02⟩)
  · rw [m210_m2 hs] at m2; rw [m210_m0_alt hs] at m0; rw [m210_m1 hs] at m1
    exact Or.inr (Or.inr ⟨m0, m2, m1, p01, p12, p02⟩)

private lemma nec_zero_prod {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0) :
    Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  have hs := hU.isSymmetric
  have hU₁ : InHatSetE (addDiag0 U) := addDiag0_inHatSetE hU hu0 hu1 hu2
  have hU₁pd : (addDiag0 U).IsPosDef :=
    (addDiag0_isPosDef_iff hU hUpsd hu0 hu1 hu2).mpr (Or.inl he12_prod)
  have hedge : ∀ a b : Fin 3, a ≠ b →
      addDiag0 U ![a, a, a, b] * addDiag0 U ![a, b, b, b] = 0 := by
    intro a b hab
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [ad_0001, ad_0111, ue01, zero_mul]
    · rw [ad_0002, ad_0222, ue02, zero_mul]
    · rw [ad_1110, ad_1000, symm_ijjj hs 1 0, ue01, mul_zero]
    · exact absurd rfl hab
    · rw [ad_1112, ad_1222]; exact he12_prod
    · rw [ad_2220, ad_2000, symm_ijjj hs 2 0, ue02, mul_zero]
    · rw [ad_2221, ad_2111, ← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod
    · exact absurd rfl hab
  rcases (cor2 hU₁ hedge).mp hU₁pd with hc1 | hc8 | hc9 | hc10
  · exact Or.inl (nec_zero_th3_1 hs hc1)
  · rcases hc8 with ⟨-, hpall, i', j', k', hij', hjk', hik', h8⟩
    rcases fin3_distinct_ordered hij' hjk' hik' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl (nec_zero_th3_8_ordered hU hUpsd hu0 hu1 hu2 ue01 ue02 hpall h8)
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      have hpallV : ∀ a b : Fin 3, a ≠ b → addDiag0 V ![a, a, b, b] = 1 := fun a b hab ↦ by
        have h := hpall (Equiv.swap 1 2 a) (Equiv.swap 1 2 b)
          ((Equiv.swap (1 : Fin 3) 2).injective.ne hab)
        rw [addDiag0_swap12_V, Equiv.swap_apply_self, Equiv.swap_apply_self] at h
        exact h
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1] at h8
      have h8V : (addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
          addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![0, 0, 0, 1] = 0 ∧
          addDiag0 V ![1, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
          (addDiag0 V ![0, 1, 1, 1] = 1 ∨ addDiag0 V ![0, 1, 1, 1] = -1) ∧
          (addDiag0 V ![1, 2, 2, 2] = 1 ∨ addDiag0 V ![1, 2, 2, 2] = -1) ∧
          (addDiag0 V ![0, 0, 0, 2] = 1 ∨ addDiag0 V ![0, 0, 0, 2] = -1)) ∨
        (addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![1, 1, 1, 2] = 0 ∧
          addDiag0 V ![0, 0, 0, 2] = 0 ∧
          (addDiag0 V ![0, 1, 1, 1] = 1 ∨ addDiag0 V ![0, 1, 1, 1] = -1) ∧
          (addDiag0 V ![1, 2, 2, 2] = 1 ∨ addDiag0 V ![1, 2, 2, 2] = -1) ∧
          (addDiag0 V ![0, 2, 2, 2] = 1 ∨ addDiag0 V ![0, 2, 2, 2] = -1) ∧
          ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
              addDiag0 V ![0, 1, 2, 2] * addDiag0 V ![0, 1, 1, 1] =
                addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 2, 2, 2] * addDiag0 V ![0, 2, 2, 2] ∧
              (addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 2, 2, 2] * addDiag0 V ![0, 2, 2, 2] = 1 ∨
                addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 2, 2, 2] *
                  addDiag0 V ![0, 2, 2, 2] = -1)) ∨
           (addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 2, 2, 2] * addDiag0 V ![0, 2, 2, 2] = 1 ∧
              -(addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![1, 2, 2, 2]) = 1 ∧
              -(addDiag0 V ![0, 1, 1, 2] * addDiag0 V ![0, 2, 2, 2]) = 1 ∧
              addDiag0 V ![0, 1, 2, 2] = 0))) := by
        rcases h8 with ⟨m0, m1, m2, e01, e12, e20, e10, e21, e02⟩ | hsub
        · exact Or.inl ⟨m0, m2, m1, e01, e12, e20, e10, e21, e02⟩
        · exact Or.inr hsub
      exact Or.inr (nec_zero_th3_8_ordered hV hVpsd (by rw [rV]; exact hu0)
        (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
        (by rw [rV]; exact ue01) hpallV h8V)
    · rcases h8 with ⟨_, _, _, _, _, _, he, _⟩ | ⟨_, _, _, he, _⟩
      · exfalso; rw [ad_1000 U, symm_ijjj hs 1 0, ue01] at he; rcases he with h | h <;> linarith
      · exfalso; rw [ad_1000 U, symm_ijjj hs 1 0, ue01] at he; rcases he with h | h <;> linarith
    · rcases h8 with ⟨_, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
      · exfalso; rw [ad_2000 U, symm_ijjj hs 2 0, ue02] at he; rcases he with h | h <;> linarith
      · exfalso; rw [ad_2000 U, symm_ijjj hs 2 0, ue02] at he; rcases he with h | h <;> linarith
    · rcases h8 with ⟨_, _, _, _, _, _, he, _⟩ | ⟨_, _, _, he, _⟩
      · exfalso; rw [ad_2000 U, symm_ijjj hs 2 0, ue02] at he; rcases he with h | h <;> linarith
      · exfalso; rw [ad_2000 U, symm_ijjj hs 2 0, ue02] at he; rcases he with h | h <;> linarith
    · rcases h8 with ⟨_, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
      · exfalso; rw [ad_1000 U, symm_ijjj hs 1 0, ue01] at he; rcases he with h | h <;> linarith
      · exfalso; rw [ad_1000 U, symm_ijjj hs 1 0, ue01] at he; rcases he with h | h <;> linarith
  · rcases hc9 with ⟨i', j', k', hij', hjk', hik', _, _, _, hsik, -, -, h9⟩
    rcases fin3_distinct_ordered hij' hjk' hik' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (nec_zero_th3_9_012 hU hUpsd hu0 hu1 hu2 ue01 ue02 he12_prod hsik h9)
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      have hswap : V.reindex (Equiv.swap 1 2) = U := by
        ext idx; simp only [V, CubicTensor.reindex_apply]; congr 1; funext a
        exact Equiv.swap_apply_self 1 2 (idx a)
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1] at hsik
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijj hV1 1 2] at h9
      have h9V : ((addDiag0 V ![0, 0, 0, 1] = -1 ∨ addDiag0 V ![0, 0, 0, 1] = 1) ∧ True) ∨
        ((addDiag0 V ![0, 0, 0, 1] = -1 ∨ addDiag0 V ![0, 0, 0, 1] = 1) ∧ True) ∨
        ((addDiag0 V ![0, 1, 1, 1] = -1 ∨ addDiag0 V ![0, 1, 1, 1] = 1) ∧
          (addDiag0 V ![1, 1, 1, 2] = -1 ∨ addDiag0 V ![1, 1, 1, 2] = 1) ∧
          addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 1, 1, 2] * addDiag0 V ![0, 1, 1, 2] = 1 ∧
          ((addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![0, 1, 2, 2] = 1 ∧
              addDiag0 V ![1, 1, 1, 2] * addDiag0 V ![0, 0, 1, 2] = 1 ∧
              addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1) ∨
           (addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
              (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1) ∧
              addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1))) := by
        rcases h9 with ⟨e01, _⟩ | ⟨e01, _⟩ |
            ⟨e10, e12, hp, ⟨h1, h2, p02, p12, p01⟩ | h2⟩
        · exact Or.inl ⟨e01, trivial⟩
        · exact Or.inr (Or.inl ⟨e01, trivial⟩)
        · exact Or.inr (Or.inr ⟨e10, e12, hp, Or.inl ⟨h1, h2, p01, p12, p02⟩⟩)
        · exact Or.inr (Or.inr ⟨e10, e12, hp, Or.inr h2⟩)
      have hres := nec_zero_th3_9_012 hV hVpsd (by rw [rV]; exact hu0)
        (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
        (by rw [rV]; exact ue01)
        (by simp only [rV, swap12_val1, swap12_val2]
            rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod)
        hsik h9V
      rw [hswap] at hres; exact Or.inl hres
    · exact Or.inl (nec_zero_th3_9_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 he12_prod hsik h9)
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      have hswap : V.reindex (Equiv.swap 1 2) = U := by
        ext idx; simp only [V, CubicTensor.reindex_apply]; congr 1; funext a
        exact Equiv.swap_apply_self 1 2 (idx a)
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1] at hsik
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1] at h9
      have h9V : ((addDiag0 V ![2, 2, 2, 1] = -1 ∨ addDiag0 V ![2, 2, 2, 1] = 1) ∧
          (addDiag0 V ![1, 0, 0, 0] = -1 ∨ addDiag0 V ![1, 0, 0, 0] = 1) ∧ True) ∨
        ((addDiag0 V ![2, 2, 2, 1] = -1 ∨ addDiag0 V ![2, 2, 2, 1] = 1) ∧
          (addDiag0 V ![1, 1, 1, 0] = -1 ∨ addDiag0 V ![1, 1, 1, 0] = 1) ∧
          ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
              addDiag0 V ![0, 1, 2, 2] = 0 ∧
              (addDiag0 V ![2, 2, 0, 0] = 0 ∨ addDiag0 V ![2, 2, 0, 0] = 1) ∧
              addDiag0 V ![2, 2, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 0, 0] = 1) ∨
           ((addDiag0 V ![2, 1, 0, 0] = -1 ∨ addDiag0 V ![2, 1, 0, 0] = 1) ∧
              addDiag0 V ![2, 2, 1, 0] = 0 ∧ addDiag0 V ![2, 1, 1, 0] = 0 ∧
              addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1) ∨
           (addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1 ∧
              -(addDiag0 V ![2, 2, 2, 1] * addDiag0 V ![1, 1, 1, 0] *
                addDiag0 V ![2, 1, 1, 0]) = 1 ∧
              -(addDiag0 V ![2, 1, 0, 0] * addDiag0 V ![2, 2, 2, 1]) = 1 ∧
              addDiag0 V ![2, 2, 1, 0] = 0))) ∨
        ((addDiag0 V ![2, 1, 1, 1] = -1 ∨ addDiag0 V ![2, 1, 1, 1] = 1) ∧
          (addDiag0 V ![1, 1, 1, 0] = -1 ∨ addDiag0 V ![1, 1, 1, 0] = 1) ∧
          addDiag0 V ![2, 1, 1, 1] * addDiag0 V ![1, 1, 1, 0] * addDiag0 V ![2, 1, 1, 0] = 1 ∧
          ((addDiag0 V ![2, 1, 1, 1] * addDiag0 V ![2, 1, 0, 0] = 1 ∧
              addDiag0 V ![1, 1, 1, 0] * addDiag0 V ![2, 2, 1, 0] = 1 ∧
              addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1) ∨
           (addDiag0 V ![2, 2, 1, 0] = 0 ∧ addDiag0 V ![2, 1, 0, 0] = 0 ∧
              (addDiag0 V ![2, 2, 0, 0] = 0 ∨ addDiag0 V ![2, 2, 0, 0] = 1) ∧
              addDiag0 V ![2, 2, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 0, 0] = 1))) := by
        rcases h9 with ⟨e21, e10, _⟩ |
            ⟨e21, e10, ⟨m0, m1, m2, p02, p12, p01⟩ | ⟨m0, m2, m1, p02, p12, p01⟩ |
              ⟨p02, p12, p01, hm1, hm0, hm2⟩⟩ |
            ⟨e12, e10, hprod, ⟨hm0, hm2, p02, p12, p01⟩ | hsub⟩
        · exact Or.inl ⟨e21, e10, trivial⟩
        · exact Or.inr (Or.inl ⟨e21, e10, Or.inl ⟨m0, m2, m1, p02, p12, p01⟩⟩)
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inl ⟨e21, e10, Or.inr (Or.inl ⟨m0, m2, m1, p01, p12, p02⟩)⟩)
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inl ⟨e21, e10, Or.inr (Or.inr ⟨p01, p12, p02, hm1, hm0, hm2⟩)⟩)
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inr ⟨e12, e10, hprod, Or.inl ⟨hm0, hm2, p01, p12, p02⟩⟩)
        · exact Or.inr (Or.inr ⟨e12, e10, hprod, Or.inr hsub⟩)
      rcases nec_zero_th3_9_210 hV hVpsd (by rw [rV]; exact hu0)
          (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
          (by rw [rV]; exact ue01)
          (by simp only [rV, swap12_val1, swap12_val2]
              rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod)
          hsik h9V with h1 | h2
      · exact Or.inr h1
      · rw [hswap] at h2; exact Or.inl h2
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      simp only [addDiag0_swap12_V, swap12_val1, swap12_val2] at hsik
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1] at h9
      have h9V : ((addDiag0 V ![1, 1, 1, 0] = -1 ∨ addDiag0 V ![1, 1, 1, 0] = 1) ∧
          (addDiag0 V ![0, 2, 2, 2] = -1 ∨ addDiag0 V ![0, 2, 2, 2] = 1) ∧
          ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
              addDiag0 V ![0, 1, 2, 2] = 0 ∧
              (addDiag0 V ![1, 1, 2, 2] = 0 ∨ addDiag0 V ![1, 1, 2, 2] = 1) ∧
              addDiag0 V ![1, 1, 0, 0] = 1 ∧ addDiag0 V ![0, 0, 2, 2] = 1) ∨
           ((addDiag0 V ![1, 0, 0, 2] = -1 ∨ addDiag0 V ![1, 0, 0, 2] = 1) ∧
              addDiag0 V ![1, 1, 0, 2] = 0 ∧ addDiag0 V ![1, 0, 2, 2] = 0 ∧
              addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1) ∨
           (addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
              addDiag0 V ![0, 0, 2, 2] = 1 ∧
              -(addDiag0 V ![1, 1, 1, 0] * addDiag0 V ![0, 2, 2, 2] *
                addDiag0 V ![1, 0, 0, 2]) = 1 ∧
              ((addDiag0 V ![1, 1, 0, 2] * addDiag0 V ![0, 2, 2, 2] = -1 ∧
                  addDiag0 V ![1, 0, 2, 2] = 0) ∨
               (addDiag0 V ![1, 0, 2, 2] * addDiag0 V ![1, 1, 1, 0] = -1 ∧
                  addDiag0 V ![1, 1, 0, 2] = 0))))) ∨
        ((addDiag0 V ![1, 1, 1, 0] = -1 ∨ addDiag0 V ![1, 1, 1, 0] = 1) ∧
          (addDiag0 V ![0, 0, 0, 2] = -1 ∨ addDiag0 V ![0, 0, 0, 2] = 1) ∧ True) ∨
        ((addDiag0 V ![1, 0, 0, 0] = -1 ∨ addDiag0 V ![1, 0, 0, 0] = 1) ∧
          (addDiag0 V ![0, 0, 0, 2] = -1 ∨ addDiag0 V ![0, 0, 0, 2] = 1) ∧ True) := by
        rcases h9 with ⟨e10, e20, ⟨m0, m1, m2, p12, p01, p02⟩ |
              ⟨m0, m1, m2, p02, p12, p01⟩ | ⟨p02, p12, p01, hm0, hsub⟩⟩ |
            ⟨e10, e02, _⟩ | ⟨e01, e02, _⟩
        · exact Or.inl ⟨e10, e20, Or.inl ⟨m0, m2, m1, p12, p01, p02⟩⟩
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inl ⟨e10, e20, Or.inr (Or.inl ⟨m0, m1, m2, p01, p12, p02⟩)⟩
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inl ⟨e10, e20, Or.inr (Or.inr ⟨p01, p12, p02, hm0, hsub⟩)⟩
        · exact Or.inr (Or.inl ⟨e10, e02, trivial⟩)
        · exact Or.inr (Or.inr ⟨e01, e02, trivial⟩)
      exact Or.inr (nec_zero_th3_9_102 hV hVpsd (by rw [rV]; exact hu0)
        (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
        (by rw [rV]; exact ue01)
        (by simp only [rV, swap12_val1, swap12_val2]
            rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod)
        hsik h9V)
    · exact nec_zero_th3_9_210 hU hUpsd hu0 hu1 hu2 ue01 ue02 he12_prod hsik h9
  · rcases hc10 with ⟨i', j', k', hij', hjk', hik', _, _, _, hsjk, hsik, _, heij, h10⟩
    rcases fin3_distinct_ordered hij' hjk' hik' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ad_0001 U, ue01] at heij; exfalso; rcases heij with h | h <;> linarith
    · rw [ad_0002 U, ue02] at heij; exfalso; rcases heij with h | h <;> linarith
    · exact Or.inl (nec_zero_th3_10_102 hU hUpsd hu0 hu1 hu2 ue01 ue02 he12_prod hsjk hsik
        heij h10)
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2] at hsjk hsik heij
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1] at h10
      have h10V : (addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
          addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![2, 2, 1, 1] = 1 ∧
          (addDiag0 V ![2, 2, 0, 0] = 0 ∨ addDiag0 V ![2, 2, 0, 0] = 1) ∧
          (addDiag0 V ![1, 1, 0, 0] = 0 ∨ addDiag0 V ![1, 1, 0, 0] = 1)) ∨
        (addDiag0 V ![2, 1, 0, 0] = 0 ∧
          addDiag0 V ![2, 2, 1, 0] * addDiag0 V ![2, 1, 1, 0] * addDiag0 V ![2, 2, 2, 1] = 1 ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) ∨
        ((addDiag0 V ![2, 1, 0, 0] = -1 ∨ addDiag0 V ![2, 1, 0, 0] = 1) ∧
          addDiag0 V ![2, 2, 1, 0] = 0 ∧ addDiag0 V ![2, 1, 1, 0] = 0 ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) ∨
        (addDiag0 V ![2, 2, 1, 0] = 0 ∧ addDiag0 V ![2, 1, 0, 0] = 0 ∧
          (addDiag0 V ![2, 1, 1, 0] = -1 ∨ addDiag0 V ![2, 1, 1, 0] = 1) ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) := by
        rcases h10 with ⟨m0, m1, m2, p12, p02, p01⟩ | ⟨m0, hprod, p02, p12, p01⟩ |
            ⟨m0, m2, m1, p02, p12, p01⟩ | ⟨m2, m0, m1, p02, p12, p01⟩
        · exact Or.inl ⟨m0, m2, m1, p12, p02, p01⟩
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inl ⟨m0, hprod, p01, p12, p02⟩)
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inr (Or.inl ⟨m0, m2, m1, p01, p12, p02⟩))
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inr (Or.inr ⟨m2, m0, m1, p01, p12, p02⟩))
      exact Or.inr (nec_zero_th3_10_210 hV hVpsd (by rw [rV]; exact hu0)
        (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
        (by rw [rV]; exact ue01)
        (by simp only [rV, swap12_val1, swap12_val2]
            rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod)
        hsjk hsik heij h10V)
    · set V := U.reindex (Equiv.swap 1 2)
      have rV (a b c d : Fin 3) : V ![a, b, c, d] =
          U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        reindex_four_apply U (Equiv.swap 1 2) a b c d
      have addDiag0_swap12_V (a b c d : Fin 3) : addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
        addDiag0_swap12_eval U a b c d
      have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
      have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
      have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2] at hsjk hsik heij
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1] at h10
      have h10V : (addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
          addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![1, 1, 0, 0] = 1 ∧
          (addDiag0 V ![1, 1, 2, 2] = 0 ∨ addDiag0 V ![1, 1, 2, 2] = 1) ∧
          (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1)) ∨
        (addDiag0 V ![1, 0, 2, 2] = 0 ∧
          addDiag0 V ![1, 1, 0, 2] * addDiag0 V ![1, 0, 0, 2] * addDiag0 V ![1, 1, 1, 0] = 1 ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) ∨
        ((addDiag0 V ![1, 0, 2, 2] = -1 ∨ addDiag0 V ![1, 0, 2, 2] = 1) ∧
          addDiag0 V ![1, 1, 0, 2] = 0 ∧ addDiag0 V ![1, 0, 0, 2] = 0 ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) ∨
        (addDiag0 V ![1, 1, 0, 2] = 0 ∧ addDiag0 V ![1, 0, 2, 2] = 0 ∧
          (addDiag0 V ![1, 0, 0, 2] = -1 ∨ addDiag0 V ![1, 0, 0, 2] = 1) ∧
          addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
          addDiag0 V ![0, 0, 2, 2] = 1) := by
        rcases h10 with ⟨m0, m1, m2, p01, p12, p02⟩ | ⟨m2, hprod, p02, p12, p01⟩ |
            ⟨m2, m1, m0, p02, p12, p01⟩ | ⟨m1, m2, m0, p02, p12, p01⟩
        · exact Or.inl ⟨m0, m2, m1, p01, p12, p02⟩
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inl ⟨m2, hprod, p01, p12, p02⟩)
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inr (Or.inl ⟨m2, m1, m0, p01, p12, p02⟩))
        · rw [symm_iijj hV1 1 2] at p12
          exact Or.inr (Or.inr (Or.inr ⟨m1, m2, m0, p01, p12, p02⟩))
      exact Or.inr (nec_zero_th3_10_102 hV hVpsd (by rw [rV]; exact hu0)
        (by rw [rV]; exact hu2) (by rw [rV]; exact hu1) (by rw [rV]; exact ue02)
        (by rw [rV]; exact ue01)
        (by simp only [rV, swap12_val1, swap12_val2]
            rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, mul_comm]; exact he12_prod)
        hsjk hsik heij h10V)
    · exact Or.inl (nec_zero_th3_10_210 hU hUpsd hu0 hu1 hu2 ue01 ue02 he12_prod hsjk hsik
        heij h10)

/-- Corollary `\label{cor4}`: positive-semidefiniteness characterization for
`T ∈ \mathcal{E}_{4,3}` having one zero diagonal entry (`t_{iiii} = 0`) and two unit diagonal
entries (`t_{jjjj} = t_{kkkk} = 1`). Clause `(a_4)` is quantified over distinct indices
`(a, b, c) : Fin 3`, and clause `(i)` covers the single-edge case `t_{ijjj} = ±1` with
`t_{ikkk} = t_{jjjk} = t_{jkkk} = 0`. -/
theorem cor4 {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    (hdiag : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1) :
    T.IsPosSemidef ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1 ∧
        T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
        ((T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
            T ![j, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
                T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
             (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
                (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
             (((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
               (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
               (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1)) ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
             (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
                (T ![a, a, b, c] = -1 ∨ T ![a, a, b, c] = 1) ∧
                T ![a, b, b, c] = 0 ∧ T ![a, b, c, c] = 0 ∧
                T ![a, a, b, b] = 1 ∧ T ![a, a, c, c] = 1 ∧
                (T ![b, b, c, c] = 0 ∨ T ![b, b, c, c] = 1)))) ∨
         (T ![j, j, j, k] = 0 ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧
            T ![i, i, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
            T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] =
              T ![i, j, k, k] * T ![i, j, j, j] ∧
            (T ![i, j, k, k] * T ![i, j, j, j] = -1 ∨
              T ![i, j, k, k] * T ![i, j, j, j] = 1)) ∨
         ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
            T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
                (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
             ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, k, k] = 0 ∧
                T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
                T ![0, 0, 2, 2] = 1) ∨
             (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
                T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
         (T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
            (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
            (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
            T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧
            T ![i, i, k, k] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧
            T ![i, j, j, k] = 0 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
         ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
            (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
            T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
                T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1) ∨
             (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
                T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
         ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
            (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
            T ![i, k, k, k] = 0 ∧ T ![j, j, j, k] = 0 ∧
            T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
            (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
            T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
         ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
            T ![j, j, j, k] = T ![j, k, k, k] ∧
            ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
                T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
             ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
                T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
             (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧
                T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
                T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
                T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
                T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
         ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
            T ![j, j, j, k] = -T ![j, k, k, k] ∧
            ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
                T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
             ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
                T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
             ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
                T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
         ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
            T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                T ![i, i, j, j] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
                (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
             (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
                (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧
                T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)))) := by
  have hs := hT.isSymmetric
  constructor
  · intro hpsd
    rcases hdiag with ⟨i, j, k, hij, hjk, hik, hi, hj, hk⟩
    have di : T (fun _ ↦ i) = 0 := by rw [← diag_eq_apply_const T i]; exact hi
    obtain ⟨h01, _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd (j := j) di
    obtain ⟨h02, _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd (j := k) di
    let σ := permFin3 i j k hij hjk hik
    let U := T.reindex σ
    have hU : InSetE U := hT.reindex σ
    have hUpsd : U.IsPosSemidef := (CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd
    have r4 : ∀ a b c d : Fin 3, U ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] :=
      reindex_four_apply T σ
    have hu0 : U ![0, 0, 0, 0] = 0 := by rw [r4, permFin3_zero]; exact hi
    have hu1 : U ![1, 1, 1, 1] = 1 := by rw [r4, permFin3_one]; exact hj
    have hu2 : U ![2, 2, 2, 2] = 1 := by rw [r4, permFin3_two]; exact hk
    have ue01 : U ![0, 0, 0, 1] = 0 := by rw [r4, permFin3_zero, permFin3_one]; exact h01
    have ue02 : U ![0, 0, 0, 2] = 0 := by rw [r4, permFin3_zero, permFin3_two]; exact h02
    have hbody : Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
      rcases hU.entry_mem ![1, 1, 1, 2] with a | a | a <;>
        rcases hU.entry_mem ![1, 2, 2, 2] with b | b | b
      · exact cor4_nec_one_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact nec_zero_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact cor4_nec_neg_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact nec_zero_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact nec_zero_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact nec_zero_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact cor4_nec_neg_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact nec_zero_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
      · exact cor4_nec_one_prod hU hUpsd hu0 hu1 hu2 ue01 ue02 (by rw [a, b]; norm_num)
    rcases hbody with hUbody | hVbody
    · exact ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02,
        (cor4Body_iff T i j k).mp (cor4Body_of_reindex hs hij hjk hik hUbody)⟩
    · rw [swap12_reindex T hij hjk hik] at hVbody
      exact ⟨i, k, j, hik, hjk.symm, hij, hi, hk, hj, h02, h01,
        (cor4Body_iff T i k j).mp (cor4Body_of_reindex hs hik hjk.symm hij hVbody)⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02,
        ⟨h10, h12, h20, h21, ha⟩ | ⟨h12, p01, p12, p02, m0, m1, heq, hpm⟩ |
        ⟨h21, h10, h12, h20, hc⟩ | ⟨h10, h12, h20, h21, heq, p02, p12, m0, m1, p01⟩ |
        ⟨h10, h20, h12, h21, he⟩ | ⟨h10, h21, h20, h12, z0, z1, z2, p02, p01, p12⟩ |
        ⟨h12, heq12, hg⟩ | ⟨h12, heq12, hh⟩ | ⟨h10, h20, h12, h21, hi_sub⟩⟩
    · exact cor4_suff_a hT hij hjk hik hi hj hk h01 h02 h10 h12 h20 h21 ha
    · exact cor4_suff_b hT hij hjk hik hi hj hk h01 h02 h12 p01 p12 p02 m0 m1 heq hpm
    · exact cor4_suff_c hT hij hjk hik hi hj hk h01 h02 h10 h12 h20 h21 hc
    · exact cor4_suff_d hT hij hjk hik hi hj hk h01 h02 h10 h12 h20 h21 heq p02 p12 m0 m1 p01
    · exact cor4_suff_e hT hij hjk hik hi hj hk h01 h02 h10 h20 h12 h21 he
    · exact cor4_suff_f hT hij hjk hik hi hj hk h01 h02 h10 h21 h20 h12 z0 z1 z2 p02 p01 p12
    · exact cor4_suff_g hT hij hjk hik hi hj hk h01 h02 h12 heq12 hg
    · exact cor4_suff_h hT hij hjk hik hi hj hk h01 h02 h12 heq12 hh
    · exact cor4_suff_i hT hij hjk hik hi hj hk h01 h02 h10 h20 h12 h21 hi_sub

end Papers.arxiv_2503_03127
