module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2501_16233.Boxicity
public import Papers.arxiv_2501_16233.ProductGraphs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lower Bounds on Boxicity and Cubicity of $\mathrm{TCC}(m_1, \dots, m_d)$

This module formalizes Section 4 and the lower-bound results of L. Sunil Chandran and Jinia Ghosh,
*"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)), establishing lower bounds on the
boxicity and cubicity of $\mathrm{TCC}(m_1, \dots, m_d)$ and $\mathrm{TC}(H_s)$:

1. Universal-vertex join decomposition of $\mathrm{TC}(H_s)$ and invariance
   $\mathrm{box}(\mathrm{TC}(H_s)) = \mathrm{box}(\mathrm{TC}^*(H_s))$;
2. $k$-lifted truncated hypercubes $\Gamma_s(k)$ and their isomorphism to $\mathrm{TC}^*(H_s)$;
3. Vertex-disjoint induced subgraphs $\Upsilon_d(j)$ and $\Upsilon_{d-l}(m_l + j)$ in
   $\mathrm{TCC}(m_1, \dots, m_d)$, pairwise componentwise dominance, and complete joins;
4. The general join lower bound for $\mathrm{box}(\mathrm{TCC}(m_1, \dots, m_d))$ and the exact
   strong-induction lower bound $s - 1 \le \mathrm{box}(\mathrm{TC}^*(H_s))$;
5. The crown graph $K_{s,s} - M$ (`SimpleGraph.crownGraph s`), its induced embedding into
   $\mathrm{TC}(H_s)$ for $s \ge 3$, and $\lceil s / 2 \rceil \le \mathrm{box}(\mathrm{TC}(H_s))$
   for $s \ge 2$;
6. Substitution and Abel summation yielding both the parity-dependent lower bounds (`d = 2`, odd
   `d ≥ 3`, even `d ≥ 3`) and the strengthened full-prefix sum lower bound
   $\sum_{i=1}^{d-1} m_i \le \mathrm{box}(\mathrm{TCC}(m_1, \dots, m_d))$.

## Main declarations

- **Universal-vertex decomposition of $\mathrm{TC}(H_s)$**:
  `Papers.arxiv_2501_16233.tcHypercubeIsoJoinTop`,
  `Papers.arxiv_2501_16233.boxicity_tcHypercube_eq_boxicity_tcTruncHypercube`.
- **$k$-lifted hypercubes $\Gamma_s(k)$**:
  `Papers.arxiv_2501_16233.LiftedHypercubeVertex`,
  `Papers.arxiv_2501_16233.liftedHypercube`,
  `Papers.arxiv_2501_16233.liftedHypercubeIsoTcTrunc`,
  `Papers.arxiv_2501_16233.boxicity_liftedHypercube`.
- **Induced lifted-hypercube blocks $\Upsilon_d(j)$ and $\Upsilon_{d-l}(m_l + j)$**:
  `Papers.arxiv_2501_16233.prevVal`, `Papers.arxiv_2501_16233.upsilonSet`,
  `Papers.arxiv_2501_16233.upsilonTopSet`, `Papers.arxiv_2501_16233.upsilonTailSet`,
  `Papers.arxiv_2501_16233.upsilonInduceIsoLiftedHypercube`,
  `Papers.arxiv_2501_16233.upsilonInduceIsoTcTrunc`,
  `Papers.arxiv_2501_16233.upsilonTopInduceIsoTcTrunc`,
  `Papers.arxiv_2501_16233.upsilonSet_le_of_lex`,
  `Papers.arxiv_2501_16233.upsilonSet_lt_of_lex`,
  `Papers.arxiv_2501_16233.disjoint_upsilonSet`,
  `Papers.arxiv_2501_16233.tccGraph_adj_of_mem_upsilonSet`,
  `Papers.arxiv_2501_16233.upsilonInduceUnionIsoJoin`,
  `Papers.arxiv_2501_16233.upsilon_induce_union_iso_join`.
- **General lower bound and exact lower bound on $\mathrm{TC}^*(H_s)$**:
  `Papers.arxiv_2501_16233.general_lower_bound_tccGraph`,
  `Papers.arxiv_2501_16233.sub_one_le_boxicity_tcTruncHypercube`,
  `Papers.arxiv_2501_16233.sub_one_le_boxicity_tcHypercube`.
- **Crown graph and hypercube boxicity lower bound**:
  `Papers.arxiv_2501_16233.crownGraphEmbeddingTcHypercube`,
  `Papers.arxiv_2501_16233.div_two_le_boxicity_crownGraph`,
  `Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_tcHypercube`,
  `Papers.arxiv_2501_16233.nat_ceil_div_two_le_boxicity_tcHypercube`.
- **Main lower bounds for $\mathrm{TCC}(m_1, \dots, m_d)$**:
  `Papers.arxiv_2501_16233.eq3_lower_bound_tccGraph`,
  `Papers.arxiv_2501_16233.eq3_ceil_lower_bound_tccGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_two`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_odd`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_even`,
  `Papers.arxiv_2501_16233.sum_init_le_boxicity_tccGraph`.
- **Benchmark non-vacuity witnesses**:
  `Papers.arxiv_2501_16233.two_le_boxicity_tcHypercube_three`,
  `Papers.arxiv_2501_16233.four_le_boxicity_tccGraph_one_three_four`,
  `Papers.arxiv_2501_16233.eight_le_boxicity_tccGraph_two_three_five_seven`,
  `Papers.arxiv_2501_16233.ten_le_boxicity_tccGraph_two_three_five_seven`.

## Source correspondence

Anchored to `main.tex` (lines 305–311, 442–465, and 614–769):
- Universal-vertex observation (lines 305–309):
  `tcHypercubeIsoJoinTop`, `boxicity_tcHypercube_eq_boxicity_tcTruncHypercube`,
  `sub_one_le_boxicity_tcTruncHypercube`, `sub_one_le_boxicity_tcHypercube`.
- `\label{iso to hypercube}` (lines 632–645):
  `LiftedHypercubeVertex`, `liftedHypercube`, `liftedHypercubeIsoTcTrunc`,
  `boxicity_liftedHypercube`.
- `\label{induced subgraph is a join}` & `\label{eq 2}` (lines 651–696):
  `prevVal`, `upsilonSet`, `upsilonTopSet`, `upsilonTailSet`,
  `upsilonInduceIsoLiftedHypercube`, `upsilonInduceIsoTcTrunc`, `upsilonTopInduceIsoTcTrunc`,
  `disjoint_upsilonSet`, `upsilonSet_le_of_lex`, `upsilonSet_lt_of_lex`,
  `tccGraph_adj_of_mem_upsilonSet`, `upsilonInduceUnionIsoJoin`, `upsilon_induce_union_iso_join`.
- `\label{general formula for lower bound}` (lines 699–703): `general_lower_bound_tccGraph`.
- `\label{lower bound for boxicity of hypercube}` (lines 722–747):
  `crownGraphEmbeddingTcHypercube`, `div_two_le_boxicity_crownGraph`,
  `ceil_div_two_le_boxicity_tcHypercube`, `nat_ceil_div_two_le_boxicity_tcHypercube`.
- `\label{eq3}` (lines 755–757) and `\label{lower bound}` / `\label{eq1}` (lines 442–461,
  758–767): `eq3_lower_bound_tccGraph`, `eq3_ceil_lower_bound_tccGraph`,
  `theorem_two_lower_bound_two`, `theorem_two_lower_bound_odd`, `theorem_two_lower_bound_even`,
  `sum_init_le_boxicity_tccGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Papers.arxiv_2501_16233

/-! ### Universal-vertex decomposition of $\mathrm{TC}(H_s)$ -/

private lemma le_or_ge_of_not_isNonUniformTuple_fin_two {s : ℕ} {w : Fin s → Fin 2}
    (hw : ¬ IsNonUniformTuple w) (x : Fin s → Fin 2) : w ≤ x ∨ x ≤ w := by
  rw [isNonUniformTuple_fin_two_iff, not_and_or, not_ne_iff, not_ne_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl fun i ↦ Fin.zero_le (x i)
  · exact Or.inr fun i ↦ Fin.le_last (x i)

/-- Graph isomorphism decomposing $\mathrm{TC}(H_s)$ as the complete join of $\mathrm{TC}^*(H_s)$
with the complete graph on the uniform binary tuples $\{\mathbf{0}, \mathbf{1}\}$. -/
def Papers.arxiv_2501_16233.tcHypercubeIsoJoinTop (s : ℕ) :
    tcHypercube s ≃g
      (tcTruncHypercube s).join
        (⊤ : SimpleGraph {x : Fin s → Fin 2 // ¬ IsNonUniformTuple x}) where
  toFun x := if hx : IsNonUniformTuple x then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv
    | .inl ⟨x, hx⟩ => by
      dsimp only
      split_ifs with h
      · rfl
      · exact (h hx).elim
    | .inr ⟨x, hx⟩ => by
      dsimp only
      split_ifs with h
      · exact (hx h).elim
      · rfl
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    by_cases hx : IsNonUniformTuple x <;> by_cases hy : IsNonUniformTuple y
    · simp only [hx, hy, ↓reduceDIte, SimpleGraph.join_adj_inl, tcTruncHypercube_adj,
        tcHypercube_adj, ne_eq, Subtype.mk.injEq]
    · simp only [hx, hy, ↓reduceDIte, SimpleGraph.join_adj_inl_inr, tcHypercube_adj, true_iff]
      exact ⟨fun h ↦ hy (h ▸ hx), (le_or_ge_of_not_isNonUniformTuple_fin_two hy x).symm⟩
    · simp only [hx, hy, ↓reduceDIte, SimpleGraph.join_adj_inr_inl, tcHypercube_adj, true_iff]
      exact ⟨fun h ↦ hx (h ▸ hy), le_or_ge_of_not_isNonUniformTuple_fin_two hx y⟩
    · simp only [hx, hy, ↓reduceDIte, SimpleGraph.join_adj_inr, SimpleGraph.top_adj,
        tcHypercube_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun hne ↦ ⟨hne, le_or_ge_of_not_isNonUniformTuple_fin_two hx y⟩, fun h ↦ h.1⟩

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcHypercubeIsoJoinTop_symm_inl (s : ℕ)
    (x : {x : Fin s → Fin 2 // IsNonUniformTuple x}) :
    (tcHypercubeIsoJoinTop s).symm (.inl x) = x.1 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcHypercubeIsoJoinTop_symm_inr (s : ℕ)
    (x : {x : Fin s → Fin 2 // ¬ IsNonUniformTuple x}) :
    (tcHypercubeIsoJoinTop s).symm (.inr x) = x.1 := rfl

/-- Removing the universal vertices $\mathbf{0}$ and $\mathbf{1}$ from $\mathrm{TC}(H_s)$ preserves
boxicity: $\mathrm{box}(\mathrm{TC}(H_s)) = \mathrm{box}(\mathrm{TC}^*(H_s))$ for all `s : ℕ`. -/
theorem Papers.arxiv_2501_16233.boxicity_tcHypercube_eq_boxicity_tcTruncHypercube (s : ℕ) :
    boxicity (tcHypercube s) = boxicity (tcTruncHypercube s) := by
  rw [boxicity_congr (tcHypercubeIsoJoinTop s), boxicity_join, boxicity_top, add_zero]

/-! ### $k$-lifted hypercube $\Gamma_s(k)$ and isomorphism to $\mathrm{TC}^*(H_s)$ -/

/-- Vertex type $V(\Gamma_s(k))$ of the $k$-lifted truncated hypercube $\Gamma_s(k)$, consisting of
non-uniform $s$-tuples in $\{k - 1, k\}^s$. -/
def Papers.arxiv_2501_16233.LiftedHypercubeVertex (s k : ℕ) : Type :=
  {x : Fin s → ℕ // (∀ i, k - 1 ≤ x i ∧ x i ≤ k) ∧ IsNonUniformTuple x}

/-- Definitional expansion of `LiftedHypercubeVertex`. -/
theorem Papers.arxiv_2501_16233.liftedHypercubeVertex_def (s k : ℕ) :
    LiftedHypercubeVertex s k =
      {x : Fin s → ℕ // (∀ i, k - 1 ≤ x i ∧ x i ≤ k) ∧ IsNonUniformTuple x} := rfl

/-- Extensionality for `LiftedHypercubeVertex s k`. -/
@[ext]
theorem Papers.arxiv_2501_16233.liftedHypercubeVertex_ext {s k : ℕ}
    {x y : LiftedHypercubeVertex s k} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Decidable equality on `LiftedHypercubeVertex s k`. -/
instance Papers.arxiv_2501_16233.instDecidableEqLiftedHypercubeVertex (s k : ℕ) :
    DecidableEq (LiftedHypercubeVertex s k) :=
  fun x y ↦ decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm

/-- `LiftedHypercubeVertex s k` is finite since every coordinate lies in `0, ..., k`. -/
instance Papers.arxiv_2501_16233.instFiniteLiftedHypercubeVertex (s k : ℕ) :
    Finite (LiftedHypercubeVertex s k) := by
  refine Finite.of_injective
    (fun (x : LiftedHypercubeVertex s k) (i : Fin s) ↦
      (⟨x.1 i, Nat.lt_succ_of_le (x.2.1 i).2⟩ : Fin (k + 1))) fun x y hxy ↦ ?_
  ext i
  exact congrArg Fin.val (congrFun hxy i)

/-- The $k$-lifted truncated hypercube $\Gamma_s(k)$, in which two vertices are adjacent if and
only if one strictly precedes the other in the componentwise order on `Fin s → ℕ`. -/
def Papers.arxiv_2501_16233.liftedHypercube (s k : ℕ) :
    SimpleGraph (LiftedHypercubeVertex s k) where
  Adj x y := x.1 < y.1 ∨ y.1 < x.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (lt_irrefl x.1) (lt_irrefl x.1)⟩

/-- Definitional expansion of `liftedHypercube`. -/
theorem Papers.arxiv_2501_16233.liftedHypercube_def (s k : ℕ) :
    liftedHypercube s k =
      { Adj := fun x y ↦ x.1 < y.1 ∨ y.1 < x.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ h.elim (lt_irrefl x.1) (lt_irrefl x.1)⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.liftedHypercube_adj {s k : ℕ}
    {x y : LiftedHypercubeVertex s k} :
    (liftedHypercube s k).Adj x y ↔ x.1 < y.1 ∨ y.1 < x.1 := Iff.rfl

/-- Weak-order characterization of adjacency in `liftedHypercube s k`. -/
theorem Papers.arxiv_2501_16233.liftedHypercube_adj_iff_le {s k : ℕ}
    {x y : LiftedHypercubeVertex s k} :
    (liftedHypercube s k).Adj x y ↔ x ≠ y ∧ (x.1 ≤ y.1 ∨ y.1 ≤ x.1) := by
  rw [liftedHypercube_adj, lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · rintro (⟨hle, hne⟩ | ⟨hle, hne⟩)
    · exact ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inl hle⟩
    · exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, Or.inr hle⟩
  · rintro ⟨hne, hle | hle⟩
    · exact Or.inl ⟨hle, fun h ↦ hne (liftedHypercubeVertex_ext h)⟩
    · exact Or.inr ⟨hle, fun h ↦ hne (liftedHypercubeVertex_ext h).symm⟩

/-- Decidable adjacency on `liftedHypercube s k`. -/
instance Papers.arxiv_2501_16233.instDecidableRelLiftedHypercubeAdj (s k : ℕ) :
    DecidableRel (liftedHypercube s k).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x.1 ≤ y.1 ∨ y.1 ≤ x.1)) liftedHypercube_adj_iff_le.symm

/-- Graph isomorphism $\Gamma_s(k) \simeq_g \mathrm{TC}^*(H_s)$ for every `s : ℕ` and `1 ≤ k`,
translating each coordinate by `k - 1`. -/
def Papers.arxiv_2501_16233.liftedHypercubeIsoTcTrunc (s k : ℕ) (hk : 1 ≤ k) :
    liftedHypercube s k ≃g tcTruncHypercube s :=
  let toFun : LiftedHypercubeVertex s k → {z : Fin s → Fin 2 // IsNonUniformTuple z} :=
    fun x ↦ ⟨fun i ↦ ⟨x.1 i - (k - 1), by have := (x.2.1 i).2; omega⟩, by
      obtain ⟨i, j, hij⟩ := isNonUniformTuple_iff.mp x.2.2
      refine isNonUniformTuple_iff.mpr ⟨i, j, fun h ↦ hij ?_⟩
      have hval := congrArg Fin.val h; dsimp only at hval
      have hi := (x.2.1 i).1; have hj := (x.2.1 j).1; omega⟩
  let invFun : {z : Fin s → Fin 2 // IsNonUniformTuple z} → LiftedHypercubeVertex s k :=
    fun y ↦ ⟨fun i ↦ k - 1 + (y.1 i : ℕ), ⟨fun i ↦ by
        dsimp only; have hyi := (y.1 i).2; omega, by
      obtain ⟨i, j, hij⟩ := isNonUniformTuple_iff.mp y.2
      exact isNonUniformTuple_iff.mpr ⟨i, j, fun h ↦ hij (Fin.ext (by omega))⟩⟩⟩
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    ext i; dsimp only [toFun, invFun]; have hi := (x.2.1 i).1; omega
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := fun y ↦ Subtype.ext <| funext fun i ↦ Fin.ext <| by
      change k - 1 + (y.1 i : ℕ) - (k - 1) = (y.1 i : ℕ); omega
    map_rel_iff' := fun {x y} ↦ by
      change (tcTruncHypercube s).Adj (toFun x) (toFun y) ↔ (liftedHypercube s k).Adj x y
      rw [tcTruncHypercube_adj, liftedHypercube_adj_iff_le]
      have hle : ∀ u v : LiftedHypercubeVertex s k,
          (toFun u).1 ≤ (toFun v).1 ↔ u.1 ≤ v.1 := fun u v ↦ by
        rw [Pi.le_def, Pi.le_def]
        refine forall_congr' fun i ↦ ?_
        rw [Fin.le_def]; dsimp only [toFun]
        have hu := (u.2.1 i).1; have hv := (v.2.1 i).1; omega
      exact and_congr hleft.injective.ne_iff (or_congr (hle x y) (hle y x)) }

@[simp, grind =]
theorem Papers.arxiv_2501_16233.liftedHypercubeIsoTcTrunc_apply (s k : ℕ) (hk : 1 ≤ k)
    (x : LiftedHypercubeVertex s k) (i : Fin s) :
    ((liftedHypercubeIsoTcTrunc s k hk x).1 i : ℕ) = x.1 i - (k - 1) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.liftedHypercubeIsoTcTrunc_symm_apply (s k : ℕ) (hk : 1 ≤ k)
    (y : {y : Fin s → Fin 2 // IsNonUniformTuple y}) (i : Fin s) :
    ((liftedHypercubeIsoTcTrunc s k hk).symm y).1 i = k - 1 + (y.1 i : ℕ) := rfl

/-- Boxicity of $\Gamma_s(k)$ equals boxicity of $\mathrm{TC}^*(H_s)$ for `1 ≤ k`. -/
theorem Papers.arxiv_2501_16233.boxicity_liftedHypercube (s k : ℕ) (hk : 1 ≤ k) :
    boxicity (liftedHypercube s k) = boxicity (tcTruncHypercube s) :=
  boxicity_congr (liftedHypercubeIsoTcTrunc s k hk)

/-! ### Induced subgraphs $\Upsilon_d(j)$ and $\Upsilon_{d-l}(m_l + j)$, disjointness, and joins -/

/-- Base offset preceding block `l` of `m : Fin d → ℕ`: `0` when `l = 0`, and `m ⟨l - 1, _⟩`
when `1 ≤ l` and `l - 1 < d`. -/
def Papers.arxiv_2501_16233.prevVal {d : ℕ} (m : Fin d → ℕ) (l : ℕ) : ℕ :=
  if l = 0 then 0 else if h : l - 1 < d then m ⟨l - 1, h⟩ else 0

/-- Definitional expansion of `prevVal`. -/
theorem Papers.arxiv_2501_16233.prevVal_def {d : ℕ} (m : Fin d → ℕ) (l : ℕ) :
    prevVal m l = if l = 0 then 0 else if h : l - 1 < d then m ⟨l - 1, h⟩ else 0 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.prevVal_zero {d : ℕ} (m : Fin d → ℕ) :
    prevVal m 0 = 0 := rfl

/-- Evaluation of `prevVal m l` for `1 ≤ l` and `l - 1 < d`. -/
theorem Papers.arxiv_2501_16233.prevVal_of_pos {d : ℕ} (m : Fin d → ℕ) {l : ℕ}
    (hl : 1 ≤ l) (hlt : l - 1 < d) : prevVal m l = m ⟨l - 1, hlt⟩ := by
  have hne : l ≠ 0 := by omega
  simp [prevVal_def, hne, hlt]

/-- Unified vertex set `upsilonSet m l j` in `tccGraph m`, representing $V(\Upsilon_d(j))$ when
`l = 0` and $V(\Upsilon_{d-l}(m_l + j))$ when `1 ≤ l ≤ d - 2`. -/
def Papers.arxiv_2501_16233.upsilonSet {d : ℕ} (m : Fin d → ℕ) (l j : ℕ) :
    Set (∀ i : Fin d, Fin (m i + 1)) :=
  {x | (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
    (∀ i : Fin d, l ≤ (i : ℕ) →
      prevVal m l + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ prevVal m l + j) ∧
    ∃ i₁ i₂ : Fin d, l ≤ (i₁ : ℕ) ∧ l ≤ (i₂ : ℕ) ∧ (x i₁ : ℕ) ≠ (x i₂ : ℕ)}

/-- Definitional expansion of `upsilonSet`. -/
theorem Papers.arxiv_2501_16233.upsilonSet_def {d : ℕ} (m : Fin d → ℕ) (l j : ℕ) :
    upsilonSet m l j =
      {x | (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
        (∀ i : Fin d, l ≤ (i : ℕ) →
          prevVal m l + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ prevVal m l + j) ∧
        ∃ i₁ i₂ : Fin d, l ≤ (i₁ : ℕ) ∧ l ≤ (i₂ : ℕ) ∧ (x i₁ : ℕ) ≠ (x i₂ : ℕ)} := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.mem_upsilonSet_iff {d : ℕ} {m : Fin d → ℕ} {l j : ℕ}
    {x : ∀ i : Fin d, Fin (m i + 1)} :
    x ∈ upsilonSet m l j ↔
      (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
      (∀ i : Fin d, l ≤ (i : ℕ) →
        prevVal m l + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ prevVal m l + j) ∧
      ∃ i₁ i₂ : Fin d, l ≤ (i₁ : ℕ) ∧ l ≤ (i₂ : ℕ) ∧ (x i₁ : ℕ) ≠ (x i₂ : ℕ) := Iff.rfl

/-- Explicit vertex set $V(\Upsilon_d(j))$ of `tccGraph m`, consisting of non-uniform tuples whose
coordinates lie in `{j - 1, j}`. -/
def Papers.arxiv_2501_16233.upsilonTopSet {d : ℕ} (m : Fin d → ℕ) (j : ℕ) :
    Set (∀ i : Fin d, Fin (m i + 1)) :=
  {x | (∀ i : Fin d, j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ j) ∧
    IsNonUniformTuple (fun i : Fin d ↦ (x i : ℕ))}

/-- Definitional expansion of `upsilonTopSet`. -/
theorem Papers.arxiv_2501_16233.upsilonTopSet_def {d : ℕ} (m : Fin d → ℕ) (j : ℕ) :
    upsilonTopSet m j =
      {x | (∀ i : Fin d, j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ j) ∧
        IsNonUniformTuple (fun i : Fin d ↦ (x i : ℕ))} := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.mem_upsilonTopSet_iff {d : ℕ} {m : Fin d → ℕ} {j : ℕ}
    {x : ∀ i : Fin d, Fin (m i + 1)} :
    x ∈ upsilonTopSet m j ↔
      (∀ i : Fin d, j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ j) ∧
      IsNonUniformTuple (fun i : Fin d ↦ (x i : ℕ)) := Iff.rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonSet_zero {d : ℕ} (m : Fin d → ℕ) (j : ℕ) :
    upsilonSet m 0 j = upsilonTopSet m j := by
  ext x
  simp [upsilonSet_def, upsilonTopSet_def, isNonUniformTuple_iff]

/-- Explicit tail vertex set $V(\Upsilon_{d-l}(m_l + j))$ of `tccGraph m` for `1 ≤ l` and
`hlt : l - 1 < d`. -/
def Papers.arxiv_2501_16233.upsilonTailSet {d : ℕ} (m : Fin d → ℕ) (l : ℕ) (hlt : l - 1 < d)
    (j : ℕ) : Set (∀ i : Fin d, Fin (m i + 1)) :=
  {x | (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
    (∀ i : Fin d, l ≤ (i : ℕ) →
      m ⟨l - 1, hlt⟩ + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ m ⟨l - 1, hlt⟩ + j) ∧
    IsNonUniformTuple (fun t : Fin (d - l) ↦ (x ⟨l + t.1, by omega⟩ : ℕ))}

/-- Definitional expansion of `upsilonTailSet`. -/
theorem Papers.arxiv_2501_16233.upsilonTailSet_def {d : ℕ} (m : Fin d → ℕ) (l : ℕ)
    (hlt : l - 1 < d) (j : ℕ) :
    upsilonTailSet m l hlt j =
      {x | (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
        (∀ i : Fin d, l ≤ (i : ℕ) →
          m ⟨l - 1, hlt⟩ + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ m ⟨l - 1, hlt⟩ + j) ∧
        IsNonUniformTuple (fun t : Fin (d - l) ↦ (x ⟨l + t.1, by omega⟩ : ℕ))} := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.mem_upsilonTailSet_iff {d : ℕ} {m : Fin d → ℕ} {l : ℕ}
    {hlt : l - 1 < d} {j : ℕ} {x : ∀ i : Fin d, Fin (m i + 1)} :
    x ∈ upsilonTailSet m l hlt j ↔
      (∀ i : Fin d, (i : ℕ) < l → (x i : ℕ) = m i) ∧
      (∀ i : Fin d, l ≤ (i : ℕ) →
        m ⟨l - 1, hlt⟩ + j - 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ m ⟨l - 1, hlt⟩ + j) ∧
      IsNonUniformTuple (fun t : Fin (d - l) ↦ (x ⟨l + t.1, by omega⟩ : ℕ)) := Iff.rfl

/-- For `1 ≤ l` with `hlt : l - 1 < d`, `upsilonSet m l j` coincides with `upsilonTailSet`. -/
theorem Papers.arxiv_2501_16233.upsilonSet_eq_upsilonTailSet {d : ℕ} (m : Fin d → ℕ)
    {l : ℕ} (hl : 1 ≤ l) (hlt : l - 1 < d) (j : ℕ) :
    upsilonSet m l j = upsilonTailSet m l hlt j := by
  ext x
  rw [mem_upsilonSet_iff, mem_upsilonTailSet_iff, prevVal_of_pos m hl hlt, isNonUniformTuple_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, hi₁, hi₂, hne⟩
    refine ⟨⟨(i₁ : ℕ) - l, by omega⟩, ⟨(i₂ : ℕ) - l, by omega⟩, ?_⟩
    dsimp only
    have h1 : (⟨l + ((i₁ : ℕ) - l), by omega⟩ : Fin d) = i₁ := Fin.ext (by dsimp; omega)
    have h2 : (⟨l + ((i₂ : ℕ) - l), by omega⟩ : Fin d) = i₂ := Fin.ext (by dsimp; omega)
    rw [congrArg (fun k ↦ (x k : ℕ)) h1, congrArg (fun k ↦ (x k : ℕ)) h2]
    exact hne
  · rintro ⟨t₁, t₂, hne⟩
    exact ⟨⟨l + t₁.1, by omega⟩, ⟨l + t₂.1, by omega⟩,
      Nat.le_add_right l t₁.1, Nat.le_add_right l t₂.1, hne⟩

private lemma prevVal_le_of_monotone {d : ℕ} {m : Fin d → ℕ} (hm : Monotone m) {l : ℕ}
    (hl : l < d) : prevVal m l ≤ m ⟨l, hl⟩ := by
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · simp
  · rw [prevVal_of_pos m hpos (by omega)]
    exact hm (Fin.le_def.mpr (by dsimp; omega))

/-- Graph isomorphism between the subgraph of `tccGraph m` induced by `upsilonSet m l j` and
`liftedHypercube (d - l) (prevVal m l + j)`. -/
def Papers.arxiv_2501_16233.upsilonInduceIsoLiftedHypercube {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l j : ℕ} (hl : l < d)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l) :
    (tccGraph m).induce (upsilonSet m l j) ≃g liftedHypercube (d - l) (prevVal m l + j) :=
  let toFun : upsilonSet m l j → LiftedHypercubeVertex (d - l) (prevVal m l + j) :=
    fun x ↦ ⟨fun t ↦ (x.1 ⟨l + t.1, by omega⟩ : ℕ),
      ⟨fun t ↦ (mem_upsilonSet_iff.mp x.2).2.1 ⟨l + t.1, by omega⟩ (Nat.le_add_right l t.1), by
        obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := (mem_upsilonSet_iff.mp x.2).2.2
        refine isNonUniformTuple_iff.mpr ⟨⟨(i₁ : ℕ) - l, by omega⟩, ⟨(i₂ : ℕ) - l, by omega⟩, ?_⟩
        dsimp only
        have h1 : (⟨l + ((i₁ : ℕ) - l), by omega⟩ : Fin d) = i₁ := Fin.ext (by dsimp; omega)
        have h2 : (⟨l + ((i₂ : ℕ) - l), by omega⟩ : Fin d) = i₂ := Fin.ext (by dsimp; omega)
        rw [congrArg (fun k ↦ (x.1 k : ℕ)) h1, congrArg (fun k ↦ (x.1 k : ℕ)) h2]
        exact hne⟩⟩
  let invFun : LiftedHypercubeVertex (d - l) (prevVal m l + j) → upsilonSet m l j :=
    fun y ↦ ⟨fun i ↦
      if hi : (i : ℕ) < l then ⟨m i, Nat.lt_succ_self (m i)⟩
      else ⟨y.1 ⟨(i : ℕ) - l, by omega⟩, by
        have hy_ub := (y.2.1 ⟨(i : ℕ) - l, by omega⟩).2
        have hprev := prevVal_le_of_monotone hm hl
        have hmi : m ⟨l, hl⟩ ≤ m i :=
          hm (show (⟨l, hl⟩ : Fin d) ≤ i by simp [Fin.le_def]; omega)
        omega⟩, by
      refine ⟨fun i hi ↦ by simp [hi], fun i hi ↦ ?_, ?_⟩
      · have hnot : ¬ (i : ℕ) < l := by omega
        simp only [hnot, ↓reduceDIte]
        exact y.2.1 ⟨(i : ℕ) - l, by omega⟩
      · obtain ⟨t₁, t₂, hne⟩ := isNonUniformTuple_iff.mp y.2.2
        refine ⟨⟨l + t₁.1, by omega⟩, ⟨l + t₂.1, by omega⟩,
          Nat.le_add_right l t₁.1, Nat.le_add_right l t₂.1, ?_⟩
        have hn1 : ¬ l + t₁.1 < l := by omega
        have hn2 : ¬ l + t₂.1 < l := by omega
        have he1 : (⟨l + t₁.1 - l, by omega⟩ : Fin (d - l)) = t₁ := Fin.ext (by dsimp; omega)
        have he2 : (⟨l + t₂.1 - l, by omega⟩ : Fin (d - l)) = t₂ := Fin.ext (by dsimp; omega)
        simpa only [hn1, hn2, ↓reduceDIte, he1, he2] using hne⟩
  have hleft : Function.LeftInverse invFun toFun := fun x ↦
    Subtype.ext <| funext fun i ↦ Fin.ext <| by
      dsimp only [toFun, invFun]
      split_ifs with hi
      · exact ((mem_upsilonSet_iff.mp x.2).1 i hi).symm
      · exact congrArg (fun k ↦ (x.1 k : ℕ)) (Fin.ext (by dsimp; omega))
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := fun y ↦ liftedHypercubeVertex_ext <| funext fun t ↦ by
      dsimp only [toFun, invFun]
      have hn : ¬ l + t.1 < l := by omega
      simp only [hn, ↓reduceDIte]
      exact congrArg y.1 (Fin.ext (by dsimp; omega))
    map_rel_iff' := fun {x₁ x₂} ↦ by
      change (liftedHypercube (d - l) (prevVal m l + j)).Adj (toFun x₁) (toFun x₂) ↔
        ((tccGraph m).induce (upsilonSet m l j)).Adj x₁ x₂
      rw [liftedHypercube_adj_iff_le, SimpleGraph.induce_adj, tccGraph_adj]
      have hle : ∀ u v : upsilonSet m l j, (toFun u).1 ≤ (toFun v).1 ↔ u.1 ≤ v.1 := fun u v ↦ by
        rw [Pi.le_def, Pi.le_def]
        refine ⟨fun h i ↦ ?_, fun h t ↦ h ⟨l + t.1, by omega⟩⟩
        by_cases hi : (i : ℕ) < l
        · rw [Fin.le_def, (mem_upsilonSet_iff.mp u.2).1 i hi, (mem_upsilonSet_iff.mp v.2).1 i hi]
        · have ht := h ⟨(i : ℕ) - l, by omega⟩
          dsimp only [toFun] at ht
          have he : (⟨l + ((i : ℕ) - l), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          rw [Fin.le_def, ← congrArg (fun k ↦ (u.1 k : ℕ)) he, ← congrArg (fun k ↦ (v.1 k : ℕ)) he]
          exact ht
      exact and_congr (hleft.injective.ne_iff.trans Subtype.ext_iff.not)
        (or_congr (hle x₁ x₂) (hle x₂ x₁)) }

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceIsoLiftedHypercube_apply {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l j : ℕ} (hl : l < d)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l) (x : upsilonSet m l j) (t : Fin (d - l)) :
    (upsilonInduceIsoLiftedHypercube hm hl hj2 x).1 t = (x.1 ⟨l + t.1, by omega⟩ : ℕ) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceIsoLiftedHypercube_symm_apply_lt {d : ℕ}
    {m : Fin d → ℕ} (hm : Monotone m) {l j : ℕ} (hl : l < d)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l)
    (y : LiftedHypercubeVertex (d - l) (prevVal m l + j)) {i : Fin d} (hi : (i : ℕ) < l) :
    (((upsilonInduceIsoLiftedHypercube hm hl hj2).symm y).1 i : ℕ) = m i := by
  change (if h : (i : ℕ) < l then (⟨m i, _⟩ : Fin (m i + 1)) else _).val = m i
  simp [hi]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceIsoLiftedHypercube_symm_apply_ge {d : ℕ}
    {m : Fin d → ℕ} (hm : Monotone m) {l j : ℕ} (hl : l < d)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l)
    (y : LiftedHypercubeVertex (d - l) (prevVal m l + j)) {i : Fin d} (hi : l ≤ (i : ℕ)) :
    (((upsilonInduceIsoLiftedHypercube hm hl hj2).symm y).1 i : ℕ) =
      y.1 ⟨(i : ℕ) - l, by omega⟩ := by
  have hnot : ¬ (i : ℕ) < l := by omega
  change (if h : (i : ℕ) < l then _
    else (⟨y.1 ⟨(i : ℕ) - l, by omega⟩, _⟩ : Fin (m i + 1))).val = _
  simp [hnot]

/-- Graph isomorphism between `(tccGraph m).induce (upsilonSet m l j)` and
`tcTruncHypercube (d - l)`. -/
def Papers.arxiv_2501_16233.upsilonInduceIsoTcTrunc {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l j : ℕ} (hl : l < d) (hj1 : 1 ≤ j)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l) :
    (tccGraph m).induce (upsilonSet m l j) ≃g tcTruncHypercube (d - l) :=
  (upsilonInduceIsoLiftedHypercube hm hl hj2).trans
    (liftedHypercubeIsoTcTrunc (d - l) (prevVal m l + j) (by omega))

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceIsoTcTrunc_apply {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l j : ℕ} (hl : l < d) (hj1 : 1 ≤ j)
    (hj2 : j ≤ m ⟨l, hl⟩ - prevVal m l) (x : upsilonSet m l j) (t : Fin (d - l)) :
    ((upsilonInduceIsoTcTrunc hm hl hj1 hj2 x).1 t : ℕ) =
      (x.1 ⟨l + t.1, by omega⟩ : ℕ) - (prevVal m l + j - 1) := rfl

/-- Specialization of `upsilonInduceIsoTcTrunc` to `l = 0`:
`(tccGraph m).induce (upsilonTopSet m j)` is isomorphic to `tcTruncHypercube d` for
`1 ≤ j ≤ m ⟨0, hd⟩`. -/
def Papers.arxiv_2501_16233.upsilonTopInduceIsoTcTrunc {d : ℕ} (hd : 0 < d) {m : Fin d → ℕ}
    (hm : Monotone m) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ m ⟨0, hd⟩) :
    (tccGraph m).induce (upsilonTopSet m j) ≃g tcTruncHypercube d :=
  ({ toEquiv := Equiv.subtypeEquivRight fun x ↦ by rw [upsilonSet_zero]
     map_rel_iff' := Iff.rfl } :
      (tccGraph m).induce (upsilonTopSet m j) ≃g (tccGraph m).induce (upsilonSet m 0 j)).trans
    (upsilonInduceIsoTcTrunc hm hd hj1 (by simpa using hj2))

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonTopInduceIsoTcTrunc_apply {d : ℕ} (hd : 0 < d)
    {m : Fin d → ℕ} (hm : Monotone m) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ m ⟨0, hd⟩)
    (x : upsilonTopSet m j) (t : Fin d) :
    ((upsilonTopInduceIsoTcTrunc hd hm hj1 hj2 x).1 t : ℕ) = (x.1 t : ℕ) - (j - 1) := by
  change (x.1 ⟨0 + t.1, _⟩ : ℕ) - (0 + j - 1) = (x.1 t : ℕ) - (j - 1)
  have ht : (⟨0 + t.1, by omega⟩ : Fin d) = t := Fin.ext (Nat.zero_add t.1)
  rw [congrArg (fun k ↦ (x.1 k : ℕ)) ht, Nat.zero_add]

/-- Componentwise order dominance between distinct blocks: if `(l₁, j₁)` strictly precedes
`(l₂, j₂)` lexicographically, then every `x ∈ upsilonSet m l₁ j₁` and `y ∈ upsilonSet m l₂ j₂`
satisfy `x ≤ y`. -/
theorem Papers.arxiv_2501_16233.upsilonSet_le_of_lex {d : ℕ} {m : Fin d → ℕ} (hm : Monotone m)
    {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁ : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁) (hj₂1 : 1 ≤ j₂)
    (hlex : l₁ < l₂ ∨ l₁ = l₂ ∧ j₁ < j₂)
    {x y : ∀ i : Fin d, Fin (m i + 1)} (hx : x ∈ upsilonSet m l₁ j₁)
    (hy : y ∈ upsilonSet m l₂ j₂) : x ≤ y := by
  intro i
  rw [Fin.le_def]
  rcases hlex with hlt | ⟨rfl, hjlt⟩
  · by_cases hi₁ : (i : ℕ) < l₁
    · rw [hx.1 i hi₁, hy.1 i (by omega)]
    · by_cases hi₂ : (i : ℕ) < l₂
      · rw [hy.1 i hi₂]; exact Nat.lt_succ_iff.mp (x i).2
      · have hx_ub := (hx.2.1 i (by omega)).2
        have hy_lb := (hy.2.1 i (by omega)).1
        have hprev₁ := prevVal_le_of_monotone hm hl₁
        have hmono : m ⟨l₁, hl₁⟩ ≤ m ⟨l₂ - 1, by omega⟩ :=
          hm (show (⟨l₁, hl₁⟩ : Fin d) ≤ ⟨l₂ - 1, by omega⟩ by simp [Fin.le_def]; omega)
        have hprev₂ := prevVal_of_pos m (l := l₂) (by omega) (by omega)
        omega
  · by_cases hi : (i : ℕ) < l₁
    · rw [hx.1 i hi, hy.1 i hi]
    · have hx_ub := (hx.2.1 i (by omega)).2
      have hy_lb := (hy.2.1 i (by omega)).1
      omega

/-- Strict componentwise dominance between distinct blocks: if `(l₁, j₁)` strictly precedes
`(l₂, j₂)` lexicographically, then every `x ∈ upsilonSet m l₁ j₁` and `y ∈ upsilonSet m l₂ j₂`
satisfy `x < y`. -/
theorem Papers.arxiv_2501_16233.upsilonSet_lt_of_lex {d : ℕ} {m : Fin d → ℕ} (hm : Monotone m)
    {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁ : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁) (hj₂1 : 1 ≤ j₂)
    (hlex : l₁ < l₂ ∨ l₁ = l₂ ∧ j₁ < j₂)
    {x y : ∀ i : Fin d, Fin (m i + 1)} (hx : x ∈ upsilonSet m l₁ j₁)
    (hy : y ∈ upsilonSet m l₂ j₂) : x < y := by
  refine lt_of_le_of_ne (upsilonSet_le_of_lex hm hl₁ hl₂ hj₁ hj₂1 hlex hx hy) fun hxy ↦ ?_
  subst hxy
  obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := hy.2.2
  have hab : prevVal m l₁ + j₁ ≤ prevVal m l₂ + j₂ - 1 := by
    rcases hlex with hlt | ⟨rfl, hjlt⟩
    · have hprev₁ := prevVal_le_of_monotone hm hl₁
      have hmono : m ⟨l₁, hl₁⟩ ≤ m ⟨l₂ - 1, by omega⟩ :=
        hm (show (⟨l₁, hl₁⟩ : Fin d) ≤ ⟨l₂ - 1, by omega⟩ by simp [Fin.le_def]; omega)
      have hprev₂ := prevVal_of_pos m (l := l₂) (by omega) (by omega)
      omega
    · omega
  have hl₁_le : l₁ ≤ l₂ := by rcases hlex with h | ⟨rfl, _⟩ <;> omega
  have hx₁ := (hx.2.1 i₁ (by omega)).2
  have hy₁ := (hy.2.1 i₁ hi₁).1
  have hx₂ := (hx.2.1 i₂ (by omega)).2
  have hy₂ := (hy.2.1 i₂ hi₂).1
  exact hne (by omega)

/-- Pairwise disjointness of the vertex sets `upsilonSet m l j` across all distinct valid block
indices `(l₁, j₁) ≠ (l₂, j₂)`. -/
theorem Papers.arxiv_2501_16233.disjoint_upsilonSet {d : ℕ} {m : Fin d → ℕ} (hm : Monotone m)
    {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂)) :
    Disjoint (upsilonSet m l₁ j₁) (upsilonSet m l₂ j₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hlex : (l₁ < l₂ ∨ l₁ = l₂ ∧ j₁ < j₂) ∨ (l₂ < l₁ ∨ l₂ = l₁ ∧ j₂ < j₁) := by
    have hnot_eq : ¬ (l₁ = l₂ ∧ j₁ = j₂) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    omega
  rcases hlex with h12 | h21
  · exact lt_irrefl x (upsilonSet_lt_of_lex hm hl₁ hl₂ hj₁2 hj₂1 h12 hx₁ hx₂)
  · exact lt_irrefl x (upsilonSet_lt_of_lex hm hl₂ hl₁ hj₂2 hj₁1 h21 hx₂ hx₁)

/-- Every vertex of `upsilonSet m l₁ j₁` is adjacent in `tccGraph m` to every vertex of
`upsilonSet m l₂ j₂` whenever `(l₁, j₁) ≠ (l₂, j₂)`. -/
theorem Papers.arxiv_2501_16233.tccGraph_adj_of_mem_upsilonSet {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂))
    {x y : ∀ i : Fin d, Fin (m i + 1)} (hx : x ∈ upsilonSet m l₁ j₁)
    (hy : y ∈ upsilonSet m l₂ j₂) : (tccGraph m).Adj x y := by
  rw [tccGraph_adj_iff_lt]
  have hlex : (l₁ < l₂ ∨ l₁ = l₂ ∧ j₁ < j₂) ∨ (l₂ < l₁ ∨ l₂ = l₁ ∧ j₂ < j₁) := by
    have hnot_eq : ¬ (l₁ = l₂ ∧ j₁ = j₂) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    omega
  rcases hlex with h12 | h21
  · exact Or.inl (upsilonSet_lt_of_lex hm hl₁ hl₂ hj₁2 hj₂1 h12 hx hy)
  · exact Or.inr (upsilonSet_lt_of_lex hm hl₂ hl₁ hj₂2 hj₁1 h21 hy hx)

/-- Graph isomorphism witnessing that any two distinct valid blocks `upsilonSet m l₁ j₁` and
`upsilonSet m l₂ j₂` induce their complete binary join inside `tccGraph m`. -/
noncomputable def Papers.arxiv_2501_16233.upsilonInduceUnionIsoJoin {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂)) :
    ((tccGraph m).induce (upsilonSet m l₁ j₁)).join
        ((tccGraph m).induce (upsilonSet m l₂ j₂)) ≃g
      (tccGraph m).induce (upsilonSet m l₁ j₁ ∪ upsilonSet m l₂ j₂) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun y ↦ ⟨y.1, Or.inr y.2⟩)
  invFun z :=
    let _ := Classical.propDecidable (z.1 ∈ upsilonSet m l₁ j₁)
    if hz : z.1 ∈ upsilonSet m l₁ j₁ then .inl ⟨z.1, hz⟩
    else .inr ⟨z.1, z.2.resolve_left hz⟩
  left_inv
    | .inl ⟨x, hx⟩ => by simp [hx]
    | .inr ⟨y, hy⟩ => by
      have hdisj := disjoint_upsilonSet hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne
      have hnot : y ∉ upsilonSet m l₁ j₁ := fun hy₁ ↦ Set.disjoint_left.mp hdisj hy₁ hy
      simp [hnot]
  right_inv z := by
    dsimp only
    by_cases hz : z.1 ∈ upsilonSet m l₁ j₁ <;> simp [hz]
  map_rel_iff' {p q} := by
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases q with ⟨y, hy⟩ | ⟨y, hy⟩
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, SimpleGraph.induce_adj, SimpleGraph.join_adj_inl]
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.induce_adj,
        SimpleGraph.join_adj_inl_inr, iff_true]
      exact tccGraph_adj_of_mem_upsilonSet hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne hx hy
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, SimpleGraph.induce_adj,
        SimpleGraph.join_adj_inr_inl, iff_true]
      exact (tccGraph_adj_of_mem_upsilonSet hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne hy hx).symm
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, SimpleGraph.induce_adj, SimpleGraph.join_adj_inr]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceUnionIsoJoin_apply_inl {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂)) (x : upsilonSet m l₁ j₁) :
    (upsilonInduceUnionIsoJoin hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne (.inl x)).1 = x.1 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.upsilonInduceUnionIsoJoin_apply_inr {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂)) (y : upsilonSet m l₂ j₂) :
    (upsilonInduceUnionIsoJoin hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne (.inr y)).1 = y.1 := rfl

/-- Any two distinct valid blocks `upsilonSet m l₁ j₁` and `upsilonSet m l₂ j₂` induce a subgraph
isomorphic to their binary join in `tccGraph m`. -/
theorem Papers.arxiv_2501_16233.upsilon_induce_union_iso_join {d : ℕ} {m : Fin d → ℕ}
    (hm : Monotone m) {l₁ j₁ l₂ j₂ : ℕ} (hl₁ : l₁ < d) (hl₂ : l₂ < d)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : j₁ ≤ m ⟨l₁, hl₁⟩ - prevVal m l₁)
    (hj₂1 : 1 ≤ j₂) (hj₂2 : j₂ ≤ m ⟨l₂, hl₂⟩ - prevVal m l₂)
    (hne : (l₁, j₁) ≠ (l₂, j₂)) :
    Nonempty
      (((tccGraph m).induce (upsilonSet m l₁ j₁)).join
          ((tccGraph m).induce (upsilonSet m l₂ j₂)) ≃g
        (tccGraph m).induce (upsilonSet m l₁ j₁ ∪ upsilonSet m l₂ j₂)) :=
  ⟨upsilonInduceUnionIsoJoin hm hl₁ hl₂ hj₁1 hj₁2 hj₂1 hj₂2 hne⟩

/-! ### General lower bound formula and exact lower bound on $\mathrm{TC}^*(H_s)$ -/

/-- General lower bound formula for $\mathrm{box}(\mathrm{TCC}(m_1, \dots, m_d))$ in terms of
$f(s) = \mathrm{box}(\mathrm{TC}(H_s))$: for `2 ≤ d` and monotone `m : Fin d → ℕ`,
$$m_1 f(d) + \sum_{l=1}^{d-2} (m_{l+1} - m_l) f(d - l) \le \mathrm{box}(\mathrm{TCC}(m)).$$ -/
theorem Papers.arxiv_2501_16233.general_lower_bound_tccGraph {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    m ⟨0, by omega⟩ * boxicity (tcHypercube d) +
      (∑ l : Fin (d - 2),
        (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) *
          boxicity (tcHypercube (d - (l.1 + 1)))) ≤
      boxicity (tccGraph m) := by
  let ι := Fin (m ⟨0, by omega⟩) ⊕
    Σ l : Fin (d - 2), Fin (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩)
  let blkL : ι → ℕ
    | .inl _ => 0
    | .inr ⟨l, _⟩ => l.1 + 1
  let blkJ : ι → ℕ
    | .inl r => r.1 + 1
    | .inr ⟨_, r⟩ => r.1 + 1
  have hL : ∀ p : ι, blkL p < d := fun
    | .inl _ => by dsimp [blkL]; omega
    | .inr ⟨l, _⟩ => by dsimp [blkL]; omega
  have hJ1 : ∀ p : ι, 1 ≤ blkJ p := fun
    | .inl r => by dsimp [blkJ]; omega
    | .inr ⟨_, r⟩ => by dsimp [blkJ]; omega
  have hJ2 : ∀ p : ι, blkJ p ≤ m ⟨blkL p, hL p⟩ - prevVal m (blkL p) := fun
    | .inl r => by
      dsimp only [blkL, blkJ]
      rw [prevVal_zero, Nat.sub_zero]
      exact r.2
    | .inr ⟨l, r⟩ => by
      dsimp only [blkL, blkJ]
      rw [prevVal_of_pos m (by omega) (by omega)]
      have heq : (⟨l.1 + 1 - 1, by omega⟩ : Fin d) = ⟨l.1, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel l.1 1)
      rw [heq]
      exact r.2
  have hinj : ∀ ⦃p q : ι⦄, p ≠ q → (blkL p, blkJ p) ≠ (blkL q, blkJ q) := by
    rintro (r₁ | ⟨l₁, r₁⟩) (r₂ | ⟨l₂, r₂⟩) hpq heq
    · have hj : r₁.1 + 1 = r₂.1 + 1 := congrArg Prod.snd heq
      exact hpq (congrArg Sum.inl (Fin.ext (Nat.succ.inj hj)))
    · have hl : 0 = l₂.1 + 1 := congrArg Prod.fst heq; omega
    · have hl : l₁.1 + 1 = 0 := congrArg Prod.fst heq; omega
    · obtain rfl : l₁ = l₂ := Fin.ext (Nat.succ.inj (congrArg Prod.fst heq))
      have hj : r₁.1 + 1 = r₂.1 + 1 := congrArg Prod.snd heq
      exact hpq (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hj)))))
  let S : ι → Set (∀ i : Fin d, Fin (m i + 1)) := fun p ↦ upsilonSet m (blkL p) (blkJ p)
  have hdisj : Pairwise fun p q ↦ Disjoint (S p) (S q) := fun p q hpq ↦
    disjoint_upsilonSet hm (hL p) (hL q) (hJ1 p) (hJ2 p) (hJ1 q) (hJ2 q) (hinj hpq)
  have hjoin : ∀ ⦃p q⦄, p ≠ q → ∀ ⦃x⦄, x ∈ S p → ∀ ⦃y⦄, y ∈ S q → (tccGraph m).Adj x y :=
    fun p q hpq _ hx _ hy ↦
      tccGraph_adj_of_mem_upsilonSet hm (hL p) (hL q) (hJ1 p) (hJ2 p) (hJ1 q) (hJ2 q)
        (hinj hpq) hx hy
  have hsum_le := sum_boxicity_induce_le_of_pairwise_join S hdisj hjoin
  have hterm : ∀ p : ι,
      boxicity ((tccGraph m).induce (S p)) = boxicity (tcHypercube (d - blkL p)) := fun p ↦ by
    rw [boxicity_congr (upsilonInduceIsoTcTrunc hm (hL p) (hJ1 p) (hJ2 p)),
      boxicity_tcHypercube_eq_boxicity_tcTruncHypercube]
  simp_rw [hterm] at hsum_le
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hsum_le
  simpa only [blkL, Nat.sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using hsum_le

private lemma exists_vertex_boxicity_induce_neighborSet_le_sub_one
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ x₀ : V, boxicity (G.induce {y : V | G.Adj x₀ y}) ≤ boxicity G - 1 := by
  classical
  let _ := Fintype.ofFinite V
  have hk_pos : 0 < boxicity G := boxicity_pos_iff.mpr hG
  let m := boxicity G - 1
  have hm_eq : boxicity G = m + 1 := by omega
  obtain ⟨I, hI, hinf⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hm_eq ▸ hasBoxRep_boxicity G)
  obtain ⟨f, hf⟩ := isIntervalGraph_iff.mp (hI (Fin.last m))
  obtain ⟨hfc, hfa⟩ := isIntervalRep_iff.mp hf
  choose lo hi _ hfeq using fun v ↦ isClosedInterval_iff.mp (hfc v)
  obtain ⟨x₀, -, hx₀_min⟩ := Finset.exists_min_image Finset.univ hi Finset.univ_nonempty
  let N : Set V := {y : V | G.Adj x₀ y}
  have hmem_hi : ∀ y ∈ N, hi x₀ ∈ f y := by
    intro y hy
    have hinf_adj : (⨅ r, I r).Adj x₀ y := hinf.symm ▸ hy
    have hlast_adj : (I (Fin.last m)).Adj x₀ y := (SimpleGraph.iInf_adj.mp hinf_adj).1 (Fin.last m)
    obtain ⟨z, hz₀, hzy⟩ := (hfa (G.ne_of_adj hy)).mp hlast_adj
    rw [hfeq x₀] at hz₀
    rw [hfeq y] at hzy ⊢
    exact ⟨hzy.1.trans hz₀.2, hx₀_min y (Finset.mem_univ y)⟩
  refine ⟨x₀, boxicity_le_of_supergraph_sep (fun r : Fin m ↦ (I r.castSucc).induce N)
    (fun r ↦ (hI r.castSucc).of_embedding (SimpleGraph.Embedding.induce N))
    (fun r y₁ y₂ hadj ↦ ?_) (fun {y₁ y₂} hne hnot ↦ ?_)⟩
  · have hinf_adj : (⨅ q, I q).Adj y₁.1 y₂.1 := hinf.symm ▸ hadj
    exact (SimpleGraph.iInf_adj.mp hinf_adj).1 r.castSucc
  · have hne_val : y₁.1 ≠ y₂.1 := fun h ↦ hne (Subtype.ext h)
    have hnot_inf : ¬ (⨅ q, I q).Adj y₁.1 y₂.1 := by rwa [hinf]
    rw [SimpleGraph.iInf_adj, not_and_or] at hnot_inf
    rcases hnot_inf with hnot_all | hne'
    · push Not at hnot_all
      obtain ⟨q, hq⟩ := hnot_all
      exact Fin.lastCases
        (fun hlast ↦ (hlast ((hfa hne_val).mpr
          ⟨hi x₀, hmem_hi y₁.1 y₁.2, hmem_hi y₂.1 y₂.2⟩)).elim)
        (fun r hr ↦ ⟨r, hr⟩) q hq
    · exact (hne' hne_val).elim

private lemma exists_split_boxicity_neighborSet_tcTrunc {s : ℕ}
    (x₀ : {x : Fin s → Fin 2 // IsNonUniformTuple x}) :
    ∃ tA tB : ℕ, 1 ≤ tA ∧ 1 ≤ tB ∧ tA + tB = s ∧
      boxicity (tcTruncHypercube tA) + boxicity (tcTruncHypercube tB) ≤
        boxicity ((tcTruncHypercube s).induce {y | (tcTruncHypercube s).Adj x₀ y}) := by
  classical
  let PA := {i : Fin s // x₀.1 i = 1}
  let PB := {i : Fin s // ¬ x₀.1 i = 1}
  let tA := Fintype.card PA
  let tB := Fintype.card PB
  let eA : PA ≃ Fin tA := Fintype.equivFin PA
  let eB : PB ≃ Fin tB := Fintype.equivFin PB
  have hcard_sum : tA + tB = s := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun i : Fin s ↦ x₀.1 i = 1))
    rwa [Fintype.card_sum, Fintype.card_fin] at hsum
  obtain ⟨hx₀_ne0, hx₀_ne1⟩ := isNonUniformTuple_fin_two_iff.mp x₀.2
  have hx₀_zero : ∀ {i : Fin s}, ¬ x₀.1 i = 1 → x₀.1 i = 0 := fun {i} hi ↦ by
    generalize ha : x₀.1 i = a at hi ⊢
    fin_cases a <;> simp_all
  obtain ⟨iA, hiA⟩ : ∃ i : Fin s, x₀.1 i = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀_ne0
    exact ⟨i, Decidable.byContradiction fun h ↦ hi (hx₀_zero h)⟩
  obtain ⟨jB, hjB⟩ : ∃ j : Fin s, ¬ x₀.1 j = 1 := Function.ne_iff.mp hx₀_ne1
  have htA_pos : 1 ≤ tA := @Fintype.card_pos PA _ ⟨⟨iA, hiA⟩⟩
  have htB_pos : 1 ≤ tB := @Fintype.card_pos PB _ ⟨⟨jB, hjB⟩⟩
  let φ_val : {z : Fin tA → Fin 2 // IsNonUniformTuple z} → (Fin s → Fin 2) :=
    fun z i ↦ if hi : x₀.1 i = 1 then z.1 (eA ⟨i, hi⟩) else 0
  have hφ_nonunif : ∀ z, IsNonUniformTuple (φ_val z) := fun z ↦ by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (isNonUniformTuple_fin_two_iff.mp z.2).1
    let ia := eA.symm r
    have hia : φ_val z ia.1 = z.1 r := by
      simp only [φ_val, ia.2, ↓reduceDIte]
      exact congrArg z.1 (eA.apply_symm_apply r)
    have hjb : φ_val z jB = 0 := by simp [φ_val, hjB]
    exact isNonUniformTuple_iff.mpr ⟨ia.1, jB, by rw [hia, hjb]; exact hr⟩
  have hφ_lt : ∀ z, φ_val z < x₀.1 := fun z ↦ by
    have hle : φ_val z ≤ x₀.1 := fun i ↦ by
      dsimp only [φ_val]; split_ifs with hi
      · rw [hi]; exact Fin.le_last _
      · exact Fin.zero_le _
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (isNonUniformTuple_fin_two_iff.mp z.2).2
    let ia := eA.symm r
    have hval := congrFun heq ia.1
    simp only [φ_val, ia.2, ↓reduceDIte] at hval
    rw [show eA ⟨ia.1, ia.2⟩ = r from eA.apply_symm_apply r] at hval
    exact hr hval
  let ψ_val : {w : Fin tB → Fin 2 // IsNonUniformTuple w} → (Fin s → Fin 2) :=
    fun w i ↦ if hi : x₀.1 i = 1 then 1 else w.1 (eB ⟨i, hi⟩)
  have hψ_nonunif : ∀ w, IsNonUniformTuple (ψ_val w) := fun w ↦ by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (isNonUniformTuple_fin_two_iff.mp w.2).2
    let jb := eB.symm r
    have hjb : ψ_val w jb.1 = w.1 r := by
      simp only [ψ_val, jb.2, ↓reduceDIte]
      exact congrArg w.1 (eB.apply_symm_apply r)
    have hia : ψ_val w iA = 1 := by simp [ψ_val, hiA]
    exact isNonUniformTuple_iff.mpr ⟨iA, jb.1, by rw [hia, hjb]; exact Ne.symm hr⟩
  have hψ_gt : ∀ w, x₀.1 < ψ_val w := fun w ↦ by
    have hle : x₀.1 ≤ ψ_val w := fun i ↦ by
      dsimp only [ψ_val]; split_ifs with hi
      · rw [hi]
      · rw [hx₀_zero hi]; exact Fin.zero_le _
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (isNonUniformTuple_fin_two_iff.mp w.2).1
    let jb := eB.symm r
    have hval := congrFun heq jb.1
    simp only [ψ_val, jb.2, ↓reduceDIte] at hval
    rw [show eB ⟨jb.1, jb.2⟩ = r from eB.apply_symm_apply r, hx₀_zero jb.2] at hval
    exact hr hval.symm
  have hφ_le_iff : ∀ z₁ z₂, φ_val z₁ ≤ φ_val z₂ ↔ z₁.1 ≤ z₂.1 := fun z₁ z₂ ↦ by
    rw [Pi.le_def, Pi.le_def]
    refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
    · let ia := eA.symm r
      have hia := h ia.1
      simp only [φ_val, ia.2, ↓reduceDIte] at hia
      rwa [show eA ⟨ia.1, ia.2⟩ = r from eA.apply_symm_apply r] at hia
    · dsimp only [φ_val]; split_ifs with hi; exacts [h (eA ⟨i, hi⟩), le_rfl]
  have hψ_le_iff : ∀ w₁ w₂, ψ_val w₁ ≤ ψ_val w₂ ↔ w₁.1 ≤ w₂.1 := fun w₁ w₂ ↦ by
    rw [Pi.le_def, Pi.le_def]
    refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
    · let jb := eB.symm r
      have hjb := h jb.1
      simp only [ψ_val, jb.2, ↓reduceDIte] at hjb
      rwa [show eB ⟨jb.1, jb.2⟩ = r from eB.apply_symm_apply r] at hjb
    · dsimp only [ψ_val]; split_ifs with hi; exacts [le_rfl, h (eB ⟨i, hi⟩)]
  have hφ_eq_iff : ∀ z₁ z₂,
      (⟨φ_val z₁, hφ_nonunif z₁⟩ : {x // IsNonUniformTuple x}) =
        ⟨φ_val z₂, hφ_nonunif z₂⟩ ↔ z₁ = z₂ := fun z₁ z₂ ↦
    ⟨fun h ↦ Subtype.ext (le_antisymm ((hφ_le_iff z₁ z₂).mp (congrArg Subtype.val h).le)
      ((hφ_le_iff z₂ z₁).mp (congrArg Subtype.val h).ge)), fun h ↦ by subst h; rfl⟩
  have hψ_eq_iff : ∀ w₁ w₂,
      (⟨ψ_val w₁, hψ_nonunif w₁⟩ : {x // IsNonUniformTuple x}) =
        ⟨ψ_val w₂, hψ_nonunif w₂⟩ ↔ w₁ = w₂ := fun w₁ w₂ ↦
    ⟨fun h ↦ Subtype.ext (le_antisymm ((hψ_le_iff w₁ w₂).mp (congrArg Subtype.val h).le)
      ((hψ_le_iff w₂ w₁).mp (congrArg Subtype.val h).ge)), fun h ↦ by subst h; rfl⟩
  let N : Set {x : Fin s → Fin 2 // IsNonUniformTuple x} := {y | (tcTruncHypercube s).Adj x₀ y}
  let emb : (tcTruncHypercube tA).join (tcTruncHypercube tB) ↪g
      (tcTruncHypercube s).induce N :=
    { toFun
        | .inl z => ⟨⟨φ_val z, hφ_nonunif z⟩, tcTruncHypercube_adj_iff_lt.mpr (Or.inr (hφ_lt z))⟩
        | .inr w => ⟨⟨ψ_val w, hψ_nonunif w⟩, tcTruncHypercube_adj_iff_lt.mpr (Or.inl (hψ_gt w))⟩
      inj' := by
        rintro (z₁ | w₁) (z₂ | w₂) heq
        · exact congrArg Sum.inl ((hφ_eq_iff z₁ z₂).mp (congrArg Subtype.val heq))
        · have hv : φ_val z₁ = ψ_val w₂ := congrArg (fun p : N ↦ p.1.1) heq
          exact False.elim (lt_irrefl x₀.1 ((hψ_gt w₂).trans (hv ▸ hφ_lt z₁)))
        · have hv : ψ_val w₁ = φ_val z₂ := congrArg (fun p : N ↦ p.1.1) heq
          exact False.elim (lt_irrefl x₀.1 ((hψ_gt w₁).trans (hv.symm ▸ hφ_lt z₂)))
        · exact congrArg Sum.inr ((hψ_eq_iff w₁ w₂).mp (congrArg Subtype.val heq))
      map_rel_iff' := fun {p q} ↦ by
        rcases p with z₁ | w₁ <;> rcases q with z₂ | w₂
        · change (tcTruncHypercube s).Adj ⟨φ_val z₁, hφ_nonunif z₁⟩ ⟨φ_val z₂, hφ_nonunif z₂⟩ ↔
            ((tcTruncHypercube tA).join (tcTruncHypercube tB)).Adj (.inl z₁) (.inl z₂)
          simp only [SimpleGraph.join_adj_inl, tcTruncHypercube_adj, ne_eq, hφ_eq_iff, hφ_le_iff]
        · change (tcTruncHypercube s).Adj ⟨φ_val z₁, hφ_nonunif z₁⟩ ⟨ψ_val w₂, hψ_nonunif w₂⟩ ↔
            ((tcTruncHypercube tA).join (tcTruncHypercube tB)).Adj (.inl z₁) (.inr w₂)
          simp only [SimpleGraph.join_adj_inl_inr, tcTruncHypercube_adj_iff_lt, iff_true]
          exact Or.inl ((hφ_lt z₁).trans (hψ_gt w₂))
        · change (tcTruncHypercube s).Adj ⟨ψ_val w₁, hψ_nonunif w₁⟩ ⟨φ_val z₂, hφ_nonunif z₂⟩ ↔
            ((tcTruncHypercube tA).join (tcTruncHypercube tB)).Adj (.inr w₁) (.inl z₂)
          simp only [SimpleGraph.join_adj_inr_inl, tcTruncHypercube_adj_iff_lt, iff_true]
          exact Or.inr ((hφ_lt z₂).trans (hψ_gt w₁))
        · change (tcTruncHypercube s).Adj ⟨ψ_val w₁, hψ_nonunif w₁⟩ ⟨ψ_val w₂, hψ_nonunif w₂⟩ ↔
            ((tcTruncHypercube tA).join (tcTruncHypercube tB)).Adj (.inr w₁) (.inr w₂)
          simp only [SimpleGraph.join_adj_inr, tcTruncHypercube_adj, ne_eq, hψ_eq_iff, hψ_le_iff] }
  refine ⟨tA, tB, htA_pos, htB_pos, hcard_sum, ?_⟩
  rw [← boxicity_join]
  exact boxicity_le_of_embedding emb

/-- Exact lower bound on the boxicity of $\mathrm{TC}^*(H_s)$: for every `s : ℕ`,
`s - 1 ≤ boxicity (tcTruncHypercube s)`. -/
theorem Papers.arxiv_2501_16233.sub_one_le_boxicity_tcTruncHypercube (s : ℕ) :
    s - 1 ≤ boxicity (tcTruncHypercube s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : s ≤ 1
    · omega
    · let u₀ : {x : Fin s → Fin 2 // IsNonUniformTuple x} :=
        ⟨fun i ↦ if (i : ℕ) = 0 then 1 else 0,
          isNonUniformTuple_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
      let u₁ : {x : Fin s → Fin 2 // IsNonUniformTuple x} :=
        ⟨fun i ↦ if (i : ℕ) = 1 then 1 else 0,
          isNonUniformTuple_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
      have hne_top : tcTruncHypercube s ≠ ⊤ := by
        intro htop
        have hadj : (tcTruncHypercube s).Adj u₀ u₁ := by
          rw [htop, SimpleGraph.top_adj]
          intro heq
          have h0 := congrFun (congrArg Subtype.val heq) ⟨0, by omega⟩
          simp [u₀, u₁] at h0
        rw [tcTruncHypercube_adj] at hadj
        rcases hadj.2 with hle | hle
        · have h0 := hle ⟨0, by omega⟩; simp [u₀, u₁] at h0
        · have h1 := hle ⟨1, by omega⟩; simp [u₀, u₁] at h1
      have _ : Nonempty {x : Fin s → Fin 2 // IsNonUniformTuple x} := ⟨u₀⟩
      have hk_pos : 1 ≤ boxicity (tcTruncHypercube s) := boxicity_pos_iff.mpr hne_top
      obtain ⟨x₀, hx₀_box⟩ := exists_vertex_boxicity_induce_neighborSet_le_sub_one hne_top
      obtain ⟨tA, tB, htA_pos, htB_pos, hsum, hjoin_le⟩ :=
        exists_split_boxicity_neighborSet_tcTrunc x₀
      have ihA := ih tA (by omega)
      have ihB := ih tB (by omega)
      omega

/-- Exact lower bound on the boxicity of $\mathrm{TC}(H_s)$: for every `s : ℕ`,
`s - 1 ≤ boxicity (tcHypercube s)`. -/
theorem Papers.arxiv_2501_16233.sub_one_le_boxicity_tcHypercube (s : ℕ) :
    s - 1 ≤ boxicity (tcHypercube s) := by
  rw [boxicity_tcHypercube_eq_boxicity_tcTruncHypercube]
  exact sub_one_le_boxicity_tcTruncHypercube s

/-! ### Crown graph and hypercube boxicity lower bound -/

private lemma exists_fin_ne_two {s : ℕ} (hs : 3 ≤ s) (i j : Fin s) :
    ∃ k : Fin s, k ≠ i ∧ k ≠ j := by
  let c₀ : Fin s := ⟨0, by omega⟩
  let c₁ : Fin s := ⟨1, by omega⟩
  let c₂ : Fin s := ⟨2, by omega⟩
  by_cases h0 : c₀ ≠ i ∧ c₀ ≠ j
  · exact ⟨c₀, h0⟩
  · by_cases h1 : c₁ ≠ i ∧ c₁ ≠ j
    · exact ⟨c₁, h1⟩
    · refine ⟨c₂, ?_⟩
      simp only [c₀, c₁, c₂, ne_eq, Fin.ext_iff] at h0 h1 ⊢
      omega

/-- Induced graph embedding of `SimpleGraph.crownGraph s` into `tcHypercube s` for `3 ≤ s`, sending
`(0, i)` to the indicator tuple of `{i}` and `(1, j)` to the indicator tuple of `{j}ᶜ`. -/
def Papers.arxiv_2501_16233.crownGraphEmbeddingTcHypercube {s : ℕ} (hs : 3 ≤ s) :
    SimpleGraph.crownGraph s ↪g tcHypercube s where
  toFun p k := if p.1 = 0 then (if k = p.2 then 1 else 0) else (if k = p.2 then 0 else 1)
  inj' := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
    fin_cases b₁ <;> fin_cases b₂
    · by_contra hne
      have hi : i₁ ≠ i₂ := fun heq ↦ hne (congrArg (Prod.mk 0) heq)
      have hv := congrFun h i₁; simp [hi] at hv
    · obtain ⟨k, hki, hkj⟩ := exists_fin_ne_two hs i₁ i₂
      have hv := congrFun h k; simp [hki, hkj] at hv
    · obtain ⟨k, hkj, hki⟩ := exists_fin_ne_two hs i₁ i₂
      have hv := congrFun h k; simp [hkj, hki] at hv
    · by_contra hne
      have hj : i₁ ≠ i₂ := fun heq ↦ hne (congrArg (Prod.mk 1) heq)
      have hv := congrFun h i₁; simp [hj] at hv
  map_rel_iff' {x y} := by
    rcases x with ⟨b₁, i₁⟩; rcases y with ⟨b₂, i₂⟩
    fin_cases b₁ <;> fin_cases b₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · constructor
      · intro hadj
        rcases tcHypercube_adj.mp hadj with ⟨hne, hle | hle⟩
        · have hi : i₁ ≠ i₂ := fun heq ↦ hne (by subst heq; rfl)
          have h1 := hle i₁; simp [hi] at h1
        · have hi : i₁ ≠ i₂ := fun heq ↦ hne (by subst heq; rfl)
          have h2 := hle i₂; simp [hi.symm] at h2
      · intro hadj
        exact False.elim ((SimpleGraph.crownGraph_adj.mp hadj).1 rfl)
    · constructor
      · intro hadj
        rcases tcHypercube_adj.mp hadj with ⟨_, hle | hle⟩
        · refine SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one, fun hij ↦ ?_⟩
          subst hij
          have h1 := hle i₁; simp at h1
        · obtain ⟨k, hki, hkj⟩ := exists_fin_ne_two hs i₁ i₂
          have hk := hle k; simp [hki, hkj] at hk
      · intro hadj
        have hij : i₁ ≠ i₂ := (SimpleGraph.crownGraph_adj.mp hadj).2
        rw [tcHypercube_adj]
        refine ⟨fun heq ↦ ?_, Or.inl fun k ↦ ?_⟩
        · obtain ⟨k, hki, hkj⟩ := exists_fin_ne_two hs i₁ i₂
          have hv := congrFun heq k; simp [hki, hkj] at hv
        · dsimp
          by_cases hk : k = i₁
          · subst hk; simp [hij]
          · simp [hk]
    · constructor
      · intro hadj
        rcases tcHypercube_adj.mp hadj with ⟨_, hle | hle⟩
        · obtain ⟨k, hkj, hki⟩ := exists_fin_ne_two hs i₁ i₂
          have hk := hle k; simp [hkj, hki] at hk
        · refine SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one.symm, fun hji ↦ ?_⟩
          subst hji
          have h1 := hle i₁; simp at h1
      · intro hadj
        have hji : i₁ ≠ i₂ := (SimpleGraph.crownGraph_adj.mp hadj).2
        rw [tcHypercube_adj]
        refine ⟨fun heq ↦ ?_, Or.inr fun k ↦ ?_⟩
        · obtain ⟨k, hkj, hki⟩ := exists_fin_ne_two hs i₁ i₂
          have hv := congrFun heq k; simp [hkj, hki] at hv
        · dsimp
          by_cases hk : k = i₂
          · subst hk; simp [hji.symm]
          · simp [hk]
    · constructor
      · intro hadj
        rcases tcHypercube_adj.mp hadj with ⟨hne, hle | hle⟩
        · have hj : i₁ ≠ i₂ := fun heq ↦ hne (by subst heq; rfl)
          have h2 := hle i₂; simp [hj.symm] at h2
        · have hj : i₁ ≠ i₂ := fun heq ↦ hne (by subst heq; rfl)
          have h1 := hle i₁; simp [hj] at h1
      · intro hadj
        exact False.elim ((SimpleGraph.crownGraph_adj.mp hadj).1 rfl)

@[simp, grind =]
theorem Papers.arxiv_2501_16233.crownGraphEmbeddingTcHypercube_apply_zero {s : ℕ} (hs : 3 ≤ s)
    (i k : Fin s) :
    crownGraphEmbeddingTcHypercube hs (0, i) k = if k = i then 1 else 0 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.crownGraphEmbeddingTcHypercube_apply_one {s : ℕ} (hs : 3 ≤ s)
    (j k : Fin s) :
    crownGraphEmbeddingTcHypercube hs (1, j) k = if k = j then 0 else 1 := rfl

/-- Boxicity lower bound for the crown graph:
`(s + 1) / 2 ≤ boxicity (SimpleGraph.crownGraph s)` for every `s : ℕ`. -/
theorem Papers.arxiv_2501_16233.div_two_le_boxicity_crownGraph (s : ℕ) :
    (s + 1) / 2 ≤ boxicity (SimpleGraph.crownGraph s) := by
  classical
  let k := boxicity (SimpleGraph.crownGraph s)
  suffices hs_le : s ≤ 2 * k by omega
  obtain ⟨I, hI, hinf⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hasBoxRep_boxicity (SimpleGraph.crownGraph s))
  have hsup : ∀ (r : Fin k) {u v : Fin 2 × Fin s},
      (SimpleGraph.crownGraph s).Adj u v → (I r).Adj u v := by
    intro r u v hadj
    have hinf_adj : (⨅ q, I q).Adj u v := hinf.symm ▸ hadj
    exact (SimpleGraph.iInf_adj.mp hinf_adj).1 r
  have h01_ne : ∀ i j : Fin s, ((0 : Fin 2), i) ≠ (1, j) := fun _ _ h ↦
    Fin.zero_ne_one (congrArg Prod.fst h)
  let sepSet : Fin k → Finset (Fin s) :=
    fun r ↦ Finset.univ.filter fun i : Fin s ↦ ¬ (I r).Adj (0, i) (1, i)
  have hcover : (Finset.univ : Finset (Fin s)) ⊆ Finset.univ.biUnion sepSet := by
    intro i _
    have hnot : ¬ (⨅ r, I r).Adj (0, i) (1, i) := by
      rw [hinf]; exact SimpleGraph.not_adj_crownGraph_same_index s i
    rw [SimpleGraph.iInf_adj, not_and_or] at hnot
    rcases hnot with hnot_all | hne
    · push Not at hnot_all
      obtain ⟨r, hr⟩ := hnot_all
      exact Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩
    · exact (hne (h01_ne i i)).elim
  have hcard_le : ∀ r : Fin k, (sepSet r).card ≤ 2 := by
    intro r
    obtain ⟨f, hf⟩ := isIntervalGraph_iff.mp (hI r)
    obtain ⟨hfc, hfa⟩ := isIntervalRep_iff.mp hf
    choose lo hi hle hfeq using fun v ↦ isClosedInterval_iff.mp (hfc v)
    let Lr : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ hi (0, i) < lo (1, i)
    let Rr : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ hi (1, i) < lo (0, i)
    have hsub : sepSet r ⊆ Lr ∪ Rr := by
      intro i hi_sep
      have hnot_adj : ¬ (I r).Adj (0, i) (1, i) := (Finset.mem_filter.mp hi_sep).2
      have hdisj : ¬ (f (0, i) ∩ f (1, i)).Nonempty :=
        fun hnon ↦ hnot_adj ((hfa (h01_ne i i)).mpr hnon)
      by_contra hnot_union
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot_union
      push Not at hnot_union
      refine hdisj ⟨max (lo (0, i)) (lo (1, i)), ?_, ?_⟩
      · rw [hfeq (0, i)]
        exact ⟨le_max_left _ _, max_le (hle (0, i)) (hnot_union.1 (Finset.mem_univ i))⟩
      · rw [hfeq (1, i)]
        exact ⟨le_max_right _ _, max_le (hnot_union.2 (Finset.mem_univ i)) (hle (1, i))⟩
    have hL_le : Lr.card ≤ 1 := Finset.card_le_one.mpr fun i hiL j hjL ↦ by
      by_contra hij
      have hi_lt : hi (0, i) < lo (1, i) := (Finset.mem_filter.mp hiL).2
      have hj_lt : hi (0, j) < lo (1, j) := (Finset.mem_filter.mp hjL).2
      obtain ⟨z₁, hz₁_l, hz₁_r⟩ := (hfa (h01_ne i j)).mp
        (hsup r (SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one, hij⟩))
      obtain ⟨z₂, hz₂_l, hz₂_r⟩ := (hfa (h01_ne j i)).mp
        (hsup r (SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one, Ne.symm hij⟩))
      rw [hfeq (0, i)] at hz₁_l; rw [hfeq (1, j)] at hz₁_r
      rw [hfeq (0, j)] at hz₂_l; rw [hfeq (1, i)] at hz₂_r
      linarith [hz₁_l.2, hz₁_r.1, hz₂_l.2, hz₂_r.1]
    have hR_le : Rr.card ≤ 1 := Finset.card_le_one.mpr fun i hiR j hjR ↦ by
      by_contra hij
      have hi_lt : hi (1, i) < lo (0, i) := (Finset.mem_filter.mp hiR).2
      have hj_lt : hi (1, j) < lo (0, j) := (Finset.mem_filter.mp hjR).2
      obtain ⟨z₁, hz₁_l, hz₁_r⟩ := (hfa (h01_ne i j)).mp
        (hsup r (SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one, hij⟩))
      obtain ⟨z₂, hz₂_l, hz₂_r⟩ := (hfa (h01_ne j i)).mp
        (hsup r (SimpleGraph.crownGraph_adj.mpr ⟨Fin.zero_ne_one, Ne.symm hij⟩))
      rw [hfeq (0, i)] at hz₁_l; rw [hfeq (1, j)] at hz₁_r
      rw [hfeq (0, j)] at hz₂_l; rw [hfeq (1, i)] at hz₂_r
      linarith [hz₁_l.1, hz₁_r.2, hz₂_l.1, hz₂_r.2]
    calc (sepSet r).card
        ≤ (Lr ∪ Rr).card := Finset.card_le_card hsub
      _ ≤ Lr.card + Rr.card := Finset.card_union_le Lr Rr
      _ ≤ 1 + 1 := Nat.add_le_add hL_le hR_le
      _ = 2 := rfl
  calc s
      = (Finset.univ : Finset (Fin s)).card := (Fintype.card_fin s).symm
    _ ≤ (Finset.univ.biUnion sepSet).card := Finset.card_le_card hcover
    _ ≤ ∑ r : Fin k, (sepSet r).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun r _ ↦ hcard_le r
    _ = 2 * k := by simp [Nat.mul_comm]

private lemma nat_ceil_div_two_eq (s : ℕ) : ⌈(s : ℝ) / 2⌉₊ = (s + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le]
    have hnat : s ≤ 2 * ((s + 1) / 2) := by omega
    have hreal : (s : ℝ) ≤ ((2 * ((s + 1) / 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  · let c := ⌈(s : ℝ) / 2⌉₊
    have hc : (s : ℝ) / 2 ≤ (c : ℝ) := Nat.le_ceil ((s : ℝ) / 2)
    have hreal : (s : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by push_cast; linarith
    have hnat : s ≤ 2 * c := Nat.cast_le.mp hreal
    omega

/-- Crown-graph lower bound for $\mathrm{box}(\mathrm{TC}(H_s))$ in integer arithmetic: for `2 ≤ s`,
`(s + 1) / 2 ≤ boxicity (tcHypercube s)`. -/
theorem Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_tcHypercube {s : ℕ} (hs : 2 ≤ s) :
    (s + 1) / 2 ≤ boxicity (tcHypercube s) := by
  by_cases hs2 : s = 2
  · subst hs2
    exact boxicity_pos_iff.mpr tcHypercube_two_ne_top
  · have hs3 : 3 ≤ s := by omega
    exact (div_two_le_boxicity_crownGraph s).trans
      (boxicity_le_of_embedding (crownGraphEmbeddingTcHypercube hs3))

/-- Real-ceiling lower bound for $\mathrm{box}(\mathrm{TC}(H_s))$: for `2 ≤ s`,
`⌈(s : ℝ) / 2⌉₊ ≤ boxicity (tcHypercube s)`. -/
theorem Papers.arxiv_2501_16233.nat_ceil_div_two_le_boxicity_tcHypercube {s : ℕ}
    (hs : 2 ≤ s) : ⌈(s : ℝ) / 2⌉₊ ≤ boxicity (tcHypercube s) := by
  rw [nat_ceil_div_two_eq]
  exact ceil_div_two_le_boxicity_tcHypercube hs

/-! ### Main lower bounds for $\mathrm{TCC}(m_1, \dots, m_d)$ -/

/-- Weighted difference-sum lower bound on `boxicity (tccGraph m)` in integer-ceiling form,
obtained by substituting `(s + 1) / 2 ≤ boxicity (tcHypercube s)` into
`general_lower_bound_tccGraph`. -/
theorem Papers.arxiv_2501_16233.eq3_lower_bound_tccGraph {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    m ⟨0, by omega⟩ * ((d + 1) / 2) +
      (∑ l : Fin (d - 2),
        (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * ((d - (l.1 + 1) + 1) / 2)) ≤
      boxicity (tccGraph m) := by
  refine (Nat.add_le_add
    (Nat.mul_le_mul_left _ (ceil_div_two_le_boxicity_tcHypercube hd))
    (Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_left _
      (ceil_div_two_le_boxicity_tcHypercube (by omega)))).trans
    (general_lower_bound_tccGraph hd hm)

/-- Real-ceiling formulation of `eq3_lower_bound_tccGraph` for `2 ≤ d` and monotone
`m : Fin d → ℕ`. -/
theorem Papers.arxiv_2501_16233.eq3_ceil_lower_bound_tccGraph {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    m ⟨0, by omega⟩ * ⌈(d : ℝ) / 2⌉₊ +
      (∑ l : Fin (d - 2),
        (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) *
          ⌈((d - (l.1 + 1) : ℕ) : ℝ) / 2⌉₊) ≤
      boxicity (tccGraph m) := by
  simp_rw [nat_ceil_div_two_eq]
  exact eq3_lower_bound_tccGraph hd hm

private lemma abel_sum_nat (a w : ℕ → ℕ) :
    ∀ (N : ℕ), (∀ i < N, a i ≤ a (i + 1)) → (∀ i < N, w (i + 1) ≤ w i) →
      a 0 * w 0 + (∑ i ∈ Finset.range N, (a (i + 1) - a i) * w (i + 1)) =
        (∑ i ∈ Finset.range N, a i * (w i - w (i + 1))) + a N * w N
  | 0, _, _ => by simp
  | N + 1, ha, hw => by
    rw [Finset.sum_range_succ, ← add_assoc,
      abel_sum_nat a w N (fun i hi ↦ ha i (by omega)) (fun i hi ↦ hw i (by omega)),
      Finset.sum_range_succ]
    have haN : a N ≤ a (N + 1) := ha N (Nat.lt_succ_self N)
    have hwN : w (N + 1) ≤ w N := hw N (Nat.lt_succ_self N)
    have h1 : a N * (w N - w (N + 1)) + a N * w (N + 1) = a N * w N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hwN]
    have h2 : a N * w (N + 1) + (a (N + 1) - a N) * w (N + 1) = a (N + 1) * w (N + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' haN]
    omega

private lemma sum_range_mul_two (f : ℕ → ℕ) :
    ∀ q : ℕ, (∑ i ∈ Finset.range (2 * q), f i) =
      ∑ k ∈ Finset.range q, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | q + 1 => by
    have h2 : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, sum_range_mul_two f q,
      Finset.sum_range_succ, add_assoc]

private def tccExtend {d : ℕ} (m : Fin d → ℕ) (i : ℕ) : ℕ :=
  if h : i < d then m ⟨i, h⟩ else 0

private lemma abel_tcc_eq {d : ℕ} (hd : 2 ≤ d) {m : Fin d → ℕ} (hm : Monotone m)
    (w : ℕ → ℕ) (hw : ∀ i < d - 2, w (i + 1) ≤ w i) :
    m ⟨0, by omega⟩ * w 0 +
      (∑ l : Fin (d - 2), (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * w (l.1 + 1)) =
      (∑ i ∈ Finset.range (d - 2), tccExtend m i * (w i - w (i + 1))) +
        m ⟨d - 2, by omega⟩ * w (d - 2) := by
  have ha : ∀ i < d - 2, tccExtend m i ≤ tccExtend m (i + 1) := fun i hi ↦ by
    have h1 : i < d := by omega
    have h2 : i + 1 < d := by omega
    simp only [tccExtend, h1, h2, ↓reduceDIte]
    exact hm (show (⟨i, h1⟩ : Fin d) ≤ ⟨i + 1, h2⟩ by simp [Fin.le_def])
  have hlhs : m ⟨0, by omega⟩ * w 0 +
      (∑ l : Fin (d - 2), (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * w (l.1 + 1)) =
      tccExtend m 0 * w 0 +
        ∑ i ∈ Finset.range (d - 2), (tccExtend m (i + 1) - tccExtend m i) * w (i + 1) := by
    congr 1
    · have h0 : 0 < d := by omega
      simp only [tccExtend, h0, ↓reduceDIte]
    · trans (∑ l : Fin (d - 2), (tccExtend m (l.1 + 1) - tccExtend m l.1) * w (l.1 + 1))
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl1 : l.1 < d := by omega
        have hl2 : l.1 + 1 < d := by omega
        simp only [tccExtend, hl1, hl2, ↓reduceDIte]
      · exact Fin.sum_univ_eq_sum_range
          (fun l ↦ (tccExtend m (l + 1) - tccExtend m l) * w (l + 1)) (d - 2)
  have hlt : d - 2 < d := by omega
  rw [hlhs, abel_sum_nat (tccExtend m) w (d - 2) ha hw]
  simp only [tccExtend, hlt, ↓reduceDIte]

/-- Lower bound for `d = 2`: for monotone `m : Fin 2 → ℕ`, `m 0 ≤ boxicity (tccGraph m)` and
`boxicity (tccGraph m) ≤ cubicity (tccGraph m)`. -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_two {m : Fin 2 → ℕ}
    (hm : Monotone m) :
    m 0 ≤ boxicity (tccGraph m) ∧ boxicity (tccGraph m) ≤ cubicity (tccGraph m) := by
  refine ⟨?_, boxicity_le_cubicity (tccGraph m)⟩
  simpa using eq3_lower_bound_tccGraph (by decide : 2 ≤ 2) hm

/-- Alternating-sum lower bound for odd `d ≥ 3`: for `3 ≤ d` with `Odd d` and monotone
`m : Fin d → ℕ`,
$$(m_1 + m_3 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(\mathrm{TCC}(m))
  \le \mathrm{cub}(\mathrm{TCC}(m)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    (∑ k : Fin ((d - 1) / 2), m ⟨2 * k.1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (tccGraph m) ∧
      boxicity (tccGraph m) ≤ cubicity (tccGraph m) := by
  refine ⟨?_, boxicity_le_cubicity (tccGraph m)⟩
  let w : ℕ → ℕ := fun i ↦ (d + 1 - i) / 2
  have habel := abel_tcc_eq (by omega : 2 ≤ d) hm w (fun i _ ↦ by dsimp only [w]; omega)
  have hlhs : m ⟨0, by omega⟩ * w 0 +
      (∑ l : Fin (d - 2), (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * w (l.1 + 1)) =
      m ⟨0, by omega⟩ * ((d + 1) / 2) +
        ∑ l : Fin (d - 2),
          (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * ((d - (l.1 + 1) + 1) / 2) :=
    congrArg (m ⟨0, by omega⟩ * ((d + 1) / 2) + ·) <| Finset.sum_congr rfl fun l _ ↦ by
      have hw_eq : w (l.1 + 1) = (d - (l.1 + 1) + 1) / 2 := by dsimp only [w]; omega
      rw [hw_eq]
  have hw1 : w (d - 2) = 1 := by dsimp only [w]; omega
  have hrhs_sum : (∑ i ∈ Finset.range (d - 2), tccExtend m i * (w i - w (i + 1))) =
      ∑ k : Fin ((d - 1) / 2), m ⟨2 * k.1, by omega⟩ := by
    have hfin : (∑ k : Fin ((d - 1) / 2), m ⟨2 * k.1, by omega⟩) =
        ∑ k : Fin ((d - 1) / 2), tccExtend m (2 * k.1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : 2 * k.1 < d := by omega
        simp only [tccExtend, hk, ↓reduceDIte]
    rw [hfin, Fin.sum_univ_eq_sum_range (fun k ↦ tccExtend m (2 * k)) ((d - 1) / 2)]
    obtain ⟨q, rfl⟩ := hodd
    have hq_div : (2 * q + 1 - 1) / 2 = q := by omega
    have hd2 : 2 * q + 1 - 2 = 2 * q - 1 := by omega
    rw [hq_div, hd2]
    have hpad : (∑ i ∈ Finset.range (2 * q), tccExtend m i * (w i - w (i + 1))) =
        ∑ i ∈ Finset.range (2 * q - 1), tccExtend m i * (w i - w (i + 1)) := by
      have h2q : 2 * q = (2 * q - 1) + 1 := by omega
      nth_rw 1 [h2q]
      rw [Finset.sum_range_succ]
      have hzero : w (2 * q - 1) - w (2 * q - 1 + 1) = 0 := by dsimp only [w]; omega
      rw [hzero, mul_zero, add_zero]
    rw [← hpad, sum_range_mul_two]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_even : w (2 * k) - w (2 * k + 1) = 1 := by dsimp only [w]; omega
    have hk_odd : w (2 * k + 1) - w (2 * k + 1 + 1) = 0 := by dsimp only [w]; omega
    simp [hk_even, hk_odd]
  rw [hlhs, hw1, mul_one, hrhs_sum] at habel
  rw [← habel]
  exact eq3_lower_bound_tccGraph (by omega) hm

/-- Alternating-sum lower bound for even `d ≥ 3`: for `3 ≤ d` with `Even d` and monotone
`m : Fin d → ℕ`,
$$(m_2 + m_4 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(\mathrm{TCC}(m))
  \le \mathrm{cub}(\mathrm{TCC}(m)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_even {d : ℕ} (hd : 3 ≤ d) (heven : Even d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    (∑ k : Fin ((d - 2) / 2), m ⟨2 * k.1 + 1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (tccGraph m) ∧
      boxicity (tccGraph m) ≤ cubicity (tccGraph m) := by
  refine ⟨?_, boxicity_le_cubicity (tccGraph m)⟩
  let w : ℕ → ℕ := fun i ↦ (d + 1 - i) / 2
  have habel := abel_tcc_eq (by omega : 2 ≤ d) hm w (fun i _ ↦ by dsimp only [w]; omega)
  have hlhs : m ⟨0, by omega⟩ * w 0 +
      (∑ l : Fin (d - 2), (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * w (l.1 + 1)) =
      m ⟨0, by omega⟩ * ((d + 1) / 2) +
        ∑ l : Fin (d - 2),
          (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * ((d - (l.1 + 1) + 1) / 2) :=
    congrArg (m ⟨0, by omega⟩ * ((d + 1) / 2) + ·) <| Finset.sum_congr rfl fun l _ ↦ by
      have hw_eq : w (l.1 + 1) = (d - (l.1 + 1) + 1) / 2 := by dsimp only [w]; omega
      rw [hw_eq]
  have hw1 : w (d - 2) = 1 := by dsimp only [w]; omega
  have hrhs_sum : (∑ i ∈ Finset.range (d - 2), tccExtend m i * (w i - w (i + 1))) =
      ∑ k : Fin ((d - 2) / 2), m ⟨2 * k.1 + 1, by omega⟩ := by
    have hfin : (∑ k : Fin ((d - 2) / 2), m ⟨2 * k.1 + 1, by omega⟩) =
        ∑ k : Fin ((d - 2) / 2), tccExtend m (2 * k.1 + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : 2 * k.1 + 1 < d := by omega
        simp only [tccExtend, hk, ↓reduceDIte]
    rw [hfin, Fin.sum_univ_eq_sum_range (fun k ↦ tccExtend m (2 * k + 1)) ((d - 2) / 2)]
    obtain ⟨r, hr⟩ := heven
    let q := r - 1
    have hd2 : d - 2 = 2 * q := by omega
    have hq_div : (2 * q) / 2 = q := by omega
    rw [hd2, hq_div, sum_range_mul_two]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_even : w (2 * k) - w (2 * k + 1) = 0 := by dsimp only [w]; omega
    have hk_odd : w (2 * k + 1) - w (2 * k + 1 + 1) = 1 := by dsimp only [w]; omega
    simp [hk_even, hk_odd]
  rw [hlhs, hw1, mul_one, hrhs_sum] at habel
  rw [← habel]
  exact eq3_lower_bound_tccGraph (by omega) hm

/-- Strengthened full-prefix sum lower bound obtained by substituting
`sub_one_le_boxicity_tcHypercube` ($s - 1 \le \mathrm{box}(\mathrm{TC}(H_s))$) into
`general_lower_bound_tccGraph`: for every `2 ≤ d` and monotone `m : Fin d → ℕ`,
$$\sum_{i=1}^{d-1} m_i \le \mathrm{box}(\mathrm{TCC}(m)) \le \mathrm{cub}(\mathrm{TCC}(m)).$$ -/
theorem Papers.arxiv_2501_16233.sum_init_le_boxicity_tccGraph {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → ℕ} (hm : Monotone m) :
    (∑ i : Fin (d - 1), m ⟨i.1, by omega⟩) ≤ boxicity (tccGraph m) ∧
      boxicity (tccGraph m) ≤ cubicity (tccGraph m) := by
  refine ⟨?_, boxicity_le_cubicity (tccGraph m)⟩
  let w : ℕ → ℕ := fun i ↦ d - 1 - i
  have habel := abel_tcc_eq hd hm w (fun i _ ↦ by dsimp only [w]; omega)
  have hlhs : m ⟨0, by omega⟩ * w 0 +
      (∑ l : Fin (d - 2), (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * w (l.1 + 1)) =
      m ⟨0, by omega⟩ * (d - 1) +
        ∑ l : Fin (d - 2),
          (m ⟨l.1 + 1, by omega⟩ - m ⟨l.1, by omega⟩) * (d - (l.1 + 1) - 1) :=
    congrArg (m ⟨0, by omega⟩ * (d - 1) + ·) <| Finset.sum_congr rfl fun l _ ↦ by
      have hw_eq : w (l.1 + 1) = d - (l.1 + 1) - 1 := by dsimp only [w]; omega
      rw [hw_eq]
  have hw1 : w (d - 2) = 1 := by dsimp only [w]; omega
  have hrhs : (∑ i ∈ Finset.range (d - 2), tccExtend m i * (w i - w (i + 1))) +
      m ⟨d - 2, by omega⟩ = ∑ i : Fin (d - 1), m ⟨i.1, by omega⟩ := by
    have hfin : (∑ i : Fin (d - 1), m ⟨i.1, by omega⟩) = ∑ i : Fin (d - 1), tccExtend m i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.1 < d := by omega
        simp only [tccExtend, hi, ↓reduceDIte]
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    have hd2_lt : d - 2 < d := by omega
    rw [hfin, Fin.sum_univ_eq_sum_range, hd1, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hw_diff : w i - w (i + 1) = 1 := by dsimp only [w]; omega
      rw [hw_diff, mul_one]
    · simp only [tccExtend, hd2_lt, ↓reduceDIte]
  rw [hlhs, hw1, mul_one, hrhs] at habel
  rw [← habel]
  exact (Nat.add_le_add
    (Nat.mul_le_mul_left _ (sub_one_le_boxicity_tcHypercube d))
    (Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_left _
      (sub_one_le_boxicity_tcHypercube (d - (l.1 + 1))))).trans
    (general_lower_bound_tccGraph hd hm)

/-! ### Benchmark non-vacuity witnesses -/

/-- Non-vacuity witness: `2 ≤ boxicity (tcHypercube 3)`. -/
theorem Papers.arxiv_2501_16233.two_le_boxicity_tcHypercube_three :
    2 ≤ boxicity (tcHypercube 3) :=
  ceil_div_two_le_boxicity_tcHypercube (by decide : 2 ≤ 3)

/-- Odd-dimension benchmark witness on `m = ![1, 3, 4]` (`d = 3`):
`4 ≤ boxicity (tccGraph ![1, 3, 4])`. -/
theorem Papers.arxiv_2501_16233.four_le_boxicity_tccGraph_one_three_four :
    4 ≤ boxicity (tccGraph ![1, 3, 4]) := by
  have hm : Monotone (![1, 3, 4] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  simpa using (theorem_two_lower_bound_odd (by decide : 3 ≤ 3) ⟨1, rfl⟩ hm).1

/-- Even-dimension benchmark witness for `theorem_two_lower_bound_even` on `m = ![2, 3, 5, 7]`
(`d = 4`): `m_2 + m_3 = 3 + 5 = 8 ≤ boxicity (tccGraph ![2, 3, 5, 7])`. -/
theorem Papers.arxiv_2501_16233.eight_le_boxicity_tccGraph_two_three_five_seven :
    8 ≤ boxicity (tccGraph ![2, 3, 5, 7]) := by
  have hm : Monotone (![2, 3, 5, 7] : Fin 4 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  simpa using (theorem_two_lower_bound_even (by decide : 3 ≤ 4) ⟨2, rfl⟩ hm).1

/-- Strengthened benchmark witness for `sum_init_le_boxicity_tccGraph` on `m = ![2, 3, 5, 7]`
(`d = 4`): `m_1 + m_2 + m_3 = 2 + 3 + 5 = 10 ≤ boxicity (tccGraph ![2, 3, 5, 7])`. -/
theorem Papers.arxiv_2501_16233.ten_le_boxicity_tccGraph_two_three_five_seven :
    10 ≤ boxicity (tccGraph ![2, 3, 5, 7]) := by
  have hm : Monotone (![2, 3, 5, 7] : Fin 4 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h := (sum_init_le_boxicity_tccGraph (by decide : 2 ≤ 4) hm).1
  have hsum : (∑ i : Fin (4 - 1), (![2, 3, 5, 7] : Fin 4 → ℕ) ⟨i.1, by omega⟩) = 10 := by decide
  rwa [hsum] at h

end
