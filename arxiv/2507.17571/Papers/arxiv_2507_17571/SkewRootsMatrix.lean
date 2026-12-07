module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.SkewPolycyclicCodes
public import Papers.arxiv_2507_17571.RankSingleton

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# $\beta$-Defining Sets, Root Decompositions, and Roos Matrices

This module develops iteration periodicity, finite right-vanishing ideals, $\beta$-defining sets,
invertible-matrix row-selection linear independence, Artin–Dedekind $\tau$-Wronskians, and Roos
parity-check matrices from Section 3 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin,
*Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

1. **Iteration periodicity and finite vanishing ideals**:
   - `iterate_mul_eq_self`, `iterate_mod_eq_of_iterate_eq_self`, `iterate_gcd_eq_self`,
     `iterate_coprime_eq_self_iff`, `skewEval_vecToSkewPoly`, `isSigmaAlgebraic_coe_finset`, and
     `natDegree_minimalPolySet_coe_finset_le`.
2. **$\beta$-defining sets and root divisibility**:
   - `betaDefiningSet`, `betaDefiningFinSet`, `betaRootSet`, `mem_betaDefiningSet_iff_rightDvd`,
     `betaDefiningSet_subset_of_rightDvd`, `rightDvd_minimalPolySet_betaDefiningSet`, and
     `mem_skewPolycyclicCodeOfGen_iff_forall_betaDefiningSet`.
3. **Row-selection submatrices, Artin–Dedekind Wronskians, and Roos matrices**:
   - `rowSubmatrix`, `rowWindowSubmatrix`, `linearIndependent_rows_rowSubmatrix`,
     `linearIndependent_rows_rowWindowSubmatrix`, `artin_wronskian_eq_zero`,
     `card_le_period_of_linearIndependent`, `linearIndependent_rows_artinWronskian`,
     `roos_wronskian_eq_zero`, `roosMatrix`, `vecMul_roosMatrix_eq_zero_of_le`,
     `vecMul_roosMatrix_eq_zero_iff`, and `linearIndependent_rows_roosMatrix`.

## Source correspondence

- Section 3 preliminaries (`Version_2.tex:850-868`): `iterate_mul_eq_self`,
  `iterate_mod_eq_of_iterate_eq_self`, `iterate_gcd_eq_self`, `iterate_coprime_eq_self_iff`,
  `skewEval_vecToSkewPoly`, `isSigmaAlgebraic_coe_finset`,
  `natDegree_minimalPolySet_coe_finset_le`.
- Definition 3.2 & post-definition divisibility (`Version_2.tex:883-890`): `betaDefiningSet`,
  `betaDefiningFinSet`, `betaRootSet`, `mem_betaDefiningSet_iff_rightDvd`,
  `betaDefiningSet_subset_of_rightDvd`, `rightDvd_minimalPolySet_betaDefiningSet`,
  `skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet`,
  `mem_skewPolycyclicCodeOfGen_iff_forall_betaDefiningSet`.
- Lemma 3.3 (`\label{Circulant_lemma}`, `Version_2.tex:894-909`): `artin_wronskian_eq_zero`,
  `card_le_period_of_linearIndependent`, `linearIndependent_rows_artinWronskian`,
  `exists_roos_shift_add_eq_of_gap_le`, `exists_roos_shift_add_eq`,
  `roos_wronskian_eq_zero_of_gap_le`, `roos_wronskian_eq_zero`, `roosMatrix`,
  `vecMul_roosMatrix_eq_zero_of_le`, `vecMul_roosMatrix_eq_zero_iff`,
  `linearIndependent_rows_roosMatrix`.
- Theorem 3.6 row-submatrix linear-independence step (`\label{Rank_bound}`,
  `Version_2.tex:995, 1014`): `rowSubmatrix`, `rowWindowSubmatrix`,
  `vecMul_rowSubmatrix_eq_zero_iff`, `linearIndependent_rows_rowSubmatrix`,
  `linearIndependent_rows_rowWindowSubmatrix`, `finrank_rowSpan_rowWindowSubmatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §3.0 Iteration, periodicity, and finite vanishing-set utilities -/

section IterationAndFinsetVanishing

variable {α : Type*}

/-- If $f^e = \mathrm{id}$, then $f^{e q} = \mathrm{id}$ for every $q \in \mathbb{N}$. -/
theorem iterate_mul_eq_self {f : α → α} {e : ℕ} (he : ∀ x : α, f^[e] x = x) (q : ℕ) (x : α) :
    f^[e * q] x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, he]

/-- If $f^e = \mathrm{id}$, then $f^m(x) = f^{m \bmod e}(x)$ for every $m \in \mathbb{N}$. -/
theorem iterate_mod_eq_of_iterate_eq_self {f : α → α} {e : ℕ} (he : ∀ x : α, f^[e] x = x)
    (m : ℕ) (x : α) : f^[m] x = f^[m % e] x := by
  conv_lhs => rw [← Nat.mod_add_div m e, Function.iterate_add_apply, iterate_mul_eq_self he]

/-- If $f^m(x) = x$ and $f^n(x) = x$, then $f^{\gcd(m, n)}(x) = x$. -/
theorem iterate_gcd_eq_self (f : α → α) (x : α) :
    ∀ m n : ℕ, f^[m] x = x → f^[n] x = x → f^[Nat.gcd m n] x = x := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; simpa using hn
  | H1 m n _ ih =>
    intro hm hn
    have hdiv : f^[m * (n / m)] x = x := by
      clear hn ih
      induction (n / m) with
      | zero => simp
      | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hm]
    have hsplit : f^[n] x = f^[n % m] (f^[m * (n / m)] x) := by
      conv_lhs => rw [← Nat.mod_add_div n m, Function.iterate_add_apply]
    rw [hdiv] at hsplit; rw [Nat.gcd_rec]; exact ih (hsplit.symm.trans hn) hm

/-- If $f^e = \mathrm{id}$ and $\gcd(b, e) = 1$, then $f^b(x) = x \leftrightarrow f(x) = x$. -/
theorem iterate_coprime_eq_self_iff {f : α → α} {b e : ℕ} (he : ∀ x : α, f^[e] x = x)
    (hcop : Nat.Coprime b e) (x : α) : f^[b] x = x ↔ f x = x := by
  refine ⟨fun hb ↦ ?_, fun hx ↦ ?_⟩
  · have hgcd := iterate_gcd_eq_self f x b e hb (he x)
    rwa [Nat.Coprime.gcd_eq_one hcop, Function.iterate_one] at hgcd
  · clear hcop
    induction b with
    | zero => rfl
    | succ b ih => rw [Function.iterate_succ_apply', ih, hx]

variable {k L : Type*} [CommSemiring k] [Field L] [Algebra k L] (σ : L →ₐ[k] L)

/-- Evaluating `vecToSkewPoly σ v` at $\gamma \in L$ gives $\sum_{i < n} v_i N_i^\sigma(\gamma)$. -/
theorem skewEval_vecToSkewPoly {n : ℕ} (γ : L) (v : Fin n → L) :
    skewEval γ (vecToSkewPoly σ v) = ∑ i : Fin n, v i * normPower σ 0 γ (i : ℕ) := by
  rw [vecToSkewPoly_def, map_sum (skewEval γ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, skewEval_C_mul, skewEval_X_pow]

@[simp]
theorem vanishingIdeal_empty : vanishingIdeal σ (∅ : Set L) = ⊤ := by simp [vanishingIdeal_def]

/-- The empty subset of $L$ is $\sigma$-algebraic. -/
theorem isSigmaAlgebraic_empty : IsSigmaAlgebraic σ (∅ : Set L) := by
  rw [isSigmaAlgebraic_def, vanishingIdeal_empty]; exact top_ne_bot

@[simp]
theorem minimalPolySet_empty : minimalPolySet σ (∅ : Set L) = 1 := by
  obtain ⟨hmon, hspan⟩ := minimalPolySet_monic_and_span σ (isSigmaAlgebraic_empty σ)
  rw [vanishingIdeal_empty] at hspan
  exact eq_of_monic_span_singleton_eq hmon monic_one
    (hspan.symm.trans Ideal.span_singleton_one.symm)

/-- The vanishing left ideal of `insert a A` is the intersection of `(X - C a)` with `I(A)`. -/
theorem vanishingIdeal_insert (a : L) (A : Set L) :
    vanishingIdeal σ (insert a A) =
      Ideal.span ({X - C a} : Set (SkewPoly σ)) ⊓ vanishingIdeal σ A := by
  rw [vanishingIdeal_def, vanishingIdeal_def, iInf_insert]

/-- Inserting an element into a $\sigma$-algebraic set preserves $\sigma$-algebraicity. -/
theorem isSigmaAlgebraic_insert {A : Set L} (hA : IsSigmaAlgebraic σ A) (a : L) :
    IsSigmaAlgebraic σ (insert a A) := by
  obtain ⟨hmon, hspan⟩ := minimalPolySet_monic_and_span σ hA
  rw [isSigmaAlgebraic_def, vanishingIdeal_insert, hspan]
  exact span_singleton_inf_ne_bot (monic_X_sub_C a).ne_zero hmon.ne_zero

/-- Minimal polynomial of `insert a A` as the left least common multiple of `X - C a` and $m_A$. -/
theorem minimalPolySet_insert {A : Set L} (hA : IsSigmaAlgebraic σ A) (a : L) :
    minimalPolySet σ (insert a A) = lclm (X - C a) (minimalPolySet σ A) := by
  obtain ⟨hmon_ins, hspan_ins⟩ := minimalPolySet_monic_and_span σ (isSigmaAlgebraic_insert σ hA a)
  obtain ⟨hmon_A, hspan_A⟩ := minimalPolySet_monic_and_span σ hA
  have hlclm_mon := monic_lclm (σ := σ) (δ := 0) (monic_X_sub_C a).ne_zero hmon_A.ne_zero
  rw [vanishingIdeal_insert, hspan_A, isLclm_lclm (X - C a) (minimalPolySet σ A)] at hspan_ins
  exact eq_of_monic_span_singleton_eq hmon_ins hlclm_mon hspan_ins.symm

/-- Every finite subset $S \subseteq L$ is $\sigma$-algebraic. -/
theorem isSigmaAlgebraic_coe_finset (S : Finset L) : IsSigmaAlgebraic σ (S : Set L) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isSigmaAlgebraic_empty σ
  | insert a S _ ih => rw [Finset.coe_insert]; exact isSigmaAlgebraic_insert σ ih a

/-- For any finite subset $S \subseteq L$, $\deg(m_S) \le |S|$. -/
theorem natDegree_minimalPolySet_coe_finset_le (S : Finset L) :
    (minimalPolySet σ (S : Set L)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [minimalPolySet_empty]
  | insert a S ha ih =>
    have hS := isSigmaAlgebraic_coe_finset σ S
    obtain ⟨hmon_S, _⟩ := minimalPolySet_monic_and_span σ hS
    rw [Finset.coe_insert, minimalPolySet_insert σ hS a, Finset.card_insert_of_notMem ha]
    have hjac := natDegree_add_natDegree_eq_lclm_add_rgcd (σ := σ) (δ := 0)
      (monic_X_sub_C a).ne_zero hmon_S.ne_zero
      (isRightGcd_rgcd (X - C a) (minimalPolySet σ (S : Set L)))
      (isLclm_lclm (X - C a) (minimalPolySet σ (S : Set L)))
    rw [natDegree_X_sub_C] at hjac; omega

end IterationAndFinsetVanishing

/-! ### §3.1 The $\beta$-defining set (Definition 3.2) -/

section BetaDefiningSet

variable {k L : Type*} [CommSemiring k] [Field L] [Algebra k L] (σ : L →ₐ[k] L)

/-- The $\beta$-defining set $T_\beta(g)$ of a skew polynomial $g \in L[x; \sigma]$ consists of all
$0 \le i < e$ such that $g(\theta^i(\beta)) = 0$. -/
def betaDefiningSet (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) : Finset ℕ := by
  classical exact (Finset.range e).filter fun i ↦ skewEval (θ^[i] β) g = 0

/-- The $\beta$-defining set of $g \in L[x; \sigma]$ indexed in `Finset (Fin e)`. -/
def betaDefiningFinSet (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) : Finset (Fin e) := by
  classical exact Finset.univ.filter fun i : Fin e ↦ skewEval (θ^[(i : ℕ)] β) g = 0

/-- The set of right roots $\{\theta^i(\beta) : i \in T\} \subseteq L$ indexed by $T$. -/
def betaRootSet (θ : L → L) (β : L) (T : Finset ℕ) : Set L :=
  (fun i : ℕ ↦ θ^[i] β) '' (T : Set ℕ)

@[simp, grind =]
theorem mem_betaDefiningSet_iff {θ : L → L} {β : L} {e : ℕ} {g : SkewPoly σ} {i : ℕ} :
    i ∈ betaDefiningSet σ θ β e g ↔ i < e ∧ skewEval (θ^[i] β) g = 0 := by
  classical simp [betaDefiningSet]

/-- Right-divisibility characterization of `betaDefiningSet`: $i \in T_\beta(g)$ if and only if
$i < e$ and $x - \theta^i(\beta) \mid_r g$. -/
theorem mem_betaDefiningSet_iff_rightDvd {θ : L → L} {β : L} {e : ℕ} {g : SkewPoly σ} {i : ℕ} :
    i ∈ betaDefiningSet σ θ β e g ↔
      i < e ∧ TauCeti.OreExtension.RightDvd (X - C (θ^[i] β)) g := by
  rw [mem_betaDefiningSet_iff, rightDvd_X_sub_C_iff]

@[simp, grind =]
theorem mem_betaDefiningFinSet_iff {θ : L → L} {β : L} {e : ℕ} {g : SkewPoly σ} {i : Fin e} :
    i ∈ betaDefiningFinSet σ θ β e g ↔ skewEval (θ^[(i : ℕ)] β) g = 0 := by
  classical simp [betaDefiningFinSet]

/-- Image of `betaDefiningFinSet` under `Fin.val` equals `betaDefiningSet`. -/
theorem map_val_betaDefiningFinSet (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) :
    (betaDefiningFinSet σ θ β e g).map ⟨Fin.val, Fin.val_injective⟩ =
      betaDefiningSet σ θ β e g := by
  ext i
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_betaDefiningFinSet_iff,
    mem_betaDefiningSet_iff]
  exact ⟨fun ⟨j, hj, hval⟩ ↦ ⟨hval ▸ j.2, hval ▸ hj⟩, fun ⟨hi, hev⟩ ↦ ⟨⟨i, hi⟩, hev, rfl⟩⟩

@[simp, grind =]
theorem card_betaDefiningFinSet (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) :
    (betaDefiningFinSet σ θ β e g).card = (betaDefiningSet σ θ β e g).card := by
  rw [← map_val_betaDefiningFinSet, Finset.card_map]

/-- Cardinality of `betaDefiningSet σ θ β e g` is at most $e$. -/
theorem card_betaDefiningSet_le (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) :
    (betaDefiningSet σ θ β e g).card ≤ e := by
  classical exact (Finset.card_filter_le _ _).trans (by simp)

omit [Field L] in
@[simp, grind =]
theorem mem_betaRootSet_iff {θ : L → L} {β : L} {T : Finset ℕ} {x : L} :
    x ∈ betaRootSet θ β T ↔ ∃ i ∈ T, θ^[i] β = x := by simp [betaRootSet]

/-- Every finite $\beta$-root set `betaRootSet θ β T` is $\sigma$-algebraic. -/
theorem isSigmaAlgebraic_betaRootSet (θ : L → L) (β : L) (T : Finset ℕ) :
    IsSigmaAlgebraic σ (betaRootSet θ β T) := by
  classical
  have hcoe : betaRootSet θ β T = ((T.image fun i : ℕ ↦ θ^[i] β) : Set L) := by
    ext x; simp [betaRootSet]
  rw [hcoe]; exact isSigmaAlgebraic_coe_finset σ _

/-- Right divisibility $g \mid_r f$ implies $T_\beta(g) \subseteq T_\beta(f)$. -/
theorem betaDefiningSet_subset_of_rightDvd {θ : L → L} {β : L} {e : ℕ} {g f : SkewPoly σ}
    (hdvd : TauCeti.OreExtension.RightDvd g f) :
    betaDefiningSet σ θ β e g ⊆ betaDefiningSet σ θ β e f := fun i hi ↦ by
  rw [mem_betaDefiningSet_iff_rightDvd] at hi ⊢; exact ⟨hi.1, hi.2.trans hdvd⟩

/-- The minimal polynomial of $\{\theta^i(\beta) : i \in T_\beta(g)\}$ right-divides $g$. -/
theorem rightDvd_minimalPolySet_betaDefiningSet (θ : L → L) (β : L) (e : ℕ) (g : SkewPoly σ) :
    TauCeti.OreExtension.RightDvd
      (minimalPolySet σ (betaRootSet θ β (betaDefiningSet σ θ β e g))) g := by
  rw [rightDvd_minimalPolySet_iff σ (isSigmaAlgebraic_betaRootSet σ θ β _)]
  rintro _ ⟨i, hi, rfl⟩; exact ((mem_betaDefiningSet_iff σ).mp hi).2

/-- Every codeword $c \in C_g$ vanishes at $\theta^i(\beta)$ for all $i \in T_\beta(g)$. -/
theorem skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet {n : ℕ} {θ : L → L} {β : L}
    {e : ℕ} {g : SkewPoly σ} {c : Fin n → L} (hc : c ∈ skewPolycyclicCodeOfGen σ g)
    {i : ℕ} (hi : i ∈ betaDefiningSet σ θ β e g) :
    skewEval (θ^[i] β) (vecToSkewPoly σ c) = 0 := by
  rw [mem_skewPolycyclicCodeOfGen_iff] at hc
  exact rightDvd_X_sub_C_iff.mp (((mem_betaDefiningSet_iff_rightDvd σ).mp hi).2.trans hc)

/-- When $g$ equals the minimal polynomial of its $\beta$-defining root set
$\{\theta^i(\beta) : i \in T_\beta(g)\}$, $c \in C_g$ if and only if `vecToSkewPoly σ c` vanishes at
$\theta^i(\beta)$ for all $i \in T_\beta(g)$. -/
theorem mem_skewPolycyclicCodeOfGen_iff_forall_betaDefiningSet {n : ℕ} {θ : L → L} {β : L}
    {e : ℕ} {g : SkewPoly σ}
    (hg : g = minimalPolySet σ (betaRootSet θ β (betaDefiningSet σ θ β e g))) (c : Fin n → L) :
    c ∈ skewPolycyclicCodeOfGen σ g ↔
      ∀ i ∈ betaDefiningSet σ θ β e g, skewEval (θ^[i] β) (vecToSkewPoly σ c) = 0 := by
  refine ⟨fun hc i hi ↦ skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet σ hc hi,
    fun hroots ↦ ?_⟩
  rw [mem_skewPolycyclicCodeOfGen_iff]; conv_lhs => rw [hg]
  rw [rightDvd_minimalPolySet_iff σ (isSigmaAlgebraic_betaRootSet σ θ β _)]
  rintro _ ⟨i, hi, rfl⟩; exact hroots i hi

end BetaDefiningSet

/-! ### §3.2 Row submatrices, Artin–Dedekind Wronskians, and Roos matrices (Lemma 3.3) -/

section RoosMatrices

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The $w \times n$ submatrix of $M \in M_n(F)$ formed by selecting $w$ rows along
$\iota : \mathrm{Fin}\ w \hookrightarrow \mathrm{Fin}\ n$. -/
def rowSubmatrix {n w : ℕ} (M : Matrix (Fin n) (Fin n) F) (ι : Fin w ↪ Fin n) :
    Matrix (Fin w) (Fin n) F := fun h j ↦ M (ι h) j

/-- The $(n - i + 1) \times n$ contiguous row-window submatrix of $M \in M_n(F)$ starting at row
$s$ for $s < i \le n$. -/
def rowWindowSubmatrix {n i s : ℕ} (M : Matrix (Fin n) (Fin n) F) (hin : i ≤ n)
    (hs : s < i) : Matrix (Fin (n - i + 1)) (Fin n) F :=
  rowSubmatrix M ⟨fun r : Fin (n - i + 1) ↦ ⟨s + (r : ℕ), by omega⟩,
    fun r₁ r₂ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩

/-- Any $w$ rows of $M \in \mathrm{GL}_n(F)$ selected by $\iota : \mathrm{Fin}\ w \hookrightarrow
\mathrm{Fin}\ n$ have trivial left kernel. -/
theorem vecMul_rowSubmatrix_eq_zero_iff {n w : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (ι : Fin w ↪ Fin n) (t : Fin w → F) :
    (fun j : Fin n ↦ ∑ h : Fin w, t h * rowSubmatrix M.1 ι h j) = 0 ↔ t = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun ht ↦ by subst ht; ext j; simp⟩
  let tExt : Fin n → F := fun i ↦ ∑ h : Fin w, if ι h = i then t h else 0
  have hmul : vecMulGL (K := F) M tExt = 0 := by
    ext j
    have hj : (∑ h : Fin w, t h * M.1 (ι h) j) = 0 := congrFun h0 j
    change (∑ i : Fin n, (∑ h : Fin w, if ι h = i then t h else 0) * M.1 i j) = 0
    have hcalc : (∑ i : Fin n, (∑ h : Fin w, if ι h = i then t h else 0) * M.1 i j) =
        ∑ h : Fin w, t h * M.1 (ι h) j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single (ι h)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hcalc.trans hj
  have htExt0 : tExt = 0 :=
    (vecMulGLEquiv (K := F) M).injective (hmul.trans (map_zero (vecMulGLEquiv (K := F) M)).symm)
  ext h
  have hh := congrFun htExt0 (ι h)
  dsimp [tExt] at hh
  rw [Finset.sum_eq_single h] at hh
  · simpa using hh
  · intro h' _ hh'; simp [show ι h' ≠ ι h from fun heq ↦ hh' (ι.injective heq)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The rows of `rowSubmatrix M.1 ι` are $F$-linearly independent for $M \in \mathrm{GL}_n(F)$. -/
theorem linearIndependent_rows_rowSubmatrix {n w : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (ι : Fin w ↪ Fin n) :
    LinearIndependent F (fun h : Fin w ↦ rowSubmatrix M.1 ι h) := by
  rw [Fintype.linearIndependent_iff]; intro t ht
  have h0 : (fun j : Fin n ↦ ∑ h : Fin w, t h * rowSubmatrix M.1 ι h j) = 0 := by
    ext j; simpa [Pi.smul_apply, smul_eq_mul] using congrFun ht j
  exact congrFun ((vecMul_rowSubmatrix_eq_zero_iff M ι t).mp h0)

/-- For $M \in \mathrm{GL}_n(F)$ and $s < i \le n$, the contiguous window of $n - i + 1$ rows
starting at row $s$ is linearly independent over $F$. -/
theorem linearIndependent_rows_rowWindowSubmatrix {n i s : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (hin : i ≤ n) (hs : s < i) :
    LinearIndependent F (fun r : Fin (n - i + 1) ↦ rowWindowSubmatrix M.1 hin hs r) :=
  linearIndependent_rows_rowSubmatrix M _

/-- Row-span dimension of `rowWindowSubmatrix M.1 hin hs` equals $n - i + 1$. -/
theorem finrank_rowSpan_rowWindowSubmatrix {n i s : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (hin : i ≤ n) (hs : s < i) :
    Module.finrank F
      (Submodule.span F (Set.range fun r ↦ rowWindowSubmatrix M.1 hin hs r)) = n - i + 1 := by
  rw [finrank_span_eq_card (linearIndependent_rows_rowWindowSubmatrix M hin hs), Fintype.card_fin]

/-- Any ring endomorphism $\tau : L \to+* L$ fixing $\mathrm{algebraMap}\ F\ L$ is an injective
$F$-linear map on $L$. -/
def ringHomToLinearMap (τ : L →+* L)
    (hfix : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a) : L →ₗ[F] L where
  toFun := τ
  map_add' := τ.map_add
  map_smul' a x := by simp only [Algebra.smul_def, RingHom.id_apply, map_mul, hfix]

/-- `ringHomToLinearMap τ hfix` is injective on the field $L$. -/
theorem ringHomToLinearMap_injective (τ : L →+* L)
    (hfix : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a) :
    Function.Injective (ringHomToLinearMap τ hfix) := τ.injective

/-- Mapping an $F$-linearly independent family in $L$ by a ring endomorphism $\tau$ fixing $F$
preserves $F$-linear independence. -/
theorem linearIndependent_map_ringHom_of_fixed {ι : Type*} {v : ι → L}
    (hv : LinearIndependent F v) (τ : L →+* L)
    (hfix : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a) :
    LinearIndependent F (fun i ↦ τ (v i)) :=
  hv.map' (ringHomToLinearMap τ hfix)
    (LinearMap.ker_eq_bot.mpr (ringHomToLinearMap_injective τ hfix))

/-- Iterating a ring endomorphism $\tau$ fixing $F$ preserves $F$-linear independence. -/
theorem linearIndependent_iterate_ringHom_of_fixed {ι : Type*} {v : ι → L}
    (hv : LinearIndependent F v) (τ : L →+* L)
    (hfix : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a) (m : ℕ) :
    LinearIndependent F (fun i ↦ (τ : L → L)^[m] (v i)) := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    simpa [Function.iterate_succ_apply'] using linearIndependent_map_ringHom_of_fixed ih τ hfix

/-- If $\tau : L \to+* L$ has fixed field $F$, $\gamma_0, \ldots, \gamma_{w-1} \in L$ are
$F$-linearly independent, and $\sum_{h < w} c_h \tau^i(\gamma_h) = 0$ for all $0 \le i < w$, then
$c = 0$. -/
theorem artin_wronskian_eq_zero {w : ℕ} (τ : L →+* L)
    (hfix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin w → L} (hγ : LinearIndependent F γ) {c : Fin w → L}
    (hc : ∀ i : ℕ, i < w → ∑ h : Fin w, c h * (τ : L → L)^[i] (γ h) = 0) : c = 0 := by
  induction w with
  | zero => exact funext fun h ↦ Fin.elim0 h
  | succ w ih =>
    have hfix_alg : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a := fun a ↦
      (hfix _).mpr ⟨a, rfl⟩
    have hγ_init : LinearIndependent F (fun h : Fin w ↦ γ h.castSucc) :=
      hγ.comp _ (Fin.castSucc_injective w)
    have hc_last : c (Fin.last w) = 0 := by
      by_contra hlast
      let d : Fin w → L := fun h ↦ c h.castSucc * (c (Fin.last w))⁻¹
      have hd : ∀ i : ℕ, i < w + 1 →
          (∑ h : Fin w, d h * (τ : L → L)^[i] (γ h.castSucc)) +
            (τ : L → L)^[i] (γ (Fin.last w)) = 0 := fun i hi ↦ by
        have hsum := congrArg (· * (c (Fin.last w))⁻¹) (hc i hi)
        rw [Fin.sum_univ_castSucc, add_mul, zero_mul,
          mul_right_comm (c (Fin.last w)) _ (c (Fin.last w))⁻¹, mul_inv_cancel₀ hlast,
          one_mul, Finset.sum_mul] at hsum; rw [← hsum]
        refine congrArg (· + (τ : L → L)^[i] (γ (Fin.last w))) (Finset.sum_congr rfl fun h _ ↦ ?_)
        dsimp [d]; ring
      have hdiff : ∀ i : ℕ, i < w →
          ∑ h : Fin w, (τ (d h) - d h) * (τ : L → L)^[i] (τ (γ h.castSucc)) = 0 := fun i hi ↦ by
        have h1 := congrArg τ (hd i (Nat.lt_succ_of_lt hi))
        rw [map_add, map_zero, map_sum] at h1
        have h1' : (∑ h : Fin w, τ (d h) * (τ : L → L)^[i + 1] (γ h.castSucc)) +
            (τ : L → L)^[i + 1] (γ (Fin.last w)) = 0 := by
          rw [← h1]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun h _ ↦ ?_)
            (Function.iterate_succ_apply' (τ : L → L) i (γ (Fin.last w)))
          rw [τ.map_mul (d h), Function.iterate_succ_apply' (τ : L → L) i (γ h.castSucc)]
        have hsub := sub_eq_zero.mpr (h1'.trans (hd (i + 1) (Nat.succ_lt_succ hi)).symm)
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib] at hsub; rw [← hsub]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [sub_mul, Function.iterate_succ_apply (τ : L → L)]
      have hdiff0 := ih (linearIndependent_map_ringHom_of_fixed hγ_init τ hfix_alg) hdiff
      choose a ha using fun h : Fin w ↦ (hfix (d h)).mp (sub_eq_zero.mp (congrFun hdiff0 h))
      have hd0 := hd 0 (Nat.zero_lt_succ w)
      simp only [Function.iterate_zero, id_eq] at hd0
      let coeffF : Fin (w + 1) → F := Fin.lastCases 1 a
      have hcomb : ∑ h : Fin (w + 1), coeffF h • γ h = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [coeffF, Fin.lastCases_castSucc, Fin.lastCases_last, one_smul]; rw [← hd0]
        refine congrArg (· + γ (Fin.last w)) (Finset.sum_congr rfl fun h _ ↦ ?_)
        rw [Algebra.smul_def, ha h]
      have h10 : coeffF (Fin.last w) = 0 :=
        Fintype.linearIndependent_iff.mp hγ coeffF hcomb (Fin.last w)
      simp [coeffF] at h10
    have hc_init : (fun h : Fin w ↦ c h.castSucc) = 0 := by
      refine ih hγ_init fun i hi ↦ ?_
      have hsum := hc i (Nat.lt_succ_of_lt hi)
      rw [Fin.sum_univ_castSucc, hc_last, zero_mul, add_zero] at hsum; exact hsum
    ext h; exact Fin.lastCases hc_last (fun h₀ ↦ congrFun hc_init h₀) h

/-- If $\tau : L \to+* L$ has period $e > 0$ and fixed field $F$, then any $F$-linearly independent
family $\gamma : \mathrm{Fin}\ w \to L$ satisfies $w \le e$. -/
theorem card_le_period_of_linearIndependent {w e : ℕ} (he_pos : 0 < e) (τ : L →+* L)
    (he : ∀ x : L, (τ : L → L)^[e] x = x)
    (hfix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin w → L} (hγ : LinearIndependent F γ) : w ≤ e := by
  by_contra hlt; push Not at hlt
  let T : (Fin w → L) →ₗ[L] (Fin e → L) :=
    { toFun := fun c i ↦ ∑ h : Fin w, c h * (τ : L → L)^[(i : ℕ)] (γ h)
      map_add' := fun c₁ c₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    have hsplit := LinearMap.finrank_range_add_finrank_ker T
    have hker0 : Module.finrank L (LinearMap.ker T) = 0 := hbot ▸ finrank_bot L (Fin w → L)
    have hrng := Submodule.finrank_le (LinearMap.range T)
    rw [hker0, add_zero, Module.finrank_fin_fun] at hsplit
    rw [hsplit, Module.finrank_fin_fun] at hrng; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine hc_ne (artin_wronskian_eq_zero τ hfix hγ fun i _ ↦ ?_)
  have hrow := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨i % e, Nat.mod_lt i he_pos⟩
  dsimp [T] at hrow; simpa [iterate_mod_eq_of_iterate_eq_self he] using hrow

/-- By `artin_wronskian_eq_zero` and finite dimensionality, the $w$ rows
`fun h ↦ (τ : L → L)^[i] (γ h)` ($i : \mathrm{Fin}\ w$) are $L$-linearly independent. -/
theorem linearIndependent_rows_artinWronskian {w : ℕ} (τ : L →+* L)
    (hfix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin w → L} (hγ : LinearIndependent F γ) :
    LinearIndependent L (fun i : Fin w ↦ fun h : Fin w ↦ (τ : L → L)^[(i : ℕ)] (γ h)) := by
  let M : (Fin w → L) →ₗ[L] (Fin w → L) :=
    { toFun := fun c i ↦ ∑ h : Fin w, c h * (τ : L → L)^[(i : ℕ)] (γ h)
      map_add' := fun c₁ c₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hMinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    exact artin_wronskian_eq_zero τ hfix hγ fun i hi ↦ congrFun hc ⟨i, hi⟩
  have hMsurj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective (f := M)).mp hMinj
  rw [Fintype.linearIndependent_iff]; intro lam hlam i₀
  obtain ⟨c, hc⟩ := hMsurj (Pi.single i₀ 1)
  have hsum : ∑ i : Fin w, lam i * (M c i) = 0 := by
    calc
      ∑ i : Fin w, lam i * (M c i)
          = ∑ i : Fin w, ∑ h : Fin w, c h * (lam i * (τ : L → L)^[(i : ℕ)] (γ h)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [M]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ by ring
      _ = ∑ h : Fin w, c h * (∑ i : Fin w, lam i * (τ : L → L)^[(i : ℕ)] (γ h)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [Finset.mul_sum]
      _ = 0 := by
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have hh := congrFun hlam h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
        rw [hh, mul_zero]
  rw [hc] at hsum
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum
  exact hsum

/-- For strictly increasing $k : \mathrm{Fin}\ (s + 1) \to \mathbb{N}$,
$k(a) + (b - a) \le k(b)$ whenever $a \le b$. -/
theorem StrictMono.add_sub_le_of_le {s : ℕ} {k : Fin (s + 1) → ℕ} (hk : StrictMono k)
    {a b : Fin (s + 1)} (hab : a ≤ b) : k a + ((b : ℕ) - (a : ℕ)) ≤ k b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  have hsub : (b : ℕ) - (a : ℕ) = d := by omega
  rw [hsub]; clear hsub hab
  induction d generalizing b with
  | zero =>
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq; simp
  | succ d ih =>
    let b' : Fin (s + 1) := ⟨(a : ℕ) + d, by omega⟩
    have hstep : k b' + 1 ≤ k b := hk (Fin.lt_def.mpr (by dsimp [b']; omega))
    have hih := ih (b := b') rfl; omega

/-- If $k$ is strictly increasing and $k_s - k_0 \le t + s - 1$, then $k_{r+1} - k_r \le t$. -/
theorem roos_gap_le {s t : ℕ} {k : Fin (s + 1) → ℕ} (hk : StrictMono k)
    (hspan : k (Fin.last s) - k 0 ≤ t + s - 1) (r : Fin s) :
    k r.succ - k r.castSucc ≤ t := by
  have h1 := StrictMono.add_sub_le_of_le hk (Fin.zero_le r.castSucc)
  have h2 := StrictMono.add_sub_le_of_le hk (Fin.le_last r.succ)
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at h1 h2
  omega

private theorem exists_fin_interval {s : ℕ} (k : Fin (s + 1) → ℕ) {N : ℕ}
    (h0 : k 0 ≤ N) (hlast : N < k (Fin.last s)) :
    ∃ r : Fin s, k r.castSucc ≤ N ∧ N < k r.succ := by
  induction s with
  | zero =>
    have h0eq : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0eq] at h0; omega
  | succ s ih =>
    by_cases hmid : N < k (Fin.last s).castSucc
    · obtain ⟨r, hr1, hr2⟩ := ih (fun j ↦ k j.castSucc) h0 hmid; exact ⟨r.castSucc, hr1, hr2⟩
    · exact ⟨Fin.last s, not_lt.mp hmid, hlast⟩

/-- If $k$ is strictly increasing with consecutive gaps $k_{r+1} - k_r \le t$, then every
$m < t + s$ satisfies $k_0 + m = k_r + i$ for some $i < t$ and $r \in \mathrm{Fin}\ (s + 1)$. -/
theorem exists_roos_shift_add_eq_of_gap_le {s t : ℕ} {k : Fin (s + 1) → ℕ}
    (hk : StrictMono k) (hgap : ∀ r : Fin s, k r.succ - k r.castSucc ≤ t)
    {m : ℕ} (hm : m < t + s) :
    ∃ (i : ℕ) (r : Fin (s + 1)), i < t ∧ k r + i = k 0 + m := by
  by_cases hlast : k (Fin.last s) ≤ k 0 + m
  · have hlow : k 0 + s ≤ k (Fin.last s) := by
      simpa using StrictMono.add_sub_le_of_le hk (Fin.zero_le (Fin.last s))
    refine ⟨(k 0 + m) - k (Fin.last s), Fin.last s, by omega, by omega⟩
  · push Not at hlast
    obtain ⟨r, hr1, hr2⟩ := exists_fin_interval k (Nat.le_add_right (k 0) m) hlast
    have hstep := hgap r
    refine ⟨(k 0 + m) - k r.castSucc, r.castSucc, by omega, by omega⟩

/-- If $k$ is strictly increasing with $k_s - k_0 \le t + s - 1$, then every $m < t + s$ satisfies
$k_0 + m = k_r + i$ for some $i < t$ and $r \in \mathrm{Fin}\ (s + 1)$. -/
theorem exists_roos_shift_add_eq {s t : ℕ} {k : Fin (s + 1) → ℕ}
    (hk : StrictMono k) (hspan : k (Fin.last s) - k 0 ≤ t + s - 1) {m : ℕ} (hm : m < t + s) :
    ∃ (i : ℕ) (r : Fin (s + 1)), i < t ∧ k r + i = k 0 + m :=
  exists_roos_shift_add_eq_of_gap_le hk (roos_gap_le hk hspan) hm

/-- If $\tau : L \to+* L$ has fixed field $F$, $\gamma_0, \ldots, \gamma_{w-1} \in L$ are
$F$-linearly independent with $w \le t + s$, $k$ is strictly increasing with $k_{r+1} - k_r \le t$,
and $\sum_{h < w} c_h \tau^{i + k_r}(\gamma_h) = 0$ for all $i < t$ and $r \le s$, then $c = 0$. -/
theorem roos_wronskian_eq_zero_of_gap_le {w t s : ℕ} (hw : w ≤ t + s) (τ : L →+* L)
    (hfix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin w → L} (hγ : LinearIndependent F γ) {k : Fin (s + 1) → ℕ} (hk : StrictMono k)
    (hgap : ∀ r : Fin s, k r.succ - k r.castSucc ≤ t) {c : Fin w → L}
    (hc : ∀ (i : ℕ), i < t → ∀ r : Fin (s + 1),
      ∑ h : Fin w, c h * (τ : L → L)^[i + k r] (γ h) = 0) : c = 0 := by
  have hfix_alg : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a := fun a ↦ (hfix _).mpr ⟨a, rfl⟩
  have hγ_shift := linearIndependent_iterate_ringHom_of_fixed hγ τ hfix_alg (k 0)
  refine artin_wronskian_eq_zero τ hfix hγ_shift fun m hm ↦ ?_
  obtain ⟨i, r, hit, hir⟩ := exists_roos_shift_add_eq_of_gap_le hk hgap (lt_of_lt_of_le hm hw)
  rw [← hc i hit r]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Function.iterate_add_apply (τ : L → L), add_comm m (k 0), ← hir, add_comm (k r) i]

/-- If $\tau : L \to+* L$ has fixed field $F$, $\gamma_0, \ldots, \gamma_{w-1} \in L$ are
$F$-linearly independent with $w \le t + s$, $k$ is strictly increasing with
$k_s - k_0 \le t + s - 1$, and $\sum_{h < w} c_h \tau^{i + k_r}(\gamma_h) = 0$ for all $i < t$ and
$r \le s$, then $c = 0$. -/
theorem roos_wronskian_eq_zero {w t s : ℕ} (hw : w ≤ t + s) (τ : L →+* L)
    (hfix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin w → L} (hγ : LinearIndependent F γ) {k : Fin (s + 1) → ℕ} (hk : StrictMono k)
    (hspan : k (Fin.last s) - k 0 ≤ t + s - 1) {c : Fin w → L}
    (hc : ∀ (i : ℕ), i < t → ∀ r : Fin (s + 1),
      ∑ h : Fin w, c h * (τ : L → L)^[i + k r] (γ h) = 0) : c = 0 :=
  roos_wronskian_eq_zero_of_gap_le hw τ hfix hγ hk (roos_gap_le hk hspan) hc

/-- The Roos matrix $A_{t-1} = (A_0 \mid \theta^b(A_0) \mid \cdots \mid \theta^{b(t-1)}(A_0))$ where
$A_0 = (\theta^{k_j}(\alpha_h))_{h, j}$, so entry $(h, (i, j))$ is
$\theta^{b i + k_j}(\alpha_h)$. -/
def roosMatrix {t r : ℕ} (θ : L →+* L) (α : Fin (t + r) → L) (k : Fin (r + 1) → ℕ) (b : ℕ) :
    Matrix (Fin (t + r)) (Fin t × Fin (r + 1)) L :=
  fun h ij ↦ (θ : L → L)^[b * (ij.1 : ℕ) + k ij.2] (α h)

private lemma finrank_chain_add_le {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (s : ℕ) (U : ℕ → Submodule L V)
    (hstrict : ∀ m : Fin s, U m < U (m + 1)) :
    Module.finrank L (U 0) + s ≤ Module.finrank L (U s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hih := ih fun m ↦ hstrict m.castSucc
    have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict (Fin.last s))
    change Module.finrank L (U s) < Module.finrank L (U (s + 1)) at hlt
    omega

private lemma exists_prefix_span_lt {w t r : ℕ} (hw_pos : 0 < w) (hw : w ≤ t + r)
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ t + r - 1) :
    ∃ (r' : ℕ) (hr' : r' ≤ r), w ≤ t + r' ∧ k ⟨r', Nat.lt_succ_of_le hr'⟩ - k 0 ≤ w - 1 := by
  induction r with
  | zero => exact ⟨0, le_rfl, hw, by simp⟩
  | succ r ih =>
    by_cases hlast : k (Fin.last (r + 1)) - k 0 ≤ w - 1
    · exact ⟨r + 1, le_rfl, hw, hlast⟩
    · have hw' : w ≤ t + r := by omega
      let k' : Fin (r + 1) → ℕ := fun j ↦ k j.castSucc
      have hk' : StrictMono k' := fun i j hij ↦ hk (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hlt : k' (Fin.last r) < k (Fin.last (r + 1)) :=
        hk (Fin.castSucc_lt_last (Fin.last r))
      have h0le : k 0 ≤ k' (Fin.last r) := hk.monotone (Fin.zero_le _)
      have hk'0 : k' 0 = k 0 := rfl
      have hspan' : k' (Fin.last r) - k' 0 ≤ t + r - 1 := by omega
      obtain ⟨r', hr', hwr', hsr'⟩ := ih hw' hk' hspan'
      exact ⟨r', Nat.le_succ_of_le hr', hwr', hsr'⟩

private lemma vecMul_roosMatrix_eq_zero_of_span_lt_w {w t r e b : ℕ} (hw_pos : 0 < w)
    (hw : w ≤ t + r) (θ : L →+* L) (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : Fin w → L}
    (hα : LinearIndependent F α) {k : Fin (r + 1) → ℕ} (hk : StrictMono k)
    (hspan_w : k (Fin.last r) - k 0 ≤ w - 1) (c : Fin w → L)
    (hc : ∀ (i : ℕ), i < t → ∀ j : Fin (r + 1),
      ∑ h : Fin w, c h * (θ : L → L)^[b * i + k j] (α h) = 0) : c = 0 := by
  have hr_lt_w : r < w := by
    have h1 := StrictMono.add_sub_le_of_le hk (Fin.zero_le (Fin.last r))
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last] at h1; omega
  have ht_pos : 1 ≤ t := by omega
  by_cases he0 : e = 0
  · subst he0; have hb1 : b = 1 := by simpa using hcop
    subst hb1; exact roos_wronskian_eq_zero hw θ hfix hα hk (by omega) fun i hi j ↦ by
      simpa using hc i hi j
  have he_pos : 0 < e := Nat.pos_of_ne_zero he0
  have hfix_alg : ∀ a : F, θ (algebraMap F L a) = algebraMap F L a := fun a ↦ (hfix _).mpr ⟨a, rfl⟩
  have hα_shift := linearIndependent_iterate_ringHom_of_fixed hα θ hfix_alg (k 0)
  obtain ⟨u, hub⟩ : ∃ u : ℕ, (b * u) % e = 1 % e := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with rfl | he1
    · exact ⟨0, by simp⟩
    · obtain ⟨u, _, hbu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop he1
      exact ⟨u, hbu.trans (Nat.mod_eq_of_lt he1).symm⟩
  let R : ℕ → Fin w → L := fun m h ↦ (θ : L → L)^[m] (α h)
  let U : ℕ → Submodule L (Fin w → L) := fun m ↦
    Submodule.span L {v : Fin w → L | ∃ (i : ℕ) (j : Fin (r + 1)), i ≤ m ∧ v = R (b * i + k j)}
  have hU_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → U m₁ ≤ U m₂ := fun m₁ m₂ hm ↦
    Submodule.span_mono fun v ⟨i, j, hi, hv⟩ ↦ ⟨i, j, hi.trans hm, hv⟩
  have hU_orth : ∀ v ∈ U (t - 1), ∑ h : Fin w, c h * v h = 0 := fun v hv ↦
    Submodule.span_induction (fun _ ⟨i, j, hi, hv_eq⟩ ↦ hv_eq ▸ hc i (by omega) j) (by simp)
      (fun x y _ _ hx hy ↦ by simp [mul_add, Finset.sum_add_distrib, hx, hy])
      (fun a x _ hx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ h : Fin w, c h * (a * x h) = a * ∑ h : Fin w, c h * x h := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hx, mul_zero]) hv
  have hkill : (∀ s : ℕ, s < w → R (k 0 + s) ∈ U (t - 1)) → c = 0 := fun hR ↦ by
    refine artin_wronskian_eq_zero θ hfix hα_shift fun s hs ↦ ?_
    rw [← hU_orth (R (k 0 + s)) (hR s hs)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Function.iterate_add_apply (θ : L → L), add_comm s (k 0)]
  by_cases hcollapse : ∃ m : Fin (t - 1), U m = U ((m : ℕ) + 1)
  · obtain ⟨m, hm_eq⟩ := hcollapse
    let S : ℕ → (Fin w → L) → (Fin w → L) := fun d v h ↦ (θ : L → L)^[d] (v h)
    have hS_b : ∀ v ∈ U m, S b v ∈ U m := fun v hv ↦ by
      refine Submodule.span_induction (fun _ ⟨i, j, hi, hv_eq⟩ ↦ ?_)
        (by change (fun _ ↦ (θ : L → L)^[b] (0 : L)) ∈ U m
            have h0 : (θ : L → L)^[b] (0 : L) = 0 := by rw [← RingHom.coe_pow θ b, map_zero]
            simp_rw [h0]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by
          have hadd : S b (x + y) = S b x + S b y := by
            ext h; dsimp [S]; rw [← RingHom.coe_pow θ b, map_add, RingHom.coe_pow]
          rw [hadd]; exact Submodule.add_mem _ hx hy)
        (fun a x _ hx ↦ by
          have hsmul : S b (a • x) = ((θ : L → L)^[b] a) • S b x := by
            ext h; dsimp [S]; rw [← RingHom.coe_pow θ b, map_mul, RingHom.coe_pow]
          rw [hsmul]; exact Submodule.smul_mem _ _ hx) hv
      subst hv_eq
      have hrow : S b (R (b * i + k j)) = R (b * (i + 1) + k j) := by
        ext h; dsimp [S, R]; rw [← Function.iterate_add_apply (θ : L → L)]
        exact congrArg (fun n ↦ (θ : L → L)^[n] (α h)) (by ring)
      rw [hrow, hm_eq]; exact Submodule.subset_span ⟨i + 1, j, Nat.add_le_add_right hi 1, rfl⟩
    have hS_mul : ∀ (q : ℕ) (v : Fin w → L), v ∈ U m → S (b * q) v ∈ U m := fun q ↦ by
      induction q with
      | zero => intro v hv; simpa [S] using hv
      | succ q ih =>
        intro v hv
        have hcomp : S (b * (q + 1)) v = S b (S (b * q) v) := by
          ext h; dsimp [S]; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
        rw [hcomp]; exact hS_b _ (ih v hv)
    have hS_one : ∀ v ∈ U m, S 1 v ∈ U m := fun v hv ↦ by
      have heq : S 1 v = S (b * u) v := by
        ext h; change (θ : L → L)^[1] (v h) = (θ : L → L)^[b * u] (v h)
        rw [iterate_mod_eq_of_iterate_eq_self he 1, ← hub,
          ← iterate_mod_eq_of_iterate_eq_self he (b * u)]
      rw [heq]; exact hS_mul u v hv
    have hall : ∀ s : ℕ, R (k 0 + s) ∈ U m := fun s ↦ by
      induction s with
      | zero =>
        exact hU_mono 0 m (Nat.zero_le _) (Submodule.subset_span ⟨0, 0, le_rfl, by simp [R]⟩)
      | succ s ih =>
        have hrow : S 1 (R (k 0 + s)) = R (k 0 + (s + 1)) := by
          ext h; change θ ((θ : L → L)^[k 0 + s] (α h)) = (θ : L → L)^[k 0 + (s + 1)] (α h)
          rw [← add_assoc]; exact (Function.iterate_succ_apply' (θ : L → L) (k 0 + s) (α h)).symm
        exact hrow ▸ hS_one (R (k 0 + s)) ih
    exact hkill fun s _ ↦ hU_mono m (t - 1) (by omega) (hall s)
  · push Not at hcollapse
    have hstrict : ∀ m : Fin (t - 1), U m < U ((m : ℕ) + 1) := fun m ↦
      lt_of_le_of_ne (hU_mono m ((m : ℕ) + 1) (Nat.le_succ _)) (hcollapse m)
    let idx : Fin (r + 1) → Fin w := fun j ↦ ⟨k j - k 0, by
      have h1 := hk.monotone (Fin.zero_le j); have h2 := hk.monotone (Fin.le_last j); omega⟩
    have hidx_inj : Function.Injective idx := fun j₁ j₂ hij ↦ by
      have hval : k j₁ - k 0 = k j₂ - k 0 := congrArg Fin.val hij
      have h1 := hk.monotone (Fin.zero_le j₁); have h2 := hk.monotone (Fin.zero_le j₂)
      exact hk.injective (by omega)
    have hind_U0 : LinearIndependent L (fun j : Fin (r + 1) ↦ R (k j)) := by
      convert (linearIndependent_rows_artinWronskian θ hfix hα_shift).comp idx hidx_inj using 2
        with j
      ext h; dsimp [R, idx]; rw [← Function.iterate_add_apply (θ : L → L),
        Nat.sub_add_cancel (hk.monotone (Fin.zero_le j))]
    have hspan_U0 : Submodule.span L (Set.range fun j : Fin (r + 1) ↦ R (k j)) ≤ U 0 :=
      Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.subset_span ⟨0, j, le_rfl, by simp [R]⟩
    have hU0_ge : r + 1 ≤ Module.finrank L (U 0) := by
      simpa [finrank_span_eq_card hind_U0] using Submodule.finrank_mono hspan_U0
    have hchain := finrank_chain_add_le (t - 1) U hstrict
    have hUt_eq_top : U (t - 1) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    exact hkill fun s _ ↦ hUt_eq_top ▸ Submodule.mem_top

/-- When $\alpha_0, \ldots, \alpha_{w-1} \in L$ are linearly independent over $F = L^\theta$ with
$w \le t + r$, $\theta^e = \mathrm{id}$ with $\gcd(b, e) = 1$, and $k_0 < \cdots < k_r$ satisfies
$k_r - k_0 \le t + r - 1$, every vector $c \in L^w$ satisfying
$\sum_{h < w} c_h \theta^{b i + k_j}(\alpha_h) = 0$ for all $i < t$ and $j \le r$ is zero. -/
theorem vecMul_roosMatrix_eq_zero_of_le {w t r e b : ℕ} (hw : w ≤ t + r) (θ : L →+* L)
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : Fin w → L} (hα : LinearIndependent F α)
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ t + r - 1)
    (c : Fin w → L)
    (hc : ∀ (i : ℕ), i < t → ∀ j : Fin (r + 1),
      ∑ h : Fin w, c h * (θ : L → L)^[b * i + k j] (α h) = 0) :
    c = 0 := by
  by_cases hw0 : w = 0
  · subst hw0; ext h; exact Fin.elim0 h
  have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
  obtain ⟨r', hr', hwr', hsr'⟩ := exists_prefix_span_lt hw_pos hw hk hspan
  let k' : Fin (r' + 1) → ℕ := fun j ↦ k ⟨(j : ℕ), by omega⟩
  have hk' : StrictMono k' := fun j₁ j₂ hij ↦ hk (Fin.lt_def.mpr hij)
  exact vecMul_roosMatrix_eq_zero_of_span_lt_w hw_pos hwr' θ he hcop hfix hα hk' hsr' c
    fun i hi j ↦ hc i hi ⟨(j : ℕ), by omega⟩

/-- When $\alpha_0, \ldots, \alpha_{t+r-1} \in L$ are linearly independent over $F = L^\theta$,
$\theta^e = \mathrm{id}$ with $\gcd(b, e) = 1$, and $k_0 < \cdots < k_r$ satisfies
$k_r - k_0 \le t + r - 1$, `roosMatrix θ α k b` has trivial left kernel. -/
theorem vecMul_roosMatrix_eq_zero_iff {t r e b : ℕ} (θ : L →+* L)
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : Fin (t + r) → L} (hα : LinearIndependent F α)
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ t + r - 1)
    (c : Fin (t + r) → L) :
    (fun ij : Fin t × Fin (r + 1) ↦ ∑ h : Fin (t + r), c h * roosMatrix θ α k b h ij) = 0 ↔
      c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by subst hc; ext ij; simp⟩
  exact vecMul_roosMatrix_eq_zero_of_le (le_refl (t + r)) θ he hcop hfix hα hk hspan c
    fun i hit j ↦ congrFun h0 (⟨i, hit⟩, j)

/-- When $\alpha_0, \ldots, \alpha_{t+r-1} \in L$ are linearly independent over $F = L^\theta$,
$\theta^e = \mathrm{id}$ with $\gcd(b, e) = 1$, and $k_0 < \cdots < k_r$ satisfies
$k_r - k_0 \le t + r - 1$, the rows of `roosMatrix θ α k b` are $L$-linearly independent. -/
theorem linearIndependent_rows_roosMatrix {t r e b : ℕ} (θ : L →+* L)
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : Fin (t + r) → L} (hα : LinearIndependent F α)
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ t + r - 1) :
    LinearIndependent L (fun h : Fin (t + r) ↦ roosMatrix θ α k b h) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 :
      (fun ij : Fin t × Fin (r + 1) ↦ ∑ h : Fin (t + r), c h * roosMatrix θ α k b h ij) = 0 := by
    ext ij; simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc ij
  exact congrFun ((vecMul_roosMatrix_eq_zero_iff θ he hcop hfix hα hk hspan c).mp h0)

end RoosMatrices

end Papers.arxiv_2507_17571
