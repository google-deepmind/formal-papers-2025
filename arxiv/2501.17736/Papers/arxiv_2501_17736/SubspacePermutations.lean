module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.Combinatorics.GraphFactor.Petersen
import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.FieldTheory.Finiteness

/-!
# Binary Grassmannians, Dual Subspaces, Coset Representatives, and Subspace Permutations

This module formalizes the binary vector-space preliminaries and combinatorial subspace
intersection results of Section 2 of Schleppy and Soljanin (`arXiv:2501.17736v2`):

1. **Binary Grassmannians and dual subspaces**: `BinSubspace n k` as
   `Grassmannian (ZMod 2) k (Fin n → ZMod 2)`, cardinality `qBinom 2 n k`, nonemptiness for
   $k \le n$, the standard dot-product bilinear form `dotBilin n`, and the orthogonal dual
   subspace $W^\perp \in \mathrm{Gr}_2(n, n - k)$ (`dualSubspace`, `dualSubspaceEquiv`).
2. **Coset representatives**: `IsCosetRepSet` and canonical `cosetReps W`, together with
   representative-independence for coset-invariant sums and full-space decomposition over cosets.
3. **Subspace intersection enumeration**: exact formula
   $f(n, k, m) = 2^{(k-m)^2} \binom{n-k}{k-m}_2 \binom{k}{m}_2$ for the number of subspaces
   $V \in \mathrm{Gr}_2(n, k)$ meeting $W$ in dimension $m$ (`card_binSubspace_finrank_inf_eq`),
   and the $q$-Vandermonde partition identity `sum_subspaceIntersectionCount`.
4. **Mutually orthogonal subspace permutations**: existence of $f(n, k, m)$ mutually orthogonal
   permutations on $\mathrm{Gr}_2(n, k)$ with the $m$-intersection property via Petersen's
   $2$-factorization (`exists_orthogonal_perms_m_intersection`), and the full partition into
   $\binom{n}{k}_2$ mutually orthogonal permutations (`exists_orthogonal_perms_all`).

## Main declarations

- `Papers.arxiv_2501_17736.BinSubspace`, `Papers.arxiv_2501_17736.card_binSubspace`,
  `Papers.arxiv_2501_17736.nonempty_binSubspace`: binary Grassmannian $\mathrm{Gr}_2(n, k)$,
  its cardinality $\binom{n}{k}_2$, and nonemptiness for $k \le n$.
- `Papers.arxiv_2501_17736.dotBilin`, `Papers.arxiv_2501_17736.dualSubmodule`,
  `Papers.arxiv_2501_17736.dualSubspace`, `Papers.arxiv_2501_17736.dualSubspaceEquiv`:
  standard dot-product bilinear form and orthogonal complement $W^\perp$.
- `Papers.arxiv_2501_17736.IsCosetRepSet`, `Papers.arxiv_2501_17736.cosetReps`,
  `Papers.arxiv_2501_17736.sum_cosetRepSet_eq`,
  `Papers.arxiv_2501_17736.sum_univ_eq_sum_cosetRepSet_sum_submodule`: coset representative sets
  $\mathrm{CS}(W)$ and coset summation identities.
- `Papers.arxiv_2501_17736.subspaceIntersectionCount`,
  `Papers.arxiv_2501_17736.card_binSubspace_finrank_inf_eq`,
  `Papers.arxiv_2501_17736.sum_subspaceIntersectionCount`: intersection counting formula and
  $q$-Vandermonde partition sum.
- `Papers.arxiv_2501_17736.HasIntersectionProp`,
  `Papers.arxiv_2501_17736.MutuallyOrthogonalPerms`,
  `Papers.arxiv_2501_17736.exists_orthogonal_perms_m_intersection`,
  `Papers.arxiv_2501_17736.exists_orthogonal_perms_all`: mutually orthogonal permutations on
  $\mathrm{Gr}_2(n, k)$ with prescribed intersection dimensions.

## Source correspondence

- `Allerton2025.tex`:
  - `\label{lem:subspaces}`: `card_binSubspace_finrank_inf_eq`
  - `\label{lem:subspacePermutations}`: `exists_orthogonal_perms_m_intersection`
  - Section 2 corollary: `exists_orthogonal_perms_all`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17736

section GrassmannianAndDual

/-- The binary Grassmannian $\mathrm{Gr}_2(n, k)$ of $k$-dimensional subspaces of $\mathbb{F}_2^n$.
-/
abbrev BinSubspace (n k : ℕ) : Type :=
  Grassmannian (ZMod 2) k (Fin n → ZMod 2)

/-- Equivalence between `BinSubspace n k` and the subtype of $k$-dimensional submodules of
$\mathbb{F}_2^n$. -/
def binSubspaceEquivSubtype (n k : ℕ) :
    BinSubspace n k ≃ {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W = k}
    where
  toFun W := ⟨W.submodule, W.finrank_submodule⟩
  invFun W := ⟨W.1, inferInstance, W.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration instance on the binary Grassmannian $\mathrm{Gr}_2(n, k)$. -/
noncomputable scoped instance instFintypeBinSubspace (n k : ℕ) : Fintype (BinSubspace n k) :=
  Fintype.ofEquiv _ (binSubspaceEquivSubtype n k).symm

/-- Finite enumeration instance on any submodule $W \le \mathbb{F}_2^n$. -/
noncomputable scoped instance instFintypeSubmoduleZModTwo {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Fintype W := by
  classical
  exact Subtype.fintype (· ∈ W)

/-- The cardinality of $\mathrm{Gr}_2(n, k)$ is the Gaussian $2$-binomial coefficient
$\binom{n}{k}_2$. -/
theorem card_binSubspace (n k : ℕ) :
    Fintype.card (BinSubspace n k) = qBinom 2 n k := by
  classical
  have h := Submodule.natCard_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) k
  rw [Nat.card_zmod, Module.finrank_fin_fun] at h
  rw [Fintype.card_congr (binSubspaceEquivSubtype n k), ← Nat.card_eq_fintype_card]
  exact h

/-- For $k \le n$, the binary Grassmannian $\mathrm{Gr}_2(n, k)$ is nonempty. -/
theorem nonempty_binSubspace {n k : ℕ} (hkn : k ≤ n) : Nonempty (BinSubspace n k) := by
  have hle : k ≤ Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
    rw [finrank_top, Module.finrank_fin_fun]
    exact hkn
  obtain ⟨W, _, hdim⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) hle
  exact ⟨⟨W, inferInstance, hdim⟩⟩

/-- The standard dot-product bilinear form $x \cdot y = \sum_{i=0}^{n-1} x_i y_i$ on
$\mathbb{F}_2^n$. -/
def dotBilin (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (· ⬝ᵥ ·)
    (fun x y z ↦ add_dotProduct x y z)
    (fun c x y ↦ smul_dotProduct c x y)
    (fun x y z ↦ dotProduct_add x y z)
    (fun c x y ↦ dotProduct_smul c x y)

@[simp, grind =]
theorem dotBilin_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    dotBilin n x y = x ⬝ᵥ y :=
  rfl

/-- The standard dot-product bilinear form on $\mathbb{F}_2^n$ is reflexive. -/
theorem dotBilin_isRefl (n : ℕ) : (dotBilin n).IsRefl :=
  fun x y h ↦ by rw [dotBilin_apply, dotProduct_comm, ← dotBilin_apply, h]

/-- The standard dot-product bilinear form on $\mathbb{F}_2^n$ is nondegenerate. -/
theorem dotBilin_nondegenerate (n : ℕ) : (dotBilin n).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext i
    simpa [dotBilin_apply] using hx (Pi.single i 1)
  · ext i
    simpa [dotBilin_apply] using hy (Pi.single i 1)

/-- The orthogonal complement
$W^\perp = \{y \in \mathbb{F}_2^n : \forall x \in W,\, x \cdot y = 0\}$ of a subspace
$W \le \mathbb{F}_2^n$. -/
def dualSubmodule {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  (dotBilin n).orthogonal W

/-- Membership characterization for `dualSubmodule`: $y \in W^\perp$ iff $x \cdot y = 0$ for all
$x \in W$. -/
@[simp, grind =]
theorem mem_dualSubmodule_iff {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {y : Fin n → ZMod 2} :
    y ∈ dualSubmodule W ↔ ∀ x ∈ W, x ⬝ᵥ y = 0 :=
  Iff.rfl

/-- Double dual involution: $(W^\perp)^\perp = W$ for every subspace $W \le \mathbb{F}_2^n$. -/
@[simp]
theorem dualSubmodule_dualSubmodule {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dualSubmodule (dualSubmodule W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal (dotBilin_nondegenerate n) (dotBilin_isRefl n) W

/-- Dimension of the dual subspace: $\dim(W^\perp) = n - \dim(W)$. -/
theorem finrank_dualSubmodule {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (dualSubmodule W) = n - Module.finrank (ZMod 2) W := by
  rw [dualSubmodule, LinearMap.BilinForm.finrank_orthogonal (dotBilin_nondegenerate n) W,
    Module.finrank_fin_fun]

/-- Duality reverses and interchanges intersections and sums:
$(V \sqcap W)^\perp = V^\perp \sqcup W^\perp$. -/
theorem dualSubmodule_inf_eq_sup_dualSubmodule {n : ℕ}
    (V W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dualSubmodule (V ⊓ W) = dualSubmodule V ⊔ dualSubmodule W := by
  refine le_antisymm ?_ (sup_le
    (LinearMap.BilinForm.orthogonal_le inf_le_left)
    (LinearMap.BilinForm.orthogonal_le inf_le_right))
  have hle_inf : dualSubmodule (dualSubmodule V ⊔ dualSubmodule W) ≤ V ⊓ W := by
    refine le_inf ?_ ?_
    · conv_rhs => rw [← dualSubmodule_dualSubmodule V]
      exact LinearMap.BilinForm.orthogonal_le le_sup_left
    · conv_rhs => rw [← dualSubmodule_dualSubmodule W]
      exact LinearMap.BilinForm.orthogonal_le le_sup_right
  calc
    dualSubmodule (V ⊓ W)
        ≤ dualSubmodule (dualSubmodule (dualSubmodule V ⊔ dualSubmodule W)) :=
          LinearMap.BilinForm.orthogonal_le hle_inf
    _ = dualSubmodule V ⊔ dualSubmodule W := dualSubmodule_dualSubmodule _

/-- The dual subspace $W^\perp \in \mathrm{Gr}_2(n, n - k)$ of $W \in \mathrm{Gr}_2(n, k)$. -/
def dualSubspace {n k : ℕ} (W : BinSubspace n k) : BinSubspace n (n - k) :=
  ⟨dualSubmodule W.submodule, inferInstance, by
    rw [finrank_dualSubmodule, W.finrank_submodule]⟩

@[simp]
theorem dualSubspace_submodule {n k : ℕ} (W : BinSubspace n k) :
    (dualSubspace W).submodule = dualSubmodule W.submodule :=
  rfl

/-- Applying `dualSubspace` twice recovers $W$ up to the index cast $n - (n - k) = k$. -/
theorem dualSubspace_dualSubspace_submodule {n k : ℕ} (W : BinSubspace n k) :
    (dualSubspace (dualSubspace W)).submodule = W.submodule := by
  simp

/-- The canonical duality bijection $\mathrm{Gr}_2(n, k) \simeq \mathrm{Gr}_2(n, n - k)$ for
$k \le n$. -/
def dualSubspaceEquiv {n k : ℕ} (hkn : k ≤ n) : BinSubspace n k ≃ BinSubspace n (n - k) where
  toFun := dualSubspace
  invFun U := ⟨dualSubmodule U.submodule, inferInstance, by
    rw [finrank_dualSubmodule, U.finrank_submodule, Nat.sub_sub_self hkn]⟩
  left_inv W := Grassmannian.ext (dualSubmodule_dualSubmodule W.submodule)
  right_inv U := Grassmannian.ext (dualSubmodule_dualSubmodule U.submodule)

@[simp]
theorem dualSubspaceEquiv_apply {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k) :
    dualSubspaceEquiv hkn W = dualSubspace W :=
  rfl

end GrassmannianAndDual

section CosetRepresentatives

/-- A finite subset $S \subseteq \mathbb{F}_2^n$ is a complete set of coset representatives
$\mathrm{CS}(W)$ for $W \le \mathbb{F}_2^n$ if it contains a unique representative from every coset
of $W$. -/
def IsCosetRepSet {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ q : (Fin n → ZMod 2) ⧸ W, ∃! x ∈ S, QuotientAddGroup.mk x = q

theorem isCosetRepSet_iff {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) :
    IsCosetRepSet W S ↔ ∀ q : (Fin n → ZMod 2) ⧸ W, ∃! x ∈ S, QuotientAddGroup.mk x = q :=
  Iff.rfl

/-- Canonical choice of coset representatives $\mathrm{CS}(W) \subseteq \mathbb{F}_2^n$ for a
subspace $W \le \mathbb{F}_2^n$. -/
noncomputable def cosetReps {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.image (Quotient.out : (Fin n → ZMod 2) ⧸ W → Fin n → ZMod 2)

/-- The canonical set `cosetReps W` is a complete set of coset representatives for $W$. -/
theorem isCosetRepSet_cosetReps {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsCosetRepSet W (cosetReps W) := by
  classical
  intro q
  refine ⟨Quotient.out q, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), Quotient.out_eq q⟩, ?_⟩
  rintro y ⟨hy, rfl⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hy
  exact congrArg Quotient.out (Quotient.out_eq q').symm

/-- Any complete set of coset representatives is nonempty (since $0 + W$ has a representative). -/
theorem IsCosetRepSet.nonempty {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet W S) : S.Nonempty := by
  obtain ⟨x, ⟨hx, -⟩, -⟩ := hS 0
  exact ⟨x, hx⟩

/-- For any coset representative set $S$ of $W$ and any $y \in \mathbb{F}_2^n$, there exist unique
$x \in S$ and $u \in W$ such that $y = x + u$. -/
theorem IsCosetRepSet.existsUnique_add {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet W S) (y : Fin n → ZMod 2) :
    ∃! p : {x // x ∈ S} × W, p.1.1 + p.2.1 = y := by
  obtain ⟨x, ⟨hx, hqx⟩, huniq⟩ := hS (QuotientAddGroup.mk y)
  have hsub : y - x ∈ W := by
    change y - x ∈ W.toAddSubgroup
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact hqx.symm
  refine ⟨(⟨x, hx⟩, ⟨y - x, hsub⟩), add_sub_cancel x y, ?_⟩
  rintro ⟨⟨x', hx'⟩, ⟨u', hu'⟩⟩ heq
  have hqx' : (QuotientAddGroup.mk x' : (Fin n → ZMod 2) ⧸ W) = QuotientAddGroup.mk y := by
    rw [← heq, QuotientAddGroup.eq_iff_sub_mem]
    simpa [sub_add_cancel_left] using W.neg_mem hu'
  have hx_eq : x' = x := huniq x' ⟨hx', hqx'⟩
  subst hx_eq
  have hu_eq : u' = y - x' := eq_sub_of_add_eq' heq
  subst hu_eq
  rfl

/-- Summing any function over $\mathbb{F}_2^n$ decomposes as a double sum over
$x \in \mathrm{CS}(W)$ and $u \in W$. -/
theorem sum_univ_eq_sum_cosetRepSet_sum_submodule {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {S : Finset (Fin n → ZMod 2)}
    (hS : IsCosetRepSet W S) {M : Type*} [AddCommMonoid M] (f : (Fin n → ZMod 2) → M) :
    ∑ y : Fin n → ZMod 2, f y = ∑ x ∈ S, ∑ u : W, f (x + u.1) := by
  classical
  have hsum :
      ∑ y : Fin n → ZMod 2, f y =
        ∑ p : {x // x ∈ S} × W, f (p.1.1 + p.2.1) := by
    refine Finset.sum_bij'
      (fun y _ ↦ Classical.choose (hS.existsUnique_add y))
      (fun p _ ↦ p.1.1 + p.2.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y _ ↦ (Classical.choose_spec (hS.existsUnique_add y)).1)
      (fun p _ ↦
        (hS.existsUnique_add (p.1.1 + p.2.1)).unique
          (Classical.choose_spec (hS.existsUnique_add (p.1.1 + p.2.1))).1 rfl)
      (fun y _ ↦ congrArg f (Classical.choose_spec (hS.existsUnique_add y)).1.symm)
  rw [hsum, Fintype.sum_prod_type, ← Finset.sum_coe_sort S]

/-- Any sum over a coset representative set $S$ of a coset-invariant function equals the sum over
the canonical representative set `cosetReps W`. -/
theorem sum_cosetRepSet_eq {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet W S)
    {M : Type*} [AddCommMonoid M] (f : (Fin n → ZMod 2) → M)
    (hf : ∀ x : Fin n → ZMod 2, ∀ u ∈ W, f (x + u) = f x) :
    ∑ x ∈ S, f x = ∑ x ∈ cosetReps W, f x := by
  classical
  have h1 : (∑ x ∈ S, f x) = ∑ q : (Fin n → ZMod 2) ⧸ W,
      f (Classical.choose (hS q).exists) := by
    refine Finset.sum_bij'
      (fun x _ ↦ QuotientAddGroup.mk x)
      (fun q _ ↦ Classical.choose (hS q).exists)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q _ ↦ (Classical.choose_spec (hS q).exists).1)
      (fun x hx ↦
        (hS (QuotientAddGroup.mk x)).unique (Classical.choose_spec (hS _).exists) ⟨hx, rfl⟩)
      (fun q _ ↦ (Classical.choose_spec (hS q).exists).2)
      (fun x _ ↦ ?_)
    have hqx : (QuotientAddGroup.mk (Classical.choose (hS (QuotientAddGroup.mk x)).exists) :
        (Fin n → ZMod 2) ⧸ W) = QuotientAddGroup.mk x :=
      (Classical.choose_spec (hS (QuotientAddGroup.mk x)).exists).2
    have hmem : Classical.choose (hS (QuotientAddGroup.mk x)).exists - x ∈ W := by
      change Classical.choose (hS (QuotientAddGroup.mk x)).exists - x ∈ W.toAddSubgroup
      rwa [← QuotientAddGroup.eq_iff_sub_mem]
    have hadd := hf x _ hmem
    rw [add_sub_cancel] at hadd
    exact hadd.symm
  have h2 : (∑ x ∈ cosetReps W, f x) = ∑ q : (Fin n → ZMod 2) ⧸ W,
      f (Classical.choose (hS q).exists) := by
    refine Finset.sum_bij'
      (fun x _ ↦ QuotientAddGroup.mk x)
      (fun q _ ↦ Quotient.out q)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ q))
      (fun x hx ↦ ?_)
      (fun q _ ↦ Quotient.out_eq q)
      (fun x _ ↦ ?_)
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      exact congrArg Quotient.out (Quotient.out_eq q)
    · have hqx : (QuotientAddGroup.mk (Classical.choose (hS (QuotientAddGroup.mk x)).exists) :
          (Fin n → ZMod 2) ⧸ W) = QuotientAddGroup.mk x :=
        (Classical.choose_spec (hS (QuotientAddGroup.mk x)).exists).2
      have hmem : Classical.choose (hS (QuotientAddGroup.mk x)).exists - x ∈ W := by
        change Classical.choose (hS (QuotientAddGroup.mk x)).exists - x ∈ W.toAddSubgroup
        rwa [← QuotientAddGroup.eq_iff_sub_mem]
      have hadd := hf x _ hmem
      rw [add_sub_cancel] at hadd
      exact hadd.symm
  exact h1.trans h2.symm

/-- The cardinality of any coset representative set `S` of a subspace $W \le \mathbb{F}_2^n$ of
dimension $k$ is $2^{n - k}$. -/
theorem card_cosetRepSet {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {S : Finset (Fin n → ZMod 2)} (hS : IsCosetRepSet W S) :
    S.card = 2 ^ (n - Module.finrank (ZMod 2) W) := by
  classical
  have hWcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rwa [ZMod.card] at hcard
  have htot := sum_univ_eq_sum_cosetRepSet_sum_submodule hS (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul, mul_one] at htot
  rw [hWcard] at htot
  have hle : Module.finrank (ZMod 2) W ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  have hpow : 2 ^ (n - Module.finrank (ZMod 2) W) * 2 ^ Module.finrank (ZMod 2) W = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) (htot.symm.trans hpow.symm)

/-- The cardinality of `cosetReps W` is $2^{n - \dim(W)}$. -/
theorem card_cosetReps {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (cosetReps W).card = 2 ^ (n - Module.finrank (ZMod 2) W) :=
  card_cosetRepSet (isCosetRepSet_cosetReps W)

/-- The cardinality of `cosetReps (dualSubmodule W)` for $W \in \mathrm{Gr}_2(n, k)$ ($k \le n$)
is $2^k$. -/
theorem card_cosetReps_dual {n k : ℕ} (hkn : k ≤ n) (W : BinSubspace n k) :
    (cosetReps (dualSubmodule W.submodule)).card = 2 ^ k := by
  rw [card_cosetReps, finrank_dualSubmodule, W.finrank_submodule, Nat.sub_sub_self hkn]

end CosetRepresentatives

section SubspaceIntersectionCounting

/-- The intersection counting function
$f(n, k, m) = 2^{(k-m)^2} \binom{n-k}{k-m}_2 \binom{k}{m}_2$. -/
def subspaceIntersectionCount (n k m : ℕ) : ℕ :=
  2 ^ ((k - m) ^ 2) * qBinom 2 (n - k) (k - m) * qBinom 2 k m

theorem subspaceIntersectionCount_def (n k m : ℕ) :
    subspaceIntersectionCount n k m =
      2 ^ ((k - m) ^ 2) * qBinom 2 (n - k) (k - m) * qBinom 2 k m :=
  rfl

/-- For $W \in \mathrm{Gr}_2(n, k)$ and $m \le k$, the number of subspaces
$V \in \mathrm{Gr}_2(n, k)$ satisfying $\dim(V \cap W) = m$ equals
$2^{(k-m)^2} \binom{n-k}{k-m}_2 \binom{k}{m}_2$. -/
theorem card_binSubspace_finrank_inf_eq {n k m : ℕ} (hmk : m ≤ k) (W : BinSubspace n k) :
    (Finset.univ.filter fun V : BinSubspace n k ↦
      Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m).card =
      subspaceIntersectionCount n k m := by
  classical
  have hsub := Submodule.card_finrank_eq_and_finrank_inf_eq
    (F := ZMod 2) (V := Fin n → ZMod 2) W.submodule hmk
  rw [ZMod.card, Module.finrank_fin_fun, W.finrank_submodule] at hsub
  have hcard :
      (Finset.univ.filter fun V : BinSubspace n k ↦
        Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m).card =
        (Finset.univ.filter fun b : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
          Module.finrank (ZMod 2) b = k ∧ Module.finrank (ZMod 2) ↥(b ⊓ W.submodule) = m).card := by
    refine Finset.card_bij'
      (fun V _ ↦ V.submodule)
      (fun b hb ↦ ⟨b, inferInstance, (Finset.mem_filter.mp hb).2.1⟩)
      (fun V hV ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, V.finrank_submodule, (Finset.mem_filter.mp hV).2⟩)
      (fun b hb ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  rw [hcard, hsub, subspaceIntersectionCount_def, sq]
  ring

/-- The $q$-Vandermonde partition identity: for $k \le n$,
$\sum_{m=0}^k f(n, k, m) = \binom{n}{k}_2$. -/
theorem sum_subspaceIntersectionCount {n k : ℕ} (hkn : k ≤ n) :
    ∑ m ∈ Finset.range (k + 1), subspaceIntersectionCount n k m = qBinom 2 n k := by
  classical
  obtain ⟨W⟩ := nonempty_binSubspace hkn
  have hpart :
      (Finset.univ : Finset (BinSubspace n k)) =
        (Finset.range (k + 1)).biUnion (fun m ↦ Finset.univ.filter fun V : BinSubspace n k ↦
          Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m) := by
    ext V
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule), ?_, rfl⟩
    have hle : Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) ≤
        Module.finrank (ZMod 2) V.submodule := Submodule.finrank_mono inf_le_left
    rw [V.finrank_submodule] at hle
    omega
  have hdisj :
      (↑(Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint
        (fun m ↦ Finset.univ.filter fun V : BinSubspace n k ↦
          Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m) := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun V hV₁ hV₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV₁ hV₂
    exact hne (hV₁.symm.trans hV₂)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, card_binSubspace, Finset.card_biUnion hdisj] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hm
  exact (card_binSubspace_finrank_inf_eq hm W).symm

end SubspaceIntersectionCounting

section SubspacePermutations

/-- A permutation $\pi$ of $\mathrm{Gr}_2(n, k)$ has the $m$-intersection property if
$\dim(W \cap \pi(W)) = m$ for every $W \in \mathrm{Gr}_2(n, k)$. -/
def HasIntersectionProp {n k : ℕ} (m : ℕ) (π : Equiv.Perm (BinSubspace n k)) : Prop :=
  ∀ W : BinSubspace n k, Module.finrank (ZMod 2) ↥(W.submodule ⊓ (π W).submodule) = m

@[simp, grind =]
theorem hasIntersectionProp_iff {n k : ℕ} (m : ℕ) (π : Equiv.Perm (BinSubspace n k)) :
    HasIntersectionProp m π ↔
      ∀ W : BinSubspace n k, Module.finrank (ZMod 2) ↥(W.submodule ⊓ (π W).submodule) = m :=
  Iff.rfl

/-- A family of permutations $\{\pi_i\}_{i \in \iota}$ on $\alpha$ is mutually orthogonal if
$\pi_i(x) \ne \pi_j(x)$ whenever $i \ne j$ and $x \in \alpha$. -/
def MutuallyOrthogonalPerms {α ι : Type*} (π : ι → Equiv.Perm α) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : α, π i x ≠ π j x

@[simp, grind =]
theorem mutuallyOrthogonalPerms_iff {α ι : Type*} (π : ι → Equiv.Perm α) :
    MutuallyOrthogonalPerms π ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : α, π i x ≠ π j x :=
  Iff.rfl

private def walkDir {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    {a b : V} → G.Walk a b → V → V → ℕ
  | _, _, .nil, _, _ => 0
  | a, _, .cons (v := c) _ q, x, y =>
      (if x = a ∧ y = c then 1 else 0) + walkDir q x y

private lemma walkDir_diag {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) : walkDir p v v = 0 := by
  induction p with
  | nil => rfl
  | @cons u w _ huw _ ih =>
    have hne : ¬ (v = u ∧ v = w) := fun ⟨h1, h2⟩ ↦ huw.ne (h1.symm.trans h2)
    simp [walkDir, hne, ih]

private lemma walkDir_add_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x y : V} (hxy : x ≠ y) :
    walkDir p x y + walkDir p y x = p.edges.count s(x, y) := by
  induction p with
  | nil => simp [walkDir]
  | @cons u w _ _ q ih =>
    have hhead : (if x = u ∧ y = w then 1 else 0) + (if y = u ∧ x = w then 1 else 0) =
        if s(u, w) = s(x, y) then 1 else 0 := by
      simp only [Sym2.eq_iff]
      by_cases h1 : x = u ∧ y = w
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hxy, hxy.symm]
      · by_cases h2 : y = u ∧ x = w
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1]
        · have h3 : ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) := by tauto
          simp [h1, h2, h3]
    simp only [SimpleGraph.Walk.edges_cons, List.count_cons, beq_iff_eq, walkDir]
    omega

private lemma walkDir_add_symm_of_isTrail {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsTrail) {x y : V} (hxy : x ≠ y) :
    walkDir p x y + walkDir p y x = if s(x, y) ∈ p.edges then 1 else 0 := by
  rw [walkDir_add_symm p hxy]
  by_cases hmem : s(x, y) ∈ p.edges
  · simp [hmem, List.count_eq_one_of_mem hp.edges_nodup hmem]
  · simp [hmem, List.count_eq_zero.mpr hmem]

private lemma sum_walkDir_out_balance {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (v : V) :
    (∑ y : V, walkDir p v y) + (if v = b then 1 else 0) =
      (∑ x : V, walkDir p x v) + (if v = a then 1 else 0) := by
  induction p with
  | nil => rfl
  | @cons u w _ _ q ih =>
    have hout : ∑ y : V, walkDir (.cons ‹G.Adj u w› q) v y =
        (if v = u then 1 else 0) + ∑ y : V, walkDir q v y := by
      simp_rw [walkDir, Finset.sum_add_distrib]
      congr 1
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]
    have hin : ∑ x : V, walkDir (.cons ‹G.Adj u w› q) x v =
        (if v = w then 1 else 0) + ∑ x : V, walkDir q x v := by
      simp_rw [walkDir, Finset.sum_add_distrib]
      congr 1
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw]
    rw [hout, hin]
    omega

private lemma sum_walkDir_eq_of_closed {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (v : V) :
    ∑ y : V, walkDir p v y = ∑ x : V, walkDir p x v :=
  Nat.add_right_cancel (sum_walkDir_out_balance p v)

private lemma exists_balanced_orientation_two_regular {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hreg : F.IsRegularOfDegree 2) :
    ∃ dir : V × V → ℕ,
      (∀ u v : V, dir (u, v) + dir (v, u) = if F.Adj u v then 1 else 0) ∧
      (∀ v : V, ∑ y : V, dir (v, y) = 1) ∧
      (∀ v : V, ∑ x : V, dir (x, v) = 1) := by
  classical
  have heven : ∀ v : V, Even (F.degree v) := fun v ↦ ⟨1, by rw [hreg v]⟩
  obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ :=
    F.forall_even_degree_iff_hasCycleDecomposition.mp heven
  let dir : V × V → ℕ := fun p ↦ ∑ i : Fin k, walkDir (c i) p.1 p.2
  have hsum : ∀ x y : V, dir (x, y) + dir (y, x) = if F.Adj x y then 1 else 0 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      simp [dir, walkDir_diag]
    · rw [← Finset.sum_add_distrib]
      simp_rw [fun i ↦ walkDir_add_symm_of_isTrail (hcyc i).isTrail hxy,
        ← SimpleGraph.Walk.mem_edgeSet]
      by_cases hadj : F.Adj x y
      · have hmem : s(x, y) ∈ ⋃ i, (c i).edgeSet := by
          rw [hunion, SimpleGraph.mem_edgeSet]; exact hadj
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
        have huniq : ∀ j : Fin k, (if s(x, y) ∈ (c j).edgeSet then 1 else 0) =
            if j = i₀ then 1 else 0 := fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · have hnot : s(x, y) ∉ (c j).edgeSet := fun hmem_j ↦
              Set.disjoint_left.mp (hdisj hj) hmem_j hi₀
            simp [hj, hnot]
        simp_rw [huniq]
        simp [hadj]
      · simp only [hadj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : s(x, y) ∉ (c i).edgeSet := fun hi ↦
          hadj (F.mem_edgeSet.mp (hunion ▸ Set.mem_iUnion.mpr ⟨i, hi⟩))
        simp [hnot]
  have hbal : ∀ v : V, ∑ y : V, dir (v, y) = ∑ x : V, dir (x, v) := fun v ↦ by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_walkDir_eq_of_closed (c i) v
  have hout : ∀ v : V, ∑ y : V, dir (v, y) = 1 := fun v ↦ by
    have hdeg : ∑ y : V, (dir (v, y) + dir (y, v)) = 2 := by
      simp_rw [hsum v]
      rw [← Finset.card_filter, ← F.neighborFinset_eq_filter, F.card_neighborFinset_eq_degree]
      exact hreg v
    rw [Finset.sum_add_distrib, ← hbal v] at hdeg
    omega
  exact ⟨dir, hsum, hout, fun v ↦ (hbal v).symm.trans (hout v)⟩

private lemma exists_two_perms_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hreg : F.IsRegularOfDegree 2) :
    ∃ π₁ π₂ : Equiv.Perm V,
      (∀ v : V, F.Adj v (π₁ v)) ∧ (∀ v : V, F.Adj v (π₂ v)) ∧ (∀ v : V, π₁ v ≠ π₂ v) := by
  classical
  obtain ⟨dir, hsum, hout, hin⟩ := exists_balanced_orientation_two_regular F hreg
  have hle_one : ∀ u v : V, dir (u, v) ≤ 1 := fun u v ↦ by
    have h := hsum u v
    split_ifs at h <;> omega
  have hex_out : ∀ v : V, ∃! y : V, dir (v, y) = 1 := fun v ↦ by
    have hex : ∃ y : V, dir (v, y) = 1 := by
      by_contra hnot
      push Not at hnot
      have h0 : ∀ y : V, dir (v, y) = 0 := fun y ↦ by
        have hle := hle_one v y
        have hne := hnot y
        omega
      have hs := hout v
      simp [h0] at hs
    obtain ⟨y, hy⟩ := hex
    refine ⟨y, hy, fun z hz ↦ ?_⟩
    by_contra hne
    have hle2 : dir (v, y) + dir (v, z) ≤ ∑ w : V, dir (v, w) :=
      Finset.add_le_sum (f := fun w ↦ dir (v, w)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ y) (Finset.mem_univ z) (Ne.symm hne)
    rw [hy, hz, hout v] at hle2
    omega
  have hex_in : ∀ y : V, ∃! v : V, dir (v, y) = 1 := fun y ↦ by
    have hex : ∃ v : V, dir (v, y) = 1 := by
      by_contra hnot
      push Not at hnot
      have h0 : ∀ v : V, dir (v, y) = 0 := fun v ↦ by
        have hle := hle_one v y
        have hne := hnot v
        omega
      have hs := hin y
      simp [h0] at hs
    obtain ⟨v, hv⟩ := hex
    refine ⟨v, hv, fun u hu ↦ ?_⟩
    by_contra hne
    have hle2 : dir (v, y) + dir (u, y) ≤ ∑ w : V, dir (w, y) :=
      Finset.add_le_sum (f := fun w ↦ dir (w, y)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v) (Finset.mem_univ u) (Ne.symm hne)
    rw [hv, hu, hin y] at hle2
    omega
  let σ : Equiv.Perm V :=
    { toFun := fun v ↦ Classical.choose (hex_out v).exists
      invFun := fun y ↦ Classical.choose (hex_in y).exists
      left_inv := fun v ↦ by
        have h1 : dir (v, Classical.choose (hex_out v).exists) = 1 :=
          Classical.choose_spec (hex_out v).exists
        have h2 : dir (Classical.choose (hex_in (Classical.choose (hex_out v).exists)).exists,
            Classical.choose (hex_out v).exists) = 1 :=
          Classical.choose_spec (hex_in _).exists
        exact (hex_in _).unique h2 h1
      right_inv := fun y ↦ by
        have h1 : dir (Classical.choose (hex_in y).exists, y) = 1 :=
          Classical.choose_spec (hex_in y).exists
        have h2 : dir (Classical.choose (hex_in y).exists,
            Classical.choose (hex_out (Classical.choose (hex_in y).exists)).exists) = 1 :=
          Classical.choose_spec (hex_out _).exists
        exact (hex_out _).unique h2 h1 }
  have hσ_dir : ∀ v : V, dir (v, σ v) = 1 := fun v ↦ Classical.choose_spec (hex_out v).exists
  have hadj1 : ∀ v : V, F.Adj v (σ v) := fun v ↦ by
    have hs := hsum v (σ v)
    rw [hσ_dir v] at hs
    by_contra hnot
    simp [hnot] at hs
  have hadj2 : ∀ v : V, F.Adj v (σ.symm v) := fun v ↦
    (F.adj_comm v (σ.symm v)).mpr (by simpa using hadj1 (σ.symm v))
  have hdisj_perm : ∀ v : V, σ v ≠ σ.symm v := fun v heq ↦ by
    have h1 : dir (σ v, σ (σ v)) = 1 := hσ_dir (σ v)
    have h2 : σ (σ v) = v := by
      calc
        σ (σ v) = σ (σ.symm v) := congrArg σ heq
        _ = v := σ.apply_symm_apply v
    rw [h2] at h1
    have hs := hsum v (σ v)
    rw [hσ_dir v, h1] at hs
    by_cases hadj : F.Adj v (σ v) <;> simp [hadj] at hs
  exact ⟨σ, σ.symm, hadj1, hadj2, hdisj_perm⟩

/-- For $0 \le m \le k$, there exists a collection of $f(n, k, m)$ mutually orthogonal permutations
on $\mathrm{Gr}_2(n, k)$ with the $m$-intersection property. -/
theorem exists_orthogonal_perms_m_intersection {n k m : ℕ} (hmk : m ≤ k) :
    ∃ π : Fin (subspaceIntersectionCount n k m) → Equiv.Perm (BinSubspace n k),
      MutuallyOrthogonalPerms π ∧ ∀ i, HasIntersectionProp m (π i) := by
  classical
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · refine ⟨fun _ ↦ 1, fun i j hij _ ↦ ?_, fun _ W ↦ ?_⟩
    · exfalso
      apply hij
      ext
      have hi := i.2
      have hj := j.2
      have hcnt : subspaceIntersectionCount n m m = 1 := by
        simp [subspaceIntersectionCount_def]
      omega
    · change Module.finrank (ZMod 2) ↥(W.submodule ⊓ W.submodule) = m
      rw [inf_idem, W.finrank_submodule]
  · by_cases hzero : subspaceIntersectionCount n k m = 0
    · refine ⟨fun i ↦ Fin.elim0 (hzero ▸ i), fun i ↦ Fin.elim0 (hzero ▸ i),
        fun i ↦ Fin.elim0 (hzero ▸ i)⟩
    · have hpos : 0 < subspaceIntersectionCount n k m := Nat.pos_of_ne_zero hzero
      have heven_pow : 2 ∣ 2 ^ ((k - m) ^ 2) :=
        dvd_pow_self 2 (Nat.ne_of_gt (sq_pos_of_pos (Nat.sub_pos_of_lt hlt)))
      have heven_cnt : Even (subspaceIntersectionCount n k m) := by
        rw [subspaceIntersectionCount_def, even_iff_two_dvd]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left heven_pow _) _
      obtain ⟨r, hr_add⟩ := heven_cnt
      have hr_eq : subspaceIntersectionCount n k m = 2 * r := by omega
      let G : SimpleGraph (BinSubspace n k) :=
        { Adj := fun V W ↦ Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m
          symm.symm := fun V W h ↦ by rwa [inf_comm]
          loopless.irrefl := fun V h ↦ by
            rw [inf_idem, V.finrank_submodule] at h
            omega }
      have hreg : ∀ W : BinSubspace n k, (G.neighborSet W).ncard = 2 * r := fun W ↦ by
        have hset :
            G.neighborSet W = ↑(Finset.univ.filter fun V : BinSubspace n k ↦
              Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m) := by
          ext V
          simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and, G]
          rw [inf_comm]
        rw [hset, Set.ncard_coe_finset, card_binSubspace_finrank_inf_eq hmk W, hr_eq]
      obtain ⟨H, hH⟩ := SimpleGraph.isKFactorable_two_of_forall_ncard_neighborSet hreg
      have hpair : ∀ a : Fin r, ∃ π₁ π₂ : Equiv.Perm (BinSubspace n k),
          (∀ W, (H a).Adj W (π₁ W)) ∧ (∀ W, (H a).Adj W (π₂ W)) ∧
            (∀ W, π₁ W ≠ π₂ W) := fun a ↦
        exists_two_perms_of_isRegularOfDegree_two (H a)
          (SimpleGraph.isKFactor_iff_isRegularOfDegree.mp (hH.isKFactor a)).2
      choose π₁ π₂ hπ₁ hπ₂ hπ_ne using hpair
      have hcard_eq :
          Fintype.card (Fin r ⊕ Fin r) = Fintype.card (Fin (subspaceIntersectionCount n k m)) := by
        simp [hr_eq, two_mul]
      let e : Fin (subspaceIntersectionCount n k m) ≃ Fin r ⊕ Fin r :=
        (Fintype.equivOfCardEq hcard_eq).symm
      let π : Fin (subspaceIntersectionCount n k m) → Equiv.Perm (BinSubspace n k) :=
        fun i ↦ Sum.elim π₁ π₂ (e i)
      have hG_adj : ∀ i : Fin (subspaceIntersectionCount n k m), ∀ W : BinSubspace n k,
          G.Adj W (π i W) := by
        intro i W
        cases h : e i with
        | inl a =>
          simp only [π, h, Sum.elim_inl]
          exact (hH.isKFactor a).le (hπ₁ a W)
        | inr a =>
          simp only [π, h, Sum.elim_inr]
          exact (hH.isKFactor a).le (hπ₂ a W)
      refine ⟨π, fun i j hij W heq ↦ ?_, fun i W ↦ hG_adj i W⟩
      have he_ne : e i ≠ e j := fun h ↦ hij (e.injective h)
      cases hi : e i with
      | inl a =>
        cases hj : e j with
        | inl b =>
          have hab : a ≠ b := fun h ↦ he_ne (by simp [hi, hj, h])
          have h1 : (H a).Adj W (π i W) := by simpa [π, hi] using hπ₁ a W
          have h2 : (H b).Adj W (π j W) := by simpa [π, hj] using hπ₁ b W
          rw [heq] at h1
          exact (hH.pairwise_disjoint hab).le_bot ⟨h1, h2⟩
        | inr b =>
          by_cases hab : a = b
          · subst hab
            have h1 : π i W = π₁ a W := by simp [π, hi]
            have h2 : π j W = π₂ a W := by simp [π, hj]
            exact hπ_ne a W (h1.symm.trans (heq.trans h2))
          · have h1 : (H a).Adj W (π i W) := by simpa [π, hi] using hπ₁ a W
            have h2 : (H b).Adj W (π j W) := by simpa [π, hj] using hπ₂ b W
            rw [heq] at h1
            exact (hH.pairwise_disjoint hab).le_bot ⟨h1, h2⟩
      | inr a =>
        cases hj : e j with
        | inl b =>
          by_cases hab : a = b
          · subst hab
            have h1 : π i W = π₂ a W := by simp [π, hi]
            have h2 : π j W = π₁ a W := by simp [π, hj]
            exact hπ_ne a W (h2.symm.trans (heq.symm.trans h1))
          · have h1 : (H a).Adj W (π i W) := by simpa [π, hi] using hπ₂ a W
            have h2 : (H b).Adj W (π j W) := by simpa [π, hj] using hπ₁ b W
            rw [heq] at h1
            exact (hH.pairwise_disjoint hab).le_bot ⟨h1, h2⟩
        | inr b =>
          have hab : a ≠ b := fun h ↦ he_ne (by simp [hi, hj, h])
          have h1 : (H a).Adj W (π i W) := by simpa [π, hi] using hπ₂ a W
          have h2 : (H b).Adj W (π j W) := by simpa [π, hj] using hπ₂ b W
          rw [heq] at h1
          exact (hH.pairwise_disjoint hab).le_bot ⟨h1, h2⟩

private lemma fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) : HEq (Fin.cast h x) x := by
  subst h
  rfl

/-- Corollary of `exists_orthogonal_perms_m_intersection`: there exists a collection of
$\binom{n}{k}_2$ mutually orthogonal permutations on $\mathrm{Gr}_2(n, k)$ indexed by
$\mathrm{Gr}_2(n, k)$ itself, such that for every $0 \le m \le k$, exactly $f(n, k, m)$ of them
have the $m$-intersection property. -/
theorem exists_orthogonal_perms_all {n k : ℕ} (hkn : k ≤ n) :
    ∃ (π : BinSubspace n k → Equiv.Perm (BinSubspace n k))
      (mOf : BinSubspace n k → ℕ),
      MutuallyOrthogonalPerms π ∧
      (∀ i, mOf i ≤ k ∧ HasIntersectionProp (mOf i) (π i)) ∧
      (∀ m ≤ k, (Finset.univ.filter fun i ↦ mOf i = m).card =
        subspaceIntersectionCount n k m) := by
  classical
  have hex : ∀ m : Fin (k + 1),
      ∃ πm : Fin (subspaceIntersectionCount n k m.1) → Equiv.Perm (BinSubspace n k),
        MutuallyOrthogonalPerms πm ∧ ∀ j, HasIntersectionProp m.1 (πm j) :=
    fun m ↦ exists_orthogonal_perms_m_intersection (Nat.lt_succ_iff.mp m.2)
  choose πm hπm_orth hπm_int using hex
  let SigmaType := (m : Fin (k + 1)) × Fin (subspaceIntersectionCount n k m.1)
  have hcard : Fintype.card SigmaType = Fintype.card (BinSubspace n k) := by
    rw [Fintype.card_sigma, card_binSubspace, ← sum_subspaceIntersectionCount hkn]
    simp_rw [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (subspaceIntersectionCount n k) (k + 1)
  let e : BinSubspace n k ≃ SigmaType := (Fintype.equivOfCardEq hcard).symm
  let π : BinSubspace n k → Equiv.Perm (BinSubspace n k) := fun i ↦ πm (e i).1 (e i).2
  let mOf : BinSubspace n k → ℕ := fun i ↦ (e i).1.1
  refine ⟨π, mOf, fun i j hij W heq ↦ ?_, fun i ↦ ⟨Nat.lt_succ_iff.mp (e i).1.2, ?_⟩,
    fun m hm ↦ ?_⟩
  · have he_ne : e i ≠ e j := fun h ↦ hij (e.injective h)
    rcases hi : e i with ⟨mi, ji⟩
    rcases hj : e j with ⟨mj, jj⟩
    by_cases hm_eq : mi = mj
    · subst hm_eq
      have hj_ne : ji ≠ jj := fun h ↦ he_ne (hi.trans (by rw [hj, h]))
      have h1 : π i W = πm mi ji W := by dsimp only [π]; rw [hi]
      have h2 : π j W = πm mi jj W := by dsimp only [π]; rw [hj]
      exact hπm_orth mi hj_ne W (h1.symm.trans (heq.trans h2))
    · have hi_int := hπm_int mi ji W
      have hj_int := hπm_int mj jj W
      change Module.finrank (ZMod 2) ↥(W.submodule ⊓ (πm mi ji W).submodule) = mi.1 at hi_int
      change Module.finrank (ZMod 2) ↥(W.submodule ⊓ (πm mj jj W).submodule) = mj.1 at hj_int
      have h1 : π i W = πm mi ji W := by dsimp only [π]; rw [hi]
      have h2 : π j W = πm mj jj W := by dsimp only [π]; rw [hj]
      rw [← h1, heq] at hi_int
      rw [← h2] at hj_int
      exact hm_eq (Fin.ext (hi_int.symm.trans hj_int))
  · exact fun W ↦ hπm_int (e i).1 (e i).2 W
  · have hm_lt : m < k + 1 := Nat.lt_succ_of_le hm
    let mFin : Fin (k + 1) := ⟨m, hm_lt⟩
    let eFilter : {i : BinSubspace n k // mOf i = m} ≃ Fin (subspaceIntersectionCount n k m) :=
      { toFun := fun i ↦
          Fin.cast (congrArg (fun x : Fin (k + 1) ↦ subspaceIntersectionCount n k x.1)
            (Fin.ext i.2 : (e i.1).1 = mFin)) (e i.1).2
        invFun := fun j ↦ ⟨e.symm ⟨mFin, j⟩, by simp [mOf, mFin]⟩
        left_inv := fun i ↦ by
          apply Subtype.ext
          apply e.symm_apply_eq.mpr
          exact Sigma.ext (Fin.ext i.2).symm
            (fin_cast_heq (congrArg (fun x : Fin (k + 1) ↦ subspaceIntersectionCount n k x.1)
              (Fin.ext i.2 : (e i.1).1 = mFin)) (e i.1).2)
        right_inv := fun j ↦ by
          ext
          rw [Fin.val_cast]
          exact congrArg (fun p : SigmaType ↦ (p.2 : ℕ)) (e.apply_symm_apply ⟨mFin, j⟩) }
    rw [← Fintype.card_subtype, Fintype.card_congr eFilter, Fintype.card_fin]

end SubspacePermutations

end Papers.arxiv_2501_17736
