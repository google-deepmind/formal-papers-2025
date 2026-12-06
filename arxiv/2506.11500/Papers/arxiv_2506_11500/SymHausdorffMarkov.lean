module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, J. D. Mitchell, Y.
   Péresse, "A note on intrinsic topologies of groups", arXiv:2506.11500,
   https://arxiv.org/abs/2506.11500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_11500.«MarkovTopologies»
public import «Papers».arxiv_2506_11500.«NoAlgebraicityZariski»
public import «Papers».arxiv_2506_11500.«NoAlgebraicityCorollaries»

/-!
# The Semigroup Hausdorff–Markov Topology of $\mathrm{Sym}(X)$ (Section 4)

This module formalizes Section 4 of S. Bardyla, L. Elliott, J. D. Mitchell, and Y. Péresse,
*A note on intrinsic topologies of groups* (`arXiv:2506.11500`):

1. **Lemma 4.1 (`isOpen_pointStabilizer_iff_isClosed`, `\label{open iff closed}`)**: For an infinite
   set $X$, a semigroup topology on $\mathrm{Sym}(X)$, and any $x \in X$, the point stabilizer
   $U_{x, x} = \{g \in \mathrm{Sym}(X) : g(x) = x\}$ is open if and only if it is closed.
2. **Lemma 4.2 (`isClosed_setwiseStabilizerPair`, `\label{sstab(x,y) closed}`)**: For an infinite
   set $X$ and distinct points $x \neq y$ in $X$, the setwise stabilizer
   $\mathrm{Sym}(X)_{\{x, y\}}$ is closed in the semigroup Zariski topology
   $\mathfrak{Z}(\mathrm{Sym}(X))$. When $x = y$, $\mathrm{Sym}(X)_{\{x, x\}} = U_{x, x}$ is
   proper and dense in $\mathfrak{Z}(\mathrm{Sym}(X))$ (demonstrated on `Equiv.Perm ℕ` at
   `x = y = 0` in `SetwiseStabilizerCounterexample.lean`).
3. **Lemma 4.3 (`pointStabilizer_maximal_subsemigroup`, `\label{maximal subsemigroup}`)**: For any
   set $X$ and any $x \in X$, $U_{x, x}$ is a maximal subsemigroup of $\mathrm{Sym}(X)$.
4. **Theorem 1.20 (`semigroupHausdorffMarkovTopology_perm_eq_pointwise`, `\label{paramin}`)**:
   For every set $X$, the semigroup Hausdorff–Markov topology $\mathcal{HM}(\mathrm{Sym}(X))$
   coincides with the topology of pointwise convergence on $\mathrm{Sym}(X)$.

## Main declarations

* `Papers.arxiv_2506_11500.pointStabilizer`: point stabilizer $U_{x, x}$ in `Equiv.Perm X`.
* `Papers.arxiv_2506_11500.setwiseStabilizerPair`: setwise stabilizer
  $\mathrm{Sym}(X)_{\{x, y\}}$.
* `Papers.arxiv_2506_11500.isOpen_pointStabilizer_iff_isClosed`: Lemma 4.1.
* `Papers.arxiv_2506_11500.isClosed_setwiseStabilizerPair`: Lemma 4.2 (for `x ≠ y`).
* `Papers.arxiv_2506_11500.pointStabilizer_maximal_subsemigroup`: Lemma 4.3.
* `Papers.arxiv_2506_11500.semigroupHausdorffMarkovTopology_perm_eq_pointwise`: Theorem 1.20.

## Source correspondence

* `Group_paper__Serhii_version___1_.tex`:
  Section 1 (`\label{paramin}` at line 320) and Section 4 (lines 756–855).

## Formalization notes

* **Lemma 4.2 (`\label{sstab(x,y) closed}`, lines 795–803 of
  `Group_paper__Serhii_version___1_.tex`, `arXiv:2506.11500v1`)**: The lemma states that
  $\mathrm{Sym}(X)_{\{x, y\}}$ is closed in $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$
  for all $x, y \in X$, using the transposition $\phi_{x, y}$ swapping $x$ and $y$. When $x = y$,
  $\phi_{x, x} = \mathrm{id}_X$ is central while $\mathrm{Sym}(X)_{\{x, x\}} = U_{x, x}$ is a
  proper dense subset of $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$ for every infinite
  set $X$ (see `setwiseStabilizerPair_self_not_isClosed` in `SetwiseStabilizerCounterexample.lean`).
  Theorem 1.20 only invokes Lemma 4.2 for $y \in X \setminus \{x\}$, where $x \neq y$ holds (see
  `isClosed_setwiseStabilizerPair`).
-/

@[expose] public section

open Set Topology
open scoped Cardinal

namespace Papers.arxiv_2506_11500

section SymHausdorffMarkov

/-- The point stabilizer $U_{x, x} = \{g \in \mathrm{Sym}(X) : g(x) = x\}$ as a subgroup of
`Equiv.Perm X`. -/
def pointStabilizer {X : Type*} (x : X) : Subgroup (Equiv.Perm X) where
  carrier := {g : Equiv.Perm X | g x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b x) = x
    rw [hb, ha]
  inv_mem' {a} ha := by
    change a⁻¹ x = x
    exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

private lemma mem_pointStabilizer_iff {X : Type*} (x : X) (g : Equiv.Perm X) :
    g ∈ pointStabilizer x ↔ g x = x :=
  Iff.rfl

/-- The setwise stabilizer $\mathrm{Sym}(X)_{\{x, y\}} = \{g \in \mathrm{Sym}(X) : g(\{x, y\}) =
\{x, y\}\}$ as a subgroup of `Equiv.Perm X`. -/
def setwiseStabilizerPair {X : Type*} (x y : X) : Subgroup (Equiv.Perm X) where
  carrier := {g : Equiv.Perm X | g '' ({x, y} : Set X) = {x, y}}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) '' ({x, y} : Set X) = {x, y}
    rw [Equiv.Perm.coe_mul, Set.image_comp, hb, ha]
  inv_mem' {a} ha := by
    change (a⁻¹ : Equiv.Perm X) '' ({x, y} : Set X) = {x, y}
    calc (a⁻¹ : Equiv.Perm X) '' ({x, y} : Set X)
        = (a⁻¹ : Equiv.Perm X) '' (a '' ({x, y} : Set X)) := by rw [ha]
      _ = ({x, y} : Set X) := by
        ext z
        simp

private lemma mem_setwiseStabilizerPair_iff {X : Type*} (x y : X) (g : Equiv.Perm X) :
    g ∈ setwiseStabilizerPair x y ↔ g '' ({x, y} : Set X) = {x, y} :=
  Iff.rfl

private lemma isOpen_subgroup_of_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (H : Subgroup G) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W)
    (hWH : W ⊆ (H : Set G)) : IsOpen (H : Set G) := by
  have heq : (H : Set G) = ⋃ h ∈ (H : Set G), (fun g : G => h⁻¹ * g) ⁻¹' W := by
    ext g
    simp only [mem_iUnion, SetLike.mem_coe, mem_preimage, exists_prop]
    constructor
    · intro hg
      refine ⟨g, hg, ?_⟩
      simpa using h1W
    · rintro ⟨h, hh, hinv⟩
      have hmemH : h⁻¹ * g ∈ H := hWH hinv
      simpa using H.mul_mem hh hmemH
  rw [heq]
  exact isOpen_biUnion fun h _ => hW.preimage (continuous_const.mul continuous_id)

private def mkSwapSets {X : Type*} (A B : Set X) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (eAB : A ≃ B) : Equiv.Perm X where
  toFun z :=
    if hzA : z ∈ A then (eAB ⟨z, hzA⟩).1
    else if hzB : z ∈ B then (eAB.symm ⟨z, hzB⟩).1
    else z
  invFun z :=
    if hzA : z ∈ A then (eAB ⟨z, hzA⟩).1
    else if hzB : z ∈ B then (eAB.symm ⟨z, hzB⟩).1
    else z
  left_inv z := by
    by_cases hzA : z ∈ A
    · have h1B : (eAB ⟨z, hzA⟩).1 ∈ B := (eAB ⟨z, hzA⟩).2
      have h1nA : (eAB ⟨z, hzA⟩).1 ∉ A := Set.disjoint_right.mp hAB h1B
      simp [hzA, h1nA, h1B]
    · by_cases hzB : z ∈ B
      · have h1A : (eAB.symm ⟨z, hzB⟩).1 ∈ A := (eAB.symm ⟨z, hzB⟩).2
        simp [hzA, hzB, h1A]
      · simp [hzA, hzB]
  right_inv z := by
    by_cases hzA : z ∈ A
    · have h1B : (eAB ⟨z, hzA⟩).1 ∈ B := (eAB ⟨z, hzA⟩).2
      have h1nA : (eAB ⟨z, hzA⟩).1 ∉ A := Set.disjoint_right.mp hAB h1B
      simp [hzA, h1nA, h1B]
    · by_cases hzB : z ∈ B
      · have h1A : (eAB.symm ⟨z, hzB⟩).1 ∈ A := (eAB.symm ⟨z, hzB⟩).2
        simp [hzA, hzB, h1A]
      · simp [hzA, hzB]

private lemma mkSwapSets_apply_of_mem_left {X : Type*} {A B : Set X}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (eAB : A ≃ B) {z : X} (hzA : z ∈ A) :
    mkSwapSets A B hAB eAB z = (eAB ⟨z, hzA⟩).1 := by
  change (if hz : z ∈ A then (eAB ⟨z, hz⟩).1
    else if hz' : z ∈ B then (eAB.symm ⟨z, hz'⟩).1 else z) = (eAB ⟨z, hzA⟩).1
  simp [hzA]

private lemma mkSwapSets_apply_of_not_mem {X : Type*} {A B : Set X}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (eAB : A ≃ B) {z : X} (hzA : z ∉ A) (hzB : z ∉ B) :
    mkSwapSets A B hAB eAB z = z := by
  change (if hz : z ∈ A then (eAB ⟨z, hz⟩).1
    else if hz' : z ∈ B then (eAB.symm ⟨z, hz'⟩).1 else z) = z
  simp [hzA, hzB]

/-- **Lemma 4.1** (`\label{open iff closed}`): Let $X$ be an infinite set and $\tau$ a semigroup
topology on $\mathrm{Sym}(X)$. For every $x \in X$, the point stabilizer $U_{x, x}$ is open in
$\tau$ if and only if it is closed in $\tau$. -/
theorem isOpen_pointStabilizer_iff_isClosed {X : Type*} [Infinite X]
    [TopologicalSpace (Equiv.Perm X)] [ContinuousMul (Equiv.Perm X)]
    (x : X) :
    IsOpen (pointStabilizer x : Set (Equiv.Perm X)) ↔
      IsClosed (pointStabilizer x : Set (Equiv.Perm X)) := by
  classical
  constructor
  · intro hopen
    rw [← isOpen_compl_iff]
    have hcompl : (pointStabilizer x : Set (Equiv.Perm X))ᶜ =
        ⋃ g ∈ (pointStabilizer x : Set (Equiv.Perm X))ᶜ,
          (fun f : Equiv.Perm X => f * g⁻¹) ⁻¹' (pointStabilizer x : Set (Equiv.Perm X)) := by
      ext f
      simp only [mem_compl_iff, SetLike.mem_coe, mem_pointStabilizer_iff, mem_iUnion,
        mem_preimage, Equiv.Perm.coe_mul, Function.comp_apply, exists_prop]
      constructor
      · intro hf
        refine ⟨f, hf, ?_⟩
        simp
      · rintro ⟨g, hg, hfg⟩ hfx
        apply hg
        have h1 : f (g⁻¹ x) = f x := hfg.trans hfx.symm
        exact (Equiv.Perm.inv_eq_iff_eq.mp (f.injective h1)).symm
    rw [hcompl]
    exact isOpen_biUnion fun g _ => hopen.preimage (continuous_id.mul continuous_const)
  · intro hclosed
    obtain ⟨y, hyx⟩ := ((Set.finite_singleton x).infinite_compl).nonempty
    rw [mem_compl_iff, mem_singleton_iff] at hyx
    let g : Equiv.Perm X := Equiv.swap x y
    have hgx_inv : g⁻¹ x = y := by simp [g]
    have hV_eq : (fun f : Equiv.Perm X => f * g⁻¹) ⁻¹'
        (pointStabilizer x : Set (Equiv.Perm X))ᶜ =
        {f : Equiv.Perm X | f y ≠ x} := by
      ext f
      simp only [mem_preimage, mem_compl_iff, SetLike.mem_coe, mem_pointStabilizer_iff,
        mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply, ne_eq]
      constructor
      · intro h hfy
        apply h
        rw [hgx_inv]
        exact hfy
      · intro h hfg
        apply h
        rw [hgx_inv] at hfg
        exact hfg
    have hV_open : IsOpen {f : Equiv.Perm X | f y ≠ x} := by
      rw [← hV_eq]
      exact (isOpen_compl_iff.mpr hclosed).preimage (continuous_id.mul continuous_const)
    have h1V : (1 : Equiv.Perm X) ∈ {f : Equiv.Perm X | f y ≠ x} := by
      simp [hyx]
    have hmul_pre : IsOpen ((fun p : Equiv.Perm X × Equiv.Perm X => p.1 * p.2) ⁻¹'
        {f : Equiv.Perm X | f y ≠ x}) :=
      hV_open.preimage continuous_mul
    rw [isOpen_prod_iff] at hmul_pre
    obtain ⟨W₁, W₂, hW₁, hW₂, h1W₁, h1W₂, hW₁₂⟩ := hmul_pre 1 1 h1V
    let W : Set (Equiv.Perm X) := W₁ ∩ W₂
    have hW_open : IsOpen W := hW₁.inter hW₂
    have h1W : (1 : Equiv.Perm X) ∈ W := ⟨h1W₁, h1W₂⟩
    have hWW : ∀ ρ ∈ W, ∀ σ ∈ W, (ρ * σ) y ≠ x := fun ρ hρ σ hσ =>
      hW₁₂ (Set.mk_mem_prod hρ.1 hσ.2)
    let orbX : Set X := {z : X | ∃ ρ ∈ W, ρ⁻¹ x = z}
    let orbY : Set X := {z : X | ∃ σ ∈ W, σ y = z}
    have hdisj_orb : Disjoint orbX orbY := by
      rw [Set.disjoint_left]
      rintro z ⟨ρ, hρW, hρx⟩ ⟨σ, hσW, rfl⟩
      apply hWW ρ hρW σ hσW
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [← hρx]
      exact Equiv.apply_symm_apply ρ x
    have hunion_compl : orbXᶜ ∪ orbYᶜ = Set.univ := by
      rw [← compl_inter, hdisj_orb.inter_eq, compl_empty]
    have hex_large : (#(orbXᶜ : Set X) = #X) ∨ (#(orbYᶜ : Set X) = #X) := by
      by_contra hboth
      push Not at hboth
      have hlt1 : #(orbXᶜ : Set X) < #X :=
        lt_of_le_of_ne (Cardinal.mk_set_le _) hboth.1
      have hlt2 : #(orbYᶜ : Set X) < #X :=
        lt_of_le_of_ne (Cardinal.mk_set_le _) hboth.2
      have hsum : #(orbXᶜ ∪ orbYᶜ : Set X) < #X :=
        lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hlt1 hlt2)
      rw [hunion_compl, Cardinal.mk_univ] at hsum
      exact lt_irrefl _ hsum
    rcases hex_large with hXlarge | hYlarge
    · have hx_in : x ∈ orbX := ⟨1, h1W, rfl⟩
      let A : Set X := {z : X | z ∈ orbX ∧ z ≠ x}
      have hcard_eq : #A ≤ #(orbXᶜ : Set X) := by
        rw [hXlarge]
        exact Cardinal.mk_set_le _
      obtain ⟨B, hBsub, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hcard_eq
      obtain ⟨eAB⟩ := Cardinal.eq.mp hBcard.symm
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro z hzA hzB
        exact hBsub hzB hzA.1
      have hxA : x ∉ A := fun h => h.2 rfl
      have hxB : x ∉ B := fun hxB => hBsub hxB hx_in
      let σx : Equiv.Perm X := mkSwapSets A B hAB_disj eAB
      have hσx_x : σx x = x := mkSwapSets_apply_of_not_mem hAB_disj eAB hxA hxB
      have hσx_A : ∀ z ∈ A, σx z ∈ orbXᶜ := by
        intro z hzA
        rw [mkSwapSets_apply_of_mem_left hAB_disj eAB hzA]
        exact hBsub (eAB ⟨z, hzA⟩).2
      let U_nhd : Set (Equiv.Perm X) :=
        W ∩ (fun f : Equiv.Perm X => σx * f * σx⁻¹) ⁻¹' W
      have hU_open : IsOpen U_nhd :=
        hW_open.inter (hW_open.preimage ((continuous_const.mul continuous_id).mul continuous_const))
      have h1U : (1 : Equiv.Perm X) ∈ U_nhd := ⟨h1W, by simpa using h1W⟩
      have hU_sub : U_nhd ⊆ (pointStabilizer x : Set (Equiv.Perm X)) := by
        intro f hfU
        change f x = x
        by_contra hfx
        have hfx_inv : f⁻¹ x ≠ x := fun h => hfx (Equiv.Perm.inv_eq_iff_eq.mp h).symm
        have hfx_orb : f⁻¹ x ∈ orbX := ⟨f, hfU.1, rfl⟩
        have hfx_A : f⁻¹ x ∈ A := ⟨hfx_orb, hfx_inv⟩
        have hconj_orb : (σx * f * σx⁻¹)⁻¹ x ∈ orbX := ⟨σx * f * σx⁻¹, hfU.2, rfl⟩
        have hconj_eq : (σx * f * σx⁻¹)⁻¹ x = σx (f⁻¹ x) := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have hinv : σx⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hσx_x.symm
          rw [hinv]
        rw [hconj_eq] at hconj_orb
        exact hσx_A (f⁻¹ x) hfx_A hconj_orb
      exact isOpen_subgroup_of_nhds_one (pointStabilizer x) hU_open h1U hU_sub
    · have hy_in : y ∈ orbY := ⟨1, h1W, rfl⟩
      let A : Set X := {z : X | z ∈ orbY ∧ z ≠ y}
      have hcard_eq : #A ≤ #(orbYᶜ : Set X) := by
        rw [hYlarge]
        exact Cardinal.mk_set_le _
      obtain ⟨B, hBsub, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hcard_eq
      obtain ⟨eAB⟩ := Cardinal.eq.mp hBcard.symm
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro z hzA hzB
        exact hBsub hzB hzA.1
      have hyA : y ∉ A := fun h => h.2 rfl
      have hyB : y ∉ B := fun hyB => hBsub hyB hy_in
      let σy : Equiv.Perm X := mkSwapSets A B hAB_disj eAB
      have hσy_y : σy y = y := mkSwapSets_apply_of_not_mem hAB_disj eAB hyA hyB
      have hσy_A : ∀ z ∈ A, σy z ∈ orbYᶜ := by
        intro z hzA
        rw [mkSwapSets_apply_of_mem_left hAB_disj eAB hzA]
        exact hBsub (eAB ⟨z, hzA⟩).2
      let U_nhd : Set (Equiv.Perm X) :=
        W ∩ (fun f : Equiv.Perm X => σy * f * σy⁻¹) ⁻¹' W
      have hU_open : IsOpen U_nhd :=
        hW_open.inter (hW_open.preimage ((continuous_const.mul continuous_id).mul continuous_const))
      have h1U : (1 : Equiv.Perm X) ∈ U_nhd := ⟨h1W, by simpa using h1W⟩
      have hU_sub : U_nhd ⊆ (pointStabilizer y : Set (Equiv.Perm X)) := by
        intro f hfU
        change f y = y
        by_contra hfy
        have hfy_orb : f y ∈ orbY := ⟨f, hfU.1, rfl⟩
        have hfy_A : f y ∈ A := ⟨hfy_orb, hfy⟩
        have hconj_orb : (σy * f * σy⁻¹) y ∈ orbY := ⟨σy * f * σy⁻¹, hfU.2, rfl⟩
        have hconj_eq : (σy * f * σy⁻¹) y = σy (f y) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have hinv : σy⁻¹ y = y := Equiv.Perm.inv_eq_iff_eq.mpr hσy_y.symm
          rw [hinv]
        rw [hconj_eq] at hconj_orb
        exact hσy_A (f y) hfy_A hconj_orb
      have hy_open : IsOpen (pointStabilizer y : Set (Equiv.Perm X)) :=
        isOpen_subgroup_of_nhds_one (pointStabilizer y) hU_open h1U hU_sub
      have hconj_stab : (pointStabilizer x : Set (Equiv.Perm X)) =
          (fun f : Equiv.Perm X => g * f * g⁻¹) ⁻¹'
            (pointStabilizer y : Set (Equiv.Perm X)) := by
        ext f
        simp only [SetLike.mem_coe, mem_pointStabilizer_iff, mem_preimage,
          Equiv.Perm.coe_mul, Function.comp_apply]
        have hgx : g x = y := Equiv.swap_apply_left x y
        have hginv : g⁻¹ y = x := Equiv.Perm.inv_eq_iff_eq.mpr hgx.symm
        rw [hginv]
        constructor
        · intro hfx
          rw [hfx, hgx]
        · intro hgfx
          exact g.injective (hgfx.trans hgx.symm)
      rw [hconj_stab]
      exact hy_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- **Lemma 4.2** (`\label{sstab(x,y) closed}`, repaired for `x ≠ y`): For every set $X$ and any
two distinct elements $x \neq y$ in $X$, the setwise stabilizer $\mathrm{Sym}(X)_{\{x, y\}}$ is
closed in $(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$. -/
theorem isClosed_setwiseStabilizerPair {X : Type*} {x y : X} (hxy : x ≠ y) :
    @IsClosed (Equiv.Perm X) (semigroupZariskiTopology (Equiv.Perm X))
      (setwiseStabilizerPair x y : Set (Equiv.Perm X)) := by
  classical
  let φ : Equiv.Perm X := Equiv.swap x y
  have heq : (setwiseStabilizerPair x y : Set (Equiv.Perm X)) =
      {f : Equiv.Perm X | (φ : WithOne (Equiv.Perm X)) * (f : WithOne (Equiv.Perm X)) =
        (f : WithOne (Equiv.Perm X)) * (φ : WithOne (Equiv.Perm X))} := by
    ext f
    simp only [SetLike.mem_coe, mem_setwiseStabilizerPair_iff, mem_ofPred_eq,
      ← WithOne.coe_mul, WithOne.coe_inj]
    constructor
    · intro hf
      ext z
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, φ]
      by_cases hzx : z = x
      · rw [hzx, Equiv.swap_apply_left]
        have hfx : f x ∈ ({x, y} : Set X) := hf ▸ mem_image_of_mem f (mem_insert _ _)
        have hfy : f y ∈ ({x, y} : Set X) :=
          hf ▸ mem_image_of_mem f (mem_insert_of_mem _ (mem_singleton _))
        simp only [mem_insert_iff, mem_singleton_iff] at hfx hfy
        rcases hfx with hfx1 | hfx2 <;> rcases hfy with hfy1 | hfy2
        · exact False.elim (hxy (f.injective (hfx1.trans hfy1.symm)))
        · rw [hfx1, hfy2, Equiv.swap_apply_left]
        · rw [hfx2, hfy1, Equiv.swap_apply_right]
        · exact False.elim (hxy (f.injective (hfx2.trans hfy2.symm)))
      · by_cases hzy : z = y
        · rw [hzy, Equiv.swap_apply_right]
          have hfx : f x ∈ ({x, y} : Set X) := hf ▸ mem_image_of_mem f (mem_insert _ _)
          have hfy : f y ∈ ({x, y} : Set X) :=
            hf ▸ mem_image_of_mem f (mem_insert_of_mem _ (mem_singleton _))
          simp only [mem_insert_iff, mem_singleton_iff] at hfx hfy
          rcases hfx with hfx1 | hfx2 <;> rcases hfy with hfy1 | hfy2
          · exact False.elim (hxy (f.injective (hfx1.trans hfy1.symm)))
          · rw [hfx1, hfy2, Equiv.swap_apply_right]
          · rw [hfx2, hfy1, Equiv.swap_apply_left]
          · exact False.elim (hxy (f.injective (hfx2.trans hfy2.symm)))
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          have hfz_x : f z ≠ x := by
            intro h
            have hx_pre : z ∈ ({x, y} : Set X) := by
              have : f z ∈ ({x, y} : Set X) := by simp [h]
              rw [← hf] at this
              rcases this with ⟨w, hw, hfw⟩
              exact f.injective hfw.symm ▸ hw
            simp only [mem_insert_iff, mem_singleton_iff] at hx_pre
            rcases hx_pre with h1 | h1
            · exact hzx h1
            · exact hzy h1
          have hfz_y : f z ≠ y := by
            intro h
            have hy_pre : z ∈ ({x, y} : Set X) := by
              have : f z ∈ ({x, y} : Set X) := by simp [h]
              rw [← hf] at this
              rcases this with ⟨w, hw, hfw⟩
              exact f.injective hfw.symm ▸ hw
            simp only [mem_insert_iff, mem_singleton_iff] at hy_pre
            rcases hy_pre with h1 | h1
            · exact hzx h1
            · exact hzy h1
          exact Equiv.swap_apply_of_ne_of_ne hfz_x hfz_y
    · intro hcomm
      have hconj : f⁻¹ * φ * f = φ := by
        calc f⁻¹ * φ * f = f⁻¹ * (φ * f) := by rw [mul_assoc]
          _ = f⁻¹ * (f * φ) := by rw [hcomm]
          _ = φ := inv_mul_cancel_left f φ
      ext z
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨w, hwx | hwy, rfl⟩
        · rw [hwx]
          have h1 : f⁻¹ (φ (f x)) = φ x := congrArg (fun σ => σ x) hconj
          simp only [φ] at h1
          rw [Equiv.swap_apply_left] at h1
          have h2 : φ (f x) = f y := Equiv.Perm.inv_eq_iff_eq.mp h1
          by_cases hfx_x : f x = x
          · exact Or.inl hfx_x
          · by_cases hfx_y : f x = y
            · exact Or.inr hfx_y
            · exfalso
              rw [Equiv.swap_apply_of_ne_of_ne hfx_x hfx_y] at h2
              exact hxy (f.injective h2)
        · rw [hwy]
          have h1 : f⁻¹ (φ (f y)) = φ y := congrArg (fun σ => σ y) hconj
          simp only [φ] at h1
          rw [Equiv.swap_apply_right] at h1
          have h2 : φ (f y) = f x := Equiv.Perm.inv_eq_iff_eq.mp h1
          by_cases hfy_x : f y = x
          · exact Or.inl hfy_x
          · by_cases hfy_y : f y = y
            · exact Or.inr hfy_y
            · exfalso
              rw [Equiv.swap_apply_of_ne_of_ne hfy_x hfy_y] at h2
              exact hxy (f.injective h2.symm)
      · rintro (hzx | hzy)
        · rw [hzx]
          have h1 : f⁻¹ (φ (f x)) = φ x := congrArg (fun σ => σ x) hconj
          simp only [φ] at h1
          rw [Equiv.swap_apply_left] at h1
          have h2 : φ (f x) = f y := Equiv.Perm.inv_eq_iff_eq.mp h1
          by_cases hfx_x : f x = x
          · exact ⟨x, Or.inl rfl, hfx_x⟩
          · by_cases hfx_y : f x = y
            · refine ⟨y, Or.inr rfl, ?_⟩
              rw [hfx_y, Equiv.swap_apply_right] at h2
              exact h2.symm
            · exfalso
              rw [Equiv.swap_apply_of_ne_of_ne hfx_x hfx_y] at h2
              exact hxy (f.injective h2)
        · rw [hzy]
          have h1 : f⁻¹ (φ (f y)) = φ y := congrArg (fun σ => σ y) hconj
          simp only [φ] at h1
          rw [Equiv.swap_apply_right] at h1
          have h2 : φ (f y) = f x := Equiv.Perm.inv_eq_iff_eq.mp h1
          by_cases hfy_x : f y = x
          · refine ⟨x, Or.inl rfl, ?_⟩
            rw [hfy_x, Equiv.swap_apply_left] at h2
            exact h2.symm
          · by_cases hfy_y : f y = y
            · exact ⟨y, Or.inr rfl, hfy_y⟩
            · exfalso
              rw [Equiv.swap_apply_of_ne_of_ne hfy_x hfy_y] at h2
              exact hxy (f.injective h2.symm)
  rw [heq]
  let p : SemigroupPolynomial (Equiv.Perm X) := ⟨[(φ : WithOne (Equiv.Perm X))], 1⟩
  let q : SemigroupPolynomial (Equiv.Perm X) := ⟨[1], (φ : WithOne (Equiv.Perm X))⟩
  have hcompl_eq :
      {f : Equiv.Perm X | (φ : WithOne (Equiv.Perm X)) * (f : WithOne (Equiv.Perm X)) =
        (f : WithOne (Equiv.Perm X)) * (φ : WithOne (Equiv.Perm X))}ᶜ =
      {f : Equiv.Perm X | p.eval (f : WithOne (Equiv.Perm X)) ≠
        q.eval (f : WithOne (Equiv.Perm X))} := by
    ext f
    simp [p, q, MonoidPolynomial.eval_def, MonoidPolynomial.evalFactors_cons]
  let : TopologicalSpace (Equiv.Perm X) := semigroupZariskiTopology (Equiv.Perm X)
  rw [← isOpen_compl_iff, hcompl_eq]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨p, q, rfl⟩

/-- **Lemma 4.3** (`\label{maximal subsemigroup}`): For every set $X$ and every $x \in X$, the
point stabilizer $U_{x, x}$ is a maximal subsemigroup of $\mathrm{Sym}(X)$: for any
$f, g \in \mathrm{Sym}(X) \setminus U_{x, x}$, there exist $\phi, \psi \in U_{x, x}$ such that
$g = \phi f \psi$. -/
theorem pointStabilizer_maximal_subsemigroup {X : Type*} (x : X)
    {f g : Equiv.Perm X} (hf : f ∉ pointStabilizer x) (hg : g ∉ pointStabilizer x) :
    ∃ φ ∈ pointStabilizer x, ∃ ψ ∈ pointStabilizer x, g = φ * f * ψ := by
  classical
  have hfx : f x ≠ x := hf
  have hgx : g x ≠ x := hg
  let φ : Equiv.Perm X := Equiv.swap (f x) (g x)
  have hφ : φ ∈ pointStabilizer x := by
    change φ x = x
    exact Equiv.swap_apply_of_ne_of_ne hfx.symm hgx.symm
  let ψ : Equiv.Perm X := f⁻¹ * φ⁻¹ * g
  have hψ : ψ ∈ pointStabilizer x := by
    change (f⁻¹ * φ⁻¹ * g) x = x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hφgx : φ⁻¹ (g x) = f x := Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.swap_apply_left _ _).symm
    rw [hφgx]
    exact Equiv.symm_apply_apply f x
  refine ⟨φ, hφ, ψ, hψ, ?_⟩
  simp only [ψ, mul_assoc]
  rw [mul_inv_cancel_left, mul_inv_cancel_left]

/-- **Lemma 4.3 (`Subsemigroup.closure` form)** (`\label{maximal subsemigroup}`, Section 4):
For every set $X$, every $x \in X$, and every permutation
$f \in \mathrm{Sym}(X) \setminus U_{x, x}$, the subsemigroup generated by $U_{x, x} \cup \{f\}$
is all of $\mathrm{Sym}(X)$. -/
theorem subsemigroupClosure_insert_pointStabilizer_eq_top {X : Type*} (x : X)
    {f : Equiv.Perm X} (hf : f ∉ pointStabilizer x) :
    Subsemigroup.closure (insert f (pointStabilizer x : Set (Equiv.Perm X))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  by_cases hg : g ∈ pointStabilizer x
  · exact Subsemigroup.subset_closure (Or.inr hg)
  · obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := pointStabilizer_maximal_subsemigroup x hf hg
    let S := Subsemigroup.closure (insert f (pointStabilizer x : Set (Equiv.Perm X)))
    exact S.mul_mem
      (S.mul_mem
        (Subsemigroup.subset_closure (Or.inr hφ))
        (Subsemigroup.subset_closure (Or.inl rfl)))
      (Subsemigroup.subset_closure (Or.inr hψ))

private noncomputable def ψPerm {X : Type*} [DecidableEq X] (x : X) (e : {z : X // z ≠ x} ≃ X) :
    Equiv.Perm X →* pointStabilizer x where
  toFun σ :=
    ⟨{ toFun := fun z => if hz : z = x then x else (e.symm (σ (e ⟨z, hz⟩))).1
       invFun := fun z => if hz : z = x then x else (e.symm (σ⁻¹ (e ⟨z, hz⟩))).1
       left_inv := fun z => by
         by_cases hz : z = x
         · simp [hz]
         · have h2 : (e.symm (σ (e ⟨z, hz⟩))).1 ≠ x := (e.symm (σ (e ⟨z, hz⟩))).2
           simp [hz, h2]
       right_inv := fun z => by
         by_cases hz : z = x
         · simp [hz]
         · have h2 : (e.symm (σ.symm (e ⟨z, hz⟩))).1 ≠ x := (e.symm (σ.symm (e ⟨z, hz⟩))).2
           simp [hz, h2] },
     by
       change (if hz : x = x then x else (e.symm (σ (e ⟨x, hz⟩))).1) = x
       simp⟩
  map_one' := by
    ext z
    change (if hz : z = x then x else (e.symm ((1 : Equiv.Perm X) (e ⟨z, hz⟩))).1) = z
    by_cases hz : z = x
    · simp [hz]
    · simp [hz]
  map_mul' σ₁ σ₂ := by
    ext z
    dsimp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
    by_cases hz : z = x
    · simp [hz]
    · have h2ne : (e.symm (σ₂ (e ⟨z, hz⟩))).1 ≠ x := (e.symm (σ₂ (e ⟨z, hz⟩))).2
      simp [hz, h2ne]

private lemma induced_continuousMul_t1 {G H : Type*} [Group G] [Group H]
    [TopologicalSpace H] [ContinuousMul H] [T1Space H]
    (ψ : G →* H) (hψ : Function.Injective ψ) :
    @ContinuousMul G (TopologicalSpace.induced ψ inferInstance) _ ∧
      @T1Space G (TopologicalSpace.induced ψ inferInstance) := by
  let : TopologicalSpace G := TopologicalSpace.induced ψ inferInstance
  have hdom : Continuous ψ := continuous_induced_dom
  have hmul : ContinuousMul G := by
    refine ⟨?_⟩
    rw [continuous_induced_rng]
    change Continuous (fun p : G × G => ψ (p.1 * p.2))
    simp only [map_mul]
    exact (hdom.comp continuous_fst).mul (hdom.comp continuous_snd)
  have hemb : IsEmbedding ψ := ⟨⟨rfl⟩, hψ⟩
  exact ⟨hmul, hemb.t1Space⟩

private lemma isOpen_pointStabilizer_of_t2_continuousMul {X : Type*} [Infinite X]
    [τ : TopologicalSpace (Equiv.Perm X)] [hmul : ContinuousMul (Equiv.Perm X)]
    [ht2 : T2Space (Equiv.Perm X)] (x : X) :
    IsOpen (pointStabilizer x : Set (Equiv.Perm X)) := by
  classical
  by_contra hnot_open
  have hnot_closed : ¬ IsClosed (pointStabilizer x : Set (Equiv.Perm X)) := fun hcl =>
    hnot_open ((isOpen_pointStabilizer_iff_isClosed x).mpr hcl)
  have hproper : (pointStabilizer x : Set (Equiv.Perm X)) ⊂
      closure (pointStabilizer x : Set (Equiv.Perm X)) := by
    refine ssubset_iff_subset_ne.mpr ⟨subset_closure, fun heq => hnot_closed ?_⟩
    rw [heq]
    exact isClosed_closure
  obtain ⟨f₀, hf₀_cl, hf₀_not⟩ := Set.exists_of_ssubset hproper
  have hcl_subsemigroup : ∀ a ∈ closure (pointStabilizer x : Set (Equiv.Perm X)),
      ∀ b ∈ closure (pointStabilizer x : Set (Equiv.Perm X)),
        a * b ∈ closure (pointStabilizer x : Set (Equiv.Perm X)) := by
    intro a ha b hb
    have hcont : Continuous (fun p : Equiv.Perm X × Equiv.Perm X => p.1 * p.2) := continuous_mul
    have himg := image_closure_subset_closure_image
      (s := (pointStabilizer x : Set (Equiv.Perm X)) ×ˢ (pointStabilizer x : Set (Equiv.Perm X)))
      hcont
    have hmem : (a, b) ∈ closure ((pointStabilizer x : Set (Equiv.Perm X)) ×ˢ
        (pointStabilizer x : Set (Equiv.Perm X))) := by
      rw [closure_prod_eq]
      exact ⟨ha, hb⟩
    have hsub_prod : (fun p : Equiv.Perm X × Equiv.Perm X => p.1 * p.2) ''
        ((pointStabilizer x : Set (Equiv.Perm X)) ×ˢ (pointStabilizer x : Set (Equiv.Perm X))) ⊆
        (pointStabilizer x : Set (Equiv.Perm X)) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact (pointStabilizer x).mul_mem hu hv
    exact closure_mono hsub_prod (himg (mem_image_of_mem _ hmem))
  have hdense : closure (pointStabilizer x : Set (Equiv.Perm X)) = Set.univ := by
    ext g
    simp only [mem_univ, iff_true]
    by_cases hg : g ∈ pointStabilizer x
    · exact subset_closure hg
    · obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := pointStabilizer_maximal_subsemigroup x hf₀_not hg
      exact hcl_subsemigroup _ (hcl_subsemigroup _ (subset_closure hφ) _ hf₀_cl) _
        (subset_closure hψ)
  obtain ⟨y, hyx⟩ := ((Set.finite_singleton x).infinite_compl).nonempty
  rw [mem_compl_iff, mem_singleton_iff] at hyx
  have hsstab_closed : IsClosed (setwiseStabilizerPair x y : Set (Equiv.Perm X)) := by
    have hle_zar : τ ≤ semigroupZariskiTopology (Equiv.Perm X) :=
      (le_sSup (s := {σ : TopologicalSpace (Equiv.Perm X) |
          @ContinuousMul (Equiv.Perm X) σ _ ∧ @T2Space (Equiv.Perm X) σ}) ⟨hmul, ht2⟩).trans
        (semigroupZariskiTopology_le_semigroupHausdorffMarkovTopology (S := Equiv.Perm X))
    exact isOpen_compl_iff.mp
      (hle_zar _ (isClosed_setwiseStabilizerPair (Ne.symm hyx)).isOpen_compl)
  have hinter_eq : (pointStabilizer x : Set (Equiv.Perm X)) ∩
      (pointStabilizer y : Set (Equiv.Perm X)) =
      (setwiseStabilizerPair x y : Set (Equiv.Perm X)) ∩
        (pointStabilizer x : Set (Equiv.Perm X)) := by
    ext f
    simp only [mem_inter_iff, SetLike.mem_coe, mem_pointStabilizer_iff,
      mem_setwiseStabilizerPair_iff]
    constructor
    · rintro ⟨hfx, hfy⟩
      refine ⟨?_, hfx⟩
      ext z
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with hwx | hwy
        · exact Or.inl (hwx ▸ hfx)
        · exact Or.inr (hwy ▸ hfy)
      · intro hz
        rcases hz with hzx | hzy
        · exact ⟨x, Or.inl rfl, hzx ▸ hfx⟩
        · exact ⟨y, Or.inr rfl, hzy ▸ hfy⟩
    · rintro ⟨hfxy, hfx⟩
      refine ⟨hfx, ?_⟩
      have hfy_mem : f y ∈ ({x, y} : Set X) :=
        hfxy ▸ mem_image_of_mem f (mem_insert_of_mem _ (mem_singleton _))
      simp only [mem_insert_iff, mem_singleton_iff] at hfy_mem
      rcases hfy_mem with hfyx | hfyy
      · exact False.elim (hyx (f.injective (hfyx.trans hfx.symm)))
      · exact hfyy
  let X' := {z : X // z ≠ x}
  have : Infinite X' := ((Set.finite_singleton x).infinite_compl).to_subtype
  have hcardX' : #X' = #X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have h1 : #X ≤ #X' + 1 := by
      have huniv : (Set.univ : Set X) ⊆ ({z : X | z ≠ x} : Set X) ∪ ({x} : Set X) := by
        intro z _
        by_cases hzx : z = x <;> simp [hzx]
      have hsub_eq : #({z : X | z ≠ x} : Set X) = #X' :=
        Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      calc #X = #(Set.univ : Set X) := (Cardinal.mk_univ).symm
        _ ≤ #(Set.union ({z : X | z ≠ x} : Set X) ({x} : Set X)) :=
            Cardinal.mk_le_mk_of_subset huniv
        _ ≤ #({z : X | z ≠ x} : Set X) + #({x} : Set X) := Cardinal.mk_union_le _ _
        _ = #X' + 1 := by rw [hsub_eq, Cardinal.mk_singleton]
    exact (Cardinal.add_one_eq (Cardinal.aleph0_le_mk X')).symm ▸ h1
  obtain ⟨e⟩ := Cardinal.eq.mp hcardX'
  let ψ : Equiv.Perm X →* pointStabilizer x := ψPerm x e
  have hψ_inj : Function.Injective ψ := by
    intro σ₁ σ₂ h12
    ext w
    have hw := congrArg (fun g : pointStabilizer x => (g : Equiv.Perm X) (e.symm w).1) h12
    dsimp only [ψ, ψPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk] at hw
    have hne : (e.symm w).1 ≠ x := (e.symm w).2
    simp only [hne, ↓reduceDIte] at hw
    have hw' : e.symm (σ₁ (e (e.symm w))) = e.symm (σ₂ (e (e.symm w))) := Subtype.ext hw
    have hw'' : σ₁ (e (e.symm w)) = σ₂ (e (e.symm w)) := e.symm.injective hw'
    rwa [Equiv.apply_symm_apply] at hw''
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨g, hg⟩
    change g x = x at hg
    let σ : Equiv.Perm X :=
      { toFun := fun w => e ⟨g (e.symm w).1, fun h => (e.symm w).2 (g.injective (h.trans hg.symm))⟩
        invFun := fun w => e ⟨g⁻¹ (e.symm w).1, fun h =>
          (e.symm w).2 (g⁻¹.injective (h.trans (Equiv.Perm.inv_eq_iff_eq.mpr hg.symm).symm))⟩
        left_inv := fun w => by
          dsimp only
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact (congrArg e (Subtype.ext rfl)).trans (Equiv.apply_symm_apply e w)
        right_inv := fun w => by
          dsimp only
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          exact (congrArg e (Subtype.ext rfl)).trans (Equiv.apply_symm_apply e w) }
    refine ⟨σ, Subtype.ext (Equiv.ext fun z => ?_)⟩
    dsimp only [ψ, ψPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, σ]
    by_cases hz : z = x
    · simp [hz, hg]
    · simp [hz]
  let y' : X := e ⟨y, hyx⟩
  have hpre_y' : ψ ⁻¹' {g : pointStabilizer x | (g : Equiv.Perm X) ∈ pointStabilizer y} =
      (pointStabilizer y' : Set (Equiv.Perm X)) := by
    ext σ
    simp only [mem_preimage, mem_ofPred_eq, SetLike.mem_coe, mem_pointStabilizer_iff,
      ψ, ψPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, y', hyx, ↓reduceDIte]
    constructor
    · intro h
      have h1 : e.symm (σ (e ⟨y, hyx⟩)) = ⟨y, hyx⟩ := Subtype.ext h
      exact e.symm.injective (h1.trans (Equiv.symm_apply_apply e ⟨y, hyx⟩).symm)
    · intro h
      rw [h, Equiv.symm_apply_apply]
  have hW_ex : ∃ W : Set (Equiv.Perm X), IsOpen W ∧
      ψ ⁻¹' (Subtype.val ⁻¹' W) =
        ψ ⁻¹' {g : pointStabilizer x | (g : Equiv.Perm X) ∈ pointStabilizer y} := by
    let τ_sub : TopologicalSpace (pointStabilizer x) := inferInstance
    have hmul_sub : @ContinuousMul (pointStabilizer x) τ_sub _ := by
      refine ⟨?_⟩
      rw [continuous_induced_rng]
      change Continuous (fun p : pointStabilizer x × pointStabilizer x =>
        (p.1 : Equiv.Perm X) * (p.2 : Equiv.Perm X))
      exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    obtain ⟨hmul', _⟩ := @induced_continuousMul_t1 (Equiv.Perm X) (pointStabilizer x) _ _
      τ_sub hmul_sub inferInstance ψ hψ_inj
    have hclosed_y' : @IsClosed (Equiv.Perm X) (TopologicalSpace.induced ψ τ_sub)
        (pointStabilizer y' : Set (Equiv.Perm X)) := by
      rw [← hpre_y']
      have hclosed_sub : @IsClosed (pointStabilizer x) τ_sub
          {g : pointStabilizer x | (g : Equiv.Perm X) ∈ pointStabilizer y} := by
        have heq_sub : {g : pointStabilizer x | (g : Equiv.Perm X) ∈ pointStabilizer y} =
            Subtype.val ⁻¹' (setwiseStabilizerPair x y : Set (Equiv.Perm X)) := by
          ext ⟨g, hg⟩
          have hmem := Set.ext_iff.mp hinter_eq g
          simp only [mem_inter_iff, SetLike.mem_coe] at hmem
          simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe]
          exact ⟨fun hgy => (hmem.mp ⟨hg, hgy⟩).1, fun hxy_g => (hmem.mpr ⟨hxy_g, hg⟩).2⟩
        rw [heq_sub]
        exact hsstab_closed.preimage continuous_subtype_val
      exact @IsClosed.preimage (Equiv.Perm X) (pointStabilizer x)
        (TopologicalSpace.induced ψ τ_sub) τ_sub ψ
        (@continuous_induced_dom (Equiv.Perm X) (pointStabilizer x) ψ τ_sub) _ hclosed_sub
    have hopen_y' : @IsOpen (Equiv.Perm X) (TopologicalSpace.induced ψ τ_sub)
        (pointStabilizer y' : Set (Equiv.Perm X)) :=
      (@isOpen_pointStabilizer_iff_isClosed X _
        (TopologicalSpace.induced ψ τ_sub) hmul' y').mpr hclosed_y'
    rw [← hpre_y', isOpen_induced_iff] at hopen_y'
    obtain ⟨U_sub, hU_sub_open, hU_sub_eq⟩ := hopen_y'
    rw [isOpen_induced_iff] at hU_sub_open
    obtain ⟨W, hW_open, rfl⟩ := hU_sub_open
    exact ⟨W, hW_open, hU_sub_eq⟩
  obtain ⟨W, hW_open, hU_sub_eq⟩ := hW_ex
  have hW_inter : (pointStabilizer x : Set (Equiv.Perm X)) ∩ W =
      (pointStabilizer x : Set (Equiv.Perm X)) ∩ (pointStabilizer y : Set (Equiv.Perm X)) := by
    ext g
    simp only [mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hgx, hgW⟩
      refine ⟨hgx, ?_⟩
      obtain ⟨σ, hσ⟩ := hψ_surj ⟨g, hgx⟩
      have hmem_pre : σ ∈ ψ ⁻¹' (Subtype.val ⁻¹' W) := by
        simp [hσ, hgW]
      rw [hU_sub_eq] at hmem_pre
      simp only [mem_preimage, mem_ofPred_eq, hσ] at hmem_pre
      exact hmem_pre
    · rintro ⟨hgx, hgy⟩
      refine ⟨hgx, ?_⟩
      obtain ⟨σ, hσ⟩ := hψ_surj ⟨g, hgx⟩
      have hmem_pre :
          σ ∈ ψ ⁻¹' {k : pointStabilizer x | (k : Equiv.Perm X) ∈ pointStabilizer y} := by
        simp [hσ, hgy]
      rw [← hU_sub_eq] at hmem_pre
      simpa [hσ] using hmem_pre
  let V : Set (Equiv.Perm X) :=
    W \ closure ((pointStabilizer x : Set (Equiv.Perm X)) ∩
      (pointStabilizer y : Set (Equiv.Perm X)))
  have hV_open : IsOpen V := hW_open.sdiff isClosed_closure
  have hV_disj : V ∩ (pointStabilizer x : Set (Equiv.Perm X)) = ∅ := by
    ext g
    simp only [V, mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hgW, hnot_cl⟩ hgx
    exact hnot_cl (subset_closure (by rw [← hW_inter]; exact ⟨hgx, hgW⟩))
  have hV_empty : V = ∅ := by
    by_contra hVne
    obtain ⟨g, hgV⟩ := Set.nonempty_iff_ne_empty.mpr hVne
    have hg_cl : g ∈ closure (pointStabilizer x : Set (Equiv.Perm X)) :=
      hdense ▸ mem_univ g
    rw [mem_closure_iff] at hg_cl
    obtain ⟨f, hfV, hfx⟩ := hg_cl V hV_open hgV
    have : f ∈ V ∩ (pointStabilizer x : Set (Equiv.Perm X)) := ⟨hfV, hfx⟩
    rw [hV_disj] at this
    exact this
  have hW_sub_sstab : W ⊆ (setwiseStabilizerPair x y : Set (Equiv.Perm X)) := by
    intro g hgW
    have hg_cl : g ∈ closure ((pointStabilizer x : Set (Equiv.Perm X)) ∩
        (pointStabilizer y : Set (Equiv.Perm X))) := by
      by_contra hnot
      have : g ∈ V := ⟨hgW, hnot⟩
      rw [hV_empty] at this
      exact this
    have hsub_cl : closure ((pointStabilizer x : Set (Equiv.Perm X)) ∩
        (pointStabilizer y : Set (Equiv.Perm X))) ⊆
        (setwiseStabilizerPair x y : Set (Equiv.Perm X)) :=
      hsstab_closed.closure_subset_iff.mpr (hinter_eq ▸ inter_subset_left)
    exact hsub_cl hg_cl
  have h1W : (1 : Equiv.Perm X) ∈ W := by
    have : (1 : Equiv.Perm X) ∈ (pointStabilizer x : Set (Equiv.Perm X)) ∩
        (pointStabilizer y : Set (Equiv.Perm X)) := ⟨rfl, rfl⟩
    rw [← hW_inter] at this
    exact this.2
  have hsstab_xy_open : IsOpen (setwiseStabilizerPair x y : Set (Equiv.Perm X)) :=
    isOpen_subgroup_of_nhds_one (setwiseStabilizerPair x y) hW_open h1W hW_sub_sstab
  obtain ⟨z, hzxy⟩ := (({x, y} : Set X).toFinite.infinite_compl).nonempty
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hzxy
  let swapYZ : Equiv.Perm X := Equiv.swap y z
  have hsstab_xz_open : IsOpen (setwiseStabilizerPair x z : Set (Equiv.Perm X)) := by
    have heq_xz : (setwiseStabilizerPair x z : Set (Equiv.Perm X)) =
        (fun f : Equiv.Perm X => swapYZ * f * swapYZ) ⁻¹'
          (setwiseStabilizerPair x y : Set (Equiv.Perm X)) := by
      ext f
      simp only [SetLike.mem_coe, mem_setwiseStabilizerPair_iff, mem_preimage,
        Equiv.Perm.coe_mul, Set.image_comp]
      have hswap_xz : swapYZ '' ({x, z} : Set X) = {x, y} := by
        ext w
        simp only [swapYZ, mem_image, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨t, htx | htz, rfl⟩
          · rw [htx]
            exact Or.inl (Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzxy.1))
          · rw [htz]
            exact Or.inr (Equiv.swap_apply_right y z)
        · rintro (hwx | hwy)
          · rw [hwx]
            exact ⟨x, Or.inl rfl, Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzxy.1)⟩
          · rw [hwy]
            exact ⟨z, Or.inr rfl, Equiv.swap_apply_right y z⟩
      have hswap_xy : swapYZ '' ({x, y} : Set X) = {x, z} := by
        ext w
        simp only [swapYZ, mem_image, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨t, htx | hty, rfl⟩
          · rw [htx]
            exact Or.inl (Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzxy.1))
          · rw [hty]
            exact Or.inr (Equiv.swap_apply_left y z)
        · rintro (hwx | hwz)
          · rw [hwx]
            exact ⟨x, Or.inl rfl, Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzxy.1)⟩
          · rw [hwz]
            exact ⟨y, Or.inr rfl, Equiv.swap_apply_left y z⟩
      rw [hswap_xy]
      constructor
      · intro hf
        rw [hf, hswap_xz]
      · intro hf
        have h1 : swapYZ '' (swapYZ '' (f '' ({x, z} : Set X))) =
            swapYZ '' ({x, y} : Set X) :=
          congrArg (Set.image swapYZ) hf
        have h2 : swapYZ '' (swapYZ '' (f '' ({x, z} : Set X))) = f '' ({x, z} : Set X) := by
          ext w
          simp [swapYZ]
        rw [h2, hswap_xy] at h1
        exact h1
    rw [heq_xz]
    exact hsstab_xy_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hinter_open : IsOpen ((setwiseStabilizerPair x y : Set (Equiv.Perm X)) ∩
      (setwiseStabilizerPair x z : Set (Equiv.Perm X))) :=
    hsstab_xy_open.inter hsstab_xz_open
  have hinter_sub : (setwiseStabilizerPair x y : Set (Equiv.Perm X)) ∩
      (setwiseStabilizerPair x z : Set (Equiv.Perm X)) ⊆
      (pointStabilizer x : Set (Equiv.Perm X)) := by
    rintro f ⟨hfxy, hfxz⟩
    change f x = x
    have h1 : f x ∈ ({x, y} : Set X) := hfxy ▸ mem_image_of_mem f (mem_insert _ _)
    have h2 : f x ∈ ({x, z} : Set X) := hfxz ▸ mem_image_of_mem f (mem_insert _ _)
    simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h1
    · exact h1
    · exact h2
    · exact False.elim (hzxy.2 (h1.symm.trans h2).symm)
  exact hnot_open (isOpen_subgroup_of_nhds_one (pointStabilizer x) hinter_open
    ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩ hinter_sub)

private lemma pointwisePermTopology_eq_generateFrom (X : Type*) :
    pointwisePermTopology X =
      TopologicalSpace.generateFrom
        {U : Set (Equiv.Perm X) | ∃ x y : X, U = {g : Equiv.Perm X | g x = y}} := by
  apply le_antisymm
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro U ⟨x, y, rfl⟩
    let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
    have hdom : Continuous (fun g : Equiv.Perm X => ((g : X → X), (g.symm : X → X))) :=
      continuous_induced_dom
    have hcont_eval : Continuous (fun g : Equiv.Perm X => g x) :=
      (continuous_apply x).comp (continuous_fst.comp hdom)
    exact (isOpen_discrete {y}).preimage hcont_eval
  · let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    let : TopologicalSpace (Equiv.Perm X) :=
      TopologicalSpace.generateFrom
        {U : Set (Equiv.Perm X) | ∃ x y : X, U = {g : Equiv.Perm X | g x = y}}
    have hcont_id : @Continuous (Equiv.Perm X) (Equiv.Perm X) _
        (pointwisePermTopology X) id := by
      rw [continuous_induced_rng]
      simp only [Function.comp_def, id_eq, Equiv.Perm.inv_def]
      refine Continuous.prodMk (continuous_pi fun x => ?_) (continuous_pi fun x => ?_)
      · rw [continuous_def]
        intro S _
        have heqS : (fun g : Equiv.Perm X => g x) ⁻¹' S =
            ⋃ y ∈ S, {g : Equiv.Perm X | g x = y} := by
          ext g; simp
        rw [heqS]
        exact isOpen_biUnion fun y _ => TopologicalSpace.GenerateOpen.basic _ ⟨x, y, rfl⟩
      · rw [continuous_def]
        intro S _
        have heqS : (fun g : Equiv.Perm X => g.symm x) ⁻¹' S =
            ⋃ y ∈ S, {g : Equiv.Perm X | g y = x} := by
          ext g
          simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
          exact ⟨fun h => ⟨g.symm x, h, Equiv.apply_symm_apply g x⟩,
            by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [heqS]
        exact isOpen_biUnion fun y _ => TopologicalSpace.GenerateOpen.basic _ ⟨y, x, rfl⟩
    exact ((@continuous_iff_le_induced (Equiv.Perm X) (Equiv.Perm X) (f := id) _
      (pointwisePermTopology X)).mp hcont_id).trans
      (@induced_id (Equiv.Perm X) (pointwisePermTopology X)).le

/-- **Theorem 1.20** (`\label{paramin}`): For every set $X$, the semigroup Hausdorff–Markov
topology $\mathcal{HM}(\mathrm{Sym}(X))$ coincides with the topology of pointwise convergence on
$\mathrm{Sym}(X)$. -/
theorem semigroupHausdorffMarkovTopology_perm_eq_pointwise (X : Type*) :
    semigroupHausdorffMarkovTopology (Equiv.Perm X) = pointwisePermTopology X := by
  classical
  by_cases hfin : Finite X
  · have : Finite (Equiv.Perm X) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hhm : semigroupHausdorffMarkovTopology (Equiv.Perm X) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [semigroupHausdorffMarkovTopology_def]
      refine sSup_le ?_
      rintro τ ⟨_, ht2⟩
      let : TopologicalSpace (Equiv.Perm X) := τ
      have : T2Space (Equiv.Perm X) := ht2
      exact (DiscreteTopology.eq_bot (α := Equiv.Perm X)).le
    have hpw : pointwisePermTopology X = ⊥ := by
      let : TopologicalSpace X := ⊥
      have : DiscreteTopology X := ⟨rfl⟩
      let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
      have : DiscreteTopology (Equiv.Perm X) := Equiv.Perm.instDiscreteTopology
      exact DiscreteTopology.eq_bot
    exact hhm.trans hpw.symm
  · rw [not_finite_iff_infinite] at hfin
    have hmul_pw : @ContinuousMul (Equiv.Perm X) (pointwisePermTopology X) _ := by
      let : TopologicalSpace X := ⊥
      have : DiscreteTopology X := ⟨rfl⟩
      exact @IsTopologicalGroup.toContinuousMul (Equiv.Perm X) (pointwisePermTopology X) _
        Equiv.Perm.instIsTopologicalGroup
    have ht2_pw : @T2Space (Equiv.Perm X) (pointwisePermTopology X) := by
      let : TopologicalSpace X := ⊥
      have : DiscreteTopology X := ⟨rfl⟩
      exact Equiv.Perm.instT2Space
    have hge : pointwisePermTopology X ≤ semigroupHausdorffMarkovTopology (Equiv.Perm X) := by
      rw [semigroupHausdorffMarkovTopology_def]
      exact le_sSup ⟨hmul_pw, ht2_pw⟩
    refine le_antisymm ?_ hge
    rw [semigroupHausdorffMarkovTopology_def]
    refine sSup_le ?_
    rintro τ ⟨hmul, ht2⟩
    rw [pointwisePermTopology_eq_generateFrom X]
    refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro U ⟨x, y, rfl⟩
    change @IsOpen (Equiv.Perm X) τ {g : Equiv.Perm X | g x = y}
    have hshift : {g : Equiv.Perm X | g x = y} =
        (fun g : Equiv.Perm X => (Equiv.swap x y)⁻¹ * g) ⁻¹'
          (pointStabilizer x : Set (Equiv.Perm X)) := by
      ext g
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, mem_pointStabilizer_iff,
        Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv]
      constructor
      · intro h; rw [h, Equiv.swap_apply_right]
      · intro h; exact (Equiv.swap x y).injective (h.trans (Equiv.swap_apply_right x y).symm)
    rw [hshift]
    have hstab_open : @IsOpen (Equiv.Perm X) τ (pointStabilizer x : Set (Equiv.Perm X)) :=
      @isOpen_pointStabilizer_of_t2_continuousMul X hfin τ hmul ht2 x
    have hcont_shift : @Continuous (Equiv.Perm X) (Equiv.Perm X) τ τ
        (fun g : Equiv.Perm X => (Equiv.swap x y)⁻¹ * g) := by
      let : TopologicalSpace (Equiv.Perm X) := τ
      have : ContinuousMul (Equiv.Perm X) := hmul
      exact continuous_const.mul continuous_id
    exact @IsOpen.preimage (Equiv.Perm X) (Equiv.Perm X) τ τ _ hcont_shift _ hstab_open

end SymHausdorffMarkov

end Papers.arxiv_2506_11500
