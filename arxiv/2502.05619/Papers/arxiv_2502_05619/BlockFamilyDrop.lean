module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2502_05619.Families

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Families of Solvable Evolution Algebras

Formalization of Section 2.1 of Ladra, Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra
lattice of solvable evolution algebras* (`arXiv:2502.05619`, lines 170–220):

1. **One-dimensional derived family $\mathcal{E}_k(\lambda_1, \dots, \lambda_n)$
   (`\eqref{def:solv_1}`)**: `solvableOneDimDerivedMatrix`, `solvableOneDimDerived`, basis
   multiplication, one-dimensionality of the derived subalgebra when `∃ i, lam i ≠ 0`, and
   metabelian solvability (`A^{(2)} = ⊥`) when `∑ j with j.val < k, lam j = 0`.
2. **Nilpotent vs. non-nilpotent dichotomy (`[CGOT_13, Remark 2.6]`)**:
   `isNilpotent_solvableOneDimDerived_iff` and rescaled normal form
   `exists_algEquiv_solvableOneDimDerived_first_eq_one` with `lam' 0 = 1`.
3. **Classification when $\dim \mathcal{E}^{(2)} = 1$ and $\mathcal{E}^{(3)} = 0$
   (`[CGOT_13, Proposition 2.5]`)**:
   `exists_algEquiv_solvableOneDimDerived_of_finrank_derivedSeries_one`.
4. **Block lower-triangular family $\mathcal{F}(\mathcal{E}_1, \dots, \mathcal{E}_r)$
   (`Definition 2.2`)**: `solvableBlockDiagMatrix`,
   `solvableBlockLowerMatrix`, `InSolvableBlockFamily`, basic-ideal block sum, nilpotency of the
   quotient, and solvability (`InSolvableBlockFamily.isSolvable`).
5. **Dropping nilpotent blocks (`Lemma 2.3`) & arbitrary solvability
   index family**: `inSolvableBlockFamily_drop_nilpotent`, `arbitrarySolvabilityIndexMatrix`,
   `inSolvableBlockFamily_arbitrarySolvabilityIndex`, `not_isNilpotent_arbitrarySolvabilityIndex`,
   and `isSolvableOfIndex_arbitrarySolvabilityIndex`.
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra


/-! ### 5. `Lemma 2.3` & arbitrary solvability index example -/

section DropNilpotentAndArbitraryIndex

/-- `Lemma 2.3`: if `r ≥ 2` and the `s₀`-th block `E_{s₀}` is nilpotent
(`∀ j < k s₀, lam s₀ j = 0`), then `F(E₁, …, Eᵣ) ⊆ F(E₁, …, Ê_{s₀}, …, Eᵣ)`. -/
theorem inSolvableBlockFamily_drop_nilpotent
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {r : ℕ} (hr2 : 2 ≤ r) (d k : Fin r → ℕ)
    (hd : ∀ s, 1 ≤ d s) (hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s)
    (lam : ∀ s, Fin (d s) → K)
    (hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0)
    (s₀ : Fin r) (hnil : ∀ j : Fin (d s₀), j.val < k s₀ → lam s₀ j = 0)
    (hF : InSolvableBlockFamily K A (by omega) d k hd hk1 hkd lam hlam) :
    let r' := r - 1
    let ι₀ : Fin (r' + 1) ≃ Fin r := finCongr (by omega)
    let inc : Fin r' ↪ Fin r :=
      ⟨fun t ↦ ι₀ ((ι₀.symm s₀).succAbove t),
       fun _ _ h ↦ (ι₀.symm s₀).succAbove_right_injective (ι₀.injective h)⟩
    InSolvableBlockFamily K A (by omega : 1 ≤ r') (d ∘ inc) (k ∘ inc)
      (fun t ↦ hd (inc t)) (fun t ↦ hk1 (inc t)) (fun t ↦ hkd (inc t))
      (fun t ↦ lam (inc t)) (fun t ↦ hlam (inc t)) := by
  intro r' ι₀ inc
  obtain ⟨n, hm, b, C, L, hb, hL_tri, hmat⟩ := hF
  let d' : Fin r' → ℕ := d ∘ inc
  let k' : Fin r' → ℕ := k ∘ inc
  let lam' : ∀ t : Fin r', Fin (d' t) → K := fun t ↦ lam (inc t)
  let m := ∑ s : Fin r, d s
  let m' := ∑ t : Fin r', d' t
  have hm_eq : m = m' + d s₀ := by
    have hsum1 : m = ∑ x : Fin (r' + 1), d (ι₀ x) := (Equiv.sum_comp ι₀ d).symm
    rw [hsum1, Fin.sum_univ_succAbove (fun x ↦ d (ι₀ x)) (ι₀.symm s₀), ι₀.apply_symm_apply,
      add_comm]
    rfl
  have hm' : m' ≤ n := by omega
  have hds₀_le : d s₀ ≤ n - m' := by omega
  let e_rem : Fin (n - m') ≃ Fin (d s₀) ⊕ Fin ((n - m') - d s₀) :=
    (blockSplitEquiv hds₀_le).symm
  let e_tail : Fin ((n - m') - d s₀) ≃ Fin (n - m) := finCongr (by omega)
  let f_mid : Fin (d s₀) ⊕ Fin ((n - m') - d s₀) → Fin (∑ s, d s) ⊕ Fin (n - m) :=
    Sum.map (fun a ↦ finSigmaFinEquiv ⟨s₀, a⟩) e_tail
  let f_left : ((t : Fin r') × Fin (d' t)) → Fin (∑ s, d s) ⊕ Fin (n - m) :=
    fun p ↦ Sum.inl (finSigmaFinEquiv ⟨inc p.1, p.2⟩)
  let g_dom : Fin n ≃ ((t : Fin r') × Fin (d' t)) ⊕ (Fin (d s₀) ⊕ Fin ((n - m') - d s₀)) :=
    (blockSplitEquiv hm').symm.trans (finSigmaFinEquiv.symm.sumCongr e_rem)
  have hσ_bij : Function.Bijective
      (fun x : Fin n ↦ blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom x))) := by
    refine ⟨fun x₁ x₂ heq ↦ g_dom.injective ?_, fun y ↦ ?_⟩
    · have hsum := (blockSplitEquiv hm).injective heq
      generalize g_dom x₁ = z₁, g_dom x₂ = z₂ at hsum
      rcases z₁ with p₁ | (a₁ | u₁) <;> rcases z₂ with p₂ | (a₂ | u₂)
      · simp only [Sum.elim_inl, f_left, Sum.inl.injEq] at hsum
        rcases p₁ with ⟨t₁, i₁⟩
        rcases p₂ with ⟨t₂, i₂⟩
        have hsig := finSigmaFinEquiv.injective hsum
        have ht : t₁ = t₂ := inc.injective (congrArg Sigma.fst hsig)
        subst ht
        have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj hsig).2
        subst hi
        rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, f_left, f_mid, Sum.map_inl, Sum.inl.injEq] at hsum
        have hsig := finSigmaFinEquiv.injective hsum
        exfalso
        have hne : inc p₁.1 ≠ s₀ := by
          dsimp [inc]; intro h
          exact Fin.succAbove_ne (ι₀.symm s₀) p₁.1 (ι₀.injective h)
        exact hne (congrArg Sigma.fst hsig)
      · simp [f_left, f_mid] at hsum
      · simp only [Sum.elim_inl, Sum.elim_inr, f_left, f_mid, Sum.map_inl, Sum.inl.injEq] at hsum
        have hsig := finSigmaFinEquiv.injective hsum
        exfalso
        have hne : inc p₂.1 ≠ s₀ := by
          dsimp [inc]; intro h
          exact Fin.succAbove_ne (ι₀.symm s₀) p₂.1 (ι₀.injective h)
        exact hne (congrArg Sigma.fst hsig.symm)
      · simp only [Sum.elim_inr, f_mid, Sum.map_inl, Sum.inl.injEq] at hsum
        have hsig := finSigmaFinEquiv.injective hsum
        congr 2; exact eq_of_heq (Sigma.mk.inj hsig).2
      · simp [f_mid] at hsum
      · simp [f_left, f_mid] at hsum
      · simp [f_mid] at hsum
      · simp only [Sum.elim_inr, f_mid, Sum.map_inr, Sum.inr.injEq] at hsum
        congr 2; exact e_tail.injective hsum
    · obtain ⟨w, rfl⟩ := (blockSplitEquiv hm).surjective y
      rcases w with k_idx | u
      · obtain ⟨⟨s, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k_idx
        by_cases hs : s = s₀
        · subst hs
          refine ⟨g_dom.symm (Sum.inr (Sum.inl j)), ?_⟩
          simp [f_mid]
        · have hex : ∃ t : Fin r', inc t = s := by
            have hne' : ι₀.symm s ≠ ι₀.symm s₀ := fun h ↦ hs (ι₀.symm.injective h)
            obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne'
            refine ⟨t, ?_⟩
            change ι₀ ((ι₀.symm s₀).succAbove t) = s
            rw [ht, ι₀.apply_symm_apply]
          obtain ⟨t, rfl⟩ := hex
          refine ⟨g_dom.symm (Sum.inl ⟨t, j⟩), ?_⟩
          simp [f_left]
      · refine ⟨g_dom.symm (Sum.inr (Sum.inr (e_tail.symm u))), ?_⟩
        simp [f_mid]
  let σ : Fin n ≃ Fin n := Equiv.ofBijective _ hσ_bij
  let b' : Module.Basis (Fin n) K A := b.reindex σ.symm
  have hb'_nat : IsNaturalBasis b' := fun i j hij ↦ by
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb (σ i) (σ j) fun h ↦ hij (σ.injective h)
  have hmat_b' : ∀ i j : Fin n, structureMatrix b' i j = structureMatrix b (σ i) (σ j) := by
    intro i j
    simp only [structureMatrix_apply, b', Module.Basis.reindex_apply, Equiv.symm_symm,
      Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]
  let C' : Matrix (Fin (n - m')) (Fin m') K := fun u j ↦
    structureMatrix b' (blockSplitEquiv hm' (Sum.inr u)) (blockSplitEquiv hm' (Sum.inl j))
  let L' : Matrix (Fin (n - m')) (Fin (n - m')) K := fun u v ↦
    structureMatrix b' (blockSplitEquiv hm' (Sum.inr u)) (blockSplitEquiv hm' (Sum.inr v))
  refine ⟨n, hm', b', C', L', hb'_nat, ?_, ?_⟩
  · intro u v huv
    change structureMatrix b' (blockSplitEquiv hm' (Sum.inr u))
      (blockSplitEquiv hm' (Sum.inr v)) = 0
    rw [hmat_b']
    have hu_split : g_dom (blockSplitEquiv hm' (Sum.inr u)) = Sum.inr (e_rem u) := by
      simp [g_dom]
    have hv_split : g_dom (blockSplitEquiv hm' (Sum.inr v)) = Sum.inr (e_rem v) := by
      simp [g_dom]
    have hσu : σ (blockSplitEquiv hm' (Sum.inr u)) =
        blockSplitEquiv hm (f_mid (e_rem u)) := by
      change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
      rw [hu_split]; rfl
    have hσv : σ (blockSplitEquiv hm' (Sum.inr v)) =
        blockSplitEquiv hm (f_mid (e_rem v)) := by
      change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
      rw [hv_split]; rfl
    rw [hσu, hσv]
    rcases heu : e_rem u with a | u₁ <;> rcases hev : e_rem v with b₁ | v₁
    · have hu_val : u.val = a.val := by
        have h1 : u = blockSplitEquiv hds₀_le (Sum.inl a) :=
          (blockSplitEquiv hds₀_le).symm.injective (heu.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inl_val]
      have hv_val : v.val = b₁.val := by
        have h1 : v = blockSplitEquiv hds₀_le (Sum.inl b₁) :=
          (blockSplitEquiv hds₀_le).symm.injective (hev.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inl_val]
      rw [hmat]
      simp only [f_mid, Sum.map_inl]
      rw [solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
      simp only [↓reduceIte]
      by_cases hb_lt : b₁.val < k s₀
      · simp only [hb_lt, ite_true]
        have huv_val : u.val ≤ v.val := Fin.le_def.mp huv
        exact hnil a (by omega)
      · simp [hb_lt]
    · rw [hmat]
      simp only [f_mid, Sum.map_inl, Sum.map_inr]
      rw [solvableBlockLowerMatrix_inl_inr]
    · exfalso
      have hu_val : u.val = d s₀ + u₁.val := by
        have h1 : u = blockSplitEquiv hds₀_le (Sum.inr u₁) :=
          (blockSplitEquiv hds₀_le).symm.injective (heu.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inr_val]
      have hv_val : v.val = b₁.val := by
        have h1 : v = blockSplitEquiv hds₀_le (Sum.inl b₁) :=
          (blockSplitEquiv hds₀_le).symm.injective (hev.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inl_val]
      have huv_val : u.val ≤ v.val := Fin.le_def.mp huv
      have hb_lt : b₁.val < d s₀ := b₁.isLt
      omega
    · rw [hmat]
      simp only [f_mid, Sum.map_inr]
      rw [solvableBlockLowerMatrix_inr_inr]
      have hu_val : u.val = d s₀ + u₁.val := by
        have h1 : u = blockSplitEquiv hds₀_le (Sum.inr u₁) :=
          (blockSplitEquiv hds₀_le).symm.injective (heu.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inr_val]
      have hv_val : v.val = d s₀ + v₁.val := by
        have h1 : v = blockSplitEquiv hds₀_le (Sum.inr v₁) :=
          (blockSplitEquiv hds₀_le).symm.injective (hev.trans (Equiv.symm_apply_apply _ _).symm)
        rw [h1, blockSplitEquiv_inr_val]
      have huv_val : u.val ≤ v.val := Fin.le_def.mp huv
      exact hL_tri (e_tail u₁) (e_tail v₁) (Fin.le_def.mpr (by dsimp [e_tail]; omega))
  · refine Matrix.ext fun i j ↦ ?_
    obtain ⟨wi, rfl⟩ := (blockSplitEquiv hm').surjective i
    obtain ⟨wj, rfl⟩ := (blockSplitEquiv hm').surjective j
    rcases wi with i' | u <;> rcases wj with j' | v
    · rw [solvableBlockLowerMatrix_inl_inl]
      obtain ⟨pi, rfl⟩ := finSigmaFinEquiv.surjective i'
      obtain ⟨pj, rfl⟩ := finSigmaFinEquiv.surjective j'
      rw [hmat_b']
      have hσi : σ (blockSplitEquiv hm' (Sum.inl (finSigmaFinEquiv pi))) =
          blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨inc pi.1, pi.2⟩)) := by
        change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
        simp [g_dom, f_left]
      have hσj : σ (blockSplitEquiv hm' (Sum.inl (finSigmaFinEquiv pj))) =
          blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨inc pj.1, pj.2⟩)) := by
        change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
        simp [g_dom, f_left]
      rw [hσi, hσj, hmat, solvableBlockLowerMatrix_inl_inl,
        solvableBlockDiagMatrix_apply_sigma, solvableBlockDiagMatrix_apply_sigma]
      by_cases hp : pi.1 = pj.1
      · simp [hp, d']
      · have hinc : inc pi.1 ≠ inc pj.1 := fun h ↦ hp (inc.injective h)
        simp [hp, hinc]
    · rw [solvableBlockLowerMatrix_inl_inr, hmat_b']
      have hσi : σ (blockSplitEquiv hm' (Sum.inl i')) =
          blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨inc (finSigmaFinEquiv.symm i').1,
            (finSigmaFinEquiv.symm i').2⟩)) := by
        change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
        simp [g_dom, f_left]
      have hσv : σ (blockSplitEquiv hm' (Sum.inr v)) =
          blockSplitEquiv hm (f_mid (e_rem v)) := by
        change blockSplitEquiv hm (Sum.elim f_left f_mid (g_dom _)) = _
        simp [g_dom]
      rw [hσi, hσv, hmat]
      rcases e_rem v with a | v₁
      · simp only [f_mid, Sum.map_inl]
        rw [solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma]
        have hne : inc (finSigmaFinEquiv.symm i').1 ≠ s₀ := by
          dsimp [inc]; intro h
          exact Fin.succAbove_ne (ι₀.symm s₀) _ (ι₀.injective h)
        simp [hne]
      · simp only [f_mid, Sum.map_inr]
        rw [solvableBlockLowerMatrix_inl_inr]
    · rw [solvableBlockLowerMatrix_inr_inl]
    · rw [solvableBlockLowerMatrix_inr_inr]

/-- Structure matrix of the `n`-dimensional family (L217–219) with `e₁² = -e₂² = e₁ + e₂`,
`eᵢ² = e_{i-1}` (`3 ≤ i ≤ k`), and `eᵢ² = 0` (`i > k`). -/
@[expose] def arbitrarySolvabilityIndexMatrix (n k : ℕ) (_hk3 : 3 ≤ k) (_hkn : k ≤ n)
    (K : Type*) [Ring K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val < 2 then 1 else 0)
    else if i.val = 1 then (if j.val < 2 then -1 else 0)
    else if i.val < k then (if j.val + 1 = i.val then 1 else 0)
    else 0

theorem arbitrarySolvabilityIndexMatrix_def (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (K : Type*) [Ring K] :
    arbitrarySolvabilityIndexMatrix n k hk3 hkn K =
      Matrix.of fun i j ↦
        if i.val = 0 then (if j.val < 2 then 1 else 0)
        else if i.val = 1 then (if j.val < 2 then -1 else 0)
        else if i.val < k then (if j.val + 1 = i.val then 1 else 0)
        else 0 := rfl

@[simp] theorem arbitrarySolvabilityIndexMatrix_apply (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (K : Type*) [Ring K] (i j : Fin n) :
    arbitrarySolvabilityIndexMatrix n k hk3 hkn K i j =
      if i.val = 0 then (if j.val < 2 then 1 else 0)
      else if i.val = 1 then (if j.val < 2 then -1 else 0)
      else if i.val < k then (if j.val + 1 = i.val then 1 else 0)
      else 0 := rfl

/-- The algebra `OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K)` belongs to the
1-block family `F(E₂(1, -1))` (`Definition 2.2`, L217–219). -/
theorem inSolvableBlockFamily_arbitrarySolvabilityIndex (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (K : Type*) [Field K] :
    InSolvableBlockFamily K (OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K))
      (r := 1) le_rfl (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun _ ↦ le_rfl)
      (fun _ j ↦ if j.val = 0 then (1 : K) else -1)
      (fun _ ↦ ⟨⟨⟨0, by omega⟩, by simp⟩, by
        rw [Finset.filter_true_of_mem fun j _ ↦ j.isLt, Fin.sum_univ_two]; simp⟩) := by
  let d : Fin 1 → ℕ := fun _ ↦ 2
  let kBlk : Fin 1 → ℕ := fun _ ↦ 2
  let lam : ∀ _ : Fin 1, Fin 2 → K := fun _ j ↦ if j.val = 0 then (1 : K) else -1
  have hm : ∑ s : Fin 1, d s ≤ n := by simp [d]; omega
  let C : Matrix (Fin (n - ∑ s : Fin 1, d s)) (Fin (∑ s : Fin 1, d s)) K :=
    Matrix.of fun u j ↦ if u.val = 0 ∧ j.val = 1 then 1 else 0
  let L : Matrix (Fin (n - ∑ s : Fin 1, d s)) (Fin (n - ∑ s : Fin 1, d s)) K :=
    Matrix.of fun u v ↦ if u.val + 2 < k ∧ v.val + 1 = u.val then 1 else 0
  let M := arbitrarySolvabilityIndexMatrix n k hk3 hkn K
  refine ⟨n, hm, stdBasis M, C, L, isNaturalBasis_stdBasis M, ?_, ?_⟩
  · intro u v huv
    have huv_val : u.val ≤ v.val := Fin.le_def.mp huv
    dsimp [L]
    simp [show ¬ (u.val + 2 < k ∧ v.val + 1 = u.val) by omega]
  · rw [structureMatrix_stdBasis]
    ext i j
    obtain ⟨wi, rfl⟩ := (blockSplitEquiv hm).surjective i
    obtain ⟨wj, rfl⟩ := (blockSplitEquiv hm).surjective j
    rcases wi with i' | u <;> rcases wj with j' | v
    · simp only [solvableBlockLowerMatrix_inl_inl]
      obtain ⟨⟨s₁, i₁⟩, rfl⟩ := finSigmaFinEquiv.surjective i'
      obtain ⟨⟨s₂, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective j'
      have h0i : s₁ = 0 := Subsingleton.elim _ _
      have h0j : s₂ = 0 := Subsingleton.elim _ _
      subst h0i h0j
      rw [solvableBlockDiagMatrix_apply_sigma]
      dsimp [M, arbitrarySolvabilityIndexMatrix, lam, kBlk]
      have h0 :
          (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨0, (0 : Fin (d 0))⟩))).val = 0 := by
        rw [blockSplitEquiv_inl_val]; decide
      have h1 :
          (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨0, (1 : Fin (d 0))⟩))).val = 1 := by
        rw [blockSplitEquiv_inl_val]; decide
      fin_cases i₁ <;> fin_cases j₁
      · simp [h0]
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h1]
    · simp only [solvableBlockLowerMatrix_inl_inr]
      have hsum_d : ∑ s : Fin 1, d s = 2 := by decide
      have hi_val : (blockSplitEquiv hm (Sum.inl i')).val = i'.val := blockSplitEquiv_inl_val hm i'
      have hv_val : (blockSplitEquiv hm (Sum.inr v)).val = 2 + v.val :=
        (blockSplitEquiv_inr_val hm v).trans (congrArg (· + v.val) hsum_d)
      dsimp [M, arbitrarySolvabilityIndexMatrix]; rw [hi_val, hv_val]
      have hi_lt : i'.val < 2 := i'.isLt
      have h1 : ¬ (2 + v.val < 2) := by omega
      have h2 : ¬ ((2 + v.val) + 1 = i'.val) := by omega
      simp [h1, h2]
    · simp only [solvableBlockLowerMatrix_inr_inl]
      have hsum_d : ∑ s : Fin 1, d s = 2 := by decide
      have hu_val : (blockSplitEquiv hm (Sum.inr u)).val = 2 + u.val :=
        (blockSplitEquiv_inr_val hm u).trans (congrArg (· + u.val) hsum_d)
      have hj_val : (blockSplitEquiv hm (Sum.inl j')).val = j'.val := blockSplitEquiv_inl_val hm j'
      dsimp [M, C, arbitrarySolvabilityIndexMatrix]; rw [hu_val, hj_val]
      have hj_lt : j'.val < 2 := j'.isLt
      have h2 : 2 + u.val ≠ 1 := by omega
      have h3 : (2 + u.val < k) ↔ (u.val + 2 < k) := by omega
      have h4 : (j'.val + 1 = 2 + u.val) ↔ (u.val = 0 ∧ j'.val = 1) := by omega
      simp [h2, h3, h4]
      omega
    · simp only [solvableBlockLowerMatrix_inr_inr]
      have hsum_d : ∑ s : Fin 1, d s = 2 := by decide
      have hu_val : (blockSplitEquiv hm (Sum.inr u)).val = 2 + u.val :=
        (blockSplitEquiv_inr_val hm u).trans (congrArg (· + u.val) hsum_d)
      have hv_val : (blockSplitEquiv hm (Sum.inr v)).val = 2 + v.val :=
        (blockSplitEquiv_inr_val hm v).trans (congrArg (· + v.val) hsum_d)
      dsimp [M, L, arbitrarySolvabilityIndexMatrix]; rw [hu_val, hv_val]
      have h2 : 2 + u.val ≠ 1 := by omega
      have h3 : (2 + u.val < k) ↔ (u.val + 2 < k) := by omega
      have h4 : ((2 + v.val) + 1 = 2 + u.val) ↔ (v.val + 1 = u.val) := by omega
      by_cases huk : u.val + 2 < k <;> simp [h2, h3, h4, huk]

/-- The algebra `OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K)` is not nilpotent. -/
theorem not_isNilpotent_arbitrarySolvabilityIndex (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (K : Type*) [Field K] :
    ¬ IsNilpotent K (OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K)) := by
  let M := arbitrarySolvabilityIndexMatrix n k hk3 hkn K
  rw [isNilpotent_iff_isAcyclic (stdBasis M) (isNaturalBasis_stdBasis M), Digraph.isAcyclic_iff]
  push Not
  refine ⟨⟨0, by omega⟩, Relation.TransGen.single ?_⟩
  rw [assocDigraph_adj, structureMatrix_stdBasis]
  dsimp [M, arbitrarySolvabilityIndexMatrix]
  simp

/-- The algebra `OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K)` has solvability index
`k + 1` (`A^{(k)} = 0` and `A^{(k-1)} ≠ 0`, L217–219). -/
theorem isSolvableOfIndex_arbitrarySolvabilityIndex (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (K : Type*) [Field K] (_hchar : ringChar K ≠ 2) :
    IsSolvableOfIndex K (OfMatrix (arbitrarySolvabilityIndexMatrix n k hk3 hkn K)) (k + 1) := by
  let M := arbitrarySolvabilityIndexMatrix n k hk3 hkn K
  let A := OfMatrix M
  let b := stdBasis M
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis M
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let w : A := b e0 + b e1
  have he0_sq : b e0 * b e0 = w := funext fun j ↦ by
    change (stdBasis M e0 * stdBasis M e0) j = (b e0 + b e1) j
    rw [stdBasis_mul_self, ofMatrix_add_apply, stdBasis_apply, stdBasis_apply]
    dsimp [M, arbitrarySolvabilityIndexMatrix, e0, e1]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp [hj_eq]
    · by_cases hj1 : j.val = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        simp [hj_eq]
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
        simp [show ¬ (j.val < 2) by omega, hne0, hne1]
  have he1_sq : b e1 * b e1 = -w := funext fun j ↦ by
    change (stdBasis M e1 * stdBasis M e1) j = (-((b e0 + b e1) : OfMatrix M)) j
    rw [stdBasis_mul_self, ofMatrix_neg_apply, ofMatrix_add_apply, stdBasis_apply, stdBasis_apply]
    dsimp [M, arbitrarySolvabilityIndexMatrix, e0, e1]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp [hj_eq]
    · by_cases hj1 : j.val = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        simp [hj_eq]
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
        simp [show ¬ (j.val < 2) by omega, hne0, hne1]
  have hei_sq : ∀ i : Fin n, 2 ≤ i.val → i.val < k →
      b i * b i = b ⟨i.val - 1, by omega⟩ := fun i hi2 hik ↦ funext fun j ↦ by
    change (stdBasis M i * stdBasis M i) j = stdBasis M ⟨i.val - 1, by omega⟩ j
    rw [stdBasis_mul_self, stdBasis_apply]
    dsimp [M, arbitrarySolvabilityIndexMatrix]
    simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hik, ↓reduceIte]
    by_cases hj : j = ⟨i.val - 1, by omega⟩
    · subst hj; simp [show i.val - 1 + 1 = i.val by omega]
    · have hval_ne : j.val + 1 ≠ i.val := fun h ↦ hj (Fin.ext (by dsimp; omega))
      simp [hj, hval_ne]
  have hei_zero : ∀ i : Fin n, k ≤ i.val → b i * b i = 0 := fun i hik ↦ funext fun j ↦ by
    change (stdBasis M i * stdBasis M i) j = (0 : A) j
    rw [stdBasis_mul_self]; dsimp [M, arbitrarySolvabilityIndexMatrix]
    rw [ofMatrix_zero_apply]
    simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show ¬ (i.val < k) by omega]
  have hw_sq : w * w = 0 := by
    dsimp [w]
    rw [add_mul, mul_add, mul_add, hb e0 e1 (by simp [e0, e1, Fin.ext_iff]),
      hb e1 e0 (by simp [e0, e1, Fin.ext_iff]), he0_sq, he1_sq]
    abel
  have hw_mul_e1 : w * b e1 = -w := by
    dsimp [w]
    rw [add_mul, hb e0 e1 (by simp [e0, e1, Fin.ext_iff]), zero_add, he1_sq]
  have hw_mul_high : ∀ j : Fin n, 2 ≤ j.val → w * b j = 0 := fun j hj2 ↦ by
    dsimp [w]
    rw [add_mul, hb e0 j (by simp [e0, Fin.ext_iff]; omega),
      hb e1 j (by simp [e1, Fin.ext_iff]; omega), add_zero]
  let genSet : ℕ → Set A := fun s ↦
    insert w ((fun j : Fin n ↦ b j) '' {j : Fin n | 1 ≤ j.val ∧ j.val ≤ k - 1 - s})
  have hder_eq : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 →
      derivedSeries K A s = Submodule.span K (genSet s) := by
    intro s hs1 hsk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    induction t with
    | zero =>
      rw [zero_add, derivedSeries_one, squareSubmodule_eq_span_mul_self b hb]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩; dsimp only
        by_cases hi0 : i.val = 0
        · rw [show i = e0 from Fin.ext hi0, he0_sq]
          exact Submodule.subset_span (Set.mem_insert _ _)
        · by_cases hi1 : i.val = 1
          · rw [show i = e1 from Fin.ext hi1, he1_sq]
            exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          · by_cases hik : i.val < k
            · rw [hei_sq i (by omega) hik]
              refine Submodule.subset_span (Set.mem_insert_of_mem _
                ⟨⟨i.val - 1, by omega⟩, ⟨?_, ?_⟩, rfl⟩)
              · dsimp only; omega
              · dsimp only; omega
            · rw [hei_zero i (by omega)]; exact Submodule.zero_mem _
      · rintro _ (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
        · rw [← he0_sq]; exact Submodule.subset_span ⟨e0, rfl⟩
        · dsimp only
          have hj1_lt_n : j.val + 1 < n := by omega
          have hj1_lt_k : j.val + 1 < k := by omega
          have hsq := hei_sq ⟨j.val + 1, hj1_lt_n⟩ (by dsimp; omega) hj1_lt_k
          have hpred : (⟨(⟨j.val + 1, hj1_lt_n⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j := by
            ext; simp
          rw [hpred] at hsq; rw [← hsq]
          exact Submodule.subset_span ⟨⟨j.val + 1, hj1_lt_n⟩, rfl⟩
    | succ t ih =>
      have hih := ih (by omega) (by omega)
      rw [derivedSeries_succ, hih]
      refine le_antisymm (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_) (Submodule.span_le.mpr ?_)
      · refine Submodule.span_induction
          (p := fun a _ ↦ a * y ∈ Submodule.span K (genSet (t + 1 + 1)))
          (?_) (by simp)
          (fun a₁ a₂ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
          (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
        intro a ha
        refine Submodule.span_induction
          (p := fun d' _ ↦ a * d' ∈ Submodule.span K (genSet (t + 1 + 1)))
          (?_) (by simp)
          (fun d₁ d₂ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c d' _ hd' ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hd') hy
        intro d' hd'
        rcases ha with rfl | ⟨i, ⟨hi1, hik⟩, rfl⟩ <;> rcases hd' with rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩
        · rw [hw_sq]; exact Submodule.zero_mem _
        · by_cases hj_eq1 : j.val = 1
          · rw [show j = e1 from Fin.ext hj_eq1, hw_mul_e1]
            exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          · rw [hw_mul_high j (by omega)]; exact Submodule.zero_mem _
        · by_cases hi_eq1 : i.val = 1
          · rw [show i = e1 from Fin.ext hi_eq1, hb.comm, hw_mul_e1]
            exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          · rw [hb.comm, hw_mul_high i (by omega)]; exact Submodule.zero_mem _
        · by_cases hij : i = j
          · subst hij
            by_cases hi_eq1 : i.val = 1
            · rw [show i = e1 from Fin.ext hi_eq1, he1_sq]
              exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            · have hi_lt_k : i.val < k := by omega
              rw [hei_sq i (by omega) hi_lt_k]
              refine Submodule.subset_span (Set.mem_insert_of_mem _
                ⟨⟨i.val - 1, by omega⟩, ⟨?_, ?_⟩, rfl⟩)
              · dsimp only; omega
              · dsimp only; omega
          · rw [hb i j hij]; exact Submodule.zero_mem _
      · rintro _ (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
        · have he1_le : (1 : ℕ) ≤ k - 1 - (t + 1) := by omega
          have he1_mem : b e1 ∈ Submodule.span K (genSet (t + 1)) :=
            Submodule.subset_span (Set.mem_insert_of_mem _ ⟨e1, ⟨by simp [e1], he1_le⟩, rfl⟩)
          have hneg_w : -(b e1 * b e1) ∈ mulSubmodule K (Submodule.span K (genSet (t + 1)))
              (Submodule.span K (genSet (t + 1))) :=
            Submodule.neg_mem _ (mul_mem_mulSubmodule he1_mem he1_mem)
          rwa [he1_sq, neg_neg] at hneg_w
        · dsimp only
          have hj1_lt_n : j.val + 1 < n := by omega
          have hj1_lt_k : j.val + 1 < k := by omega
          have hj1_le : j.val + 1 ≤ k - 1 - (t + 1) := by omega
          have hj1_mem : b ⟨j.val + 1, hj1_lt_n⟩ ∈ Submodule.span K (genSet (t + 1)) :=
            Submodule.subset_span (Set.mem_insert_of_mem _
              ⟨⟨j.val + 1, hj1_lt_n⟩, ⟨by dsimp; omega, hj1_le⟩, rfl⟩)
          have hsq := hei_sq ⟨j.val + 1, hj1_lt_n⟩ (by dsimp; omega) hj1_lt_k
          have hpred : (⟨(⟨j.val + 1, hj1_lt_n⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j := by
            ext; simp
          rw [hpred] at hsq; rw [← hsq]
          exact mul_mem_mulSubmodule hj1_mem hj1_mem
  have hkm1 : derivedSeries K A (k - 1) = Submodule.span K {w} := by
    rw [hder_eq (k - 1) (by omega) le_rfl]
    congr 1; ext x
    simp only [genSet, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
    rcases h with rfl | ⟨j, ⟨hj1, hjk⟩, _⟩
    · rfl
    · omega
  refine ⟨by omega, ?_, fun _ hbot ↦ ?_⟩
  · change derivedSeries K A k = ⊥
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, derivedSeries_succ, hkm1, ← le_bot_iff, mulSubmodule_le_iff]
    intro x hx y hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, hw_sq, smul_zero, smul_zero, Submodule.mem_bot]
  · rw [show k + 1 - 2 = k - 1 by omega, hkm1, Submodule.span_singleton_eq_bot] at hbot
    have h0 := congrFun hbot e0
    dsimp [w] at h0
    rw [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply, stdBasis_apply] at h0
    simp [e0, e1] at h0

end DropNilpotentAndArbitraryIndex

end Papers.arxiv_2502_05619
end
