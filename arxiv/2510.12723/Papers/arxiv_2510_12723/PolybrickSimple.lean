module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_12723.BrickTabloids
public import Papers.arxiv_2510_12723.PlethysticBases
public import Papers.arxiv_2510_12723.EInP
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Simple Polybrick Tabloids and Transition Matrices Between `H`, `E`, and `P`

Formalizes Section 6.2 (`psymTM_draft7.tex`, lines 1620–2358) of `arXiv:2510.12723v1` inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- **Theorem (`thm:HE`, lines 1985–1994)**: transition coefficients between `H` and `E` via
  `SimplePolybrick σ τ` (`evalType_HGen_eq_sum_simplePolybrick_EGen`, `basisE_repr_H`,
  `evalType_EGen_eq_sum_simplePolybrick_HGen`, `basisH_repr_E`).
- **Theorem (`thm:P-HE`, lines 2132–2141)**: transition coefficients from `P` to `H` and `E`
  weighted by `SimplePolybrick.lastProd` (`evalType_PGen_eq_sum_simplePolybrick_HGen`,
  `basisH_repr_P`, `evalType_PGen_eq_sum_simplePolybrick_EGen`, `basisE_repr_P`).
- Reusable multinomial and centralizer-weight helpers (`pmapPartitionBlocks`, `multisetBlockZ`,
  `card_assign_fiber_mul_prod_multisetBlockZ`, `prod_inv_multisetBlockZ_eq`) connecting labeled row
  assignments to `zTensor τ`.
- **Theorem (`thm:H-P,E-P`, lines 2234–2257)**: transition coefficients from `H` and `E` to `P`
  via `OrderedSimplePolybrick σ τ` and `zTensor τ`
  (`evalType_HGen_eq_sum_orderedSimplePolybrick_PGen`, `basisP_repr_H`,
  `evalType_EGen_eq_sum_orderedSimplePolybrick_PGen`, `basisP_repr_E`).

## Formalization notes

None in Section 6.2. -/

public section

namespace Papers.arxiv_2510_12723

open Finset
open scoped Nat

/-! ### 1. Simple Polybrick Tabloid Theorems (`thm:HE` and `thm:P-HE`) -/

private theorem psort_concatRowComps_ofComposition {n : ℕ} (σ : PolyType n)
    (f : (i : Fin σ.toPolyComp.blocks.length) → Composition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    psort (concatRowComps σ fun i ↦ PolyComp.ofComposition (f i)) =
      psort (simpleRowPolyComp σ f) := by
  rw [psort_eq_iff_perm, ← Multiset.coe_eq_coe, concatRowComps_blocks_coe,
    simpleRowPolyComp_blocks_coe]

/-- Bijection identifying `SimplePolybrick σ τ` with row compositions whose `concatRowComps`
sorts to `τ`. -/
def simplePolybrickCompEquiv {n : ℕ} (σ τ : PolyType n) :
    SimplePolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          Composition (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ PolyComp.ofComposition (f i)) = τ } :=
  (SimplePolybrick.rowCompEquiv σ τ).trans
    (Equiv.subtypeEquivRight fun f ↦ by rw [psort_concatRowComps_ofComposition])

@[simp]
theorem simplePolybrickCompEquiv_val {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    (simplePolybrickCompEquiv σ τ T).1 = T.rowTilings := by
  exact SimplePolybrick.rowCompEquiv_apply_val T

private theorem evalBlock_PGen_eq_sum_comp_lastSize_HGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ α : Composition (b.deg : ℕ),
      ((-1 : R) ^ (α.length - 1) * ((PolyComp.ofComposition α).lastSize : R)) •
        evalComp (HGen R) ((PolyComp.ofComposition α).adams b.mult) := by
  rw [evalBlock_PGen_eq_sum_squarefree_lastSize_HGen R b,
    ← Fintype.sum_equiv (PolyComp.squarefreeEquiv (b.deg : ℕ)) _ _ fun α ↦ by
      rw [sqfEquiv_val, PolyComp.ofComposition_length]]

private theorem evalBlock_PGen_eq_sum_comp_lastSize_EGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ α : Composition (b.deg : ℕ),
      ((-1 : R) ^ α.length * ((PolyComp.ofComposition α).lastSize : R)) •
        evalComp (EGen R) ((PolyComp.ofComposition α).adams b.mult) := by
  rw [evalBlock_PGen_eq_sum_squarefree_lastSize_EGen R b,
    ← Fintype.sum_equiv (PolyComp.squarefreeEquiv (b.deg : ℕ)) _ _ fun α ↦ by
      rw [sqfEquiv_val, PolyComp.ofComposition_length]]

/-- **Theorem (`thm:HE` (1), sum expansion)**: over any commutative ring `R`,
`H_σ = ∑_{τ ∈ Typ(n)} ((-1)^{ℓ(τ)} |pt^{simp}(σ, τ)|) • E_τ`. -/
theorem evalType_HGen_eq_sum_simplePolybrick_EGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (HGen R) σ = ∑ τ : PolyType n,
      ((-1 : R) ^ τ.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ) : R)) •
        evalType (EGen R) τ := by
  rw [evalType_prod_sum_adams (HGen R) (EGen R)
    (fun _ (α : Composition _) ↦ (-1 : R) ^ α.length)
    (fun _ α ↦ PolyComp.ofComposition α) (evalBlock_HGen_eq_sum_composition_EGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EGen R) τ) ?_
  rw [← Fintype.sum_equiv (simplePolybrickCompEquiv σ τ) _ _ fun _ ↦ rfl]
  have hterm : ∀ T : SimplePolybrick σ τ,
      (∏ i : Fin σ.toPolyComp.blocks.length,
        (-1 : R) ^ ((simplePolybrickCompEquiv σ τ T).1 i).length) =
        (-1 : R) ^ τ.toPolyComp.length := fun T ↦ by
    rw [simplePolybrickCompEquiv_val, Finset.prod_pow_eq_pow_sum, T.sum_row_length_eq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Theorem (`thm:HE` (1))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E_τ` in `H_σ` is `(-1)^{ℓ(τ)} |pt^{simp}(σ, τ)|`. -/
theorem basisE_repr_H (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisE R n).repr (basisH R n σ) τ =
      (-1 : R) ^ τ.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ) : R) := by
  refine basis_repr_eq_of_eq_sum (basisE R n) (basisH R n σ)
    (fun τ' ↦ (-1 : R) ^ τ'.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ') : R)) ?_ τ
  rw [basisH_apply, evalType_HGen_eq_sum_simplePolybrick_EGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisE_apply]

/-- **Theorem (`thm:HE` (2), sum expansion)**: over any commutative ring `R`,
`E_σ = ∑_{τ ∈ Typ(n)} ((-1)^{ℓ(τ)} |pt^{simp}(σ, τ)|) • H_τ`. -/
theorem evalType_EGen_eq_sum_simplePolybrick_HGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (EGen R) σ = ∑ τ : PolyType n,
      ((-1 : R) ^ τ.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ) : R)) •
        evalType (HGen R) τ := by
  rw [evalType_prod_sum_adams (EGen R) (HGen R)
    (fun _ (α : Composition _) ↦ (-1 : R) ^ α.length)
    (fun _ α ↦ PolyComp.ofComposition α) (evalBlock_EGen_eq_sum_composition_HGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (HGen R) τ) ?_
  rw [← Fintype.sum_equiv (simplePolybrickCompEquiv σ τ) _ _ fun _ ↦ rfl]
  have hterm : ∀ T : SimplePolybrick σ τ,
      (∏ i : Fin σ.toPolyComp.blocks.length,
        (-1 : R) ^ ((simplePolybrickCompEquiv σ τ T).1 i).length) =
        (-1 : R) ^ τ.toPolyComp.length := fun T ↦ by
    rw [simplePolybrickCompEquiv_val, Finset.prod_pow_eq_pow_sum, T.sum_row_length_eq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Theorem (`thm:HE` (2))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`H_τ` in `E_σ` is `(-1)^{ℓ(τ)} |pt^{simp}(σ, τ)|`. -/
theorem basisH_repr_E (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisH R n).repr (basisE R n σ) τ =
      (-1 : R) ^ τ.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ) : R) := by
  refine basis_repr_eq_of_eq_sum (basisH R n) (basisE R n σ)
    (fun τ' ↦ (-1 : R) ^ τ'.toPolyComp.length * (Fintype.card (SimplePolybrick σ τ') : R)) ?_ τ
  rw [basisE_apply, evalType_EGen_eq_sum_simplePolybrick_HGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisH_apply]

/-- **Theorem (`thm:P-HE` (1), sum expansion)**: over any commutative ring `R`,
`P_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt^{simp}(σ, τ)} (-1)^{ℓ(τ) - ℓ(σ)} L(T)) • H_τ`. -/
theorem evalType_PGen_eq_sum_simplePolybrick_HGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (PGen R) σ = ∑ τ : PolyType n,
      (∑ T : SimplePolybrick σ τ,
        (-1 : R) ^ (τ.toPolyComp.length - σ.toPolyComp.length) * (T.lastProd : R)) •
        evalType (HGen R) τ := by
  rw [evalType_prod_sum_adams (PGen R) (HGen R)
    (fun _ (α : Composition _) ↦
      (-1 : R) ^ (α.length - 1) * ((PolyComp.ofComposition α).lastSize : R))
    (fun _ α ↦ PolyComp.ofComposition α) (evalBlock_PGen_eq_sum_comp_lastSize_HGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (HGen R) τ) ?_
  rw [← Fintype.sum_equiv (simplePolybrickCompEquiv σ τ) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [simplePolybrickCompEquiv_val, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    T.sum_row_length_sub_one, T.lastProd_eq_prod_lastSize, Nat.cast_prod]

/-- **Theorem (`thm:P-HE` (1))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`H_τ` in `P_σ` is `∑_{T ∈ pt^{simp}(σ, τ)} (-1)^{ℓ(τ) - ℓ(σ)} L(T)`. -/
theorem basisH_repr_P (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisH R n).repr (basisP R n σ) τ =
      ∑ T : SimplePolybrick σ τ,
        (-1 : R) ^ (τ.toPolyComp.length - σ.toPolyComp.length) * (T.lastProd : R) := by
  refine basis_repr_eq_of_eq_sum (basisH R n) (basisP R n σ)
    (fun τ' ↦ ∑ T : SimplePolybrick σ τ',
      (-1 : R) ^ (τ'.toPolyComp.length - σ.toPolyComp.length) * (T.lastProd : R)) ?_ τ
  rw [basisP_apply, evalType_PGen_eq_sum_simplePolybrick_HGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisH_apply]

/-- **Theorem (`thm:P-HE` (2), sum expansion)**: over any commutative ring `R`,
`P_σ = ∑_{τ ∈ Typ(n)} (∑_{T ∈ pt^{simp}(σ, τ)} (-1)^{ℓ(τ)} L(T)) • E_τ`. -/
theorem evalType_PGen_eq_sum_simplePolybrick_EGen (R : Type*) [CommRing R] {n : ℕ}
    (σ : PolyType n) :
    evalType (PGen R) σ = ∑ τ : PolyType n,
      (∑ T : SimplePolybrick σ τ, (-1 : R) ^ τ.toPolyComp.length * (T.lastProd : R)) •
        evalType (EGen R) τ := by
  rw [evalType_prod_sum_adams (PGen R) (EGen R)
    (fun _ (α : Composition _) ↦
      (-1 : R) ^ α.length * ((PolyComp.ofComposition α).lastSize : R))
    (fun _ α ↦ PolyComp.ofComposition α) (evalBlock_PGen_eq_sum_comp_lastSize_EGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (EGen R) τ) ?_
  rw [← Fintype.sum_equiv (simplePolybrickCompEquiv σ τ) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [simplePolybrickCompEquiv_val, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    T.sum_row_length_eq, T.lastProd_eq_prod_lastSize, Nat.cast_prod]

/-- **Theorem (`thm:P-HE` (2))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient of
`E_τ` in `P_σ` is `∑_{T ∈ pt^{simp}(σ, τ)} (-1)^{ℓ(τ)} L(T)`. -/
theorem basisE_repr_P (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisE R n).repr (basisP R n σ) τ =
      ∑ T : SimplePolybrick σ τ, (-1 : R) ^ τ.toPolyComp.length * (T.lastProd : R) := by
  refine basis_repr_eq_of_eq_sum (basisE R n) (basisP R n σ)
    (fun τ' ↦ ∑ T : SimplePolybrick σ τ',
      (-1 : R) ^ τ'.toPolyComp.length * (T.lastProd : R)) ?_ τ
  rw [basisP_apply, evalType_PGen_eq_sum_simplePolybrick_EGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisE_apply]

/-! ### 2. Multinomial Assignment Counting and `multisetBlockZ` -/

private def finPredOfNeZero {k : ℕ} (i : Fin (k + 1)) (hi : i ≠ 0) : Fin k :=
  ⟨i.1 - 1, by have := Fin.pos_iff_ne_zero.mpr hi; omega⟩

private theorem finPredOfNeZero_eq_iff {k : ℕ} {i : Fin (k + 1)} (hi : i ≠ 0) {j : Fin k} :
    finPredOfNeZero i hi = j ↔ i = j.succ := by
  simp only [finPredOfNeZero, Fin.ext_iff, Fin.val_succ]
  have := Fin.pos_iff_ne_zero.mpr hi
  omega

private theorem succ_finPredOfNeZero {k : ℕ} (i : Fin (k + 1)) (hi : i ≠ 0) :
    (finPredOfNeZero i hi).succ = i :=
  ((finPredOfNeZero_eq_iff hi).mp rfl).symm

private theorem sigma_compl_fn_ext {γ : Type*} [DecidableEq γ] [Fintype γ] {k : ℕ}
    (c : Fin (k + 1) → ℕ)
    {W₁ W₂ : Finset.univ.powersetCard (c 0)}
    {f₁ : { x : γ // x ∉ W₁.1 } → Fin k}
    {hf₁ : ∀ j : Fin k, (Finset.univ.filter (f₁ · = j)).card = c j.succ}
    {f₂ : { x : γ // x ∉ W₂.1 } → Fin k}
    {hf₂ : ∀ j : Fin k, (Finset.univ.filter (f₂ · = j)).card = c j.succ}
    (hW : W₁.1 = W₂.1)
    (hf : ∀ (x : γ) (hx₁ : x ∉ W₁.1) (hx₂ : x ∉ W₂.1), f₁ ⟨x, hx₁⟩ = f₂ ⟨x, hx₂⟩) :
    (⟨W₁, ⟨f₁, hf₁⟩⟩ :
      Σ W : Finset.univ.powersetCard (c 0),
        { f : { x : γ // x ∉ W.1 } → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (f · = j)).card = c j.succ }) =
      ⟨W₂, ⟨f₂, hf₂⟩⟩ := by
  rcases W₁ with ⟨V₁, hV₁⟩
  rcases W₂ with ⟨V₂, hV₂⟩
  dsimp only at hW
  subst hW
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨x, hx⟩ ↦ hf x hx hx)))

private def finSuccStepEquiv {γ : Type*} [DecidableEq γ] [Fintype γ] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    { f : γ → Fin (k + 1) // ∀ i, (Finset.univ.filter (f · = i)).card = c i } ≃
      Σ V : Finset.univ.powersetCard (c 0),
        { g : { x : γ // x ∉ V.1 } → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (g · = j)).card = c j.succ } where
  toFun f :=
    let V : Finset γ := Finset.univ.filter (f.1 · = 0)
    have hV : V ∈ Finset.univ.powersetCard (c 0) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2 0⟩
    ⟨⟨V, hV⟩, ⟨fun x ↦ finPredOfNeZero (f.1 x.1) (by simpa [V] using x.2), fun j ↦ by
      rw [← f.2 j.succ]
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, finPredOfNeZero_eq_iff] at hx ⊢
        exact hx
      · have hy' : f.1 y = j.succ := (Finset.mem_filter.mp hy).2
        have hyn : y ∉ V := by simp [V, hy', Fin.succ_ne_zero]
        refine ⟨⟨y, hyn⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finPredOfNeZero_eq_iff]
        exact hy'⟩⟩
  invFun p :=
    ⟨fun x ↦ if hx : x ∈ p.1.1 then 0 else (p.2.1 ⟨x, hx⟩).succ, fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hf : Finset.univ.filter
            (fun x : γ ↦ (if hx : x ∈ p.1.1 then 0 else (p.2.1 ⟨x, hx⟩).succ) = 0) = p.1.1 := by
          ext x
          by_cases hx : x ∈ p.1.1 <;> simp [hx, Fin.succ_ne_zero]
        rw [hf, (Finset.mem_powersetCard.mp p.1.2).2]
      · rw [← p.2.2 j]
        refine Finset.card_bij (fun x hx ↦ ⟨x, fun hmem ↦ ?_⟩)
          (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
        · have h0 := (Finset.mem_filter.mp hx).2
          dsimp only at h0
          simp only [hmem, ↓reduceDIte] at h0
          exact Fin.succ_ne_zero j h0.symm
        · have h0 := (Finset.mem_filter.mp hx).2
          dsimp only at h0
          have hnm : x ∉ p.1.1 := fun hmem ↦ by
            simp only [hmem, ↓reduceDIte] at h0
            exact Fin.succ_ne_zero j h0.symm
          simp only [hnm, ↓reduceDIte] at h0
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_inj.mp h0⟩
        · have hy' : p.2.1 y = j := (Finset.mem_filter.mp hy).2
          exact ⟨y.1, by simp [y.2, hy'], Subtype.ext rfl⟩⟩
  left_inv f := Subtype.ext <| funext fun x ↦ by
    dsimp only
    by_cases hx : f.1 x = 0
    · simp [hx]
    · simp [hx, succ_finPredOfNeZero]
  right_inv p := by
    rcases p with ⟨⟨V, hV⟩, ⟨g, hg⟩⟩
    dsimp only
    have hV_eq : Finset.univ.filter
        (fun x : γ ↦ (if hx : x ∈ V then (0 : Fin (k + 1)) else (g ⟨x, hx⟩).succ) = 0) = V := by
      ext x; by_cases hx : x ∈ V <;> simp [hx, Fin.succ_ne_zero]
    apply sigma_compl_fn_ext c
    · exact hV_eq
    · intro x _ hx₂
      apply Fin.ext
      simp [finPredOfNeZero, hx₂]

private theorem card_fiber_sized_maps :
    ∀ (k : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ] (c : Fin k → ℕ),
      (∑ i : Fin k, c i) = Fintype.card γ →
      Fintype.card { f : γ → Fin k // ∀ i, (Finset.univ.filter (f · = i)).card = c i } *
        (∏ i : Fin k, (c i)!) = (Fintype.card γ)!
  | 0, γ, _, _, c, hc => by
    have hcard : Fintype.card γ = 0 := by simpa using hc.symm
    have hempty : IsEmpty γ := Fintype.card_eq_zero_iff.mp hcard
    have huniq : Unique { f : γ → Fin 0 // ∀ i, (Finset.univ.filter (f · = i)).card = c i } :=
      { default := ⟨isEmptyElim, fun i ↦ Fin.elim0 i⟩
        uniq := fun f ↦ Subtype.ext (funext fun x ↦ isEmptyElim x) }
    rw [Fintype.card_unique, hcard]
    simp
  | k + 1, γ, _, _, c, hc => by
    rw [Fin.sum_univ_succ] at hc
    have hc0 : c 0 ≤ Fintype.card γ := Nat.le.intro hc
    have hcs : (∑ j : Fin k, c j.succ) = Fintype.card γ - c 0 := by omega
    rw [Fintype.card_congr (finSuccStepEquiv c), Fintype.card_sigma, Fin.prod_univ_succ,
      ← mul_assoc, mul_right_comm _ (c 0)!, Finset.sum_mul]
    have hconst : ∀ V : Finset.univ.powersetCard (c 0),
        Fintype.card { g : { x : γ // x ∉ V.1 } → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (g · = j)).card = c j.succ } *
          (∏ j : Fin k, (c j.succ)!) = (Fintype.card γ - c 0)! := fun V ↦ by
      have hVcard : V.1.card = c 0 := (Finset.mem_powersetCard.mp V.2).2
      have hsub : Fintype.card { x : γ // x ∉ V.1 } = Fintype.card γ - c 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hVcard]
      rw [← hsub]
      exact card_fiber_sized_maps k (fun j ↦ c j.succ) (hcs.trans hsub.symm)
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, mul_right_comm _ (Fintype.card γ - c 0)! (c 0)!,
      Nat.choose_mul_factorial_mul_factorial hc0]

private theorem univ_val_map_getElem {α : Type*} (L : List α) :
    (Finset.univ.val.map fun l : Fin L.length ↦ L[l]) = (L : Multiset α) := by
  have huniv : (Finset.univ.val : Multiset (Fin L.length)) = ↑(List.finRange L.length) := by
    ext i; simp [Fin.univ_def]
  rw [huniv, Multiset.map_coe]
  exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)

private theorem card_subtype_getElem_eq_count {α : Type*} [DecidableEq α] (L : List α) (b : α) :
    Fintype.card { l : Fin L.length // L[l] = b } = L.count b := by
  rw [Fintype.card_subtype]
  have hcnt : ((Finset.univ.val.map fun l : Fin L.length ↦ L[l]).count b) =
      (Finset.univ.filter (fun l : Fin L.length ↦ L[l] = b)).card := by
    rw [Multiset.count_map]
    change (Finset.univ.filter (fun l : Fin L.length ↦ b = L[l])).card = _
    congr 1; ext l; simp [eq_comm]
  rw [← hcnt, univ_val_map_getElem, Multiset.coe_count]

private theorem count_filter_map_getElem {α : Type*} [DecidableEq α] {k : ℕ} (L : List α)
    (a : Fin L.length → Fin k) (i : Fin k) (b : α) :
    (((Finset.univ.filter (a · = i)).val.map fun l : Fin L.length ↦ L[l]).count b) =
      (Finset.univ.filter (fun x : { l : Fin L.length // L[l] = b } ↦ a x.1 = i)).card := by
  rw [Multiset.count_map]
  change ((Finset.univ.filter (a · = i)).filter (fun l : Fin L.length ↦ b = L[l])).card = _
  refine Finset.card_bij (fun l hl ↦ ⟨l, (Finset.mem_filter.mp hl).2.symm⟩)
    (fun l hl ↦ by simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2])
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x hx ↦ ⟨x.1, by simp [x.2.symm, (Finset.mem_filter.mp hx).2], Subtype.ext rfl⟩)

private def assignCurryEquiv {k : ℕ} (L : List PolyBlock) (M : Fin k → Multiset PolyBlock)
    (hM : (∑ i : Fin k, M i) = (L : Multiset PolyBlock)) :
    { a : Fin L.length → Fin k //
        ∀ i : Fin k, (Finset.univ.filter (a · = i)).val.map (fun l ↦ L[l]) = M i } ≃
      ∀ b : L.toFinset,
        { g : { l : Fin L.length // L[l] = b.1 } → Fin k //
          ∀ i : Fin k, (Finset.univ.filter (g · = i)).card = (M i).count b.1 } where
  toFun a b :=
    ⟨fun x ↦ a.1 x.1, fun i ↦ by
      rw [← count_filter_map_getElem L a.1 i b.1, a.2 i]⟩
  invFun g :=
    ⟨fun l ↦ (g ⟨L[l], List.mem_toFinset.mpr (List.getElem_mem l.isLt)⟩).1 ⟨l, rfl⟩, fun i ↦ by
      refine Multiset.ext.mpr fun b ↦ ?_
      rw [count_filter_map_getElem]
      by_cases hb : b ∈ L.toFinset
      · rw [← (g ⟨b, hb⟩).2 i]
        congr 1
        ext ⟨l, hl⟩
        subst hl
        simp
      · have hnot : b ∉ L := fun h ↦ hb (List.mem_toFinset.mpr h)
        have hcnt0 : (M i).count b = 0 := by
          have hsum0 : (∑ j : Fin k, (M j).count b) = 0 := by
            rw [← Multiset.count_sum', hM, Multiset.coe_count, List.count_eq_zero_of_not_mem hnot]
          exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
        rw [hcnt0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        exact False.elim (hnot (x.2 ▸ List.getElem_mem x.1.isLt))⟩
  left_inv _ := Subtype.ext rfl
  right_inv g := funext fun ⟨b, hb⟩ ↦ Subtype.ext <| funext fun ⟨l, hl⟩ ↦ by
    dsimp only at hl ⊢
    subst hl
    rfl

private theorem card_assign_fiber_mul_prod_factorial {k : ℕ} (L : List PolyBlock)
    (M : Fin k → Multiset PolyBlock) (hM : (∑ i : Fin k, M i) = (L : Multiset PolyBlock)) :
    Fintype.card { a : Fin L.length → Fin k //
        ∀ i : Fin k, (Finset.univ.filter (a · = i)).val.map (fun l ↦ L[l]) = M i } *
      (∏ i : Fin k, ∏ b ∈ L.toFinset, ((M i).count b)!) =
      ∏ b ∈ L.toFinset, (L.count b)! := by
  rw [Fintype.card_congr (assignCurryEquiv L M hM), Fintype.card_pi, Finset.prod_comm,
    ← Finset.prod_coe_sort L.toFinset (fun b ↦ ∏ i : Fin k, ((M i).count b)!),
    ← Finset.prod_mul_distrib,
    ← Finset.prod_coe_sort L.toFinset (fun b ↦ (L.count b)!)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [← card_subtype_getElem_eq_count L b.1]
  refine card_fiber_sized_maps k (fun i ↦ (M i).count b.1) ?_
  rw [card_subtype_getElem_eq_count, ← Multiset.count_sum', hM, Multiset.coe_count]

/-- Centralizer-style product `∏_{b ∈ M} b.deg^{m_b(M)} · m_b(M)!` of a `PolyBlock` multiset. -/
def multisetBlockZ (M : Multiset PolyBlock) : ℕ :=
  ∏ b ∈ M.toFinset, (b.deg : ℕ) ^ M.count b * (M.count b)!

/-- Defining equation for `multisetBlockZ`. -/
theorem multisetBlockZ_def (M : Multiset PolyBlock) :
    multisetBlockZ M = ∏ b ∈ M.toFinset, (b.deg : ℕ) ^ M.count b * (M.count b)! := by rfl

/-- `multisetBlockZ M` is strictly positive. -/
@[simp]
theorem multisetBlockZ_pos (M : Multiset PolyBlock) : 0 < multisetBlockZ M := by
  rw [multisetBlockZ_def]
  exact Finset.prod_pos fun b _ ↦ Nat.mul_pos (pow_pos b.deg.pos _) (Nat.factorial_pos _)

theorem multisetBlockZ_eq_prod_of_subset {M : Multiset PolyBlock} {S : Finset PolyBlock}
    (hS : M.toFinset ⊆ S) :
    multisetBlockZ M = ∏ b ∈ S, (b.deg : ℕ) ^ M.count b * (M.count b)! := by
  rw [multisetBlockZ_def]
  refine Finset.prod_subset hS fun b _ hb ↦ ?_
  have hc0 : M.count b = 0 := Multiset.count_eq_zero.mpr fun h ↦ hb (Multiset.mem_toFinset.mpr h)
  simp [hc0]

@[simp]
theorem multisetBlockZ_zero : multisetBlockZ 0 = 1 := by
  rw [multisetBlockZ_def]; simp

theorem multisetBlockZ_add_of_disjoint {M₁ M₂ : Multiset PolyBlock}
    (hdisj : Disjoint M₁.toFinset M₂.toFinset) :
    multisetBlockZ (M₁ + M₂) = multisetBlockZ M₁ * multisetBlockZ M₂ := by
  rw [multisetBlockZ_def, multisetBlockZ_def, multisetBlockZ_def, Multiset.toFinset_add,
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hc2 : M₂.count b = 0 := Multiset.count_eq_zero.mpr fun hm ↦
      Finset.disjoint_left.mp hdisj hb (Multiset.mem_toFinset.mpr hm)
    simp [hc2]
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hc1 : M₁.count b = 0 := Multiset.count_eq_zero.mpr fun hm ↦
      Finset.disjoint_right.mp hdisj hb (Multiset.mem_toFinset.mpr hm)
    simp [hc1]

/-- Lift a partition `μ` to a multiset of `PolyBlock`s of multiplicity `r`. -/
def pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) : Multiset PolyBlock :=
  μ.parts.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) fun _ hx ↦ μ.parts_pos hx

/-- Defining equation for `pmapPartitionBlocks`. -/
theorem pmapPartitionBlocks_def {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    pmapPartitionBlocks μ r =
      μ.parts.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) fun _ hx ↦ μ.parts_pos hx := by rfl

@[simp]
theorem card_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    (pmapPartitionBlocks μ r).card = μ.parts.card := by
  rw [pmapPartitionBlocks_def, Multiset.card_pmap]

theorem mem_pmapPartitionBlocks_mult {d : ℕ} {μ : Nat.Partition d} {r : ℕ+} {b : PolyBlock}
    (hb : b ∈ pmapPartitionBlocks μ r) : b.mult = r := by
  rw [pmapPartitionBlocks_def, Multiset.mem_pmap] at hb
  rcases hb with ⟨_, _, rfl⟩
  rfl

theorem count_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) (b : PolyBlock) :
    (pmapPartitionBlocks μ r).count b =
      if b.mult = r then μ.parts.count (b.deg : ℕ) else 0 := by
  rw [pmapPartitionBlocks_def]
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      (s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs).count b =
        if b.mult = r then s.count (b.deg : ℕ) else 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.pmap_cons, Multiset.count_cons, ih]
      by_cases hbr : b.mult = r
      · simp only [hbr, ↓reduceIte, Multiset.count_cons]
        congr 1
        by_cases ha : a = (b.deg : ℕ)
        · have hb_eq : b = ⟨⟨a, hs a (Multiset.mem_cons_self a s)⟩, r⟩ :=
            PolyBlock.ext (PNat.eq ha.symm) hbr
          simp [hb_eq]
        · have hb_ne : b ≠ ⟨⟨a, hs a (Multiset.mem_cons_self a s)⟩, r⟩ :=
            fun h ↦ ha (congrArg (fun x : PolyBlock ↦ (x.deg : ℕ)) h).symm
          simp only [hb_ne, Ne.symm ha, ↓reduceIte]
      · have hb_ne : b ≠ ⟨⟨a, hs a (Multiset.mem_cons_self a s)⟩, r⟩ :=
          fun h ↦ hbr (congrArg PolyBlock.mult h)
        simp only [hbr, hb_ne, ↓reduceIte, add_zero]
  exact haux μ.parts _

@[simp]
theorem multisetBlockZ_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    multisetBlockZ (pmapPartitionBlocks μ r) = TauCeti.zPart μ := by
  let emb : { x : ℕ // x ∈ μ.parts.toFinset } ↪ PolyBlock :=
    ⟨fun x ↦ ⟨⟨x.1, μ.parts_pos (Multiset.mem_toFinset.mp x.2)⟩, r⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun b : PolyBlock ↦ (b.deg : ℕ)) h)⟩
  have hsub : (pmapPartitionBlocks μ r).toFinset ⊆ Finset.univ.map emb := by
    intro b hb
    rw [Multiset.mem_toFinset, pmapPartitionBlocks_def, Multiset.mem_pmap] at hb
    rcases hb with ⟨x, hx, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨x, Multiset.mem_toFinset.mpr hx⟩, Finset.mem_univ _, rfl⟩
  rw [multisetBlockZ_eq_prod_of_subset hsub, Finset.prod_map, TauCeti.zPart_def,
    ← Finset.prod_coe_sort μ.parts.toFinset]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hemb_mult : (emb x).mult = r := rfl
  have hemb_deg : ((emb x).deg : ℕ) = x.1 := rfl
  rw [count_pmapPartitionBlocks, hemb_mult, hemb_deg]
  simp

theorem multisetBlockZ_pmapPartitionBlocks_add {d₁ d₂ : ℕ} (μ : Nat.Partition d₁)
    (ν : Nat.Partition d₂) (r : ℕ+) :
    multisetBlockZ (pmapPartitionBlocks μ r + pmapPartitionBlocks ν (2 * r)) =
      TauCeti.zPart μ * TauCeti.zPart ν := by
  have hr_ne : r ≠ 2 * r := fun h ↦ by
    have hv := congrArg PNat.val h
    have hp := r.pos
    simp only [PNat.mul_coe, PNat.val_ofNat] at hv
    omega
  have hdisj : Disjoint (pmapPartitionBlocks μ r).toFinset
      (pmapPartitionBlocks ν (2 * r)).toFinset := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [Multiset.mem_toFinset] at hb1 hb2
    exact hr_ne ((mem_pmapPartitionBlocks_mult hb1).symm.trans (mem_pmapPartitionBlocks_mult hb2))
  rw [multisetBlockZ_add_of_disjoint hdisj, multisetBlockZ_pmapPartitionBlocks,
    multisetBlockZ_pmapPartitionBlocks]

private theorem pmapPartitionBlocks_layerPartition {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    pmapPartitionBlocks (τ.layerPartition r) r =
      ((τ.toPolyComp.blocks.filter (·.mult == r)) : Multiset PolyBlock) := by
  have hparts := τ.layerPartition_parts r
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      s = (τ.toPolyComp.layerList r : Multiset ℕ) →
      s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs =
        ((τ.toPolyComp.blocks.filter (·.mult == r)) : Multiset PolyBlock) := by
    rintro _ hs rfl
    refine (Multiset.coe_pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) _
      (fun x hx ↦ hs x (Multiset.mem_coe.mpr hx))).trans ?_
    refine congrArg Multiset.ofList (List.ext_getElem
      (by rw [List.length_pmap, PolyComp.layerList_def, List.length_map]) fun i hi1 hi2 ↦ ?_)
    have hi_ll : i < (τ.toPolyComp.layerList r).length := by rwa [List.length_pmap] at hi1
    simp only [List.getElem_pmap]
    have hdeg : (τ.toPolyComp.layerList r)[i]'hi_ll =
        (((τ.toPolyComp.blocks.filter (·.mult == r))[i]'hi2).deg : ℕ) := by
      simp [PolyComp.layerList_def]
    have hm : ((τ.toPolyComp.blocks.filter (·.mult == r))[i]'hi2).mult = r :=
      beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi2)).2
    exact PolyBlock.ext (PNat.eq hdeg) hm.symm
  rw [pmapPartitionBlocks_def]
  exact haux _ _ hparts

/-- On the blocks of `τ : PolyType n`, `multisetBlockZ` equals `zTensor τ`. -/
@[simp]
theorem multisetBlockZ_coe_blocks {n : ℕ} (τ : PolyType n) :
    multisetBlockZ (τ.toPolyComp.blocks : Multiset PolyBlock) = zTensor τ := by
  let Rset := (τ.toPolyComp.blocks.map PolyBlock.mult).toFinset
  have hsum : (∑ r ∈ Rset, pmapPartitionBlocks (τ.layerPartition r) r) =
      (τ.toPolyComp.blocks : Multiset PolyBlock) := by
    simp_rw [pmapPartitionBlocks_layerPartition]
    refine Multiset.ext.mpr fun b ↦ ?_
    rw [Multiset.count_sum', Multiset.coe_count]
    by_cases hbr : b.mult ∈ Rset
    · rw [Finset.sum_eq_single b.mult
        (fun r _ hr ↦ by
          rw [Multiset.coe_count]
          exact List.count_eq_zero_of_not_mem fun hm ↦
            hr (beq_iff_eq.mp (List.mem_filter.mp hm).2).symm)
        (fun hnm ↦ absurd hbr hnm), Multiset.coe_count]
      induction τ.toPolyComp.blocks with
      | nil => simp
      | cons a as ih =>
        by_cases ha : a.mult = b.mult
        · have hflt : List.filter (fun x : PolyBlock ↦ x.mult == b.mult) (a :: as) =
              a :: List.filter (fun x ↦ x.mult == b.mult) as := by simp [ha]
          rw [hflt, List.count_cons, List.count_cons, ih]
        · have hne : a ≠ b := fun h ↦ ha (congrArg PolyBlock.mult h)
          have hflt : List.filter (fun x : PolyBlock ↦ x.mult == b.mult) (a :: as) =
              List.filter (fun x ↦ x.mult == b.mult) as := by simp [ha]
          rw [hflt, List.count_cons_of_ne hne, ih]
    · rw [Finset.sum_eq_zero fun r hr ↦ by
        rw [Multiset.coe_count]
        exact List.count_eq_zero_of_not_mem fun hm ↦
          hbr ((beq_iff_eq.mp (List.mem_filter.mp hm).2) ▸ hr)]
      exact (List.count_eq_zero_of_not_mem fun hm ↦
        hbr (List.mem_toFinset.mpr (List.mem_map_of_mem hm))).symm
  have hprod : ∀ S : Finset ℕ+,
      multisetBlockZ (∑ r ∈ S, pmapPartitionBlocks (τ.layerPartition r) r) =
        ∏ r ∈ S, TauCeti.zPart (τ.layerPartition r) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert r₀ S hr₀ ih =>
      rw [Finset.sum_insert hr₀, Finset.prod_insert hr₀, multisetBlockZ_add_of_disjoint,
        multisetBlockZ_pmapPartitionBlocks, ih]
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Multiset.mem_toFinset] at hb1 hb2
      have hmr₀ : b.mult = r₀ := mem_pmapPartitionBlocks_mult hb1
      have hcnt_pos : 0 < (∑ r ∈ S, pmapPartitionBlocks (τ.layerPartition r) r).count b :=
        Multiset.count_pos.mpr hb2
      rw [Multiset.count_sum'] at hcnt_pos
      obtain ⟨r, hrS, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcnt_pos.ne'
      have hmr : b.mult = r :=
        mem_pmapPartitionBlocks_mult (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos))
      exact hr₀ (hmr₀ ▸ hmr ▸ hrS)
  rw [← hsum, hprod Rset, zTensor_def]

/-- Master multinomial-centralizer identity: for any row multisets `M` summing to `τ.blocks`,
the number of row assignments realizing `M` times `∏ i, multisetBlockZ (M i)` equals `zTensor τ`. -/
theorem card_assign_fiber_mul_prod_multisetBlockZ {n k : ℕ} (τ : PolyType n)
    (M : Fin k → Multiset PolyBlock)
    (hM : (∑ i : Fin k, M i) = (τ.toPolyComp.blocks : Multiset PolyBlock)) :
    Fintype.card { a : Fin τ.toPolyComp.blocks.length → Fin k //
        ∀ i : Fin k, (Finset.univ.filter (a · = i)).val.map
          (fun l ↦ τ.toPolyComp.blocks[l]) = M i } *
      (∏ i : Fin k, multisetBlockZ (M i)) = zTensor τ := by
  let L := τ.toPolyComp.blocks
  have hsub : ∀ i : Fin k, (M i).toFinset ⊆ L.toFinset := fun i b hb ↦ by
    have hpos : 0 < (M i).count b := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hb)
    have hle : (M i).count b ≤ (∑ j : Fin k, (M j).count b) :=
      Finset.single_le_sum (f := fun j ↦ (M j).count b)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← Multiset.count_sum', hM, Multiset.coe_count] at hle
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (hpos.trans_le hle))
  have hprodZ : (∏ i : Fin k, multisetBlockZ (M i)) =
      (∏ b ∈ L.toFinset, (b.deg : ℕ) ^ L.count b) *
        (∏ i : Fin k, ∏ b ∈ L.toFinset, ((M i).count b)!) := by
    simp_rw [fun i ↦ multisetBlockZ_eq_prod_of_subset (hsub i), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, ← Multiset.count_sum', hM, Multiset.coe_count]
  rw [hprodZ, ← mul_assoc,
    mul_right_comm _ (∏ b ∈ L.toFinset, (b.deg : ℕ) ^ L.count b),
    card_assign_fiber_mul_prod_factorial L M hM, mul_comm, ← Finset.prod_mul_distrib]
  have hLz : (∏ b ∈ L.toFinset, (b.deg : ℕ) ^ L.count b * (L.count b)!) =
      multisetBlockZ (L : Multiset PolyBlock) := by
    rw [multisetBlockZ_def]; simp
  rw [hLz, multisetBlockZ_coe_blocks]

/-- Rational division form of `card_assign_fiber_mul_prod_multisetBlockZ`. -/
theorem prod_inv_multisetBlockZ_eq {n k : ℕ} (τ : PolyType n) (M : Fin k → Multiset PolyBlock)
    (hM : (∑ i : Fin k, M i) = (τ.toPolyComp.blocks : Multiset PolyBlock)) :
    (∏ i : Fin k, (multisetBlockZ (M i) : ℚ)⁻¹) =
      (Fintype.card { a : Fin τ.toPolyComp.blocks.length → Fin k //
        ∀ i : Fin k, (Finset.univ.filter (a · = i)).val.map
          (fun l ↦ τ.toPolyComp.blocks[l]) = M i } : ℚ) * (zTensor τ : ℚ)⁻¹ := by
  have hid := congrArg (Nat.cast (R := ℚ)) (card_assign_fiber_mul_prod_multisetBlockZ τ M hM)
  push_cast at hid
  have hP_ne : (∏ i : Fin k, (multisetBlockZ (M i) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (multisetBlockZ_pos (M i)).ne'
  have hz_ne : (zTensor τ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (zTensor_pos τ).ne'
  rw [Finset.prod_inv_distrib]
  apply mul_right_cancel₀ hP_ne
  rw [inv_mul_cancel₀ hP_ne, mul_right_comm, hid, mul_inv_cancel₀ hz_ne]

/-! ### 3. Ordered Simple Polybrick Theorems (`thm:H-P,E-P`) -/

private theorem coe_pmap_eq_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+)
    (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hL : (L : Multiset ℕ) = μ.parts) :
    (↑(L.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hpos) : Multiset PolyBlock) =
      pmapPartitionBlocks μ r := by
  rw [pmapPartitionBlocks_def]
  have h1 : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      s = (L : Multiset ℕ) →
      s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs =
        ↑(L.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hpos) := by
    rintro _ hs rfl
    refine (Multiset.coe_pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) L
      (fun x hx ↦ hs x (Multiset.mem_coe.mpr hx))).trans ?_
    exact congrArg Multiset.ofList (List.pmap_congr_left _ fun _ _ _ _ ↦ rfl)
  exact (h1 μ.parts _ hL.symm).symm

/-- Multiset of blocks of `(polyTypeOfPartition μ).adams r` equals `pmapPartitionBlocks μ r`. -/
theorem polyTypeOfPartition_adams_blocks_coe {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    (((polyTypeOfPartition μ).toPolyComp.adams r).blocks : Multiset PolyBlock) =
      pmapPartitionBlocks μ r := by
  rw [polyTypeOfPartition_def, PolyComp.adams_blocks, ← Multiset.map_coe,
    Multiset.coe_eq_coe.mpr (psort_perm _), PolyComp.ofComposition_blocks, Multiset.map_coe,
    List.map_pmap]
  have hmap : List.pmap (fun d hd ↦
      ({ deg := (⟨⟨d, hd⟩, 1⟩ : PolyBlock).deg,
         mult := r * (⟨⟨d, hd⟩, 1⟩ : PolyBlock).mult } : PolyBlock))
      (compOfPartition μ).blocks (fun _ hd ↦ (compOfPartition μ).blocks_pos hd) =
      List.pmap (fun d hd ↦ (⟨⟨d, hd⟩, r⟩ : PolyBlock))
        (compOfPartition μ).blocks (fun _ hd ↦ (compOfPartition μ).blocks_pos hd) :=
    List.pmap_congr_left _ fun _ _ _ _ ↦ PolyBlock.ext rfl (mul_one r)
  rw [hmap]
  exact coe_pmap_eq_pmapPartitionBlocks μ r (compOfPartition μ).blocks
    (fun _ hd ↦ (compOfPartition μ).blocks_pos hd)
    (by rw [compOfPartition_blocks, Multiset.sort_eq])

private theorem rowPartitionsBlocks_eq_sum_pmapPartitionBlocks {n : ℕ} (σ : PolyType n)
    (μ : (i : Fin σ.toPolyComp.blocks.length) → Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    rowPartitionsBlocks σ μ =
      ∑ i : Fin σ.toPolyComp.blocks.length,
        pmapPartitionBlocks (μ i) σ.toPolyComp.blocks[i].mult :=
  (rowPartitionsBlocks_def σ μ).trans
    (Finset.sum_congr rfl fun i _ ↦
      (pmapPartitionBlocks_def (μ i) σ.toPolyComp.blocks[i].mult).symm)

private theorem psort_concatRowComps_polyTypeOfPartition_iff {n : ℕ} (σ τ : PolyType n)
    (μ : (i : Fin σ.toPolyComp.blocks.length) → Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    psort (concatRowComps σ fun i ↦ (polyTypeOfPartition (μ i)).toPolyComp) = τ ↔
      rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) := by
  rw [psort_concatRowComps_eq_iff, rowPartitionsBlocks_eq_sum_pmapPartitionBlocks]
  simp_rw [polyTypeOfPartition_adams_blocks_coe]

private theorem sum_deg_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    ((pmapPartitionBlocks μ r).map (fun b : PolyBlock ↦ (b.deg : ℕ))).sum = d := by
  rw [pmapPartitionBlocks_def]
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      ((s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs).map
        (fun b : PolyBlock ↦ (b.deg : ℕ))).sum = s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih => intro hs; simp [ih]
  exact (haux μ.parts _).trans μ.parts_sum

private theorem map_deg_pmapPartitionBlocks {d : ℕ} (μ : Nat.Partition d) (r : ℕ+) :
    (pmapPartitionBlocks μ r).map (fun b : PolyBlock ↦ (b.deg : ℕ)) = μ.parts := by
  rw [pmapPartitionBlocks_def]
  have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
      (s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, r⟩ : PolyBlock)) hs).map
        (fun b : PolyBlock ↦ (b.deg : ℕ)) = s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih => intro hs; simp [ih]
  exact haux μ.parts _

private def orderedSimpleSigmaEquiv {n : ℕ} (σ τ : PolyType n) :
    OrderedSimplePolybrick σ τ ≃
      Σ μ : { μ : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
          rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) },
        { a : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
          ∀ i, (Finset.univ.filter (a · = i)).val.map (fun l ↦ τ.toPolyComp.blocks[l]) =
            pmapPartitionBlocks (μ.1 i) σ.toPolyComp.blocks[i].mult } where
  toFun T :=
    ⟨⟨T.rowPartition, T.rowPartitionsBlocks_rowPartition⟩,
      ⟨(OrderedSimplePolybrick.assignEquiv σ τ T).1, fun i ↦ by
        rw [T.filter_assignEquiv_val i, Multiset.map_coe, pmapPartitionBlocks_def]
        have hparts := T.rowPartition_parts i
        have haux : ∀ (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x),
            s = ↑((T.rows i).map fun l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) →
            s.pmap (fun x hx ↦ (⟨⟨x, hx⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock)) hs =
              ↑((T.rows i).map fun l ↦ τ.toPolyComp.blocks[l]) := by
          rintro _ hs rfl
          refine (Multiset.coe_pmap
            (fun x hx ↦ (⟨⟨x, hx⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock)) _
            (fun x hx ↦ hs x (Multiset.mem_coe.mpr hx))).trans ?_
          refine congrArg Multiset.ofList (List.ext_getElem (by simp) fun j _ hj2 ↦ ?_)
          have hj_row : j < (T.rows i).length := by simpa using hj2
          simp only [List.getElem_pmap, List.getElem_map]
          exact PolyBlock.ext rfl (T.row_mult i _ (List.getElem_mem hj_row)).symm
        exact (haux _ _ hparts).symm⟩⟩
  invFun p :=
    (OrderedSimplePolybrick.assignEquiv σ τ).symm ⟨p.2.1,
      ⟨fun l ↦ by
        have hmem : τ.toPolyComp.blocks[l] ∈
            pmapPartitionBlocks (p.1.1 (p.2.1 l)) σ.toPolyComp.blocks[p.2.1 l].mult := by
          rw [← p.2.2 (p.2.1 l)]
          exact Multiset.mem_map_of_mem _ (by simp)
        exact mem_pmapPartitionBlocks_mult hmem,
       fun i ↦ by
        rw [Finset.sum_eq_multiset_sum,
          show (fun l : Fin τ.toPolyComp.blocks.length ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) =
            (fun b : PolyBlock ↦ (b.deg : ℕ)) ∘ (fun l ↦ τ.toPolyComp.blocks[l]) from rfl,
          ← Multiset.map_map, p.2.2 i, sum_deg_pmapPartitionBlocks]⟩⟩
  left_inv T := (OrderedSimplePolybrick.assignEquiv σ τ).symm_apply_apply T
  right_inv p := by
    rcases p with ⟨⟨μ, hμ⟩, ⟨a, ha⟩⟩
    have ha_prop : (∀ l, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[a l].mult) ∧
        (∀ i, (∑ l ∈ Finset.univ.filter (a · = i), (τ.toPolyComp.blocks[l].deg : ℕ)) =
          (σ.toPolyComp.blocks[i].deg : ℕ)) :=
      ⟨fun l ↦ by
        have hmem : τ.toPolyComp.blocks[l] ∈
            pmapPartitionBlocks (μ (a l)) σ.toPolyComp.blocks[a l].mult := by
          rw [← ha (a l)]
          exact Multiset.mem_map_of_mem _ (by simp)
        exact mem_pmapPartitionBlocks_mult hmem,
       fun i ↦ by
        rw [Finset.sum_eq_multiset_sum,
          show (fun l : Fin τ.toPolyComp.blocks.length ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) =
            (fun b : PolyBlock ↦ (b.deg : ℕ)) ∘ (fun l ↦ τ.toPolyComp.blocks[l]) from rfl,
          ← Multiset.map_map, ha i, sum_deg_pmapPartitionBlocks]⟩
    let T := (OrderedSimplePolybrick.assignEquiv σ τ).symm ⟨a, ha_prop⟩
    have haT : (OrderedSimplePolybrick.assignEquiv σ τ T).1 = a :=
      congrArg Subtype.val ((OrderedSimplePolybrick.assignEquiv σ τ).apply_symm_apply ⟨a, ha_prop⟩)
    have hrowP : T.rowPartition = μ := funext fun i ↦ Nat.Partition.ext <| by
      rw [T.rowPartition_parts i, ← Multiset.map_coe, ← T.filter_assignEquiv_val i, haT,
        show (fun l : Fin τ.toPolyComp.blocks.length ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) =
          (fun b : PolyBlock ↦ (b.deg : ℕ)) ∘ (fun l ↦ τ.toPolyComp.blocks[l]) from rfl,
        ← Multiset.map_map, ha i, map_deg_pmapPartitionBlocks]
    refine Sigma.ext (Subtype.ext hrowP) ?_
    refine (Subtype.heq_iff_coe_eq (fun b ↦ ?_)).mpr haT
    change (∀ i, _ = pmapPartitionBlocks (T.rowPartition i) _) ↔ _
    rw [hrowP]

private theorem sum_inv_zPart_rowPartitionsBlocks {n : ℕ} (σ τ : PolyType n) :
    (∑ μ : { μ : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
          rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) },
        ∏ i : Fin σ.toPolyComp.blocks.length, (TauCeti.zPart (μ.1 i) : ℚ)⁻¹) =
      (Fintype.card (OrderedSimplePolybrick σ τ) : ℚ) / (zTensor τ : ℚ) := by
  have hterm : ∀ μ : { μ : (i : Fin σ.toPolyComp.blocks.length) →
        Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) },
      (∏ i : Fin σ.toPolyComp.blocks.length, (TauCeti.zPart (μ.1 i) : ℚ)⁻¹) =
        (Fintype.card { a : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
          ∀ i, (Finset.univ.filter (a · = i)).val.map (fun l ↦ τ.toPolyComp.blocks[l]) =
            pmapPartitionBlocks (μ.1 i) σ.toPolyComp.blocks[i].mult } : ℚ) *
          (zTensor τ : ℚ)⁻¹ := fun μ ↦ by
    have hprod : (∏ i : Fin σ.toPolyComp.blocks.length, (TauCeti.zPart (μ.1 i) : ℚ)⁻¹) =
        ∏ i : Fin σ.toPolyComp.blocks.length,
          (multisetBlockZ (pmapPartitionBlocks (μ.1 i) σ.toPolyComp.blocks[i].mult) : ℚ)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ by rw [multisetBlockZ_pmapPartitionBlocks]
    rw [hprod]
    refine prod_inv_multisetBlockZ_eq τ _ ?_
    rw [← rowPartitionsBlocks_eq_sum_pmapPartitionBlocks]
    exact μ.2
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, ← Fintype.card_sigma,
    ← Fintype.card_congr (orderedSimpleSigmaEquiv σ τ), div_eq_mul_inv]

/-- **Theorem (`thm:H-P,E-P` (1), sum expansion)**: over any `ℚ`-algebra `R`,
`H_σ = ∑_{τ ∈ Typ(n)} (|pt^{osimp}(σ, τ)| / z^⊗_τ) • P_τ`. -/
theorem evalType_HGen_eq_sum_orderedSimplePolybrick_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (σ : PolyType n) :
    evalType (HGen R) σ = ∑ τ : PolyType n,
      algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ) : ℚ) / (zTensor τ : ℚ)) •
        evalType (PGen R) τ := by
  rw [evalType_prod_sum_evalType (HGen R) (PGen R)
    (fun _ (μ : Nat.Partition _) ↦ algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹))
    (fun _ μ ↦ polyTypeOfPartition μ) (HGen_eq_sum_partition_PGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (PGen R) τ) ?_
  let hequiv :
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ (polyTypeOfPartition (f i)).toPolyComp) = τ } ≃
      { μ : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) } :=
    Equiv.subtypeEquivRight (psort_concatRowComps_polyTypeOfPartition_iff σ τ)
  refine (Fintype.sum_equiv hequiv _
    (fun μ ↦ ∏ i : Fin σ.toPolyComp.blocks.length, algebraMap ℚ R ((TauCeti.zPart (μ.1 i) : ℚ)⁻¹))
    (fun _ ↦ rfl)).trans ?_
  simp_rw [← map_prod]
  rw [← map_sum, sum_inv_zPart_rowPartitionsBlocks]

/-- **Theorem (`thm:H-P,E-P` (1))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient
of `P_τ` in `H_σ` is `|pt^{osimp}(σ, τ)| / z^⊗_τ`. -/
theorem basisP_repr_H (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisP R n).repr (basisH R n σ) τ =
      algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ) : ℚ) / (zTensor τ : ℚ)) := by
  refine basis_repr_eq_of_eq_sum (basisP R n) (basisH R n σ)
    (fun τ' ↦ algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ') : ℚ) / (zTensor τ' : ℚ)))
    ?_ τ
  rw [basisH_apply, evalType_HGen_eq_sum_orderedSimplePolybrick_PGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisP_apply]

/-- **Theorem (`thm:H-P,E-P` (2), sum expansion)**: over any `ℚ`-algebra `R`,
`E_σ = ∑_{τ ∈ Typ(n)} ((-1)^{ℓ(τ)} |pt^{osimp}(σ, τ)| / z^⊗_τ) • P_τ`. -/
theorem evalType_EGen_eq_sum_orderedSimplePolybrick_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (σ : PolyType n) :
    evalType (EGen R) σ = ∑ τ : PolyType n,
      ((-1 : R) ^ τ.toPolyComp.length *
        algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ) : ℚ) / (zTensor τ : ℚ))) •
        evalType (PGen R) τ := by
  rw [evalType_prod_sum_evalType (EGen R) (PGen R)
    (fun _ (μ : Nat.Partition _) ↦
      (-1 : R) ^ μ.parts.card * algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹))
    (fun _ μ ↦ polyTypeOfPartition μ) (EGen_eq_sum_partition_PGen R) σ]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· • evalType (PGen R) τ) ?_
  let hequiv :
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (concatRowComps σ fun i ↦ (polyTypeOfPartition (f i)).toPolyComp) = τ } ≃
      { μ : (i : Fin σ.toPolyComp.blocks.length) →
          Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) } :=
    Equiv.subtypeEquivRight (psort_concatRowComps_polyTypeOfPartition_iff σ τ)
  have hcard_sum : ∀ μ : { μ : (i : Fin σ.toPolyComp.blocks.length) →
        Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) },
      (∑ i : Fin σ.toPolyComp.blocks.length, (μ.1 i).parts.card) = τ.toPolyComp.length := fun μ ↦ by
    have hM : (∑ i : Fin σ.toPolyComp.blocks.length,
        pmapPartitionBlocks (μ.1 i) σ.toPolyComp.blocks[i].mult) =
        (τ.toPolyComp.blocks : Multiset PolyBlock) := by
      rw [← rowPartitionsBlocks_eq_sum_pmapPartitionBlocks]; exact μ.2
    have hc := congrArg Multiset.card hM
    rw [Multiset.card_sum, Multiset.coe_card, ← PolyComp.length_def τ.toPolyComp] at hc
    simpa [card_pmapPartitionBlocks] using hc
  refine (Fintype.sum_equiv hequiv _
    (fun μ ↦ ∏ i : Fin σ.toPolyComp.blocks.length,
      ((-1 : R) ^ (μ.1 i).parts.card * algebraMap ℚ R ((TauCeti.zPart (μ.1 i) : ℚ)⁻¹)))
    (fun _ ↦ rfl)).trans ?_
  have hpull : ∀ μ : { μ : (i : Fin σ.toPolyComp.blocks.length) →
        Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) //
        rowPartitionsBlocks σ μ = (τ.toPolyComp.blocks : Multiset PolyBlock) },
      (∏ i : Fin σ.toPolyComp.blocks.length,
        ((-1 : R) ^ (μ.1 i).parts.card * algebraMap ℚ R ((TauCeti.zPart (μ.1 i) : ℚ)⁻¹))) =
        (-1 : R) ^ τ.toPolyComp.length *
          algebraMap ℚ R (∏ i : Fin σ.toPolyComp.blocks.length, (TauCeti.zPart (μ.1 i) : ℚ)⁻¹) :=
    fun μ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard_sum μ, ← map_prod]
  simp_rw [hpull]
  rw [← Finset.mul_sum, ← map_sum, sum_inv_zPart_rowPartitionsBlocks]

/-- **Theorem (`thm:H-P,E-P` (2))**: for `σ, τ ∈ Typ(n)` over a `ℚ`-algebra `R`, the coefficient
of `P_τ` in `E_σ` is `(-1)^{ℓ(τ)} |pt^{osimp}(σ, τ)| / z^⊗_τ`. -/
theorem basisP_repr_E (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (σ τ : PolyType n) :
    (basisP R n).repr (basisE R n σ) τ =
      (-1 : R) ^ τ.toPolyComp.length *
        algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ) : ℚ) / (zTensor τ : ℚ)) := by
  refine basis_repr_eq_of_eq_sum (basisP R n) (basisE R n σ)
    (fun τ' ↦ (-1 : R) ^ τ'.toPolyComp.length *
      algebraMap ℚ R ((Fintype.card (OrderedSimplePolybrick σ τ') : ℚ) / (zTensor τ' : ℚ)))
    ?_ τ
  rw [basisE_apply, evalType_EGen_eq_sum_orderedSimplePolybrick_PGen R σ]
  exact Finset.sum_congr rfl fun τ' _ ↦ by rw [basisP_apply]

end Papers.arxiv_2510_12723
