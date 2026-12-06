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

import Mathlib.LinearAlgebra.Dimension.Constructions
import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Solvable Evolution Algebras with Maximum Index of Solvability

Formalization of Section 3 of Ladra, Páez-Guillán, and Pérez-Rodríguez,
*On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`).

## Main declarations

- `solvabilityIndex_le_finrank_add_one`, `HasMaxSolvabilityIndex`: upper bound `m ≤ dim A + 1`
  for the solvability index of a finite-dimensional non-associative algebra and the definition of
  maximum index of solvability.
- `hasMaxSolvabilityIndex_iff_finrank_squareSubmodule` (Proposition 3.1):
  characterization of maximum index of solvability by `codim A² = 1`.
- `exists_basis_and_oneDimSubalgebras_of_hasMaxSolvabilityIndex` (Proposition 3.2) and
  `exists_normalized_basis_of_hasMaxSolvabilityIndex` (Remark 3.3): structure of `e_n²` and
  classification of all `2^m` one-dimensional
  subalgebras when `char K ≠ 2`.
- `nilpotencyIndex_le_two_pow`, `HasMaxNilpotencyIndex`,
  `hasMaxNilpotencyIndex_iff_superdiag_ne_zero`,
  `hasMaxSolvabilityIndex_iff_superdiag_ne_zero`,
  `hasMaxNilpotencyIndex_iff_hasMaxSolvabilityIndex_of_isNilpotent`,
  `subalgebra_eq_span_tail_of_hasMaxNilpotencyIndex` (Corollary 3.4):
  equivalence of maximum nilpotency index `2^(n - 1) + 1`, maximum solvability index `n + 1`, and
  nonvanishing superdiagonal entries, together with the chain classification of nonzero subalgebras.
- `derivedSeries_penultimate_oneDimSubalgebras_le_two` (Lemma 3.5): at most
  two one-dimensional subalgebras in `A^{(n - 1)}`.
- `twoDim_solvable_evolutionAlgebra_classification`, `twoDim_solvable_models_pairwise_nonisomorphic`
  (Lemma 3.6): classification of 2-dimensional solvable
  evolution algebras over an arbitrary field `K`.
-/

public section

namespace Papers.arxiv_2502_05619

open NonAssocAlgebra EvolutionAlgebra

/-! ### 1. Solvability index bound and Proposition 3.1 -/

section SolvabilityIndexBound
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private theorem derivedSeries_antitone_local {m k : ℕ} (hmk : m ≤ k) :
    derivedSeries K A k ≤ derivedSeries K A m := by
  have hstep : ∀ d : ℕ, derivedSeries K A (d + 1) ≤ derivedSeries K A d := fun d ↦ by
    induction d with
    | zero => simp [derivedSeries_succ, derivedSeries_zero]
    | succ d ih =>
      rw [derivedSeries_succ (R := K) (A := A) (d + 1), derivedSeries_succ (R := K) (A := A) d]
      exact mulSubmodule_mono ih ih
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction r with
  | zero => exact le_rfl
  | succ r ihr => exact le_trans (hstep _) (ihr (by omega))

private theorem derivedSeries_eq_of_succ_eq {k : ℕ}
    (hk : derivedSeries K A (k + 1) = derivedSeries K A k) :
    ∀ d : ℕ, derivedSeries K A (k + d) = derivedSeries K A k := fun d ↦ by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega, derivedSeries_succ, ih, ← derivedSeries_succ]
    exact hk

/-- Every finite-dimensional solvable non-associative algebra `A` over a field `K` has solvability
index at most `Module.finrank K A + 1`. -/
theorem solvabilityIndex_le_finrank_add_one [FiniteDimensional K A] {m : ℕ}
    (hm : IsSolvableOfIndex K A m) : m ≤ Module.finrank K A + 1 := by
  rcases hm with ⟨hm1, hbot, hne⟩
  by_cases hm2 : 2 ≤ m
  · have hlt : ∀ k : ℕ, k ≤ m - 2 → derivedSeries K A (k + 1) < derivedSeries K A k := by
      intro k hk
      refine lt_of_le_of_ne (derivedSeries_antitone_local (by omega)) fun heq ↦ ?_
      have heq1 := derivedSeries_eq_of_succ_eq heq (m - 1 - k)
      have heq2 := derivedSeries_eq_of_succ_eq heq (m - 2 - k)
      rw [show k + (m - 1 - k) = m - 1 by omega, hbot] at heq1
      rw [show k + (m - 2 - k) = m - 2 by omega] at heq2
      exact hne hm2 (heq2.trans heq1.symm)
    have hdim : ∀ k : ℕ, k ≤ m - 1 →
        Module.finrank K (derivedSeries K A k) + k ≤ Module.finrank K A := by
      intro k; induction k with
      | zero => intro _; rw [derivedSeries_zero, finrank_top, Nat.add_zero]
      | succ k ih =>
        intro hk
        have hstep := Submodule.finrank_lt_finrank_of_lt (hlt k (by omega))
        have hprev := ih (by omega); omega
    have hfinal := hdim (m - 1) le_rfl; omega
  · omega

variable (K A) in
/-- A non-associative `K`-algebra `A` has *maximum index of solvability* if it is solvable of index
`Module.finrank K A + 1`. -/
@[expose] def HasMaxSolvabilityIndex : Prop :=
  IsSolvableOfIndex K A (Module.finrank K A + 1)

theorem hasMaxSolvabilityIndex_def :
    HasMaxSolvabilityIndex K A = IsSolvableOfIndex K A (Module.finrank K A + 1) := rfl

@[simp, grind =] theorem hasMaxSolvabilityIndex_iff :
    HasMaxSolvabilityIndex K A ↔ IsSolvableOfIndex K A (Module.finrank K A + 1) := Iff.rfl

/-- In a finite-dimensional algebra with maximum index of solvability, each step of the derived
series drops the dimension by `1`: `finrank (A^{(k)}) + k = finrank A` for all `k ≤ finrank A`. -/
theorem HasMaxSolvabilityIndex.finrank_derivedSeries [FiniteDimensional K A]
    (hmax : HasMaxSolvabilityIndex K A) {k : ℕ} (hk : k ≤ Module.finrank K A) :
    Module.finrank K (derivedSeries K A k) + k = Module.finrank K A := by
  set n := Module.finrank K A
  rcases hmax with ⟨_, hbot, hne⟩
  rw [Nat.add_sub_cancel] at hbot
  by_cases hn0 : n = 0
  · have hk0 : k = 0 := by omega
    subst hk0; rw [derivedSeries_zero, finrank_top]; omega
  · have hlt : ∀ j : ℕ, j < n → derivedSeries K A (j + 1) < derivedSeries K A j := by
      intro j hj
      refine lt_of_le_of_ne (derivedSeries_antitone_local (by omega)) fun heq ↦ ?_
      have heq1 := derivedSeries_eq_of_succ_eq heq (n - j)
      have heq2 := derivedSeries_eq_of_succ_eq heq (n - 1 - j)
      rw [show j + (n - j) = n by omega, hbot] at heq1
      rw [show j + (n - 1 - j) = n - 1 by omega] at heq2
      have hne' := hne (by omega); rw [show n + 1 - 2 = n - 1 by omega] at hne'
      exact hne' (heq2.trans heq1.symm)
    have hdown : ∀ j : ℕ, j ≤ n → Module.finrank K (derivedSeries K A j) + j ≤ n := by
      intro j; induction j with
      | zero => intro _; rw [derivedSeries_zero, finrank_top]; omega
      | succ j ih =>
        intro hj
        have hstep := Submodule.finrank_lt_finrank_of_lt (hlt j (by omega))
        have hprev := ih (by omega); omega
    have hup : ∀ r : ℕ, r ≤ n → r ≤ Module.finrank K (derivedSeries K A (n - r)) := by
      intro r; induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have hstep := Submodule.finrank_lt_finrank_of_lt (hlt (n - (r + 1)) (by omega))
        have hsucc : n - (r + 1) + 1 = n - r := by omega
        rw [hsucc] at hstep
        have hprev := ih (by omega); omega
    have h1 := hdown k hk
    have h2 := hup (n - k) (Nat.sub_le n k)
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    rw [hsub] at h2; omega

end SolvabilityIndexBound

section Proposition31
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem exists_pivot_basis_of_avoid_index {ι : Type*} [FiniteDimensional K A]
    (b : Module.Basis ι K A) (W : Submodule K A) (i₀ : ι) :
    ∀ (r : ℕ), r + 1 ≤ Module.finrank K W →
      ∃ (w : Fin r → A) (p : Fin r → ι),
        (∀ j : Fin r, w j ∈ W) ∧ (∀ j : Fin r, b.repr (w j) i₀ = 0) ∧
        (∀ j : Fin r, p j ≠ i₀) ∧ (∀ j : Fin r, b.repr (w j) (p j) ≠ 0) ∧
        (∀ j₁ j₂ : Fin r, j₁ < j₂ → b.repr (w j₂) (p j₁) = 0) := by
  intro r; induction r with
  | zero =>
    intro _; exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ r ih =>
    intro hr
    obtain ⟨w₀, p₀, hw₀W, hw₀i₀, hp₀i₀, hp₀nz, hp₀tri⟩ := ih (by omega)
    let K₀ : Submodule K W :=
      { carrier := {x : W | b.repr x.1 i₀ = 0 ∧ ∀ j : Fin r, b.repr x.1 (p₀ j) = 0}
        add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], fun j ↦ by simp [hx.2 j, hy.2 j]⟩
        zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
        smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], fun j ↦ by simp [hx.2 j]⟩ }
    let φ : W →ₗ[K] (Unit ⊕ Fin r → K) :=
      { toFun := fun x s ↦ match s with
          | Sum.inl () => b.repr x.1 i₀
          | Sum.inr j => b.repr x.1 (p₀ j)
        map_add' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp
        map_smul' := fun _ _ ↦ funext fun s ↦ by cases s <;> simp }
    have hker : LinearMap.ker φ ≤ K₀ := fun x hx ↦
      ⟨congrFun (LinearMap.mem_ker.mp hx) (Sum.inl ()),
       fun j ↦ congrFun (LinearMap.mem_ker.mp hx) (Sum.inr j)⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng_le : Module.finrank K (LinearMap.range φ) ≤ r + 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h1; omega
    have hker_pos : 0 < Module.finrank K K₀ := by have := Submodule.finrank_mono hker; omega
    obtain ⟨z, hz0⟩ : ∃ z : K₀, z ≠ 0 := by
      by_contra h0; push Not at h0
      have : Subsingleton K₀ := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
      have := Module.finrank_zero_of_subsingleton (R := K) (M := K₀); omega
    have hzk : b.repr z.1.1 i₀ = 0 ∧ ∀ j : Fin r, b.repr z.1.1 (p₀ j) = 0 := z.2
    obtain ⟨q, hq⟩ : (b.repr z.1.1).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h ↦ hz0 (Subtype.ext (Subtype.ext
        (b.repr.injective (h.trans (map_zero b.repr).symm))))
    have hq_nz : b.repr z.1.1 q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hq_ne_i₀ : q ≠ i₀ := fun h ↦ hq_nz (h ▸ hzk.1)
    let w : Fin (r + 1) → A := Fin.snoc w₀ z.1.1
    let p : Fin (r + 1) → ι := Fin.snoc p₀ q
    refine ⟨w, p, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [w]; rw [Fin.snoc_last]; exact z.1.2
      · dsimp only [w]; rw [Fin.snoc_castSucc]; exact hw₀W j'
    · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [w]; rw [Fin.snoc_last]; exact hzk.1
      · dsimp only [w]; rw [Fin.snoc_castSucc]; exact hw₀i₀ j'
    · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [p]; rw [Fin.snoc_last]; exact hq_ne_i₀
      · dsimp only [p]; rw [Fin.snoc_castSucc]; exact hp₀i₀ j'
    · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [w, p]; rw [Fin.snoc_last, Fin.snoc_last]; exact hq_nz
      · dsimp only [w, p]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hp₀nz j'
    · intro j₁ j₂ hj12
      revert hj12
      refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · intro hj12
        have hj1_lt : j₁.val < r := Fin.lt_def.mp hj12
        let j₁' : Fin r := ⟨j₁.val, hj1_lt⟩
        rw [show j₁ = j₁'.castSucc from Fin.ext rfl]; dsimp only [w, p]
        rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hzk.2 j₁'
      · intro hj12
        have hj1_lt : j₁.val < j₂'.val := Fin.lt_def.mp hj12
        let j₁' : Fin r := ⟨j₁.val, by omega⟩
        rw [show j₁ = j₁'.castSucc from Fin.ext rfl]; dsimp only [w, p]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hp₀tri j₁' j₂' (Fin.lt_def.mpr hj1_lt)

private theorem exists_avoid_index_representation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcodim : Module.finrank K (squareSubmodule K A) + 1 = Fintype.card ι) :
    ∃ (i₀ : ι) (c : {i : ι // i ≠ i₀} → K),
      LinearIndependent K (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) ∧
      b i₀ * b i₀ = ∑ j : {i : ι // i ≠ i₀}, c j • (b j.1 * b j.1) ∧
      ∀ x : A, x * x = 0 → ∀ j : {i : ι // i ≠ i₀},
        (b.repr x j.1) ^ 2 + (b.repr x i₀) ^ 2 * c j = 0 := by
  have hsq_span : squareSubmodule K A = Submodule.span K (Set.range fun i ↦ b i * b i) :=
    squareSubmodule_eq_span_mul_self b hb
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range fun i : ι ↦ b i * b i)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  have := hs_fin.fintype
  have hs_card : Fintype.card s = Fintype.card ι - 1 := by
    have h1 : Module.finrank K (squareSubmodule K A) = Fintype.card s := by
      rw [hsq_span, ← hs_span]
      conv_lhs => rw [← Subtype.range_coe (s := s)]
      exact finrank_span_eq_card hs_li
    omega
  let f_idx : s → ι := fun x ↦ Classical.choose (hs_sub x.2)
  have hf_idx : ∀ x : s, b (f_idx x) * b (f_idx x) = x.1 := fun x ↦
    Classical.choose_spec (hs_sub x.2)
  have hf_inj : Function.Injective f_idx := fun x y hxy ↦
    Subtype.ext ((hf_idx x).symm.trans ((congrArg (fun i ↦ b i * b i) hxy).trans (hf_idx y)))
  have hnot_surj : ¬ Function.Surjective f_idx := fun hsurj ↦ by
    have := Fintype.card_le_of_surjective f_idx hsurj; omega
  obtain ⟨i₀, hi₀_not⟩ : ∃ i₀ : ι, ∀ x : s, f_idx x ≠ i₀ := by
    by_contra hall; push Not at hall; exact hnot_surj hall
  have hrest_card : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hbij : Function.Bijective
      (fun x : s ↦ (⟨f_idx x, hi₀_not x⟩ : {i : ι // i ≠ i₀})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hxy ↦ hf_inj (congrArg Subtype.val hxy), by omega⟩
  let g_other : {i : ι // i ≠ i₀} → s := fun j ↦ (hbij.2 j).choose
  have hg_other : ∀ j : {i : ι // i ≠ i₀}, f_idx (g_other j) = j.1 := fun j ↦
    congrArg Subtype.val (hbij.2 j).choose_spec
  have hli_other : LinearIndependent K (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) := by
    have hcomp : (fun j : {i : ι // i ≠ i₀} ↦ b j.1 * b j.1) =
        (fun x : s ↦ x.1) ∘ g_other := funext fun j ↦ by
      simp only [Function.comp_apply, ← hg_other j, hf_idx]
    rw [hcomp]
    exact hs_li.comp g_other fun j₁ j₂ heq ↦
      Subtype.ext (by rw [← hg_other j₁, ← hg_other j₂, heq])
  let Rest := {i : ι // i ≠ i₀}
  have hRest_card : Fintype.card Rest = Fintype.card ι - 1 := hrest_card
  let sq_vec : Rest → squareSubmodule K A := fun j ↦
    ⟨b j.1 * b j.1, mul_mem_squareSubmodule (b j.1) (b j.1)⟩
  have hsq_li : LinearIndependent K sq_vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    refine Fintype.linearIndependent_iff.mp hli_other c ?_
    simpa [sq_vec] using congrArg Subtype.val hc
  have hsq_top : ⊤ ≤ Submodule.span K (Set.range sq_vec) :=
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hsq_li]; omega)).ge
  let b_sq : Module.Basis Rest K (squareSubmodule K A) := Module.Basis.mk hsq_li hsq_top
  let c : Rest → K := fun j ↦
    b_sq.repr ⟨b i₀ * b i₀, mul_mem_squareSubmodule (b i₀) (b i₀)⟩ j
  have hi₀_sq : b i₀ * b i₀ = ∑ j : Rest, c j • (b j.1 * b j.1) := by
    have h1 := (b_sq.sum_repr ⟨b i₀ * b i₀, mul_mem_squareSubmodule (b i₀) (b i₀)⟩).symm
    simpa [b_sq, sq_vec, c] using congrArg Subtype.val h1
  refine ⟨i₀, c, hli_other, hi₀_sq, fun x hx j ↦ ?_⟩
  have h0 : ∑ l : Rest, ((b.repr x l.1) ^ 2 + (b.repr x i₀) ^ 2 * c l) • (b l.1 * b l.1) = 0 := by
    rw [← hx, hb.mul_eq_sum_repr, Finset.sum_subset (Finset.subset_univ (b.repr x).support),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i ↦ i ≠ i₀)
        (fun i ↦ by simp [Finset.mem_erase])
        (fun i ↦ (b.repr x i * b.repr x i) • (b i * b i)),
      hi₀_sq, Finset.smul_sum, add_comm, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [smul_smul, ← add_smul]; ring_nf
    · intro _ _ hnx; simp [Finsupp.notMem_support_iff.mp hnx]
  exact Fintype.linearIndependent_iff.mp hli_other _ h0 j

private theorem finrank_mulSubmodule_ge_sub_one_of_codim_one {ι : Type*} [Fintype ι]
    [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcodim : Module.finrank K (squareSubmodule K A) + 1 = Fintype.card ι)
    (W : Submodule K A) (hW : 2 ≤ Module.finrank K W) :
    Module.finrank K W ≤ Module.finrank K (mulSubmodule K W W) + 1 := by
  classical
  obtain ⟨i₀, _, hli_other, _, _⟩ := exists_avoid_index_representation b hb hcodim
  have : Fintype {i : ι // i ≠ i₀} := Subtype.fintype _
  set r := Module.finrank K W - 1
  obtain ⟨w, p, hwW, hwi₀, hpi₀, hpnz, hptri⟩ :=
    exists_pivot_basis_of_avoid_index b W i₀ r (by omega)
  have hsq_li : LinearIndependent K (fun j : Fin r ↦ w j * w j) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoord : ∀ k : {i : ι // i ≠ i₀}, ∑ l : Fin r, c l * (b.repr (w l) k.1) ^ 2 = 0 := by
      intro k
      have hsum_eq : ∑ l : Fin r, c l • (w l * w l) =
          ∑ m : {i : ι // i ≠ i₀},
            (∑ l : Fin r, c l * (b.repr (w l) m.1) ^ 2) • (b m.1 * b m.1) := by
        have hw_sq : ∀ l : Fin r,
            w l * w l = ∑ m : {i : ι // i ≠ i₀}, (b.repr (w l) m.1) ^ 2 • (b m.1 * b m.1) := by
          intro l
          rw [hb.mul_eq_sum_repr]
          have hsupp_wl :
              (∑ i ∈ (b.repr (w l)).support, ((b.repr (w l)) i * (b.repr (w l)) i) • (b i * b i)) =
              ∑ i : ι, ((b.repr (w l)) i * (b.repr (w l)) i) • (b i * b i) :=
            Finset.sum_subset (Finset.subset_univ _) fun _ _ hnx ↦ by
              simp [Finsupp.notMem_support_iff.mp hnx]
          have hst_wl := @Finset.sum_subtype _ _ _ (fun i ↦ i ≠ i₀) (Subtype.fintype _)
            (Finset.univ.erase i₀) (fun i ↦ by simp [Finset.mem_erase])
            (fun i ↦ (b.repr (w l) i * b.repr (w l) i) • (b i * b i))
          rw [hsupp_wl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hst_wl]
          simp only [hwi₀ l, zero_mul, zero_smul, zero_add, sq]
          exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl
        simp_rw [hw_sq, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      rw [hsum_eq] at hc; exact Fintype.linearIndependent_iff.mp hli_other _ hc k
    have hzero_up : ∀ (d : ℕ) (hd : d < r), c ⟨d, hd⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd; let j₀ : Fin r := ⟨d, hd⟩
        have h0 := hcoord ⟨p j₀, hpi₀ j₀⟩
        rw [Finset.sum_eq_single j₀] at h0
        · exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (hpnz j₀))
        · intro l _ hlj
          by_cases hlt : l < j₀
          · have hlt_val : l.val < d := Fin.lt_def.mp hlt
            have hl_eq : l = ⟨l.val, l.isLt⟩ := Fin.ext rfl
            have hcl : c ⟨l.val, l.isLt⟩ = 0 := ih l.val hlt_val l.isLt
            rw [hl_eq, hcl, zero_mul]
          · have hgt_j₀ : j₀ < l := by
              have hne_val : l.val ≠ j₀.val := fun heq ↦ hlj (Fin.ext heq)
              have hge_val : j₀.val ≤ l.val := Nat.le_of_not_lt (fun h ↦ hlt (Fin.lt_def.mpr h))
              exact Fin.lt_def.mpr (by dsimp only [j₀] at hne_val hge_val ⊢; omega)
            rw [hptri j₀ l hgt_j₀]; simp
        · intro hni; exact (hni (Finset.mem_univ j₀)).elim
    intro j
    exact hzero_up j.val j.isLt
  have hfin_le := Submodule.finrank_mono
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ mul_mem_mulSubmodule (hwW j) (hwW j)))
  rw [finrank_span_eq_card hsq_li, Fintype.card_fin] at hfin_le; omega

/-- **Proposition 3.1**: a finite-dimensional solvable evolution
algebra `A` over a field `K` (`1 ≤ Module.finrank K A`) has maximum index of solvability if and
only if `squareSubmodule K A` has codimension `1`. -/
theorem hasMaxSolvabilityIndex_iff_finrank_squareSubmodule [FiniteDimensional K A]
    (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A) (hn : 1 ≤ Module.finrank K A) :
    HasMaxSolvabilityIndex K A ↔
      Module.finrank K (squareSubmodule K A) + 1 = Module.finrank K A := by
  constructor
  · intro hmax; have h1 := hmax.finrank_derivedSeries (k := 1) hn; rwa [derivedSeries_one] at h1
  · intro hcodim
    obtain ⟨s, b, hb⟩ := hEvo
    have := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
    have := Fintype.ofFinite s; classical
    have hcard : Fintype.card s = Module.finrank K A := (Module.finrank_eq_card_basis b).symm
    let n := Module.finrank K A
    have hstep_dim : ∀ k : ℕ, k ≤ n - 1 → n - k ≤ Module.finrank K (derivedSeries K A k) := by
      intro k; induction k with
      | zero => intro _; rw [derivedSeries_zero, finrank_top]; omega
      | succ k ih =>
        intro hk; have hprev := ih (by omega)
        have hsub := finrank_mulSubmodule_ge_sub_one_of_codim_one b hb
          (hcard ▸ hcodim) (derivedSeries K A k) (by omega)
        rw [derivedSeries_succ]; omega
    have hne_prev : derivedSeries K A (n - 1) ≠ ⊥ := by
      intro hbot; have h1 := hstep_dim (n - 1) le_rfl; rw [hbot, finrank_bot] at h1; omega
    obtain ⟨m₀, hm₀⟩ := hsolv
    let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ derivedSeries K A (m - 1) = ⊥
    have hexP : ∃ m : ℕ, P m := ⟨m₀ + 1, by omega, by simpa using hm₀⟩
    let idx := Nat.find hexP; have hidx_spec := Nat.find_spec hexP
    have hidx_solv : IsSolvableOfIndex K A idx :=
      ⟨hidx_spec.1, hidx_spec.2, fun h2 hbot2 ↦ Nat.find_min hexP (m := idx - 1) (by omega)
        ⟨by omega, by rwa [show idx - 1 - 1 = idx - 2 by omega]⟩⟩
    have hle_n1 : idx ≤ n + 1 := solvabilityIndex_le_finrank_add_one hidx_solv
    have hgt_n : n < idx := by
      by_contra hle_n
      exact hne_prev (le_bot_iff.mp
        (hidx_spec.2 ▸ derivedSeries_antitone_local (by omega : idx - 1 ≤ n - 1)))
    have hidx_eq : idx = n + 1 := by omega
    rwa [hasMaxSolvabilityIndex_iff, ← hidx_eq]

end Proposition31

/-- If `ringChar K ≠ 2`, then `(2 : K) ≠ 0`. -/
theorem two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have hdvd : ringChar K ∣ 2 := by rw [← ringChar.spec]; exact_mod_cast h2
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  · rw [h0] at hdvd; omega

/-! ### 2. One-dimensional subalgebras, Proposition 3.2, and Remark 3.3 -/

section Proposition32
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The one-dimensional non-unital subalgebra `span_K {v}` spanned by `v * v = 0`. -/
def oneDimSubalgebra (v : A) (hv : v * v = 0) : NonUnitalSubalgebra K A where
  carrier := Submodule.span K {v}
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' c _ hx := Submodule.smul_mem _ c hx
  mul_mem' {x y} hx hy := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, hv, smul_zero, smul_zero]; exact Submodule.zero_mem _

@[simp, grind =] theorem toSubmodule_oneDimSubalgebra (v : A) (hv : v * v = 0) :
    (oneDimSubalgebra v hv).toSubmodule = Submodule.span K {v} :=
  Submodule.ext fun _ ↦ Iff.rfl

theorem finrank_oneDimSubalgebra {v : A} (hv : v * v = 0) (hv0 : v ≠ 0) :
    Module.finrank K ↥(oneDimSubalgebra (K := K) v hv) = 1 := by
  have h : (oneDimSubalgebra (K := K) v hv).toSubmodule = Submodule.span K {v} :=
    toSubmodule_oneDimSubalgebra (K := K) v hv
  change Module.finrank K (oneDimSubalgebra (K := K) v hv).toSubmodule = 1
  rw [h, finrank_span_singleton hv0]

private theorem exists_generator_mul_self_eq_zero_of_finrank_eq_one [FiniteDimensional K A]
    (hsolv : IsSolvable K A) {U : NonUnitalSubalgebra K A} (hU : Module.finrank K ↥U = 1) :
    ∃ v : A, v ≠ 0 ∧ v * v = 0 ∧ U.toSubmodule = Submodule.span K {v} := by
  obtain ⟨u, hu0⟩ : ∃ u : U, u ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton U := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := U); omega
  have hu_ne : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
  have hsp_top : Submodule.span K ({u} : Set U) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hU])
  have hspan_eq : Submodule.span K {u.1} = U.toSubmodule := by
    apply le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.2))
    intro x hx
    have hx' : (⟨x, hx⟩ : U) ∈ Submodule.span K ({u} : Set U) := hsp_top ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hx' with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hmul_in : u.1 * u.1 ∈ U.toSubmodule := U.mul_mem u.2 u.2
  rcases Submodule.mem_span_singleton.mp (hspan_eq ▸ hmul_in) with ⟨c, hc⟩
  have hc0 : c = 0 := by
    by_contra hc_ne
    refine not_isSolvable_of_isNonzeroIdempotent (R := K) (u := c⁻¹ • u.1)
      ⟨smul_ne_zero (inv_ne_zero hc_ne) hu_ne, ?_⟩ hsolv
    rw [smul_mul_assoc, mul_smul_comm, ← hc, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  exact ⟨u.1, hu_ne, by rw [← hc, hc0, zero_smul], hspan_eq.symm⟩

private noncomputable def signedCombo {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (b : Module.Basis (Fin n) K A) (lam : Fin m → Kˣ) (ε : Fin m → Bool) : A :=
  (∑ i : Fin m, (if ε i then (lam i : K) else -(lam i : K)) • b ⟨i.val, by omega⟩) +
    b ⟨n - 1, by omega⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem repr_signedCombo {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (b : Module.Basis (Fin n) K A) (lam : Fin m → Kˣ) (ε : Fin m → Bool) (k : Fin n) :
    b.repr (signedCombo hn hm b lam ε) k =
      if k.val = n - 1 then 1
      else if hk : k.val < m then (if ε ⟨k.val, hk⟩ then (lam ⟨k.val, hk⟩ : K)
        else -(lam ⟨k.val, hk⟩ : K))
      else 0 := by
  classical
  dsimp only [signedCombo]
  have hsum_app : ∀ s : Finset (Fin m),
      (∑ x ∈ s, b.repr ((if ε x then (lam x : K) else -(lam x : K)) •
        b ⟨x.val, by omega⟩)) k =
      ∑ x ∈ s, (b.repr ((if ε x then (lam x : K) else -(lam x : K)) •
        b ⟨x.val, by omega⟩)) k := fun s ↦
    Finset.induction_on s (by simp) fun a s ha _ ↦ by
      simp [Finset.sum_insert ha, Finsupp.add_apply]
  rw [map_add, map_sum, b.repr_self, Finsupp.add_apply, hsum_app]
  by_cases hlast : k.val = n - 1
  · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hlast
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), hkeq, Finsupp.single_eq_same,
      Finset.sum_eq_zero, zero_add]
    intro i _
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
      intro h; have := congrArg Fin.val h; simp at this; omega), smul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast),
      Finsupp.single_eq_of_ne (fun h ↦ hlast (congrArg Fin.val h)), add_zero]
    by_cases hlt : k.val < m
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.val, hlt⟩]
      · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
          intro h; exact hi (Fin.ext (congrArg Fin.val h).symm)), smul_zero]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro i _
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by
        intro h; apply hlt; have hv := congrArg Fin.val h; dsimp only at hv; omega), smul_zero]

/-- **Proposition 3.2**: let `A` be an `n`-dimensional (`1 ≤ n`)
solvable evolution algebra over a field `K` (`ringChar K ≠ 2`) with maximum index of solvability.
Then there exist `m ≤ n - 1`, a natural basis `b : Module.Basis (Fin n) K A`, and scalars
`lam : Fin m → Kˣ` such that `b ⟨n - 1, _⟩² = - ∑ i : Fin m, (lam i)² • b ⟨i, _⟩²`, and the
one-dimensional subalgebras of `A` are precisely the `2^m` spans
`span_K {∑ i : Fin m, (± lam i) • b ⟨i, _⟩ + b ⟨n - 1, _⟩}` indexed uniquely by sign vectors
`ε : Fin m → Bool`. -/
theorem exists_basis_and_oneDimSubalgebras_of_hasMaxSolvabilityIndex [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) (hn : 1 ≤ Module.finrank K A)
    (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A)
    (hmax : HasMaxSolvabilityIndex K A) :
    ∃ (m : ℕ) (hm : m ≤ Module.finrank K A - 1)
      (b : Module.Basis (Fin (Module.finrank K A)) K A) (lam : Fin m → Kˣ),
      IsNaturalBasis b ∧
      b ⟨Module.finrank K A - 1, by omega⟩ * b ⟨Module.finrank K A - 1, by omega⟩ =
        - ∑ i : Fin m, (lam i : K) ^ 2 • (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩) ∧
      (∀ ε : Fin m → Bool,
        let v := (∑ i : Fin m,
          (if ε i then (lam i : K) else -(lam i : K)) • b ⟨i.val, by omega⟩) +
          b ⟨Module.finrank K A - 1, by omega⟩
        v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1) ∧
      (∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
        ∃! ε : Fin m → Bool, U.toSubmodule = Submodule.span K
          {(∑ i : Fin m,
            (if ε i then (lam i : K) else -(lam i : K)) • b ⟨i.val, by omega⟩) +
            b ⟨Module.finrank K A - 1, by omega⟩}) := by
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let n := Module.finrank K A
  have hn' : 1 ≤ n := hn
  have hcodim : Module.finrank K (squareSubmodule K A) + 1 = n :=
    (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv hn).mp hmax
  obtain ⟨s, b₀, hb₀⟩ := hEvo
  have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = n := (Module.finrank_eq_card_basis b₀).symm
  obtain ⟨i_last, c_coeff, hli_other, hlast_sq, hrel_sq⟩ :=
    exists_avoid_index_representation b₀ hb₀ (hcard ▸ hcodim)
  let Rest := {i : s // i ≠ i_last}
  have hrest_card : Fintype.card Rest = n - 1 := by
    rw [Fintype.card_subtype_compl]; simp [hcard]
  have hdim_pen : Module.finrank K (derivedSeries K A (n - 1)) = 1 := by
    have h := hmax.finrank_derivedSeries (k := n - 1) (by omega); omega
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ne0⟩ : ∃ u : derivedSeries K A (n - 1), u ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton (derivedSeries K A (n - 1)) := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := derivedSeries K A (n - 1)); omega
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu₀_ne0 (Subtype.ext h)
  have hu₀_sq : u₀ * u₀ = 0 := by
    have hmem : u₀ * u₀ ∈ derivedSeries K A n := by
      rw [show n = (n - 1) + 1 by omega, derivedSeries_succ]
      exact mul_mem_mulSubmodule hu₀_mem hu₀_mem
    have hbot : derivedSeries K A n = ⊥ := by have h := hmax.2.1; rwa [Nat.add_sub_cancel] at h
    rwa [hbot, Submodule.mem_bot] at hmem
  have hrel₀ := hrel_sq u₀ hu₀_sq
  have hu₀_last_ne : b₀.repr u₀ i_last ≠ 0 := by
    intro hlast0; refine hu₀_ne (b₀.repr.injective ?_); ext i; rw [map_zero, Finsupp.zero_apply]
    by_cases hi : i = i_last
    · exact hi ▸ hlast0
    · have hsq0 := hrel₀ ⟨i, hi⟩
      rw [hlast0, zero_pow (by omega), zero_mul, add_zero] at hsq0
      exact mul_self_eq_zero.mp (sq (b₀.repr u₀ i) ▸ hsq0)
  let α₀ : Rest → K := fun j ↦ b₀.repr u₀ j.1 / b₀.repr u₀ i_last
  have hc_eq_neg_sq : ∀ j : Rest, c_coeff j = - (α₀ j) ^ 2 := fun j ↦ by
    have h1 := hrel₀ j; dsimp only [α₀]; field_simp [hu₀_last_ne] at h1 ⊢; linear_combination h1
  let S_nz : Finset Rest := Finset.univ.filter (fun j ↦ c_coeff j ≠ 0)
  let S_z : Finset Rest := Finset.univ.filter (fun j ↦ c_coeff j = 0)
  let m := S_nz.card
  have hm_le : m ≤ n - 1 := by
    have := Finset.card_filter_le (Finset.univ : Finset Rest) (fun j ↦ c_coeff j ≠ 0)
    rw [Finset.card_univ, hrest_card] at this; exact this
  have hSz_card : S_z.card = n - 1 - m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Rest))
      (fun j ↦ c_coeff j ≠ 0)
    simp only [ne_eq, Decidable.not_not, Finset.card_univ, hrest_card] at hsum
    change m + S_z.card = n - 1 at hsum; omega
  let e_nz : Fin m ≃ S_nz := S_nz.equivFin.symm
  let e_z : Fin (n - 1 - m) ≃ S_z := (finCongr hSz_card.symm).trans S_z.equivFin.symm
  let fwd : Fin n → s := fun k ↦
    if h1 : k.val < m then (e_nz ⟨k.val, h1⟩).1.1
    else if h2 : k.val < n - 1 then (e_z ⟨k.val - m, by omega⟩).1.1 else i_last
  have hfwd_inj : Function.Injective fwd := by
    intro k₁ k₂ heq; dsimp only [fwd] at heq
    by_cases h1 : k₁.val < m
    · by_cases h2 : k₂.val < m
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hv := congrArg Fin.val (e_nz.injective (Subtype.ext (Subtype.ext heq)))
        exact Fin.ext hv
      · by_cases h3 : k₂.val < n - 1
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exfalso
          have hm1 := (e_nz ⟨k₁.val, h1⟩).2
          have hm2 := (e_z ⟨k₂.val - m, by omega⟩).2
          rw [← (Subtype.ext heq :
            (e_nz ⟨k₁.val, h1⟩).1 = (e_z ⟨k₂.val - m, by omega⟩).1)] at hm2
          simp only [S_nz, S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
          exact hm1 hm2
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exact absurd heq (e_nz ⟨k₁.val, h1⟩).1.2
    · by_cases h2 : k₁.val < n - 1
      · by_cases h3 : k₂.val < m
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exfalso
          have hm1 := (e_z ⟨k₁.val - m, by omega⟩).2
          have hm2 := (e_nz ⟨k₂.val, h3⟩).2
          rw [← (Subtype.ext heq :
            (e_z ⟨k₁.val - m, by omega⟩).1 = (e_nz ⟨k₂.val, h3⟩).1)] at hm2
          simp only [S_nz, S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
          exact hm2 hm1
        · by_cases h4 : k₂.val < n - 1
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            have hv := congrArg Fin.val (e_z.injective (Subtype.ext (Subtype.ext heq)))
            simp only at hv; exact Fin.ext (by omega)
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            exact absurd heq (e_z ⟨k₁.val - m, by omega⟩).1.2
      · by_cases h3 : k₂.val < m
        · simp only [h1, h2, h3, ↓reduceDIte] at heq
          exact absurd heq.symm (e_nz ⟨k₂.val, h3⟩).1.2
        · by_cases h4 : k₂.val < n - 1
          · simp only [h1, h2, h3, h4, ↓reduceDIte] at heq
            exact absurd heq.symm (e_z ⟨k₂.val - m, by omega⟩).1.2
          · exact Fin.ext (by omega)
  let e : Fin n ≃ s := Equiv.ofBijective fwd
    ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, by rw [Fintype.card_fin, hcard]⟩)
  let b : Module.Basis (Fin n) K A := b₀.reindex e.symm
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb₀ (e i) (e j) (fun h ↦ hij (e.injective h))
  have hb_nz : ∀ i : Fin m, b ⟨i.val, by omega⟩ = b₀ (e_nz i).1.1 := fun i ↦ by
    simp [b, Module.Basis.reindex_apply, e, fwd, i.isLt]
  have he_last : e ⟨n - 1, by omega⟩ = i_last := by
    have h1 : ¬ (n - 1 < m) := by omega
    simp [e, fwd, h1]
  have hb_last : b ⟨n - 1, by omega⟩ = b₀ i_last := by
    simp [b, Module.Basis.reindex_apply, he_last]
  let lam : Fin m → Kˣ := fun i ↦ Units.mk0 (α₀ (e_nz i).1) fun h0 ↦ by
    have hmem := (e_nz i).2
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hc_eq_neg_sq, h0, zero_pow (by omega), neg_zero] at hmem; exact hmem rfl
  have hsq_formula :
      b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ =
        - ∑ i : Fin m, (lam i : K) ^ 2 • (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩) := by
    rw [hb_last, hlast_sq]
    have hpart : ∑ j : Rest, c_coeff j • (b₀ j.1 * b₀ j.1) =
        (∑ j ∈ S_nz, c_coeff j • (b₀ j.1 * b₀ j.1)) +
        (∑ j ∈ S_z, c_coeff j • (b₀ j.1 * b₀ j.1)) := by
      have hunion : S_nz ∪ S_z = Finset.univ := by
        ext j; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    rw [hpart, Finset.sum_eq_zero (s := S_z) (fun j hj ↦ by
      simp only [S_z, Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [hj, zero_smul]),
      add_zero, ← Finset.sum_coe_sort S_nz (fun j ↦ c_coeff j • (b₀ j.1 * b₀ j.1)),
      ← Equiv.sum_comp e_nz (fun j : S_nz ↦ c_coeff j.1 • (b₀ j.1.1 * b₀ j.1.1)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_nz i, hc_eq_neg_sq (e_nz i).1, neg_smul]; rfl
  have hli_b_other : LinearIndependent K
      (fun j : Fin (n - 1) ↦ b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) := by
    have hcomp : (fun j : Fin (n - 1) ↦ b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) =
        (fun r : Rest ↦ b₀ r.1 * b₀ r.1) ∘ fun j : Fin (n - 1) ↦ ⟨e ⟨j.val, by omega⟩, by
          intro heq
          have hinj := e.injective (heq.trans he_last.symm)
          have hval := congrArg Fin.val hinj; simp only at hval; omega⟩ := by
      ext j; simp [b, Module.Basis.reindex_apply]
    rw [hcomp]
    refine hli_other.comp _ fun j₁ j₂ heq ↦ Fin.ext ?_
    simpa using congrArg Fin.val (e.injective (congrArg Subtype.val heq))
  have hgen_nz : ∀ ε : Fin m → Bool, signedCombo hn' hm_le b lam ε ≠ 0 := fun ε h0 ↦ by
    have h1 := repr_signedCombo hn' hm_le b lam ε ⟨n - 1, by omega⟩
    rw [h0, map_zero, Finsupp.zero_apply] at h1; simp at h1
  have hgen_sq : ∀ ε : Fin m → Bool,
      signedCombo hn' hm_le b lam ε * signedCombo hn' hm_le b lam ε = 0 := by
    intro ε; rw [hb.mul_eq_sum_repr]
    have hsupp_eq :
        (∑ i ∈ (b.repr (signedCombo hn' hm_le b lam ε)).support,
          ((b.repr (signedCombo hn' hm_le b lam ε)) i *
            (b.repr (signedCombo hn' hm_le b lam ε)) i) • (b i * b i)) =
        ∑ i : Fin n,
          ((b.repr (signedCombo hn' hm_le b lam ε)) i *
            (b.repr (signedCombo hn' hm_le b lam ε)) i) • (b i * b i) :=
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hnx ↦ by
        simp [Finsupp.notMem_support_iff.mp hnx]
    rw [hsupp_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      repr_signedCombo hn' hm_le b lam ε ⟨n - 1, by omega⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, one_smul,
      hsq_formula, add_comm, add_eq_zero_iff_eq_neg, neg_neg]
    have hsub_eq : Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) =
        Finset.univ.image (fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n)) := by
      ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
        Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, trivial, rfl⟩,
        fun ⟨j, _, hj⟩ ↦ by omega⟩
    rw [hsub_eq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; simpa using this)),
      ← Finset.sum_subset
        (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
        (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_ne_last : (⟨i.val, by omega⟩ : Fin n).val ≠ n - 1 := by
        dsimp only; omega
      rw [repr_signedCombo hn' hm_le b lam ε ⟨i.val, by omega⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne_last)]
      simp only [i.isLt, ↓reduceDIte]
      cases ε i <;> simp [sq]
    · intro j _ hnj
      have hnot : ¬ (j.val < m) := fun hlt ↦
        hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hj_ne_last : (⟨j.val, by omega⟩ : Fin n).val ≠ n - 1 := by
        dsimp only; omega
      rw [repr_signedCombo hn' hm_le b lam ε ⟨j.val, by omega⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_last)]
      simp only [hnot, ↓reduceDIte, zero_mul, zero_smul]
  refine ⟨m, hm_le, b, lam, hb, hsq_formula,
    fun ε ↦ ⟨hgen_sq ε, finrank_span_singleton (hgen_nz ε)⟩, fun U hU ↦ ?_⟩
  obtain ⟨u, hu_ne, hu_sq, hu_span⟩ := exists_generator_mul_self_eq_zero_of_finrank_eq_one hsolv hU
  have hrel_u : ∀ j : Fin (n - 1),
      (b.repr u ⟨j.val, by omega⟩) ^ 2 -
        (if hj : j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 *
          (lam ⟨j.val, hj⟩ : K) ^ 2 else 0) = 0 := by
    have h0 : ∑ j : Fin (n - 1),
        ((b.repr u ⟨j.val, by omega⟩) ^ 2 -
          (if hj : j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 *
            (lam ⟨j.val, hj⟩ : K) ^ 2 else 0)) •
          (b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) = 0 := by
      rw [← hu_sq, hb.mul_eq_sum_repr]
      have hsupp_u :
          (∑ i ∈ (b.repr u).support, ((b.repr u) i * (b.repr u) i) • (b i * b i)) =
          ∑ i : Fin n, ((b.repr u) i * (b.repr u) i) • (b i * b i) :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hnx ↦ by
          simp [Finsupp.notMem_support_iff.mp hnx]
      rw [hsupp_u,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
        hsq_formula, smul_neg, Finset.smul_sum]
      have hsub_eq : Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) =
          Finset.univ.image (fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n)) := by
        ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
          Finset.mem_image]
        exact ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, trivial, rfl⟩,
          fun ⟨j, _, hj⟩ ↦ by omega⟩
      rw [hsub_eq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this))]
      have hm_sum : ∑ i : Fin m,
          ((b.repr u ⟨n - 1, by omega⟩ * b.repr u ⟨n - 1, by omega⟩) •
            ((lam i : K) ^ 2 • (b ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩))) =
          ∑ j : Fin (n - 1),
            (if hj : j.val < m then (b.repr u ⟨n - 1, by omega⟩) ^ 2 *
              (lam ⟨j.val, hj⟩ : K) ^ 2 else 0) •
              (b ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) := by
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
            have := congrArg Fin.val h; simpa using this))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [i.isLt, smul_smul, sq]
        · intro j _ hnj
          have hnot : ¬ (j.val < m) := fun hlt ↦
            hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
      rw [hm_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sub_smul]; ring_nf
    exact Fintype.linearIndependent_iff.mp hli_b_other _ h0
  have hu_last_ne : b.repr u ⟨n - 1, by omega⟩ ≠ 0 := by
    intro hlast0; refine hu_ne (b.repr.injective ?_); ext k; rw [map_zero, Finsupp.zero_apply]
    by_cases hk : k.val = n - 1
    · exact (Fin.ext hk : k = ⟨n - 1, by omega⟩) ▸ hlast0
    · have h0 := hrel_u ⟨k.val, by omega⟩
      have h0' : (b.repr u ⟨k.val, by omega⟩) ^ 2 = 0 := by simpa [hlast0] using h0
      exact mul_self_eq_zero.mp (by simpa [sq] using h0')
  let w := (b.repr u ⟨n - 1, by omega⟩)⁻¹ • u
  have hw_span : Submodule.span K {w} = Submodule.span K {u} :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hu_last_ne)) u
  have hw_last : b.repr w ⟨n - 1, by omega⟩ = 1 := by simp [w, inv_mul_cancel₀ hu_last_ne]
  let ε : Fin m → Bool := fun i ↦ decide (b.repr w ⟨i.val, by omega⟩ = (lam i : K))
  have hw_eq_gen : w = signedCombo hn' hm_le b lam ε := by
    apply b.repr.injective; ext k
    rw [repr_signedCombo hn' hm_le b lam ε k]
    by_cases hk_last : k.val = n - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_last h)]
      exact (Fin.ext hk_last : k = ⟨n - 1, by omega⟩) ▸ hw_last
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_last)]
      have hk_lt : k.val < n - 1 := by omega
      by_cases hk_m : k.val < m
      · simp only [hk_m, ↓reduceDIte]
        have hrel_i := hrel_u ⟨k.val, hk_lt⟩; simp only [hk_m, ↓reduceDIte, sub_eq_zero] at hrel_i
        have hsq_w : (b.repr w ⟨k.val, by omega⟩) ^ 2 = (lam ⟨k.val, hk_m⟩ : K) ^ 2 := by
          simp only [w, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_pow, hrel_i]
          field_simp [hu_last_ne]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_w with hpos | hneg
        · simp [ε, hpos]
        · have hne_pos : b.repr w ⟨k.val, by omega⟩ ≠ (lam ⟨k.val, hk_m⟩ : K) := by
            rw [hneg]; intro h_eq; apply (lam ⟨k.val, hk_m⟩).ne_zero
            have h2l : (2 : K) * (lam ⟨k.val, hk_m⟩ : K) = 0 := by linear_combination -h_eq
            exact (mul_eq_zero.mp h2l).resolve_left h2ne
          simp [ε, hneg]
      · simp only [hk_m, ↓reduceDIte]
        have hrel_k := hrel_u ⟨k.val, hk_lt⟩; simp only [hk_m, ↓reduceDIte, sub_zero] at hrel_k
        have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
        simp only [w, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero]
        right; rw [← hk_eq]; exact mul_self_eq_zero.mp (sq (b.repr u ⟨k.val, k.isLt⟩) ▸ hrel_k)
  refine ⟨ε, hu_span.trans (hw_span.symm.trans
    (congrArg (fun x ↦ Submodule.span K {x}) hw_eq_gen)), fun ε' hε' ↦ ?_⟩
  have hsp : Submodule.span K {signedCombo hn' hm_le b lam ε'} =
      Submodule.span K {signedCombo hn' hm_le b lam ε} :=
    hε'.symm.trans (hu_span.trans (hw_span.symm.trans
      (congrArg (fun x ↦ Submodule.span K {x}) hw_eq_gen)))
  rcases Submodule.mem_span_singleton.mp
    (hsp ▸ Submodule.mem_span_singleton_self (signedCombo hn' hm_le b lam ε')) with ⟨r, hr⟩
  have hr1 : r = 1 := by
    have hcoord := congrArg (fun x ↦ b.repr x ⟨n - 1, by omega⟩) hr
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, repr_signedCombo, repr_signedCombo] at hcoord
    simpa using hcoord
  rw [hr1, one_smul] at hr; ext i
  have hcoordi := congrArg (fun x ↦ b.repr x ⟨i.val, by omega⟩) hr
  have hi_ne_last : i.val ≠ n - 1 := by have := i.isLt; omega
  simp only [repr_signedCombo, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne_last),
    i.isLt, ↓reduceDIte] at hcoordi
  cases hε'i : ε' i <;> cases hεi : ε i <;>
    simp only [hε'i, hεi, Bool.false_eq_true, ↓reduceIte] at hcoordi ⊢
  · exfalso; apply (lam i).ne_zero
    exact (mul_eq_zero.mp (by linear_combination hcoordi : (2 : K) * (lam i : K) = 0)).resolve_left
      h2ne
  · exfalso; apply (lam i).ne_zero
    exact (mul_eq_zero.mp (by linear_combination -hcoordi : (2 : K) * (lam i : K) = 0)).resolve_left
      h2ne

/-- **Remark 3.3**: rescaling the first `m` basis vectors by `f_i = λ_i e_i`
yields a natural basis `f` with `f_n² = - (f_1² + ⋯ + f_m²)` and one-dimensional subalgebras
spanned by `± f_1 ± ⋯ ± f_m + f_n`. -/
theorem exists_normalized_basis_of_hasMaxSolvabilityIndex [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) (hn : 1 ≤ Module.finrank K A)
    (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A)
    (hmax : HasMaxSolvabilityIndex K A) :
    ∃ (m : ℕ) (hm : m ≤ Module.finrank K A - 1)
      (f : Module.Basis (Fin (Module.finrank K A)) K A),
      IsNaturalBasis f ∧
      f ⟨Module.finrank K A - 1, by omega⟩ * f ⟨Module.finrank K A - 1, by omega⟩ =
        - ∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩) ∧
      (∀ ε : Fin m → Bool,
        let v := (∑ i : Fin m,
          (if ε i then (1 : K) else -1) • f ⟨i.val, by omega⟩) +
          f ⟨Module.finrank K A - 1, by omega⟩
        v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1) ∧
      (∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
        ∃! ε : Fin m → Bool, U.toSubmodule = Submodule.span K
          {(∑ i : Fin m,
            (if ε i then (1 : K) else -1) • f ⟨i.val, by omega⟩) +
            f ⟨Module.finrank K A - 1, by omega⟩}) := by
  obtain ⟨m, hm, b, lam, hb, hsq, hgen, huniq⟩ :=
    exists_basis_and_oneDimSubalgebras_of_hasMaxSolvabilityIndex hchar hn hEvo hsolv hmax
  let n := Module.finrank K A
  let u : Fin n → Kˣ := fun j ↦ if hj : j.val < m then lam ⟨j.val, hj⟩ else 1
  let f : Module.Basis (Fin n) K A := b.unitsSMul u
  have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
    dsimp only [f]
    rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
      smul_mul_assoc, mul_smul_comm, hb i j hij, smul_zero, smul_zero]
  have hf_lt : ∀ i : Fin m, f ⟨i.val, by omega⟩ = (lam i : K) • b ⟨i.val, by omega⟩ := fun i ↦ by
    dsimp only [f]
    rw [Module.Basis.unitsSMul_apply]
    dsimp only [u]
    simp only [i.isLt, ↓reduceDIte]
    rfl
  have hf_last : f ⟨n - 1, by omega⟩ = b ⟨n - 1, by omega⟩ := by
    have hnot : ¬ (n - 1 < m) := by omega
    dsimp only [f]
    rw [Module.Basis.unitsSMul_apply]
    dsimp only [u]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), one_smul]
  have hcombo : ∀ ε : Fin m → Bool,
      ((∑ i : Fin m, (if ε i then (1 : K) else -1) • f ⟨i.val, by omega⟩) + f ⟨n - 1, by omega⟩) =
      ((∑ i : Fin m, (if ε i then (lam i : K) else -(lam i : K)) • b ⟨i.val, by omega⟩) +
        b ⟨n - 1, by omega⟩) := fun ε ↦ by
    rw [hf_last]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hf_lt i, smul_smul]; cases ε i <;> simp
  refine ⟨m, hm, f, hf_nat, ?_, fun ε ↦ ?_, fun U hU ↦ ?_⟩
  · dsimp only [n] at hf_last hcombo ⊢
    rw [hf_last, hsq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_lt i, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  · dsimp only [n] at hcombo ⊢
    rw [hcombo ε]; exact hgen ε
  · obtain ⟨ε, hε, hε_uniq⟩ := huniq U hU
    dsimp only [n] at hcombo ⊢
    exact ⟨ε, by dsimp only; rw [hcombo ε]; exact hε,
      fun ε' hε' ↦ hε_uniq ε' (by dsimp only at hε' ⊢; rw [← hcombo ε']; exact hε')⟩

end Proposition32


end Papers.arxiv_2502_05619
end
