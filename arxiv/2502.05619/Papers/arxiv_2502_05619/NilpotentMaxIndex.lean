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

public import Papers.arxiv_2502_05619.MaxIndexSolvable
import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Constructions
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


/-! ### 3. Maximum nilpotency index and Corollary 3.4 -/

section NilpotentMaxIndex
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every finite-dimensional nilpotent evolution algebra `A` over a field `K` (`1 ≤ dim A`) has
nilpotency index at most `2^(dim A - 1) + 1` (`[CGOT_13, Thm. 4.5]`). -/
theorem nilpotencyIndex_le_two_pow [FiniteDimensional K A]
    (hn : 1 ≤ Module.finrank K A) (hEvo : IsEvolutionAlgebra K A) {m : ℕ}
    (hm : IsNilpotentOfIndex K A m) : m ≤ 2 ^ (Module.finrank K A - 1) + 1 := by
  obtain ⟨s, b, hb⟩ := hEvo
  have := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank K A := (Module.finrank_eq_card_basis b).symm
  have hm1 : 1 ≤ m := Nat.le_of_lt hm.1
  have hpow1 : 1 ≤ 2 ^ (Module.finrank K A - 1) := Nat.one_le_two_pow
  have hbot : lowerPower K A (2 ^ (Module.finrank K A - 1) + 1) = ⊥ := by
    rw [← hcard]; exact lowerPower_eq_bot_of_isNilpotent b hb ⟨m, by omega, hm.2.1⟩ (by omega)
  by_contra hgt; push Not at hgt
  exact hm.2.2 (le_bot_iff.mp (hbot ▸ lowerPower_antitone K A (by omega) (by omega)))

variable (K A) in
/-- A non-associative `K`-algebra `A` has *maximum index of nilpotency* if it is nilpotent of
index `2^(Module.finrank K A - 1) + 1`. -/
@[expose] def HasMaxNilpotencyIndex : Prop :=
  IsNilpotentOfIndex K A (2 ^ (Module.finrank K A - 1) + 1)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem hasMaxNilpotencyIndex_def :
    HasMaxNilpotencyIndex K A = IsNilpotentOfIndex K A (2 ^ (Module.finrank K A - 1) + 1) := rfl

omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp, grind =] theorem hasMaxNilpotencyIndex_iff :
    HasMaxNilpotencyIndex K A ↔ IsNilpotentOfIndex K A (2 ^ (Module.finrank K A - 1) + 1) := Iff.rfl

private def tailSubmodule {n : ℕ} (b : Module.Basis (Fin n) K A) (k : ℕ) : Submodule K A :=
  Submodule.span K {x : A | ∃ j : Fin n, k ≤ j.val ∧ x = b j}

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem basis_mem_tailSubmodule {n : ℕ} (b : Module.Basis (Fin n) K A)
    {k : ℕ} {j : Fin n} (hkj : k ≤ j.val) : b j ∈ tailSubmodule b k :=
  Submodule.subset_span ⟨j, hkj, rfl⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem tailSubmodule_zero {n : ℕ} (b : Module.Basis (Fin n) K A) :
    tailSubmodule b 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_; rw [← b.sum_repr x]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (basis_mem_tailSubmodule b (Nat.zero_le _))

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem tailSubmodule_eq_bot_of_le {n : ℕ} (b : Module.Basis (Fin n) K A)
    {k : ℕ} (hk : n ≤ k) : tailSubmodule b k = ⊥ :=
  eq_bot_iff.mpr (Submodule.span_le.mpr fun _ ⟨_, hj, _⟩ ↦ by omega)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem mem_tailSubmodule_iff {n : ℕ} (b : Module.Basis (Fin n) K A)
    (k : ℕ) (x : A) : x ∈ tailSubmodule b k ↔ ∀ j : Fin n, j.val < k → b.repr x j = 0 := by
  refine ⟨fun hx j hj ↦ (Submodule.span_le.mpr fun _ ⟨l, hl, h_eq⟩ ↦ by
    subst h_eq
    change (b.coord j) (b l) = 0
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
    intro h; have := congrArg Fin.val h; omega : tailSubmodule b k ≤ LinearMap.ker (b.coord j)) hx,
    fun h0 ↦ ?_⟩
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hjk : k ≤ j.val
  · exact Submodule.smul_mem _ _ (basis_mem_tailSubmodule b hjk)
  · rw [h0 j (by omega), zero_smul]; exact Submodule.zero_mem _

private theorem mulSubmodule_tailSubmodule_le {n : ℕ} (b : Module.Basis (Fin n) K A)
    (hb : IsNaturalBasis b) (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (k₁ k₂ : ℕ) :
    mulSubmodule K (tailSubmodule b k₁) (tailSubmodule b k₂) ≤
      tailSubmodule b (max k₁ k₂ + 1) := by
  rw [mulSubmodule_le_iff]; intro x hx y hy; rw [hb.mul_eq_sum_repr]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi1 : i.val < k₁
  · rw [(mem_tailSubmodule_iff b k₁ x).mp hx i hi1, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  · by_cases hi2 : i.val < k₂
    · rw [(mem_tailSubmodule_iff b k₂ y).mp hy i hi2, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [mul_self_eq_sum_structureMatrix b i]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hji : j ≤ i
      · rw [hup i j hji, zero_smul]; exact Submodule.zero_mem _
      · have hgt : i.val < j.val := lt_of_not_ge hji
        exact Submodule.smul_mem _ _ (basis_mem_tailSubmodule b (by omega))

private theorem derivedSeries_le_tailSubmodule {n : ℕ} (b : Module.Basis (Fin n) K A)
    (hb : IsNaturalBasis b) (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (k : ℕ) : derivedSeries K A k ≤ tailSubmodule b k := by
  induction k with
  | zero => rw [derivedSeries_zero, tailSubmodule_zero]
  | succ k ih =>
    rw [derivedSeries_succ]
    refine le_trans (mulSubmodule_mono ih ih) ?_
    simpa [Nat.max_self] using mulSubmodule_tailSubmodule_le b hb hup k k

private theorem lowerPower_two_pow_le_tailSubmodule {n : ℕ} (b : Module.Basis (Fin n) K A)
    (hb : IsNaturalBasis b) (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (r : ℕ) : lowerPower K A (2 ^ r) ≤ tailSubmodule b r := by
  induction r with
  | zero => rw [pow_zero, lowerPower_one, tailSubmodule_zero]
  | succ r ih =>
    have hpow2 : 2 ≤ 2 ^ (r + 1) := by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
    rw [lowerPower_eq_iSup K A hpow2]; refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    by_cases hir : 2 ^ r ≤ i
    · refine le_trans (mulSubmodule_mono (le_trans (lowerPower_antitone K A (by omega) hir) ih)
        (tailSubmodule_zero b ▸ le_top)) ?_
      simpa [Nat.max_zero] using mulSubmodule_tailSubmodule_le b hb hup r 0
    · have hjr : 2 ^ r ≤ 2 ^ (r + 1) - i := by
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      refine le_trans (mulSubmodule_mono (tailSubmodule_zero b ▸ le_top)
        (le_trans (lowerPower_antitone K A (by omega) hjr) ih)) ?_
      simpa [Nat.zero_max] using mulSubmodule_tailSubmodule_le b hb hup 0 r

private theorem exists_diag_witness_of_superdiag_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (hsup : ∀ i : Fin (n - 1),
      structureMatrix b ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ≠ 0)
    {S : ℕ → Submodule K A} (hS0 : b ⟨0, hn⟩ ∈ S 0)
    (hS_mul : ∀ r : ℕ, ∀ z ∈ S r, z * z ∈ S (r + 1)) :
    ∀ (r : ℕ) (hr : r < n), ∃ z ∈ S r, b.repr z ⟨r, hr⟩ ≠ 0 ∧ z ∈ tailSubmodule b r := by
  intro r; induction r with
  | zero =>
    intro hr
    exact ⟨b ⟨0, hn⟩, hS0, by simp [b.repr_self], basis_mem_tailSubmodule b (Nat.zero_le _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨z, hz_mem, hz_r, hz_tail⟩ := ih (by omega)
    refine ⟨z * z, hS_mul r z hz_mem, ?_, ?_⟩
    · have hsum_app : ∀ s : Finset (Fin n),
          (∑ l ∈ s, b.repr ((b.repr z l * b.repr z l) • (b l * b l))) ⟨r + 1, hr⟩ =
          ∑ l ∈ s, (b.repr ((b.repr z l * b.repr z l) • (b l * b l))) ⟨r + 1, hr⟩ := fun s ↦
        Finset.induction_on s (by simp) fun a s ha _ ↦ by
          simp [Finset.sum_insert ha, Finsupp.add_apply]
      rw [hb.mul_eq_sum_repr, map_sum, hsum_app, Finset.sum_eq_single (⟨r, by omega⟩ : Fin n)]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply]
        exact mul_ne_zero (mul_ne_zero hz_r hz_r) (hsup ⟨r, by omega⟩)
      · intro l _ hlr
        by_cases hlt : l.val < r
        · rw [(mem_tailSubmodule_iff b r z).mp hz_tail l hlt, zero_mul, zero_smul, map_zero,
            Finsupp.zero_apply]
        · have hgt : r < l.val := by have : l.val ≠ r := fun heq ↦ hlr (Fin.ext heq); omega
          have hsum_app2 : ∀ s : Finset (Fin n),
              (∑ m ∈ s, b.repr (structureMatrix b l m • b m)) ⟨r + 1, hr⟩ =
              ∑ m ∈ s, (b.repr (structureMatrix b l m • b m)) ⟨r + 1, hr⟩ := fun s ↦
            Finset.induction_on s (by simp) fun a s ha _ ↦ by
              simp [Finset.sum_insert ha, Finsupp.add_apply]
          rw [mul_self_eq_sum_structureMatrix b l, map_smul, map_sum, Finsupp.smul_apply,
            hsum_app2, Finset.sum_eq_zero, smul_zero]
          intro m _; rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
          by_cases hm : m = ⟨r + 1, hr⟩
          · subst hm; rw [hup l _ (Fin.le_def.mpr (by simp; omega)), zero_mul]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hm), mul_zero]
      · intro hni; exact (hni (Finsupp.mem_support_iff.mpr hz_r)).elim
    · have hle' := mulSubmodule_tailSubmodule_le b hb hup r r; rw [Nat.max_self] at hle'
      exact hle' (mul_mem_mulSubmodule hz_tail hz_tail)

private theorem mulSubmodule_tail_zero_le_skip {n : ℕ} (b : Module.Basis (Fin n) K A)
    (hb : IsNaturalBasis b) (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (r : ℕ) (hr : r < n - 1)
    (hzero : structureMatrix b ⟨r, by omega⟩ ⟨r + 1, by omega⟩ = 0) :
    mulSubmodule K (tailSubmodule b r) (tailSubmodule b 0) ≤ tailSubmodule b (r + 2) := by
  rw [mulSubmodule_le_iff]; intro x hx y _; rw [hb.mul_eq_sum_repr]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hlr : l.val < r
  · rw [(mem_tailSubmodule_iff b r x).mp hx l hlr, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  · by_cases hl_eq : l.val = r
    · refine Submodule.smul_mem _ _ ?_; rw [mul_self_eq_sum_structureMatrix b l]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      by_cases hml : m ≤ l
      · rw [hup l m hml, zero_smul]; exact Submodule.zero_mem _
      · by_cases hm1 : m.val = r + 1
        · have hst_eq :
              structureMatrix b l m = structureMatrix b ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
            congr 1
            · exact Fin.ext hl_eq
            · exact Fin.ext hm1
          rw [hst_eq.trans hzero, zero_smul]; exact Submodule.zero_mem _
        · have : l.val < m.val := lt_of_not_ge hml
          exact Submodule.smul_mem _ _ (basis_mem_tailSubmodule b (by omega))
    · refine Submodule.smul_mem _ _ ?_; rw [mul_self_eq_sum_structureMatrix b l]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      by_cases hml : m ≤ l
      · rw [hup l m hml, zero_smul]; exact Submodule.zero_mem _
      · have : l.val < m.val := lt_of_not_ge hml
        exact Submodule.smul_mem _ _ (basis_mem_tailSubmodule b (by omega))

/-- **`[CGOT_13, Theorem 4.5]`**: for an `n`-dimensional (`1 ≤ n`) evolution algebra `A` with
natural basis `b : Module.Basis (Fin n) K A` whose structure matrix is strictly upper triangular,
`A` has maximum index of nilpotency (`2^(n - 1) + 1`) if and only if every superdiagonal entry
`structureMatrix b ⟨i, _⟩ ⟨i + 1, _⟩` is nonzero. -/
theorem hasMaxNilpotencyIndex_iff_superdiag_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) :
    HasMaxNilpotencyIndex K A ↔
      ∀ i : Fin (n - 1), structureMatrix b ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ≠ 0 := by
  have hcard : Module.finrank K A = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hnil : IsNilpotent K A := by
    rw [isNilpotent_iff_exists_strictlyUpperTriangular b hb]
    exact ⟨finCongr (Fintype.card_fin n).symm,
      fun i j hij ↦ by by_contra hle; exact hij (hup i j (le_of_not_gt hle))⟩
  constructor
  · intro hmax i hzero
    have hshift : ∀ r : ℕ, i.val < r → lowerPower K A (2 ^ r) ≤ tailSubmodule b (r + 1) := by
      intro r; induction r with
      | zero => omega
      | succ r ih =>
        intro hr
        have hpow2 : 2 ≤ 2 ^ (r + 1) := by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
        rw [lowerPower_eq_iSup K A hpow2]; refine iSup₂_le fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        by_cases hri : r = i.val
        · subst hri; have hbase := mulSubmodule_tail_zero_le_skip b hb hup i.val i.isLt hzero
          by_cases hjr : 2 ^ i.val ≤ j
          · exact le_trans (mulSubmodule_mono (le_trans (lowerPower_antitone K A (by omega) hjr)
              (lowerPower_two_pow_le_tailSubmodule b hb hup i.val))
              (tailSubmodule_zero b ▸ le_top)) hbase
          · have hjr' : 2 ^ i.val ≤ 2 ^ (i.val + 1) - j := by
              have : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by ring
              omega
            refine le_trans (mulSubmodule_mono (tailSubmodule_zero b ▸ le_top)
              (le_trans (lowerPower_antitone K A (by omega) hjr')
                (lowerPower_two_pow_le_tailSubmodule b hb hup i.val))) ?_
            rw [mulSubmodule_le_iff]; intro x hx y hy; rw [hb.comm]
            exact mulSubmodule_le_iff.mp hbase y hy x hx
        · by_cases hjr : 2 ^ r ≤ j
          · refine le_trans (mulSubmodule_mono
              (le_trans (lowerPower_antitone K A (by omega) hjr) (ih (by omega)))
              (tailSubmodule_zero b ▸ le_top)) ?_
            simpa [Nat.max_zero] using mulSubmodule_tailSubmodule_le b hb hup (r + 1) 0
          · have hjr' : 2 ^ r ≤ 2 ^ (r + 1) - j := by
              have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
              omega
            refine le_trans (mulSubmodule_mono (tailSubmodule_zero b ▸ le_top)
              (le_trans (lowerPower_antitone K A (by omega) hjr') (ih (by omega)))) ?_
            simpa [Nat.zero_max] using mulSubmodule_tailSubmodule_le b hb hup 0 (r + 1)
    have hle_bot := hshift (n - 1) i.isLt
    rw [tailSubmodule_eq_bot_of_le b (by omega)] at hle_bot
    have hne := hmax.2.2; rw [hcard, Nat.add_sub_cancel] at hne
    exact hne (le_bot_iff.mp hle_bot)
  · intro hsup
    obtain ⟨z, hz_mem, hz_ne, _⟩ := exists_diag_witness_of_superdiag_ne_zero hn b hb hup hsup
      (S := fun r ↦ lowerPower K A (2 ^ r))
      (by rw [pow_zero, lowerPower_one]; exact Submodule.mem_top)
      (fun r z hz ↦ by
        have h2pow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by ring
        rw [← h2pow]; exact mul_mem_lowerPower Nat.one_le_two_pow Nat.one_le_two_pow hz hz)
      (n - 1) (by omega)
    have hbot : lowerPower K A (2 ^ (n - 1) + 1) = ⊥ := by
      have h := lowerPower_eq_bot_of_isNilpotent b hb hnil (by rw [Fintype.card_fin]; omega)
      rwa [Fintype.card_fin] at h
    rw [hasMaxNilpotencyIndex_iff, isNilpotentOfIndex_iff, hcard, Nat.add_sub_cancel]
    refine ⟨by have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega, hbot, fun hbot' ↦ ?_⟩
    rw [hbot', Submodule.mem_bot] at hz_mem
    exact hz_ne (by rw [hz_mem, map_zero, Finsupp.zero_apply])

/-- **`[CGOT_13, Proposition 4.2 & Theorem 4.5]`**: for an `n`-dimensional (`1 ≤ n`) evolution
algebra `A` with strictly upper triangular structure matrix, `A` has maximum index of solvability
(`n + 1`) if and only if every superdiagonal entry `structureMatrix b ⟨i, _⟩ ⟨i + 1, _⟩` is
nonzero. -/
theorem hasMaxSolvabilityIndex_iff_superdiag_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) :
    HasMaxSolvabilityIndex K A ↔
      ∀ i : Fin (n - 1), structureMatrix b ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ≠ 0 := by
  have hcard : Module.finrank K A = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  constructor
  · intro hmax i hzero
    have hshift : ∀ r : ℕ, i.val < r → derivedSeries K A r ≤ tailSubmodule b (r + 1) := by
      intro r; induction r with
      | zero => omega
      | succ r ih =>
        intro hr; rw [derivedSeries_succ]
        by_cases hri : r = i.val
        · rw [hri]
          exact le_trans (mulSubmodule_mono (derivedSeries_le_tailSubmodule b hb hup i.val)
            (le_trans (derivedSeries_le_tailSubmodule b hb hup i.val)
              (tailSubmodule_zero b ▸ le_top)))
            (mulSubmodule_tail_zero_le_skip b hb hup i.val i.isLt hzero)
        · refine le_trans (mulSubmodule_mono (ih (by omega)) (ih (by omega))) ?_
          simpa [Nat.max_self] using mulSubmodule_tailSubmodule_le b hb hup (r + 1) (r + 1)
    have hle_bot := hshift (n - 1) i.isLt
    rw [tailSubmodule_eq_bot_of_le b (by omega)] at hle_bot
    have hne := hmax.2.2 (by omega); rw [hcard, show n + 1 - 2 = n - 1 by omega] at hne
    exact hne (le_bot_iff.mp hle_bot)
  · intro hsup
    obtain ⟨z, hz_mem, hz_ne, _⟩ :=
      exists_diag_witness_of_superdiag_ne_zero hn b hb hup hsup
        (S := derivedSeries K A) (by rw [derivedSeries_zero]; exact Submodule.mem_top)
        (fun r z hz ↦ by rw [derivedSeries_succ]; exact mul_mem_mulSubmodule hz hz)
        (n - 1) (by omega)
    have hbot : derivedSeries K A n = ⊥ :=
      le_bot_iff.mp
        (tailSubmodule_eq_bot_of_le b le_rfl ▸ derivedSeries_le_tailSubmodule b hb hup n)
    rw [hasMaxSolvabilityIndex_iff, isSolvableOfIndex_iff, hcard, Nat.add_sub_cancel,
      show n + 1 - 2 = n - 1 by omega]
    refine ⟨by omega, hbot, fun _ hbot' ↦ ?_⟩
    rw [hbot', Submodule.mem_bot] at hz_mem
    exact hz_ne (by rw [hz_mem, map_zero, Finsupp.zero_apply])

/-- **`[CGOT_13, Proposition 4.2]`**: in an `n`-dimensional (`1 ≤ n`) nilpotent evolution algebra
over a field `K`, maximum index of nilpotency (`2^(n - 1) + 1`) is equivalent to maximum index of
solvability (`n + 1`). -/
theorem hasMaxNilpotencyIndex_iff_hasMaxSolvabilityIndex_of_isNilpotent [FiniteDimensional K A]
    (hn : 1 ≤ Module.finrank K A) (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A) :
    HasMaxNilpotencyIndex K A ↔ HasMaxSolvabilityIndex K A := by
  obtain ⟨s, b₀, hb₀⟩ := hEvo
  have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank K A := (Module.finrank_eq_card_basis b₀).symm
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₀ hb₀).mp hnil
  let b : Module.Basis (Fin (Module.finrank K A)) K A := b₀.reindex (e.trans (finCongr hcard))
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij ((e.trans (finCongr hcard)).symm.injective h)
  have hup : ∀ i j : Fin (Module.finrank K A), j ≤ i → structureMatrix b i j = 0 := by
    intro i j hji; by_contra hne
    have hlt := he ((e.trans (finCongr hcard)).symm i) ((e.trans (finCongr hcard)).symm j)
      (by simpa [b, structureMatrix_apply] using hne)
    have hlt' : i < j := by
      have : (e.trans (finCongr hcard)) ((e.trans (finCongr hcard)).symm i) <
          (e.trans (finCongr hcard)) ((e.trans (finCongr hcard)).symm j) := hlt
      simpa using this
    exact not_lt_of_ge hji hlt'
  exact (hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup).trans
    (hasMaxSolvabilityIndex_iff_superdiag_ne_zero hn b hb hup).symm

/-- **Corollary 3.4**: in an `n`-dimensional (`1 ≤ n`) nilpotent
evolution algebra `A` with maximum index of nilpotency and natural basis `b : Module.Basis (Fin n)
K A` whose structure matrix is strictly upper triangular, every nonzero subalgebra `U ≠ ⊥` equals
`span_K {b j | k ≤ j}` for some `k : Fin n`. -/
theorem subalgebra_eq_span_tail_of_hasMaxNilpotencyIndex {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (hmax : HasMaxNilpotencyIndex K A) {U : NonUnitalSubalgebra K A} (hU : U ≠ ⊥) :
    ∃ k : Fin n, U.toSubmodule = Submodule.span K {x : A | ∃ j : Fin n, k ≤ j ∧ x = b j} := by
  have hsup := (hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup).mp hmax
  have hplenary : ∀ (k : Fin n) (u : A), b.repr u k ≠ 0 → u ∈ tailSubmodule b k.val →
      ∀ (d : ℕ) (hd : k.val + d < n),
        b.repr (plenaryPow u (d + 1)) ⟨k.val + d, hd⟩ ≠ 0 ∧
          plenaryPow u (d + 1) ∈ tailSubmodule b (k.val + d) := by
    intro k u huk hu_tail d; induction d with
    | zero => intro hd; rw [plenaryPow_one]; exact ⟨huk, hu_tail⟩
    | succ d ih =>
      intro hd; obtain ⟨hz_r, hz_tail⟩ := ih (by omega)
      have hpow : plenaryPow u (d + 2) = plenaryPow u (d + 1) * plenaryPow u (d + 1) := rfl
      rw [hpow]; refine ⟨?_, ?_⟩
      · have hsum_app : ∀ s : Finset (Fin n),
            (∑ l ∈ s, b.repr ((b.repr (plenaryPow u (d + 1)) l *
              b.repr (plenaryPow u (d + 1)) l) • (b l * b l))) ⟨k.val + (d + 1), hd⟩ =
            ∑ l ∈ s, (b.repr ((b.repr (plenaryPow u (d + 1)) l *
              b.repr (plenaryPow u (d + 1)) l) • (b l * b l))) ⟨k.val + (d + 1), hd⟩ := fun s ↦
          Finset.induction_on s (by simp) fun a s ha _ ↦ by
            simp [Finset.sum_insert ha, Finsupp.add_apply]
        rw [hb.mul_eq_sum_repr, map_sum, hsum_app,
          Finset.sum_eq_single (⟨k.val + d, by omega⟩ : Fin n)]
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply]
          exact mul_ne_zero (mul_ne_zero hz_r hz_r) (hsup ⟨k.val + d, by omega⟩)
        · intro l _ hlr
          by_cases hlt : l.val < k.val + d
          · rw [(mem_tailSubmodule_iff b (k.val + d) _).mp hz_tail l hlt,
              zero_mul, zero_smul, map_zero, Finsupp.zero_apply]
          · have hgt : k.val + d < l.val := by
              have : l.val ≠ k.val + d := fun heq ↦ hlr (Fin.ext heq); omega
            have hsum_app2 : ∀ s : Finset (Fin n),
                (∑ m ∈ s, b.repr (structureMatrix b l m • b m)) ⟨k.val + (d + 1), hd⟩ =
                ∑ m ∈ s, (b.repr (structureMatrix b l m • b m)) ⟨k.val + (d + 1), hd⟩ := fun s ↦
              Finset.induction_on s (by simp) fun a s ha _ ↦ by
                simp [Finset.sum_insert ha, Finsupp.add_apply]
            rw [mul_self_eq_sum_structureMatrix b l, map_smul, map_sum, Finsupp.smul_apply,
              hsum_app2, Finset.sum_eq_zero, smul_zero]
            intro m _; rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
            by_cases hm : m = ⟨k.val + (d + 1), hd⟩
            · subst hm; rw [hup l _ (Fin.le_def.mpr (by simp; omega)), zero_mul]
            · rw [Finsupp.single_eq_of_ne (Ne.symm hm), mul_zero]
        · intro hni; exact (hni (Finsupp.mem_support_iff.mpr hz_r)).elim
      · have hle' := mulSubmodule_tailSubmodule_le b hb hup (k.val + d) (k.val + d)
        rw [Nat.max_self] at hle'; exact hle' (mul_mem_mulSubmodule hz_tail hz_tail)
  have hplenary_mem : ∀ (u : A), u ∈ U → ∀ d : ℕ, plenaryPow u (d + 1) ∈ U := fun u hu d ↦ by
    induction d with
    | zero => exact hu
    | succ d ih =>
      have hpow : plenaryPow u (d + 2) = plenaryPow u (d + 1) * plenaryPow u (d + 1) := rfl
      rw [hpow]; exact U.mul_mem ih ih
  have htail_le_of_min : ∀ (k : Fin n) (u : A), u ∈ U → b.repr u k ≠ 0 →
      u ∈ tailSubmodule b k.val → tailSubmodule b k.val ≤ U.toSubmodule := by
    intro k u hu huk hu_tail
    have hbasis_mem : ∀ (r : ℕ) (hr : n - 1 - r ≥ k.val), b ⟨n - 1 - r, by omega⟩ ∈ U := by
      intro r; induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        rcases r with _ | r₁
        · obtain ⟨hc_ne, hz_tail⟩ := hplenary k u huk hu_tail (n - 1 - k.val) (by omega)
          have hidx : (⟨k.val + (n - 1 - k.val), by omega⟩ : Fin n) = ⟨n - 1 - 0, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx] at hc_ne
          let z := plenaryPow u ((n - 1 - k.val) + 1)
          have hvec : z = b.repr z ⟨n - 1 - 0, by omega⟩ • b ⟨n - 1 - 0, by omega⟩ := by
            apply b.repr.injective; ext j
            rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
            by_cases hj : j = ⟨n - 1 - 0, by omega⟩
            · subst hj; simp
            · have hlt : j.val < k.val + (n - 1 - k.val) := by
                have : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext (by simp; omega)); omega
              rw [(mem_tailSubmodule_iff b _ z).mp hz_tail j hlt,
                Finsupp.single_eq_of_ne hj, mul_zero]
          have hsmul_mem : b.repr z ⟨n - 1 - 0, by omega⟩ • b ⟨n - 1 - 0, by omega⟩ ∈ U :=
            hvec ▸ hplenary_mem u hu (n - 1 - k.val)
          have hres := U.smul_mem (b.repr z ⟨n - 1 - 0, by omega⟩)⁻¹ hsmul_mem
          rwa [inv_smul_smul₀ hc_ne] at hres
        · let j₀ : Fin n := ⟨n - 1 - (r₁ + 1), by omega⟩
          obtain ⟨hc_ne, hz_tail⟩ := hplenary k u huk hu_tail (j₀.val - k.val) (by simp [j₀]; omega)
          have hidx : (⟨k.val + (j₀.val - k.val), by simp [j₀]; omega⟩ : Fin n) = j₀ :=
            Fin.ext (by simp [j₀]; omega)
          rw [hidx] at hc_ne
          let z := plenaryPow u ((j₀.val - k.val) + 1)
          have hz_in_U : z ∈ U := hplenary_mem u hu (j₀.val - k.val)
          let rem := ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ j₀.val < m.val), b.repr z m • b m
          have hrem_mem : rem ∈ U := by
            refine Submodule.sum_mem U.toSubmodule fun m hm ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀] at hm
            let r' := n - 1 - m.val
            have hm_mem : b m ∈ U := by
              rw [show m = ⟨n - 1 - r', by omega⟩ from Fin.ext (by simp [r']; omega)]
              exact ih r' (by omega) (by omega)
            exact U.smul_mem _ hm_mem
          have hz_decomp : z = b.repr z j₀ • b j₀ + rem := by
            conv_lhs => rw [← b.sum_repr z]
            have huniv : Finset.univ =
                insert j₀ (Finset.univ.filter (fun m : Fin n ↦ j₀.val < m.val)) ∪
                Finset.univ.filter (fun m : Fin n ↦ m.val < j₀.val) := by
              ext m; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
                Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
            rw [huniv, Finset.sum_union, Finset.sum_insert, add_assoc]
            · have hlt0 : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.val < j₀.val),
                  b.repr z m • b m = 0 := by
                refine Finset.sum_eq_zero fun m hm ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                have hlt' : m.val < k.val + (j₀.val - k.val) := by simp [j₀] at hm ⊢; omega
                rw [(mem_tailSubmodule_iff b _ z).mp hz_tail m hlt', zero_smul]
              rw [hlt0, add_zero]
            · simp
            · rw [Finset.disjoint_left]; intro m hm1 hm2
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.ext_iff] at hm1 hm2; omega
          have hsmul_mem : b.repr z j₀ • b j₀ ∈ U := by
            have hsub : b.repr z j₀ • b j₀ = z - rem := eq_sub_of_add_eq hz_decomp.symm
            rw [hsub]; exact U.sub_mem hz_in_U hrem_mem
          have hres := U.smul_mem (b.repr z j₀)⁻¹ hsmul_mem
          rwa [inv_smul_smul₀ hc_ne] at hres
    exact Submodule.span_le.mpr fun _ ⟨j, hj, hy⟩ ↦
      hy ▸ (show j = ⟨n - 1 - (n - 1 - j.val), by omega⟩ from Fin.ext (by simp; omega)) ▸
        hbasis_mem (n - 1 - j.val) (by omega)
  have hsupp_ne : (submoduleSupport b U.toSubmodule).Nonempty := by
    obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
      by_contra h0; push Not at h0
      exact hU (le_bot_iff.mp fun x hx ↦ NonUnitalAlgebra.mem_bot.mpr (h0 x hx))
    obtain ⟨i, hi⟩ := (support_nonempty_iff (b := b)).mpr hu0
    exact ⟨i, mem_submoduleSupport_iff.mpr ⟨u, huU, hi⟩⟩
  let k₀ : Fin n := (submoduleSupport b U.toSubmodule).min' hsupp_ne
  have hk₀_le : ∀ x ∈ U, ∀ j : Fin n, b.repr x j ≠ 0 → k₀ ≤ j := fun x hx j hj ↦
    Finset.min'_le _ j (mem_submoduleSupport_iff.mpr ⟨x, hx, mem_support_iff.mpr hj⟩)
  obtain ⟨u₀, hu₀U, hu₀k₀⟩ :=
    mem_submoduleSupport_iff.mp (Finset.min'_mem (submoduleSupport b U.toSubmodule) hsupp_ne)
  have hu₀_tail : u₀ ∈ tailSubmodule b k₀.val := by
    rw [mem_tailSubmodule_iff]; intro j hj
    by_contra hne; exact not_lt_of_ge (hk₀_le u₀ hu₀U j hne) hj
  refine ⟨k₀, le_antisymm ?_ ?_⟩
  · intro x hx; simp only [Fin.le_def]
    exact (mem_tailSubmodule_iff b k₀.val x).mpr fun j hj ↦ by
      by_contra hne; exact not_lt_of_ge (hk₀_le x hx j hne) hj
  · exact le_trans
      (Submodule.span_le.mpr fun _ ⟨j, hj, hy⟩ ↦ hy ▸ basis_mem_tailSubmodule b hj)
      (htail_le_of_min k₀ u₀ hu₀U (mem_support_iff.mp hu₀k₀) hu₀_tail)

end NilpotentMaxIndex

/-! ### 4. Lemma 3.5 and Lemma 3.6 -/

section Lemmas35And36
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem derivedSeries_succ_le (m : ℕ) :
    derivedSeries K A (m + 1) ≤ derivedSeries K A m := by
  induction m with
  | zero => rw [derivedSeries_zero]; exact le_top
  | succ m ih =>
    rw [derivedSeries_succ, derivedSeries_succ]
    exact mulSubmodule_mono ih ih

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem derivedSeries_antitone_local {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    derivedSeries K A k₂ ≤ derivedSeries K A k₁ :=
  Nat.le_induction le_rfl (fun m _ ih ↦ le_trans (derivedSeries_succ_le m) ih) k₂ h

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem squareSubmodule_lt_top_of_isSolvable (hsolv : IsSolvable K A) [Nontrivial A] :
    squareSubmodule K A < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hall : ∀ k : ℕ, derivedSeries K A k = ⊤ := by
    intro k; induction k with
    | zero => exact derivedSeries_zero K A
    | succ k ih =>
      conv_lhs =>
        rw [derivedSeries_succ, ih, ← derivedSeries_zero (R := K) (A := A),
          ← derivedSeries_succ, derivedSeries_one, htop]
  obtain ⟨m, hm⟩ := hsolv
  have h1 := hall m
  rw [hm] at h1
  exact bot_ne_top h1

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

private theorem two_linIndep_squares_ne_zero_of_char_two {ι : Type*} [Fintype ι]
    [FiniteDimensional K A] (hchar2 : (2 : K) = 0) (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcodim : Module.finrank K (squareSubmodule K A) + 1 = Fintype.card ι)
    {u v : A} (hv_ne : v ≠ 0) (hlin : ∀ c : K, u ≠ c • v)
    (hu_sq : u * u = 0) : v * v ≠ 0 := by
  classical
  intro hv_sq
  obtain ⟨i₀, c_coeff, _, _, hcoord_sq⟩ := exists_avoid_index_representation b hb hcodim
  have hv_i₀_ne : b.repr v i₀ ≠ 0 := by
    intro hv0; refine hv_ne (b.repr.injective ?_); ext i; rw [map_zero, Finsupp.zero_apply]
    by_cases hi : i = i₀
    · exact hi ▸ hv0
    · have h0 := hcoord_sq v hv_sq ⟨i, hi⟩
      rw [hv0, zero_pow (by omega), zero_mul, add_zero] at h0
      exact mul_self_eq_zero.mp (sq (b.repr v i) ▸ h0)
  let c : K := b.repr u i₀ / b.repr v i₀
  refine hlin c (b.repr.injective ?_); ext i; rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : i = i₀
  · subst hi; dsimp only [c]; field_simp [hv_i₀_ne]
  · have h1 := hcoord_sq u hu_sq ⟨i, hi⟩; have h2 := hcoord_sq v hv_sq ⟨i, hi⟩
    have hdiff : (b.repr u i - c * b.repr v i) ^ 2 = 0 := by
      have hchar_id : ∀ x y : K, (x - y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
        calc (x - y) ^ 2 = x ^ 2 + y ^ 2 - (2 : K) * (x * y) := by ring
          _ = x ^ 2 + y ^ 2 := by rw [hchar2, zero_mul, sub_zero]
      rw [hchar_id, mul_pow]
      have hneg1 : (-1 : K) = 1 := by
        have h2a : (1 : K) + 1 = 0 := by norm_num; exact hchar2
        linear_combination -h2a
      have hmul2 : c ^ 2 * (b.repr v i) ^ 2 = (b.repr u i₀) ^ 2 * c_coeff ⟨i, hi⟩ := by
        have h2' : (b.repr v i) ^ 2 = - (b.repr v i₀) ^ 2 * c_coeff ⟨i, hi⟩ := by
          linear_combination h2
        rw [h2']; dsimp only [c]; field_simp [hv_i₀_ne]
        calc -((b.repr u i₀) ^ 2 * c_coeff ⟨i, hi⟩)
            = (-1 : K) * ((b.repr u i₀) ^ 2 * c_coeff ⟨i, hi⟩) := by ring
          _ = (b.repr u i₀) ^ 2 * c_coeff ⟨i, hi⟩ := by rw [hneg1, one_mul]
      rw [hmul2]; exact h1
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (sq (b.repr u i - c * b.repr v i) ▸ hdiff))

/-- **Lemma 3.5**: in an `n`-dimensional (`2 ≤ n`) solvable evolution
algebra `A` over an arbitrary field `K` with maximum index of solvability, `A^{(n - 1)}`
(`derivedSeries K A (n - 2)`) contains at most two one-dimensional subalgebras. -/
theorem derivedSeries_penultimate_oneDimSubalgebras_le_two [FiniteDimensional K A]
    (hn : 2 ≤ Module.finrank K A) (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A)
    (hmax : HasMaxSolvabilityIndex K A) :
    ∃ U₁ U₂ : NonUnitalSubalgebra K A,
      ∀ U : NonUnitalSubalgebra K A,
        Module.finrank K ↥U = 1 →
        U.toSubmodule ≤ derivedSeries K A (Module.finrank K A - 2) →
        U = U₁ ∨ U = U₂ := by
  let n := Module.finrank K A
  have hdim_pen : Module.finrank K (derivedSeries K A (n - 2)) = 2 := by
    have h := hmax.finrank_derivedSeries (k := n - 2) (by omega); omega
  have hdim_last : Module.finrank K (derivedSeries K A (n - 1)) = 1 := by
    have h := hmax.finrank_derivedSeries (k := n - 1) (by omega); omega
  obtain ⟨⟨v, hv_mem⟩, hv_ne0⟩ : ∃ v : derivedSeries K A (n - 1), v ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton (derivedSeries K A (n - 1)) := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := derivedSeries K A (n - 1))
    omega
  have hv_ne : v ≠ 0 := fun h ↦ hv_ne0 (Subtype.ext h)
  have hv_in_pen : v ∈ derivedSeries K A (n - 2) :=
    derivedSeries_antitone_local (by omega : n - 2 ≤ n - 1) hv_mem
  have hv_sq : v * v = 0 := by
    have hmem : v * v ∈ derivedSeries K A n := by
      rw [show n = (n - 1) + 1 by omega, derivedSeries_succ]
      exact mul_mem_mulSubmodule hv_mem hv_mem
    have hbot : derivedSeries K A n = ⊥ := by have h := hmax.2.1; rwa [Nat.add_sub_cancel] at h
    rwa [hbot, Submodule.mem_bot] at hmem
  have hv_span_last : Submodule.span K {v} = derivedSeries K A (n - 1) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv_ne, hdim_last])
  obtain ⟨u, hu_mem, hu_not_span⟩ :
      ∃ u ∈ derivedSeries K A (n - 2), u ∉ Submodule.span K {v} := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono
      (fun x hx ↦ hall x hx : derivedSeries K A (n - 2) ≤ Submodule.span K {v})
    rw [finrank_span_singleton hv_ne] at hfin; omega
  have hli_vu : LinearIndependent K ![v, u] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1; apply hu_not_span; rw [Submodule.mem_span_singleton]
      refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      have h1' : c 1 • u = (-c 0) • v := by
        have : c 0 • v + c 1 • u - c 0 • v = 0 - c 0 • v := congrArg (· - c 0 • v) hc
        simpa [neg_smul] using this
      calc (-(c 1)⁻¹ * c 0) • v = (c 1)⁻¹ • ((-c 0) • v) := by rw [smul_smul]; ring_nf
        _ = (c 1)⁻¹ • (c 1 • u) := by rw [h1']
        _ = u := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc; exact hc.resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  have hspan_pen : Submodule.span K {v, u} = derivedSeries K A (n - 2) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr
        (Set.insert_subset hv_in_pen (Set.singleton_subset_iff.mpr hu_mem))) ?_
    have hrange : Set.range ![v, u] = {v, u} := by
      ext x; simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli_vu, Fintype.card_fin, hdim_pen]
  have hmul_last : ∀ x ∈ derivedSeries K A (n - 2), ∀ y ∈ derivedSeries K A (n - 2),
      x * y ∈ Submodule.span K {v} := fun x hx y hy ↦ by
    rw [hv_span_last, show n - 1 = (n - 2) + 1 by omega, derivedSeries_succ]
    exact mul_mem_mulSubmodule hx hy
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp (hmul_last u hu_mem u hu_mem)
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp (hmul_last v hv_in_pen u hu_mem)
  obtain ⟨s₀, b₀, hb₀⟩ := hEvo
  have hvu_comm : u * v = v * u := hb₀.comm u v
  have hsq_formula : ∀ α β : K,
      (α • v + β • u) * (α • v + β • u) = (β * (β * k₁ + 2 * α * k₂)) • v := fun α β ↦ by
    calc (α • v + β • u) * (α • v + β • u)
        = (α * α) • (v * v) + (α * β) • (v * u) + ((β * α) • (u * v) + (β * β) • (u * u)) := by
            rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
              smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
              smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (β * (β * k₁ + 2 * α * k₂)) • v := by
            rw [hv_sq, smul_zero, zero_add, hvu_comm, ← hk₂, ← hk₁, smul_smul, smul_smul,
              smul_smul, ← add_smul, ← add_smul]; congr 1; ring
  have heq_of_span : ∀ (U : NonUnitalSubalgebra K A) (w₁ w₂ : A) (c : K),
      c ≠ 0 → U.toSubmodule = Submodule.span K {w₁} → w₁ = c • w₂ →
      ∀ (hw₂ : w₂ * w₂ = 0), U = oneDimSubalgebra w₂ hw₂ := by
    intro U w₁ w₂ c hc hU_sp hw_eq hw₂
    apply SetLike.ext; intro x
    change x ∈ U.toSubmodule ↔ x ∈ (oneDimSubalgebra w₂ hw₂).toSubmodule
    rw [hU_sp, hw_eq, toSubmodule_oneDimSubalgebra]
    exact SetLike.ext_iff.mp (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) w₂) x
  let U_v : NonUnitalSubalgebra K A := oneDimSubalgebra v hv_sq
  by_cases hchar2 : (2 : K) = 0
  · refine ⟨U_v, U_v, fun U hU hU_le ↦ Or.inl ?_⟩
    obtain ⟨w, hw_ne, hw_sq, hw_span⟩ :=
      exists_generator_mul_self_eq_zero_of_finrank_eq_one hsolv hU
    have hw_mem : w ∈ Submodule.span K {v, u} :=
      hspan_pen ▸ hU_le (hw_span ▸ Submodule.mem_span_singleton_self w)
    rw [Submodule.mem_span_pair] at hw_mem; obtain ⟨α, β, rfl⟩ := hw_mem
    have hk₁_ne : k₁ ≠ 0 := by
      intro hk₁0; have hu_sq0 : u * u = 0 := by rw [← hk₁, hk₁0, zero_smul]
      have hu_ne : u ≠ 0 := fun hu0 ↦ hu_not_span (hu0 ▸ Submodule.zero_mem _)
      have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
      have := Fintype.ofFinite s₀; classical
      have hcard : Fintype.card s₀ = n := (Module.finrank_eq_card_basis b₀).symm
      have hcodim := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
        (IsEvolutionAlgebra.of_basis b₀ hb₀) hsolv (by omega)).mp hmax
      exact two_linIndep_squares_ne_zero_of_char_two hchar2 b₀ hb₀ (hcard ▸ hcodim)
        hu_ne (fun c hvc ↦ hu_not_span (Submodule.mem_span_singleton.mpr
          ⟨c⁻¹, by rw [hvc, inv_smul_smul₀ (fun hc0 ↦ hv_ne (by simp [hvc, hc0]))]⟩))
        hv_sq hu_sq0
    have hcoeff0 : β * (β * k₁ + 2 * α * k₂) = 0 := by
      rw [hsq_formula, smul_eq_zero] at hw_sq; exact hw_sq.resolve_right hv_ne
    rw [hchar2, zero_mul, zero_mul, add_zero, ← mul_assoc] at hcoeff0
    have hβ0 : β = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_right hk₁_ne)
    subst hβ0
    exact heq_of_span U (α • v + 0 • u) v α (fun h0 ↦ hw_ne (by simp [h0])) hw_span (by simp) hv_sq
  · by_cases hk₁0 : k₁ = 0
    · have hu_sq0 : u * u = 0 := by rw [← hk₁, hk₁0, zero_smul]
      let U_u : NonUnitalSubalgebra K A := oneDimSubalgebra u hu_sq0
      refine ⟨U_v, U_u, fun U hU hU_le ↦ ?_⟩
      obtain ⟨w, hw_ne, hw_sq, hw_span⟩ :=
        exists_generator_mul_self_eq_zero_of_finrank_eq_one hsolv hU
      have hw_mem : w ∈ Submodule.span K {v, u} :=
        hspan_pen ▸ hU_le (hw_span ▸ Submodule.mem_span_singleton_self w)
      rw [Submodule.mem_span_pair] at hw_mem; obtain ⟨α, β, rfl⟩ := hw_mem
      have hk₂_ne : k₂ ≠ 0 := by
        intro hk₂0; have hvu0 : v * u = 0 := by rw [← hk₂, hk₂0, zero_smul]
        have hpen_bot : derivedSeries K A (n - 1) = ⊥ := by
          rw [show n - 1 = (n - 2) + 1 by omega, derivedSeries_succ, eq_bot_iff,
            mulSubmodule_le_iff]
          intro x hx y hy; rw [← hspan_pen, Submodule.mem_span_pair] at hx hy
          obtain ⟨a₁, b₁, rfl⟩ := hx; obtain ⟨a₂, b₂, rfl⟩ := hy; rw [Submodule.mem_bot]
          calc (a₁ • v + b₁ • u) * (a₂ • v + b₂ • u)
              = (a₁ * a₂) • (v * v) + (a₁ * b₂) • (v * u) +
                ((b₁ * a₂) • (u * v) + (b₁ * b₂) • (u * u)) := by
                  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
                    smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm,
                    smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
            _ = 0 := by rw [hv_sq, hvu0, hvu_comm, hvu0, hu_sq0]; simp
        rw [hpen_bot, finrank_bot] at hdim_last; omega
      have hcoeff0 : β * (β * k₁ + 2 * α * k₂) = 0 := by
        rw [hsq_formula, smul_eq_zero] at hw_sq; exact hw_sq.resolve_right hv_ne
      rw [hk₁0, mul_zero, zero_add] at hcoeff0
      rcases mul_eq_zero.mp hcoeff0 with hβ0 | hα0
      · left; subst hβ0
        exact heq_of_span U (α • v + 0 • u) v α
          (fun h0 ↦ hw_ne (by simp [h0])) hw_span (by simp) hv_sq
      · right
        have hα_eq0 : α = 0 := ((mul_eq_zero.mp hα0).resolve_right hk₂_ne |>
          mul_eq_zero.mp).resolve_left hchar2
        subst hα_eq0
        exact heq_of_span U (0 • v + β • u) u β
          (fun h0 ↦ hw_ne (by simp [h0])) hw_span (by simp) hu_sq0
    · by_cases hk₂0 : k₂ = 0
      · refine ⟨U_v, U_v, fun U hU hU_le ↦ Or.inl ?_⟩
        obtain ⟨w, hw_ne, hw_sq, hw_span⟩ :=
          exists_generator_mul_self_eq_zero_of_finrank_eq_one hsolv hU
        have hw_mem : w ∈ Submodule.span K {v, u} :=
          hspan_pen ▸ hU_le (hw_span ▸ Submodule.mem_span_singleton_self w)
        rw [Submodule.mem_span_pair] at hw_mem; obtain ⟨α, β, rfl⟩ := hw_mem
        have hcoeff0 : β * (β * k₁ + 2 * α * k₂) = 0 := by
          rw [hsq_formula, smul_eq_zero] at hw_sq; exact hw_sq.resolve_right hv_ne
        rw [hk₂0, mul_zero, add_zero, ← mul_assoc] at hcoeff0
        have hβ0 : β = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_right hk₁0)
        subst hβ0
        exact heq_of_span U (α • v + 0 • u) v α
          (fun h0 ↦ hw_ne (by simp [h0])) hw_span (by simp) hv_sq
      · let w₂ : A := (-k₁ * (2 * k₂)⁻¹) • v + u
        have h2k₂ : (2 : K) * k₂ ≠ 0 := mul_ne_zero hchar2 hk₂0
        have hw₂_sq : w₂ * w₂ = 0 := by
          have h1 := hsq_formula (-k₁ * (2 * k₂)⁻¹) 1
          rw [one_smul] at h1
          have hzero : 1 * (1 * k₁ + 2 * (-k₁ * (2 * k₂)⁻¹) * k₂) = 0 := by
            field_simp [h2k₂]; ring
          rw [hzero, zero_smul] at h1; exact h1
        let U_w₂ : NonUnitalSubalgebra K A := oneDimSubalgebra w₂ hw₂_sq
        refine ⟨U_v, U_w₂, fun U hU hU_le ↦ ?_⟩
        obtain ⟨w, hw_ne, hw_sq, hw_span⟩ :=
          exists_generator_mul_self_eq_zero_of_finrank_eq_one hsolv hU
        have hw_mem : w ∈ Submodule.span K {v, u} :=
          hspan_pen ▸ hU_le (hw_span ▸ Submodule.mem_span_singleton_self w)
        rw [Submodule.mem_span_pair] at hw_mem; obtain ⟨α, β, rfl⟩ := hw_mem
        have hcoeff0 : β * (β * k₁ + 2 * α * k₂) = 0 := by
          rw [hsq_formula, smul_eq_zero] at hw_sq; exact hw_sq.resolve_right hv_ne
        rcases mul_eq_zero.mp hcoeff0 with hβ0 | hlin0
        · left; subst hβ0
          exact heq_of_span U (α • v + 0 • u) v α
            (fun h0 ↦ hw_ne (by simp [h0])) hw_span (by simp) hv_sq
        · right
          have hβ_ne : β ≠ 0 := by
            intro hβ0_eq; rw [hβ0_eq, zero_mul, zero_add] at hlin0
            have hα0 : α = 0 :=
              ((mul_eq_zero.mp hlin0).resolve_right hk₂0 |> mul_eq_zero.mp).resolve_left hchar2
            exact hw_ne (by simp [hα0, hβ0_eq])
          have hw_eq : α • v + β • u = β • w₂ := by
            dsimp only [w₂]; rw [smul_add, smul_smul]; congr 1; congr 1
            field_simp [h2k₂] at hlin0 ⊢; linear_combination hlin0
          exact heq_of_span U (α • v + β • u) w₂ β hβ_ne hw_span hw_eq hw₂_sq

/-- The structure matrix `[[1, 1], [-1, -1]]` for `e₁² = e₁ + e₂`, `e₂² = -e₁ - e₂`. -/
@[expose] def maxIndexTwoDimMatrix (K : Type*) [One K] [Neg K] :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

theorem maxIndexTwoDimMatrix_def (K : Type*) [One K] [Neg K] :
    maxIndexTwoDimMatrix K = Matrix.of fun i _ ↦ if i = 0 then 1 else -1 := rfl

@[simp, grind =] theorem maxIndexTwoDimMatrix_apply {K : Type*} [One K] [Neg K]
    (i j : Fin 2) : maxIndexTwoDimMatrix K i j = if i = 0 then 1 else -1 := rfl

/-- The structure matrix `[[0, 1], [0, 0]]` for `e₁² = e₂`, `e₂² = 0`. -/
@[expose] def nilpotentTwoDimMatrix (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem nilpotentTwoDimMatrix_def (K : Type*) [Zero K] [One K] :
    nilpotentTwoDimMatrix K = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =] theorem nilpotentTwoDimMatrix_apply {K : Type*} [Zero K] [One K]
    (i j : Fin 2) : nilpotentTwoDimMatrix K i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- **Lemma 3.6**: any two-dimensional solvable evolution
algebra `A` over an arbitrary field `K` is abelian (`squareSubmodule K A = ⊥`) or isomorphic
(`≃ₙₐ[K]`) to `OfMatrix (maxIndexTwoDimMatrix K)` (`e₁² = -e₂² = e₁ + e₂`) or to
`OfMatrix (nilpotentTwoDimMatrix K)` (`e₁² = e₂`, `e₂² = 0`). -/
theorem twoDim_solvable_evolutionAlgebra_classification [FiniteDimensional K A]
    (hdim : Module.finrank K A = 2) (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A) :
    squareSubmodule K A = ⊥ ∨
      Nonempty (A ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) ∨
      Nonempty (A ≃ₙₐ[K] OfMatrix (nilpotentTwoDimMatrix K)) := by
  by_cases hsq0 : squareSubmodule K A = ⊥
  · exact Or.inl hsq0
  · right
    have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    have hsq_lt : squareSubmodule K A < ⊤ := squareSubmodule_lt_top_of_isSolvable hsolv
    have hsq_pos : 0 < Module.finrank K (squareSubmodule K A) := by
      by_contra h0
      have hsub : Subsingleton (squareSubmodule K A) :=
        (Module.finrank_zero_iff (R := K)).mp (by omega)
      exact hsq0 (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr
        (congrArg Subtype.val (@Subsingleton.elim (squareSubmodule K A) hsub ⟨x, hx⟩ 0)))
    have hsq_dim : Module.finrank K (squareSubmodule K A) = 1 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hsq_lt; rw [finrank_top, hdim] at hlt; omega
    obtain ⟨s, b₀, hb₀⟩ := hEvo
    have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
    have := Fintype.ofFinite s
    have hcard : Fintype.card s = 2 := (Module.finrank_eq_card_basis b₀).symm.trans hdim
    let b₁ : Module.Basis (Fin 2) K A := b₀.reindex (Fintype.equivFinOfCardEq hcard)
    have hb₁ : IsNaturalBasis b₁ := fun i j hij ↦ by
      simp only [b₁, Module.Basis.reindex_apply]
      exact hb₀ _ _ fun h ↦ hij ((Fintype.equivFinOfCardEq hcard).symm.injective h)
    have hex_nz : b₁ 0 * b₁ 0 ≠ 0 ∨ b₁ 1 * b₁ 1 ≠ 0 := by
      by_contra hall; push Not at hall; apply hsq0
      rw [squareSubmodule_eq_span_mul_self b₁ hb₁, eq_bot_iff]
      refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [hall]
    obtain ⟨b, hb, he₀_sq⟩ : ∃ b : Module.Basis (Fin 2) K A, IsNaturalBasis b ∧ b 0 * b 0 ≠ 0 := by
      rcases hex_nz with h0 | h1
      · exact ⟨b₁, hb₁, h0⟩
      · refine ⟨b₁.reindex (Equiv.swap 0 1), fun i j hij ↦ ?_, by simpa [b₁] using h1⟩
        simp only [Module.Basis.reindex_apply]
        exact hb₁ _ _ fun h ↦ hij ((Equiv.swap 0 1).injective h)
    have hspan_sq : Submodule.span K {b 0 * b 0} = squareSubmodule K A :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (mul_mem_squareSubmodule (b 0) (b 0))))
        (by rw [finrank_span_singleton he₀_sq, hsq_dim])
    obtain ⟨neg_k, hneg_k⟩ := Submodule.mem_span_singleton.mp
      (hspan_sq ▸ mul_mem_squareSubmodule (b 1) (b 1))
    let k := -neg_k
    have he₁_sq : b 1 * b 1 = (-k) • (b 0 * b 0) := by rw [show -k = neg_k by simp [k], hneg_k]
    let α := b.repr (b 0 * b 0) 0; let β := b.repr (b 0 * b 0) 1
    have he₀_expand : b 0 * b 0 = α • b 0 + β • b 1 := by
      conv_lhs => rw [← b.sum_repr (b 0 * b 0)]
      rw [Fin.sum_univ_two]
    have hder2_bot : derivedSeries K A 2 = ⊥ := by
      obtain ⟨m₀, hm₀⟩ := hsolv
      let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ derivedSeries K A (m - 1) = ⊥
      have hexP : ∃ m : ℕ, P m := ⟨m₀ + 1, by omega, by simpa using hm₀⟩
      let idx := Nat.find hexP; have hidx_spec := Nat.find_spec hexP
      have hidx_solv : IsSolvableOfIndex K A idx :=
        ⟨hidx_spec.1, hidx_spec.2, fun h2 hbot2 ↦ Nat.find_min hexP (m := idx - 1) (by omega)
          ⟨by omega, by rwa [show idx - 1 - 1 = idx - 2 by omega]⟩⟩
      have hle3 : idx ≤ 3 := by have := solvabilityIndex_le_finrank_add_one hidx_solv; omega
      exact le_bot_iff.mp (hidx_spec.2 ▸ derivedSeries_antitone_local (by omega : idx - 1 ≤ 2))
    have hsq_sq0 : (b 0 * b 0) * (b 0 * b 0) = 0 := by
      have hmem : (b 0 * b 0) * (b 0 * b 0) ∈ derivedSeries K A 2 := by
        rw [derivedSeries_succ, derivedSeries_one]
        exact mul_mem_mulSubmodule (mul_mem_squareSubmodule (b 0) (b 0))
          (mul_mem_squareSubmodule (b 0) (b 0))
      rwa [hder2_bot, Submodule.mem_bot] at hmem
    have hrel_αβ : α ^ 2 - k * β ^ 2 = 0 := by
      have hcalc : (b 0 * b 0) * (b 0 * b 0) = (α ^ 2 - k * β ^ 2) • (b 0 * b 0) := by
        conv_lhs => rw [he₀_expand]
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, hb 0 1 (by decide), hb 1 0 (by decide),
          smul_zero, smul_zero, add_zero, zero_add, he₁_sq, smul_smul, ← add_smul]
        congr 1; ring
      rw [hcalc, smul_eq_zero] at hsq_sq0; exact hsq_sq0.resolve_right he₀_sq
    by_cases hβ0 : β = 0
    · have hα0 : α = 0 := by
        rw [hβ0, zero_pow (by omega), mul_zero, sub_zero] at hrel_αβ
        exact mul_self_eq_zero.mp (sq α ▸ hrel_αβ)
      exfalso; apply he₀_sq; rw [he₀_expand, hα0, hβ0]; simp
    · by_cases hα0 : α = 0
      · right
        have hk0 : k = 0 := by
          rw [hα0, zero_pow (by omega), zero_sub, neg_eq_zero, mul_eq_zero] at hrel_αβ
          exact hrel_αβ.resolve_right (pow_ne_zero 2 hβ0)
        let u : Fin 2 → Kˣ := ![1, Units.mk0 β hβ0]
        let f : Module.Basis (Fin 2) K A := b.unitsSMul u
        have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
          simp only [f, Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm,
            hb i j hij, smul_zero]
        have hf₀_sq : f 0 * f 0 = f 1 := by
          simp only [f, Module.Basis.unitsSMul_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one,
            Units.smul_def, Units.val_mk0, one_smul, he₀_expand, hα0, zero_smul, zero_add]
        have hf₁_sq : f 1 * f 1 = 0 := by
          simp only [f, Module.Basis.unitsSMul_apply, u, Matrix.cons_val_one, Units.smul_def,
            smul_mul_assoc, mul_smul_comm, he₁_sq, hk0, neg_zero, zero_smul, smul_zero]
        have hmat : structureMatrix f = nilpotentTwoDimMatrix K := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [structureMatrix_apply, hf₀_sq, hf₁_sq, f.repr_self]
        exact ⟨hmat ▸ equivOfMatrix f hf_nat⟩
      · left
        have hk_eq : k = (α / β) ^ 2 := by
          field_simp [hβ0] at hrel_αβ ⊢; linear_combination -hrel_αβ
        let u₀ : Kˣ := Units.mk0 α⁻¹ (inv_ne_zero hα0)
        let u₁ : Kˣ := Units.mk0 (β / α ^ 2) (div_ne_zero hβ0 (pow_ne_zero 2 hα0))
        let f : Module.Basis (Fin 2) K A := b.unitsSMul ![u₀, u₁]
        have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
          simp only [f, Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm,
            hb i j hij, smul_zero]
        have hf₀_sq : f 0 * f 0 = f 0 + f 1 := by
          simp only [f, Module.Basis.unitsSMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            u₀, u₁, Units.smul_def, Units.val_mk0, smul_mul_assoc, mul_smul_comm, smul_smul,
            he₀_expand, smul_add]
          congr 1
          · congr 1; field_simp [hα0]
          · congr 1; field_simp [hα0, hβ0]
        have hf₁_sq : f 1 * f 1 = -f 0 - f 1 := by
          simp only [f, Module.Basis.unitsSMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            u₀, u₁, Units.smul_def, Units.val_mk0, smul_mul_assoc, mul_smul_comm, smul_smul,
            he₁_sq, hk_eq, he₀_expand, smul_add]
          rw [sub_eq_add_neg, ← neg_smul, ← neg_smul]; congr 1
          · congr 1; field_simp [hα0, hβ0]
          · congr 1; field_simp [hα0, hβ0]
        have hmat : structureMatrix f = maxIndexTwoDimMatrix K := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [structureMatrix_apply, hf₀_sq, hf₁_sq, f.repr_self, sub_eq_add_neg]
        exact ⟨hmat ▸ equivOfMatrix f hf_nat⟩

end Lemmas35And36

/-- The three two-dimensional solvable evolution algebra models in Lemma 3.6 (`OfMatrix 0`,
`OfMatrix (maxIndexTwoDimMatrix K)`, and `OfMatrix (nilpotentTwoDimMatrix K)`) are pairwise
non-isomorphic over any field `K`. -/
theorem twoDim_solvable_models_pairwise_nonisomorphic (K : Type*) [Field K] :
    squareSubmodule K (OfMatrix (R := K) (maxIndexTwoDimMatrix K)) ≠ ⊥ ∧
    squareSubmodule K (OfMatrix (R := K) (nilpotentTwoDimMatrix K)) ≠ ⊥ ∧
    IsEmpty (OfMatrix (R := K) (maxIndexTwoDimMatrix K) ≃ₙₐ[K]
      OfMatrix (R := K) (nilpotentTwoDimMatrix K)) := by
  refine ⟨?_, ?_, ⟨fun e ↦ ?_⟩⟩
  · intro hbot
    have hmem := mul_mem_squareSubmodule (R := K)
      (stdBasis (maxIndexTwoDimMatrix K) 0) (stdBasis (maxIndexTwoDimMatrix K) 0)
    rw [hbot, Submodule.mem_bot (R := K)] at hmem
    have h0 := congrFun hmem 0
    rw [stdBasis_mul_self, maxIndexTwoDimMatrix_apply, ofMatrix_zero_apply] at h0; simp at h0
  · intro hbot
    have hmem := mul_mem_squareSubmodule (R := K)
      (stdBasis (nilpotentTwoDimMatrix K) 0) (stdBasis (nilpotentTwoDimMatrix K) 0)
    rw [hbot, Submodule.mem_bot (R := K)] at hmem
    have h0 := congrFun hmem 1
    rw [stdBasis_mul_self, nilpotentTwoDimMatrix_apply, ofMatrix_zero_apply] at h0; simp at h0
  · have hnd1 : IsNonDegenerate K (OfMatrix (R := K) (maxIndexTwoDimMatrix K)) := by
      rw [isNonDegenerate_iff_forall_mul_self_ne_zero
        (stdBasis (maxIndexTwoDimMatrix K)) (isNaturalBasis_stdBasis _)]
      intro i hsq; have h0 := congrFun hsq 0
      rw [stdBasis_mul_self, maxIndexTwoDimMatrix_apply, ofMatrix_zero_apply] at h0
      fin_cases i <;> simp at h0
    have hnd2 := (isNonDegenerate_congr e).mp hnd1
    rw [isNonDegenerate_iff_forall_mul_self_ne_zero
      (stdBasis (nilpotentTwoDimMatrix K)) (isNaturalBasis_stdBasis _)] at hnd2
    refine hnd2 1 (funext fun j ↦ ?_)
    rw [stdBasis_mul_self, nilpotentTwoDimMatrix_apply, ofMatrix_zero_apply]
    fin_cases j <;> simp

end Papers.arxiv_2502_05619
