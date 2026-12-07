module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2509_23249.ParametricEigenproblem

import Mathlib.Tactic

/-!
# Parametric Eigenproblem Refutations (Theorem 3 Parts 2 and 3)

Exact `D = 1` ordering classification, `countFk ord l + 1 ≤ finrank (unionSubspaceW ord l)`,
standard-Lean-axioms disproofs of Theorem 3 Parts 2–3 (`arXiv:2509.23249v4`), and
a standing-hypothesis non-vacuity witness.

## Source correspondence & formalization notes
- `subreg.tex:161` (Thm 3.2): `countFk ord l + 1 ≤ dim W_l` holds, but equality fails for
  `D = 1, l ≥ 3` (`theorem3_part2_refuted_dim1`) and `D = 2, l = 9` (`_scaleInvariant`).
- `subreg.tex:162` (Thm 3.3): `#_F(k, D) ~ k (log k)^(D-1)/(D-1)!` fails for `D = 1`
  (`countFk / k → 0`) and `D = 2` (`limsup countFk / (k log k) ≤ 128 / 151 < 1`).
-/

public section

namespace Papers.arxiv_2509_23249

/-! ### 1. Exact Classification for `D = 1` -/

section DimOneClassification

/-- For `D = 1`, every valid ordering selector maps `m` to the `(m + 1)`-th mode regardless of
the positive diffusion coefficient `a`. -/
theorem dim1_ord_eq {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) {a : Fin 1 → ℝ} (ha : IsPosCoeffs a) (m : ℕ) :
    ord a m = fun _ ↦ ⟨m + 1, Nat.succ_pos m⟩ := by
  have hσ := (isEigenOrdering_def 1 a (ord a)).mp
    ((isValidOrderingSelector_def 1 ord).mp hord a ha)
  have ha0 : 0 < a 0 := (isPosCoeffs_def a).mp ha 0
  let f : ℕ → ℕ := fun n ↦ (ord a n 0 : ℕ) - 1
  have hmono : StrictMono f := fun u v huv ↦ by
    have hE := hσ.2 huv.le
    rw [eigenEnergy_le_iff_latticeEnergy_le, latticeEnergy_def, latticeEnergy_def] at hE
    simp only [Fin.sum_univ_one, Fin.isValue] at hE
    have hle : (ord a u 0 : ℕ) ≤ (ord a v 0 : ℕ) := by
      exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
        ((mul_le_mul_iff_right₀ ha0).mp hE)
    have hne : (ord a u 0 : ℕ) ≠ (ord a v 0 : ℕ) := fun heq ↦ hσ.1.injective.ne huv.ne
      (by ext j; rw [Subsingleton.elim j 0]; exact PNat.coe_inj.mp heq)
    have := (ord a u 0).pos; have := (ord a v 0).pos; dsimp only [f]; omega
  have hsurj : Function.Surjective f := fun n ↦ by
    obtain ⟨k, hk⟩ := hσ.1.surjective (fun _ ↦ ⟨n + 1, Nat.succ_pos n⟩)
    have hk0 := congrArg PNat.val (congrFun hk 0); simp only [PNat.mk_coe] at hk0
    have := (ord a k 0).pos; exact ⟨k, by dsimp only [f]; omega⟩
  have hfid : ∀ n : ℕ, f n = n := fun n ↦ by
    induction n with
    | zero => obtain ⟨k, hk⟩ := hsurj 0; have := hmono.monotone (Nat.zero_le k); omega
    | succ n ih =>
      obtain ⟨k, hk⟩ := hsurj (n + 1)
      have hk_gt : n < k := by by_contra hle; have := hmono.monotone (not_lt.mp hle); omega
      have h1 : n < f (n + 1) := by have := hmono (Nat.lt_add_one n); omega
      have h2 : f (n + 1) ≤ f k := hmono.monotone (Nat.succ_le_of_lt hk_gt)
      change f (n + 1) = n + 1; omega
  have hm := hfid m; have := (ord a m 0).pos; dsimp only [f] at hm
  have hval : (ord a m 0 : ℕ) = m + 1 := by omega
  ext j; rw [Subsingleton.elim j 0]; exact PNat.coe_inj.mp hval

/-- In dimension `D = 1`, `countFk ord k = 1` for every `k ≥ 1` and every valid selector. -/
theorem dim1_countFk_eq_one {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) {k : ℕ} (hk : 1 ≤ k) : countFk ord k = 1 := by
  rw [countFk_eq_modeSet_ncard]
  let m0 : ModeIndex 1 := fun _ ↦ ⟨k, hk⟩
  have ha1 : IsPosCoeffs (fun _ : Fin 1 ↦ (1 : ℝ)) := (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one
  have hset : {i : ModeIndex 1 | ∃ a, IsPosCoeffs a ∧ ord a (k - 1) = i} = {m0} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨a, ha, hi⟩ ↦ ?_, fun hi ↦ ⟨fun _ ↦ 1, ha1, ?_⟩⟩
    · rw [← hi, dim1_ord_eq hord ha (k - 1)]; ext j; dsimp [m0]; omega
    · rw [dim1_ord_eq hord ha1 (k - 1), hi]; ext j; dsimp [m0]; omega
  rw [hset, Set.ncard_singleton]

/-- In dimension `D = 1`, `unionSubspaceW ord l` has dimension `l` for every `l` and every valid
ordering selector. -/
theorem dim1_finrank_unionSubspaceW_eq {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) (l : ℕ) :
    Module.finrank ℝ (unionSubspaceW ord l) = l := by
  rw [finrank_unionSubspaceW_eq hord l]
  let f : ℕ → ModeIndex 1 := fun m _ ↦ ⟨m + 1, Nat.succ_pos m⟩
  have hinj : Function.Injective f := fun _ _ hmn ↦
    Nat.succ_inj.mp (congrArg PNat.val (congrFun hmn 0))
  have ha1 : IsPosCoeffs (fun _ : Fin 1 ↦ (1 : ℝ)) := (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one
  have hset : unionBasisModes ord l = ((Finset.range l).image f : Set (ModeIndex 1)) := by
    ext i; rw [unionBasisModes_def, Finset.mem_coe, Finset.mem_image]
    simp only [Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨fun ⟨a, ha, m, hm, hi⟩ ↦ ⟨m, hm, hi ▸ (dim1_ord_eq hord ha m).symm⟩,
      fun ⟨m, hm, hi⟩ ↦ ⟨fun _ ↦ 1, ha1, m, hm, (dim1_ord_eq hord ha1 m).trans hi⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range]

end DimOneClassification

/-! ### 2. Positive Lower Bound and Theorem 3 Part 2 Refutations -/

section Part2Refutations

/-- Positive lower bound: for every valid ordering selector and every `l ≥ 2`,
`countFk ord l + 1 ≤ Module.finrank ℝ (unionSubspaceW ord l)`. -/
theorem countFk_add_one_le_finrank_unionSubspaceW {D : ℕ}
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord)
    {l : ℕ} (hl : 2 ≤ l) : countFk ord l + 1 ≤ Module.finrank ℝ (unionSubspaceW ord l) := by
  rw [countFk_eq_modeSet_ncard, finrank_unionSubspaceW_eq hord l]
  let S : Set (ModeIndex D) := {i | ∃ a, IsPosCoeffs a ∧ ord a (l - 1) = i}
  have hsub : S ⊆ unionBasisModes ord l := fun i ⟨a, ha, hi⟩ ↦ by
    rw [unionBasisModes_def]; exact ⟨a, ha, l - 1, by omega, hi⟩
  have ha1 : IsPosCoeffs (fun _ : Fin D ↦ (1 : ℝ)) := (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one
  have hone_mem : (fun _ : Fin D ↦ (1 : ℕ+)) ∈ unionBasisModes ord l := by
    rw [unionBasisModes_def]; exact ⟨fun _ ↦ 1, ha1, 0, by omega,
      ord_zero_eq_oneMode ha1 ((isValidOrderingSelector_def D ord).mp hord _ ha1)⟩
  have hone_not : (fun _ : Fin D ↦ (1 : ℕ+)) ∉ S := fun ⟨a, ha, h⟩ ↦ by
    have heig := (isValidOrderingSelector_def D ord).mp hord a ha
    exact absurd (((isEigenOrdering_def D a (ord a)).mp heig).1.injective
      (h.trans (ord_zero_eq_oneMode ha heig).symm)) (by omega)
  have hfin := finite_unionBasisModes hord l
  rw [← Set.ncard_insert_of_notMem hone_not (hfin.subset hsub)]
  exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hone_mem, hsub⟩) hfin

/-- In dimension `D = 1`, for every `l ≥ 3` and every valid selector,
`countFk ord l + 1 < Module.finrank ℝ (unionSubspaceW ord l)`. -/
theorem dim1_countFk_add_one_lt_finrank {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) {l : ℕ} (hl : 3 ≤ l) :
    countFk ord l + 1 < Module.finrank ℝ (unionSubspaceW ord l) := by
  rw [dim1_countFk_eq_one hord (by omega), dim1_finrank_unionSubspaceW_eq hord l]; omega

/-- Disproof in dimension `D = 1`: for every `l ≥ 3` and every valid ordering selector,
`Module.finrank ℝ (unionSubspaceW ord l) ≠ countFk ord l + 1`. -/
theorem theorem3_part2_refuted_dim1 {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) {l : ℕ} (hl : 3 ≤ l) :
    Module.finrank ℝ (unionSubspaceW ord l) ≠ countFk ord l + 1 :=
  ne_of_gt (dim1_countFk_add_one_lt_finrank hord hl)

/-- Scale invariance (positive homogeneity of degree zero) for an ordering selector: multiplying
positive coefficients `a` by `c > 0` leaves the selected mode sequence unchanged. -/
def IsScaleInvariantSelector (D : ℕ) (ord : (Fin D → ℝ) → ℕ → ModeIndex D) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ a : Fin D → ℝ, IsPosCoeffs a → ord (fun j ↦ c * a j) = ord a

/-- Definitional expansion of `IsScaleInvariantSelector`. -/
theorem isScaleInvariantSelector_def (D : ℕ) (ord : (Fin D → ℝ) → ℕ → ModeIndex D) :
    IsScaleInvariantSelector D ord ↔
      ∀ c : ℝ, 0 < c → ∀ a : Fin D → ℝ, IsPosCoeffs a → ord (fun j ↦ c * a j) = ord a :=
  Iff.rfl

/-- Scale-normalized canonical eigenvalue ordering selector obtained by dividing `a` by its
first coordinate before invoking `canonicalEigenOrder`. -/
noncomputable def scaledEigenOrder (D : ℕ) (hD : 1 ≤ D) (a : Fin D → ℝ) : ℕ → ModeIndex D :=
  canonicalEigenOrder D hD (fun j ↦ a j / a ⟨0, hD⟩)

/-- Definitional expansion of `scaledEigenOrder`. -/
theorem scaledEigenOrder_def (D : ℕ) (hD : 1 ≤ D) (a : Fin D → ℝ) :
    scaledEigenOrder D hD a = canonicalEigenOrder D hD (fun j ↦ a j / a ⟨0, hD⟩) := (rfl)

/-- `scaledEigenOrder D hD` is a valid ordering selector for `1 ≤ D`. -/
theorem isValidOrderingSelector_scaledEigenOrder (D : ℕ) (hD : 1 ≤ D) :
    IsValidOrderingSelector D (scaledEigenOrder D hD) := by
  rw [isValidOrderingSelector_def]; intro a ha
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 : 0 < a ⟨0, hD⟩ := ha' ⟨0, hD⟩
  let b : Fin D → ℝ := fun j ↦ a j / a ⟨0, hD⟩
  have hb : IsPosCoeffs b := (isPosCoeffs_def b).mpr fun j ↦ div_pos (ha' j) ha0
  have heig := (isEigenOrdering_def D b _).mp
    ((isValidOrderingSelector_def D _).mp (isValidOrderingSelector_canonicalEigenOrder D hD) b hb)
  rw [isEigenOrdering_def, scaledEigenOrder_def]; refine ⟨heig.1, fun m n hmn ↦ ?_⟩
  have hEb := heig.2 hmn; rw [eigenEnergy_le_iff_latticeEnergy_le] at hEb ⊢
  have hsc (i : ModeIndex D) : latticeEnergy D a i = a ⟨0, hD⟩ * latticeEnergy D b i := by
    rw [latticeEnergy_def, latticeEnergy_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [b]; field_simp [ha0.ne']
  rw [hsc, hsc]; exact mul_le_mul_of_nonneg_left hEb ha0.le

/-- `scaledEigenOrder D hD` is scale-invariant on positive coefficients. -/
theorem isScaleInvariantSelector_scaledEigenOrder (D : ℕ) (hD : 1 ≤ D) :
    IsScaleInvariantSelector D (scaledEigenOrder D hD) := by
  rw [isScaleInvariantSelector_def]; intro c hc a _
  simp only [scaledEigenOrder_def]; congr 1; ext j; exact mul_div_mul_left _ _ hc.ne'

private lemma card_le_of_lt_ord {D : ℕ} {a : Fin D → ℝ} {σ : ℕ → ModeIndex D}
    (hσ : IsEigenOrdering D a σ) {k : ℕ} (S : Finset (ModeIndex D))
    (hS : ∀ j ∈ S, eigenEnergy D a j < eigenEnergy D a (σ k)) : S.card ≤ k := by
  have hσ' := (isEigenOrdering_def D a σ).mp hσ; let e := Equiv.ofBijective σ hσ'.1
  have himg : S.image e.symm ⊆ Finset.range k := Finset.image_subset_iff.mpr fun j hj ↦ by
    rw [Finset.mem_range]; by_contra hge
    have h1 := hσ'.2 (not_lt.mp hge); dsimp only at h1
    rw [show σ (e.symm j) = j from e.apply_symm_apply j] at h1
    exact (not_le_of_gt (hS j hj)) h1
  exact (Finset.card_image_of_injective S e.symm.injective).symm.le.trans
    ((Finset.card_le_card himg).trans (Finset.card_range k).le)

private lemma succ_le_card_of_le_ord {D : ℕ} {a : Fin D → ℝ} {σ : ℕ → ModeIndex D}
    (hσ : IsEigenOrdering D a σ) {k : ℕ} (T : Finset (ModeIndex D))
    (hle : ∀ j, eigenEnergy D a j ≤ eigenEnergy D a (σ k) → j ∈ T) : k + 1 ≤ T.card := by
  have hσ' := (isEigenOrdering_def D a σ).mp hσ
  have himg : (Finset.range (k + 1)).image σ ⊆ T := Finset.image_subset_iff.mpr fun r hr ↦
    hle (σ r) (hσ'.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  simpa using (Finset.card_image_of_injective _ hσ'.1.injective).symm.trans_le
    (Finset.card_le_card himg)

private lemma ord_eq_of_lt_and_le {D : ℕ} {a : Fin D → ℝ} {σ : ℕ → ModeIndex D}
    (hσ : IsEigenOrdering D a σ) {m₀ : ModeIndex D} {n : ℕ} (S : Finset (ModeIndex D))
    (hcard : S.card = n) (hS_lt : ∀ j ∈ S, eigenEnergy D a j < eigenEnergy D a m₀)
    (hle : ∀ j, eigenEnergy D a j ≤ eigenEnergy D a m₀ → j = m₀ ∨ j ∈ S) : σ n = m₀ := by
  let e := Equiv.ofBijective σ ((isEigenOrdering_def D a σ).mp hσ).1
  let k := e.symm m₀; have hk : σ k = m₀ := e.apply_symm_apply m₀
  have h1 := card_le_of_lt_ord hσ S fun j hj ↦ hk.symm ▸ hS_lt j hj
  have h2 := succ_le_card_of_le_ord hσ (insert m₀ S) fun j hj ↦
    Finset.mem_insert.mpr (hle j (hk ▸ hj))
  have := Finset.card_insert_le m₀ S; exact (by omega : k = n) ▸ hk

private def mkMode2 (x y : ℕ+) : ModeIndex 2 := ![x, y]
private lemma mode2_eq_of_vals {j : ModeIndex 2} (x y : ℕ+)
    (hx : (j 0 : ℕ) = (x : ℕ)) (hy : (j 1 : ℕ) = (y : ℕ)) : j = mkMode2 x y := by
  ext r; fin_cases r <;> [exact PNat.coe_inj.mp hx; exact PNat.coe_inj.mp hy]
private lemma latticeEnergy_mkMode2 (a : Fin 2 → ℝ) (x y : ℕ+) :
    latticeEnergy 2 a (mkMode2 x y) = a 0 * (x : ℝ) ^ 2 + a 1 * (y : ℝ) ^ 2 := by
  rw [latticeEnergy_def, Fin.sum_univ_two]; rfl
private lemma latticeEnergy_mode2 (a : Fin 2 → ℝ) (j : ModeIndex 2) :
    latticeEnergy 2 a j = a 0 * ((j 0 : ℕ) : ℝ) ^ 2 + a 1 * ((j 1 : ℕ) : ℝ) ^ 2 := by
  rw [latticeEnergy_def, Fin.sum_univ_two]
private def sevenModes : Finset (ModeIndex 2) :=
  {mkMode2 1 1, mkMode2 2 1, mkMode2 3 1, mkMode2 4 1, mkMode2 1 2, mkMode2 2 2, mkMode2 3 2}

private lemma mem_sevenModes_of_nat {j : ModeIndex 2}
    (h : ((j 0 : ℕ) ≤ 4 ∧ (j 1 : ℕ) = 1) ∨ ((j 0 : ℕ) ≤ 3 ∧ (j 1 : ℕ) = 2)) :
    j ∈ sevenModes := by
  have hx := (j 0).pos; rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · interval_cases hv : (j 0 : ℕ) <;>
      [rw [mode2_eq_of_vals 1 1 hv h1]; rw [mode2_eq_of_vals 2 1 hv h1];
        rw [mode2_eq_of_vals 3 1 hv h1]; rw [mode2_eq_of_vals 4 1 hv h1]] <;> decide
  · interval_cases hv : (j 0 : ℕ) <;>
      [rw [mode2_eq_of_vals 1 2 hv h1]; rw [mode2_eq_of_vals 2 2 hv h1];
        rw [mode2_eq_of_vals 3 2 hv h1]] <;> decide

private lemma nat_le_of_mul_sq_lt {c : ℝ} (hc : 0 < c) {n B : ℕ}
    (h : c * (n : ℝ) ^ 2 < c * ((B + 1 : ℕ) : ℝ) ^ 2) : n ≤ B := by
  by_contra hgt
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show B + 1 ≤ n by omega) : ((B + 1 : ℕ) : ℝ) ≤ n) 2) hc.le]

private lemma mode2_coeff_le_term {a : Fin 2 → ℝ} (ha : IsPosCoeffs a) (j : ModeIndex 2)
    (r : Fin 2) : a r ≤ a r * ((j r : ℕ) : ℝ) ^ 2 :=
  le_mul_of_one_le_right ((isPosCoeffs_def a).mp ha r).le
    (one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (j r).pos : (1 : ℝ) ≤ ((j r : ℕ) : ℝ)))

private lemma sevenModes_energy_lt {a : Fin 2 → ℝ} (ha : IsPosCoeffs a) {E : ℝ}
    (h41 : 16 * a 0 + a 1 < E) (h32 : 9 * a 0 + 4 * a 1 < E) :
    ∀ j ∈ sevenModes, latticeEnergy 2 a j < E := fun j hj ↦ by
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 := ha' 0; have ha1 := ha' 1
  simp only [sevenModes, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [latticeEnergy_mkMode2] <;> linarith

private lemma le_E13_mem_T13 {a : Fin 2 → ℝ} (ha : IsPosCoeffs a) (h : a 1 < 3 * a 0)
    {j : ModeIndex 2} (hj : eigenEnergy 2 a j ≤ eigenEnergy 2 a (mkMode2 1 3)) :
    j = mkMode2 1 3 ∨ j ∈ sevenModes := by
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 := ha' 0; have ha1 := ha' 1
  rw [eigenEnergy_le_iff_latticeEnergy_le, latticeEnergy_mode2, latticeEnergy_mkMode2] at hj
  norm_num at hj; have hxsq := mode2_coeff_le_term ha j 0; have hysq := mode2_coeff_le_term ha j 1
  have hy_le : (j 1 : ℕ) ≤ 3 := nat_le_of_mul_sq_lt ha1 (by norm_num; linarith)
  have hx_le : (j 0 : ℕ) ≤ 4 := nat_le_of_mul_sq_lt ha0 (by norm_num; linarith)
  have hpos := (j 1).pos
  rcases lt_or_ge (j 1 : ℕ) 2 with hy1 | hy2
  · exact Or.inr (mem_sevenModes_of_nat (Or.inl ⟨hx_le, by omega⟩))
  · rcases eq_or_lt_of_le hy2 with hy2' | hy3'
    · have hx3 : (j 0 : ℕ) ≤ 3 := nat_le_of_mul_sq_lt ha0 (by
        rw [show ((j 1 : ℕ) : ℝ) = 2 by exact_mod_cast hy2'.symm] at hj
        norm_num at hj ⊢; linarith)
      exact Or.inr (mem_sevenModes_of_nat (Or.inr ⟨hx3, hy2'.symm⟩))
    · have hy3 : (j 1 : ℕ) = 3 := by omega
      have hx1 : (j 0 : ℕ) ≤ 1 := nat_le_of_mul_sq_lt ha0 (by
        rw [show ((j 1 : ℕ) : ℝ) = 3 by exact_mod_cast hy3] at hj; norm_num at hj ⊢; linarith)
      exact Or.inl (mode2_eq_of_vals 1 3
        (by have := (j 0).pos; simpa using (by omega : (j 0 : ℕ) = 1)) hy3)

private lemma le_E51_mem_T51 {a : Fin 2 → ℝ} (ha : IsPosCoeffs a) (h : 3 * a 0 < a 1)
    {j : ModeIndex 2} (hj : eigenEnergy 2 a j ≤ eigenEnergy 2 a (mkMode2 5 1)) :
    j = mkMode2 5 1 ∨ j ∈ sevenModes := by
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 := ha' 0; have ha1 := ha' 1
  rw [eigenEnergy_le_iff_latticeEnergy_le, latticeEnergy_mode2, latticeEnergy_mkMode2] at hj
  norm_num at hj; have hxsq := mode2_coeff_le_term ha j 0; have hysq := mode2_coeff_le_term ha j 1
  have hy_le : (j 1 : ℕ) ≤ 2 := nat_le_of_mul_sq_lt ha1 (by norm_num; linarith)
  have hx_le : (j 0 : ℕ) ≤ 5 := nat_le_of_mul_sq_lt ha0 (by norm_num; linarith)
  have hpos := (j 1).pos
  rcases eq_or_ne (j 1 : ℕ) 1 with hy1 | hy2
  · rcases eq_or_lt_of_le hx_le with hx5 | hx4
    · exact Or.inl (mode2_eq_of_vals 5 1 (by simpa using hx5) hy1)
    · exact Or.inr (mem_sevenModes_of_nat (Or.inl ⟨by omega, hy1⟩))
  · have hy2' : (j 1 : ℕ) = 2 := by omega
    have hx3 : (j 0 : ℕ) ≤ 3 := nat_le_of_mul_sq_lt ha0 (by
      rw [show ((j 1 : ℕ) : ℝ) = 2 by exact_mod_cast hy2'] at hj; norm_num at hj ⊢; linarith)
    exact Or.inr (mem_sevenModes_of_nat (Or.inr ⟨hx3, hy2'⟩))

private lemma mem_unionBasis9_of_seven {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) {a : Fin 2 → ℝ} (ha : IsPosCoeffs a)
    {m : ModeIndex 2} (h41 : 16 * a 0 + a 1 < latticeEnergy 2 a m)
    (h32 : 9 * a 0 + 4 * a 1 < latticeEnergy 2 a m)
    (hle : ∀ j, eigenEnergy 2 a j ≤ eigenEnergy 2 a m → j = m ∨ j ∈ sevenModes) :
    m ∈ unionBasisModes ord 9 := by
  rw [unionBasisModes_def]; refine ⟨a, ha, 7, by omega, ord_eq_of_lt_and_le (n := 7)
    ((isValidOrderingSelector_def 2 ord).mp hord a ha) sevenModes (by decide) (fun j hj ↦ ?_) hle⟩
  rw [eigenEnergy_lt_iff_latticeEnergy_lt]; exact sevenModes_energy_lt ha h41 h32 j hj

/-- In `D = 2`, mode `![1, 3]` appears at position `7` for `a = ![1, 2]`. -/
theorem mode13_mem_unionBasisModes_nine {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) : ![(1 : ℕ+), 3] ∈ unionBasisModes ord 9 := by
  change mkMode2 1 3 ∈ unionBasisModes ord 9; let a : Fin 2 → ℝ := ![1, 2]
  have ha : IsPosCoeffs a := (isPosCoeffs_def a).mpr fun r ↦ by fin_cases r <;> norm_num [a]
  exact mem_unionBasis9_of_seven hord ha (by norm_num [a, latticeEnergy_mkMode2])
    (by norm_num [a, latticeEnergy_mkMode2]) (fun j hj ↦ le_E13_mem_T13 ha (by norm_num [a]) hj)

/-- In `D = 2`, mode `![5, 1]` appears at position `7` for `a = ![1, 4]`. -/
theorem mode51_mem_unionBasisModes_nine {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) : ![(5 : ℕ+), 1] ∈ unionBasisModes ord 9 := by
  change mkMode2 5 1 ∈ unionBasisModes ord 9; let a : Fin 2 → ℝ := ![1, 4]
  have ha : IsPosCoeffs a := (isPosCoeffs_def a).mpr fun r ↦ by fin_cases r <;> norm_num [a]
  exact mem_unionBasis9_of_seven hord ha (by norm_num [a, latticeEnergy_mkMode2])
    (by norm_num [a, latticeEnergy_mkMode2]) (fun j hj ↦ le_E51_mem_T51 ha (by norm_num [a]) hj)

private lemma ne_of_insert7_le {a : Fin 2 → ℝ} {σ : ℕ → ModeIndex 2}
    (hσ : IsEigenOrdering 2 a σ) {m : ModeIndex 2}
    (hle : ∀ j, eigenEnergy 2 a j ≤ eigenEnergy 2 a m → j = m ∨ j ∈ sevenModes) :
    σ 8 ≠ m := fun hEq ↦ by
  have h1 := succ_le_card_of_le_ord hσ (insert m sevenModes) fun j hj ↦
    Finset.mem_insert.mpr (hle j (hEq ▸ hj))
  have h2 : (insert m sevenModes).card ≤ 8 := (Finset.card_insert_le _ _).trans (by decide)
  omega

private lemma ne_of_insert2_lt {a : Fin 2 → ℝ} (ha : IsPosCoeffs a) {σ : ℕ → ModeIndex 2}
    (hσ : IsEigenOrdering 2 a σ) (m₁ m₂ t : ModeIndex 2)
    (hcard : (insert m₁ (insert m₂ sevenModes)).card = 9)
    (hm : latticeEnergy 2 a m₁ < latticeEnergy 2 a t ∧
      latticeEnergy 2 a m₂ < latticeEnergy 2 a t ∧
      16 * a 0 + a 1 < latticeEnergy 2 a t ∧ 9 * a 0 + 4 * a 1 < latticeEnergy 2 a t) :
    σ 8 ≠ t := fun hEq ↦ by
  have hc1 := card_le_of_lt_ord hσ (insert m₁ (insert m₂ sevenModes)) fun j hj ↦ by
    rw [hEq, eigenEnergy_lt_iff_latticeEnergy_lt]
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hm.1
    · rcases Finset.mem_insert.mp hj' with rfl | hj7
      · exact hm.2.1
      · exact sevenModes_energy_lt ha hm.2.2.1 hm.2.2.2 j hj7
  omega

private lemma ord_eight_ne_of_ratio_ne {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) {a : Fin 2 → ℝ} (ha : IsPosCoeffs a)
    (h : a 1 ≠ 3 * a 0) : ord a 8 ≠ mkMode2 1 3 ∧ ord a 8 ≠ mkMode2 5 1 := by
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 := ha' 0; have ha1 := ha' 1
  have heig := (isValidOrderingSelector_def 2 ord).mp hord a ha
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨ne_of_insert7_le heig (fun j hj ↦ le_E13_mem_T13 ha hlt hj),
      ne_of_insert2_lt ha heig (mkMode2 4 2) (mkMode2 1 3) (mkMode2 5 1) (by decide) (by
        norm_num [latticeEnergy_mkMode2]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
  · exact ⟨ne_of_insert2_lt ha heig (mkMode2 4 2) (mkMode2 5 1) (mkMode2 1 3) (by decide) (by
        norm_num [latticeEnergy_mkMode2]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      ne_of_insert7_le heig (fun j hj ↦ le_E51_mem_T51 ha hgt hj)⟩

/-- In `D = 2` at `l = 9`, scale-invariant selectors satisfy `countFk ord 9 + 2 ≤ finrank W_9`. -/
theorem dim2_countFk_add_two_le_finrank_nine {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) (hscale : IsScaleInvariantSelector 2 ord) :
    countFk ord 9 + 2 ≤ Module.finrank ℝ (unionSubspaceW ord 9) := by
  rw [countFk_eq_modeSet_ncard, finrank_unionSubspaceW_eq hord 9]
  let S : Set (ModeIndex 2) := {i : ModeIndex 2 | ∃ a : Fin 2 → ℝ, IsPosCoeffs a ∧ ord a 8 = i}
  let ray : Fin 2 → ℝ := ![1, 3]
  have hray : IsPosCoeffs ray :=
    (isPosCoeffs_def ray).mpr fun r ↦ by fin_cases r <;> norm_num [ray]
  let mExtra : ModeIndex 2 := if ord ray 8 = mkMode2 1 3 then mkMode2 5 1 else mkMode2 1 3
  have hmExtra_mem : mExtra ∈ unionBasisModes ord 9 := by
    dsimp only [mExtra]; split_ifs
    exacts [mode51_mem_unionBasisModes_nine hord, mode13_mem_unionBasisModes_nine hord]
  have hmExtra_not : mExtra ∉ S := fun ⟨a, ha, ha_eq⟩ ↦ by
    by_cases hrat : a 1 = 3 * a 0
    · have hord_ray : ord a = ord ray := by
        rw [show a = fun j ↦ a 0 * ray j by ext j; fin_cases j <;> simp [ray, hrat, mul_comm]]
        exact (isScaleInvariantSelector_def 2 ord).mp hscale
          (a 0) ((isPosCoeffs_def a).mp ha 0) ray hray
      dsimp only [mExtra] at ha_eq; rw [hord_ray] at ha_eq; split_ifs at ha_eq with h13
      · exact (by decide : mkMode2 1 3 ≠ mkMode2 5 1) (h13.symm.trans ha_eq)
      · exact h13 ha_eq
    · have hne := ord_eight_ne_of_ratio_ne hord ha hrat
      dsimp only [mExtra] at ha_eq; split_ifs at ha_eq <;> [exact hne.2 ha_eq; exact hne.1 ha_eq]
  have ha1 : IsPosCoeffs (fun _ : Fin 2 ↦ (1 : ℝ)) := (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one
  have hone_mem : (fun _ : Fin 2 ↦ (1 : ℕ+)) ∈ unionBasisModes ord 9 := by
    rw [unionBasisModes_def]; exact ⟨fun _ ↦ 1, ha1, 0, by omega,
      ord_zero_eq_oneMode ha1 ((isValidOrderingSelector_def 2 ord).mp hord _ ha1)⟩
  have hone_not : (fun _ : Fin 2 ↦ (1 : ℕ+)) ∉ insert mExtra S := by
    rintro (heq | ⟨a, ha, ha_eq⟩)
    · dsimp only [mExtra] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · have heig := (isValidOrderingSelector_def 2 ord).mp hord a ha
      exact absurd (((isEigenOrdering_def 2 a (ord a)).mp heig).1.injective
        (ha_eq.trans (ord_zero_eq_oneMode ha heig).symm)) (by omega)
  have hsub : S ⊆ unionBasisModes ord 9 := fun i ⟨a, ha, hi⟩ ↦ by
    rw [unionBasisModes_def]; exact ⟨a, ha, 8, by omega, hi⟩
  have hfin := finite_unionBasisModes hord 9; have hSfin := hfin.subset hsub
  change (S.ncard + 1) + 1 ≤ (unionBasisModes ord 9).ncard
  rw [← Set.ncard_insert_of_notMem hmExtra_not hSfin,
    ← Set.ncard_insert_of_notMem hone_not (hSfin.insert mExtra)]
  exact Set.ncard_le_ncard
    (Set.insert_subset_iff.mpr ⟨hone_mem, Set.insert_subset_iff.mpr ⟨hmExtra_mem, hsub⟩⟩) hfin

/-- Disproof in `D = 2`: every scale-invariant valid selector fails `dim W_9 = #_F(9, 2) + 1`. -/
theorem theorem3_part2_refuted_dim2_scaleInvariant {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) (hscale : IsScaleInvariantSelector 2 ord) :
    Module.finrank ℝ (unionSubspaceW ord 9) ≠ countFk ord 9 + 1 :=
  ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _)
    (dim2_countFk_add_two_le_finrank_nine hord hscale))

/-- Existential refutation in `D = 2`: some valid selector violates `dim W_9 = #_F(9, 2) + 1`. -/
theorem theorem3_part2_refuted_dim2_exists :
    ∃ ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2, IsValidOrderingSelector 2 ord ∧
      Module.finrank ℝ (unionSubspaceW ord 9) ≠ countFk ord 9 + 1 :=
  ⟨scaledEigenOrder 2 (by omega), isValidOrderingSelector_scaledEigenOrder 2 (by omega),
    theorem3_part2_refuted_dim2_scaleInvariant
      (isValidOrderingSelector_scaledEigenOrder 2 (by omega))
      (isScaleInvariantSelector_scaledEigenOrder 2 (by omega))⟩

end Part2Refutations

/-! ### 3. Theorem 3 Part 3 Asymptotic Refutations (`D = 1` and `D = 2`) -/

section Part3Refutations

open Filter

/-- In dimension `D = 1`, `countFk ord k / k → 0` as `k → ∞` for every valid selector. -/
theorem theorem3_part3_refuted_dim1_tendsto_zero {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) :
    Tendsto
      (fun k : ℕ ↦ (countFk ord k : ℝ) / ((k : ℝ) * (Real.log k) ^ 0 / Nat.factorial 0))
      atTop (nhds 0) := by
  refine (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk; rw [dim1_countFk_eq_one hord hk]; simp

/-- Disproof in `D = 1`: the normalized ratio does not converge to `1` for any valid selector. -/
theorem theorem3_part3_refuted_dim1 {ord : (Fin 1 → ℝ) → ℕ → ModeIndex 1}
    (hord : IsValidOrderingSelector 1 ord) :
    ¬ Tendsto
      (fun k : ℕ ↦ (countFk ord k : ℝ) / ((k : ℝ) * (Real.log k) ^ 0 / Nat.factorial 0))
      atTop (nhds 1) := fun h ↦ by
  have h0 : (0 : ℝ) = 1 := tendsto_nhds_unique (theorem3_part3_refuted_dim1_tendsto_zero hord) h
  norm_num at h0

private lemma harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · cases m <;> [simp; omega]
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
      have h1 : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith [ih hm1]

private lemma card_eligibleModes_dim2_le {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 1 ≤ k)
    (hBk : B ≤ (k : ℝ)) : ((eligibleModes (Nat.floor B) 2).card : ℝ) ≤ B * (1 + Real.log k) := by
  let N := Nat.floor B
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hemp : eligibleModes N 2 = ∅ := by
      ext i; simp [mem_eligibleModes_iff, hN0, PNat.ne_zero]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hB (by linarith [Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)])
  · let tgt := (Finset.Icc 1 N).biUnion fun x ↦ (Finset.Icc 1 (N / x)).image fun y ↦ (x, y)
    let f : ModeIndex 2 → ℕ × ℕ := fun i ↦ ((i 0 : ℕ), (i 1 : ℕ))
    have hinj : Set.InjOn f (eligibleModes N 2 : Set (ModeIndex 2)) := fun _ _ _ _ heq ↦ by
      ext r; fin_cases r <;> [exact PNat.coe_inj.mp (congrArg Prod.fst heq);
        exact PNat.coe_inj.mp (congrArg Prod.snd heq)]
    have himg : (eligibleModes N 2).image f ⊆ tgt := Finset.image_subset_iff.mpr fun i hi ↦ by
      rw [mem_eligibleModes_iff, Fin.prod_univ_two] at hi; rw [Finset.mem_biUnion]
      exact ⟨(i 0 : ℕ), Finset.mem_Icc.mpr ⟨(i 0).pos,
          le_trans (Nat.le_mul_of_pos_right _ (i 1).pos) hi⟩,
        Finset.mem_image.mpr ⟨(i 1 : ℕ), Finset.mem_Icc.mpr ⟨(i 1).pos,
          Nat.le_div_iff_mul_le (i 0).pos |>.mpr (by simpa [mul_comm] using hi)⟩, rfl⟩⟩
    have hcard_le : (eligibleModes N 2).card ≤ ∑ x ∈ Finset.Icc 1 N, (N / x) :=
      (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card himg).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ ↦
          Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))))
    have hreal : ((eligibleModes N 2).card : ℝ) ≤ ∑ x ∈ Finset.Icc 1 N, B * ((1 : ℝ) / x) :=
      (by exact_mod_cast hcard_le :
        ((eligibleModes N 2).card : ℝ) ≤ ∑ x ∈ Finset.Icc 1 N, ((N / x : ℕ) : ℝ)).trans
        (Finset.sum_le_sum fun x hx ↦ by
          have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
          have hdiv : ((N / x : ℕ) : ℝ) ≤ (N : ℝ) / (x : ℝ) :=
            (le_div_iff₀ hx_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N x)
          exact hdiv.trans ((div_le_div_of_nonneg_right (Nat.floor_le hB) hx_pos.le).trans_eq
            (by ring)))
    have hharm : ∑ x ∈ Finset.Icc 1 N, B * ((1 : ℝ) / x) ≤ B * (1 + Real.log N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hNpos) hB
    have hlog := Real.log_le_log (by exact_mod_cast hNpos : (0 : ℝ) < N)
      (by exact_mod_cast Nat.floor_le_of_le hBk : (N : ℝ) ≤ k)
    exact (hreal.trans hharm).trans (mul_le_mul_of_nonneg_left (by linarith) hB)

private lemma strip_disjoint {a b c d y₁ y₂ : ℕ} (h : b < c) :
    Disjoint (Finset.Icc a b ×ˢ Finset.Icc 1 y₁) (Finset.Icc c d ×ˢ Finset.Icc 1 y₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_product.mp h1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_product.mp h2).1).1; omega

private lemma strip_card_gt {a b c : ℕ} {u₀ u₁ v₀ : ℝ} (hab : a ≤ b) (hu : 0 ≤ u₁ - u₀ - 1)
    (hv : 0 ≤ v₀ - 1) (ha : (a : ℝ) ≤ u₀) (hb : u₁ < (b : ℝ) + 1) (hc : v₀ < (c : ℝ) + 1) :
    (u₁ - u₀ - 1) * (v₀ - 1) < (((Finset.Icc (a + 1) b ×ˢ Finset.Icc 1 c).card : ℕ) : ℝ) := by
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
    show b + 1 - (a + 1) = b - a by omega, Nat.cast_mul, Nat.cast_sub hab]
  exact mul_lt_mul'' (by linarith) (by linarith) hu hv

private lemma rect_mem_bounds {p : ℕ × ℕ} {xlo xhi yhi : ℕ} {X Y : ℝ} (c1 c2 : ℝ)
    (hp : p ∈ Finset.Icc xlo xhi ×ˢ Finset.Icc 1 yhi) (hxlo : 1 ≤ xlo)
    (hxh : (xhi : ℝ) ≤ c1 * X) (hyh : (yhi : ℝ) ≤ c2 * Y) (hc : c1 ^ 2 + c2 ^ 2 < 1) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      ∃ a b : ℝ, (p.1 : ℝ) ≤ a * X ∧ (p.2 : ℝ) ≤ b * Y ∧ a ^ 2 + b ^ 2 < 1 :=
  ⟨hxlo.trans (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1,
    (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1, c1, c2,
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2) hxh,
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).2) hyh, hc⟩

private lemma quarter_ellipse_count_gt {X Y : ℝ} (hX : 64 ≤ X) (hY : 64 ≤ Y) :
    ∃ R : Finset (ℕ × ℕ), (151 / 256 : ℝ) * (X * Y) < (R.card : ℝ) ∧
      ∀ p ∈ R, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        ∃ c1 c2 : ℝ, (p.1 : ℝ) ≤ c1 * X ∧ (p.2 : ℝ) ≤ c2 * Y ∧ c1 ^ 2 + c2 ^ 2 < 1 := by
  let x₁ := Nat.floor ((1 / 4 : ℝ) * X); let x₂ := Nat.floor ((1 / 2 : ℝ) * X)
  let x₃ := Nat.floor ((3 / 4 : ℝ) * X); let x₄ := Nat.floor ((15 / 16 : ℝ) * X)
  let y₁ := Nat.floor ((15 / 16 : ℝ) * Y); let y₂ := Nat.floor ((13 / 16 : ℝ) * Y)
  let y₃ := Nat.floor ((10 / 16 : ℝ) * Y); let y₄ := Nat.floor ((5 / 16 : ℝ) * Y)
  have hx12 : x₁ ≤ x₂ := Nat.floor_mono (by linarith)
  have hx23 : x₂ ≤ x₃ := Nat.floor_mono (by linarith)
  have hx34 : x₃ ≤ x₄ := Nat.floor_mono (by linarith)
  let R₁ := Finset.Icc 1 x₁ ×ˢ Finset.Icc 1 y₁
  let R₂ := Finset.Icc (x₁ + 1) x₂ ×ˢ Finset.Icc 1 y₂
  let R₃ := Finset.Icc (x₂ + 1) x₃ ×ˢ Finset.Icc 1 y₃
  let R₄ := Finset.Icc (x₃ + 1) x₄ ×ˢ Finset.Icc 1 y₄
  have hd12 : Disjoint R₁ R₂ := strip_disjoint (Nat.lt_succ_self _)
  have hd123 : Disjoint (R₁ ∪ R₂) R₃ := Finset.disjoint_union_left.mpr
    ⟨strip_disjoint (by omega), strip_disjoint (Nat.lt_succ_self _)⟩
  have hd1234 : Disjoint (R₁ ∪ R₂ ∪ R₃) R₄ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨strip_disjoint (by omega), strip_disjoint (by omega)⟩,
      strip_disjoint (Nat.lt_succ_self _)⟩
  have hR1 := strip_card_gt (a := 0) (b := x₁) (c := y₁) (u₀ := 0) (u₁ := (1 / 4 : ℝ) * X)
    (v₀ := (15 / 16 : ℝ) * Y) (Nat.zero_le _) (by linarith) (by linarith) (by simp)
    (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  have hR2 := strip_card_gt (a := x₁) (b := x₂) (c := y₂) (u₀ := (1 / 4 : ℝ) * X)
    (u₁ := (1 / 2 : ℝ) * X) (v₀ := (13 / 16 : ℝ) * Y) hx12 (by linarith) (by linarith)
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  have hR3 := strip_card_gt (a := x₂) (b := x₃) (c := y₃) (u₀ := (1 / 2 : ℝ) * X)
    (u₁ := (3 / 4 : ℝ) * X) (v₀ := (10 / 16 : ℝ) * Y) hx23 (by linarith) (by linarith)
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  have hR4 := strip_card_gt (a := x₃) (b := x₄) (c := y₄) (u₀ := (3 / 4 : ℝ) * X)
    (u₁ := (15 / 16 : ℝ) * X) (v₀ := (5 / 16 : ℝ) * Y) hx34 (by linarith) (by linarith)
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  have hX64 : 64 * X ≤ X * Y := by nlinarith
  have hY64 : 64 * Y ≤ X * Y := by nlinarith
  have hS_eq : ((1 / 4 : ℝ) * X - 0 - 1) * ((15 / 16 : ℝ) * Y - 1) +
      ((1 / 2 : ℝ) * X - (1 / 4 : ℝ) * X - 1) * ((13 / 16 : ℝ) * Y - 1) +
      ((3 / 4 : ℝ) * X - (1 / 2 : ℝ) * X - 1) * ((10 / 16 : ℝ) * Y - 1) +
      ((15 / 16 : ℝ) * X - (3 / 4 : ℝ) * X - 1) * ((5 / 16 : ℝ) * Y - 1) =
      (167 / 256 : ℝ) * (X * Y) - (15 / 16 : ℝ) * X - (43 / 16 : ℝ) * Y + 4 := by ring
  refine ⟨R₁ ∪ R₂ ∪ R₃ ∪ R₄, by
    rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]; push_cast; linarith, fun p hp ↦ ?_⟩
  simp only [Finset.mem_union] at hp; rcases hp with ((hp1 | hp2) | hp3) | hp4
  · exact rect_mem_bounds (1 / 4) (15 / 16) hp1 (le_refl 1)
      (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)) (by norm_num)
  · exact rect_mem_bounds (1 / 2) (13 / 16) hp2 (by omega)
      (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)) (by norm_num)
  · exact rect_mem_bounds (3 / 4) (10 / 16) hp3 (by omega)
      (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)) (by norm_num)
  · exact rect_mem_bounds (15 / 16) (5 / 16) hp4 (by omega)
      (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)) (by norm_num)

private lemma le_sqrt_div_of_mul_sq {a E c : ℝ} (ha : 0 < a)
    (h : a * c ^ 2 ≤ a * (Real.sqrt (E / a)) ^ 2) : c ≤ Real.sqrt (E / a) := by
  have := (mul_le_mul_iff_right₀ ha).mp h; have := Real.sqrt_nonneg (E / a); nlinarith

private lemma dim2_prod_le_floor_of_large {a : Fin 2 → ℝ} (ha : IsPosCoeffs a)
    {σ : ℕ → ModeIndex 2} (hσ : IsEigenOrdering 2 a σ) {k : ℕ}
    {i : ModeIndex 2} (hi : σ (k - 1) = i) (hi0 : 64 ≤ (i 0 : ℕ)) (hi1 : 64 ≤ (i 1 : ℕ)) :
    (i 0 : ℕ) * (i 1 : ℕ) ≤ Nat.floor ((128 / 151 : ℝ) * k) := by
  have ha' := (isPosCoeffs_def a).mp ha; have ha0 := ha' 0; have ha1 := ha' 1
  let E : ℝ := latticeEnergy 2 a i
  have hE_eq : E = a 0 * ((i 0 : ℕ) : ℝ) ^ 2 + a 1 * ((i 1 : ℕ) : ℝ) ^ 2 :=
    latticeEnergy_mode2 a i
  have hi0_r : (64 : ℝ) ≤ ((i 0 : ℕ) : ℝ) := by exact_mod_cast hi0
  have hi1_r : (64 : ℝ) ≤ ((i 1 : ℕ) : ℝ) := by exact_mod_cast hi1
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  let X := Real.sqrt (E / a 0); let Y := Real.sqrt (E / a 1)
  have ha0X : a 0 * X ^ 2 = E := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ha0.ne']
  have ha1Y : a 1 * Y ^ 2 = E := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ha1.ne']
  have hX_ge : 64 ≤ X := le_sqrt_div_of_mul_sq ha0 (by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (64 : ℝ) ^ 2 ≤ ((i 0 : ℕ) : ℝ) ^ 2)
      ha0.le, show 0 ≤ a 1 * ((i 1 : ℕ) : ℝ) ^ 2 by positivity])
  have hY_ge : 64 ≤ Y := le_sqrt_div_of_mul_sq ha1 (by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (64 : ℝ) ^ 2 ≤ ((i 1 : ℕ) : ℝ) ^ 2)
      ha1.le, show 0 ≤ a 0 * ((i 0 : ℕ) : ℝ) ^ 2 by positivity])
  have hXY_prod : 2 * ((i 0 : ℕ) : ℝ) * ((i 1 : ℕ) : ℝ) ≤ X * Y := by
    have ham : 4 * a 0 * a 1 * ((i 0 : ℕ) : ℝ) ^ 2 * ((i 1 : ℕ) : ℝ) ^ 2 ≤ E ^ 2 := by
      rw [hE_eq]; nlinarith [sq_nonneg (a 0 * ((i 0 : ℕ) : ℝ) ^ 2 - a 1 * ((i 1 : ℕ) : ℝ) ^ 2)]
    have := (mul_le_mul_iff_right₀ (mul_pos ha0 ha1)).mp (by
      calc a 0 * a 1 * (2 * ((i 0 : ℕ) : ℝ) * ((i 1 : ℕ) : ℝ)) ^ 2
          = 4 * a 0 * a 1 * ((i 0 : ℕ) : ℝ) ^ 2 * ((i 1 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ E ^ 2 := ham
        _ = (a 0 * X ^ 2) * (a 1 * Y ^ 2) := by rw [ha0X, ha1Y]; ring
        _ = a 0 * a 1 * (X * Y) ^ 2 := by ring)
    have := mul_nonneg (Real.sqrt_nonneg (E / a 0)) (Real.sqrt_nonneg (E / a 1)); nlinarith
  obtain ⟨R, hR_gt, hR_prop⟩ := quarter_ellipse_count_gt hX_ge hY_ge
  have hσ' := (isEigenOrdering_def 2 a σ).mp hσ; let e := Equiv.ofBijective σ hσ'.1
  let toMode : ℕ × ℕ → ModeIndex 2 := fun p ↦ ![⟨max p.1 1, by omega⟩, ⟨max p.2 1, by omega⟩]
  have hvals (p : ℕ × ℕ) (hp : p ∈ R) : (toMode p 0 : ℕ) = p.1 ∧ (toMode p 1 : ℕ) = p.2 :=
    ⟨max_eq_left (hR_prop p hp).1, max_eq_left (hR_prop p hp).2.1⟩
  have hR_le_k : R.card ≤ k := by
    have himg : R.image (fun p ↦ e.symm (toMode p)) ⊆ Finset.range (k - 1) :=
      Finset.image_subset_iff.mpr fun p hp ↦ by
        rw [Finset.mem_range]; obtain ⟨_, _, c1, c2, hpx, hpy, hc⟩ := hR_prop p hp
        have hx2 : a 0 * (p.1 : ℝ) ^ 2 ≤ c1 ^ 2 * E := by
          rw [← ha0X]; nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hpx 2]
        have hy2 : a 1 * (p.2 : ℝ) ^ 2 ≤ c2 ^ 2 * E := by
          rw [← ha1Y]; nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hpy 2]
        have hEp : eigenEnergy 2 a (toMode p) < eigenEnergy 2 a (σ (k - 1)) := by
          rw [eigenEnergy_lt_iff_latticeEnergy_lt, hi, latticeEnergy_mode2,
            (hvals p hp).1, (hvals p hp).2]; nlinarith
        by_contra hge; have h2 := hσ'.2 (not_lt.mp hge); dsimp only at h2
        rw [show σ (e.symm (toMode p)) = toMode p from e.apply_symm_apply _] at h2
        exact (not_le_of_gt hEp) h2
    have hinj : Set.InjOn (fun p ↦ e.symm (toMode p)) (R : Set (ℕ × ℕ)) := fun p hp q hq heq ↦ by
      have h' := e.symm.injective heq; have := hvals p hp; have := hvals q hq
      have := congrArg PNat.val (congrFun h' 0); have := congrArg PNat.val (congrFun h' 1)
      ext <;> omega
    exact (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_card himg).trans ((Finset.card_range (k - 1)).le.trans (Nat.sub_le k 1)))
  exact Nat.le_floor (by
    have hk_r : (R.card : ℝ) ≤ k := by exact_mod_cast hR_le_k
    have := mul_le_mul_of_nonneg_left hXY_prod (by norm_num : (0 : ℝ) ≤ 151 / 256)
    rw [Nat.cast_mul]; linarith)

private lemma card_filter_lt64_aux (Sf : Finset (ModeIndex 2)) (k : ℕ)
    (π₁ π₂ : ModeIndex 2 → ℕ+) (hinj : Function.Injective (fun i ↦ (π₁ i, π₂ i)))
    (hbd : ∀ i ∈ Sf, (π₁ i : ℕ) * (π₂ i : ℕ) ≤ k) :
    (Sf.filter fun i ↦ (π₁ i : ℕ) < 64).card ≤ 63 * k := by
  let g : ModeIndex 2 → ℕ × ℕ := fun i ↦ ((π₁ i : ℕ), (π₂ i : ℕ))
  have hginj : Function.Injective g := fun _ _ heq ↦ hinj <| Prod.ext
    (PNat.coe_inj.mp (congrArg Prod.fst heq)) (PNat.coe_inj.mp (congrArg Prod.snd heq))
  have himg : (Sf.filter fun i ↦ (π₁ i : ℕ) < 64).image g ⊆ Finset.Icc 1 63 ×ˢ Finset.Icc 1 k :=
    Finset.image_subset_iff.mpr fun i hi ↦ by
      have hi_m := Finset.mem_filter.mp hi
      dsimp only [g]; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨(π₁ i).pos, Nat.lt_succ_iff.mp hi_m.2⟩,
        ⟨(π₂ i).pos, le_trans (Nat.le_mul_of_pos_left _ (π₁ i).pos) (hbd i hi_m.1)⟩⟩
  calc (Sf.filter fun i ↦ (π₁ i : ℕ) < 64).card
      = ((Sf.filter fun i ↦ (π₁ i : ℕ) < 64).image g).card :=
        (Finset.card_image_of_injective _ hginj).symm
    _ ≤ (Finset.Icc 1 63 ×ˢ Finset.Icc 1 k).card := Finset.card_le_card himg
    _ = 63 * k := by rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp

/-- Upper bound `countFk ord k ≤ 126 * k + (128 / 151) * k * (1 + Real.log k)` (`1 ≤ k`). -/
theorem dim2_countFk_le_bound {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) {k : ℕ} (hk : 1 ≤ k) :
    (countFk ord k : ℝ) ≤ 126 * (k : ℝ) + (128 / 151 : ℝ) * (k : ℝ) * (1 + Real.log k) := by
  classical
  rw [countFk_eq_modeSet_ncard]
  let S : Set (ModeIndex 2) :=
    {i : ModeIndex 2 | ∃ a : Fin 2 → ℝ, IsPosCoeffs a ∧ ord a (k - 1) = i}
  let Sf : Finset (ModeIndex 2) := (eligibleModes k 2).filter fun i ↦ i ∈ S
  have hSf_eq : (Sf : Set (ModeIndex 2)) = S := by
    ext i; simp only [Sf, Finset.mem_coe, Finset.mem_filter, mem_eligibleModes_iff,
      and_iff_right_iff_imp]
    rintro ⟨a, ha, rfl⟩; exact mem_eligibleModes_iff.mp
      (prod_le_of_pos_le ha ((isValidOrderingSelector_def 2 ord).mp hord a ha) (by omega))
  change (S.ncard : ℝ) ≤ _; rw [← hSf_eq, Set.ncard_coe_finset]
  have hSf_prod : ∀ i ∈ Sf, (i 0 : ℕ) * (i 1 : ℕ) ≤ k := fun i hi ↦ by
    simpa [Fin.prod_univ_two] using mem_eligibleModes_iff.mp (Finset.mem_filter.mp hi).1
  let Af := Sf.filter fun i ↦ (i 0 : ℕ) < 64; let Bf := Sf.filter fun i ↦ (i 1 : ℕ) < 64
  let Cf := Sf.filter fun i ↦ 64 ≤ (i 0 : ℕ) ∧ 64 ≤ (i 1 : ℕ)
  have hSf_sub : Sf ⊆ Af ∪ Bf ∪ Cf := fun i hi ↦ by
    simp only [Af, Bf, Cf, Finset.mem_union, Finset.mem_filter, hi, true_and]; omega
  let N := Nat.floor ((128 / 151 : ℝ) * k)
  have hCf_card : Cf.card ≤ (eligibleModes N 2).card := Finset.card_le_card fun i hi ↦ by
    obtain ⟨hiSf, hi0, hi1⟩ := Finset.mem_filter.mp hi
    obtain ⟨a, ha, rfl⟩ := (Finset.mem_filter.mp hiSf).2
    rw [mem_eligibleModes_iff, Fin.prod_univ_two]
    exact dim2_prod_le_floor_of_large ha
      ((isValidOrderingSelector_def 2 ord).mp hord a ha) rfl hi0 hi1
  have hSf_card : (Sf.card : ℝ) ≤ Af.card + Bf.card + Cf.card := by
    exact_mod_cast (Finset.card_le_card hSf_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hinj0 : Function.Injective (fun i : ModeIndex 2 ↦ (i 0, i 1)) := fun _ _ h ↦ by
    ext r; fin_cases r <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hA_real : (Af.card : ℝ) ≤ 63 * (k : ℝ) := by
    exact_mod_cast card_filter_lt64_aux Sf k (fun i ↦ i 0) (fun i ↦ i 1) hinj0 hSf_prod
  have hB_real : (Bf.card : ℝ) ≤ 63 * (k : ℝ) := by
    exact_mod_cast card_filter_lt64_aux Sf k (fun i ↦ i 1) (fun i ↦ i 0)
      (fun _ _ h ↦ hinj0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      fun i hi ↦ by rw [mul_comm]; exact hSf_prod i hi
  have hC_real : (Cf.card : ℝ) ≤ (128 / 151 : ℝ) * k * (1 + Real.log k) :=
    (by exact_mod_cast hCf_card : (Cf.card : ℝ) ≤ ((eligibleModes N 2).card : ℝ)).trans
      (card_eligibleModes_dim2_le (by positivity) hk
        (mul_le_of_le_one_left (Nat.cast_nonneg k) (by norm_num)))
  linarith

/-- In `D = 2`, `limsup (fun k ↦ countFk ord k / (k * Real.log k)) atTop ≤ 128 / 151`. -/
theorem dim2_countFk_limsup_le {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) :
    limsup (fun k : ℕ ↦ (countFk ord k : ℝ) / ((k : ℝ) * Real.log k)) atTop ≤
      (128 / 151 : ℝ) := by
  let u : ℕ → ℝ := fun k ↦ (countFk ord k : ℝ) / ((k : ℝ) * Real.log k)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (by cases k <;> [simp; exact Real.log_nonneg (by norm_cast; omega)]))
  have hbound : ∀ᶠ k : ℕ in atTop,
      u k ≤ (128 / 151 : ℝ) + (126 + 128 / 151 : ℝ) / Real.log k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : 1 ≤ k := by omega
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hle := dim2_countFk_le_bound hord hk1
    dsimp only [u]; rw [div_le_iff₀ (mul_pos (by exact_mod_cast hk1) hlog_pos)]
    have hmul : ((128 / 151 : ℝ) + (126 + 128 / 151 : ℝ) / Real.log k) * ((k : ℝ) * Real.log k) =
        126 * (k : ℝ) + (128 / 151 : ℝ) * (k : ℝ) * (1 + Real.log k) := by
      field_simp [hlog_pos.ne']; ring
    linarith
  have htend_rhs : Tendsto (fun k : ℕ ↦ (128 / 151 : ℝ) + (126 + 128 / 151 : ℝ) / Real.log k)
      atTop (nhds (128 / 151 : ℝ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hev_le : ∀ c : ℝ, (128 / 151 : ℝ) < c → ∀ᶠ k : ℕ in atTop, u k ≤ c := fun c hc ↦ by
    filter_upwards [hbound, htend_rhs.eventually_lt_const hc] with k h1 h2 using h1.trans h2.le
  have hco : atTop.IsCoboundedUnder (· ≤ ·) u :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hu_nonneg).frequently
  rw [limsup_le_iff' hco ⟨129 / 151, hev_le _ (by norm_num)⟩]; exact fun y hy ↦ hev_le y hy

/-- Disproof in `D = 2`: `countFk ord k / (k * Real.log k / 1!)` cannot converge to `1`. -/
theorem theorem3_part3_refuted_dim2 {ord : (Fin 2 → ℝ) → ℕ → ModeIndex 2}
    (hord : IsValidOrderingSelector 2 ord) :
    ¬ Tendsto
      (fun k : ℕ ↦ (countFk ord k : ℝ) / ((k : ℝ) * Real.log k / Nat.factorial 1))
      atTop (nhds 1) := fun htend ↦ by
  have hlim := dim2_countFk_limsup_le hord
  rw [(by simpa using htend : Tendsto (fun k : ℕ ↦ (countFk ord k : ℝ) / ((k : ℝ) * Real.log k))
    atTop (nhds 1)).limsup_eq] at hlim
  norm_num at hlim

end Part3Refutations

/-! ### 4. Standing-Hypothesis Non-Vacuity Witness -/

section NonvacuityWitness

/-- Concrete witness verifying the standing hypotheses of the Theorem 3 Parts 2 and 3 refutations
(`D = 1, 2`, positive coefficients, valid selectors, scale invariance) hold jointly. -/
theorem theorem3_refutations_nonvacuity_witness :
    ∃ (a1 : Fin 1 → ℝ) (a2 : Fin 2 → ℝ)
      (ord1 : (Fin 1 → ℝ) → ℕ → ModeIndex 1) (ord2 ord2s : (Fin 2 → ℝ) → ℕ → ModeIndex 2),
      IsPosCoeffs a1 ∧ IsPosCoeffs a2 ∧
      IsValidOrderingSelector 1 ord1 ∧ IsValidOrderingSelector 2 ord2 ∧
      IsValidOrderingSelector 2 ord2s ∧ IsScaleInvariantSelector 2 ord2s ∧
      ord2 a2 0 = (fun _ ↦ 1) ∧ ord2s a2 0 = (fun _ ↦ 1) ∧
      Module.finrank ℝ (unionSubspaceW ord1 3) ≠ countFk ord1 3 + 1 ∧
      Module.finrank ℝ (unionSubspaceW ord2s 9) ≠ countFk ord2s 9 + 1 ∧
      ¬ Filter.Tendsto
          (fun k : ℕ ↦ (countFk ord2 k : ℝ) / ((k : ℝ) * Real.log k / Nat.factorial 1))
          Filter.atTop (nhds 1) := by
  let a1 : Fin 1 → ℝ := ![1]; let a2 : Fin 2 → ℝ := ![1, 4]
  have ha1 : IsPosCoeffs a1 := (isPosCoeffs_def a1).mpr fun j ↦ by fin_cases j; norm_num [a1]
  have ha2 : IsPosCoeffs a2 := (isPosCoeffs_def a2).mpr fun j ↦ by fin_cases j <;> norm_num [a2]
  have h1 := isValidOrderingSelector_canonicalEigenOrder 1 (by omega)
  have h2 := isValidOrderingSelector_canonicalEigenOrder 2 (by omega)
  have h2s := isValidOrderingSelector_scaledEigenOrder 2 (by omega)
  have hs := isScaleInvariantSelector_scaledEigenOrder 2 (by omega)
  exact ⟨a1, a2, _, _, _, ha1, ha2, h1, h2, h2s, hs,
    ord_zero_eq_oneMode ha2 ((isValidOrderingSelector_def 2 _).mp h2 a2 ha2),
    ord_zero_eq_oneMode ha2 ((isValidOrderingSelector_def 2 _).mp h2s a2 ha2),
    theorem3_part2_refuted_dim1 h1 (by omega),
    theorem3_part2_refuted_dim2_scaleInvariant h2s hs, theorem3_part3_refuted_dim2 h2⟩

end NonvacuityWitness

end Papers.arxiv_2509_23249
