module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ray Li, Nikhil Shagrithaya, "Near-Optimal
   List-Recovery of Linear Code Families", arXiv:2502.13877 (v2),
   https://arxiv.org/abs/2502.13877. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.LocalCodeProperties
public import Papers.arxiv_2502_13877.Preliminaries
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Section 3: List-Recovery of Random Linear Codes

This module formalizes Section 3 and Theorem 1.1 of Ray Li and Nikhil Shagrithaya, *Near-Optimal
List-Recovery of Linear Code Families* (`arXiv:2502.13877v2`, lines 82–102 and 247–317):

1. Subspace list-recovery output list-size bound (Lemma 3.2 `\label{lem:tamo23}`, lines 258–262):
   `lemma_3_2_tamo_subspace_list_size` and `isListRecoverable_of_subspace_dim_le`.
2. Bad configurations (`IsBadConfiguration`, `ContainsBadConfiguration`), linear-span dimension
   reduction (`finrank_span_inter_listRecoveryBall_lt`), and the
   real-base `s`-ary entropy bound on list-recovery ball volume
   (`ncard_listRecoveryBall_div_pow_le_rpow_qaryEntropyReal`).
3. Equation (4) (`\label{eqn:entropy-req}`, line 291): `eqn_4_entropy_req` and
   `eqn_4_entropy_req_qaryEntropyBase`.
4. The Zyablov–Pinsker lemma for random linear codes (Lemma 3.3 `\label{lem:zp}`, lines 266–297):
   `lemma_3_3_zyablov_pinsker_badConfiguration_prob_le`, `lemma_3_3_zyablov_pinsker`, and
   `lemma_3_3_zyablov_pinsker_paper`.
5. The Gilbert–Varshamov relative distance bound for random linear codes (lines 305–306):
   `rlc_gilbert_varshamov_distance_prob`.
6. Near-optimal list-recovery of random linear codes (Theorem 3.1 `\label{thm:list-rec-rlcs}`,
   lines 249–254 and 300–316, and Theorem 1.1 `\label{thm:main-1}`, lines 88–91):
   `theorem_3_1_list_recovery_rlc`, `theorem_3_1_list_recovery_rlc_not_le`,
   `theorem_1_1_main_rlc`, `theorem_3_1_list_size_le_rpow`, `theorem_3_1_list_recovery_rlc_paper`,
   and joint non-vacuity witnesses (`theorem_3_1_nonvacuous_zmod_257`,
   `theorem_3_1_nonvacuous_ell_two`).

## Main declarations

* `Papers.arxiv_2502_13877.lemma_3_2_tamo_subspace_list_size`,
  `Papers.arxiv_2502_13877.isListRecoverable_of_subspace_dim_le`
* `Papers.arxiv_2502_13877.IsBadConfiguration`,
  `Papers.arxiv_2502_13877.ContainsBadConfiguration`,
  `Papers.arxiv_2502_13877.finrank_span_inter_listRecoveryBall_lt`,
  `Papers.arxiv_2502_13877.ncard_listRecoveryBall_div_pow_le_rpow_qaryEntropyReal`
* `Papers.arxiv_2502_13877.eqn_4_entropy_req`,
  `Papers.arxiv_2502_13877.eqn_4_entropy_req_qaryEntropyBase`
* `Papers.arxiv_2502_13877.lemma_3_3_zyablov_pinsker_badConfiguration_prob_le`,
  `Papers.arxiv_2502_13877.lemma_3_3_zyablov_pinsker`,
  `Papers.arxiv_2502_13877.lemma_3_3_zyablov_pinsker_paper`,
  `Papers.arxiv_2502_13877.rlc_gilbert_varshamov_distance_prob`
* `Papers.arxiv_2502_13877.theorem_3_1_list_recovery_rlc`,
  `Papers.arxiv_2502_13877.theorem_3_1_list_recovery_rlc_not_le`,
  `Papers.arxiv_2502_13877.theorem_1_1_main_rlc`,
  `Papers.arxiv_2502_13877.theorem_3_1_list_size_le_rpow`,
  `Papers.arxiv_2502_13877.theorem_3_1_list_recovery_rlc_paper`,
  `Papers.arxiv_2502_13877.theorem_3_1_nonvacuous_zmod_257`,
  `Papers.arxiv_2502_13877.theorem_3_1_nonvacuous_ell_two`

## Source correspondence

* `main.tex` (`arXiv:2502.13877v2`), Theorem 1.1
  (`\label{thm:main-1}`, lines 88–91) and Section 3 (`\label{sec:list-rec-rlcs}`, lines 247–317):
  Theorem 3.1,
  Lemma 3.2,
  Lemma 3.3,
  Equation (4).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2502_13877

/-! ### Subspace list-recovery bound (Tamo Lemma 3.1 / Section 3 Lemma 3.2) -/

section SubspaceBound

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [Nonempty ι]

-- Lemma 3.2 (`\label{lem:tamo23}`, `main.tex` lines 258–262), single-ball form.
/-- If a linear code `C` on a nonempty finite coordinate set has relative distance at least
`δ > ε / 2` (with `0 < ε` and `δ ≤ 1`), and for input lists `S : ι → Finset F` of size `ℓ` the
output list `(C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S` lies in a subspace `V ≤ C` of
dimension at most `r`, then the output list has cardinality at most `(2 * ℓ / ε) ^ r`. -/
theorem lemma_3_2_tamo_subspace_list_size
    {C : TauCeti.LinearCode F ι} {δ ε : ℝ} {ℓ r : ℕ}
    (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    (hdist : HasRelativeDistance C δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card = ℓ)
    {V : Submodule F (ι → F)} (hVC : V ≤ C) (hr : Module.finrank F V ≤ r)
    (hsub : (C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S ⊆ (V : Set (ι → F))) :
    (((C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ r := by
  have hsub_inter :
      (C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S ⊆
        (V : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S :=
    fun x hx ↦ ⟨hsub hx, hx.2⟩
  have hV_dist : ∀ w ∈ V, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ) :=
    fun w hw ↦ (hasRelativeDistance_iff.mp hdist) w (hVC hw)
  have hV_fin : ((V : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).Finite :=
    InformationTheory.finite_subspace_inter_listRecoveryBall
      hε hεδ (fun i ↦ (hS i).le) V hV_dist
  have hle_V :
      (((C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
        (((V : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub_inter hV_fin)
  exact hle_V.trans
    (InformationTheory.ncard_subspace_inter_listRecoveryBall_le hε hεδ hδ1
      (fun i ↦ (hS i).le) V hr hV_dist)

-- Lemma 3.2 (`\label{lem:tamo23}`, `main.tex` lines 258–262), code list-recoverability form.
/-- If a linear code `C` on a nonempty finite coordinate set has relative distance at least
`δ > ε / 2` (with `0 < ε` and `δ ≤ 1`), and every `(δ - ε / 2)`-radius `ℓ`-list-recovery output
list of `C` is contained in a subspace `V ≤ C` of dimension at most `r`, then `C` is
`(δ - ε / 2, ℓ, ⌊(2 * ℓ / ε) ^ r⌋₊)`-list-recoverable. -/
theorem isListRecoverable_of_subspace_dim_le
    {C : TauCeti.LinearCode F ι} {δ ε : ℝ} {ℓ r : ℕ}
    (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    (hdist : HasRelativeDistance C δ)
    (hsub : ∀ S : ι → Finset F, (∀ i, (S i).card = ℓ) →
      ∃ V : Submodule F (ι → F), V ≤ C ∧ Module.finrank F V ≤ r ∧
        (C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S ⊆ (V : Set (ι → F))) :
    IsListRecoverable (C : Set (ι → F)) (δ - ε / 2) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ r⌋₊ :=
  InformationTheory.isListRecoverable_of_subspace_dim_le hε hεδ hδ1
    (hasRelativeDistance_iff.mp hdist) hsub

end SubspaceBound

/-! ### Bad configurations, span dimension reduction, and list-recovery ball volume -/

section BadConfigurationsAndBallVolume

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

/-- An `r`-tuple of vectors `V : Fin r → (Fin n → F)` is a **bad configuration** for radius `ρ`
and input list size `ℓ` (`main.tex` lines 276–278) if `V` is `F`-linearly independent and all `r`
vectors of `V` lie in some `ρ`-radius `ℓ`-list-recovery ball. -/
def IsBadConfiguration (ρ : ℝ) (ℓ r : ℕ) (V : Fin r → (Fin n → F)) : Prop :=
  LinearIndependent F V ∧
    ∃ S : Fin n → Finset F, (∀ i, (S i).card = ℓ) ∧ ∀ j : Fin r, V j ∈ listRecoveryBall ρ S

/-- Explicit conjunction formula for `IsBadConfiguration`. -/
theorem isBadConfiguration_def (ρ : ℝ) (ℓ r : ℕ) (V : Fin r → (Fin n → F)) :
    IsBadConfiguration ρ ℓ r V =
      (LinearIndependent F V ∧
        ∃ S : Fin n → Finset F, (∀ i, (S i).card = ℓ) ∧
          ∀ j : Fin r, V j ∈ listRecoveryBall ρ S) := (rfl)

/-- Unfolding equivalence for `IsBadConfiguration`. -/
@[simp, grind =]
theorem isBadConfiguration_iff {ρ : ℝ} {ℓ r : ℕ} {V : Fin r → (Fin n → F)} :
    IsBadConfiguration ρ ℓ r V ↔
      LinearIndependent F V ∧
        ∃ S : Fin n → Finset F, (∀ i, (S i).card = ℓ) ∧
          ∀ j : Fin r, V j ∈ listRecoveryBall ρ S :=
  Iff.rfl

/-- A linear code `C : TauCeti.LinearCode F (Fin n)` **contains a bad configuration** of size `r`
for radius `ρ` and input list size `ℓ` (`main.tex` lines 278–279) if there exists a bad
configuration `V : Fin r → (Fin n → F)` all of whose vectors belong to `C`. -/
def ContainsBadConfiguration (C : TauCeti.LinearCode F (Fin n)) (ρ : ℝ) (ℓ r : ℕ) : Prop :=
  ∃ V : Fin r → (Fin n → F),
    IsBadConfiguration ρ ℓ r V ∧ CodeContainsVectors (C : Set (Fin n → F)) V

/-- Explicit existential formula for `ContainsBadConfiguration`. -/
theorem containsBadConfiguration_def (C : TauCeti.LinearCode F (Fin n)) (ρ : ℝ) (ℓ r : ℕ) :
    ContainsBadConfiguration C ρ ℓ r =
      (∃ V : Fin r → (Fin n → F),
        IsBadConfiguration ρ ℓ r V ∧ CodeContainsVectors (C : Set (Fin n → F)) V) := (rfl)

/-- Unfolding equivalence for `ContainsBadConfiguration`. -/
@[simp, grind =]
theorem containsBadConfiguration_iff {C : TauCeti.LinearCode F (Fin n)} {ρ : ℝ} {ℓ r : ℕ} :
    ContainsBadConfiguration C ρ ℓ r ↔
      ∃ V : Fin r → (Fin n → F),
        IsBadConfiguration ρ ℓ r V ∧ CodeContainsVectors (C : Set (Fin n → F)) V :=
  Iff.rfl

/-- If `C` contains no bad configuration of size `r`, then for every tuple of input lists
`S : Fin n → Finset F` of size `ℓ`, the `F`-span `V` of
`(C : Set (Fin n → F)) ∩ listRecoveryBall ρ S` satisfies `V ≤ C`,
`(C : Set (Fin n → F)) ∩ listRecoveryBall ρ S ⊆ V`, and `Module.finrank F V < r`
(`Module.finrank F V ≤ r - 1`). -/
theorem finrank_span_inter_listRecoveryBall_lt
    [Finite F] {C : TauCeti.LinearCode F (Fin n)} {ρ : ℝ} {ℓ r : ℕ}
    (hnot : ¬ ContainsBadConfiguration C ρ ℓ r)
    {S : Fin n → Finset F} (hS : ∀ i, (S i).card = ℓ) :
    let V : Submodule F (Fin n → F) :=
      Submodule.span F ((C : Set (Fin n → F)) ∩ listRecoveryBall ρ S)
    V ≤ C ∧
      (C : Set (Fin n → F)) ∩ listRecoveryBall ρ S ⊆ (V : Set (Fin n → F)) ∧
      Module.finrank F V < r ∧ Module.finrank F V ≤ r - 1 := by
  classical
  dsimp only
  let X : Set (Fin n → F) := (C : Set (Fin n → F)) ∩ listRecoveryBall ρ S
  have hVC : Submodule.span F X ≤ C := Submodule.span_le.mpr Set.inter_subset_left
  have hXV : X ⊆ (Submodule.span F X : Set (Fin n → F)) := Submodule.subset_span
  have hlt : Module.finrank F (Submodule.span F X) < r := by
    by_contra! hge
    obtain ⟨B, hBX, hspanB, hliB⟩ := exists_linearIndependent F X
    let _ : Fintype B := Fintype.ofFinite B
    have hfinB : Module.finrank F (Submodule.span F X) = Fintype.card B := by
      rw [← hspanB]
      exact (finrank_span_set_eq_card hliB).trans (Set.toFinset_card B)
    have hrB : r ≤ (Finset.univ : Finset B).card := by
      simpa [hfinB] using hge
    obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq hrB
    let eT : Fin r ≃ T := (T.equivFinOfCardEq hTcard).symm
    let emb : Fin r → B := fun j ↦ (eT j).1
    have hemb_inj : Function.Injective emb :=
      fun j₁ j₂ h ↦ eT.injective (Subtype.ext h)
    let v : Fin r → (Fin n → F) := fun j ↦ (emb j).1
    have hli_v : LinearIndependent F v := hliB.comp emb hemb_inj
    have hvX : ∀ j : Fin r, v j ∈ X := fun j ↦ hBX (emb j).2
    exact hnot ⟨v, ⟨hli_v, S, hS, fun j ↦ (hvX j).2⟩,
      codeContainsVectors_iff.mpr fun j ↦ (hvX j).1⟩
  have hle : Module.finrank F (Submodule.span F X) ≤ r - 1 := Nat.le_sub_one_of_lt hlt
  exact ⟨hVC, hXV, hlt, hle⟩

private lemma rpow_qaryEntropyReal_mul_binom_weight {s : ℝ} {n m : ℕ}
    (hs : 2 ≤ s) (hm0 : 0 < m) (hmn : m < n) :
    s ^ ((n : ℝ) * Real.qaryEntropyReal s ((m : ℝ) / (n : ℝ))) *
      (((m : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) / (n : ℝ)) ^ (n - m)) = (s - 1) ^ m := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hm0.trans hmn)
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hp0 : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hm0) hn0
  have hp1 : (0 : ℝ) < 1 - (m : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn0]
    exact_mod_cast hmn
  have hlogs : Real.log s ≠ 0 := (Real.log_pos (by linarith)).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hs0, Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub hmn.le, Real.qaryEntropyReal_eq_logb]
  simp only [Real.logb]
  field_simp [hlogs, hn0.ne']
  ring

private lemma sum_choose_mul_sub_one_pow_le_rpow_qaryEntropyReal {s : ℝ} {n r : ℕ}
    (hs : 2 ≤ s) (hn : 1 ≤ n) (hr : (r : ℝ) / (n : ℝ) ≤ 1 - 1 / s) :
    ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (s - 1) ^ j ≤
      s ^ ((n : ℝ) * Real.qaryEntropyReal s ((r : ℝ) / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hr0) hn0
  have hp_lt_one : p < 1 := by linarith [show 0 < 1 / s by positivity]
  have hp1 : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hrn : r < n := by exact_mod_cast (div_lt_one hn0).mp hp_lt_one
  set lam : ℝ := p / ((s - 1) * (1 - p))
  have hlam0 : 0 < lam := div_pos hp0 (mul_pos hs1 hp1)
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (mul_pos hs1 hp1)]
    have hsp := mul_le_mul_of_nonneg_left hr hs0.le
    rw [show s * (1 - 1 / s) = s - 1 by field_simp [hs0.ne']] at hsp
    linarith
  have hsum_le :
      lam ^ r * (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (s - 1) ^ j) ≤
        (1 - p)⁻¹ ^ n := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ j ∈ Finset.range (r + 1), lam ^ r * ((n.choose j : ℝ) * (s - 1) ^ j) ≤
          ∑ j ∈ Finset.range (r + 1), lam ^ j * ((n.choose j : ℝ) * (s - 1) ^ j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow := pow_le_pow_of_le_one hlam0.le hlam1 hjr
      have hnonneg : 0 ≤ (n.choose j : ℝ) * (s - 1) ^ j := by positivity
      exact mul_le_mul_of_nonneg_right hpow hnonneg
    have hstep2 :
        ∑ j ∈ Finset.range (r + 1), lam ^ j * ((n.choose j : ℝ) * (s - 1) ^ j) ≤
          ∑ j ∈ Finset.range (n + 1), lam ^ j * ((n.choose j : ℝ) * (s - 1) ^ j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hrn.le))
        fun _ _ _ ↦ by positivity
    have hstep3 :
        ∑ j ∈ Finset.range (n + 1), lam ^ j * ((n.choose j : ℝ) * (s - 1) ^ j) =
          (1 - p)⁻¹ ^ n := by
      rw [show (1 - p)⁻¹ = (s - 1) * lam + 1 by
            dsimp [lam]; field_simp [hs1.ne', hp1.ne']; ring, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
    exact (hstep1.trans hstep2).trans_eq hstep3
  have hprod : lam ^ r * (1 - p) ^ n * s ^ ((n : ℝ) * Real.qaryEntropyReal s p) = 1 := by
    rw [show lam ^ r = p ^ r / ((s - 1) ^ r * (1 - p) ^ r) by
          dsimp [lam]; rw [div_pow, mul_pow],
      show (1 - p) ^ n = (1 - p) ^ r * (1 - p) ^ (n - r) by
          rw [← pow_add, Nat.add_sub_of_le hrn.le],
      show p ^ r / ((s - 1) ^ r * (1 - p) ^ r) * ((1 - p) ^ r * (1 - p) ^ (n - r)) *
          s ^ ((n : ℝ) * Real.qaryEntropyReal s p) =
          s ^ ((n : ℝ) * Real.qaryEntropyReal s p) * (p ^ r * (1 - p) ^ (n - r)) /
            (s - 1) ^ r by
          field_simp [hs1.ne', hp1.ne'],
      rpow_qaryEntropyReal_mul_binom_weight hs hr0 hrn,
      div_self (by positivity)]
  have h := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 - p) ^ n)
  have hinv : (1 - p) ^ n * (1 - p)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp1.ne', one_pow]
  have hpos : 0 < lam ^ r * (1 - p) ^ n := by positivity
  nlinarith

private lemma sum_choose_mul_sub_one_pow_floor_le_rpow_qaryEntropyReal {s ρ : ℝ} {n : ℕ}
    (hs : 2 ≤ s) (hn : 1 ≤ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 - 1 / s) :
    ∑ j ∈ Finset.range (⌊ρ * (n : ℝ)⌋₊ + 1), (n.choose j : ℝ) * (s - 1) ^ j ≤
      s ^ ((n : ℝ) * Real.qaryEntropyReal s ρ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hs1 : 1 < s := by linarith
  have hle_ρ : ((⌊ρ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ) ≤ ρ :=
    (div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hρ0 hn0.le))
  refine (sum_choose_mul_sub_one_pow_le_rpow_qaryEntropyReal hs hn (hle_ρ.trans hρ1)).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le hs1.le ?_
  refine mul_le_mul_of_nonneg_left ?_ hn0.le
  exact (Real.qaryEntropyReal_strictMonoOn hs1).monotoneOn
    ⟨by positivity, hle_ρ.trans hρ1⟩ ⟨hρ0, hρ1⟩ hle_ρ

/-- Upper bound on the cardinality of any `ρ`-radius `ℓ`-list-recovery ball in `Fin n → F`
(`main.tex` lines 274 and 282–289): if `∀ i, (S i).card = ℓ`, `1 ≤ n`, `1 ≤ ℓ`,
`2 * ℓ ≤ Fintype.card F`, `0 ≤ ρ`, and `ρ ≤ 1 - (ℓ : ℝ) / (Fintype.card F : ℝ)`, then
`((listRecoveryBall ρ S).ncard : ℝ) / (ℓ : ℝ) ^ n ≤
  ((Fintype.card F : ℝ) / (ℓ : ℝ)) ^
    ((n : ℝ) * Real.qaryEntropyReal ((Fintype.card F : ℝ) / (ℓ : ℝ)) ρ)`. -/
theorem ncard_listRecoveryBall_div_pow_le_rpow_qaryEntropyReal
    [Fintype F] {ρ : ℝ} {ℓ : ℕ} {S : Fin n → Finset F}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hqℓ : 2 * ℓ ≤ Fintype.card F)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 - (ℓ : ℝ) / (Fintype.card F : ℝ))
    (hS : ∀ i : Fin n, (S i).card = ℓ) :
    ((listRecoveryBall ρ S).ncard : ℝ) / (ℓ : ℝ) ^ n ≤
      ((Fintype.card F : ℝ) / (ℓ : ℝ)) ^
        ((n : ℝ) * Real.qaryEntropyReal ((Fintype.card F : ℝ) / (ℓ : ℝ)) ρ) := by
  classical
  set q : ℕ := Fintype.card F
  set s : ℝ := (q : ℝ) / (ℓ : ℝ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 2 ≤ q := by omega
    positivity
  have hℓ_le_q : ℓ ≤ q := by omega
  have hs : 2 ≤ s := by
    dsimp [s]
    rw [le_div_iff₀ hℓ_pos]
    exact_mod_cast hqℓ
  have hρ1' : ρ ≤ 1 - 1 / s := by
    have hinv : 1 / s = (ℓ : ℝ) / (q : ℝ) := by
      dsimp [s]
      rw [one_div_div]
    linarith
  let r : ℕ := ⌊ρ * (n : ℝ)⌋₊
  let fiber : Finset (Fin n) → Finset (Fin n → F) := fun E ↦
    Fintype.piFinset fun i : Fin n ↦ if i ∈ E then Finset.univ \ S i else S i
  let cover : Finset (Fin n → F) :=
    (Finset.range (r + 1)).biUnion fun j ↦
      ((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fiber
  have hsub : (listRecoveryBall ρ S).toFinset ⊆ cover := by
    intro y hy
    rw [Set.mem_toFinset, InformationTheory.mem_listRecoveryBall,
      InformationTheory.agreementFinset_def] at hy
    let E : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y i ∉ S i
    have hcard_sum :
        (Finset.univ.filter fun i : Fin n ↦ y i ∈ S i).card + E.card = n := by
      simpa [E, Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ y i ∈ S i))
    have hE_real : (E.card : ℝ) ≤ ρ * (n : ℝ) := by
      have hsum_real :
          ((Finset.univ.filter fun i : Fin n ↦ y i ∈ S i).card : ℝ) + (E.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sum
      have hy' :
          (1 - ρ) * (n : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ y i ∈ S i).card : ℝ) := by
        simpa [Fintype.card_fin] using hy
      linarith
    have hE_le : E.card ≤ r := Nat.le_floor hE_real
    rw [Finset.mem_biUnion]
    refine ⟨E.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hE_le), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ E
    · simp only [hi, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hi).2
    · simp only [hi, ↓reduceIte]
      by_contra hnot
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
  have hfiber_card : ∀ j : ℕ, ∀ E ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ((fiber E).card : ℝ) = (s - 1) ^ j * (ℓ : ℝ) ^ n := by
    intro j E hE
    rw [Finset.mem_powersetCard] at hE
    have hj_le : j ≤ n := by
      have hle := Finset.card_le_card hE.1
      simpa [hE.2, Fintype.card_fin] using hle
    have hcard_nat : (fiber E).card = (q - ℓ) ^ j * ℓ ^ (n - j) := by
      dsimp [fiber]
      rw [Fintype.card_piFinset]
      have hcoord : ∀ i : Fin n,
          (if i ∈ E then Finset.univ \ S i else S i).card =
            if i ∈ E then q - ℓ else ℓ := fun i ↦ by
        split_ifs
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS i]
        · exact hS i
      simp_rw [hcoord, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_const, hE.2]
      have hnot : (Finset.univ.filter fun x : Fin n ↦ x ∉ E).card = n - j := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun x : Fin n ↦ x ∈ E)
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hE.2, Finset.card_univ,
          Fintype.card_fin] at h
        omega
      rw [hnot]
    rw [hcard_nat]
    push_cast
    calc
      (((q - ℓ : ℕ) : ℝ) ^ j * (ℓ : ℝ) ^ (n - j))
          = ((s - 1) * (ℓ : ℝ)) ^ j * (ℓ : ℝ) ^ (n - j) := by
              rw [Nat.cast_sub hℓ_le_q]
              congr 2
              dsimp [s]
              rw [sub_mul, div_mul_cancel₀ _ hℓ_pos.ne', one_mul]
      _ = (s - 1) ^ j * ((ℓ : ℝ) ^ j * (ℓ : ℝ) ^ (n - j)) := by
              rw [mul_pow, mul_assoc]
      _ = (s - 1) ^ j * (ℓ : ℝ) ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hncard_le :
      ((listRecoveryBall ρ S).ncard : ℝ) ≤
        (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (s - 1) ^ j) * (ℓ : ℝ) ^ n := by
    rw [Set.ncard_eq_toFinset_card']
    have h1 : ((listRecoveryBall ρ S).toFinset.card : ℝ) ≤ (cover.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (cover.card : ℝ) ≤
        ∑ j ∈ Finset.range (r + 1),
          ((((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fiber).card : ℝ) := by
      have h2_nat : cover.card ≤
          ∑ j ∈ Finset.range (r + 1),
            (((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fiber).card :=
        Finset.card_biUnion_le
      exact_mod_cast h2_nat
    have h3 :
        (∑ j ∈ Finset.range (r + 1),
          ((((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fiber).card : ℝ)) ≤
        ∑ j ∈ Finset.range (r + 1),
          ∑ E ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ((fiber E).card : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h3_nat :
          (((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fiber).card ≤
            ∑ E ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (fiber E).card :=
        Finset.card_biUnion_le
      exact_mod_cast h3_nat
    have h4 :
        (∑ j ∈ Finset.range (r + 1),
          ∑ E ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ((fiber E).card : ℝ)) =
        (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (s - 1) ^ j) * (ℓ : ℝ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl (hfiber_card j), Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    exact ((h1.trans h2).trans h3).trans_eq h4
  rw [div_le_iff₀ (pow_pos hℓ_pos n)]
  exact hncard_le.trans (mul_le_mul_of_nonneg_right
    (sum_choose_mul_sub_one_pow_floor_le_rpow_qaryEntropyReal hs hn hρ0 hρ1') (by positivity))

end BadConfigurationsAndBallVolume

/-! ### Equation (4) entropy requirement and random-matrix fiber distribution -/

section EntropyRequirementAndMatrixDistribution

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- For `0 < ε`, `(2 : ℝ) ^ (4 / ε) ≤ s`, and `x ∈ [0, 1]`, real-base `s`-ary entropy satisfies
`Real.qaryEntropyReal s x ≤ x + ε / 4`. -/
theorem qaryEntropyReal_le_add_div_four {s ε x : ℝ}
    (hε : 0 < ε) (hs : (2 : ℝ) ^ (4 / ε) ≤ s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.qaryEntropyReal s x ≤ x + ε / 4 := by
  have hpow_gt : 1 < (2 : ℝ) ^ (4 / ε) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hs1 : 1 < s := hpow_gt.trans_le hs
  have hs0 : 0 < s := by linarith
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  have hlogs_ge : (4 / ε) * Real.log 2 ≤ Real.log s := by
    have h := Real.log_le_log (by positivity) hs
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hlog2_le : Real.log 2 ≤ (ε / 4) * Real.log s := by
    have h := mul_le_mul_of_nonneg_left hlogs_ge (by positivity : 0 ≤ ε / 4)
    have hcancel : (ε / 4) * ((4 / ε) * Real.log 2) = Real.log 2 := by
      field_simp [hε.ne']
    linarith
  have hbin : Real.binEntropy x ≤ (ε / 4) * Real.log s :=
    Real.binEntropy_le_log_two.trans hlog2_le
  have hlog_sub : x * Real.log (s - 1) ≤ x * Real.log s := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp
    · have hs_sub_pos : 0 < s - 1 := by linarith
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hs_sub_pos (by linarith)) hx0
  rw [Real.qaryEntropyReal_def, div_le_iff₀ hlogs_pos]
  linarith

-- Equation (4) (`\label{eqn:entropy-req}`, `main.tex` lines 290–291 and 296).
/-- When `0 < ε`, `0 ≤ R`, `R + ε ≤ 1`, and `(2 : ℝ) ^ (4 / ε) ≤ s`, the real-base `s`-ary entropy
at radius `ρ = 1 - R - ε` satisfies `R + 3 * ε / 4 ≤ 1 - Real.qaryEntropyReal s (1 - R - ε)`. -/
theorem eqn_4_entropy_req {s R ε : ℝ}
    (hε : 0 < ε) (hR0 : 0 ≤ R) (hRε : R + ε ≤ 1) (hs : (2 : ℝ) ^ (4 / ε) ≤ s) :
    R + 3 * ε / 4 ≤ 1 - Real.qaryEntropyReal s (1 - R - ε) := by
  have h := qaryEntropyReal_le_add_div_four (x := 1 - R - ε) hε hs (by linarith) (by linarith)
  linarith

-- Equation (4) (`\label{eqn:entropy-req}`, `main.tex` line 291), natural-base specialization.
/-- Natural-base specialization of `eqn_4_entropy_req`: when `0 < ε`, `0 ≤ R`, `R + ε ≤ 1`, and
`(2 : ℝ) ^ (4 / ε) ≤ (q : ℝ)`,
`R + 3 * ε / 4 ≤ 1 - Real.qaryEntropyBase q (1 - R - ε)`. -/
theorem eqn_4_entropy_req_qaryEntropyBase {q : ℕ} {R ε : ℝ}
    (hε : 0 < ε) (hR0 : 0 ≤ R) (hRε : R + ε ≤ 1) (hq : (2 : ℝ) ^ (4 / ε) ≤ (q : ℝ)) :
    R + 3 * ε / 4 ≤ 1 - Real.qaryEntropyBase q (1 - R - ε) := by
  rw [← Real.qaryEntropyReal_natCast]
  exact eqn_4_entropy_req hε hR0 hRε hq

private lemma card_filter_mem_of_surjective_addMonoidHom
    {α β : Type*} [AddGroup α] [AddGroup β] [Fintype α] [Fintype β] [DecidableEq β]
    (f : α →+ β) (hf : Function.Surjective f) (T : Finset β) :
    (Finset.univ.filter fun x : α ↦ f x ∈ T).card * Fintype.card β =
      T.card * Fintype.card α := by
  classical
  let K : Finset α := Finset.univ.filter fun z : α ↦ f z = 0
  have hfiber : ∀ y : β, (Finset.univ.filter fun x : α ↦ f x = y).card = K.card := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hf y
    refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, hx.2, hx₀, sub_self]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z x₀⟩
      rw [map_add, hz.2, zero_add, hx₀]
  have hpart : ∀ S : Finset β,
      (Finset.univ.filter fun x : α ↦ f x ∈ S).card = S.card * K.card := by
    intro S
    have hbi :
        (Finset.univ.filter fun x : α ↦ f x ∈ S) =
          S.biUnion fun y ↦ Finset.univ.filter fun x : α ↦ f x = y := by
      ext x
      simp
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun y _ ↦ hfiber y, Finset.sum_const, smul_eq_mul]
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hx₁.2.symm.trans hx₂.2
  have huniv : Fintype.card α = Fintype.card β * K.card := by
    simpa using hpart Finset.univ
  rw [hpart T, huniv]
  ring

private lemma surjective_matrix_mulVec_tuple
    {F : Type*} [Field F] {n k r : ℕ}
    {u : Fin r → (Fin k → F)} (hu : LinearIndependent F u) :
    Function.Surjective
      (fun G : Matrix (Fin k) (Fin n) F ↦ fun j : Fin r ↦ Gᵀ.mulVec (u j)) := by
  classical
  intro w
  let T : (Fin r → F) →ₗ[F] (Fin k → F) := Fintype.linearCombination F u
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc ↦
    funext (Fintype.linearIndependent_iff.mp hu c
      (by simpa [T, Fintype.linearCombination_apply] using hc))
  let S : (Fin k → F) →ₗ[F] (Fin r → F) := T.leftInverse
  have hS : ∀ j : Fin r, S (u j) = Pi.single j (1 : F) := fun j ↦ by
    have h1 : T (Pi.single j 1) = u j := by
      simp [T]
    rw [← h1]
    exact LinearMap.leftInverse_apply_of_inj hker (Pi.single j 1)
  have hS_expand : ∀ (x : Fin k → F) (l : Fin r),
      S x l = ∑ a : Fin k, x a * S (Pi.single a 1) l := by
    intro x l
    have hx : x = ∑ a : Fin k, x a • Pi.single a (1 : F) := by
      ext a
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, smul_eq_mul]
  let G : Matrix (Fin k) (Fin n) F := fun a i ↦ ∑ l : Fin r, w l i * S (Pi.single a 1) l
  refine ⟨G, ?_⟩
  ext j i
  change ∑ a : Fin k, (∑ l : Fin r, w l i * S (Pi.single a 1) l) * u j a = w j i
  calc
    ∑ a : Fin k, (∑ l : Fin r, w l i * S (Pi.single a 1) l) * u j a
        = ∑ a : Fin k, ∑ l : Fin r, w l i * (u j a * S (Pi.single a 1) l) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin r, w l i * (∑ a : Fin k, u j a * S (Pi.single a 1) l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ l : Fin r, w l i * S (u j) l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hS_expand (u j) l]
    _ = w j i := by
            simp [hS j, Pi.single_apply]

private lemma card_filter_matrix_mulVec_mem_eq
    {F : Type*} [Field F] [Fintype F] {n k r : ℕ}
    {u : Fin r → (Fin k → F)} (hu : LinearIndependent F u)
    (B : Set (Fin n → F)) [DecidablePred (· ∈ B)] :
    ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        ∀ j : Fin r, Gᵀ.mulVec (u j) ∈ B).card : ℝ) /
      (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) =
      ((B.ncard : ℝ) / ((Fintype.card F : ℝ) ^ n)) ^ r := by
  classical
  let f : Matrix (Fin k) (Fin n) F →+ (Fin r → (Fin n → F)) :=
    { toFun := fun G j ↦ Gᵀ.mulVec (u j)
      map_zero' := by ext j i; simp
      map_add' := fun G₁ G₂ ↦ by ext j i; simp [Matrix.add_mulVec] }
  let T : Finset (Fin r → (Fin n → F)) := Fintype.piFinset fun _ : Fin r ↦ B.toFinset
  have hfilter :
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        ∀ j : Fin r, Gᵀ.mulVec (u j) ∈ B) =
        Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ f G ∈ T := by
    ext G
    simp [f, T, Fintype.mem_piFinset]
  have hmul := card_filter_mem_of_surjective_addMonoidHom f (surjective_matrix_mulVec_tuple hu) T
  have hmul_real :
      ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ f G ∈ T).card : ℝ) *
        (Fintype.card (Fin r → (Fin n → F)) : ℝ) =
        (T.card : ℝ) * (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by
    exact_mod_cast hmul
  have hcard_T : (T.card : ℝ) = (B.ncard : ℝ) ^ r := by
    dsimp [T]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Set.ncard_eq_toFinset_card']
    push_cast
    rfl
  have hcard_W :
      (Fintype.card (Fin r → (Fin n → F)) : ℝ) = ((Fintype.card F : ℝ) ^ n) ^ r := by
    simp [Fintype.card_pi]
  have hpos_M : (0 : ℝ) < (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by positivity
  have hpos_W : (0 : ℝ) < ((Fintype.card F : ℝ) ^ n) ^ r := by positivity
  rw [hfilter, div_eq_iff hpos_M.ne', div_pow, div_mul_eq_mul_div, eq_div_iff hpos_W.ne',
    ← hcard_W, ← hcard_T, hmul_real]

end EntropyRequirementAndMatrixDistribution

/-! ### Zyablov–Pinsker lemma, Gilbert–Varshamov bound, and Theorem 3.1 / Theorem 1.1 -/

section ZyablovPinskerAndMainRLC

private lemma choose_le_pow (q ℓ : ℕ) : q.choose ℓ ≤ q ^ ℓ :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos ℓ)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose q ℓ).symm.trans_le (Nat.descFactorial_le_pow q ℓ))

private lemma two_div_le_two_rpow_four_div {ε : ℝ} (hε0 : 0 < ε) :
    2 / ε ≤ (2 : ℝ) ^ (4 / ε) := by
  have hlog2 := half_le_log_two
  have hexp := Real.add_one_le_exp ((4 / ε) * Real.log 2)
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
  have h1 := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 4 / ε)
  rw [show (4 / ε) * (1 / 2) = 2 / ε by ring] at h1
  linarith

-- Lemma 3.3 (`\label{lem:zp}`, `main.tex` lines 266–297), bad-configuration probability form.
/-- Under the parameter hypotheses of the Zyablov–Pinsker lemma for random linear codes, the
probability that a random linear code of dimension `k ≤ R * n` in `Fin n → F` contains a bad
configuration of size `L ≥ 2 * ℓ / ε` at radius `ρ = 1 - R - ε` is at most
`(Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 8))`. -/
theorem lemma_3_3_zyablov_pinsker_badConfiguration_prob_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ L : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hL : 2 * (ℓ : ℝ) / ε ≤ (L : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    rlcProb F n k (fun C ↦ ContainsBadConfiguration C (1 - R - ε) ℓ L) ≤
      (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 8)) := by
  classical
  set q : ℕ := Fintype.card F
  set ρ : ℝ := 1 - R - ε
  set s : ℝ := (q : ℝ) / (ℓ : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hs_ge_pow : (2 : ℝ) ^ (4 / ε) ≤ s := by
    dsimp [s]
    rwa [le_div_iff₀ hℓ_pos, mul_comm]
  have hpow_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by
    have h4 : (1 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h4
  have hs_ge_two : 2 ≤ s := hpow_ge_two.trans hs_ge_pow
  have hqℓ : 2 * ℓ ≤ q := by
    have h : 2 * (ℓ : ℝ) ≤ (q : ℝ) := by
      have := (le_div_iff₀ hℓ_pos).mp hs_ge_two
      linarith
    exact_mod_cast h
  have hq_ge_two : (2 : ℝ) ≤ (q : ℝ) := by
    have : 2 ≤ q := by omega
    exact_mod_cast this
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hρ1 : ρ ≤ 1 - (ℓ : ℝ) / (q : ℝ) := by
    have h2ε : 1 / ε ≤ s := by
      have h1 := two_div_le_two_rpow_four_div hε0
      have h2 : 1 / ε ≤ 2 / ε := by
        rw [div_le_div_iff_of_pos_right hε0]
        norm_num
      linarith
    dsimp [s] at h2ε
    rw [div_le_iff₀ hε0, div_mul_eq_mul_div, le_div_iff₀ hℓ_pos] at h2ε
    have hs_inv : (ℓ : ℝ) / (q : ℝ) ≤ ε := (div_le_iff₀ hq_pos).mpr (by linarith)
    dsimp [ρ]
    linarith
  let lists : Finset (Fin n → Finset F) :=
    Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset F).powersetCard ℓ
  let indepTuples : Finset (Fin L → (Fin k → F)) :=
    Finset.univ.filter fun u : Fin L → (Fin k → F) ↦ LinearIndependent F u
  let badMat : (Fin n → Finset F) → (Fin L → (Fin k → F)) → Finset (Matrix (Fin k) (Fin n) F) :=
    fun S u ↦ Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
      ∀ j : Fin L, Gᵀ.mulVec (u j) ∈ listRecoveryBall ρ S
  have hsub :
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        ContainsBadConfiguration G.generatedBy ρ ℓ L) ⊆
        lists.biUnion fun S ↦ indepTuples.biUnion fun u ↦ badMat S u := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases hG.2 with ⟨V, ⟨hliV, S, hS, hVB⟩, hVC⟩
    rw [codeContainsVectors_iff] at hVC
    have hex_u : ∀ j : Fin L, ∃ u_j : Fin k → F, Gᵀ.mulVec u_j = V j := fun j ↦ by
      obtain ⟨u_j, hu_j⟩ := Matrix.mem_generatedBy_iff.mp (hVC j)
      exact ⟨u_j, by rw [Matrix.mulVec_transpose, ← hu_j]⟩
    choose u hu using hex_u
    have hV_eq : V = (Matrix.mulVecLin Gᵀ) ∘ u := by
      ext j i
      exact (congrFun (hu j) i).symm
    have hli_u : LinearIndependent F u := by
      rw [hV_eq] at hliV
      exact LinearIndependent.of_comp (Matrix.mulVecLin Gᵀ) hliV
    rw [Finset.mem_biUnion]
    refine ⟨S, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS i⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_u⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [hu j]
    exact hVB j
  have hprob_fiber : ∀ S ∈ lists, ∀ u ∈ indepTuples,
      ((badMat S u).card : ℝ) / (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) ≤
        s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) := by
    intro S hS u hu
    have hS_card : ∀ i : Fin n, (S i).card = ℓ := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS i)).2
    have hli_u : LinearIndependent F u := (Finset.mem_filter.mp hu).2
    rw [card_filter_matrix_mulVec_mem_eq hli_u (listRecoveryBall ρ S)]
    have hball :=
      ncard_listRecoveryBall_div_pow_le_rpow_qaryEntropyReal hn hℓ hqℓ hρ0 hρ1 hS_card
    have hdiv_qn :
        ((listRecoveryBall ρ S).ncard : ℝ) / ((q : ℝ) ^ n) ≤
          s ^ (- (1 - Real.qaryEntropyReal s ρ) * (n : ℝ)) := by
      have hqn : ((q : ℝ) ^ n) = (ℓ : ℝ) ^ n * s ^ n := by
        dsimp [s]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hℓ_pos.ne')]
      rw [hqn, ← div_div, div_le_iff₀ (by positivity : (0 : ℝ) < s ^ n)]
      refine hball.trans_eq ?_
      rw [← Real.rpow_natCast s n, ← Real.rpow_add (by linarith : 0 < s)]
      congr 1
      ring
    have heqn4 := eqn_4_entropy_req hε0 hR0.le hRε.le hs_ge_pow
    have hball_s :
        ((listRecoveryBall ρ S).ncard : ℝ) / ((q : ℝ) ^ n) ≤
          s ^ (- (R + 3 * ε / 4) * (n : ℝ)) := by
      refine hdiv_qn.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
      have : - (1 - Real.qaryEntropyReal s ρ) ≤ - (R + 3 * ε / 4) := by linarith
      exact mul_le_mul_of_nonneg_right this hn_pos.le
    refine (pow_le_pow_left₀ (by positivity) hball_s L).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ s)]
  have hprob_biUnion :
      rlcProb F n k (fun C ↦ ContainsBadConfiguration C ρ ℓ L) ≤
        (lists.card : ℝ) *
          ((indepTuples.card : ℝ) * s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ))) := by
    rw [rlcProb_def]
    have hpos_M : (0 : ℝ) < (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by positivity
    have h1 :
        ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
          ContainsBadConfiguration G.generatedBy ρ ℓ L).card : ℝ) ≤
          ∑ S ∈ lists, ∑ u ∈ indepTuples, ((badMat S u).card : ℝ) := by
      have h_nat :
          (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
            ContainsBadConfiguration G.generatedBy ρ ℓ L).card ≤
            ∑ S ∈ lists, ∑ u ∈ indepTuples, (badMat S u).card :=
        (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      exact_mod_cast h_nat
    refine (div_le_div_of_nonneg_right h1 hpos_M.le).trans ?_
    rw [div_le_iff₀ hpos_M]
    have hsum_le :
        (∑ S ∈ lists, ∑ u ∈ indepTuples, ((badMat S u).card : ℝ)) ≤
          ∑ _S ∈ lists, ∑ _u ∈ indepTuples,
            s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
              (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) :=
      Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun u hu ↦
        (div_le_iff₀ hpos_M).mp (hprob_fiber S hS u hu)
    refine hsum_le.trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hlists_le : (lists.card : ℝ) ≤ (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) := by
    have hcard_lists : lists.card ≤ q ^ (ℓ * n) := by
      dsimp [lists]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_powersetCard, Finset.card_univ, pow_mul]
      exact Nat.pow_le_pow_left (choose_le_pow q ℓ) n
    have hcast_lists : (lists.card : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * (ℓ : ℝ)) := by
      have h1 : (lists.card : ℝ) ≤ ((q ^ (ℓ * n) : ℕ) : ℝ) := by exact_mod_cast hcard_lists
      refine h1.trans_eq ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul, mul_comm]
    refine hcast_lists.trans (Real.rpow_le_rpow_of_exponent_le hq_gt_one.le ?_)
    have hℓL : 2 * (ℓ : ℝ) ≤ (L : ℝ) * ε := (div_le_iff₀ hε0).mp hL
    nlinarith
  have hindep_le : (indepTuples.card : ℝ) ≤ (q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) := by
    have hcard_indep : indepTuples.card ≤ q ^ (k * L) := by
      refine (Finset.card_le_univ indepTuples).trans_eq ?_
      simp [q, Fintype.card_pi, pow_mul]
    have hcast_indep : (indepTuples.card : ℝ) ≤ (q : ℝ) ^ ((k : ℝ) * (L : ℝ)) := by
      have h1 : (indepTuples.card : ℝ) ≤ ((q ^ (k * L) : ℕ) : ℝ) := by exact_mod_cast hcard_indep
      refine h1.trans_eq ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul]
    refine hcast_indep.trans (Real.rpow_le_rpow_of_exponent_le hq_gt_one.le ?_)
    exact mul_le_mul_of_nonneg_right hk hL_pos.le
  have hprod_le :
      (lists.card : ℝ) *
        ((indepTuples.card : ℝ) * s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ))) ≤
        (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) *
          ((q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) *
            s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ))) :=
    mul_le_mul hlists_le
      (mul_le_mul_of_nonneg_right hindep_le (by positivity))
      (by positivity) (by positivity)
  have hs_rpow :
      s ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) =
        (q : ℝ) ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
          (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) := by
    dsimp [s]
    rw [Real.div_rpow hq_pos.le hℓ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hℓ_pos.le]
    congr 2
    ring
  have hℓ_rpow_le :
      (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) ≤
        (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 8) := by
    have hexp_eq :
        (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ) =
          (8 * R / ε + 6) * (ε * (n : ℝ) * (L : ℝ) / 8) := by
      field_simp [hε0.ne']
      ring
    rw [hexp_eq, Real.rpow_mul hℓ_pos.le]
    exact Real.rpow_le_rpow (by positivity) hq1 (by positivity)
  refine (hprob_biUnion.trans hprod_le).trans ?_
  rw [hs_rpow]
  have hcombine :
      (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) *
        ((q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) *
          ((q : ℝ) ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
            (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)))) =
        (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
          (q : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 4)) := by
    have hq_comb :
        (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) *
          (q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) *
          (q : ℝ) ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) =
          (q : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 4)) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1
      ring
    calc
      (q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) *
          ((q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) *
            ((q : ℝ) ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
              (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ))))
          = (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
              ((q : ℝ) ^ (ε * (n : ℝ) * (L : ℝ) / 2) *
                (q : ℝ) ^ (R * (n : ℝ) * (L : ℝ)) *
                (q : ℝ) ^ (- (R + 3 * ε / 4) * (n : ℝ) * (L : ℝ))) := by ring
      _ = (ℓ : ℝ) ^ ((R + 3 * ε / 4) * (n : ℝ) * (L : ℝ)) *
            (q : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 4)) := by rw [hq_comb]
  rw [hcombine]
  refine (mul_le_mul_of_nonneg_right hℓ_rpow_le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hq_pos]
  congr 1
  ring

-- Lemma 3.3 (`\label{lem:zp}`, `main.tex` lines 266–270).
/-- Zyablov–Pinsker lemma for random linear codes: for `0 < R < 1`, `0 < ε` with `R + ε < 1`,
`1 ≤ n`, `1 ≤ ℓ`, `k ≤ R * n`, and `Fintype.card F ≥ max (ℓ ^ (8 * R / ε + 6), ℓ * 2 ^ (4 / ε))`,
with probability at least `1 - (Fintype.card F : ℝ) ^ (- (ε * n * ⌈2 * ℓ / ε⌉₊ / 8))` over a
random linear code `C` of dimension at most `k` in `Fin n → F`, for every tuple of input lists
`S : Fin n → Finset F` of size `ℓ`, the `F`-span of
`(C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S` has dimension strictly less than
`2 * (ℓ : ℝ) / ε` (hence at most `⌊2 * (ℓ : ℝ) / ε⌋₊`). -/
theorem lemma_3_3_zyablov_pinsker
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) / 8)) ≤
      rlcProb F n k (fun C ↦
        ∀ S : Fin n → Finset F, (∀ i : Fin n, (S i).card = ℓ) →
          ∃ V : Submodule F (Fin n → F), V ≤ C ∧
            (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S ⊆ (V : Set (Fin n → F)) ∧
            (Module.finrank F V : ℝ) < 2 * (ℓ : ℝ) / ε ∧
            Module.finrank F V ≤ ⌊2 * (ℓ : ℝ) / ε⌋₊) := by
  set L : ℕ := ⌈2 * (ℓ : ℝ) / ε⌉₊
  have hL_ge : 2 * (ℓ : ℝ) / ε ≤ (L : ℝ) := Nat.le_ceil (2 * (ℓ : ℝ) / ε)
  have hbad :=
    lemma_3_3_zyablov_pinsker_badConfiguration_prob_le hn hℓ hR0 hε0 hRε hk hL_ge hq1 hq2
  have hnot_bad :
      1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (L : ℝ) / 8)) ≤
        rlcProb F n k (fun C ↦ ¬ ContainsBadConfiguration C (1 - R - ε) ℓ L) := by
    have hnot := rlcProb_not F n k (fun C ↦ ContainsBadConfiguration C (1 - R - ε) ℓ L)
    linarith
  refine hnot_bad.trans ?_
  refine rlcProb_mono F fun C hC S hS ↦ ?_
  obtain ⟨hVC, hXV, hlt, -⟩ :=
    finrank_span_inter_listRecoveryBall_lt hC hS
  have hlt_real :
      (Module.finrank F
        (Submodule.span F ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S)) : ℝ) <
        2 * (ℓ : ℝ) / ε :=
    Nat.lt_ceil.mp hlt
  have hle_floor :
      Module.finrank F
        (Submodule.span F ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S)) ≤
        ⌊2 * (ℓ : ℝ) / ε⌋₊ :=
    Nat.le_floor hlt_real.le
  exact ⟨Submodule.span F ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S),
    hVC, hXV, hlt_real, hle_floor⟩

/-- Literal Lemma 3.3 failure-probability exponent (`\label{lem:zp}`, `main.tex` line 269):
with `L_real = 2 * ℓ / ε`, the subspace-dimension property holds with probability at least
`1 - q ^ (-(ε * n * (2 * ℓ / ε) / 8))`. -/
theorem lemma_3_3_zyablov_pinsker_paper
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (2 * (ℓ : ℝ) / ε) / 8)) ≤
      rlcProb F n k (fun C ↦
        ∀ S : Fin n → Finset F, (∀ i : Fin n, (S i).card = ℓ) →
          ∃ V : Submodule F (Fin n → F), V ≤ C ∧
            (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S ⊆ (V : Set (Fin n → F)) ∧
            (Module.finrank F V : ℝ) < 2 * (ℓ : ℝ) / ε ∧
            Module.finrank F V ≤ ⌊2 * (ℓ : ℝ) / ε⌋₊) := by
  have h := lemma_3_3_zyablov_pinsker hn hℓ hR0 hε0 hRε hk hq1 hq2
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h4 : (1 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h4
    linarith [(le_mul_of_one_le_left (by positivity) hℓ_ge_one).trans hq2]
  have hexp :
      - (ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) / 8) ≤
        - (ε * (n : ℝ) * (2 * (ℓ : ℝ) / ε) / 8) := by
    have hle : 2 * (ℓ : ℝ) / ε ≤ (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    nlinarith [mul_nonneg hε0.le (Nat.cast_nonneg n)]
  have htail :
      (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) / 8)) ≤
        (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) * (2 * (ℓ : ℝ) / ε) / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hq_gt_one.le hexp
  linarith

/-- Gilbert–Varshamov relative distance bound for random linear codes (`main.tex` lines 305–306):
for `0 < R`, `0 < ε` with `R + ε / 2 ≤ 1`, `1 ≤ n`, `k ≤ R * n`, and
`(2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)`, a random linear code `C` of dimension at most `k`
in `Fin n → F` satisfies `HasRelativeDistance C (1 - R - ε / 2)` with probability at least
`1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 4))` (and hence at least
`1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8))`). -/
theorem rlc_gilbert_varshamov_distance_prob
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε / 2 ≤ 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq : (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    1 - (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 4)) ≤
      rlcProb F n k (fun C ↦ HasRelativeDistance C (1 - R - ε / 2)) := by
  classical
  set q : ℕ := Fintype.card F
  set δ : ℝ := 1 - R - ε / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hpow_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by
    have h4 : (1 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h4
  have hq_ge_two_real : (2 : ℝ) ≤ (q : ℝ) := hpow_ge_two.trans hq
  have hq_ge_two : 2 ≤ q := by exact_mod_cast hq_ge_two_real
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hδ_le_inv : δ ≤ 1 - 1 / (q : ℝ) := by
    have h2ε : 2 / ε ≤ (q : ℝ) := (two_div_le_two_rpow_four_div hε0).trans hq
    have hq_inv : 1 / (q : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hq_pos]
      have := (div_le_iff₀ hε0).mp h2ε
      linarith
    dsimp [δ]
    linarith
  let B : Set (Fin n → F) := (TauCeti.hammingBall (0 : Fin n → F) ⌊δ * (n : ℝ)⌋₊ : Set (Fin n → F))
  let nonZeroMsgs : Finset (Fin k → F) := Finset.univ.filter fun u : Fin k → F ↦ u ≠ 0
  let badMat : (Fin k → F) → Finset (Matrix (Fin k) (Fin n) F) := fun u ↦
    Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
      ∀ _ : Fin 1, Gᵀ.mulVec u ∈ B
  have hsub :
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        ¬ HasRelativeDistance G.generatedBy δ) ⊆
        nonZeroMsgs.biUnion badMat := by
    intro G hG
    rw [Finset.mem_filter] at hG
    have hnot := hG.2
    rw [hasRelativeDistance_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨c, hcC, hc0, hlt⟩
    obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp hcC
    have hGu : Gᵀ.mulVec u = c := by rw [Matrix.mulVec_transpose, ← hu]
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hc0 (by simpa using hGu.symm)
    have hdist_le : hammingDist (Gᵀ.mulVec u) 0 ≤ ⌊δ * (n : ℝ)⌋₊ := by
      rw [hGu, hammingDist_zero_right]
      exact Nat.le_floor (by simpa [Fintype.card_fin] using hlt.le)
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun _ ↦ ?_⟩
    exact TauCeti.mem_hammingBall.mpr (by simpa [hammingDist_comm] using hdist_le)
  have hball_vol :
      (B.ncard : ℝ) / ((q : ℝ) ^ n) ≤
        (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropyBase q δ - 1)) := by
    have hB_card : B.ncard = TauCeti.hammingBallVolume q n ⌊δ * (n : ℝ)⌋₊ := by
      dsimp [B, q]
      rw [Set.ncard_coe_finset, TauCeti.card_hammingBall, Fintype.card_fin]
    rw [hB_card, div_le_iff₀ (by positivity)]
    have hvol :
        (TauCeti.hammingBallVolume q n ⌊δ * (n : ℝ)⌋₊ : ℝ) ≤
          (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q δ) := by
      rw [TauCeti.hammingBallVolume_def, ← Real.qaryEntropyReal_natCast]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      exact sum_choose_mul_sub_one_pow_floor_le_rpow_qaryEntropyReal
        hq_ge_two_real hn hδ0 hδ_le_inv
    refine hvol.trans_eq ?_
    rw [← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_add hq_pos]
    congr 1
    ring
  have hent_le : Real.qaryEntropyBase q δ - 1 ≤ - R - ε / 4 := by
    have h := qaryEntropyReal_le_add_div_four hε0 hq hδ0 hδ1
    rw [Real.qaryEntropyReal_natCast] at h
    dsimp [δ] at h ⊢
    linarith
  have hprob_u : ∀ u ∈ nonZeroMsgs,
      ((badMat u).card : ℝ) / (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) ≤
        (q : ℝ) ^ ((n : ℝ) * (- R - ε / 4)) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hli : LinearIndependent F (fun _ : Fin 1 ↦ u) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      fin_cases i
      simpa [hu0] using hc
    have hcard_eq :
        ((badMat u).card : ℝ) / (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) =
          (B.ncard : ℝ) / ((q : ℝ) ^ n) := by
      simpa [badMat, q] using card_filter_matrix_mulVec_mem_eq hli B
    rw [hcard_eq]
    refine hball_vol.trans (Real.rpow_le_rpow_of_exponent_le hq_gt_one.le ?_)
    exact mul_le_mul_of_nonneg_left hent_le hn_pos.le
  have hprob_not :
      rlcProb F n k (fun C ↦ ¬ HasRelativeDistance C δ) ≤
        (q : ℝ) ^ (- (ε * (n : ℝ) / 4)) := by
    rw [rlcProb_def]
    have hpos_M : (0 : ℝ) < (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by positivity
    have h1 :
        ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
          ¬ HasRelativeDistance G.generatedBy δ).card : ℝ) ≤
          ∑ u ∈ nonZeroMsgs, ((badMat u).card : ℝ) := by
      have h_nat :
          (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
            ¬ HasRelativeDistance G.generatedBy δ).card ≤
            ∑ u ∈ nonZeroMsgs, (badMat u).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h_nat
    have h2 :
        (∑ u ∈ nonZeroMsgs, ((badMat u).card : ℝ)) /
          (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) ≤
          (nonZeroMsgs.card : ℝ) * (q : ℝ) ^ ((n : ℝ) * (- R - ε / 4)) := by
      rw [div_le_iff₀ hpos_M]
      have hsum_le :
          (∑ u ∈ nonZeroMsgs, ((badMat u).card : ℝ)) ≤
            ∑ _u ∈ nonZeroMsgs,
              (q : ℝ) ^ ((n : ℝ) * (- R - ε / 4)) *
                (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) :=
        Finset.sum_le_sum fun u hu ↦ (div_le_iff₀ hpos_M).mp (hprob_u u hu)
      refine hsum_le.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard_msgs : (nonZeroMsgs.card : ℝ) ≤ (q : ℝ) ^ (R * (n : ℝ)) := by
      have hle_univ : nonZeroMsgs.card ≤ q ^ k := by
        refine (Finset.card_le_univ nonZeroMsgs).trans_eq ?_
        simp [q, Fintype.card_pi]
      have hcast : (nonZeroMsgs.card : ℝ) ≤ (q : ℝ) ^ (k : ℝ) := by
        have h1 : (nonZeroMsgs.card : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by exact_mod_cast hle_univ
        exact h1.trans_eq (by rw [Nat.cast_pow, ← Real.rpow_natCast])
      exact hcast.trans (Real.rpow_le_rpow_of_exponent_le hq_gt_one.le hk)
    refine ((div_le_div_of_nonneg_right h1 hpos_M.le).trans h2).trans ?_
    refine (mul_le_mul_of_nonneg_right hcard_msgs (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have hcompl := rlcProb_not F n k (fun C ↦ HasRelativeDistance C δ)
  linarith

-- Theorem 3.1 (`\label{thm:list-rec-rlcs}`, `main.tex` lines 249–254 and 300–316).
/-- Near-optimal list-recovery of random linear codes: for `0 < R < 1`, `0 < ε` with
`R + ε < 1`, `1 ≤ n`, `1 ≤ ℓ`, `k ≤ R * n`, and
`Fintype.card F ≥ max (ℓ ^ (8 * R / ε + 6), ℓ * 2 ^ (4 / ε))`, a random linear code `C` of
dimension at most `k` in `Fin n → F` is
`(1 - R - ε, ℓ, ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊)`-list-recoverable with probability
at least `1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8))`. -/
theorem theorem_3_1_list_recovery_rlc
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤
      rlcProb F n k (fun C ↦
        IsListRecoverable (C : Set (Fin n → F))
          (1 - R - ε) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊) := by
  set q : ℕ := Fintype.card F
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpow_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by
    have h4 : (1 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h4
  have hq_ge_pow : (2 : ℝ) ^ (4 / ε) ≤ (q : ℝ) :=
    (le_mul_of_one_le_left (by positivity) hℓ_ge_one).trans hq2
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by linarith [hpow_ge_two.trans hq_ge_pow]
  let E₁ : TauCeti.LinearCode F (Fin n) → Prop := fun C ↦
    ∀ S : Fin n → Finset F, (∀ i : Fin n, (S i).card = ℓ) →
      ∃ V : Submodule F (Fin n → F), V ≤ C ∧
        (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S ⊆ (V : Set (Fin n → F)) ∧
        (Module.finrank F V : ℝ) < 2 * (ℓ : ℝ) / ε ∧
        Module.finrank F V ≤ ⌊2 * (ℓ : ℝ) / ε⌋₊
  let E₂ : TauCeti.LinearCode F (Fin n) → Prop := fun C ↦ HasRelativeDistance C (1 - R - ε / 2)
  have hE1 : 1 - (q : ℝ) ^ (- (ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) / 8)) ≤ rlcProb F n k E₁ :=
    lemma_3_3_zyablov_pinsker hn hℓ hR0 hε0 hRε hk hq1 hq2
  have hE2 : 1 - (q : ℝ) ^ (- (ε * (n : ℝ) / 4)) ≤ rlcProb F n k E₂ :=
    rlc_gilbert_varshamov_distance_prob hn hR0 hε0 (by linarith) hk hq_ge_pow
  have hL_ge_one : (1 : ℝ) ≤ (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) := by
    have : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith)
    exact this.trans (Nat.le_ceil _)
  have htail1 :
      (q : ℝ) ^ (- (ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) / 8)) ≤
        (q : ℝ) ^ (- (ε * (n : ℝ) / 8)) := by
    refine Real.rpow_le_rpow_of_exponent_le hq_gt_one.le ?_
    have : ε * (n : ℝ) ≤ ε * (n : ℝ) * (⌈2 * (ℓ : ℝ) / ε⌉₊ : ℝ) :=
      le_mul_of_one_le_right (by positivity) hL_ge_one
    linarith
  have htail2 :
      (q : ℝ) ^ (- (ε * (n : ℝ) / 4)) ≤ (q : ℝ) ^ (- (ε * (n : ℝ) / 8)) := by
    refine Real.rpow_le_rpow_of_exponent_le hq_gt_one.le ?_
    linarith [mul_pos hε0 hn_pos]
  have hand := InformationTheory.one_sub_le_rlcProb_and F n k E₁ E₂
  have hnot1 := rlcProb_not F n k E₁
  have hnot2 := rlcProb_not F n k E₂
  have hge :
      1 - 2 * (q : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤ rlcProb F n k (fun C ↦ E₁ C ∧ E₂ C) := by
    linarith
  refine hge.trans ?_
  refine rlcProb_mono F fun C ⟨hsub, hdist⟩ ↦ ?_
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hrad : (1 - R - ε / 2) - ε / 2 = 1 - R - ε := by ring
  rw [← hrad]
  exact isListRecoverable_of_subspace_dim_le hε0 (by linarith) (by linarith) hdist
    fun S hS ↦ by
      obtain ⟨V, hVC, hXV, -, hle⟩ := hsub S hS
      rw [hrad]
      exact ⟨V, hVC, hle, hXV⟩

/-- Complementary failure-probability bound for `theorem_3_1_list_recovery_rlc`: the probability
that a random linear code `C` of dimension `k ≤ R * n` in `Fin n → F` is not
`(1 - R - ε, ℓ, ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊)`-list-recoverable is at most
`2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8))`. -/
theorem theorem_3_1_list_recovery_rlc_not_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    rlcProb F n k (fun C ↦
      ¬ IsListRecoverable (C : Set (Fin n → F))
        (1 - R - ε) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊) ≤
      2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) := by
  have h := theorem_3_1_list_recovery_rlc hn hℓ hR0 hε0 hRε hk hq1 hq2
  have hnot := rlcProb_not F n k (fun C ↦
    IsListRecoverable (C : Set (Fin n → F))
      (1 - R - ε) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊)
  linarith

-- Theorem 1.1 (`\label{thm:main-1}`, `main.tex` lines 88–91).
/-- Main random-linear-code list-recovery theorem: for `0 < R < 1`, `0 < ε` with `R + ε < 1`,
`1 ≤ n`, `1 ≤ ℓ`, `k ≤ R * n`, and
`Fintype.card F ≥ max (ℓ ^ (8 * R / ε + 6), ℓ * 2 ^ (4 / ε))`, a random linear code of dimension
at most `k` in `Fin n → F` is `(1 - R - ε, ℓ, L)`-list-recoverable for every output list size
`L ≥ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊` with probability at least
`1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8))`. -/
theorem theorem_1_1_main_rlc
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ L : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ))
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L) :
    1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤
      rlcProb F n k (fun C ↦
        IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) := by
  refine (theorem_3_1_list_recovery_rlc hn hℓ hR0 hε0 hRε hk hq1 hq2).trans ?_
  exact rlcProb_mono F fun C hC ↦ InformationTheory.IsListRecoverable.mono_listSize hC hL

/-- Whenever `1 ≤ 2 * ℓ / ε`, the constructive output list size
`⌊(2 * ℓ / ε) ^ ⌊2 * ℓ / ε⌋₊⌋₊` satisfies both
`⌊(2 * ℓ / ε) ^ ⌊2 * ℓ / ε⌋₊⌋₊ ≤ (2 * ℓ / ε) ^ (2 * ℓ / ε)` and
`⌊(2 * ℓ / ε) ^ ⌊2 * ℓ / ε⌋₊⌋₊ ≤ ⌊(2 * ℓ / ε) ^ (2 * ℓ / ε)⌋₊`. -/
theorem theorem_3_1_list_size_le_rpow {ℓ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hx1 : 1 ≤ 2 * (ℓ : ℝ) / ε) :
    (⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ : ℝ) ≤
        (2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε) ∧
      ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤
        ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊ := by
  set x : ℝ := 2 * (ℓ : ℝ) / ε
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hε0.le
  have hrpow : x ^ ⌊x⌋₊ ≤ x ^ x := by
    rw [← Real.rpow_natCast x ⌊x⌋₊]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.floor_le hx0)
  have hreal : (⌊x ^ ⌊x⌋₊⌋₊ : ℝ) ≤ x ^ x := (Nat.floor_le (by positivity)).trans hrpow
  exact ⟨hreal, Nat.floor_mono hrpow⟩

/-- Literal Theorem 3.1 statement (`\label{thm:list-rec-rlcs}`, `main.tex` line 252):
there exists `L : ℕ` with `(L : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)` such that a random
linear code of dimension at most `k ≤ R * n` is `(1 - R - ε, ℓ, L)`-list-recoverable with
probability at least `1 - 2 * q ^ (-(ε * n / 8))`. -/
theorem theorem_3_1_list_recovery_rlc_paper
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ)) :
    ∃ L : ℕ, (L : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε) ∧
      1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤
        rlcProb F n k (fun C ↦
          IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) := by
  have hx1 : 1 ≤ 2 * (ℓ : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  refine ⟨⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊,
    (theorem_3_1_list_size_le_rpow hε0 hx1).1, ?_⟩
  exact theorem_3_1_list_recovery_rlc hn hℓ hR0 hε0 hRε hk hq1 hq2

/-- Joint non-vacuity witness for Theorem 3.1 (`ℓ = 1`, `F = ZMod 257`, `R = 1/4`, `ε = 1/2`,
`n = 4`, `k = 1`): all parameter hypotheses hold and the success probability lower bound
`1 - 2 * 257 ^ (-(1/2 * 4 / 8))` is strictly positive. -/
theorem theorem_3_1_nonvacuous_zmod_257 :
    let _ : Fact (Nat.Prime 257) := ⟨by
      rw [Nat.prime_def_lt]
      refine ⟨by omega, fun m hm ⟨k, hk⟩ ↦ ?_⟩
      have hm0 : m ≠ 0 := by rintro rfl; omega
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hm0) with rfl | hm2
      · rfl
      · exfalso
        have hk2 : 2 ≤ k := by nlinarith
        have hle : m ≤ 16 ∨ k ≤ 16 := by by_contra! hgt; nlinarith
        rcases hle with hm16 | hk16 <;> [interval_cases m; interval_cases k] <;> omega⟩
    let F := ZMod 257
    let n : ℕ := 4
    let k : ℕ := 1
    let ℓ : ℕ := 1
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    1 ≤ n ∧ 1 ≤ ℓ ∧ 0 < R ∧ 0 < ε ∧ R + ε < 1 ∧
      (k : ℝ) ≤ R * (n : ℝ) ∧
      (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ) ∧
      (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ) ∧
      0 < 1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ∧
      1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤
        rlcProb F n k (fun C ↦
          IsListRecoverable (C : Set (Fin n → F))
            (1 - R - ε) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊) := by
  have hp257 : Nat.Prime 257 := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm ⟨k, hk⟩ ↦ ?_⟩
    have hm0 : m ≠ 0 := by rintro rfl; omega
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hm0) with rfl | hm2
    · rfl
    · exfalso
      have hk2 : 2 ≤ k := by nlinarith
      have hle : m ≤ 16 ∨ k ≤ 16 := by by_contra! hgt; nlinarith
      rcases hle with hm16 | hk16 <;> [interval_cases m; interval_cases k] <;> omega
  have : Fact (Nat.Prime 257) := ⟨hp257⟩
  dsimp only
  have hcard : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have hq1 : ((1 : ℕ) : ℝ) ^ (8 * (1 / 4 : ℝ) / (1 / 2 : ℝ) + 6) ≤
      (Fintype.card (ZMod 257) : ℝ) := by
    rw [hcard]
    norm_num
  have hq2 : ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 / (1 / 2 : ℝ)) ≤
      (Fintype.card (ZMod 257) : ℝ) := by
    rw [hcard]
    norm_num
  have hpos : 0 < 1 - 2 * (Fintype.card (ZMod 257) : ℝ) ^
      (- ((1 / 2 : ℝ) * ((4 : ℕ) : ℝ) / 8)) := by
    rw [hcard, sub_pos]
    push_cast
    have hpow : (2 : ℝ) ^ (4 : ℕ) < (257 : ℝ) := by norm_num
    have hlt : (2 : ℝ) < (257 : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
        _ < (257 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    have hrecip : (257 : ℝ) ^ (-(1 / 4 : ℝ)) = ((257 : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
      Real.rpow_neg (by norm_num) _
    have h2div : 2 * ((257 : ℝ) ^ (1 / 4 : ℝ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact hlt
    have hexp : -((1 / 2 : ℝ) * (4 : ℝ) / 8) = -(1 / 4 : ℝ) := by norm_num
    rwa [hexp, hrecip]
  refine ⟨by omega, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, hq1, hq2, hpos,
    theorem_3_1_list_recovery_rlc (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq1 hq2⟩

/-- Joint non-vacuity witness for Theorem 3.1 with `ℓ = 2` (`R = 1/4`, `ε = 1/2`, `n = 8`,
`k = 2`) over a prime field `ZMod p` with `1024 ≤ p`. -/
theorem theorem_3_1_nonvacuous_ell_two :
    ∃ p : ℕ, ∃ hp : Nat.Prime p,
      let _ : Fact p.Prime := ⟨hp⟩
      let F := ZMod p
      let n : ℕ := 8
      let k : ℕ := 2
      let ℓ : ℕ := 2
      let R : ℝ := 1 / 4
      let ε : ℝ := 1 / 2
      1024 ≤ p ∧
        (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ) ∧
        (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ) ∧
        0 < 1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ∧
        1 - 2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) ≤
          rlcProb F n k (fun C ↦
            IsListRecoverable (C : Set (Fin n → F))
              (1 - R - ε) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊) := by
  obtain ⟨p, hp1024, hp⟩ := Nat.exists_infinite_primes 1024
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp_real : (1024 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1024
  have hq1 : ((2 : ℕ) : ℝ) ^ (8 * (1 / 4 : ℝ) / (1 / 2 : ℝ) + 6) ≤
      (Fintype.card (ZMod p) : ℝ) := by
    rw [hcard]
    have hpow : ((2 : ℕ) : ℝ) ^ (8 * (1 / 4 : ℝ) / (1 / 2 : ℝ) + 6) = 1024 := by norm_num
    linarith
  have hq2 : ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (4 / (1 / 2 : ℝ)) ≤ (Fintype.card (ZMod p) : ℝ) := by
    rw [hcard]
    have hpow : ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (4 / (1 / 2 : ℝ)) = 512 := by norm_num
    linarith
  have hpos : 0 < 1 - 2 * (Fintype.card (ZMod p) : ℝ) ^
      (- ((1 / 2 : ℝ) * ((8 : ℕ) : ℝ) / 8)) := by
    rw [hcard, sub_pos]
    have hpow : (2 : ℝ) ^ (2 : ℕ) < (p : ℝ) := by linarith
    have hlt : (2 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
        _ < (p : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    have hrecip : (p : ℝ) ^ (-(1 / 2 : ℝ)) = ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by positivity) _
    have h2div : 2 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact hlt
    have hexp : -((1 / 2 : ℝ) * ((8 : ℕ) : ℝ) / 8) = -(1 / 2 : ℝ) := by norm_num
    rwa [hexp, hrecip]
  refine ⟨p, hp, hp1024, hq1, hq2, hpos,
    theorem_3_1_list_recovery_rlc (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hq1 hq2⟩

end ZyablovPinskerAndMainRLC

end Papers.arxiv_2502_13877

end

end
