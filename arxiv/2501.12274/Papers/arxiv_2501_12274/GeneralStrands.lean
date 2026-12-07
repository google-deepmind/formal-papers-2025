module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.GeneralTreeBound

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2501_12274.GkConstruction
import Papers.arxiv_2501_12274.ProblemBridge

/-!
# General-`k` Strand Asymptotic Bounds (`Theorem 3` and `Corollary 3`)

Formalizes the second half of Section 4.2.3 (Theorem 3, `main.tex:1005-1023`,
and Corollary 3, `main.tex:1295-1305`) of Boruchovsky et al., "Making It
to First: The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`):
- nonnegativity and continuity of `generalStrandBound` on the probability simplex;
- Theorem 3 (`TAsymp_le_generalStrandBound` and `TAsymp_le_iInf_generalStrandBound`), passing to
  the `M → ∞` limit of rational approximations `x_M / n_M → p`, `y_M / n_M → P` using
  `toReal_TmaxMatrix_gkRep_le_generalStrandBound_add` and binary extension field embeddings;
- exact rational check at `k = 4`, `α = 0.95` (`generalStrandBound_four_095_lt`,
  `TAsymp_four_le_0863755`);
- Corollary 3 (`symGeneralStrandBound`, `generalStrandBound_sym_eq`,
  `TAsymp_le_symGeneralStrandBound`), and the Dominated Convergence + Basel series limit
  `tendsto_symGeneralStrandBound_div` yielding `liminf T(k) / k ≤ π^2 / 12` in both `ℝ` and
  `ℝ≥0∞`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open Finset Filter
open scoped ENNReal Topology

/-! ### Nonnegativity and continuity of `generalStrandBound` -/

private lemma tendsto_finset_sum' {α ι : Type*} {L : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hs : ∀ i ∈ s, Filter.Tendsto (f i) L (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) L (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have hfa := hs a (Finset.mem_insert_self a s)
    have ihs := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert ha] using hfa.add ihs

private lemma tendsto_finset_prod' {α ι : Type*} {L : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hs : ∀ i ∈ s, Filter.Tendsto (f i) L (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) L (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have hfa := hs a (Finset.mem_insert_self a s)
    have ihs := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.prod_insert ha] using hfa.mul ihs

private lemma two_mul_choose_two (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose n 2
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_one] at hdf
    simp only [Nat.sub_zero, Nat.factorial_two] at hdf
    linarith
  cases n with
  | zero => simp
  | succ m =>
    have h' : ((2 * (m + 1).choose 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith

private lemma inv_le_caseIDenom {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    (k : ℝ)⁻¹ ≤ (k - 1 : ℝ) * p + P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hch : (k.choose 2 : ℝ) ≤ (k : ℝ) * (k - 1 : ℝ) := by
    have h2 := two_mul_choose_two k
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    linarith
  have hmul : 1 ≤ ((k - 1 : ℝ) * p + P) * (k : ℝ) := by
    calc (1 : ℝ) = (k : ℝ) * P + (k.choose 2 : ℝ) * p := hsum.symm
      _ ≤ (k : ℝ) * P + ((k : ℝ) * (k - 1 : ℝ)) * p := by gcongr
      _ = ((k - 1 : ℝ) * p + P) * (k : ℝ) := by ring
  exact (inv_le_iff_one_le_mul₀ hk_pos).mpr hmul

private lemma le_one_of_simplex {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    P ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hch_nn : 0 ≤ (k.choose 2 : ℝ) * p := by positivity
  nlinarith

/-- On the simplex `k * P + (k.choose 2) * p = 1` (`p, P ≥ 0`, `2 ≤ k`), the Theorem 3 bound
satisfies `1 ≤ generalStrandBound k p P`. -/
theorem one_le_generalStrandBound {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    1 ≤ generalStrandBound k p P := by
  rw [generalStrandBound_def, caseIExp_def, caseIIExp_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP1 : P ≤ 1 := le_one_of_simplex hk hp hP hsum
  have hI_denom : 0 < (k - 1 : ℝ) * p + P :=
    lt_of_lt_of_le (inv_pos.mpr hk_pos) (inv_le_caseIDenom hk hp hsum)
  have hI_nn : 0 ≤ (1 - (k - 1 : ℝ) * p - P) ^ 2 / ((k - 1 : ℝ) * p + P) := by positivity
  have hv_nn : 0 ≤ caseIIU k 1 p P := caseIIU_nonneg (by omega) hp hP
  have hv_lt : caseIIU k 1 p P < 1 := caseIIU_lt_one hk le_rfl (by omega) hp hP hsum
  have hv_term_nn : 0 ≤ (k - 1 : ℝ) * p *
      (caseIIU k 1 p P * (2 - caseIIU k 1 p P) / (1 - caseIIU k 1 p P) ^ 2) := by
    have h2v : 0 ≤ 2 - caseIIU k 1 p P := by linarith
    have hk1' : 0 ≤ (k : ℝ) - 1 := by linarith
    positivity
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
        (1 - caseIIU k l p P) ^ (l + 1) := by
    refine Finset.sum_nonneg fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hu_lt : caseIIU k l p P < 1 := caseIIU_lt_one hk (by omega) hl.2 hp hP hsum
    have h1u : 0 < 1 - caseIIU k l p P := sub_pos.mpr hu_lt
    positivity
  linarith

/-- Nonnegativity of `generalStrandBound k p P` on the probability simplex (`2 ≤ k`). -/
theorem generalStrandBound_nonneg {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    0 ≤ generalStrandBound k p P :=
  (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_generalStrandBound hk hp hP hsum)

/-- Continuity of `(p, P) ↦ generalStrandBound k p P` at every point `(p, P)` of the simplex
`0 ≤ p`, `0 ≤ P`, `k * P + (k.choose 2) * p = 1` (`2 ≤ k`). -/
theorem continuousAt_generalStrandBound {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ generalStrandBound k q.1 q.2) (p, P) := by
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hU_cont : ∀ l : ℕ, Continuous (fun q : ℝ × ℝ ↦ caseIIU k l q.1 q.2) := fun l ↦ by
    simp_rw [caseIIU_def]
    exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hbase : Continuous (fun q : ℝ × ℝ ↦ 1 + (1 - q.2)) :=
    continuous_const.add (continuous_const.sub continuous_snd)
  have hI_denom_ne : (k - 1 : ℝ) * p + P ≠ 0 :=
    (lt_of_lt_of_le hk_pos (inv_le_caseIDenom hk hp hsum)).ne'
  have hI : ContinuousAt (fun q : ℝ × ℝ ↦ caseIExp k q.1 q.2) (p, P) := by
    simp_rw [caseIExp_def]
    refine ContinuousAt.div ?_ ?_ hI_denom_ne
    · exact (((continuous_const.sub (continuous_const.mul continuous_fst)).sub
        continuous_snd).pow 2).continuousAt
    · exact ((continuous_const.mul continuous_fst).add continuous_snd).continuousAt
  have hv_ne : (1 - caseIIU k 1 p P) ^ 2 ≠ 0 := by
    have h1v := lt_of_lt_of_le hk_pos (inv_le_one_sub_caseIIU hk le_rfl (by omega) hp hP hsum)
    exact pow_ne_zero 2 h1v.ne'
  have hII_1 : ContinuousAt (fun q : ℝ × ℝ ↦ (k - 1 : ℝ) * q.1 *
      (caseIIU k 1 q.1 q.2 * (2 - caseIIU k 1 q.1 q.2) /
        (1 - caseIIU k 1 q.1 q.2) ^ 2)) (p, P) := by
    refine (continuous_const.mul continuous_fst).continuousAt.mul ?_
    refine ContinuousAt.div ?_ ?_ hv_ne
    · exact ((hU_cont 1).mul (continuous_const.sub (hU_cont 1))).continuousAt
    · exact ((continuous_const.sub (hU_cont 1)).pow 2).continuousAt
  have hII_sum : ContinuousAt (fun q : ℝ × ℝ ↦ ∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * q.1 ^ l /
        (1 - caseIIU k l q.1 q.2) ^ (l + 1)) (p, P) := by
    change Filter.Tendsto _ (𝓝 (p, P)) (𝓝 _)
    refine tendsto_finset_sum' (Finset.Ico 2 k) fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hu_ne : (1 - caseIIU k l p P) ^ (l + 1) ≠ 0 := by
      have h1u := lt_of_lt_of_le hk_pos
        (inv_le_one_sub_caseIIU hk (by omega) hl.2 hp hP hsum)
      exact pow_ne_zero (l + 1) h1u.ne'
    change ContinuousAt (fun q : ℝ × ℝ ↦
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * q.1 ^ l /
        (1 - caseIIU k l q.1 q.2) ^ (l + 1)) (p, P)
    refine ContinuousAt.div ?_ ?_ hu_ne
    · exact (continuous_const.mul (continuous_fst.pow l)).continuousAt
    · exact ((continuous_const.sub (hU_cont l)).pow (l + 1)).continuousAt
  have hII : ContinuousAt (fun q : ℝ × ℝ ↦ caseIIExp k q.1 q.2) (p, P) := by
    simp_rw [caseIIExp_def]
    exact hII_1.add hII_sum
  simp_rw [generalStrandBound_def]
  exact ((hbase.continuousAt.add hI).add hII)

/-- Continuity of `(p, P) ↦ generalStrandBound k p P` on the probability simplex (`2 ≤ k`). -/
theorem continuousOn_generalStrandBound (k : ℕ) (hk : 2 ≤ k) :
    ContinuousOn (fun q : ℝ × ℝ ↦ generalStrandBound k q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (k : ℝ) * q.2 + (k.choose 2 : ℝ) * q.1 = 1} :=
  fun _ hq ↦ (continuousAt_generalStrandBound hk hq.1 hq.2.1 hq.2.2).continuousWithinAt

/-- Sequence convergence `generalStrandBound k (pSeq m) (PSeq m) → generalStrandBound k p P`
whenever `pSeq → p`, `PSeq → P` and `(p, P)` lies on the simplex (`2 ≤ k`). -/
theorem tendsto_generalStrandBound {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) {pSeq PSeq : ℕ → ℝ}
    (hp_lim : Filter.Tendsto pSeq Filter.atTop (𝓝 p))
    (hP_lim : Filter.Tendsto PSeq Filter.atTop (𝓝 P)) :
    Filter.Tendsto (fun m ↦ generalStrandBound k (pSeq m) (PSeq m)) Filter.atTop
      (𝓝 (generalStrandBound k p P)) :=
  (continuousAt_generalStrandBound hk hp hP hsum).tendsto.comp (hp_lim.prodMk_nhds hP_lim)

/-! ### Theorem 3 (`main.tex:1005-1023`) -/

private lemma tendsto_max_one_floor_div {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (fun M : ℕ ↦ ((max 1 (Nat.floor (α * M)) : ℕ) : ℝ) / M) Filter.atTop
      (𝓝 α) := by
  let y : ℕ → ℕ := fun M ↦ max 1 (Nat.floor (α * M))
  have hlo : ∀ᶠ M : ℕ in Filter.atTop, α - (M : ℝ)⁻¹ ≤ (y M : ℝ) / M := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hfl : α * (M : ℝ) - 1 < (Nat.floor (α * (M : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * (M : ℝ))]
    have hmax : (Nat.floor (α * (M : ℝ)) : ℝ) ≤ (y M : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (α * M))
    calc α - (M : ℝ)⁻¹ = (α * (M : ℝ) - 1) / (M : ℝ) := by field_simp [hM_pos.ne']
      _ ≤ (y M : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
  have hhi : ∀ᶠ M : ℕ in Filter.atTop, (y M : ℝ) / M ≤ α + (M : ℝ)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hmax : (y M : ℝ) ≤ 1 + (Nat.floor (α * (M : ℝ)) : ℝ) := by
      exact_mod_cast (max_le (by omega) (Nat.le_add_left _ _) :
        y M ≤ 1 + Nat.floor (α * M))
    have hfl : (Nat.floor (α * (M : ℝ)) : ℝ) ≤ α * (M : ℝ) :=
      Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg M))
    calc (y M : ℝ) / (M : ℝ)
        ≤ (1 + α * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ = α + (M : ℝ)⁻¹ := by field_simp [hM_pos.ne']; ring
  have hinv : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := α)).sub hinv)
    (by simpa using (tendsto_const_nhds (x := α)).add hinv) hlo hhi

/-- Theorem 3 (`main.tex:1021`):
for every `k ≥ 2` and every `(p, P)` on the probability simplex `0 ≤ p`, `0 ≤ P`,
`k * P + (k.choose 2) * p = 1`, the asymptotic worst-case expectation `TAsymp k` is at most
`ENNReal.ofReal (generalStrandBound k p P)`. -/
theorem TAsymp_le_generalStrandBound {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    TAsymp k ≤ ENNReal.ofReal (generalStrandBound k p P) := by
  have hbound_nn : 0 ≤ generalStrandBound k p P := generalStrandBound_nonneg hk hp hP hsum
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let x : ℕ → ℕ := fun M ↦ max 1 (Nat.floor (p * M))
  let y : ℕ → ℕ := fun M ↦ max 1 (Nat.floor (P * M))
  let nNat : ℕ → ℕ := fun M ↦ k * y M + k.choose 2 * x M
  let pSeq : ℕ → ℝ := fun M ↦ (x M : ℝ) / (nNat M : ℝ)
  let PSeq : ℕ → ℝ := fun M ↦ (y M : ℝ) / (nNat M : ℝ)
  have hx1 : ∀ M, 1 ≤ x M := fun M ↦ le_max_left 1 _
  have hy1 : ∀ M, 1 ≤ y M := fun M ↦ le_max_left 1 _
  have hn_pos : ∀ M, 0 < nNat M := fun M ↦ by
    have := Nat.mul_pos (by omega : 0 < k) (hy1 M)
    dsimp [nNat]; omega
  have hx_div : Filter.Tendsto (fun M : ℕ ↦ (x M : ℝ) / M) Filter.atTop (𝓝 p) :=
    tendsto_max_one_floor_div hp
  have hy_div : Filter.Tendsto (fun M : ℕ ↦ (y M : ℝ) / M) Filter.atTop (𝓝 P) :=
    tendsto_max_one_floor_div hP
  have hn_div : Filter.Tendsto (fun M : ℕ ↦ (nNat M : ℝ) / M) Filter.atTop (𝓝 1) := by
    have hcomb : Filter.Tendsto
        (fun M : ℕ ↦ (k : ℝ) * ((y M : ℝ) / M) + (k.choose 2 : ℝ) * ((x M : ℝ) / M))
        Filter.atTop (𝓝 ((k : ℝ) * P + (k.choose 2 : ℝ) * p)) :=
      (hy_div.const_mul (k : ℝ)).add (hx_div.const_mul (k.choose 2 : ℝ))
    rw [hsum] at hcomb
    refine hcomb.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    dsimp [nNat]; push_cast; ring
  have hp_lim : Filter.Tendsto pSeq Filter.atTop (𝓝 p) := by
    have hdiv := hx_div.div hn_div one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (nNat M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos M).ne'
    dsimp [pSeq]; field_simp [hM0, hn0]
  have hP_lim : Filter.Tendsto PSeq Filter.atTop (𝓝 P) := by
    have hdiv := hy_div.div hn_div one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (nNat M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos M).ne'
    dsimp [PSeq]; field_simp [hM0, hn0]
  have hn_inv : Filter.Tendsto (fun M : ℕ ↦ (nNat M : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    have hM_inv : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := (hn_div.inv₀ one_ne_zero).mul hM_inv
    rw [inv_one, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (nNat M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos M).ne'
    field_simp [hM0, hn0]
  let excess : ℕ → ℝ := fun M ↦
    ∑ l ∈ Finset.Ico 1 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * (pSeq M) ^ l /
        (1 - caseIIU k l (pSeq M) (PSeq M)) ^ (l + 1) *
        (2 * (l : ℝ) / ((nNat M : ℝ) * (1 - caseIIU k l (pSeq M) (PSeq M))))
  have hexcess_lim : Filter.Tendsto excess Filter.atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _l ∈ Finset.Ico 1 k, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum' (Finset.Ico 1 k) fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h1u_pos : 0 < 1 - caseIIU k l p P :=
      lt_of_lt_of_le hk_pos (inv_le_one_sub_caseIIU hk hl.1 hl.2 hp hP hsum)
    have hU_lim : Filter.Tendsto (fun M ↦ caseIIU k l (pSeq M) (PSeq M)) Filter.atTop
        (𝓝 (caseIIU k l p P)) := by
      simp_rw [caseIIU_def]
      exact (hp_lim.const_mul _).add (hP_lim.const_mul _)
    have h1U_lim : Filter.Tendsto (fun M ↦ 1 - caseIIU k l (pSeq M) (PSeq M)) Filter.atTop
        (𝓝 (1 - caseIIU k l p P)) := tendsto_const_nhds.sub hU_lim
    have hfront : Filter.Tendsto (fun M ↦
        ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * (pSeq M) ^ l /
          (1 - caseIIU k l (pSeq M) (PSeq M)) ^ (l + 1))
        Filter.atTop
        (𝓝 (((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * p ^ l /
          (1 - caseIIU k l p P) ^ (l + 1))) :=
      (((hp_lim.pow l).const_mul _).div (h1U_lim.pow (l + 1)) (pow_ne_zero _ h1u_pos.ne'))
    have htail : Filter.Tendsto
        (fun M ↦ 2 * (l : ℝ) / ((nNat M : ℝ) * (1 - caseIIU k l (pSeq M) (PSeq M))))
        Filter.atTop (𝓝 0) := by
      have hnum : Filter.Tendsto (fun M ↦ 2 * (l : ℝ) * (nNat M : ℝ)⁻¹)
          Filter.atTop (𝓝 0) := by
        simpa using hn_inv.const_mul (2 * (l : ℝ))
      have hdiv : Filter.Tendsto
          (fun M ↦ (2 * (l : ℝ) * (nNat M : ℝ)⁻¹) / (1 - caseIIU k l (pSeq M) (PSeq M)))
          Filter.atTop (𝓝 0) := by
        have h := hnum.div h1U_lim h1u_pos.ne'
        rw [zero_div] at h
        exact h.congr (fun _ ↦ rfl)
      refine hdiv.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
      dsimp only
      rw [← div_eq_mul_inv, div_div]
    have hmul := hfront.mul htail
    rw [mul_zero] at hmul
    exact hmul
  have htot_lim : Filter.Tendsto
      (fun M ↦ generalStrandBound k (pSeq M) (PSeq M) + excess M)
      Filter.atTop (𝓝 (generalStrandBound k p P)) := by
    simpa using (tendsto_generalStrandBound hk hp hP hsum hp_lim hP_lim).add hexcess_lim
  have hev_n : ∀ᶠ M : ℕ in Filter.atTop, 2 * (k : ℝ) ^ 2 ≤ (nNat M : ℝ) := by
    have hhalf : ∀ᶠ M : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ (nNat M : ℝ) / M :=
      hn_div.eventually (le_mem_nhds (by norm_num))
    filter_upwards [hhalf, Filter.eventually_ge_atTop (max 1 (4 * k ^ 2))] with M hdiv hM
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
    have hMk : (4 * (k : ℝ) ^ 2) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hmul : (1 / 2 : ℝ) * M ≤ nNat M := by
      rwa [le_div_iff₀ hM_pos] at hdiv
    nlinarith
  have hev_lt : ∀ᶠ M : ℕ in Filter.atTop,
      generalStrandBound k (pSeq M) (PSeq M) + excess M < generalStrandBound k p P + (ε : ℝ) :=
    htot_lim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hnM, hltM⟩ := (hev_n.and hev_lt).exists
  let x₀ := x M
  let y₀ := y M
  have hx₀ : 1 ≤ x₀ := hx1 M
  have hy₀ : 1 ≤ y₀ := hy1 M
  have hpM0 : 0 ≤ pSeq M := by dsimp [pSeq]; positivity
  have hPM0 : 0 ≤ PSeq M := by dsimp [PSeq]; positivity
  have hsumM : (k : ℝ) * PSeq M + (k.choose 2 : ℝ) * pSeq M = 1 := by
    have hn0 : (nNat M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos M).ne'
    have hcast : (k : ℝ) * (y M : ℝ) + (k.choose 2 : ℝ) * (x M : ℝ) = (nNat M : ℝ) := by
      dsimp [nNat]; push_cast; ring
    dsimp [pSeq, PSeq]
    field_simp [hn0]
    exact hcast
  have hn_large : ∀ l ∈ Finset.Ico 1 k,
      (2 * l : ℝ) ≤ (k * y₀ + k.choose 2 * x₀ : ℝ) *
        (1 - caseIIU k l ((x₀ : ℝ) / (k * y₀ + k.choose 2 * x₀))
          ((y₀ : ℝ) / (k * y₀ + k.choose 2 * x₀))) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h1u := inv_le_one_sub_caseIIU hk hl.1 hl.2 hpM0 hPM0 hsumM
    have hl_le : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl.2.le
    have hcast_n : (k * y₀ + k.choose 2 * x₀ : ℝ) = (nNat M : ℝ) := by
      dsimp [nNat, x₀, y₀]; push_cast; ring
    have h2l : (2 * l : ℝ) ≤ (nNat M : ℝ) * (k : ℝ)⁻¹ := by
      have hmul : (2 * l : ℝ) * (k : ℝ) ≤ (nNat M : ℝ) := by
        calc (2 * l : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * (k : ℝ) := by gcongr
          _ = 2 * (k : ℝ) ^ 2 := by ring
          _ ≤ (nNat M : ℝ) := hnM
      exact (le_mul_inv_iff₀ hk_pos).mpr hmul
    rw [hcast_n]
    exact h2l.trans (mul_le_mul_of_nonneg_left h1u (Nat.cast_nonneg _))
  have hT_le : TAsymp k ≤ ENNReal.ofReal (generalStrandBound k p P + (ε : ℝ)) := by
    refine TAsymp_le_of_forall_exists fun N ↦ ?_
    let t : ℕ := max N (max 1 (Nat.clog 2 (x₀ * k.choose 2 - 1)))
    have ht1 : 1 ≤ t := le_trans (le_max_left 1 _) (le_max_right N _)
    have hx_cap : x₀ * k.choose 2 ≤ 2 ^ t + 1 := by
      have hlog := Nat.le_pow_clog (by omega : 1 < 2) (x₀ * k.choose 2 - 1)
      have hpow : 2 ^ Nat.clog 2 (x₀ * k.choose 2 - 1) ≤ 2 ^ t :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2)
          ((le_max_right 1 _).trans (le_max_right N _))
      omega
    obtain ⟨β, exps, hrc⟩ := exists_gkRepMatrix_isRecoveryComplete
      (k := k) (x := x₀) (y := y₀) (t := t) hk hy₀ ht1 hx_cap
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 (t * k)
    have : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 2 ^ (t * k) := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (t * k) (by nlinarith)
    have hq_ge : N ≤ 2 ^ (t * k) :=
      (le_max_left N _).trans ((Nat.le_mul_of_pos_right t (by omega)).trans
        (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
    have hTm_real :
        (TmaxMatrix (gkRepMatrix (β : F) exps y₀)).toReal ≤
          generalStrandBound k p P + (ε : ℝ) := by
      have htree := toReal_TmaxMatrix_gkRep_le_generalStrandBound_add hk hx₀ hy₀ β.ne_zero hrc
        hn_large
      dsimp only at htree
      have hex_eq :
          (∑ l ∈ Finset.Ico 1 k,
            ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l *
              ((x₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ)) ^ l /
              (1 - caseIIU k l ((x₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ))
                ((y₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ))) ^ (l + 1) *
              (2 * (l : ℝ) / (((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ) *
                (1 - caseIIU k l ((x₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ))
                  ((y₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ)))))) = excess M :=
        rfl
      have hbd_eq :
          generalStrandBound k ((x₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ))
            ((y₀ : ℝ) / ((k * y₀ + k.choose 2 * x₀ : ℕ) : ℝ)) =
          generalStrandBound k (pSeq M) (PSeq M) :=
        rfl
      rw [hex_eq, hbd_eq] at htree
      exact htree.trans hltM.le
    have hTm_enn : TmaxMatrix (gkRepMatrix (β : F) exps y₀) ≤
        ENNReal.ofReal (generalStrandBound k p P + (ε : ℝ)) := by
      rw [← ENNReal.ofReal_toReal (TmaxMatrix_ne_top_of_rank_eq hrc.rank_eq)]
      exact ENNReal.ofReal_le_ofReal hTm_real
    exact ⟨2 ^ (t * k), hq_ge, hcard ▸ FiniteField.isPrimePow_card F,
      (Tq_le_TmaxMatrix_of_rank_eq hcard (by omega) hrc.rank_eq).trans hTm_enn⟩
  refine hT_le.trans_eq ?_
  rw [ENNReal.ofReal_add hbound_nn hε_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Infimum formulation of Theorem 3 (`main.tex:1021`):
`TAsymp k` is at most the infimum of `ENNReal.ofReal (generalStrandBound k p P)` over the
simplex `0 ≤ p`, `0 ≤ P`, `k * P + (k.choose 2) * p = 1`. -/
theorem TAsymp_le_iInf_generalStrandBound {k : ℕ} (hk : 2 ≤ k) :
    TAsymp k ≤
      ⨅ q : {q : ℝ × ℝ // 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (k : ℝ) * q.2 + (k.choose 2 : ℝ) * q.1 = 1},
        ENNReal.ofReal (generalStrandBound k q.1.1 q.1.2) :=
  le_iInf fun q ↦ TAsymp_le_generalStrandBound hk q.2.1 q.2.2.1 q.2.2.2

/-! ### Quantitative `k = 4`, `α = 0.95` evaluation (`main.tex:1071`) -/

/-- Exact rational comparison at `k = 4`, `α = 0.95`: `generalStrandBound 4` lies strictly between
`0.86375 * 4` and `0.863755 * 4`. -/
theorem generalStrandBound_four_095_lt :
    generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6)) < 0.863755 * 4 := by
  rw [generalStrandBound_def, caseIExp_def, caseIIExp_def,
    Finset.sum_Ico_succ_top (by decide : 2 ≤ 3),
    Finset.sum_Ico_succ_top (by decide : 2 ≤ 2),
    Finset.Ico_self, Finset.sum_empty, zero_add]
  simp only [caseIIU_def]
  norm_num

/-- Strict lower check against the 5-decimal truncation `0.86375 * 4` in `main.tex:1071`. -/
theorem four_mul_086375_lt_generalStrandBound_four_095 :
    0.86375 * 4 < generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6)) := by
  rw [generalStrandBound_def, caseIExp_def, caseIIExp_def,
    Finset.sum_Ico_succ_top (by decide : 2 ≤ 3),
    Finset.sum_Ico_succ_top (by decide : 2 ≤ 2),
    Finset.Ico_self, Finset.sum_empty, zero_add]
  simp only [caseIIU_def]
  norm_num

/-- Quantitative approximation certificate matching `main.tex:1071` (`≈ 0.86375 · 4`). -/
theorem abs_generalStrandBound_four_095_sub_lt :
    |generalStrandBound 4 (1 / (4 * 0.95 + 6)) (0.95 / (4 * 0.95 + 6)) - 0.86375 * 4| <
      0.00002 := by
  rw [abs_lt]
  constructor
  · linarith [four_mul_086375_lt_generalStrandBound_four_095]
  · linarith [generalStrandBound_four_095_lt]

/-- Sharper `k = 4` asymptotic bound `T(4) ≤ 0.863755 * 4` from Theorem 3 at `α = 0.95`. -/
theorem TAsymp_four_le_0863755 : TAsymp 4 ≤ ENNReal.ofReal (0.863755 * 4) := by
  have hle := TAsymp_le_generalStrandBound (k := 4) (by decide)
    (p := 1 / (4 * 0.95 + 6)) (P := 0.95 / (4 * 0.95 + 6)) (by norm_num) (by norm_num)
    (by norm_num [Nat.choose_two_right])
  exact hle.trans (ENNReal.ofReal_le_ofReal generalStrandBound_four_095_lt.le)

/-! ### Corollary 3 (`main.tex:1295-1380`) -/

/-- Symmetric substitution `p = P = 2 / (k^2 + k)` into Theorem 3 (Corollary 3,
`main.tex:1297-1300`). -/
noncomputable def symGeneralStrandBound (k : ℕ) : ℝ :=
  1 + 1 - 2 / ((k : ℝ) ^ 2 + k) + ((k : ℝ) - 1) ^ 2 / (2 * (k + 1 : ℝ)) +
    ((k : ℝ) - 1) * (2 / ((k : ℝ) ^ 2 + k)) * (((k : ℝ) ^ 2 - 3 * k + 2) / (4 * k - 2)) *
      (((k : ℝ) ^ 2 + 5 * k - 2) / (4 * k - 2)) +
    ∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
        ((2 : ℝ) ^ l * k * (k + 1) / (2 * k - l : ℝ) ^ (l + 1))

/-- Definitional expansion of `symGeneralStrandBound`. -/
theorem symGeneralStrandBound_def (k : ℕ) :
    symGeneralStrandBound k =
      1 + 1 - 2 / ((k : ℝ) ^ 2 + k) + ((k : ℝ) - 1) ^ 2 / (2 * (k + 1 : ℝ)) +
        ((k : ℝ) - 1) * (2 / ((k : ℝ) ^ 2 + k)) * (((k : ℝ) ^ 2 - 3 * k + 2) / (4 * k - 2)) *
          (((k : ℝ) ^ 2 + 5 * k - 2) / (4 * k - 2)) +
        ∑ l ∈ Finset.Ico 2 k,
          ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
            ((2 : ℝ) ^ l * k * (k + 1) / (2 * k - l : ℝ) ^ (l + 1)) := by
  rfl

private lemma choose_two_add_self (m : ℕ) :
    ((m.choose 2 : ℝ) + (m : ℝ)) = ((m + 1 : ℝ) * (m : ℝ)) / 2 := by
  have h1 : m.choose 2 + m = (m + 1).choose 2 := by
    have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [Nat.choose_one_right] at hch
    omega
  have hcast : ((m.choose 2 : ℝ) + (m : ℝ)) = ((m + 1).choose 2 : ℝ) := by
    exact_mod_cast h1
  rw [hcast]
  have h2 := two_mul_choose_two (m + 1)
  push_cast at h2
  linarith

/-- Exact algebraic equality evaluating `generalStrandBound k (2 / (k^2 + k)) (2 / (k^2 + k))`
to `symGeneralStrandBound k` for all `k ≥ 2`. -/
theorem generalStrandBound_sym_eq {k : ℕ} (hk : 2 ≤ k) :
    generalStrandBound k (2 / ((k : ℝ) ^ 2 + k)) (2 / ((k : ℝ) ^ 2 + k)) =
      symGeneralStrandBound k := by
  rw [generalStrandBound_def, symGeneralStrandBound_def, caseIExp_def, caseIIExp_def]
  set p : ℝ := 2 / ((k : ℝ) ^ 2 + k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 + k := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have h4k2_pos : (0 : ℝ) < 4 * (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hI : (1 - (k - 1 : ℝ) * p - p) ^ 2 / ((k - 1 : ℝ) * p + p) =
      ((k : ℝ) - 1) ^ 2 / (2 * (k + 1 : ℝ)) := by
    dsimp [p]
    field_simp [hk_pos.ne', hk2_pos.ne', hk1_pos.ne']
    ring
  have hv_eq : caseIIU k 1 p p = ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((k : ℝ) ^ 2 + k) := by
    rw [caseIIU_eq_natCast (by omega : 1 < k), ← add_mul, show k - 1 - 1 = k - 2 by omega,
      choose_two_add_self (k - 2)]
    have hm1 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk, Nat.cast_ofNat]
    rw [hm1]
    dsimp [p]
    ring
  have hv1 : (k - 1 : ℝ) * p * (caseIIU k 1 p p * (2 - caseIIU k 1 p p) /
      (1 - caseIIU k 1 p p) ^ 2) =
      ((k : ℝ) - 1) * (2 / ((k : ℝ) ^ 2 + k)) * (((k : ℝ) ^ 2 - 3 * k + 2) / (4 * k - 2)) *
        (((k : ℝ) ^ 2 + 5 * k - 2) / (4 * k - 2)) := by
    rw [hv_eq]
    dsimp [p]
    field_simp [hk2_pos.ne', h4k2_pos.ne']
    ring
  have hsum_eq : ∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
        (1 - caseIIU k l p p) ^ (l + 1) =
      ∑ l ∈ Finset.Ico 2 k,
        ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
          ((2 : ℝ) ^ l * k * (k + 1) / (2 * k - l : ℝ) ^ (l + 1)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hl2 : 2 ≤ l := hl.1
    have hlk : l < k := hl.2
    have hu_eq : 1 - caseIIU k l p p =
        ((l + 1 : ℝ) * (2 * k - l : ℝ)) / ((k : ℝ) ^ 2 + k) := by
      rw [caseIIU_eq_natCast hlk, ← add_mul, choose_two_add_self (k - l - 1)]
      have hkl1 : ((k - l - 1 : ℕ) : ℝ) = (k : ℝ) - l - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hkl1]
      dsimp [p]
      field_simp [hk2_pos.ne']
      ring
    have hl1_pos : (0 : ℝ) < l + 1 := by positivity
    have h2kl_pos : (0 : ℝ) < 2 * (k : ℝ) - l := by
      have : (l : ℝ) < k := by exact_mod_cast hlk
      linarith
    have hpow_l : (l + 1 : ℝ) ^ (l + 1) = (l + 1 : ℝ) ^ (l - 1) * (l + 1 : ℝ) ^ 2 := by
      rw [← pow_add, show l - 1 + 2 = l + 1 by omega]
    rw [hu_eq]
    dsimp [p]
    rw [div_pow, div_pow, mul_pow, hpow_l]
    have hk2_pow : ((k : ℝ) ^ 2 + k) ^ (l + 1) = ((k : ℝ) ^ 2 + k) ^ l * ((k : ℝ) ^ 2 + k) := by
      rw [pow_succ]
    rw [hk2_pow]
    field_simp [hk2_pos.ne', hl1_pos.ne', h2kl_pos.ne']
  dsimp only
  rw [hI, hv1, hsum_eq]
  ring

private lemma sym_simplex_sum {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (2 / ((k : ℝ) ^ 2 + k)) + (k.choose 2 : ℝ) * (2 / ((k : ℝ) ^ 2 + k)) = 1 := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 + k := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  have hch := two_mul_choose_two k
  field_simp [hk2_pos.ne']
  linarith

/-- Nonnegativity of `symGeneralStrandBound k` for all `k ≥ 2`. -/
theorem symGeneralStrandBound_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ symGeneralStrandBound k := by
  rw [← generalStrandBound_sym_eq hk]
  exact generalStrandBound_nonneg hk (by positivity) (by positivity) (sym_simplex_sum hk)

/-- Corollary 3 finite-`k` upper bound (`main.tex:1297-1300`):
`TAsymp k ≤ ENNReal.ofReal (symGeneralStrandBound k)` for every `k ≥ 2`. -/
theorem TAsymp_le_symGeneralStrandBound {k : ℕ} (hk : 2 ≤ k) :
    TAsymp k ≤ ENNReal.ofReal (symGeneralStrandBound k) := by
  rw [← generalStrandBound_sym_eq hk]
  exact TAsymp_le_generalStrandBound hk (by positivity) (by positivity) (sym_simplex_sum hk)

/-- Finiteness of `TAsymp k` (`TAsymp k ≠ ⊤`) for every `k ≥ 2`. -/
theorem TAsymp_ne_top {k : ℕ} (hk : 2 ≤ k) : TAsymp k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (TAsymp_le_symGeneralStrandBound hk)

/-- Real-valued form of Corollary 3: `(TAsymp k).toReal ≤ symGeneralStrandBound k` for `k ≥ 2`. -/
theorem toReal_TAsymp_le_symGeneralStrandBound {k : ℕ} (hk : 2 ≤ k) :
    (TAsymp k).toReal ≤ symGeneralStrandBound k :=
  ENNReal.toReal_le_of_le_ofReal (symGeneralStrandBound_nonneg hk)
    (TAsymp_le_symGeneralStrandBound hk)

/-! ### Dominated convergence limit `symGeneralStrandBound k / k → π^2 / 12` -/

private noncomputable def akl (k l : ℕ) : ℝ :=
  if 2 ≤ l ∧ l < k then
    ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
      ((2 : ℝ) ^ l * (k + 1) / (2 * k - l : ℝ) ^ (l + 1))
  else 0

private lemma akl_eq_prod {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l < k) :
    akl k l = (1 / ((l + 1 : ℝ) ^ 2)) * (((k + 1 : ℝ) / (2 * k - l : ℝ)) *
      ∏ j ∈ Finset.range l, (2 * ((k - 1 - j : ℕ) : ℝ) / (2 * k - l : ℝ))) := by
  have hif : akl k l = ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
      ((2 : ℝ) ^ l * (k + 1) / (2 * k - l : ℝ) ^ (l + 1)) := by
    dsimp [akl]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hl2, hlk⟩).elim]
  have hdesc : ((k - 1).choose l : ℝ) * (Nat.factorial l : ℝ) =
      ∏ j ∈ Finset.range l, ((k - 1 - j : ℕ) : ℝ) := by
    have hnat : (k - 1).choose l * l.factorial = ∏ j ∈ Finset.range l, (k - 1 - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact_mod_cast hnat
  have hprod : ∏ j ∈ Finset.range l, (2 * ((k - 1 - j : ℕ) : ℝ) / (2 * k - l : ℝ)) =
      (2 : ℝ) ^ l * (∏ j ∈ Finset.range l, ((k - 1 - j : ℕ) : ℝ)) / (2 * k - l : ℝ) ^ l := by
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  have h2kl_ne : (2 * (k : ℝ) - l) ≠ 0 := by
    have : (l : ℝ) < k := by exact_mod_cast hlk
    linarith
  rw [hif, hprod, ← hdesc, pow_succ]
  field_simp [h2kl_ne]
  ring

private lemma akl_nonneg (k l : ℕ) : 0 ≤ akl k l := by
  dsimp [akl]
  split_ifs with h
  · have h2kl : (0 : ℝ) < 2 * k - l := by
      have : (l : ℝ) < k := by exact_mod_cast h.2
      linarith
    positivity
  · exact le_rfl

private lemma akl_le (k l : ℕ) : akl k l ≤ 1 / ((l + 1 : ℝ) ^ 2) := by
  by_cases h : 2 ≤ l ∧ l < k
  · rw [akl_eq_prod h.1 h.2]
    have h2kl_pos : (0 : ℝ) < 2 * k - l := by
      have : (l : ℝ) < k := by exact_mod_cast h.2
      linarith
    have hfront : (k + 1 : ℝ) / (2 * k - l : ℝ) ≤ 1 := by
      rw [div_le_one h2kl_pos]
      have : l + 1 ≤ k := h.2
      have hcast : (l : ℝ) + 1 ≤ k := by exact_mod_cast this
      linarith
    let f : ℕ → ℝ := fun j ↦ 2 * ((k - 1 - j : ℕ) : ℝ) / (2 * k - l : ℝ)
    let P : ℝ := ∏ j ∈ Finset.range l, f j
    have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ by dsimp [f]; positivity
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ hf_nn j
    have hP_sq : P ^ 2 ≤ 1 := by
      have hrefl : P = ∏ j ∈ Finset.range l, f (l - 1 - j) :=
        (Finset.prod_range_reflect f l).symm
      have hprod_sq : P ^ 2 = ∏ j ∈ Finset.range l, (f j * f (l - 1 - j)) := by
        calc P ^ 2 = P * P := sq P
          _ = (∏ j ∈ Finset.range l, f j) * (∏ j ∈ Finset.range l, f (l - 1 - j)) := by
              rw [← hrefl]
          _ = ∏ j ∈ Finset.range l, (f j * f (l - 1 - j)) := Finset.prod_mul_distrib.symm
      rw [hprod_sq]
      refine Finset.prod_le_one₀ (fun j _ ↦ mul_nonneg (hf_nn j) (hf_nn _)) fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsum_nat : (k - 1 - j) + (k - 1 - (l - 1 - j)) = 2 * k - l - 1 := by
        have := h.1; have := h.2; omega
      have hsum_le : ((k - 1 - j : ℕ) : ℝ) + ((k - 1 - (l - 1 - j) : ℕ) : ℝ) ≤
          2 * (k : ℝ) - l := by
        have hnat_le : (k - 1 - j) + (k - 1 - (l - 1 - j)) + l ≤ 2 * k := by
          have := h.1; have := h.2; omega
        have hreal : ((k - 1 - j : ℕ) : ℝ) + ((k - 1 - (l - 1 - j) : ℕ) : ℝ) + (l : ℝ) ≤
            2 * (k : ℝ) := by
          exact_mod_cast hnat_le
        linarith
      have hadd_le : f j + f (l - 1 - j) ≤ 2 := by
        dsimp [f]
        rw [← add_div, ← mul_add, div_le_iff₀ h2kl_pos]
        linarith
      have h4 : 4 * (f j * f (l - 1 - j)) ≤ (f j + f (l - 1 - j)) ^ 2 := by
        nlinarith [sq_nonneg (f j - f (l - 1 - j))]
      have hsq4 : (f j + f (l - 1 - j)) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ f j + f (l - 1 - j) := add_nonneg (hf_nn j) (hf_nn _)
        nlinarith
      linarith
    have hP_le : P ≤ 1 := by nlinarith
    have hmul_le : ((k + 1 : ℝ) / (2 * k - l : ℝ)) * P ≤ 1 := by
      have hfront_nn : 0 ≤ (k + 1 : ℝ) / (2 * k - l : ℝ) := by positivity
      calc ((k + 1 : ℝ) / (2 * k - l : ℝ)) * P
          ≤ 1 * P := mul_le_mul_of_nonneg_right hfront hP_nn
        _ = P := one_mul P
        _ ≤ 1 := hP_le
    calc (1 / ((l + 1 : ℝ) ^ 2)) * (((k + 1 : ℝ) / (2 * k - l : ℝ)) * P)
        ≤ (1 / ((l + 1 : ℝ) ^ 2)) * 1 := mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = 1 / ((l + 1 : ℝ) ^ 2) := mul_one _
  · have h0 : akl k l = 0 := by dsimp [akl]; exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
    rw [h0]
    positivity

private lemma hasSum_inv_sq_succ :
    HasSum (fun l : ℕ ↦ 1 / ((l + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h1
  exact h1.congr_fun fun l ↦ by push_cast; rfl

private lemma summable_inv_sq_succ : Summable (fun l : ℕ ↦ 1 / ((l + 1 : ℝ) ^ 2)) :=
  hasSum_inv_sq_succ.summable

private lemma hasSum_basel_tail :
    HasSum (fun l : ℕ ↦ if 2 ≤ l then 1 / (2 * (l + 1 : ℝ) ^ 2) else 0)
      (Real.pi ^ 2 / 12 - 5 / 8) := by
  have hshift := (hasSum_nat_add_iff' (f := fun l : ℕ ↦ 1 / ((l + 1 : ℝ) ^ 2)) 2).mpr
    hasSum_inv_sq_succ
  have hsum2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 = 5 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum2] at hshift
  have hhalf := hshift.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (Real.pi ^ 2 / 6 - 5 / 4) = Real.pi ^ 2 / 12 - 5 / 8 := by ring
  rw [hval] at hhalf
  have hhalf' : HasSum
      (fun n : ℕ ↦ if 2 ≤ n + 2 then 1 / (2 * ((n + 2 : ℕ) + 1 : ℝ) ^ 2) else 0)
      (Real.pi ^ 2 / 12 - 5 / 8) :=
    hhalf.congr_fun fun n ↦ by
      simp only [show 2 ≤ n + 2 by omega, ↓reduceIte]
      rw [div_mul_div_comm, one_mul]
  have hpad := hhalf'.sum_range_add (k := 2)
    (f := fun l : ℕ ↦ if 2 ≤ l then 1 / (2 * (l + 1 : ℝ) ^ 2) else 0)
  have hzero : ∑ l ∈ Finset.range 2,
      (if 2 ≤ l then 1 / (2 * (l + 1 : ℝ) ^ 2) else 0) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rwa [hzero, zero_add] at hpad

private lemma tendsto_akl (l : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ akl k l) Filter.atTop
      (𝓝 (if 2 ≤ l then 1 / (2 * (l + 1 : ℝ) ^ 2) else 0)) := by
  by_cases hl2 : 2 ≤ l
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hl2).elim]
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto (fun k : ℕ ↦ 2 - (l : ℝ) * (k : ℝ)⁻¹) Filter.atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.const_mul (l : ℝ))
    have hfront : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (2 * k - l : ℝ)) Filter.atTop
        (𝓝 (1 / 2 : ℝ)) := by
      have hnum : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hdiv : Filter.Tendsto
          (fun k : ℕ ↦ ((1 : ℝ) + (k : ℝ)⁻¹) / (2 - (l : ℝ) * (k : ℝ)⁻¹))
          Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
        (hnum.div hden (by norm_num)).congr (fun _ ↦ rfl)
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (l + 1)] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2l : 2 * (k : ℝ) - l ≠ 0 := by
        have : (l : ℝ) < k := by exact_mod_cast hk
        linarith
      field_simp [hk0, hk2l]
    have hprod : Filter.Tendsto
        (fun k : ℕ ↦ ∏ j ∈ Finset.range l, (2 * ((k - 1 - j : ℕ) : ℝ) / (2 * k - l : ℝ)))
        Filter.atTop (𝓝 1) := by
      have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range l, (1 : ℝ) := by simp
      rw [h1]
      refine tendsto_finset_prod' (Finset.range l) fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hnum : Filter.Tendsto (fun k : ℕ ↦ 2 - 2 * ((j : ℝ) + 1) * (k : ℝ)⁻¹)
          Filter.atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
          (hinv.const_mul (2 * ((j : ℝ) + 1)))
      have hdiv : Filter.Tendsto
          (fun k : ℕ ↦ (2 - 2 * ((j : ℝ) + 1) * (k : ℝ)⁻¹) / (2 - (l : ℝ) * (k : ℝ)⁻¹))
          Filter.atTop (𝓝 1) := by
        have h := hnum.div hden (by norm_num)
        rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
        exact h.congr (fun _ ↦ rfl)
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (l + 1)] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2l : 2 * (k : ℝ) - l ≠ 0 := by
        have : (l : ℝ) < k := by exact_mod_cast hk
        linarith
      have hsub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - ((j : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      rw [hsub]
      field_simp [hk0, hk2l]
    have htot := ((hfront.mul hprod).const_mul (1 / ((l + 1 : ℝ) ^ 2)))
    have heq_lim : 1 / ((l + 1 : ℝ) ^ 2) * ((1 / 2 : ℝ) * 1) = 1 / (2 * (l + 1 : ℝ) ^ 2) := by
      rw [mul_one, div_mul_div_comm, one_mul, mul_comm _ 2]
    rw [heq_lim] at htot
    refine htot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (l + 1)] with k hk
    exact (akl_eq_prod hl2 hk).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hl2 h).elim]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp [akl]
    rw [ite_eq_right_iff.mpr fun h ↦ (hl2 h.1).elim]

private lemma tendsto_tsum_akl :
    Filter.Tendsto (fun k : ℕ ↦ ∑' l : ℕ, akl k l) Filter.atTop
      (𝓝 (Real.pi ^ 2 / 12 - 5 / 8)) := by
  have hbound : ∀ᶠ k : ℕ in Filter.atTop, ∀ l : ℕ, ‖akl k l‖ ≤ 1 / ((l + 1 : ℝ) ^ 2) :=
    Filter.Eventually.of_forall fun k l ↦ by
      rw [Real.norm_of_nonneg (akl_nonneg k l)]
      exact akl_le k l
  have hlim := tendsto_tsum_of_dominated_convergence summable_inv_sq_succ tendsto_akl hbound
  rwa [hasSum_basel_tail.tsum_eq] at hlim

private lemma tsum_akl_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    (∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
        ((2 : ℝ) ^ l * k * (k + 1) / (2 * k - l : ℝ) ^ (l + 1))) / (k : ℝ) =
      ∑' l : ℕ, akl k l := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htsum : ∑' l : ℕ, akl k l = ∑ l ∈ Finset.range k, akl k l := by
    refine tsum_eq_sum fun l hl ↦ ?_
    rw [Finset.mem_range, not_lt] at hl
    dsimp [akl]
    exact ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hl) h.2).elim
  have hsub : Finset.Ico 2 k ⊆ Finset.range k := fun l hl ↦ by
    rw [Finset.mem_Ico] at hl; exact Finset.mem_range.mpr hl.2
  have hrange : ∑ l ∈ Finset.range k, akl k l = ∑ l ∈ Finset.Ico 2 k, akl k l := by
    symm
    refine Finset.sum_subset hsub fun l hl1 hl2 ↦ ?_
    rw [Finset.mem_range] at hl1
    rw [Finset.mem_Ico, not_and_or] at hl2
    have hl2' : ¬ 2 ≤ l := by
      rcases hl2 with h | h
      · exact h
      · exact absurd hl1 h
    dsimp [akl]
    exact ite_eq_right_iff.mpr fun h ↦ (hl2' h.1).elim
  rw [htsum, hrange, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl
  dsimp [akl]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
  field_simp [hk0]

/-- Limit of the normalized Corollary 3 bound (`main.tex:1370-1379`):
`symGeneralStrandBound k / k → π^2 / 12` as `k → ∞`. -/
theorem tendsto_symGeneralStrandBound_div :
    Filter.Tendsto (fun k : ℕ ↦ symGeneralStrandBound k / (k : ℝ)) Filter.atTop
      (𝓝 (Real.pi ^ 2 / 12)) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA : Filter.Tendsto (fun k : ℕ ↦ (1 + 1 - 2 / ((k : ℝ) ^ 2 + k)) / (k : ℝ))
      Filter.atTop (𝓝 0) := by
    have hnum : Filter.Tendsto (fun k : ℕ ↦ 1 + 1 - 2 / ((k : ℝ) ^ 2 + k))
        Filter.atTop (𝓝 2) := by
      have hsq : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 + k) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_)
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        exact le_add_of_nonneg_right (Nat.cast_nonneg k)
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) ^ 2 + k)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have hsub : Filter.Tendsto (fun k : ℕ ↦ 2 - 2 / ((k : ℝ) ^ 2 + k))
          Filter.atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
      exact hsub.congr (fun _ ↦ by ring)
    have hmul := hnum.mul hinv
    rw [mul_zero] at hmul
    exact hmul.congr' (Filter.Eventually.of_forall fun k ↦ (div_eq_mul_inv _ _).symm)
  have hB : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2 / (2 * (k + 1 : ℝ)) / (k : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlim : Filter.Tendsto
        (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ 2 / (2 * (1 + (k : ℝ)⁻¹)))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ 2) Filter.atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2
      have h2 : Filter.Tendsto (fun k : ℕ ↦ 2 * (1 + (k : ℝ)⁻¹)) Filter.atTop (𝓝 2) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).const_mul 2
      exact (h1.div h2 (by norm_num)).congr (fun _ ↦ rfl)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk0, hk1]
  have hC : Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) - 1) * (2 / ((k : ℝ) ^ 2 + k)) *
        (((k : ℝ) ^ 2 - 3 * k + 2) / (4 * k - 2)) *
        (((k : ℝ) ^ 2 + 5 * k - 2) / (4 * k - 2)) / (k : ℝ))
      Filter.atTop (𝓝 (1 / 8 : ℝ)) := by
    have hinv2 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using hinv.pow 2
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - (k : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 2 / (1 + (k : ℝ)⁻¹)) Filter.atTop (𝓝 2) := by
      have h1' : Filter.Tendsto (fun k : ℕ ↦ 1 + (k : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div h1' one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr (fun _ ↦ rfl)
    have h3 : Filter.Tendsto
        (fun k : ℕ ↦ (1 - 3 * (k : ℝ)⁻¹ + 2 * ((k : ℝ)⁻¹) ^ 2) / (4 - 2 * (k : ℝ)⁻¹))
        Filter.atTop (𝓝 (1 / 4 : ℝ)) := by
      have hn : Filter.Tendsto (fun k : ℕ ↦ 1 - 3 * (k : ℝ)⁻¹ + 2 * ((k : ℝ)⁻¹) ^ 2)
          Filter.atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 3)).add
          (hinv2.const_mul 2)
      have hd : Filter.Tendsto (fun k : ℕ ↦ 4 - 2 * (k : ℝ)⁻¹) Filter.atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub (hinv.const_mul 2)
      exact (hn.div hd (by norm_num)).congr (fun _ ↦ rfl)
    have h4 : Filter.Tendsto
        (fun k : ℕ ↦ (1 + 5 * (k : ℝ)⁻¹ - 2 * ((k : ℝ)⁻¹) ^ 2) / (4 - 2 * (k : ℝ)⁻¹))
        Filter.atTop (𝓝 (1 / 4 : ℝ)) := by
      have hn : Filter.Tendsto (fun k : ℕ ↦ 1 + 5 * (k : ℝ)⁻¹ - 2 * ((k : ℝ)⁻¹) ^ 2)
          Filter.atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 5)).sub
          (hinv2.const_mul 2)
      have hd : Filter.Tendsto (fun k : ℕ ↦ 4 - 2 * (k : ℝ)⁻¹) Filter.atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub (hinv.const_mul 2)
      exact (hn.div hd (by norm_num)).congr (fun _ ↦ rfl)
    have hlim := ((h1.mul h2).mul h3).mul h4
    rw [show (1 : ℝ) * 2 * (1 / 4) * (1 / 4) = 1 / 8 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk2 : (k : ℝ) ^ 2 + k ≠ 0 := by positivity
    have h4k2 : 4 * (k : ℝ) - 2 ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp [hk0, hk2, h4k2]
  have hD : Filter.Tendsto
      (fun k : ℕ ↦ (∑ l ∈ Finset.Ico 2 k,
        ((k - 1).choose l : ℝ) / ((l + 1 : ℝ) ^ 2) * (Nat.factorial l : ℝ) *
          ((2 : ℝ) ^ l * k * (k + 1) / (2 * k - l : ℝ) ^ (l + 1))) / (k : ℝ))
      Filter.atTop (𝓝 (Real.pi ^ 2 / 12 - 5 / 8)) := by
    refine tendsto_tsum_akl.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (tsum_akl_eq_sum hk).symm
  have hsum_lim := ((hA.add hB).add hC).add hD
  rw [show (0 : ℝ) + 1 / 2 + 1 / 8 + (Real.pi ^ 2 / 12 - 5 / 8) = Real.pi ^ 2 / 12 by ring]
    at hsum_lim
  refine hsum_lim.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [symGeneralStrandBound_def]
  simp only [add_div]

/-- Corollary 3 (`main.tex:1303`) in `ℝ`:
`Filter.liminf (fun k : ℕ ↦ (TAsymp k).toReal / (k : ℝ)) Filter.atTop ≤ Real.pi ^ 2 / 12`. -/
theorem liminf_toReal_TAsymp_div_le :
    Filter.liminf (fun k : ℕ ↦ (TAsymp k).toReal / (k : ℝ)) Filter.atTop ≤ Real.pi ^ 2 / 12 := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      (TAsymp k).toReal / (k : ℝ) ≤ symGeneralStrandBound k / (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact div_le_div_of_nonneg_right (toReal_TAsymp_le_symGeneralStrandBound hk)
      (Nat.cast_nonneg k)
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (TAsymp k).toReal / (k : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k : ℕ ↦
      div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k))⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ symGeneralStrandBound k / (k : ℝ)) :=
    tendsto_symGeneralStrandBound_div.isCoboundedUnder_ge
  calc Filter.liminf (fun k : ℕ ↦ (TAsymp k).toReal / (k : ℝ)) Filter.atTop
      ≤ Filter.liminf (fun k : ℕ ↦ symGeneralStrandBound k / (k : ℝ)) Filter.atTop :=
        Filter.liminf_le_liminf hev hbdd hcobdd
    _ = Real.pi ^ 2 / 12 := tendsto_symGeneralStrandBound_div.liminf_eq

/-- Corollary 3 (`main.tex:1303`) in `ℝ≥0∞`:
`Filter.liminf (fun k : ℕ ↦ TAsymp k / (k : ℝ≥0∞)) Filter.atTop ≤`
`ENNReal.ofReal (Real.pi ^ 2 / 12)`. -/
theorem liminf_TAsymp_div_le :
    Filter.liminf (fun k : ℕ ↦ TAsymp k / (k : ℝ≥0∞)) Filter.atTop ≤
      ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (symGeneralStrandBound k / (k : ℝ)))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.pi ^ 2 / 12))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_symGeneralStrandBound_div
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      TAsymp k / (k : ℝ≥0∞) ≤ ENNReal.ofReal (symGeneralStrandBound k / (k : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [ENNReal.ofReal_div_of_pos hk_pos, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right (TAsymp_le_symGeneralStrandBound hk) (k : ℝ≥0∞)
  calc Filter.liminf (fun k : ℕ ↦ TAsymp k / (k : ℝ≥0∞)) Filter.atTop
      ≤ Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (symGeneralStrandBound k / (k : ℝ)))
          Filter.atTop := Filter.liminf_le_liminf hev
    _ = ENNReal.ofReal (Real.pi ^ 2 / 12) := hlim.liminf_eq

end Papers.arxiv_2501_12274
