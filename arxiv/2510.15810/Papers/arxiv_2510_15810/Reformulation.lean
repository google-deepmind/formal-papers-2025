module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal
   Timeslot Allocation and Beam Selection", arXiv:2510.15810 (v2),
   https://arxiv.org/abs/2510.15810v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.McCormick.Basic
public import Papers.arxiv_2510_15810.ReformulationDefs

/-!
# MILP Reformulation and Exact Equivalence for Resilient Full-Duplex ISAC

Formalizes the proofs of Section III (`sec:proposed-approach`) of `arXiv:2510.15810v2`
(Abanto-Leon and Maghsudi, 2025), proving exact equivalence between the semi-infinite
nonconvex MINLP $\mathcal{P}(\boldsymbol{\Omega})$ and the reformulated MILP
$\mathcal{P}'(\boldsymbol{\Omega}')$ across Procedures 1--4
(`proc:procedure-1`--`proc:procedure-4`), together with the worst-case search-space
cardinality analysis in the Remark.

## Main declarations

- `Papers.arxiv_2510_15810.proc1_objective_eq`: Procedure 1 exact equivalence of
  $f(\boldsymbol{\Omega})$ and $f'(\boldsymbol{\Omega}')$ under McCormick linearization
  $\mathrm{D}_1$--$\mathrm{D}_4$.
- `Papers.arxiv_2510_15810.proc2_sensing_iff`: Procedure 2 exact equivalence of
  $\mathrm{C}_{11}$--$\mathrm{C}_{12}$ with $\mathrm{E}_1$--$\mathrm{E}_3$ via worst-case
  uncertainty maximization at $\Delta\upsilon_{\mathrm{si}} = \epsilon$.
- `Papers.arxiv_2510_15810.proc3_activeOr_iff`: Procedure 3 exact equivalence of
  $\mathrm{C}_3$ with linear inequalities $\mathrm{F}_1$--$\mathrm{F}_4$.
- `Papers.arxiv_2510_15810.proc4_sensing_iff`: Procedure 4 exact equivalence of
  $\mathrm{C}_7, \mathrm{C}_{10}, \mathrm{E}_2, \mathrm{E}_3$ with $\mathrm{G}_1$--$\mathrm{G}_6$.
- `Papers.arxiv_2510_15810.problem_equiv`: Main equivalence theorem between
  $\mathcal{P}(\boldsymbol{\Omega})$ and $\mathcal{P}'(\boldsymbol{\Omega}')$ (equal
  achievable objective values and constructive mappings).

## Source correspondence

- `sections/proposed-approach.tex` (`sec:proposed-approach`):
  - Procedure 1 (`proc:procedure-1`, `D1`--`D4`, `D_aux,1`--`D_aux,5`, $f_{\mathrm{aux},1}$,
    $f_{\mathrm{aux},2}$, $f'$): `mccormickBinary_iff_mul`, `proc1_normSq_sum_eq`,
    `proc1_logSubadditivity`, `proc1_log_sum_eq`, `proc1_objective_eq`
  - Procedure 2 (`proc:procedure-2`, `E1`--`E3`, `E_aux,1`--`E_aux,5`):
    `proc2_worstCase_sq_max`, `rxBeam_eq_zero_of_zeta_zero`, `rxBeam_normSq_eq_zeta`,
    `proc2_sensing_iff`
  - Procedure 3 (`proc:procedure-3`, `F1`--`F4`): `proc3_activeOr_iff`
  - Procedure 4 (`proc:procedure-4`, `G1`--`G6`, `G_aux,1`--`G_aux,7`):
    `proc4_bilinear_normSq_eq`, `proc4_rxNormSq_eq`, `proc4_sensing_iff`
  - Equivalence between $\mathcal{P}(\boldsymbol{\Omega})$ and
    $\mathcal{P}'(\boldsymbol{\Omega}')$: `origToReform_feasible_and_obj`,
    `reformToOrig_feasible_and_obj`, `problem_equiv`

## Formalization Notes

- Discrepancies in Section III (`sections/proposed-approach.tex`) are documented and witnessed in
  `README.md#formalization-notes` and `Papers/arxiv_2510_15810/Errata.lean`.
-/

public section

namespace Papers.arxiv_2510_15810

open scoped BigOperators

/-- McCormick linearization of the product of two binary variables $x, y \in \{0, 1\}$,
connecting the paper's four inequalities (`D1`--`D4` and `G2`--`G5`) to
`Optimization.IsMcCormickEnv` from `PaperLib.Optimization.McCormick.Basic`. -/
lemma mccormickBinary_iff_mul {x y w : ℝ} (hx : IsBinary x) (hy : IsBinary y) :
    (w ≤ x ∧ w ≤ y ∧ w ≥ x + y - 1 ∧ w ≥ 0) ↔ w = x * y := by
  have hmc : (w ≤ x ∧ w ≤ y ∧ w ≥ x + y - 1 ∧ w ≥ 0) ↔
      PaperLib.Optimization.IsMcCormickEnv 0 1 0 1 x y w := by
    rw [PaperLib.Optimization.isMcCormickEnv_iff]
    have hx0 : 0 ≤ x := hx.nonneg
    have hx1 : x ≤ 1 := hx.le_one
    have hy0 : 0 ≤ y := hy.nonneg
    have hy1 : y ≤ 1 := hy.le_one
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨hx0, hx1, hy0, hy1, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨_, _, _, _, hL1, hL2, hU1, hU2⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [hmc, PaperLib.Optimization.isMcCormickEnv_iff_eq_mul_of_eq_left hx]
  refine ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hx.nonneg, hx.le_one, hy.nonneg, hy.le_one, h⟩⟩

/-- Procedure 3 (`proc:procedure-3`): equivalence of logical OR $\gamma_s = \kappa_s \lor \zeta_s$
with the four linear inequalities $\mathrm{F}_1$--$\mathrm{F}_4$ when
$\kappa_s, \zeta_s \in \{0, 1\}$. -/
theorem proc3_activeOr_iff {κ ζ γ : ℝ} (hκ : IsBinary κ) (hζ : IsBinary ζ) :
    γ = binaryOr κ ζ ↔ (γ ≤ κ + ζ ∧ γ ≥ κ ∧ γ ≥ ζ ∧ γ ≤ 1) := by
  rcases hκ with rfl | rfl <;> rcases hζ with rfl | rfl <;> simp only [binaryOr_apply]
  · constructor
    · intro h; rw [max_self] at h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, _, _⟩; rw [max_self]; linarith
  · constructor
    · intro h; norm_num at h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨_, _, h3, h4⟩; norm_num; linarith
  · constructor
    · intro h; norm_num at h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨_, h2, _, h4⟩; norm_num; linarith
  · constructor
    · intro h; rw [max_self] at h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨_, h2, _, h4⟩; rw [max_self]; linarith

/-- One-hot indicator collapse for sums: when $x_b \in \{0, 1\}$ and $\sum_b x_b \in \{0, 1\}$,
the squared norm of a linear combination equals the sum of squared norms. -/
lemma proc1_normSq_sum_eq {ι : Type*} [Fintype ι] {v : ι → ℂ} {x : ι → ℝ}
    (hx_bin : ∀ i, IsBinary (x i)) (hx_sum : IsBinary (∑ i : ι, x i)) :
    ‖∑ i : ι, v i * (x i : ℂ)‖ ^ 2 = ∑ i : ι, ‖v i * (x i : ℂ)‖ ^ 2 := by
  classical
  rcases hx_sum with hsum0 | hsum1
  · have hzero : ∀ i, x i = 0 := by
      intro i
      have hle : x i ≤ ∑ j : ι, x j :=
        Finset.single_le_sum (fun j _ ↦ (hx_bin j).nonneg) (Finset.mem_univ i)
      linarith [(hx_bin i).nonneg]
    simp [hzero]
  · have hex : ∃ i₀ : ι, x i₀ = 1 ∧ ∀ i ≠ i₀, x i = 0 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : ι, x i = 0 := by
        intro i
        rcases hx_bin i with hi0 | hi1
        · exact hi0
        · obtain ⟨j, hjne, hj⟩ := hno i hi1
          rcases hx_bin j with hj0 | hj1
          · exact False.elim (hj hj0)
          · have hge : x i + x j ≤ ∑ k : ι, x k := by
              have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
              have hsum_le : ∑ k ∈ ({i, j} : Finset ι), x k ≤ ∑ k : ι, x k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ (hx_bin k).nonneg)
              rwa [Finset.sum_pair hjne.symm] at hsum_le
            linarith
      have : ∑ i : ι, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
      linarith
    rcases hex with ⟨i₀, hi0, hother⟩
    have hL : (∑ i : ι, v i * (x i : ℂ)) = v i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi0]
      · intro i _ hine
        simp [hother i hine]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    have hR : (∑ i : ι, ‖v i * (x i : ℂ)‖ ^ 2) = ‖v i₀‖ ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi0]
      · intro i _ hine
        simp [hother i hine]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    rw [hL, hR]

/-- Procedure 1 logarithm subadditivity (`D_aux,4`): for nonnegative $a_i \geq 0$,
$\log_2(1 + \sum_i a_i) \leq \sum_i \log_2(1 + a_i)$. -/
theorem proc1_logSubadditivity {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Real.logb 2 (1 + ∑ i : ι, a i) ≤ ∑ i : ι, Real.logb 2 (1 + a i) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : Real.log (1 + ∑ i : ι, a i) ≤ ∑ i : ι, Real.log (1 + a i) by
    simp only [Real.logb]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right h hlog2_pos.le
  rw [← Real.log_prod (fun i _ ↦ by linarith [ha i])]
  have hsum_nonneg : 0 ≤ ∑ i : ι, a i := Finset.sum_nonneg fun i _ ↦ ha i
  refine Real.log_le_log (by linarith) ?_
  clear hlog2_pos hsum_nonneg
  have hprod : ∀ s : Finset ι, 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk]
      have h1 : 0 ≤ a k := ha k
      have h2 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ ↦ ha i
      have hprod_ge : 1 ≤ ∏ i ∈ s, (1 + a i) := by linarith
      nlinarith
  exact hprod Finset.univ

/-- Procedure 1 exact sum-log equality (`D_aux,4` tight when at most one term is nonzero):
when $x_i \in \{0, 1\}$ and $\sum_i x_i \in \{0, 1\}$,
$\log_2(1 + \sum_i c_i x_i) = \sum_i \log_2(1 + c_i x_i)$. -/
theorem proc1_log_sum_eq {ι : Type*} [Fintype ι] {c x : ι → ℝ}
    (hx_bin : ∀ i, IsBinary (x i)) (hx_sum : IsBinary (∑ i : ι, x i)) :
    Real.logb 2 (1 + ∑ i : ι, c i * x i) = ∑ i : ι, Real.logb 2 (1 + c i * x i) := by
  classical
  rcases hx_sum with hsum0 | hsum1
  · have hzero : ∀ i, x i = 0 := by
      intro i
      have hle : x i ≤ ∑ j : ι, x j :=
        Finset.single_le_sum (fun j _ ↦ (hx_bin j).nonneg) (Finset.mem_univ i)
      linarith [(hx_bin i).nonneg]
    simp [hzero]
  · have hex : ∃ i₀ : ι, x i₀ = 1 ∧ ∀ i ≠ i₀, x i = 0 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : ι, x i = 0 := by
        intro i
        rcases hx_bin i with hi0 | hi1
        · exact hi0
        · obtain ⟨j, hjne, hj⟩ := hno i hi1
          rcases hx_bin j with hj0 | hj1
          · exact False.elim (hj hj0)
          · have hge : x i + x j ≤ ∑ k : ι, x k := by
              have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
              have hsum_le : ∑ k ∈ ({i, j} : Finset ι), x k ≤ ∑ k : ι, x k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ (hx_bin k).nonneg)
              rwa [Finset.sum_pair hjne.symm] at hsum_le
            linarith
      have : ∑ i : ι, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
      linarith
    rcases hex with ⟨i₀, hi0, hother⟩
    have hL : (∑ i : ι, c i * x i) = c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi0]
      · intro i _ hine
        simp [hother i hine]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    have hR : (∑ i : ι, Real.logb 2 (1 + c i * x i)) = Real.logb 2 (1 + c i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi0]
      · intro i _ hine
        simp [hother i hine]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    rw [hL, hR]

/-- Procedure 1 (`proc:procedure-1`): under $\mathrm{C}_1, \mathrm{C}_2, \mathrm{C}_3,
\mathrm{C}_5, \mathrm{C}_6, \mathrm{C}_7$ and the McCormick linearization
$\mathrm{D}_1$--$\mathrm{D}_4$, the original throughput $f(\boldsymbol{\Omega})$ equals the
reformulated MILP objective $f'(\boldsymbol{\Omega}')$. -/
theorem proc1_objective_eq (P : SystemParams) (hP : P.IsWellPosed)
    (Ω : OriginalVars P) (Ω' : ReformulatedVars P)
    (hκ : ∀ s, Ω'.κ s = Ω.κ s) (hχ : ∀ b s, Ω'.χ b s = Ω.χ b s)
    (hc1 : c1_binaryCom P Ω) (hc2 : c2_binarySen P Ω) (hc3 : c3_activeOr P Ω)
    (hc5 : c5_binaryTx P Ω) (hc6 : c6_oneHotTx P Ω) (hc7 : c7_txBeam P Ω)
    (hd1 : d1_deltaLeChi P Ω') (hd2 : d2_deltaLeKappa P Ω')
    (hd3 : d3_deltaGeSum P Ω') (hd4 : d4_deltaNonneg P Ω') :
    throughputObj P Ω = reformThroughputObj P Ω' := by
  rw [throughputObj_def, reformThroughputObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hγ_bin : IsBinary (Ω.γ s) := by
    rw [hc3 s]
    exact (hc1 s).binaryOr (hc2 s)
  have hδ_eq : ∀ b : Fin P.Ltx, Ω'.δ b s = Ω.χ b s * Ω.κ s := fun b ↦
    (mccormickBinary_iff_mul (hc5 b s) (hc1 s)).mp
      ⟨by rw [← hχ b s]; exact hd1 b s,
       by rw [← hκ s]; exact hd2 b s,
       by rw [← hχ b s, ← hκ s]; exact hd3 b s,
       hd4 b s⟩
  have h_inner_eq :
      inner ℂ P.commChannel (Ω.t s) * (Ω.κ s : ℂ) =
        ∑ b : Fin P.Ltx,
          inner ℂ P.commChannel (P.txCodebook b) * ((Ω.χ b s * Ω.κ s : ℝ) : ℂ) := by
    rw [hc7 s, inner_sum]
    simp only [Finset.sum_mul, inner_smul_right, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have h_snr_eq :
      commSnr P Ω s =
        ∑ b : Fin P.Ltx, ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 * Ω'.δ b s := by
    rw [commSnr_def, h_inner_eq]
    have hχκ_bin : ∀ b, IsBinary (Ω.χ b s * Ω.κ s) := by
      intro b
      rcases hc5 b s with hx | hx <;> rcases hc1 s with hk | hk <;> simp [hx, hk]
    have hχκ_sum : IsBinary (∑ b : Fin P.Ltx, Ω.χ b s * Ω.κ s) := by
      rw [← Finset.sum_mul, hc6 s]
      rcases hγ_bin with hg | hg <;> rcases hc1 s with hk | hk <;> simp [hg, hk]
    rw [proc1_normSq_sum_eq hχκ_bin hχκ_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hδ_eq b]
    have hscaled : ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 =
        ‖inner ℂ P.commChannel (P.txCodebook b)‖ ^ 2 / P.noiseCom := by
      rw [scaledCommChannel_def, inner_smul_left]
      simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, one_div, inv_pow, Real.sq_sqrt hP.noiseCom_pos.le]
      ring
    rw [hscaled]
    rcases hχκ_bin b with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [h_snr_eq]
  have hlog : Real.logb 2 (1 + ∑ b : Fin P.Ltx,
      ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 * Ω'.δ b s) =
      ∑ b : Fin P.Ltx, Real.logb 2
        (1 + ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 * Ω'.δ b s) := by
    have hδ_bin : ∀ b, IsBinary (Ω'.δ b s) := by
      intro b
      rw [hδ_eq b]
      rcases hc5 b s with hx | hx <;> rcases hc1 s with hk | hk <;> simp [hx, hk]
    have hδ_sum : IsBinary (∑ b : Fin P.Ltx, Ω'.δ b s) := by
      simp_rw [hδ_eq, ← Finset.sum_mul, hc6 s]
      rcases hγ_bin with hg | hg <;> rcases hc1 s with hk | hk <;> simp [hg, hk]
    exact proc1_log_sum_eq hδ_bin hδ_sum
  rw [hlog, Finset.mul_sum]

/-- Procedure 2 (`proc:procedure-2`, `E_aux,5` to `E_3`): for $\bar{\upsilon}_{\mathrm{si}} \geq 0$
and $\epsilon \geq 0$, the squared residual SI factor $\upsilon_{\mathrm{si}}^2$ over
$\upsilon_{\mathrm{si}} \in \Upsilon$ achieves its maximum
$(\bar{\upsilon}_{\mathrm{si}} + \epsilon)^2$ at $\Delta\upsilon_{\mathrm{si}} = \epsilon$. -/
theorem proc2_worstCase_sq_max (P : SystemParams) (hP : P.IsWellPosed) :
    (P.estSiFactor + P.siErrorBound) ∈ P.residualSiSet ∧
      ∀ υ ∈ P.residualSiSet, υ ^ 2 ≤ (P.estSiFactor + P.siErrorBound) ^ 2 := by
  refine ⟨⟨P.siErrorBound, rfl, le_rfl⟩, ?_⟩
  rintro υ ⟨Δυ, rfl, hΔ⟩
  have hΔ_le : Δυ ≤ P.siErrorBound := by
    nlinarith [hP.siErrorBound_nonneg]
  have hΔ_ge : -P.siErrorBound ≤ Δυ := by
    nlinarith [hP.siErrorBound_nonneg]
  have habs : |P.estSiFactor + Δυ| ≤ P.estSiFactor + P.siErrorBound := by
    rw [abs_le]
    constructor <;> linarith [hP.estSiFactor_nonneg, hP.siErrorBound_nonneg]
  nlinarith [abs_nonneg (P.estSiFactor + Δυ), sq_abs (P.estSiFactor + Δυ)]

/-- Under $\mathrm{C}_2, \mathrm{C}_8, \mathrm{C}_9, \mathrm{C}_{10}$, if $\zeta_s = 0$
then $\mathbf{r}_s = \mathbf{0}$, and if $\zeta_s = 1$ then $\mathbf{r}_s = \mathbf{c}_{c_0}$
with $\|\mathbf{r}_s\|_2 = 1 > 0$ (Footnote 2 of `proc:procedure-2`). -/
lemma rxBeam_eq_zero_of_zeta_zero (P : SystemParams) (Ω : OriginalVars P)
    (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω) (hc10 : c10_rxBeam P Ω)
    {s : Fin P.S} (hζ0 : Ω.ζ s = 0) : Ω.r s = 0 := by
  have hall0 : ∀ c : Fin P.Lrx, Ω.ρ c s = 0 := by
    intro c
    have hle : Ω.ρ c s ≤ ∑ c' : Fin P.Lrx, Ω.ρ c' s :=
      Finset.single_le_sum (fun c' _ ↦ (hc8 c' s).nonneg) (Finset.mem_univ c)
    rw [hc9 s, hζ0] at hle
    linarith [(hc8 c s).nonneg]
  rw [hc10 s]
  simp [hall0]

/-- Norm squared of $\mathbf{r}_s$ under $\mathrm{C}_8$--$\mathrm{C}_{10}$ equals
$\sum_c \|\mathbf{c}_c\|_2^2 \rho_{c,s} = \zeta_s$ (when codewords have unit norm). -/
lemma rxBeam_normSq_eq_zeta (P : SystemParams) (hP : P.IsWellPosed) (Ω : OriginalVars P)
    (hc2 : c2_binarySen P Ω) (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω)
    (hc10 : c10_rxBeam P Ω) (s : Fin P.S) :
    ‖Ω.r s‖ ^ 2 = Ω.ζ s := by
  rcases hc2 s with h0 | h1
  · rw [h0, rxBeam_eq_zero_of_zeta_zero P Ω hc8 hc9 hc10 h0]
    simp
  · have hex : ∃ c₀ : Fin P.Lrx, Ω.ρ c₀ s = 1 ∧ ∀ c ≠ c₀, Ω.ρ c s = 0 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ c : Fin P.Lrx, Ω.ρ c s = 0 := by
        intro c
        rcases hc8 c s with hc0 | hc1
        · exact hc0
        · obtain ⟨c', hcne, hcn0⟩ := hno c hc1
          rcases hc8 c' s with hc'0 | hc'1
          · exact False.elim (hcn0 hc'0)
          · have hge : Ω.ρ c s + Ω.ρ c' s ≤ ∑ k : Fin P.Lrx, Ω.ρ k s := by
              have hsub : ({c, c'} : Finset (Fin P.Lrx)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum_le : ∑ k ∈ ({c, c'} : Finset (Fin P.Lrx)), Ω.ρ k s ≤
                  ∑ k : Fin P.Lrx, Ω.ρ k s :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ (hc8 k s).nonneg)
              rwa [Finset.sum_pair hcne.symm] at hsum_le
            rw [hc9 s, h1] at hge
            linarith
      have hsum : ∑ c : Fin P.Lrx, Ω.ρ c s = 0 := Finset.sum_eq_zero fun c _ ↦ hall0 c
      rw [hc9 s, h1] at hsum
      norm_num at hsum
    rcases hex with ⟨c₀, hc0, hother⟩
    have hr : Ω.r s = P.rxCodebook c₀ := by
      rw [hc10 s, Finset.sum_eq_single c₀]
      · simp [hc0]
      · intro c _ hcne
        simp [hother c hcne]
      · intro hc
        exact False.elim (hc (Finset.mem_univ c₀))
    rw [hr, h1, hP.rxCodebook_norm c₀]
    norm_num

/-- Procedure 2 (`proc:procedure-2`): under $\mathrm{C}_2, \mathrm{C}_8, \mathrm{C}_9,
\mathrm{C}_{10}$ and parameter well-posedness ($\psi \neq 0$, $\sigma_{\mathrm{sen}}^2 > 0$,
unit-norm codewords, $\Lambda_{\mathrm{sinr}} \geq 0$,
$\bar{\upsilon}_{\mathrm{si}}, \epsilon \geq 0$),
the semi-infinite sensing constraint $\mathrm{C}_{11}$--$\mathrm{C}_{12}$ holds if and only if
there exist $z_s$ satisfying $\mathrm{E}_1$, $\mathrm{E}_2$, and $\mathrm{E}_3$. -/
theorem proc2_sensing_iff (P : SystemParams) (hP : P.IsWellPosed) (Ω : OriginalVars P)
    (hc2 : c2_binarySen P Ω) (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω)
    (hc10 : c10_rxBeam P Ω) :
    c12_sensingSinr P Ω ↔
      ∃ z : Fin P.S → ℝ,
        e1_zNonneg P ⟨Ω.κ, Ω.ζ, Ω.γ, Ω.χ, Ω.ρ, fun _ _ ↦ 0, fun _ _ _ ↦ 0, z⟩ ∧
        e2_signalLower P Ω z ∧ e3_worstCaseInterference P Ω z := by
  have hψ_pos : 0 < ‖P.reflectionCoeff‖ ^ 2 := by
    have h0 : 0 < ‖P.reflectionCoeff‖ := norm_pos_iff.mpr hP.reflectionCoeff_ne_zero
    positivity
  have hworst := proc2_worstCase_sq_max P hP
  have hG_norm : ∀ s : Fin P.S,
      ‖inner ℂ (Ω.r s) (P.sensingChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 =
        ‖P.reflectionCoeff‖ ^ 2 *
          ‖inner ℂ (Ω.r s)
            (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 := by
    intro s
    have hmv : (P.sensingChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) =
        P.reflectionCoeff • (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) := by
      ext m
      rw [SystemParams.sensingChannel_def]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmv, inner_smul_right, norm_mul, mul_pow]
  have hR_norm : ∀ υ : ℝ, ∀ s : Fin P.S,
      ‖inner ℂ (Ω.r s) ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 =
        υ ^ 2 *
          ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 := by
    intro υ s
    have hmv : ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2) =
        (υ : ℂ) • (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) := by
      ext m
      rw [SystemParams.residualSiChannel_def]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmv, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  constructor
  · intro hc12
    refine ⟨fun s ↦
      ‖inner ℂ (Ω.r s) (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2,
      fun s ↦ sq_nonneg _, fun s ↦ le_rfl, fun s ↦ ?_⟩
    rcases hc2 s with h0 | h1
    · have hr0 : Ω.r s = 0 := rxBeam_eq_zero_of_zeta_zero P Ω hc8 hc9 hc10 h0
      simp [hr0]
    · have hsinr := hc12 (P.estSiFactor + P.siErrorBound) hworst.1 s
      rw [sensingSinr_def, h1] at hsinr
      have hnr : ‖Ω.r s‖ ^ 2 = 1 := by
        rw [rxBeam_normSq_eq_zeta P hP Ω hc2 hc8 hc9 hc10 s, h1]
      have hden_pos :
          0 < ‖inner ℂ (Ω.r s)
            ((P.residualSiChannel (P.estSiFactor + P.siErrorBound)).mulVec
              (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 + P.noiseSen * ‖Ω.r s‖ ^ 2 := by
        have h1_nonneg : 0 ≤ ‖inner ℂ (Ω.r s)
            ((P.residualSiChannel (P.estSiFactor + P.siErrorBound)).mulVec
              (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 := sq_nonneg _
        have h2_pos : 0 < P.noiseSen * ‖Ω.r s‖ ^ 2 := by
          rw [hnr, mul_one]
          exact hP.noiseSen_pos
        linarith
      simp only [Complex.ofReal_one, mul_one] at hsinr
      rw [ge_iff_le, le_div_iff₀ hden_pos, hG_norm s, hR_norm (P.estSiFactor + P.siErrorBound) s]
        at hsinr
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hψ_pos]
      nlinarith [hsinr]
  · rintro ⟨z, _, hz2, hz3⟩ υ hυ s
    rcases hc2 s with h0 | h1
    · have hr0 : Ω.r s = 0 := rxBeam_eq_zero_of_zeta_zero P Ω hc8 hc9 hc10 h0
      simp [sensingSinr_def, h0, hr0]
    · have hnr : ‖Ω.r s‖ ^ 2 = 1 := by
        rw [rxBeam_normSq_eq_zeta P hP Ω hc2 hc8 hc9 hc10 s, h1]
      have hden_pos :
          0 < ‖inner ℂ (Ω.r s)
            ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 +
              P.noiseSen * ‖Ω.r s‖ ^ 2 := by
        have h1_nonneg : 0 ≤ ‖inner ℂ (Ω.r s)
            ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 :=
          sq_nonneg _
        have h2_pos : 0 < P.noiseSen * ‖Ω.r s‖ ^ 2 := by
          rw [hnr, mul_one]
          exact hP.noiseSen_pos
        linarith
      have hchain : (P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2) *
          (υ ^ 2 * ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 +
            P.noiseSen * ‖Ω.r s‖ ^ 2) ≤
          ‖inner ℂ (Ω.r s)
            (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 := by
        have hυ_sq : υ ^ 2 ≤ (P.estSiFactor + P.siErrorBound) ^ 2 := hworst.2 υ hυ
        have hQ_nonneg :
            0 ≤ ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 :=
          sq_nonneg _
        have hcoeff_nonneg : 0 ≤ P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2 :=
          div_nonneg hP.sinrThreshold_nonneg hψ_pos.le
        have hle_rhs :
            (P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2) *
              (υ ^ 2 *
                  ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 +
                P.noiseSen * ‖Ω.r s‖ ^ 2) ≤
            (P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2) *
              ((P.estSiFactor + P.siErrorBound) ^ 2 *
                  ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 +
                P.noiseSen * ‖Ω.r s‖ ^ 2) := by
          gcongr
        exact hle_rhs.trans ((hz3 s).trans (hz2 s))
      rw [sensingSinr_def, h1]
      simp only [Complex.ofReal_one, mul_one]
      rw [ge_iff_le, le_div_iff₀ hden_pos, hG_norm s, hR_norm υ s]
      have hmul := mul_le_mul_of_nonneg_left hchain hψ_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hψ_pos.ne'] at hmul
      linarith

/-- Procedure 4 (`proc:procedure-4`) matrix quadratic form expansion: under one-hot binary
selectors $\chi_{b,s}$ and $\rho_{c,s}$, and McCormick linearization $\mathrm{G}_2$--$\mathrm{G}_5$,
$|\mathbf{r}_s^{\mathrm{H}} \mathbf{M} \mathbf{t}_s|^2 =
\sum_b \sum_c |\mathbf{c}_c^{\mathrm{H}} \mathbf{M} \mathbf{b}_b \pi_{b,c,s}|^2$. -/
lemma proc4_bilinear_normSq_eq (P : SystemParams) (Ω : OriginalVars P)
    (π : Fin P.Ltx → Fin P.Lrx → Fin P.S → ℝ)
    (M : Matrix (Fin P.Nrx) (Fin P.Ntx) ℂ)
    (hc1 : c1_binaryCom P Ω) (hc2 : c2_binarySen P Ω) (hc3 : c3_activeOr P Ω)
    (hc5 : c5_binaryTx P Ω) (hc6 : c6_oneHotTx P Ω) (hc7 : c7_txBeam P Ω)
    (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω) (hc10 : c10_rxBeam P Ω)
    (hg2 : ∀ b c s, π b c s ≤ Ω.χ b s) (hg3 : ∀ b c s, π b c s ≤ Ω.ρ c s)
    (hg4 : ∀ b c s, π b c s ≥ Ω.χ b s + Ω.ρ c s - 1) (hg5 : ∀ b c s, π b c s ≥ 0)
    (s : Fin P.S) :
    ‖inner ℂ (Ω.r s) (M.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 =
      ∑ b : Fin P.Ltx, ∑ c : Fin P.Lrx,
        ‖inner ℂ (P.rxCodebook c) (M.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) *
          (π b c s : ℂ)‖ ^ 2 := by
  have hπ_eq : ∀ b c, π b c s = Ω.χ b s * Ω.ρ c s := by
    intro b c
    exact (mccormickBinary_iff_mul (hc5 b s) (hc8 c s)).mp
      ⟨hg2 b c s, hg3 b c s, hg4 b c s, hg5 b c s⟩
  have hγ_bin : IsBinary (Ω.γ s) := by
    rw [hc3 s]
    exact (hc1 s).binaryOr (hc2 s)
  have hinner_expand :
      inner ℂ (Ω.r s) (M.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) =
        ∑ p : Fin P.Ltx × Fin P.Lrx,
          inner ℂ (P.rxCodebook p.2) (M.mulVec (P.txCodebook p.1).ofLp |> WithLp.toLp 2) *
            ((Ω.χ p.1 s * Ω.ρ p.2 s : ℝ) : ℂ) := by
    have hmul_sum :
        (M.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) =
          ∑ b : Fin P.Ltx, (Ω.χ b s : ℂ) • (M.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) := by
      rw [hc7 s]
      ext m
      simp only [Complex.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, Complex.real_smul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc10 s, hmul_sum, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Complex.ofReal_mul]
    ring
  have hprod_bin : ∀ p : Fin P.Ltx × Fin P.Lrx, IsBinary (Ω.χ p.1 s * Ω.ρ p.2 s) := by
    rintro ⟨b, c⟩
    rcases hc5 b s with hx | hx <;> rcases hc8 c s with hr | hr <;> simp [hx, hr]
  have hprod_sum : IsBinary (∑ p : Fin P.Ltx × Fin P.Lrx, Ω.χ p.1 s * Ω.ρ p.2 s) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hc6 s, hc9 s]
    rcases hγ_bin with hg | hg <;> rcases hc2 s with hz | hz <;> simp [hg, hz]
  rw [hinner_expand, proc1_normSq_sum_eq hprod_bin hprod_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hπ_eq b c]

/-- Norm squared of $\mathbf{r}_s$ in Procedure 4 (`G_aux,7` to `G_6`):
$\|\mathbf{r}_s\|_2^2 = \sum_{c \in \mathcal{L}_{\mathrm{rx}}} \|\mathbf{c}_c\|_2^2 \rho_{c,s}$. -/
lemma proc4_rxNormSq_eq (P : SystemParams) (Ω : OriginalVars P)
    (hc2 : c2_binarySen P Ω) (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω)
    (hc10 : c10_rxBeam P Ω) (s : Fin P.S) :
    ‖Ω.r s‖ ^ 2 = ∑ c : Fin P.Lrx, ‖P.rxCodebook c‖ ^ 2 * Ω.ρ c s := by
  have hinner_self : ‖Ω.r s‖ ^ 2 = (inner ℂ (Ω.r s) (Ω.r s)).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [hinner_self, hc10 s, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hprod_zero : ∀ c c' : Fin P.Lrx, c ≠ c' → Ω.ρ c s * Ω.ρ c' s = 0 := by
    intro c c' hne
    rcases hc8 c s with hc0 | hc1
    · simp [hc0]
    · rcases hc8 c' s with hc'0 | hc'1
      · simp [hc'0]
      · have hle : Ω.ρ c s + Ω.ρ c' s ≤ ∑ k : Fin P.Lrx, Ω.ρ k s := by
          have hsub : ({c, c'} : Finset (Fin P.Lrx)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le : ∑ k ∈ ({c, c'} : Finset (Fin P.Lrx)), Ω.ρ k s ≤
              ∑ k : Fin P.Lrx, Ω.ρ k s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ (hc8 k s).nonneg)
          rwa [Finset.sum_pair hne] at hsum_le
        rw [hc9 s] at hle
        linarith [(hc2 s).le_one]
  have hdiag : ∀ c : Fin P.Lrx,
      (∑ c' : Fin P.Lrx, (Ω.ρ c s : ℂ) * ((Ω.ρ c' s : ℂ) *
        inner ℂ (P.rxCodebook c) (P.rxCodebook c'))) =
      ((Ω.ρ c s : ℂ) * ((Ω.ρ c s : ℂ) * inner ℂ (P.rxCodebook c) (P.rxCodebook c))) := by
    intro c
    rw [Finset.sum_eq_single c]
    · intro c' _ hne
      have hp : Ω.ρ c s * Ω.ρ c' s = 0 := hprod_zero c c' hne.symm
      have hpc : (Ω.ρ c s : ℂ) * (Ω.ρ c' s : ℂ) = 0 := by
        exact_mod_cast hp
      calc
        (Ω.ρ c s : ℂ) * ((Ω.ρ c' s : ℂ) * inner ℂ (P.rxCodebook c) (P.rxCodebook c')) =
            ((Ω.ρ c s : ℂ) * (Ω.ρ c' s : ℂ)) * inner ℂ (P.rxCodebook c) (P.rxCodebook c') := by
          ring
        _ = 0 := by rw [hpc, zero_mul]
    · intro hc
      exact False.elim (hc (Finset.mem_univ c))
  simp_rw [hdiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsq : Ω.ρ c s * Ω.ρ c s = Ω.ρ c s := (hc8 c s).mul_self
  have hin : inner ℂ (P.rxCodebook c) (P.rxCodebook c) = ((‖P.rxCodebook c‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [hin]
  have hre : ((Ω.ρ c s : ℂ) * ((Ω.ρ c s : ℂ) * ((‖P.rxCodebook c‖ ^ 2 : ℝ) : ℂ))).re =
      Ω.ρ c s * (Ω.ρ c s * ‖P.rxCodebook c‖ ^ 2) := by
    norm_cast
  rw [hre, ← mul_assoc, hsq, mul_comm]

/-- Procedure 4 (`proc:procedure-4`): under $\mathrm{C}_1$--$\mathrm{C}_{10}$ and McCormick
linearization $\mathrm{G}_2$--$\mathrm{G}_5$, constraints $\mathrm{E}_2$ and $\mathrm{E}_3$ are
equivalent to $\mathrm{G}_1$ and $\mathrm{G}_6$. -/
theorem proc4_sensing_iff (P : SystemParams) (Ω : OriginalVars P) (Ω' : ReformulatedVars P)
    (hχ : ∀ b s, Ω'.χ b s = Ω.χ b s) (hρ : ∀ c s, Ω'.ρ c s = Ω.ρ c s)
    (hc1 : c1_binaryCom P Ω) (hc2 : c2_binarySen P Ω) (hc3 : c3_activeOr P Ω)
    (hc5 : c5_binaryTx P Ω) (hc6 : c6_oneHotTx P Ω) (hc7 : c7_txBeam P Ω)
    (hc8 : c8_binaryRx P Ω) (hc9 : c9_oneHotRx P Ω) (hc10 : c10_rxBeam P Ω)
    (hg2 : g2_piLeChi P Ω') (hg3 : g3_piLeRho P Ω')
    (hg4 : g4_piGeSum P Ω') (hg5 : g5_piNonneg P Ω') :
    (e2_signalLower P Ω Ω'.z ∧ e3_worstCaseInterference P Ω Ω'.z) ↔
      (g1_signalMatrix P Ω' ∧ g6_worstCaseMatrix P Ω') := by
  have hg2' : ∀ b c s, Ω'.π b c s ≤ Ω.χ b s := fun b c s ↦ by rw [← hχ b s]; exact hg2 b c s
  have hg3' : ∀ b c s, Ω'.π b c s ≤ Ω.ρ c s := fun b c s ↦ by rw [← hρ c s]; exact hg3 b c s
  have hg4' : ∀ b c s, Ω'.π b c s ≥ Ω.χ b s + Ω.ρ c s - 1 :=
    fun b c s ↦ by rw [← hχ b s, ← hρ c s]; exact hg4 b c s
  have hA : ∀ s, ‖inner ℂ (Ω.r s)
      (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 =
      ∑ b : Fin P.Ltx, ∑ c : Fin P.Lrx,
        ‖inner ℂ (P.rxCodebook c)
          (P.sensingSteeringMatrix.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) *
          (Ω'.π b c s : ℂ)‖ ^ 2 :=
    fun s ↦ proc4_bilinear_normSq_eq P Ω Ω'.π P.sensingSteeringMatrix hc1 hc2 hc3 hc5 hc6 hc7
      hc8 hc9 hc10 hg2' hg3' hg4' hg5 s
  have hQ : ∀ s, ‖inner ℂ (Ω.r s)
      (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 =
      ∑ b : Fin P.Ltx, ∑ c : Fin P.Lrx,
        ‖inner ℂ (P.rxCodebook c)
          (P.siChannel.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) *
          (Ω'.π b c s : ℂ)‖ ^ 2 :=
    fun s ↦ proc4_bilinear_normSq_eq P Ω Ω'.π P.siChannel hc1 hc2 hc3 hc5 hc6 hc7
      hc8 hc9 hc10 hg2' hg3' hg4' hg5 s
  have hR : ∀ s, ‖Ω.r s‖ ^ 2 = ∑ c : Fin P.Lrx, ‖P.rxCodebook c‖ ^ 2 * Ω'.ρ c s := by
    intro s
    rw [proc4_rxNormSq_eq P Ω hc2 hc8 hc9 hc10 s]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [hρ c s]
  constructor
  · rintro ⟨he2, he3⟩
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [← hA s]; exact he2 s
    · rw [← hQ s, ← hR s]; exact he3 s
  · rintro ⟨hg1, hg6⟩
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [hA s]; exact hg1 s
    · rw [hQ s, hR s]; exact hg6 s

/-- Forward soundness of `origToReform`: every $\boldsymbol{\Omega} \in \mathcal{X}$ maps to
$\boldsymbol{\Omega}' \in \mathcal{X}'$ with $f'(\boldsymbol{\Omega}') = f(\boldsymbol{\Omega})$. -/
theorem origToReform_feasible_and_obj (P : SystemParams) (hP : P.IsWellPosed)
    (Ω : OriginalVars P) (hΩ : IsOrigFeasible P Ω) :
    IsReformFeasible P (origToReform P Ω) ∧
      reformThroughputObj P (origToReform P Ω) = throughputObj P Ω := by
  rcases hΩ with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13⟩
  let Ω' := origToReform P Ω
  have hsk : Ω'.toOrigSkeleton P = Ω := by
    ext s
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrFun (congrArg WithLp.ofLp (hc7 s).symm) _
    · exact congrFun (congrArg WithLp.ofLp (hc10 s).symm) _
  have hd : d1_deltaLeChi P Ω' ∧ d2_deltaLeKappa P Ω' ∧
      d3_deltaGeSum P Ω' ∧ d4_deltaNonneg P Ω' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b s <;>
      exact (mccormickBinary_iff_mul (hc5 b s) (hc1 s)).mpr rfl |>
        fun h ↦ by first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  have hf : f1_gammaLeSum P Ω' ∧ f2_gammaGeKappa P Ω' ∧
      f3_gammaGeZeta P Ω' ∧ f4_gammaLeOne P Ω' := by
    have hfor : ∀ s, Ω'.γ s ≤ Ω'.κ s + Ω'.ζ s ∧ Ω'.γ s ≥ Ω'.κ s ∧
        Ω'.γ s ≥ Ω'.ζ s ∧ Ω'.γ s ≤ 1 := fun s ↦
      (proc3_activeOr_iff (hc1 s) (hc2 s)).mp (hc3 s)
    exact ⟨fun s ↦ (hfor s).1, fun s ↦ (hfor s).2.1,
      fun s ↦ (hfor s).2.2.1, fun s ↦ (hfor s).2.2.2⟩
  have hg_mc : g2_piLeChi P Ω' ∧ g3_piLeRho P Ω' ∧ g4_piGeSum P Ω' ∧ g5_piNonneg P Ω' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b c s <;>
      exact (mccormickBinary_iff_mul (hc5 b s) (hc8 c s)).mpr rfl |>
        fun h ↦ by first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  have he23 : e2_signalLower P Ω Ω'.z ∧ e3_worstCaseInterference P Ω Ω'.z := by
    refine ⟨fun s ↦ le_rfl, ?_⟩
    obtain ⟨z, _, hz2, hz3⟩ := (proc2_sensing_iff P hP Ω hc2 hc8 hc9 hc10).mp hc12
    intro s
    exact (hz3 s).trans (hz2 s)
  have hg16 := (proc4_sensing_iff P Ω Ω' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hc1 hc2 hc3 hc5 hc6 hc7 hc8 hc9 hc10 hg_mc.1 hg_mc.2.1 hg_mc.2.2.1 hg_mc.2.2.2).mp he23
  have he1 : e1_zNonneg P Ω' := fun s ↦ sq_nonneg _
  have hobj : throughputObj P Ω = reformThroughputObj P Ω' :=
    proc1_objective_eq P hP Ω Ω' (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hc1 hc2 hc3 hc5 hc6 hc7 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  refine ⟨?_, hobj.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
    he1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hg16.1, hg_mc.1, hg_mc.2.1, hg_mc.2.2.1,
    hg_mc.2.2.2, hg16.2⟩
  · intro s; rw [hsk]; exact hc1 s
  · intro s; rw [hsk]; exact hc2 s
  · rw [hsk]; exact hc4
  · intro b s; rw [hsk]; exact hc5 b s
  · intro s; rw [hsk]; exact hc6 s
  · intro c s; rw [hsk]; exact hc8 c s
  · intro s; rw [hsk]; exact hc9 s
  · rw [hsk]; exact hc13

/-- Backward soundness of `reformToOrig`: every $\boldsymbol{\Omega}' \in \mathcal{X}'$ maps to
$\boldsymbol{\Omega} \in \mathcal{X}$ with $f(\boldsymbol{\Omega}) = f'(\boldsymbol{\Omega}')$. -/
theorem reformToOrig_feasible_and_obj (P : SystemParams) (hP : P.IsWellPosed)
    (Ω' : ReformulatedVars P) (hΩ' : IsReformFeasible P Ω') :
    IsOrigFeasible P (reformToOrig P Ω') ∧
      throughputObj P (reformToOrig P Ω') = reformThroughputObj P Ω' := by
  rcases hΩ' with ⟨hc1, hc2, hc4, hc5, hc6, hc8, hc9, hc13,
    hd1, hd2, hd3, hd4, he1, hf1, hf2, hf3, hf4, hg1, hg2, hg3, hg4, hg5, hg6⟩
  let Ω := reformToOrig P Ω'
  have hc3 : c3_activeOr P Ω := fun s ↦
    (proc3_activeOr_iff (hc1 s) (hc2 s)).mpr ⟨hf1 s, hf2 s, hf3 s, hf4 s⟩
  have hc7 : c7_txBeam P Ω := fun _ ↦ rfl
  have hc10 : c10_rxBeam P Ω := fun _ ↦ rfl
  have he23 := (proc4_sensing_iff P Ω Ω' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hc1 hc2 hc3 hc5 hc6 hc7 hc8 hc9 hc10 hg2 hg3 hg4 hg5).mpr ⟨hg1, hg6⟩
  have hc12 : c12_sensingSinr P Ω :=
    (proc2_sensing_iff P hP Ω hc2 hc8 hc9 hc10).mpr ⟨Ω'.z, he1, he23.1, he23.2⟩
  have hobj : throughputObj P Ω = reformThroughputObj P Ω' :=
    proc1_objective_eq P hP Ω Ω' (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hc1 hc2 hc3 hc5 hc6 hc7 hd1 hd2 hd3 hd4
  exact ⟨⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13⟩, hobj⟩

/-- Exact global equivalence of $\mathcal{P}(\boldsymbol{\Omega})$ and
$\mathcal{P}'(\boldsymbol{\Omega}')$ (Section III, `sec:proposed-approach`):
the sets of achievable objective values
$\{f(\boldsymbol{\Omega}) \mid \boldsymbol{\Omega} \in \mathcal{X}\}$
and $\{f'(\boldsymbol{\Omega}') \mid \boldsymbol{\Omega}' \in \mathcal{X}'\}$ are identical,
so every globally optimal value or solution of $\mathcal{P}'$ corresponds exactly to one of
$\mathcal{P}$ and vice versa. -/
theorem problem_equiv (P : SystemParams) (hP : P.IsWellPosed) :
    {v : ℝ | ∃ Ω : OriginalVars P, IsOrigFeasible P Ω ∧ throughputObj P Ω = v} =
      {v : ℝ |
        ∃ Ω' : ReformulatedVars P, IsReformFeasible P Ω' ∧ reformThroughputObj P Ω' = v} := by
  ext v
  constructor
  · rintro ⟨Ω, hΩ, rfl⟩
    obtain ⟨hΩ', hobj⟩ := origToReform_feasible_and_obj P hP Ω hΩ
    exact ⟨origToReform P Ω, hΩ', hobj⟩
  · rintro ⟨Ω', hΩ', rfl⟩
    obtain ⟨hΩ, hobj⟩ := reformToOrig_feasible_and_obj P hP Ω' hΩ'
    exact ⟨reformToOrig P Ω', hΩ, hobj⟩

end Papers.arxiv_2510_15810
