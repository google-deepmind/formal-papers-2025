module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.ChannelDuality
public import Papers.arxiv_2507_03481.PartitionMaster

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.KiselmanLegendre
import PaperLib.Data.EReal.Lattice

/-!
# Strong Primal–Dual Equality and Threshold Two-Class Reduction (`arXiv:2507.03481v3`)

Fenchel–Moreau strong duality and cardinality-threshold partitioning infrastructure for Moeini
and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections III–IV and VI):

* General Fenchel–Moreau strong duality theorem `iInf_sourceExponent_add_biconjugate_eq` equating
  `⨅ R, (t * e(R/t, P_V) + ⨆ ρ ≥ 1, (g ρ - ρ * R))` and
  `⨆ λ ≥ 1, (concaveHullIciOne g λ - t * E_s(λ, P_V))`, yielding
  `primalPartitionExp_eq_dualPartitionExp` and `csiszarSecondExp_eq_dual`.
* Subexponential polynomial growth bounds (`tendsto_log_add_one_div`,
  `tendsto_log_pow_add_one_div`, `tendsto_log_card_empTypes_div`) and type quantization sequences
  (`exPrime_le_mul_of_support_subset_tendsto`, `exists_empTypes_seq_approx`).
* Two-class cardinality threshold partition `thresholdPartition` and the core achievability engine
  `two_class_threshold_step`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Strong Primal–Dual Equality via Fenchel–Moreau Duality -/

section StrongDuality

private lemma ereal_iSup_add_coe_nonempty {ι : Sort*} (φ : ι → ℝ) (c : ℝ) :
    (⨆ i : ι, (φ i : EReal)) + (c : EReal) = ⨆ i : ι, ((φ i + c : ℝ) : EReal) := by
  simpa only [EReal.coe_add] using EReal.iSup_add_coe (fun i : ι ↦ (φ i : EReal)) c

private lemma ereal_iInf_add_coe_eq {ι : Sort*} (f : ι → EReal) (c : ℝ) :
    (⨅ i : ι, f i) + (c : EReal) = ⨅ i : ι, (f i + (c : EReal)) :=
  EReal.iInf_add_coe f c

private lemma ereal_coe_mul_iSup_nonneg {ι : Sort*} {t : ℝ} (ht : 0 < t)
    (φ : ι → ℝ) (h0 : ∃ i₀ : ι, 0 ≤ φ i₀) :
    (t : EReal) * (⨆ i : ι, (φ i : EReal)) = ⨆ i : ι, ((t * φ i : ℝ) : EReal) := by
  obtain ⟨i₀, _⟩ := h0
  refine le_antisymm ?_ (iSup_le fun i ↦ by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun j ↦ (φ j : EReal)) i)
      (EReal.coe_nonneg.2 ht.le))
  set S : EReal := ⨆ i : ι, ((t * φ i : ℝ) : EReal)
  have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (t * φ i₀))
    (le_iSup (fun j ↦ ((t * φ j : ℝ) : EReal)) i₀)).ne'
  induction hS_eq : S with
  | bot => exact False.elim (hS_bot hS_eq)
  | top => exact le_top
  | coe M =>
    have hle_div : ∀ i : ι, (φ i : EReal) ≤ ((M / t : ℝ) : EReal) := fun i ↦ by
      rw [EReal.coe_le_coe_iff]
      have h1 := EReal.coe_le_coe_iff.1
        ((le_iSup (fun j ↦ ((t * φ j : ℝ) : EReal)) i).trans_eq hS_eq)
      rw [le_div_iff₀' ht]
      exact h1
    refine (mul_le_mul_of_nonneg_left (iSup_le hle_div) (EReal.coe_nonneg.2 ht.le)).trans_eq ?_
    rw [← EReal.coe_mul, mul_div_cancel₀ _ ht.ne']

private lemma sourceExponent_eq_zero_of_nonpos {V : Type*} [Fintype V] (P_V : PMF V)
    {u : ℝ} (hu : u ≤ 0) : sourceExponent u P_V = 0 := by
  refine le_antisymm ?_ (sourceExponent_nonneg u P_V)
  rw [sourceExponent_def]
  exact (iInf_le (fun Q : {Q : PMF V // u ≤ pmfShannonEntropyReal Q} ↦ klDivPMF Q.1 P_V)
    ⟨P_V, hu.trans (pmfShannonEntropyReal_nonneg P_V)⟩).trans_eq (klDivPMF_self P_V)

private lemma sourceExponent_mul_pos_eq {V : Type*} [Fintype V] (P_V : PMF V)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (t : EReal) * sourceExponent (u / t) P_V =
      ⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((ρ.1 * u - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) := by
  rw [sourceExponent_eq_dual (u / t) P_V]
  have heq : (⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((ρ.1 * u - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) =
      ⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((t * (ρ.1 * (u / t) - sourceExpGallager ρ.1 P_V) : ℝ) : EReal) :=
    iSup_congr fun ρ ↦ by congr 1; field_simp
  rw [heq]
  exact ereal_coe_mul_iSup_nonneg ht _ ⟨⟨0, le_rfl⟩, by simp⟩

private lemma sourceExponent_at_tilted_le {V : Type*} [Fintype V] (P_V : PMF V)
    {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) :
    let u := t * pmfShannonEntropyReal (tiltedSourcePMF l P_V)
    (t : EReal) * sourceExponent (u / t) P_V ≤
      ((l * u - t * sourceExpGallager l P_V : ℝ) : EReal) := by
  intro u
  set Ql := tiltedSourcePMF l P_V
  have hQl_supp : Ql.support = P_V.support :=
    (tilted_source_klDiv_identity hl P_V P_V Subset.rfl).1
  obtain ⟨_, hid⟩ := tilted_source_klDiv_identity hl P_V Ql hQl_supp.subset
  rw [discreteKLDiv_self, mul_zero] at hid
  have hsrc : sourceExponent (pmfShannonEntropyReal Ql) P_V ≤ klDivPMF Ql P_V :=
    iInf_le (fun Q : {Q : PMF V // pmfShannonEntropyReal Ql ≤ pmfShannonEntropyReal Q} ↦
      klDivPMF Q.1 P_V) ⟨Ql, le_rfl⟩
  rw [klDivPMF_of_support_subset hQl_supp.subset] at hsrc
  have hut : u / t = pmfShannonEntropyReal Ql := by dsimp [u, Ql]; field_simp
  rw [hut]
  refine (mul_le_mul_of_nonneg_left hsrc (EReal.coe_nonneg.2 ht.le)).trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  have hkl_eq : discreteKLDiv (fun v ↦ (Ql v).toReal) (fun v ↦ (P_V v).toReal) =
      l * pmfShannonEntropyReal Ql - sourceExpGallager l P_V := by
    dsimp [Ql] at hid ⊢
    linarith
  rw [hkl_eq]
  dsimp [u]
  ring

private lemma ereal_coe_le_of_forall_pos_add {x : EReal} {b : ℝ} (hx_bot : x ≠ ⊥)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((b + ε : ℝ) : EReal)) : x ≤ (b : EReal) := by
  induction x with
  | bot => exact False.elim (hx_bot rfl)
  | top => exact False.elim ((EReal.coe_lt_top (b + 1)).not_ge (h 1 zero_lt_one))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (h ε hε)

private lemma concaveHullIciOne_iInf_dual_step {g : ℝ → ℝ}
    (hg_lip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|)
    {l : ℝ} (hl : 1 ≤ l) :
    (⨅ R : ℝ, ((⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal)) +
      ((l * R : ℝ) : EReal))) = concaveHullIciOne g l := by
  have heq : (fun R : ℝ ↦ (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal)) +
      ((l * R : ℝ) : EReal)) =
      fun R : ℝ ↦ ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + (l - ρ.1) * R : ℝ) : EReal) := by
    ext R
    rw [ereal_iSup_add_coe_nonempty]
    exact iSup_congr fun ρ ↦ by congr 1; ring
  rw [heq]
  exact (concaveHullIciOne_eq_biconjugate g hg_lip hl).symm

/-- General Fenchel–Moreau strong duality connecting the primal rate-domain infimum over `R`
with the dual concave-hull supremum over `λ ≥ 1` for any function `g : ℝ → ℝ` that is
Lipschitz on `[1, ∞)`. -/
theorem iInf_sourceExponent_add_biconjugate_eq
    {V : Type*} [Fintype V] (P_V : PMF V) {t : ℝ} (ht : 0 < t)
    (g : ℝ → ℝ) (hg_lip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) :
    (⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal))) =
    ⨆ l : {l : ℝ // 1 ≤ l},
      (concaveHullIciOne g l.1 - ((t * sourceExpGallager l.1 P_V : ℝ) : EReal)) := by
  let f_ch : ℝ → EReal := fun R ↦ ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal)
  let h₁ : ℝ → EReal := fun u ↦ (t : EReal) * sourceExponent (u / t) P_V
  let Φ : ℝ → ℝ → EReal := fun z R ↦ h₁ (R + z) + f_ch R
  let p : ℝ → EReal := fun z ↦ ⨅ R : ℝ, Φ z R
  have hf_ch_ge : ∀ R : ℝ, ((g 1 - R : ℝ) : EReal) ≤ f_ch R := fun R ↦ by
    dsimp [f_ch]
    simpa [EReal.coe_sub] using
      le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((g ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩
  have hf_ch_ne_bot : ∀ R : ℝ, f_ch R ≠ ⊥ := fun R ↦
    (lt_of_lt_of_le (EReal.bot_lt_coe (g 1 - R)) (hf_ch_ge R)).ne'
  have hf_ch_anti : Antitone f_ch := fun R₁ R₂ hR ↦ iSup_mono fun ρ ↦
    EReal.coe_le_coe_iff.2 (by nlinarith [ρ.2])
  have hh₁_nonneg : ∀ u : ℝ, 0 ≤ h₁ u := fun u ↦
    mul_nonneg (EReal.coe_nonneg.2 ht.le) (sourceExponent_nonneg (u / t) P_V)
  have hh₁_ne_bot : ∀ u : ℝ, h₁ u ≠ ⊥ := fun u ↦
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hh₁_nonneg u)).ne'
  let S_max : ℝ := t * Real.log (P_V.support.ncard : ℝ)
  have hp_ge : ∀ z : ℝ, ((g 1 + z - S_max : ℝ) : EReal) ≤ p z := fun z ↦ by
    refine le_iInf fun R ↦ ?_
    by_cases hgt : S_max < R + z
    · have htop_src : sourceExponent ((R + z) / t) P_V = ⊤ :=
        (sourceExponent_eq_top_iff _ P_V).2 ((lt_div_iff₀' ht).2 hgt)
      have htop_h₁ : h₁ (R + z) = ⊤ := by dsimp [h₁]; rw [htop_src, EReal.coe_mul_top_of_pos ht]
      dsimp [Φ]; rw [htop_h₁, EReal.top_add_of_ne_bot (hf_ch_ne_bot R)]; exact le_top
    · push Not at hgt
      have hle_f : ((g 1 + z - S_max : ℝ) : EReal) ≤ f_ch R :=
        (EReal.coe_le_coe_iff.2 (by linarith)).trans (hf_ch_ge R)
      exact (add_le_add (hh₁_nonneg (R + z)) hle_f).trans_eq' (by simp)
  have hp_bot : ∀ z : ℝ, p z ≠ ⊥ := fun z ↦
    (lt_of_lt_of_le (EReal.bot_lt_coe (g 1 + z - S_max)) (hp_ge z)).ne'
  refine le_antisymm ?_ ?_
  · have hh₁_conv : Convex ℝ {q : ℝ × ℝ | h₁ q.1 ≤ (q.2 : EReal)} := by
      have hsub : {q : ℝ × ℝ | h₁ q.1 ≤ (q.2 : EReal)} =
          ⋂ ρ : {ρ : ℝ // 0 ≤ ρ},
            {q : ℝ × ℝ | ρ.1 * q.1 - t * sourceExpGallager ρ.1 P_V ≤ q.2} := by
        ext ⟨u, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, h₁, sourceExponent_mul_pos_eq P_V ht u,
          iSup_le_iff, EReal.coe_le_coe_iff]
      rw [hsub]
      refine convex_iInter fun ρ ↦ ?_
      rintro ⟨u₁, y₁⟩ h1 ⟨u₂, y₂⟩ h2 a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at h1 h2 ⊢
      have h1' := mul_le_mul_of_nonneg_left h1 ha
      have h2' := mul_le_mul_of_nonneg_left h2 hb
      have hE : (a + b) * (t * sourceExpGallager ρ.1 P_V) = t * sourceExpGallager ρ.1 P_V := by
        rw [hab, one_mul]
      linarith
    have hf_ch_conv : Convex ℝ {q : ℝ × ℝ | f_ch q.1 ≤ (q.2 : EReal)} := by
      have hsub : {q : ℝ × ℝ | f_ch q.1 ≤ (q.2 : EReal)} =
          ⋂ ρ : {ρ : ℝ // 1 ≤ ρ}, {q : ℝ × ℝ | g ρ.1 - ρ.1 * q.1 ≤ q.2} := by
        ext ⟨R, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, f_ch, iSup_le_iff, EReal.coe_le_coe_iff]
      rw [hsub]
      refine convex_iInter fun ρ ↦ ?_
      rintro ⟨R₁, y₁⟩ h1 ⟨R₂, y₂⟩ h2 a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at h1 h2 ⊢
      have h1' := mul_le_mul_of_nonneg_left h1 ha
      have h2' := mul_le_mul_of_nonneg_left h2 hb
      have hE : (a + b) * g ρ.1 = g ρ.1 := by rw [hab, one_mul]
      linarith
    have hp_conv : Convex ℝ {q : ℝ × ℝ | p q.1 ≤ (q.2 : EReal)} := by
      rintro ⟨z₁, y₁⟩ h1 ⟨z₂, y₂⟩ h2 a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at h1 h2 ⊢
      refine ereal_coe_le_of_forall_pos_add (hp_bot (a * z₁ + b * z₂)) fun ε hε ↦ ?_
      have hget : ∀ z y : ℝ, p z ≤ (y : EReal) →
          ∃ R u v : ℝ, h₁ (R + z) = (u : EReal) ∧ f_ch R = (v : EReal) ∧ u + v ≤ y + ε := by
        intro z y hz
        have hlt : p z < ((y + ε : ℝ) : EReal) :=
          hz.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
        obtain ⟨R, hR⟩ := iInf_lt_iff.1 hlt
        have hΦ_top : Φ z R ≠ ⊤ := (lt_trans hR (EReal.coe_lt_top _)).ne
        have hh₁_top : h₁ (R + z) ≠ ⊤ := fun h ↦ by
          apply hΦ_top
          dsimp [Φ]; rw [h, EReal.top_add_of_ne_bot (hf_ch_ne_bot R)]
        have hf_top : f_ch R ≠ ⊤ := fun h ↦ by
          apply hΦ_top
          dsimp [Φ]; rw [h, add_comm, EReal.top_add_of_ne_bot (hh₁_ne_bot (R + z))]
        have hh₁_coe := EReal.coe_toReal hh₁_top (hh₁_ne_bot (R + z))
        have hf_coe := EReal.coe_toReal hf_top (hf_ch_ne_bot R)
        refine ⟨R, (h₁ (R + z)).toReal, (f_ch R).toReal, hh₁_coe.symm, hf_coe.symm, ?_⟩
        rw [← EReal.coe_le_coe_iff, EReal.coe_add, hh₁_coe, hf_coe]
        exact hR.le
      obtain ⟨R₁, u₁, v₁, hu₁, hv₁, huv₁⟩ := hget z₁ y₁ h1
      obtain ⟨R₂, u₂, v₂, hu₂, hv₂, huv₂⟩ := hget z₂ y₂ h2
      have h1_conv := hh₁_conv (show (R₁ + z₁, u₁) ∈ _ by simp [hu₁])
        (show (R₂ + z₂, u₂) ∈ _ by simp [hu₂]) ha hb hab
      have h2_conv := hf_ch_conv (show (R₁, v₁) ∈ _ by simp [hv₁])
        (show (R₂, v₂) ∈ _ by simp [hv₂]) ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at h1_conv h2_conv
      have hlin : a * R₁ + b * R₂ + (a * z₁ + b * z₂) = a * (R₁ + z₁) + b * (R₂ + z₂) := by ring
      rw [← hlin] at h1_conv
      refine (iInf_le (Φ (a * z₁ + b * z₂)) (a * R₁ + b * R₂)).trans ?_
      refine (add_le_add h1_conv h2_conv).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith
    have hp_lsc : LowerSemicontinuous p := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      induction y with
      | bot =>
        have heq : p ⁻¹' Set.Iic ⊥ = ∅ := by ext z; simp [hp_bot z]
        rw [heq]; exact isClosed_empty
      | top =>
        have heq : p ⁻¹' Set.Iic ⊤ = Set.univ := by ext z; simp
        rw [heq]; exact isClosed_univ
      | coe r =>
        rw [← isSeqClosed_iff_isClosed]
        intro z_seq z hz_seq hz_lim
        have hR_ex : ∀ k : ℕ, ∃ R : ℝ, R ∈ Set.Icc (-z_seq k) (S_max - z_seq k) ∧
            Φ (z_seq k) R ≤ ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
          intro k
          have hlt : p (z_seq k) < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
            (hz_seq k).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r (by positivity)))
          obtain ⟨R₀, hR₀⟩ := iInf_lt_iff.1 hlt
          let R : ℝ := max R₀ (-z_seq k)
          have hΦ_le : Φ (z_seq k) R ≤ Φ (z_seq k) R₀ := by
            rcases le_total R₀ (-z_seq k) with hle | hle
            · have hR_eq : R = -z_seq k := max_eq_right hle
              dsimp [Φ]; rw [hR_eq, add_comm (-z_seq k), add_neg_cancel]
              have h0a : sourceExponent ((R₀ + z_seq k) / t) P_V = 0 :=
                sourceExponent_eq_zero_of_nonpos P_V (div_nonpos_of_nonpos_of_nonneg (by linarith)
                  ht.le)
              have h0b : sourceExponent (0 / t) P_V = 0 :=
                sourceExponent_eq_zero_of_nonpos P_V (by simp)
              dsimp [h₁]; rw [h0a, h0b]
              exact add_le_add_right (hf_ch_anti hle) _
            · exact le_of_eq (by dsimp [R]; rw [max_eq_left hle])
          have hΦ_lt_top : Φ (z_seq k) R < ⊤ :=
            (hΦ_le.trans hR₀.le).trans_lt (EReal.coe_lt_top _)
          have hR_ub : R ≤ S_max - z_seq k := by
            by_contra hgt
            push Not at hgt
            have htop_src : sourceExponent ((R + z_seq k) / t) P_V = ⊤ :=
              (sourceExponent_eq_top_iff _ P_V).2 ((lt_div_iff₀' ht).2 (by linarith))
            have htop_Φ : Φ (z_seq k) R = ⊤ := by
              dsimp [Φ, h₁]; rw [htop_src, EReal.coe_mul_top_of_pos ht,
                EReal.top_add_of_ne_bot (hf_ch_ne_bot R)]
            rw [htop_Φ] at hΦ_lt_top
            exact lt_irrefl ⊤ hΦ_lt_top
          exact ⟨R, ⟨le_max_right _ _, hR_ub⟩, hΦ_le.trans hR₀.le⟩
        choose R_seq hR_mem hR_bound using hR_ex
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
          (hz_lim.eventually (Metric.ball_mem_nhds z zero_lt_one))
        let M : ℝ := max (|z| + 1) (∑ i ∈ Finset.range N₀, |z_seq i|)
        have hM : ∀ k : ℕ, |z_seq k| ≤ M := fun k ↦ by
          dsimp only [M]
          rcases le_or_gt N₀ k with hk | hk
          · have hdist : |z_seq k - z| < 1 := by simpa [Real.dist_eq] using hN₀ k hk
            have habs : |z_seq k| ≤ |z| + 1 := by
              linarith [abs_sub_abs_le_abs_sub (z_seq k) z]
            exact habs.trans (le_max_left _ _)
          · exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (z_seq i))
              (Finset.mem_range.2 hk)).trans (le_max_right _ _)
        have hR_comp : ∀ k : ℕ, R_seq k ∈ Set.Icc (-M) (S_max + M) := fun k ↦ by
          have hk_abs : |z_seq k| ≤ M := hM k
          have h1 := (abs_le.1 hk_abs).1
          have h2 := (abs_le.1 hk_abs).2
          exact ⟨by linarith [(hR_mem k).1], by linarith [(hR_mem k).2]⟩
        obtain ⟨R_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hR_comp
        have hstep_ineq : ∀ (ρ₁ : {ρ : ℝ // 0 ≤ ρ}) (ρ₂ : {ρ : ℝ // 1 ≤ ρ}),
            (ρ₁.1 * (R_star + z) - t * sourceExpGallager ρ₁.1 P_V) +
              (g ρ₂.1 - ρ₂.1 * R_star) ≤ r := by
          intro ρ₁ ρ₂
          have hlim_lhs : Tendsto (fun k ↦
              (ρ₁.1 * (R_seq (φ k) + z_seq (φ k)) - t * sourceExpGallager ρ₁.1 P_V) +
                (g ρ₂.1 - ρ₂.1 * R_seq (φ k))) atTop
              (nhds ((ρ₁.1 * (R_star + z) - t * sourceExpGallager ρ₁.1 P_V) +
                (g ρ₂.1 - ρ₂.1 * R_star))) := by
            refine ((tendsto_const_nhds.mul (hφ_lim.add (hz_lim.comp hφ_mono.tendsto_atTop))).sub
              tendsto_const_nhds).add (tendsto_const_nhds.sub (tendsto_const_nhds.mul hφ_lim))
          have hlim_rhs : Tendsto (fun k ↦ r + 1 / ((φ k : ℝ) + 1)) atTop (nhds r) := by
            have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.add (h1.comp hφ_mono.tendsto_atTop)
          refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ ?_
          have ha : ((ρ₁.1 * (R_seq (φ k) + z_seq (φ k)) -
              t * sourceExpGallager ρ₁.1 P_V : ℝ) : EReal) ≤
              h₁ (R_seq (φ k) + z_seq (φ k)) := by
            dsimp [h₁]; rw [sourceExponent_mul_pos_eq P_V ht]
            exact le_iSup (fun ρ : {ρ : ℝ // 0 ≤ ρ} ↦
              ((ρ.1 * (R_seq (φ k) + z_seq (φ k)) -
                t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ρ₁
          have hb : ((g ρ₂.1 - ρ₂.1 * R_seq (φ k) : ℝ) : EReal) ≤ f_ch (R_seq (φ k)) :=
            le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((g ρ.1 - ρ.1 * R_seq (φ k) : ℝ) : EReal)) ρ₂
          exact EReal.coe_le_coe_iff.1 ((add_le_add ha hb).trans (hR_bound (φ k)))
        have hstep_h₁ : ∀ ρ₂ : {ρ : ℝ // 1 ≤ ρ},
            h₁ (R_star + z) + ((g ρ₂.1 - ρ₂.1 * R_star : ℝ) : EReal) ≤ (r : EReal) := by
          intro ρ₂
          dsimp [h₁]
          rw [sourceExponent_mul_pos_eq P_V ht]
          refine (ereal_iSup_add_coe_nonempty _ (g ρ₂.1 - ρ₂.1 * R_star)).trans_le ?_
          exact iSup_le fun ρ₁ ↦ EReal.coe_le_coe_iff.2 (hstep_ineq ρ₁ ρ₂)
        have hh₁_top : h₁ (R_star + z) ≠ ⊤ := fun htop ↦ by
          have h1 := hstep_h₁ ⟨1, le_rfl⟩
          rw [htop, EReal.top_add_coe] at h1
          exact (EReal.coe_lt_top r).not_ge h1
        obtain ⟨u_star, hu_star⟩ : ∃ u_star : ℝ, h₁ (R_star + z) = (u_star : EReal) :=
          ⟨(h₁ (R_star + z)).toReal,
            (EReal.coe_toReal hh₁_top (hh₁_ne_bot (R_star + z))).symm⟩
        have hΦ_le_r : Φ z R_star ≤ (r : EReal) := by
          dsimp [Φ, f_ch]
          rw [hu_star, add_comm]
          refine (ereal_iSup_add_coe_nonempty (fun ρ₂ : {ρ : ℝ // 1 ≤ ρ} ↦
            g ρ₂.1 - ρ₂.1 * R_star) u_star).trans_le (iSup_le fun ρ₂ ↦ ?_)
          have h := hstep_h₁ ρ₂
          rw [hu_star] at h
          refine le_trans (le_of_eq ?_) h
          rw [← EReal.coe_add, add_comm u_star]
        exact (iInf_le (Φ z) R_star).trans hΦ_le_r
    have hbic := Real.convexLegendre_biconjugate hp_conv hp_lsc hp_bot 0
    have hp0_eq : (⨆ l : ℝ, Real.convexLegendre p l) = p 0 := by
      simpa only [mul_zero, EReal.coe_zero, add_zero] using hbic
    have hp0_def : p 0 = ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
        ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal)) := by
      simp [p, Φ, h₁, f_ch]
    rw [← hp0_def, ← hp0_eq]
    refine iSup_le fun l ↦ ?_
    rcases lt_or_ge l 1 with hl_lt | hl_ge
    · obtain ⟨L, _, hL⟩ := hg_lip
      have hbot_l : Real.convexLegendre p l = ⊥ := by
        have hle_all : ∀ B : ℝ, Real.convexLegendre p l ≤ (B : EReal) := fun B ↦ by
          have h1l : 0 < 1 - l := sub_pos.2 hl_lt
          let R : ℝ := max L ((g 1 - B) / (1 - l) + 1)
          have hLR : L ≤ R := le_max_left _ _
          have hf_le : f_ch R ≤ ((g 1 - R : ℝ) : EReal) := by
            refine iSup_le fun ⟨ρ, hρ⟩ ↦ EReal.coe_le_coe_iff.2 ?_
            have hglip := (abs_le.1 (hL 1 le_rfl ρ hρ)).2
            rw [abs_of_nonneg (sub_nonneg.2 hρ)] at hglip
            nlinarith [sub_nonneg.2 hLR, sub_nonneg.2 hρ]
          have hp_negR : p (-R) ≤ ((g 1 - R : ℝ) : EReal) := by
            refine (iInf_le (Φ (-R)) R).trans ?_
            dsimp [Φ, h₁]
            rw [add_neg_cancel, zero_div, sourceExponent_eq_zero_of_nonpos P_V le_rfl, mul_zero,
              zero_add]
            exact hf_le
          have hleg_le : Real.convexLegendre p l ≤
              ((g 1 - R - l * (-R) : ℝ) : EReal) := by
            rw [Real.convexLegendre_def]
            refine (iInf_le (fun z : ℝ ↦ p z - ((l * z : ℝ) : EReal)) (-R)).trans ?_
            rw [EReal.coe_sub]
            exact EReal.sub_le_sub hp_negR le_rfl
          refine hleg_le.trans (EReal.coe_le_coe_iff.2 ?_)
          have hR_big : (g 1 - B) / (1 - l) ≤ R :=
            (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          have hmul := (div_le_iff₀ h1l).1 hR_big
          linarith
        induction hL_eq : Real.convexLegendre p l with
        | bot => rfl
        | top => exact False.elim ((EReal.coe_lt_top 0).not_ge (hL_eq ▸ hle_all 0))
        | coe v => exact False.elim ((EReal.coe_lt_coe_iff.2 (sub_one_lt v)).not_ge
            (hL_eq ▸ hle_all (v - 1)))
      rw [hbot_l]
      exact bot_le
    · have hleg_le : Real.convexLegendre p l ≤
          concaveHullIciOne g l - ((t * sourceExpGallager l P_V : ℝ) : EReal) := by
        rw [← concaveHullIciOne_iInf_dual_step hg_lip hl_ge, sub_eq_add_neg, ← EReal.coe_neg,
          ereal_iInf_add_coe_eq]
        refine le_iInf fun R ↦ ?_
        change Real.convexLegendre p l ≤
          f_ch R + ((l * R : ℝ) : EReal) + ((-(t * sourceExpGallager l P_V) : ℝ) : EReal)
        let u : ℝ := t * pmfShannonEntropyReal (tiltedSourcePMF l P_V)
        have hle_tilt : h₁ u ≤ ((l * u - t * sourceExpGallager l P_V : ℝ) : EReal) := by
          simpa only [h₁, u] using sourceExponent_at_tilted_le P_V ht (by linarith)
        have hsub_eq : R + (u - R) = u := by ring
        have hleg_pt : Real.convexLegendre p l ≤
            Φ (u - R) R - ((l * (u - R) : ℝ) : EReal) := by
          rw [Real.convexLegendre_def]
          exact (iInf_le (fun z : ℝ ↦ p z - ((l * z : ℝ) : EReal)) (u - R)).trans
            (EReal.sub_le_sub (iInf_le (Φ (u - R)) R) le_rfl)
        have hΦ_eq : Φ (u - R) R = h₁ u + f_ch R := by
          change h₁ (R + (u - R)) + f_ch R = h₁ u + f_ch R
          rw [hsub_eq]
        rw [hΦ_eq] at hleg_pt
        refine hleg_pt.trans ?_
        by_cases htop : f_ch R = ⊤
        · have hrhs_top :
              f_ch R + ((l * R : ℝ) : EReal) + ((-(t * sourceExpGallager l P_V) : ℝ) : EReal) =
                ⊤ := by
            rw [htop, EReal.top_add_coe, EReal.top_add_coe]
          exact le_top.trans_eq hrhs_top.symm
        · obtain ⟨v, hv⟩ : ∃ v : ℝ, f_ch R = (v : EReal) :=
            ⟨(f_ch R).toReal, (EReal.coe_toReal htop (hf_ch_ne_bot R)).symm⟩
          rw [hv]
          have h1 := EReal.sub_le_sub (add_le_add hle_tilt (le_rfl : (v : EReal) ≤ (v : EReal)))
            (le_rfl : ((l * (u - R) : ℝ) : EReal) ≤ ((l * (u - R) : ℝ) : EReal))
          refine h1.trans_eq ?_
          norm_cast
          ring
      exact hleg_le.trans (le_iSup (fun l' : {l' : ℝ // 1 ≤ l'} ↦
        (concaveHullIciOne g l'.1 - ((t * sourceExpGallager l'.1 P_V : ℝ) : EReal)))
        ⟨l, hl_ge⟩)
  · refine iSup_le fun ⟨l, hl⟩ ↦ le_iInf fun R ↦ ?_
    have h1 : concaveHullIciOne g l ≤ f_ch R + ((l * R : ℝ) : EReal) := by
      rw [← concaveHullIciOne_iInf_dual_step hg_lip hl]
      exact iInf_le (fun R' : ℝ ↦ f_ch R' + ((l * R' : ℝ) : EReal)) R
    have h2 : ((l * R - t * sourceExpGallager l P_V : ℝ) : EReal) ≤
        (t : EReal) * sourceExponent (R / t) P_V := by
      rw [sourceExponent_mul_pos_eq P_V ht R]
      exact le_iSup (fun ρ : {ρ : ℝ // 0 ≤ ρ} ↦
        ((ρ.1 * R - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ⟨l, by linarith⟩
    have h3 : concaveHullIciOne g l - ((t * sourceExpGallager l P_V : ℝ) : EReal) ≤
        f_ch R + ((l * R : ℝ) : EReal) - ((t * sourceExpGallager l P_V : ℝ) : EReal) :=
      EReal.sub_le_sub h1 le_rfl
    have h4 : f_ch R + ((l * R : ℝ) : EReal) - ((t * sourceExpGallager l P_V : ℝ) : EReal) =
        ((l * R - t * sourceExpGallager l P_V : ℝ) : EReal) + f_ch R := by
      induction hfc : f_ch R with
      | bot => exact False.elim (hf_ch_ne_bot R hfc)
      | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.coe_add_top]
      | coe v => norm_cast; ring
    rw [h4] at h3
    exact h3.trans (add_le_add h2 le_rfl)

/-- Strong primal–dual equality for class-based partitions (`m ≥ 1`):
`primalPartitionExp P_V W t Q = dualPartitionExp P_V W t Q`. -/
theorem primalPartitionExp_eq_dualPartitionExp
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (Q : Fin m → PMF X) :
    primalPartitionExp P_V W t Q = dualPartitionExp P_V W t Q := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.2 hpos)
  have hsup_eq : ∀ R : ℝ, (⨆ c : Fin m, exExPrime W (Q c) R) =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((exPrimeFamily W Q ρ.1 - ρ.1 * R : ℝ) : EReal) := fun R ↦ by
    simp_rw [exExPrime_eq_dual]
    rw [iSup_comm]
    refine iSup_congr fun ρ ↦ ?_
    have hm_ne : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
    refine le_antisymm ?_ ?_
    · refine iSup_le fun c ↦ EReal.coe_le_coe_iff.2 ?_
      linarith [exPrime_le_exPrimeFamily W Q ρ.1 c]
    · classical
      let s := (Finset.univ : Finset (Fin m)).image (fun c : Fin m ↦ exPrime W (Q c) ρ.1)
      have hs_ne : s.Nonempty := (Finset.univ_nonempty_iff.2 hm_ne).image _
      obtain ⟨c_star, _, hc_star⟩ := Finset.mem_image.1 (Finset.max'_mem s hs_ne)
      have hfam : exPrimeFamily W Q ρ.1 = exPrime W (Q c_star) ρ.1 := by
        rw [exPrimeFamily_def, dite_eq_left hm]
        exact hc_star.symm
      rw [hfam]
      exact le_iSup (fun c : Fin m ↦ ((exPrime W (Q c) ρ.1 - ρ.1 * R : ℝ) : EReal)) c_star
  rw [primalPartitionExp_def, dualPartitionExp_def]
  simp_rw [hsup_eq]
  rw [iInf_sourceExponent_add_biconjugate_eq P_V ht (exPrimeFamily W Q)
    ⟨Real.log (Fintype.card X : ℝ), hlog_nn,
      fun ρ₁ h₁ ρ₂ h₂ ↦ exPrimeFamily_lipschitz_Ioi W Q (by linarith) (by linarith)⟩]
  exact iSup_congr fun ⟨l_val, hl⟩ ↦ by rw [exPrimeOverline_eq_concaveHullIciOne W Q hl]

/-- Strong primal–dual equality for Csiszár's second JSCC expurgated exponent
(`csiszarSecondExp`): `E_{J,2}^{\mathrm{ex}}(t, P_V) =
\sup_{\lambda \ge 1} \{\overline{E}_{\mathrm{x}}'(\lambda) - t E_s(\lambda, P_V)\}`. -/
theorem csiszarSecondExp_eq_dual
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    csiszarSecondExp P_V W t =
      ⨆ lambda_ : {lambda_ : ℝ // 1 ≤ lambda_},
        (concaveHullIciOne (exPrimeGlobal W) lambda_.1 -
          ((t * sourceExpGallager lambda_.1 P_V : ℝ) : EReal)) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hsup_eq : ∀ R : ℝ, (⨆ Q : PMF X, exExPrime W Q R) =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((exPrimeGlobal W ρ.1 - ρ.1 * R : ℝ) : EReal) := fun R ↦ by
    simp_rw [exExPrime_eq_dual]
    rw [iSup_comm]
    refine iSup_congr fun ρ ↦ ?_
    set S : EReal := ⨆ Q : PMF X, ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal)
    have hS_ub : S ≤ ((exPrimeGlobal W ρ.1 - ρ.1 * R : ℝ) : EReal) :=
      iSup_le fun Q ↦ EReal.coe_le_coe_iff.2 (by linarith [exPrime_le_exPrimeGlobal W Q ρ.1])
    have hS_lb : ((exPrime W (PMF.uniformFintype X) ρ.1 - ρ.1 * R : ℝ) : EReal) ≤ S :=
      le_iSup (fun Q : PMF X ↦ ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal))
        (PMF.uniformFintype X)
    have hS_top : S ≠ ⊤ := (hS_ub.trans_lt (EReal.coe_lt_top _)).ne
    have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_lb).ne'
    obtain ⟨s, hs⟩ : ∃ s : ℝ, S = (s : EReal) :=
      ⟨S.toReal, (EReal.coe_toReal hS_top hS_bot).symm⟩
    refine le_antisymm hS_ub ?_
    rw [hs, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne : (Set.range fun Q : PMF X ↦ exPrime W Q ρ.1).Nonempty :=
      ⟨_, PMF.uniformFintype X, rfl⟩
    have hlt : exPrimeGlobal W ρ.1 - ε < exPrimeGlobal W ρ.1 := by linarith
    rw [exPrimeGlobal_def] at hlt
    obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_lt_of_lt_csSup hne hlt
    rw [← exPrimeGlobal_def] at hQ
    have hQs : exPrime W Q ρ.1 - ρ.1 * R ≤ s := EReal.coe_le_coe_iff.1
      ((le_iSup (fun Q' : PMF X ↦ ((exPrime W Q' ρ.1 - ρ.1 * R : ℝ) : EReal)) Q).trans_eq hs)
    linarith
  rw [csiszarSecondExp_def]
  simp_rw [hsup_eq]
  exact iInf_sourceExponent_add_biconjugate_eq P_V ht (exPrimeGlobal W)
    ⟨Real.log (Fintype.card X : ℝ), hlog_nn,
      fun ρ₁ h₁ ρ₂ h₂ ↦ exPrimeGlobal_lipschitz_Ioi W (by linarith) (by linarith)⟩

end StrongDuality

/-! ### Polynomial Type Asymptotics and Empirical Quantization Sequences -/

section PolynomialAndQuantization

/-- `Real.log (n r + 1) / n r → 0` whenever `n r → ∞`. -/
theorem tendsto_log_add_one_div {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ Real.log ((n r : ℝ) + 1) / (n r : ℝ)) Filter.atTop (nhds 0) := by
  have hn_real : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top
  have hsqrt_top : Tendsto (fun r ↦ Real.sqrt (n r : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.1 hn_real (max 0 b ^ 2)
    exact ⟨N₀, fun r hr ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt (hN₀ r hr)))⟩
  have hup : Tendsto (fun r ↦ 2 * Real.sqrt 2 * (Real.sqrt (n r : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 * Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with r hr
    have hr1 : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
    exact div_nonneg (Real.log_nonneg hr1) (Nat.cast_nonneg _)
  · filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with r hr
    have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr
    have h1_le : (1 : ℝ) ≤ (n r : ℝ) := by exact_mod_cast hr
    have hn1_pos : (0 : ℝ) < (n r : ℝ) + 1 := by linarith
    have hlog_le : Real.log ((n r : ℝ) + 1) ≤ 2 * Real.sqrt ((n r : ℝ) + 1) := by
      have h2 : Real.log ((n r : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n r : ℝ) + 1)) := by
        rw [Real.log_sqrt hn1_pos.le]; ring
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn1_pos)]
    have hsqrt_le : Real.sqrt ((n r : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n r : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.log ((n r : ℝ) + 1) / (n r : ℝ)
        ≤ (2 * Real.sqrt 2 * Real.sqrt (n r : ℝ)) / (n r : ℝ) :=
          div_le_div_of_nonneg_right (hlog_le.trans (by linarith)) hn_pos.le
      _ = 2 * Real.sqrt 2 * (Real.sqrt (n r : ℝ))⁻¹ := by
          have hsq : Real.sqrt (n r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
          rw [mul_div_assoc]; congr 1
          rw [div_eq_iff hn_pos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hsq,
            Real.mul_self_sqrt hn_pos.le]

/-- `Real.log ((n r + 1) ^ C) / n r → 0` for any real exponent `C : ℝ`. -/
theorem tendsto_log_pow_add_one_div {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) (C : ℝ) :
    Filter.Tendsto (fun r ↦ Real.log (((n r : ℝ) + 1) ^ C) / (n r : ℝ))
      Filter.atTop (nhds 0) := by
  have heq : (fun r ↦ Real.log (((n r : ℝ) + 1) ^ C) / (n r : ℝ)) =
      fun r ↦ C * (Real.log ((n r : ℝ) + 1) / (n r : ℝ)) := by
    ext r
    have hpos : (0 : ℝ) < (n r : ℝ) + 1 := by positivity
    rw [Real.log_rpow hpos]; ring
  rw [heq]
  simpa using (tendsto_log_add_one_div hn_top).const_mul C

/-- `Real.log |(empTypes α (k r))| / n r → 0` whenever `n r → ∞` and `k r / n r → t`. -/
theorem tendsto_log_card_empTypes_div (α : Type*) [Fintype α] [Nonempty α]
    {k n : ℕ → ℕ} {t : ℝ} (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    Filter.Tendsto (fun r ↦ Real.log ((empTypes α (k r)).card : ℝ) / (n r : ℝ))
      Filter.atTop (nhds 0) := by
  let d : ℕ := Fintype.card α
  let C₁ : ℝ := (d : ℝ) * Real.log (|t| + 2)
  have hup : Tendsto (fun r ↦
      C₁ * ((n r : ℝ))⁻¹ + (d : ℝ) * (Real.log ((n r : ℝ) + 1) / (n r : ℝ))) atTop (nhds 0) := by
    have hn_real := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top
    simpa using ((tendsto_inv_atTop_zero.comp hn_real).const_mul C₁).add
      ((tendsto_log_add_one_div hn_top).const_mul (d : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · refine Eventually.of_forall fun r ↦ ?_
    rcases Nat.eq_zero_or_pos (empTypes α (k r)).card with h0 | hpos
    · simp [h0]
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 hpos)) (Nat.cast_nonneg _)
  · filter_upwards [hrate.eventually (gt_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t])),
      hn_top.eventually (eventually_ge_atTop 1)] with r hr_lt hn1
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hn_ge1 : (1 : ℝ) ≤ (n r : ℝ) := Nat.one_le_cast.2 hn1
    have hk_le : (k r : ℝ) + 1 ≤ (|t| + 2) * (n r : ℝ) := by
      linarith [(div_lt_iff₀ hn_pos).1 hr_lt]
    rcases Nat.eq_zero_or_pos (empTypes α (k r)).card with hcard0 | hcard_pos_nat
    · rw [hcard0]
      simp only [Nat.cast_zero, Real.log_zero, zero_div]
      have hc1 : 0 ≤ C₁ := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by linarith [abs_nonneg t]))
      have hlogn : 0 ≤ Real.log ((n r : ℝ) + 1) :=
        Real.log_nonneg (by linarith)
      positivity
    · have hcard_pos : 0 < ((empTypes α (k r)).card : ℝ) :=
        Nat.cast_pos.2 hcard_pos_nat
      have hcard_le : ((empTypes α (k r)).card : ℝ) ≤ ((|t| + 2) * (n r : ℝ)) ^ d := by
        have hc : ((empTypes α (k r)).card : ℝ) ≤ ((k r : ℝ) + 1) ^ d := by
          exact_mod_cast card_empTypes_le (k r)
        exact hc.trans (pow_le_pow_left₀ (by positivity) hk_le d)
      have hbase_pos : (0 : ℝ) < (|t| + 2) * (n r : ℝ) := by positivity
      have hlog_le : Real.log ((empTypes α (k r)).card : ℝ) ≤
          C₁ + (d : ℝ) * Real.log ((n r : ℝ) + 1) := by
        have h1 := Real.log_le_log hcard_pos hcard_le
        rw [Real.log_pow, Real.log_mul (by positivity) hn_pos.ne'] at h1
        have h2 : Real.log (n r : ℝ) ≤ Real.log ((n r : ℝ) + 1) :=
          Real.log_le_log hn_pos (by linarith)
        have h3 : (d : ℝ) * (Real.log (|t| + 2) + Real.log (n r : ℝ)) ≤
            (d : ℝ) * (Real.log (|t| + 2) + Real.log ((n r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        dsimp only [C₁]
        linarith
      calc Real.log ((empTypes α (k r)).card : ℝ) / (n r : ℝ)
          ≤ (C₁ + (d : ℝ) * Real.log ((n r : ℝ) + 1)) / (n r : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = C₁ * ((n r : ℝ))⁻¹ + (d : ℝ) * (Real.log ((n r : ℝ) + 1) / (n r : ℝ)) := by ring

/-- Uniform-in-`ρ` multiplicative stability of `exPrime` along any sequence `Q_n` with
`(Q_n r).support ⊆ Q.support` and pointwise convergence `(Q_n r x).toReal → (Q x).toReal`:
for any `δ ∈ (0, 1)`, eventually `(1 - δ) * exPrime W Q ρ ≤ exPrime W (Q_n r) ρ` for all
`ρ > 0`. -/
theorem exPrime_le_mul_of_support_subset_tendsto {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {Q : PMF X} {Q_n : ℕ → PMF X}
    (hsupp : ∀ r, (Q_n r).support ⊆ Q.support)
    (htend : ∀ x : X, Filter.Tendsto (fun r ↦ (Q_n r x).toReal) Filter.atTop
      (nhds (Q x).toReal))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ r in Filter.atTop, ∀ ρ : ℝ, 0 < ρ →
      (1 - δ) * exPrime W Q ρ ≤ exPrime W (Q_n r) ρ := by
  have hev_x : ∀ x : X, ∀ᶠ r in atTop, (1 - δ) * (Q x).toReal ≤ (Q_n r x).toReal := by
    intro x
    by_cases hqx : Q x = 0
    · exact Eventually.of_forall fun r ↦ by simp [hqx, ENNReal.toReal_nonneg]
    · have hqx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
      have hlt : (1 - δ) * (Q x).toReal < (Q x).toReal := by nlinarith
      filter_upwards [(htend x).eventually (lt_mem_nhds hlt)] with r hr
      exact hr.le
  have hev_all : ∀ᶠ r in atTop, ∀ x : X, (1 - δ) * (Q x).toReal ≤ (Q_n r x).toReal :=
    Filter.eventually_all.2 hev_x
  filter_upwards [hev_all] with r hr ρ hρ
  exact exPrime_mul_le_of_le_mul W (sub_pos.2 hδ1) hr (hsupp r) hρ

/-- Existence of a quantized empirical-type sequence `Q_n r ∈ empTypes X (n r)` approximating a
target distribution `Q : PMF X` in support and $\ell^1$ distance. -/
theorem exists_empTypes_seq_approx {X : Type*} [Fintype X] (Q : PMF X)
    {n : ℕ → ℕ} (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    ∃ Q_n : ℕ → PMF X,
      (∀ r, Q_n r ∈ empTypes X (n r)) ∧
      (∀ r, (Q_n r).support ⊆ Q.support) ∧
      (∀ r x, |(Q_n r x).toReal - (Q x).toReal| ≤ (Fintype.card X : ℝ) / (n r : ℝ)) ∧
      (∀ x, Filter.Tendsto (fun r ↦ (Q_n r x).toReal) Filter.atTop (nhds (Q x).toReal)) := by
  choose Q_n hQ_mem hQ_supp hQ_l1 using fun r ↦ exists_empTypes_support_subset_l1_le (hn r) Q
  have hpt : ∀ r x, |(Q_n r x).toReal - (Q x).toReal| ≤ (Fintype.card X : ℝ) / (n r : ℝ) :=
    fun r x ↦ (Finset.single_le_sum (fun x' _ ↦ abs_nonneg ((Q_n r x').toReal - (Q x').toReal))
      (Finset.mem_univ x)).trans (hQ_l1 r)
  have htend : ∀ x, Tendsto (fun r ↦ (Q_n r x).toReal) atTop (nhds (Q x).toReal) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun r ↦ (Fintype.card X : ℝ) / (n r : ℝ)) atTop (nhds 0) := by
      simp_rw [div_eq_mul_inv]
      simpa using ((tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top)).const_mul
        (Fintype.card X : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun r ↦ norm_nonneg _) (Eventually.of_forall fun r ↦ ?_)
    simpa only [Real.norm_eq_abs] using hpt r x
  exact ⟨Q_n, hQ_mem, hQ_supp, hpt, htend⟩

end PolynomialAndQuantization

/-! ### Two-Class Cardinality Threshold Partition and Achievability Engine -/

section ThresholdTwoClass

/-- Two-class cardinality threshold partition (Eqs. (20)–(21) of the paper): class `0` collects
source types with $|\mathcal{T}^k(P)| \le e^{n R_0}$ and class `1` collects the remaining source
types with $|\mathcal{T}^k(P)| > e^{n R_0}$. -/
def thresholdPartition (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k) (R₀ : ℝ) :
    ClassPartition V k 2 where
  assign P :=
    @ite (Fin 2) (((typeClassFin hk P).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀))
      (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `thresholdPartition`. -/
lemma thresholdPartition_def (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k) (R₀ : ℝ) :
    thresholdPartition V k n hk R₀ =
      ⟨fun P ↦ @ite (Fin 2) (((typeClassFin hk P).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀))
        (Classical.propDecidable _) 0 1⟩ := by rfl

/-- Class `0` assignment characterization for `thresholdPartition`. -/
@[simp]
theorem thresholdPartition_assign_zero_iff (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k)
    (R₀ : ℝ) (P : PMF V) :
    (thresholdPartition V k n hk R₀).assign P = 0 ↔
      ((typeClassFin hk P).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀) := by
  classical
  change @ite (Fin 2) (((typeClassFin hk P).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀))
    (Classical.propDecidable _) 0 1 = 0 ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ False.elim (Fin.zero_ne_one h0.symm), fun hle ↦ False.elim (h hle)⟩

/-- Class `1` assignment characterization for `thresholdPartition`. -/
@[simp]
theorem thresholdPartition_assign_one_iff (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k)
    (R₀ : ℝ) (P : PMF V) :
    (thresholdPartition V k n hk R₀).assign P = 1 ↔
      Real.exp ((n : ℝ) * R₀) < ((typeClassFin hk P).card : ℝ) := by
  classical
  change @ite (Fin 2) (((typeClassFin hk P).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀))
    (Classical.propDecidable _) 0 1 = 1 ↔ _
  split_ifs with h
  · exact ⟨fun h1 ↦ False.elim (Fin.zero_ne_one h1), fun hlt ↦ False.elim (hlt.not_ge h)⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩

/-- Class `0` sequence membership matching Eq. (20) of the paper:
$\mathbf{v} \in \mathcal{A}_1 \iff |\mathcal{T}^k(\hat{P}_{\mathbf{v}})| \le e^{n R_0}$. -/
theorem thresholdPartition_seqs_zero (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k)
    (R₀ : ℝ) (v : Fin k → V) :
    v ∈ (thresholdPartition V k n hk R₀).seqs hk 0 ↔
      ((typeClassFin hk (empType hk v)).card : ℝ) ≤ Real.exp ((n : ℝ) * R₀) := by
  rw [mem_classPartition_seqs_iff, thresholdPartition_assign_zero_iff]

/-- Class `1` sequence membership matching Eq. (21) of the paper:
$\mathbf{v} \in \mathcal{A}_2 \iff |\mathcal{T}^k(\hat{P}_{\mathbf{v}})| > e^{n R_0}$. -/
theorem thresholdPartition_seqs_one (V : Type*) [Fintype V] (k n : ℕ) (hk : 0 < k)
    (R₀ : ℝ) (v : Fin k → V) :
    v ∈ (thresholdPartition V k n hk R₀).seqs hk 1 ↔
      Real.exp ((n : ℝ) * R₀) < ((typeClassFin hk (empType hk v)).card : ℝ) := by
  rw [mem_classPartition_seqs_iff, thresholdPartition_assign_one_iff]

/-- Positive rate threshold `R₀` associated to a Carathéodory pair `(Q₀, ρ₀)` and `(Q₁, ρ₁)`:
the crossover rate `(E_x'(Q₁, ρ₁) - E_x'(Q₀, ρ₀)) / (ρ₁ - ρ₀)` when positive, and `t log |V| + 1`
when degenerate or nonpositive. -/
def twoClassThresholdRate (V : Type*) [Fintype V] {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (t : ℝ) (Q₀ Q₁ : PMF X) (ρ₀ ρ₁ : ℝ) : ℝ :=
  @ite ℝ (ρ₀ < ρ₁ ∧ 0 < (exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀))
    (Classical.propDecidable _)
    ((exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀))
    (t * Real.log (Fintype.card V : ℝ) + 1)

/-- Class-ordering permutation on `Fin 2` pairing `thresholdPartition` classes `0` and `1` with
`(Q₀, Q₁)`. -/
def twoClassThresholdPerm {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (Q₀ Q₁ : PMF X) (ρ₀ ρ₁ : ℝ) : Equiv.Perm (Fin 2) :=
  @ite (Equiv.Perm (Fin 2))
    ((ρ₀ < ρ₁ ∧ 0 < (exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀)) ∨
      (ρ₀ = ρ₁ ∧ exPrime W Q₀ ρ₀ < exPrime W Q₁ ρ₁))
    (Classical.propDecidable _)
    (Equiv.swap 0 1)
    (Equiv.refl (Fin 2))

/-- Definitional unfolding of `twoClassThresholdRate`. -/
lemma twoClassThresholdRate_def (V : Type*) [Fintype V] {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (t : ℝ) (Q₀ Q₁ : PMF X) (ρ₀ ρ₁ : ℝ) :
    twoClassThresholdRate V W t Q₀ Q₁ ρ₀ ρ₁ =
      @ite ℝ (ρ₀ < ρ₁ ∧ 0 < (exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀))
        (Classical.propDecidable _)
        ((exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀))
        (t * Real.log (Fintype.card V : ℝ) + 1) := by rfl

/-- Definitional unfolding of `twoClassThresholdPerm`. -/
lemma twoClassThresholdPerm_def {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (Q₀ Q₁ : PMF X) (ρ₀ ρ₁ : ℝ) :
    twoClassThresholdPerm W Q₀ Q₁ ρ₀ ρ₁ =
      @ite (Equiv.Perm (Fin 2))
        ((ρ₀ < ρ₁ ∧ 0 < (exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀)) ∨
          (ρ₀ = ρ₁ ∧ exPrime W Q₀ ρ₀ < exPrime W Q₁ ρ₁))
        (Classical.propDecidable _)
        (Equiv.swap 0 1)
        (Equiv.refl (Fin 2)) := by rfl

/-- Positivity of `twoClassThresholdRate` whenever `0 < t` and `[Nonempty V]`. -/
theorem twoClassThresholdRate_pos (V : Type*) [Fintype V] [Nonempty V]
    {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) (Q₀ Q₁ : PMF X) (ρ₀ ρ₁ : ℝ) :
    0 < twoClassThresholdRate V W t Q₀ Q₁ ρ₀ ρ₁ := by
  classical
  change 0 < @ite ℝ (ρ₀ < ρ₁ ∧ 0 < (exPrime W Q₁ ρ₁ - exPrime W Q₀ ρ₀) / (ρ₁ - ρ₀))
    (Classical.propDecidable _) _ _
  split_ifs with h
  · exact h.2
  · have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
    nlinarith

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- Core two-class cardinality-threshold achievability engine: for any two-point Carathéodory
combination `(1 - θ) * ρ₀ + θ * ρ₁ = lam` with `1 ≤ ρ₀ ≤ lam ≤ ρ₁` and any quantized
empirical sequences `Q_r` tracking `(Q₀, Q₁) ∘ σ`, a single sequence of codes using
`thresholdPartition` with `R₀ = twoClassThresholdRate V W t Q₀ Q₁ ρ₀ ρ₁` achieves every
exponent
`E' < (1 - θ) * exPrime W Q₀ ρ₀ + θ * exPrime W Q₁ ρ₁ - t * sourceExpGallager lam P_V`. -/
theorem two_class_threshold_step
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q₀ Q₁ : PMF X) {ρ₀ ρ₁ lam θ : ℝ}
    (h1ρ₀ : 1 ≤ ρ₀) (hρ₀l : ρ₀ ≤ lam) (hlρ₁ : lam ≤ ρ₁)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hcomb : (1 - θ) * ρ₀ + θ * ρ₁ = lam)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    {Q_r : ℕ → Fin 2 → PMF X} (hQ_mem : ∀ r c, Q_r r c ∈ empTypes X (n r))
    (hQ_supp : ∀ r c, (Q_r r c).support ⊆
      ((fun i : Fin 2 ↦ if i = 0 then Q₀ else Q₁)
        (twoClassThresholdPerm W Q₀ Q₁ ρ₀ ρ₁ c)).support)
    (hQ_tend : ∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
      (nhds (((fun i : Fin 2 ↦ if i = 0 then Q₀ else Q₁)
        (twoClassThresholdPerm W Q₀ Q₁ ρ₀ ρ₁ c) x).toReal))) :
    let R₀ := twoClassThresholdRate V W t Q₀ Q₁ ρ₀ ρ₁
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r v, (C r).encoder v ∈
        typeClassFin (hn r) (Q_r r ((thresholdPartition V (k r) (n r) (hk r) R₀).assign
          (empType (hk r) v)))) ∧
      ∀ E' : ℝ, E' < (1 - θ) * exPrime W Q₀ ρ₀ + θ * exPrime W Q₁ ρ₁ -
        t * sourceExpGallager lam P_V →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  intro R₀
  let σ : Equiv.Perm (Fin 2) := twoClassThresholdPerm W Q₀ Q₁ ρ₀ ρ₁
  let Qpair : Fin 2 → PMF X := fun i ↦ if i = 0 then Q₀ else Q₁
  let part : ∀ r, ClassPartition V (k r) 2 := fun r ↦ thresholdPartition V (k r) (n r) (hk r) R₀
  obtain ⟨C, A, hC_supp, hA_ge1, hA_log, hC_bound⟩ :=
    jscc_partition_master_asymp P_V W hk hn hn_top hrate part hQ_mem
  refine ⟨C, hC_supp, fun E' hE' ↦ ?_⟩
  let E₀ : ℝ := exPrime W Q₀ ρ₀
  let E₁ : ℝ := exPrime W Q₁ ρ₁
  let L_target : ℝ := (1 - θ) * E₀ + θ * E₁ - t * sourceExpGallager lam P_V
  change E' < L_target at hE'
  let η : ℝ := L_target - E'
  have hη : 0 < η := sub_pos.2 hE'
  let cond₁ : Prop := ρ₀ < ρ₁ ∧ 0 < (E₁ - E₀) / (ρ₁ - ρ₀)
  let cond₂ : Prop := ρ₀ = ρ₁ ∧ E₀ < E₁
  let swap_flag : Prop := cond₁ ∨ cond₂
  let ρ_fun : ℕ → PMF V → Fin 2 → ℝ := fun _ _ c ↦
    if c = 0 then (if swap_flag then ρ₁ else ρ₀) else (if swap_flag then ρ₀ else ρ₁)
  have hρ_bounds : ∀ᶠ r in atTop, ∀ P_j ∈ empTypes V (k r),
      1 ≤ ρ_fun r P_j ((part r).assign P_j) ∧ ρ_fun r P_j ((part r).assign P_j) ≤ ρ₁ := by
    refine Eventually.of_forall fun _ _ _ ↦ ?_
    dsimp [ρ_fun]
    split_ifs <;> exact ⟨by linarith only [h1ρ₀, hρ₀l, hlρ₁], by linarith only [hρ₀l, hlρ₁]⟩
  have hC_ev := hC_bound ρ_fun ρ₁ hρ_bounds
  have hσ_eq : ∀ c : Fin 2, Qpair (σ c) =
      if c = 0 then (if swap_flag then Q₁ else Q₀) else (if swap_flag then Q₀ else Q₁) := by
    intro c
    by_cases hs : swap_flag
    · have hσ : σ = Equiv.swap 0 1 := by
        dsimp [σ, twoClassThresholdPerm]
        exact ite_eq_left hs
      rw [hσ]
      rcases fin2_cases c with rfl | rfl <;> simp [Qpair, hs]
    · have hσ : σ = Equiv.refl (Fin 2) := by
        dsimp [σ, twoClassThresholdPerm]
        exact ite_eq_right hs
      rw [hσ]
      rcases fin2_cases c with rfl | rfl <;> simp [Qpair, hs]
  let B_max : ℝ := ρ₁ * Real.log (Fintype.card X : ℝ) + 1
  have hB_pos : 0 < B_max := by
    have hlogX : 0 ≤ Real.log (Fintype.card X : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
    have h1 : 1 ≤ ρ₁ := h1ρ₀.trans (hρ₀l.trans hlρ₁)
    dsimp [B_max]; nlinarith
  let δ : ℝ := min (1 / 2) (η / (6 * B_max))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (by linarith))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_err : δ * (ρ₁ * Real.log (Fintype.card X : ℝ)) ≤ η / 6 := by
    have h1 : δ ≤ η / (6 * B_max) := min_le_right _ _
    have h2 : δ * B_max ≤ η / 6 :=
      (mul_le_mul_of_nonneg_right h1 hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    have hlogX : 0 ≤ Real.log (Fintype.card X : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
    have h1ρ : 0 ≤ ρ₁ := by linarith
    dsimp [B_max] at h2
    nlinarith [hδ0]
  have hq0 := exPrime_le_mul_of_support_subset_tendsto W (fun r ↦ hQ_supp r 0) (hQ_tend 0)
    hδ0 hδ1
  have hq1 := exPrime_le_mul_of_support_subset_tendsto W (fun r ↦ hQ_supp r 1) (hQ_tend 1)
    hδ0 hδ1
  have hEs_nn : 0 ≤ sourceExpGallager lam P_V :=
    sourceExpGallager_nonneg (by linarith : 0 ≤ lam) P_V
  have hrate_ev : ∀ᶠ r in atTop,
      |((k r : ℝ) / (n r : ℝ) - t) * sourceExpGallager lam P_V| ≤ η / 6 := by
    have hlim : Tendsto (fun r ↦ ((k r : ℝ) / (n r : ℝ) - t) * sourceExpGallager lam P_V)
        atTop (nhds 0) := by
      simpa using (hrate.sub (tendsto_const_nhds (x := t))).mul_const (sourceExpGallager lam P_V)
    exact hlim.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < η / 6)) |>.mono
      fun r hr ↦ by simpa [Real.dist_eq] using hr.le
  have hpoly_ev : ∀ᶠ r in atTop,
      Real.log (A r * ((empTypes V (k r)).card : ℝ) *
        ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ))) / (n r : ℝ) ≤ η / 3 := by
    have hlim_sum : Tendsto (fun r ↦
        Real.log (A r) / (n r : ℝ) +
          Real.log ((empTypes V (k r)).card : ℝ) / (n r : ℝ) +
          Real.log (((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ))) / (n r : ℝ))
        atTop (nhds 0) := by
      simpa using (hA_log.add (tendsto_log_card_empTypes_div V hn hn_top hrate)).add
        (tendsto_log_pow_add_one_div hn_top (ρ₁ * (Fintype.card X : ℝ)))
    filter_upwards [hlim_sum.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with r hr
    have hcard_pos : (0 : ℝ) < ((empTypes V (k r)).card : ℝ) :=
      Nat.cast_pos.2 (empTypes_nonempty (hk r)).card_pos
    have hpow_pos : (0 : ℝ) < ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) := by positivity
    have hA_pos : (0 : ℝ) < A r := by linarith [hA_ge1 r]
    have hmul_eq : Real.log (A r * ((empTypes V (k r)).card : ℝ) *
        ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ))) =
        Real.log (A r) + Real.log ((empTypes V (k r)).card : ℝ) +
          Real.log (((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ))) := by
      rw [Real.log_mul (mul_pos hA_pos hcard_pos).ne' hpow_pos.ne',
        Real.log_mul hA_pos.ne' hcard_pos.ne']
    rw [hmul_eq, add_div, add_div]
    exact hr.le
  have hδV_ev : ∀ᶠ r in atTop,
      (ρ₁ - lam) * (Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ)) ≤ η / 6 := by
    have hlimV : Tendsto (fun r ↦ Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ))
        atTop (nhds 0) := by
      have hrate_nonneg : ∀ r, 0 ≤ Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) /
          (n r : ℝ) := fun r ↦ by
        have hpos : (1 : ℝ) ≤ (k r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (k r)
        have hlog : 0 ≤ Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) := by
          rw [Real.log_rpow (by linarith)]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hpos)
        exact div_nonneg hlog (Nat.cast_nonneg _)
      let C_V : ℝ := (Fintype.card V : ℝ)
      have hup_V : Tendsto (fun r ↦
          C_V * Real.log (|t| + 2) * ((n r : ℝ))⁻¹ +
            C_V * (Real.log ((n r : ℝ) + 1) / (n r : ℝ))) atTop (nhds 0) := by
        have hn_real := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top
        simpa using ((tendsto_inv_atTop_zero.comp hn_real).const_mul
          (C_V * Real.log (|t| + 2))).add ((tendsto_log_add_one_div hn_top).const_mul C_V)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_V
        (Eventually.of_forall hrate_nonneg) ?_
      filter_upwards [hrate.eventually (gt_mem_nhds
        (show t < |t| + 1 by linarith [le_abs_self t])),
        hn_top.eventually (eventually_ge_atTop 1)] with r hr_lt hn1
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hn_ge1 : (1 : ℝ) ≤ (n r : ℝ) := Nat.one_le_cast.2 hn1
      have hk_le : (k r : ℝ) + 1 ≤ (|t| + 2) * (n r : ℝ) := by
        linarith [(div_lt_iff₀ hn_pos).1 hr_lt]
      have hlog1 : Real.log ((k r : ℝ) + 1) ≤ Real.log (|t| + 2) + Real.log ((n r : ℝ) + 1) := by
        have hle := Real.log_le_log (by positivity) hk_le
        rw [Real.log_mul (by positivity) hn_pos.ne'] at hle
        linarith [Real.log_le_log hn_pos (by linarith : (n r : ℝ) ≤ (n r : ℝ) + 1)]
      rw [Real.log_rpow (by positivity)]
      calc C_V * Real.log ((k r : ℝ) + 1) / (n r : ℝ)
          ≤ C_V * (Real.log (|t| + 2) + Real.log ((n r : ℝ) + 1)) / (n r : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _))
              hn_pos.le
        _ = C_V * Real.log (|t| + 2) * ((n r : ℝ))⁻¹ +
              C_V * (Real.log ((n r : ℝ) + 1) / (n r : ℝ)) := by ring
    have hlim_prod : Tendsto (fun r ↦ (ρ₁ - lam) *
        (Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ))) atTop (nhds 0) := by
      simpa using hlimV.const_mul (ρ₁ - lam)
    exact (hlim_prod.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 6))).mono
      fun _ h ↦ h.le
  have hlogV_ev : ∀ᶠ r in atTop,
      ((k r : ℝ) / (n r : ℝ)) * Real.log (Fintype.card V : ℝ) <
        t * Real.log (Fintype.card V : ℝ) + 1 := by
    have hlim : Tendsto (fun r ↦ ((k r : ℝ) / (n r : ℝ)) * Real.log (Fintype.card V : ℝ))
        atTop (nhds (t * Real.log (Fintype.card V : ℝ))) :=
      hrate.mul_const _
    exact hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hC_ev, hq0, hq1, hrate_ev, hpoly_ev, hδV_ev, hlogV_ev]
    with r hCr hq0r hq1r hratr hpolyr hδVr hlogVr
  have hterm_le : ∀ c : Fin 2, ∀ P_j ∈ (part r).types c,
      @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
        (((n r + 1 : ℝ) ^ (ρ_fun r P_j c * (Fintype.card X : ℝ))) *
          Real.exp (-(k r : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
          Real.exp (-(n r : ℝ) * (exPrime W (Q_r r c) (ρ_fun r P_j c) -
            ρ_fun r P_j c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j))))
        0 ≤ ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
          Real.exp (-(n r : ℝ) * (L_target - η / 2)) := by
    intro c P_j hPj
    split_ifs with hP_supp
    · have hkl := mul_entropy_sub_klDiv_le_sourceExpGallager (by linarith : 0 ≤ lam) P_V P_j
        hP_supp
      have hkl_exp : Real.exp (-(k r : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) ≤
          Real.exp (-(n r : ℝ) * (lam * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j) -
            ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager lam P_V)) := by
        refine Real.exp_le_exp.2 ?_
        have hn_ne : (n r : ℝ) ≠ 0 := (Nat.cast_pos.2 (hn r)).ne'
        have hk_eq : (k r : ℝ) = (n r : ℝ) * ((k r : ℝ) / (n r : ℝ)) := by field_simp
        nth_rw 1 [hk_eq]
        have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
        have hk_nn : (0 : ℝ) ≤ (k r : ℝ) / (n r : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_nn
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl hk_nn) hn_nn
        linarith only [h1]
      have hρ_le_ρ₁ : ρ_fun r P_j c ≤ ρ₁ := by
        dsimp [ρ_fun]; split_ifs <;> linarith only [hρ₀l, hlρ₁]
      have hρ_pos : 0 < ρ_fun r P_j c := by
        dsimp [ρ_fun]; split_ifs <;> linarith only [h1ρ₀, hρ₀l, hlρ₁]
      have hpow_le : ((n r + 1 : ℝ) ^ (ρ_fun r P_j c * (Fintype.card X : ℝ))) ≤
          ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) := by
        have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_nn])
          (mul_le_mul_of_nonneg_right hρ_le_ρ₁ (Nat.cast_nonneg _))
      have hqr_ex : exPrime W (Qpair (σ c)) (ρ_fun r P_j c) - η / 6 ≤
          exPrime W (Q_r r c) (ρ_fun r P_j c) := by
        have hq_sub : (1 - δ) * exPrime W (Qpair (σ c)) (ρ_fun r P_j c) ≤
            exPrime W (Q_r r c) (ρ_fun r P_j c) := by
          rcases fin2_cases c with rfl | rfl
          · exact hq0r (ρ_fun r P_j 0) hρ_pos
          · exact hq1r (ρ_fun r P_j 1) hρ_pos
        have hlogX_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos (α := X)))
        have hle_b : exPrime W (Qpair (σ c)) (ρ_fun r P_j c) ≤
            ρ₁ * Real.log (Fintype.card X : ℝ) :=
          (exPrime_le_mul_entropy W _ hρ_pos.le).trans
            ((mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card _) hρ_pos.le).trans
              (mul_le_mul_of_nonneg_right hρ_le_ρ₁ hlogX_nn))
        have hmul_δ : δ * exPrime W (Qpair (σ c)) (ρ_fun r P_j c) ≤ η / 6 :=
          (mul_le_mul_of_nonneg_left hle_b hδ0.le).trans hδ_err
        linarith only [hq_sub, hmul_δ]
      let R_j : ℝ := (k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j
      have hRj_nn : 0 ≤ R_j := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pmfShannonEntropyReal_nonneg P_j)
      have hassign : (part r).assign P_j = c :=
        (mem_classPartition_types_iff (part r) c P_j).1 hPj |>.2
      have hlinear_ge : (1 - θ) * E₀ + θ * E₁ - η / 6 ≤
          exPrime W (Qpair (σ c)) (ρ_fun r P_j c) + (lam - ρ_fun r P_j c) * R_j := by
        by_cases hc1 : cond₁
        · have hR0_eq : R₀ = (E₁ - E₀) / (ρ₁ - ρ₀) := by
            dsimp [R₀, twoClassThresholdRate]; exact ite_eq_left hc1
          have hswap : swap_flag := Or.inl hc1
          have hdiff_pos : 0 < ρ₁ - ρ₀ := sub_pos.2 hc1.1
          have hbridge₀ : E₀ + (lam - ρ₀) * R₀ = (1 - θ) * E₀ + θ * E₁ := by
            have h1 : lam - ρ₀ = θ * (ρ₁ - ρ₀) := by linarith only [hcomb]
            rw [h1, hR0_eq, mul_assoc, mul_div_cancel₀ _ hdiff_pos.ne']
            ring
          have hbridge₁ : E₁ + (lam - ρ₁) * R₀ = (1 - θ) * E₀ + θ * E₁ := by
            have h1 : lam - ρ₁ = -(1 - θ) * (ρ₁ - ρ₀) := by linarith only [hcomb]
            rw [h1, hR0_eq, mul_assoc, mul_div_cancel₀ _ hdiff_pos.ne']
            ring
          rcases fin2_cases c with rfl | rfl
          · have hcard_le : ((typeClassFin (hk r) P_j).card : ℝ) ≤
                Real.exp ((n r : ℝ) * R₀) :=
              (thresholdPartition_assign_zero_iff V (k r) (n r) (hk r) R₀ P_j).1 hassign
            have hP_mem : P_j ∈ empTypes V (k r) :=
              (mem_classPartition_types_iff (part r) 0 P_j).1 hPj |>.1
            have hlow := inv_pow_mul_exp_le_card_typeClassFin (hk r) hP_mem
            have hcomb_exp : Real.exp ((k r : ℝ) * pmfShannonEntropyReal P_j) ≤
                ((k r : ℝ) + 1) ^ (Fintype.card V : ℝ) * Real.exp ((n r : ℝ) * R₀) := by
              have hpow_pos : (0 : ℝ) < ((k r : ℝ) + 1) ^ (Fintype.card V : ℝ) := by positivity
              have hm := mul_le_mul_of_nonneg_left (hlow.trans hcard_le) hpow_pos.le
              have heq_cast : (((k r + 1 : ℝ) ^ Fintype.card V)⁻¹) =
                  (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ))⁻¹ := by
                norm_cast
              rw [heq_cast, ← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hm
              exact hm
            have hlog_Rj : R_j ≤ R₀ +
                Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ) := by
              have hle := Real.log_le_log (Real.exp_pos _) hcomb_exp
              rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
                Real.log_exp] at hle
              have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
              have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
              have hk_eq : (k r : ℝ) * pmfShannonEntropyReal P_j / (n r : ℝ) = R_j := by
                dsimp [R_j]; ring
              rw [hk_eq, add_div, mul_div_cancel_left₀ R₀ hn_pos.ne', add_comm] at hdiv
              exact hdiv
            have hfam_eq : exPrime W (Qpair (σ 0)) (ρ_fun r P_j 0) = E₁ := by
              rw [hσ_eq 0]; dsimp [ρ_fun]; simp [hswap, E₁]
            have hρ_eq : ρ_fun r P_j 0 = ρ₁ := by dsimp [ρ_fun]; simp [hswap]
            rw [hfam_eq, hρ_eq]
            have hmul_le : (lam - ρ₁) * (R₀ +
                Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ)) ≤
                (lam - ρ₁) * R_j :=
              mul_le_mul_of_nonpos_left hlog_Rj (by linarith only [hlρ₁])
            have hlin1 : (lam - ρ₁) * (R₀ +
                Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ)) =
                (lam - ρ₁) * R₀ -
                  (ρ₁ - lam) * (Real.log (((k r : ℝ) + 1) ^ (Fintype.card V : ℝ)) / (n r : ℝ)) :=
              by ring
            linarith only [hbridge₁, hmul_le, hlin1, hδVr]
          · have hcard_gt : Real.exp ((n r : ℝ) * R₀) < ((typeClassFin (hk r) P_j).card : ℝ) :=
              (thresholdPartition_assign_one_iff V (k r) (n r) (hk r) R₀ P_j).1 hassign
            have hcard_exp := card_typeClassFin_le_exp (hk r) P_j
            have hR0_lt : R₀ < R_j := by
              have hle := Real.log_lt_log (Real.exp_pos _) (hcard_gt.trans_le hcard_exp)
              rw [Real.log_exp, Real.log_exp] at hle
              have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
              have hdiv := div_lt_div_of_pos_right hle hn_pos
              rw [mul_div_cancel_left₀ R₀ hn_pos.ne'] at hdiv
              exact hdiv.trans_eq (by dsimp [R_j]; ring)
            have hfam_eq : exPrime W (Qpair (σ 1)) (ρ_fun r P_j 1) = E₀ := by
              rw [hσ_eq 1]; dsimp [ρ_fun]; simp [hswap, E₀]
            have hρ_eq : ρ_fun r P_j 1 = ρ₀ := by dsimp [ρ_fun]; simp [hswap]
            rw [hfam_eq, hρ_eq]
            have hmul_le : (lam - ρ₀) * R₀ ≤ (lam - ρ₀) * R_j :=
              mul_le_mul_of_nonneg_left hR0_lt.le (by linarith only [hρ₀l])
            linarith only [hbridge₀, hmul_le, hη]
        · have hR0_eq : R₀ = t * Real.log (Fintype.card V : ℝ) + 1 := by
            dsimp [R₀, twoClassThresholdRate]; exact ite_eq_right hc1
          have hcard_le_exp : ((typeClassFin (hk r) P_j).card : ℝ) ≤
              Real.exp ((n r : ℝ) * R₀) := by
            have h1 := card_typeClassFin_le_exp (hk r) P_j
            have h2 : pmfShannonEntropyReal P_j ≤ Real.log (Fintype.card V : ℝ) :=
              pmfShannonEntropyReal_le_log_card P_j
            have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
            have h3 : (k r : ℝ) * pmfShannonEntropyReal P_j ≤ (n r : ℝ) * R₀ := by
              have hk_le : (k r : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (n r : ℝ) * R₀ := by
                have hmul := mul_le_mul_of_nonneg_left hlogVr.le hn_pos.le
                have hk_eq : (n r : ℝ) * ((k r : ℝ) / (n r : ℝ) * Real.log (Fintype.card V : ℝ)) =
                    (k r : ℝ) * Real.log (Fintype.card V : ℝ) := by field_simp
                rw [hk_eq, ← hR0_eq] at hmul
                exact hmul
              have hmul2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (k r))
              exact hmul2.trans hk_le
            exact h1.trans (Real.exp_le_exp.2 h3)
          have hc0 : c = 0 := by
            rcases fin2_cases c with rfl | rfl
            · rfl
            · exact False.elim (hcard_le_exp.not_gt
                ((thresholdPartition_assign_one_iff V (k r) (n r) (hk r) R₀ P_j).1 hassign))
          subst hc0
          by_cases hc2 : cond₂
          · have hswap : swap_flag := Or.inr hc2
            have hρ_lam : ρ₁ = lam := by linarith only [hc2.1, hρ₀l, hlρ₁]
            have hfam_eq : exPrime W (Qpair (σ 0)) (ρ_fun r P_j 0) = E₁ := by
              rw [hσ_eq 0]; dsimp [ρ_fun]; simp [hswap, E₁]
            have hρ_eq : ρ_fun r P_j 0 = ρ₁ := by dsimp [ρ_fun]; simp [hswap]
            rw [hfam_eq, hρ_eq, hρ_lam, sub_self, zero_mul, add_zero]
            have hcombo_le : (1 - θ) * E₀ + θ * E₁ ≤ E₁ := by
              nlinarith only [hc2.2, hθ.1, hθ.2]
            linarith only [hcombo_le, hη]
          · have hnswap : ¬ swap_flag := fun h ↦ h.elim hc1 hc2
            have hfam_eq : exPrime W (Qpair (σ 0)) (ρ_fun r P_j 0) = E₀ := by
              rw [hσ_eq 0]; dsimp [ρ_fun]; simp [hnswap, E₀]
            have hρ_eq : ρ_fun r P_j 0 = ρ₀ := by dsimp [ρ_fun]; simp [hnswap]
            rw [hfam_eq, hρ_eq]
            have hE1_le_E0 : E₁ ≤ E₀ := by
              rcases lt_or_ge ρ₀ ρ₁ with hlt | hge
              · have hnot : ¬ 0 < (E₁ - E₀) / (ρ₁ - ρ₀) := fun hpos ↦ hc1 ⟨hlt, hpos⟩
                push Not at hnot
                have hdiff_pos : 0 < ρ₁ - ρ₀ := sub_pos.2 hlt
                have hmul := mul_nonpos_of_nonpos_of_nonneg hnot hdiff_pos.le
                rw [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
                linarith only [hmul]
              · have heq : ρ₀ = ρ₁ := le_antisymm (hρ₀l.trans hlρ₁) hge
                by_contra hlt_E
                push Not at hlt_E
                exact hc2 ⟨heq, hlt_E⟩
            have hcombo_le : (1 - θ) * E₀ + θ * E₁ ≤ E₀ := by
              nlinarith only [hE1_le_E0, hθ.1, hθ.2]
            have hmul_nn : 0 ≤ (lam - ρ₀) * R_j := mul_nonneg (sub_nonneg.2 hρ₀l) hRj_nn
            linarith only [hcombo_le, hmul_nn, hη]
      have htot_exp : L_target - η / 2 ≤ exPrime W (Q_r r c) (ρ_fun r P_j c) +
          (lam - ρ_fun r P_j c) * R_j -
          ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager lam P_V := by
        have hrate_diff := (abs_le.1 hratr).2
        dsimp [L_target]
        linarith only [hlinear_ge, hqr_ex, hrate_diff]
      calc ((n r + 1 : ℝ) ^ (ρ_fun r P_j c * (Fintype.card X : ℝ))) *
            Real.exp (-(k r : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n r : ℝ) * (exPrime W (Q_r r c) (ρ_fun r P_j c) -
              ρ_fun r P_j c * R_j))
          ≤ ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
              Real.exp (-(n r : ℝ) * (lam * R_j -
                ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager lam P_V)) *
              Real.exp (-(n r : ℝ) * (exPrime W (Q_r r c) (ρ_fun r P_j c) -
                ρ_fun r P_j c * R_j)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hpow_le hkl_exp (Real.exp_pos _).le (by positivity))
              (Real.exp_pos _).le
        _ = ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
              Real.exp (-(n r : ℝ) * (exPrime W (Q_r r c) (ρ_fun r P_j c) +
                (lam - ρ_fun r P_j c) * R_j -
                ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager lam P_V)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
              Real.exp (-(n r : ℝ) * (L_target - η / 2)) := by
            have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
            · exact mul_le_mul_of_nonpos_left htot_exp (neg_nonpos.2 hn_nn)
            · exact Real.rpow_nonneg (by linarith only [hn_nn]) _
    · positivity
  have hsum_le : (∑ c : Fin 2, ∑ P_j ∈ (part r).types c,
      @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
        (((n r + 1 : ℝ) ^ (ρ_fun r P_j c * (Fintype.card X : ℝ))) *
          Real.exp (-(k r : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
          Real.exp (-(n r : ℝ) * (exPrime W (Q_r r c) (ρ_fun r P_j c) -
            ρ_fun r P_j c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j))))
        0) ≤ ((empTypes V (k r)).card : ℝ) * ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
          Real.exp (-(n r : ℝ) * (L_target - η / 2)) := by
    calc (∑ c : Fin 2, ∑ P_j ∈ (part r).types c, _)
        ≤ ∑ c : Fin 2, ∑ _P_j ∈ (part r).types c,
            (((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
              Real.exp (-(n r : ℝ) * (L_target - η / 2))) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun P_j hPj ↦ hterm_le c P_j hPj
      _ = (∑ c : Fin 2, ∑ _P_j ∈ (part r).types c, (1 : ℝ)) *
            (((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
              Real.exp (-(n r : ℝ) * (L_target - η / 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      _ = ((empTypes V (k r)).card : ℝ) * ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
            Real.exp (-(n r : ℝ) * (L_target - η / 2)) := by
          rw [sum_classPartition_types (part r) (fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul,
            mul_one, mul_assoc]
  have hpref_exp : A r * ((empTypes V (k r)).card : ℝ) *
      ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) ≤ Real.exp ((n r : ℝ) * (η / 3)) := by
    have hcard_pos : (0 : ℝ) < ((empTypes V (k r)).card : ℝ) :=
      Nat.cast_pos.2 (empTypes_nonempty (hk r)).card_pos
    have hA_pos : 0 < A r := by linarith only [hA_ge1 r]
    have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
    have hpow_pos : (0 : ℝ) < ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith only [hn_nn]) _
    have hpos : 0 < A r * ((empTypes V (k r)).card : ℝ) *
        ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) :=
      mul_pos (mul_pos hA_pos hcard_pos) hpow_pos
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    rw [← Real.exp_log hpos]
    refine Real.exp_le_exp.2 ?_
    exact (div_le_iff₀' hn_pos).1 hpolyr
  calc jsccAvgErrProb P_V W (C r)
      ≤ A r * (((empTypes V (k r)).card : ℝ) *
          ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ)) *
          Real.exp (-(n r : ℝ) * (L_target - η / 2))) :=
        hCr.trans (mul_le_mul_of_nonneg_left hsum_le (by linarith only [hA_ge1 r]))
    _ = (A r * ((empTypes V (k r)).card : ℝ) * ((n r : ℝ) + 1) ^ (ρ₁ * (Fintype.card X : ℝ))) *
          Real.exp (-(n r : ℝ) * (L_target - η / 2)) := by ring
    _ ≤ Real.exp ((n r : ℝ) * (η / 3)) * Real.exp (-(n r : ℝ) * (L_target - η / 2)) :=
        mul_le_mul_of_nonneg_right hpref_exp (Real.exp_pos _).le
    _ ≤ Real.exp (-(n r : ℝ) * E') := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
        have hsub : E' ≤ L_target - 5 / 6 * η := by dsimp only [η]; linarith only [hη]
        calc (n r : ℝ) * (η / 3) + -(n r : ℝ) * (L_target - η / 2)
            = -(n r : ℝ) * (L_target - 5 / 6 * η) := by ring
          _ ≤ -(n r : ℝ) * E' := mul_le_mul_of_nonpos_left hsub (neg_nonpos.2 hn_nn)

end ThresholdTwoClass

end Papers.arxiv_2507_03481

end
