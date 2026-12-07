module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.OracleRates.OnlineLower
public import Papers.arxiv_2511_03708.OracleRates.FiniteLayout

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Margin Batched Oracle Minimax Lower Bound (`Proposition 2` / `Proposition 8`)

Formalizes the batched finite-margin (`α ≤ d / β`) oracle minimax lower bound
`proposition_oracle_rate_finite_lower` (`c₁ * M^{-4} * T^{h_M(α)} ≤ oracleRegret`).

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2
- Appendix A.4
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Finite-margin (`α ≤ d / β`) batched oracle minimax lower bound -/

section FiniteOracleLower

private def oJoinSample {α : Type*} {n T : ℕ} (p : (Fin n → α) × (Fin (T - n) → α)) :
    Fin T → α :=
  fun i ↦ if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩

private theorem measurable_oJoinSample {α : Type*} [MeasurableSpace α] (n T : ℕ) :
    Measurable (oJoinSample (α := α) (n := n) (T := T)) := Measurable.of_eval fun i ↦ by
  by_cases h : i.val < n
  · simp only [oJoinSample, h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [oJoinSample, h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd

private def oSplitSample {d T : ℕ} (n : ℕ) (hn : n ≤ T) (ω : SampleSpace d T) :
    (Fin n → (Fin d → ℝ) × ℝ × ℝ) × (Fin (T - n) → Fin d → ℝ) :=
  (fun i ↦ ω ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun j ↦ (ω ⟨n + j.val, by omega⟩).1)

private theorem measurable_oSplitSample {d T : ℕ} (n : ℕ) (hn : n ≤ T) :
    Measurable (oSplitSample (d := d) n hn) :=
  (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_fst.comp (measurable_pi_apply _))

private theorem map_fullMeasure_oSplit {d T : ℕ} (P : ContextualBandit d) (n : ℕ) (hn : n ≤ T) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
        (fun p : PolicySeed T × SampleSpace d T ↦
          ((p.1, (oSplitSample n hn p.2).1), (oSplitSample n hn p.2).2)) =
      (prefixSampleLaw P T n).prod (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw) := by
  let p : Fin T → Prop := fun i ↦ i.val < n
  let R := (Fin d → ℝ) × ℝ × ℝ
  let e₁ : {i : Fin T // p i} ≃ Fin n := ⟨fun i ↦ ⟨i.1.val, i.2⟩,
    fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, j.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {i : Fin T // ¬ p i} ≃ Fin (T - n) := ⟨fun i ↦ ⟨i.1.val - n, by omega⟩,
    fun j ↦ ⟨⟨n + j.val, by omega⟩, by simp [p]⟩,
    fun i ↦ Subtype.ext (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp i.2))),
    fun j ↦ Fin.ext (Nat.add_sub_cancel_left n j.val)⟩
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ R) p).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ R) e₁).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (T - n) ↦ R) e₂))
  have hfull : (Measure.pi fun _ : Fin T ↦ roundLaw P).map e =
      (Measure.pi fun _ : Fin n ↦ roundLaw P).prod
        (Measure.pi fun _ : Fin (T - n) ↦ roundLaw P) :=
    (((measurePreserving_piCongrLeft (fun _ : Fin n ↦ roundLaw P) e₁).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (T - n) ↦ roundLaw P) e₂)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ roundLaw P) p)).map_eq
  let s₀ : (Fin (T - n) → R) → (Fin (T - n) → Fin d → ℝ) := fun ω₂ j ↦ (ω₂ j).1
  have hm2 : Measurable s₀ := Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hfst : (roundLaw P).map Prod.fst = P.covariateLaw := by
    rw [roundLaw_def]; exact Measure.fst_compProd P.covariateLaw P.rewardKernel
  have hmap2 : (Measure.pi fun _ : Fin (T - n) ↦ roundLaw P).map s₀ =
      Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw := by
    have hs₀ : s₀ = fun ω₂ j ↦ Prod.fst (ω₂ j) := rfl
    rw [hs₀, Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
    simp_rw [hfst]
  have hseq : oSplitSample (d := d) n hn = Prod.map id s₀ ∘ e :=
    funext fun ω ↦ Prod.ext
      (funext fun j ↦ by
        change ω ⟨↑j, _⟩ = (Equiv.piCongrLeft (fun _ ↦ R) e₁) (fun x ↦ ω x.1) j
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl)
      (funext fun j ↦ by
        change (ω ⟨n + ↑j, _⟩).1 = ((Equiv.piCongrLeft (fun _ ↦ R) e₂) (fun x ↦ ω x.1) j).1
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl)
  have hsplit : (Measure.pi fun _ : Fin T ↦ roundLaw P).map (oSplitSample (d := d) n hn) =
      (Measure.pi fun _ : Fin n ↦ roundLaw P).prod
        (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw) := by
    rw [hseq, ← Measure.map_map (measurable_id.prodMap hm2) e.measurable, hfull,
      ← Measure.map_prod_map _ _ measurable_id hm2, Measure.map_id, hmap2]
  change ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (oSplitSample (d := d) n hn)) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap (measurable_oSplitSample n hn)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_oSplitSample n hn), Measure.map_id,
    hsplit, prefixSampleLaw_def]
  exact ((measurePreserving_prodAssoc (seedMeasure T) (Measure.pi fun _ : Fin n ↦ roundLaw P)
    (Measure.pi fun _ : Fin (T - n) ↦ P.covariateLaw)).symm MeasurableEquiv.prodAssoc).map_eq

/-- Step 3 Le Cam two-point lower bound inside micro-ball `(k_lay, j)` on the bad-batch event
`badBatchEvent cut k`. -/
theorem oracle_step3_leCam_microBall_lower_bound {d M_lay M T : ℕ} (hMT : M ≤ T)
    (S_lay : StripeLayout d M_lay) {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M_lay, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M_lay, Fin (S_lay.numCells m) → Bool) (i k_lay : Fin M_lay)
    (pol : BatchedPolicy d M T) {cut : ℕ → ℕ} (hcut0 : cut 0 = 0) (hcutM : cut M = T)
    (hcut_mono : Monotone cut) (k : Fin M) (j : Fin (S_lay.numCells k_lay)) {t : Fin T}
    (ht1 : cut k.val ≤ t.val) (ht2 : t.val < cut (k.val + 1)) :
    let PMinus :=
      S_lay.hardBandit hβ0 hL S (Function.update σ k_lay (Function.update (σ k_lay) j false)) i
    let PPlus :=
      S_lay.hardBandit hβ0 hL S (Function.update σ k_lay (Function.update (σ k_lay) j true)) i
    let μMinus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PMinus)
    let μPlus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PPlus)
    S_lay.cellWidth k_lay ^ d *
        ((1 / 2 : ℝ) * (μPlus.real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
            μMinus.real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1}) -
          √((cut k.val : ℝ) * S_lay.cellWidth k_lay ^ (2 * β + d))) ≤
      μPlus.real {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
          ((runPolicy pol p.1 p.2).2 t).2.1 ≠ true ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
        μMinus.real {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
          ((runPolicy pol p.1 p.2).2 t).2.1 ≠ false ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} := by
  intro PMinus PPlus μMinus μPlus; let n : ℕ := cut k.val
  have hnT : n ≤ T := (hcut_mono (Nat.le_of_lt k.isLt)).trans hcutM.le
  let Pfx := Fin n → (Fin d → ℝ) × ℝ × ℝ; let Sfx := Fin (T - n) → Fin d → ℝ
  let ψ : PolicySeed T × SampleSpace d T → (PolicySeed T × Pfx) × Sfx :=
    fun p ↦ ((p.1, (oSplitSample n hnT p.2).1), (oSplitSample n hnT p.2).2)
  have hψ_meas : Measurable ψ :=
    (measurable_fst.prodMk ((measurable_oSplitSample n hnT).fst.comp measurable_snd)).prodMk
      ((measurable_oSplitSample n hnT).snd.comp measurable_snd)
  let μ' := prefixSampleLaw PMinus T n; let ν' := prefixSampleLaw PPlus T n
  let ρ : Measure Sfx := Measure.pi fun _ : Fin (T - n) ↦ S_lay.hardCovariateLaw
  let A₀ : Set (PolicySeed T × Pfx) :=
    {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix n q.2)).1}
  have hA₀_meas : MeasurableSet A₀ := (measurableSet_badBatchEvent_grid cut k).preimage
    (measurable_fst.comp ((measurable_runPolicy pol).comp
      (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
  let s₀ : Fin (T - n) := ⟨t.val - n, by omega⟩
  let E_X : Set Sfx := {xs | xs s₀ ∈ S_lay.microBall k_lay j}
  have hEX_meas : MeasurableSet E_X :=
    (S_lay.measurableSet_microBall k_lay j).preimage (measurable_pi_apply s₀)
  let splice : Pfx → Sfx → SampleSpace d T := fun ωp xs ↦ oJoinSample (ωp, fun s ↦ (xs s, 0, 0))
  let harm : (PolicySeed T × Pfx) × Sfx → Bool :=
    fun r ↦ ((runPolicy pol r.1.1 (splice r.1.2 r.2)).2 t).2.1
  have harm_meas : Measurable harm :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_snd.comp
      ((measurable_runPolicy pol).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_oJoinSample n T).comp ((measurable_snd.comp measurable_fst).prodMk
          ((Measurable.of_eval fun s ↦ (measurable_pi_apply s).prodMk measurable_const).comp
            measurable_snd))))))))
  let C : Bool → Sfx → Set (PolicySeed T × Pfx) := fun b xs ↦ {q | q ∈ A₀ ∧ harm (q, xs) ≠ b}
  have hC_meas (b : Bool) (xs : Sfx) : MeasurableSet (C b xs) := hA₀_meas.inter
    ((measurableSet_eq_fun (harm_meas.comp (measurable_prodMk_right (y := xs)))
      (measurable_const : Measurable fun _ ↦ b)).compl)
  have hmap (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map ψ =
        (prefixSampleLaw P T n).prod ρ := by
    have := map_fullMeasure_oSplit P n hnT; rwa [hP] at this
  have hpre_bad (p : PolicySeed T × SampleSpace d T) :
      badBatchEvent cut k (runPolicy pol p.1 p.2).1 ↔ ψ p ∈ A₀ ×ˢ Set.univ := by
    simp only [Set.mem_prod, Set.mem_univ, and_true, A₀, Set.mem_ofPred_eq, ψ]
    exact badBatchEvent_prefix_iff hMT pol hcut_mono k p.1
      fun s hs ↦ by rw [extendPrefix_apply_lt n _ hs]; rfl
  have hbad_eq (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} = (prefixSampleLaw P T n).real A₀ := by
    rw [show {p : PolicySeed T × SampleSpace d T | badBatchEvent cut k (runPolicy pol p.1 p.2).1} =
        ψ ⁻¹' (A₀ ×ˢ Set.univ) from Set.ext hpre_bad, measureReal_def,
      ← Measure.map_apply hψ_meas (hA₀_meas.prod MeasurableSet.univ), hmap P hP, Measure.prod_prod,
      measure_univ, mul_one, ← measureReal_def]
  have harm_agree (p : PolicySeed T × SampleSpace d T)
      (hbad : badBatchEvent cut k (runPolicy pol p.1 p.2).1) :
      harm (ψ p) = ((runPolicy pol p.1 p.2).2 t).2.1 := by
    let ω₁ := p.2; let ω₂ := splice (ψ p).1.2 (ψ p).2
    have hagree : ∀ s : Fin T, s.val < n → ω₂ s = ω₁ s := fun s hs ↦ by
      dsimp only [ω₁, ω₂, splice, oJoinSample, ψ, oSplitSample]; simp [hs]
    have hcov : (fun s ↦ (ω₂ s).1) = (fun s ↦ (ω₁ s).1) := funext fun s ↦ by
      dsimp only [ω₁, ω₂, splice, oJoinSample, ψ, oSplitSample]
      by_cases hs : s.val < n
      · simp only [hs, ↓reduceDIte, Fin.eta]
      · simp only [hs, ↓reduceDIte]
        exact congrArg (fun x : Fin T ↦ (p.2 x).1)
          (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hs)))
    have hbad₂ := (badBatchEvent_prefix_iff hMT pol hcut_mono k p.1
      fun s hs ↦ (hagree s hs).symm).mp hbad
    have hb₁ := badBatchEvent_mem_batch_bounds hbad (runPolicy_grid_zero pol p.1 ω₁) hcut0
    have hb₂ := badBatchEvent_mem_batch_bounds hbad₂ (runPolicy_grid_zero pol p.1 ω₂) hcut0
    change ((runPolicy pol p.1 ω₂).2 t).2.1 = ((runPolicy pol p.1 ω₁).2 t).2.1
    rw [runPolicy_arm_eq hMT pol p.1 ω₂ k (hb₂.1.trans ht1) (lt_of_lt_of_le ht2 hb₂.2.1),
      runPolicy_arm_eq hMT pol p.1 ω₁ k (hb₁.1.trans ht1) (lt_of_lt_of_le ht2 hb₁.2.1), hcov]
    congr 1; exact maskObs_runPolicy_eq_of_prefix hMT pol n p.1 hagree k hb₂.1
  have h_decomp (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) (b : Bool) :
      let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
      let f := fun xs ↦ E_X.indicator (fun xs ↦ (prefixSampleLaw P T n).real (C b xs)) xs
      μ.real {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ∧
          badBatchEvent cut k (runPolicy pol p.1 p.2).1} = ∫ xs, f xs ∂ρ ∧ Integrable f ρ := by
    intro μ f; let B := (Prod.snd ⁻¹' E_X) ∩ ((Prod.fst ⁻¹' A₀) ∩ {r | harm r ≠ b})
    have hB : MeasurableSet B := (hEX_meas.preimage measurable_snd).inter
      ((hA₀_meas.preimage measurable_fst).inter
        (measurableSet_eq_fun harm_meas (measurable_const : Measurable fun _ ↦ b)).compl)
    have hpre : {p : PolicySeed T × SampleSpace d T | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
        ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ∧
        badBatchEvent cut k (runPolicy pol p.1 p.2).1} = ψ ⁻¹' B := Set.ext fun p ↦ by
      have hx : (ψ p).2 s₀ = (p.2 t).1 :=
        congrArg (fun x : Fin T ↦ (p.2 x).1) (Fin.ext (Nat.add_sub_cancel' ht1))
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_inter_iff, E_X, ← hx]
      exact ⟨fun ⟨hx', _, hbad⟩ ↦ ⟨hx', (Set.mem_prod.mp ((hpre_bad p).mp hbad)).1,
          by rwa [harm_agree p hbad]⟩,
        fun ⟨hx', hA, _⟩ ↦ let hbad := (hpre_bad p).mpr ⟨hA, trivial⟩
          ⟨hx', by rwa [← harm_agree p hbad], hbad⟩⟩
    have hint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) ((prefixSampleLaw P T n).prod ρ) :=
      (integrable_const (1 : ℝ)).indicator hB
    have hsect (xs : Sfx) :
        ∫ q, B.indicator (fun _ ↦ (1 : ℝ)) (q, xs) ∂prefixSampleLaw P T n = f xs := by
      change ∫ q, ((fun q ↦ (q, xs)) ⁻¹' B).indicator 1 q ∂prefixSampleLaw P T n = f xs
      rw [integral_indicator_one (hB.preimage measurable_prodMk_right)]
      dsimp only [f]; by_cases hxs : xs ∈ E_X
      · rw [Set.indicator_of_mem hxs]; congr 1
        exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hxs, h.1, h.2⟩⟩
      · rw [Set.indicator_of_notMem hxs, show (fun q ↦ (q, xs)) ⁻¹' B = ∅ from
          Set.ext fun _ ↦ ⟨fun h ↦ hxs h.1, False.elim⟩, measureReal_empty]
    refine ⟨?_, hint.integral_prod_right.congr (Filter.Eventually.of_forall hsect)⟩
    rw [hpre, measureReal_def, ← Measure.map_apply hψ_meas hB, hmap P hP, ← measureReal_def,
      ← integral_indicator_one hB]
    change ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂(prefixSampleLaw P T n).prod ρ = _
    rw [integral_prod_symm _ hint]; exact integral_congr_ae (Filter.Eventually.of_forall hsect)
  rcases h_decomp PPlus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) true with ⟨hBPlus, hf₁⟩
  rcases h_decomp PMinus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) false with ⟨hBMinus, hf₂⟩
  have hpt (xs : Sfx) : (1 / 2 : ℝ) * (ν'.real A₀ + μ'.real A₀) - probTvDist μ' ν' ≤
      ν'.real (C true xs) + μ'.real (C false xs) := by
    have hunion : C true xs ∪ C false xs = A₀ := Set.ext fun q ↦ by
      simp only [Set.mem_union, C, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by cases harm (q, xs) <;> simp [h]⟩
    have hdisj : Disjoint (C true xs) (C false xs) := Set.disjoint_left.2 fun q h1 h2 ↦ by
      cases h : harm (q, xs) <;> simp [C, h] at h1 h2
    have hsum (m : Measure _) [IsFiniteMeasure m] : m.real (C true xs) + m.real (C false xs) =
        m.real A₀ := by rw [← measureReal_union hdisj (hC_meas false xs), hunion]
    linarith [abs_le.1 (abs_measureReal_sub_le_probTvDist μ' ν' (hC_meas true xs)),
      abs_le.1 (abs_measureReal_sub_le_probTvDist μ' ν' (hC_meas false xs)), hsum μ', hsum ν']
  let c : ℝ := (1 / 2 : ℝ) * (ν'.real A₀ + μ'.real A₀) - probTvDist μ' ν'
  have hEX_mass : ρ.real E_X = S_lay.cellWidth k_lay ^ d := by
    have hmp := (measurePreserving_eval (fun _ : Fin (T - n) ↦ S_lay.hardCovariateLaw)
      s₀).measure_preimage (S_lay.measurableSet_microBall k_lay j).nullMeasurableSet
    rw [measureReal_def, show (Function.eval s₀) ⁻¹' S_lay.microBall k_lay j = E_X from rfl] at *
    dsimp only [ρ]; rw [hmp, ← measureReal_def, S_lay.hardCovariateLaw_real_microBall k_lay j]
  have hle_int : S_lay.cellWidth k_lay ^ d * c ≤
      ∫ xs, E_X.indicator (fun xs ↦ ν'.real (C true xs)) xs ∂ρ +
        ∫ xs, E_X.indicator (fun xs ↦ μ'.real (C false xs)) xs ∂ρ := by
    rw [← integral_add hf₁ hf₂]
    calc S_lay.cellWidth k_lay ^ d * c = ρ.real E_X * c := by rw [hEX_mass]
      _ = ∫ xs, E_X.indicator (fun _ ↦ c) xs ∂ρ := by
          rw [integral_indicator_const c hEX_meas, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const c).indicator hEX_meas) (hf₁.add hf₂) fun xs ↦ by
          dsimp only [Pi.add_apply]; by_cases hxs : xs ∈ E_X
          · simp only [Set.indicator_of_mem hxs]; exact hpt xs
          · simp [Set.indicator_of_notMem hxs]
  have htv_le := probTvDist_prefixSampleLaw_hardBandit_le S_lay hβ0 hL S σ i k_lay j T n
  rw [hBPlus, hBMinus, hbad_eq PPlus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i),
    hbad_eq PMinus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i)]
  exact (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith)
    (pow_nonneg (S_lay.cellWidth_pos k_lay).le d)).trans hle_int

private theorem batchGamma_pos_lt_one_and_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) :
    batchGamma d β α ∈ Set.Icc (gMin d β) (gMax d β) ∧
      0 < batchGamma d β α ∧ batchGamma d β α < 1 := by
  have hγ_mem := batchGamma_mem_Icc hd hβ0 hβ1 hα_top hα_le
  exact ⟨hγ_mem, lt_of_lt_of_le (gMin_pos hd hβ0) hγ_mem.1,
    lt_of_le_of_lt hγ_mem.2 (gMax_lt_one hd hβ0)⟩

private theorem finite_lower_of_stripeLayout {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β)
    {pol : BatchedPolicy d M T} {a : ℕ → ℝ} {cut : ℕ → ℕ}
    (hcut0 : cut 0 = 0) (hcutM : cut M = T) (hcut_mono : Monotone cut)
    (hcut_le_a : ∀ k < M, (cut k : ℝ) ≤ a k)
    (hcut_sub : ∀ k < M, (1 / 2 : ℝ) * a (k + 1) ≤ ((cut (k + 1) - cut k : ℕ) : ℝ))
    (ha_pos : ∀ k, 0 < a k)
    (ha_comb : ∀ kStar : Fin M, a (kStar.val + 1) * (a kStar.val) ^ (-batchGamma d β α) =
      (T : ℝ) ^ oracleExponent d M β α)
    (S_lay : StripeLayout d (M + 1)) (hbdd : HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh)
    (hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩)
    (hw_geom : ∀ m₁ m₂ : Fin (M + 1), 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁)
    (hZ_lb : ∀ m : Fin (M + 1), 1 ≤ m.val →
      ((4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d ≤ (S_lay.numCells m : ℝ)))
    (hw_ub : ∀ kStar : Fin M, 1 ≤ kStar.val →
      S_lay.cellWidth ⟨kStar.val + 1, by omega⟩ ≤
        ((4 * (M : ℝ) ^ 2 * a kStar.val) ^ (1 / (2 * β + (d : ℝ))))⁻¹)
    {c_w : ℝ} (hcw_pos : 0 < c_w) (hcw_le1 : c_w ≤ 1)
    (hw_lb : ∀ kStar : Fin M, c_w *
        ((4 * (M : ℝ) ^ 2 * a kStar.val) ^ (1 / (2 * β + (d : ℝ))))⁻¹ ≤
      S_lay.cellWidth ⟨kStar.val + 1, by omega⟩) :
    let D : ℝ := 2 * β + (d : ℝ)
    ((1 / 64 : ℝ) * bumpConst β L * c_w ^ D * (4 : ℝ) ^ (-D)) *
        (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) := by
  intro D
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let γ := batchGamma d β α
  obtain ⟨_, hγ_pos, hγ_lt1⟩ := batchGamma_pos_lt_one_and_mem hd hβ0 hβ1 hα_top hα_le
  let base : ℕ → ℝ := fun k ↦ (4 * (M : ℝ) ^ 2 * a k) ^ (1 / D)
  have hbase_pos : ∀ k, 0 < base k := fun k ↦ by
    have hk := ha_pos k
    exact Real.rpow_pos_of_pos (by positivity) _
  let s : Fin (M + 1) → ℕ := fun m ↦
    Nat.ceil ((4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - α.toReal * β))
  have hs_le : ∀ m : Fin (M + 1), 1 ≤ m.val → s m ≤ S_lay.numCells m := fun m hm ↦ by
    refine Nat.ceil_le.mpr ?_
    have hw_pos : 0 < S_lay.cellWidth m := S_lay.cellWidth_pos m
    have hwinv_ge1 : 1 ≤ (S_lay.cellWidth m)⁻¹ :=
      one_le_inv₀ hw_pos |>.mpr (S_lay.cellWidth_le_one m)
    have hexp_le : (d : ℝ) - α.toReal * β ≤ (d : ℝ) := by
      have : 0 ≤ α.toReal * β := mul_nonneg ENNReal.toReal_nonneg hβ0.le
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hwinv_ge1 hexp_le
    rw [Real.rpow_natCast] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (hZ_lb m hm)
  have hex_S : ∀ m : Fin (M + 1), ∃ Sm : Finset (Fin (S_lay.numCells m)),
      (1 ≤ m.val → Sm.card = s m) ∧ (m.val = 0 → Sm = ∅) := fun m ↦ by
    by_cases hm : 1 ≤ m.val
    · obtain ⟨Sm, _, hSm⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (S_lay.numCells m))))
        (by simpa using hs_le m hm)
      exact ⟨Sm, fun _ ↦ hSm, fun h0 ↦ absurd h0 (by omega)⟩
    · exact ⟨∅, fun h ↦ absurd h hm, fun _ ↦ rfl⟩
  let S : ∀ m : Fin (M + 1), Finset (Fin (S_lay.numCells m)) := fun m ↦ Classical.choose (hex_S m)
  have hS_card_eq : ∀ m : Fin (M + 1), 1 ≤ m.val → (S m).card = s m :=
    fun m hm ↦ (Classical.choose_spec (hex_S m)).1 hm
  have hS_card : ∀ m : Fin (M + 1), 1 ≤ m.val →
      ((S m).card : ℝ) ≤
        ((M + 1 : ℕ) : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - α.toReal * β) + 1 :=
    fun m hm ↦ by
      rw [hS_card_eq m hm]
      have hceil := (Nat.ceil_lt_add_one (a := (4 * ((M + 1 : ℕ) : ℝ))⁻¹ *
        (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - α.toReal * β))
        (mul_nonneg (by positivity)
          (Real.rpow_nonneg (inv_nonneg.mpr (S_lay.cellWidth_pos m).le) _))).le
      have hquad : (4 * ((M + 1 : ℕ) : ℝ))⁻¹ ≤ ((M + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by
          have : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      have hmul := mul_le_mul_of_nonneg_right hquad
        (Real.rpow_nonneg (inv_nonneg.mpr (S_lay.cellWidth_pos m).le) ((d : ℝ) - α.toReal * β))
      linarith
  let last : Fin (M + 1) := ⟨M, by omega⟩
  let αVec : Fin (M + 1) → ℝ≥0∞ := fun m ↦ if m.val = 0 then ⊤ else α
  have hlast : αVec last = α := by
    dsimp [αVec, last]; exact ite_eq_right_iff.mpr fun h0 : M = 0 ↦ by omega
  have hP_mem : ∀ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool,
      S_lay.hardBandit hβ0 hL S σ last ∈ envClass d β L cLow cHigh δ₀ D₀ α := fun σ ↦ by
    rw [← hlast]
    exact S_lay.hardBandit_mem_envClass (by omega) hβ0 hβ1 hL hbdd hδ₀ hgap0 hD₀ αVec
      (by simp [αVec])
      (fun m hm1 ↦ by
        simp only [αVec, show m.val ≠ 0 by omega, ↓reduceIte]; exact ⟨hα_top, hα_le⟩)
      (fun m₁ m₂ hm1 _ ↦ by
        simp only [αVec, show m₁.val ≠ 0 by omega, show m₂.val ≠ 0 by omega, ↓reduceIte, le_rfl])
      hw_geom S
      (fun m hm1 ↦ by
        simp only [αVec, show m.val ≠ 0 by omega, ↓reduceIte]; exact hS_card m hm1)
      σ last
  let N_card : ℕ := Fintype.card (∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool)
  have hN_pos : (0 : ℝ) < N_card := Nat.cast_pos.mpr Fintype.card_pos
  let supR := sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α)
  have hbdd_sup := sSup_expectedRegret_bddAbove β L cLow cHigh δ₀ D₀ α pol
  have hsum_sup : ∑ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool,
      expectedRegret (S_lay.hardBandit hβ0 hL S σ last) pol ≤ (N_card : ℝ) * supR := by
    calc _ ≤ ∑ _σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool, supR :=
          Finset.sum_le_sum fun σ _ ↦ le_csSup hbdd_sup ⟨_, hP_mem σ, rfl⟩
      _ = (N_card : ℝ) * supR := by simp [N_card]
  let A_prob : Fin M → ℝ := fun k ↦
    ∑ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool,
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
        roundLaw (S_lay.hardBandit hβ0 hL S σ last))).real
        {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1}
  have hsum_A : ∑ k : Fin M, A_prob k = (N_card : ℝ) := by
    dsimp only [A_prob]
    rw [Finset.sum_comm]
    calc ∑ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool,
          ∑ k : Fin M, ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
            roundLaw (S_lay.hardBandit hβ0 hL S σ last))).real
            {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1}
        = ∑ _σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool, (1 : ℝ) :=
          Finset.sum_congr rfl fun σ _ ↦
            sum_measureReal_badBatchEvent_eq_one (by omega) pol hcutM.le _
      _ = (N_card : ℝ) := by simp [N_card]
  have hex_k : ∃ kStar : Fin M, (N_card : ℝ) / (M : ℝ) ≤ A_prob kStar := by
    by_contra hlt; push Not at hlt
    have h1 : ∑ k : Fin M, A_prob k < ∑ _k : Fin M, (N_card : ℝ) / (M : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦ hlt k
    have h2 : ∑ _k : Fin M, (N_card : ℝ) / (M : ℝ) = (N_card : ℝ) := by
      simp [mul_div_cancel₀ _ hM_pos.ne']
    linarith
  rcases hex_k with ⟨kStar, hkStar⟩
  let k_lay : Fin (M + 1) := ⟨kStar.val + 1, by omega⟩
  have hk_le_last : k_lay ≤ last := Fin.mk_le_mk.mpr (by omega)
  let TSet : Finset (Fin T) :=
    Finset.univ.filter fun t : Fin T ↦ cut kStar.val ≤ t.val ∧ t.val < cut (kStar.val + 1)
  have hTSet_card : TSet.card = cut (kStar.val + 1) - cut kStar.val := by
    have hle_T : cut (kStar.val + 1) ≤ T := by
      rw [← hcutM]; exact hcut_mono (by omega)
    have hle_sub : cut kStar.val ≤ cut (kStar.val + 1) := hcut_mono (Nat.le_succ _)
    let e : Fin (cut (kStar.val + 1) - cut kStar.val) ≃ TSet :=
      ⟨fun r ↦
        have hr := r.isLt
        have hk_lt := kStar.isLt
        ⟨⟨cut kStar.val + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩,
       fun t ↦ ⟨t.1.val - cut kStar.val, by
          have ht := (Finset.mem_filter.mp t.2).2; omega⟩,
       fun r ↦ Fin.ext (by simp),
       fun t ↦ Subtype.ext (Fin.ext (by
          have ht := (Finset.mem_filter.mp t.2).2; dsimp; omega))⟩
    rw [← Fintype.card_coe, Fintype.card_congr e.symm, Fintype.card_fin]
  have ha_p : 0 < a kStar.val := ha_pos kStar.val
  have ha_nn : 0 ≤ a kStar.val := ha_p.le
  have hTV_k : √((cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ D) ≤ 1 / (2 * (M : ℝ)) := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le kStar.val) with hk0 | hkpos
    · rw [← hk0, hcut0, Nat.cast_zero, zero_mul, Real.sqrt_zero]; positivity
    · have hw_le : S_lay.cellWidth k_lay ≤ (base kStar.val)⁻¹ := hw_ub kStar hkpos
      have hpow_le : S_lay.cellWidth k_lay ^ D ≤ (base kStar.val) ^ (-D) := by
        calc S_lay.cellWidth k_lay ^ D
            ≤ ((base kStar.val)⁻¹) ^ D :=
              Real.rpow_le_rpow (S_lay.cellWidth_pos k_lay).le hw_le hD_pos.le
          _ = (base kStar.val) ^ (-D) := by
              rw [Real.inv_rpow (hbase_pos _).le, Real.rpow_neg (hbase_pos _).le]
      have hbase_pow : (base kStar.val) ^ (-D) = (4 * (M : ℝ) ^ 2 * a kStar.val)⁻¹ := by
        dsimp [base]
        rw [← Real.rpow_mul (by positivity), show (1 / D) * -D = -1 by field_simp [hD_pos.ne'],
          Real.rpow_neg_one]
      have hcut_a : (cut kStar.val : ℝ) ≤ a kStar.val := hcut_le_a kStar.val kStar.isLt
      have hmul_le : (cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ D ≤ 1 / (2 * (M : ℝ)) ^ 2 := by
        calc (cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ D
            ≤ a kStar.val * (4 * (M : ℝ) ^ 2 * a kStar.val)⁻¹ :=
              mul_le_mul hcut_a (hpow_le.trans_eq hbase_pow)
                (Real.rpow_nonneg (S_lay.cellWidth_pos k_lay).le _) ha_nn
          _ = 1 / (2 * (M : ℝ)) ^ 2 := by
              field_simp [ha_p.ne', hM_pos.ne']; ring
      have hsq := Real.sqrt_le_sqrt hmul_le
      rwa [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div] at hsq
  let regTerm : (∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool) →
      Fin T → Fin (S_lay.numCells k_lay) → ℝ := fun σ t j ↦
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
      roundLaw (S_lay.hardBandit hβ0 hL S σ last))).real
      {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ k_lay j ∧
        badBatchEvent cut kStar (runPolicy pol p.1 p.2).1}
  have hreg_σ : ∀ σ, S_lay.stripeDelta β L k_lay * ∑ t ∈ TSet, ∑ j ∈ S k_lay, regTerm σ t j ≤
      expectedRegret (S_lay.hardBandit hβ0 hL S σ last) pol := fun σ ↦
    hardBandit_regret_ge_microBalls S_lay hβ0 hL S σ last pol k_lay hk_le_last TSet
      (fun t j ↦ {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
        ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ k_lay j ∧
        badBatchEvent cut kStar (runPolicy pol p.1 p.2).1})
      (fun t _ j _ ↦ by
        have hx : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.2 t).1 :=
          measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
        have ha : Measurable fun p : PolicySeed T × SampleSpace d T ↦
            ((runPolicy pol p.1 p.2).2 t).2.1 :=
          measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
            (measurable_snd.comp (measurable_runPolicy pol))))
        have hb : Measurable fun p : PolicySeed T × SampleSpace d T ↦
            (runPolicy pol p.1 p.2).1 :=
          measurable_fst.comp (measurable_runPolicy pol)
        exact (hx (S_lay.measurableSet_microBall k_lay j)).inter
          ((measurableSet_eq_fun ha measurable_const).compl.inter
            (hb (measurableSet_badBatchEvent_grid cut kStar))))
      (fun _ _ _ _ p hp ↦ ⟨hp.1, hp.2.1⟩)
  have hpair_avg : ∀ t ∈ TSet, ∀ j ∈ S k_lay,
      (N_card : ℝ) * ((1 / (4 * (M : ℝ))) * S_lay.cellWidth k_lay ^ d) ≤
        ∑ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool, regTerm σ t j :=
    fun t ht j _ ↦ by
      have ht_bnd := (Finset.mem_filter.mp ht).2
      have havg := sum_sign_avg_sigma S_lay.numCells k_lay j (fun σ ↦ regTerm σ t j)
      have hpt : ∀ σ : ∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool,
          S_lay.cellWidth k_lay ^ d *
              ((1 / 2 : ℝ) *
                (((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
                  (S_lay.hardBandit hβ0 hL S (Function.update σ k_lay
                    (Function.update (σ k_lay) j true)) last))).real
                    {p | badBatchEvent cut kStar (runPolicy pol p.1 p.2).1} +
                 ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
                  (S_lay.hardBandit hβ0 hL S (Function.update σ k_lay
                    (Function.update (σ k_lay) j false)) last))).real
                    {p | badBatchEvent cut kStar (runPolicy pol p.1 p.2).1}) -
                √((cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ (2 * β + d))) ≤
            regTerm (Function.update σ k_lay (Function.update (σ k_lay) j false)) t j +
            regTerm (Function.update σ k_lay (Function.update (σ k_lay) j true)) t j :=
        fun σ ↦ by
          have hlc := oracle_step3_leCam_microBall_lower_bound hMT S_lay hβ0 hL S σ last k_lay
            pol hcut0 hcutM hcut_mono kStar j ht_bnd.1 ht_bnd.2
          dsimp only at hlc
          have hf_eq : regTerm (Function.update σ k_lay (Function.update (σ k_lay) j false)) t j =
              ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
                (S_lay.hardBandit hβ0 hL S (Function.update σ k_lay
                  (Function.update (σ k_lay) j false)) last))).real
                {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
                  ((runPolicy pol p.1 p.2).2 t).2.1 ≠ false ∧
                  badBatchEvent cut kStar (runPolicy pol p.1 p.2).1} := by
            dsimp only [regTerm]; simp
          have ht_eq : regTerm (Function.update σ k_lay (Function.update (σ k_lay) j true)) t j =
              ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
                (S_lay.hardBandit hβ0 hL S (Function.update σ k_lay
                  (Function.update (σ k_lay) j true)) last))).real
                {p | (p.2 t).1 ∈ S_lay.microBall k_lay j ∧
                  ((runPolicy pol p.1 p.2).2 t).2.1 ≠ true ∧
                  badBatchEvent cut kStar (runPolicy pol p.1 p.2).1} := by
            dsimp only [regTerm]; simp
          rw [hf_eq, ht_eq]; linarith
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦ hpt σ
      let Fbad : (∀ m : Fin (M + 1), Fin (S_lay.numCells m) → Bool) → ℝ := fun σ ↦
        ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
          roundLaw (S_lay.hardBandit hβ0 hL S σ last))).real
          {p | badBatchEvent cut kStar (runPolicy pol p.1 p.2).1}
      have havg_bad := sum_sign_avg_sigma S_lay.numCells k_lay j Fbad
      have hsum_bad : ∑ σ, (Fbad (Function.update σ k_lay (Function.update (σ k_lay) j true)) +
          Fbad (Function.update σ k_lay (Function.update (σ k_lay) j false))) =
          2 * A_prob kStar := by
        rw [show (∑ σ, (Fbad (Function.update σ k_lay (Function.update (σ k_lay) j true)) +
            Fbad (Function.update σ k_lay (Function.update (σ k_lay) j false)))) =
            ∑ σ, (Fbad (Function.update σ k_lay (Function.update (σ k_lay) j false)) +
            Fbad (Function.update σ k_lay (Function.update (σ k_lay) j true))) from
          Finset.sum_congr rfl fun _ _ ↦ add_comm _ _, ← havg_bad]
      have hsqrt_D : √((cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ (2 * β + d)) =
          √((cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ D) := by congr 2
      rw [Finset.sum_add_distrib] at hsum_pt havg
      have hsum_lhs : S_lay.cellWidth k_lay ^ d * ((N_card : ℝ) * (1 / (2 * (M : ℝ)))) ≤
          ∑ σ, S_lay.cellWidth k_lay ^ d *
            ((1 / 2 : ℝ) * (Fbad (Function.update σ k_lay (Function.update (σ k_lay) j true)) +
              Fbad (Function.update σ k_lay (Function.update (σ k_lay) j false))) -
              √((cut kStar.val : ℝ) * S_lay.cellWidth k_lay ^ (2 * β + d))) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_bad,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsqrt_D]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (S_lay.cellWidth_pos k_lay).le d)
        have h1 : (N_card : ℝ) / (M : ℝ) - (N_card : ℝ) * (1 / (2 * (M : ℝ))) =
            (N_card : ℝ) * (1 / (2 * (M : ℝ))) := by field_simp [hM_pos.ne']; ring
        linarith [hkStar, hTV_k, mul_le_mul_of_nonneg_left hTV_k (Nat.cast_nonneg N_card)]
      have h2eq : S_lay.cellWidth k_lay ^ d * ((N_card : ℝ) * (1 / (2 * (M : ℝ)))) =
          2 * ((N_card : ℝ) * ((1 / (4 * (M : ℝ))) * S_lay.cellWidth k_lay ^ d)) := by
        field_simp [hM_pos.ne']; ring
      linarith [hsum_lhs, hsum_pt, havg, h2eq]
  have hsum_reg : (N_card : ℝ) * (S_lay.stripeDelta β L k_lay *
      ((TSet.card : ℝ) * ((S k_lay).card : ℝ) * (1 / (4 * (M : ℝ))) *
        S_lay.cellWidth k_lay ^ d)) ≤
      ∑ σ, expectedRegret (S_lay.hardBandit hβ0 hL S σ last) pol := by
    calc (N_card : ℝ) * (S_lay.stripeDelta β L k_lay *
            ((TSet.card : ℝ) * ((S k_lay).card : ℝ) * (1 / (4 * (M : ℝ))) *
              S_lay.cellWidth k_lay ^ d))
        = S_lay.stripeDelta β L k_lay * ∑ _t ∈ TSet, ∑ _j ∈ S k_lay,
            ((N_card : ℝ) * ((1 / (4 * (M : ℝ))) * S_lay.cellWidth k_lay ^ d)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ S_lay.stripeDelta β L k_lay * ∑ t ∈ TSet, ∑ j ∈ S k_lay, ∑ σ, regTerm σ t j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
              Finset.sum_le_sum fun j hj ↦ hpair_avg t ht j hj)
              (S_lay.stripeDelta_pos β hL k_lay).le
      _ = S_lay.stripeDelta β L k_lay *
            ∑ σ, ∑ t ∈ TSet, ∑ j ∈ S k_lay, regTerm σ t j := by
            congr 1
            trans ∑ t ∈ TSet, ∑ σ, ∑ j ∈ S k_lay, regTerm σ t j
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ σ, S_lay.stripeDelta β L k_lay * ∑ t ∈ TSet, ∑ j ∈ S k_lay, regTerm σ t j := by
            rw [Finset.mul_sum]
      _ ≤ ∑ σ, expectedRegret (S_lay.hardBandit hβ0 hL S σ last) pol :=
            Finset.sum_le_sum fun σ _ ↦ hreg_σ σ
  have hsup_ge : S_lay.stripeDelta β L k_lay *
      ((TSet.card : ℝ) * ((S k_lay).card : ℝ) * (1 / (4 * (M : ℝ))) *
        S_lay.cellWidth k_lay ^ d) ≤ supR :=
    le_of_mul_le_mul_left (hsum_reg.trans hsum_sup) hN_pos
  have hw_pos := S_lay.cellWidth_pos k_lay
  have hw_lb_k := hw_lb kStar
  have hS_lb : (8 * (M : ℝ))⁻¹ * (S_lay.cellWidth k_lay)⁻¹ ^ ((d : ℝ) - α.toReal * β) ≤
      ((S k_lay).card : ℝ) := by
    rw [hS_card_eq k_lay (by dsimp [k_lay]; omega)]
    have hceil : (4 * ((M + 1 : ℕ) : ℝ))⁻¹ *
        (S_lay.cellWidth k_lay)⁻¹ ^ ((d : ℝ) - α.toReal * β) ≤ (s k_lay : ℝ) := Nat.le_ceil _
    have hM_coef : (8 * (M : ℝ))⁻¹ ≤ (4 * ((M + 1 : ℕ) : ℝ))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
      linarith
    exact (mul_le_mul_of_nonneg_right hM_coef
      (Real.rpow_nonneg (inv_nonneg.mpr hw_pos.le) _)).trans hceil
  have hw_exp : S_lay.cellWidth k_lay ^ β * (S_lay.cellWidth k_lay)⁻¹ ^ ((d : ℝ) - α.toReal * β) *
      S_lay.cellWidth k_lay ^ d = S_lay.cellWidth k_lay ^ (γ * D) := by
    rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    congr 1; dsimp [γ, D]; rw [batchGamma_def]; field_simp [hD_pos.ne']; ring
  have hw_pow_lb : c_w ^ D * 4 ^ (-D) * (M : ℝ) ^ (-2 : ℝ) * (a kStar.val) ^ (-γ) ≤
      S_lay.cellWidth k_lay ^ (γ * D) := by
    have hpow := Real.rpow_le_rpow (by positivity) hw_lb_k (by positivity : 0 ≤ γ * D)
    rw [Real.mul_rpow hcw_pos.le (inv_nonneg.mpr (hbase_pos _).le),
      Real.inv_rpow (hbase_pos _).le, ← Real.rpow_neg (hbase_pos _).le] at hpow
    dsimp [base] at hpow
    rw [← Real.rpow_mul (by positivity),
      show (1 / D) * -(γ * D) = -γ by field_simp [hD_pos.ne'],
      Real.mul_rpow (by positivity) ha_nn,
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le,
      show ((2 : ℕ) : ℝ) * -γ = -(2 * γ) by ring] at hpow
    have hcw_le : c_w ^ D ≤ c_w ^ (γ * D) :=
      Real.rpow_le_rpow_of_exponent_ge hcw_pos hcw_le1
        (mul_le_of_le_one_left hD_pos.le hγ_lt1.le)
    have h4_le : (4 : ℝ) ^ (-D) ≤ (4 : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hD_pos, hγ_lt1])
    have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_le : (M : ℝ) ^ (-2 : ℝ) ≤ (M : ℝ) ^ (-(2 * γ)) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
    have ha_neg_nn : 0 ≤ (a kStar.val) ^ (-γ) := Real.rpow_nonneg ha_nn _
    calc c_w ^ D * 4 ^ (-D) * (M : ℝ) ^ (-2 : ℝ) * (a kStar.val) ^ (-γ)
        ≤ c_w ^ (γ * D) * (4 : ℝ) ^ (-γ) * (M : ℝ) ^ (-(2 * γ)) * (a kStar.val) ^ (-γ) := by
            gcongr
      _ = c_w ^ (γ * D) * ((4 : ℝ) ^ (-γ) * (M : ℝ) ^ (-(2 * γ)) * (a kStar.val) ^ (-γ)) := by
            ring
      _ ≤ _ := hpow
  have hTSet_lb : (1 / 2 : ℝ) * a (kStar.val + 1) ≤ (TSet.card : ℝ) := by
    rw [hTSet_card]; exact hcut_sub kStar.val kStar.isLt
  have hM_comb : (8 * (M : ℝ))⁻¹ * (1 / (4 * (M : ℝ))) * (M : ℝ) ^ (-2 : ℝ) =
      (1 / 32 : ℝ) * (M : ℝ) ^ (-4 : ℝ) := by
    rw [show (M : ℝ) ^ (-4 : ℝ) = ((M : ℝ) ^ (4 : ℕ))⁻¹ by
        rw [Real.rpow_neg hM_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      show (M : ℝ) ^ (-2 : ℝ) = ((M : ℝ) ^ (2 : ℕ))⁻¹ by
        rw [Real.rpow_neg hM_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    field_simp [hM_pos.ne']; ring
  have hbump_nn : 0 ≤ bumpConst β L := (bumpConst_pos β hL).le
  have ha_succ_nn : 0 ≤ a (kStar.val + 1) := (ha_pos _).le
  calc ((1 / 64 : ℝ) * bumpConst β L * c_w ^ D * (4 : ℝ) ^ (-D)) *
          (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α
      = bumpConst β L * ((1 / 2 : ℝ) * a (kStar.val + 1) *
          ((8 * (M : ℝ))⁻¹ * (1 / (4 * (M : ℝ))) *
            (c_w ^ D * (4 : ℝ) ^ (-D) * (M : ℝ) ^ (-2 : ℝ) * (a kStar.val) ^ (-γ)))) := by
          rw [← ha_comb kStar]
          calc ((1 / 64 : ℝ) * bumpConst β L * c_w ^ D * (4 : ℝ) ^ (-D)) *
                  (M : ℝ) ^ (-4 : ℝ) * (a (kStar.val + 1) * (a kStar.val) ^ (-γ))
              = bumpConst β L * ((1 / 2 : ℝ) * a (kStar.val + 1) *
                  (((1 / 32 : ℝ) * (M : ℝ) ^ (-4 : ℝ)) *
                    (c_w ^ D * (4 : ℝ) ^ (-D) * (a kStar.val) ^ (-γ)))) := by ring
            _ = _ := by rw [← hM_comb]; ring
    _ ≤ bumpConst β L * ((1 / 2 : ℝ) * a (kStar.val + 1) *
          ((8 * (M : ℝ))⁻¹ * (1 / (4 * (M : ℝ))) * S_lay.cellWidth k_lay ^ (γ * D))) := by
          gcongr
    _ = (bumpConst β L * S_lay.cellWidth k_lay ^ β) *
          (((1 / 2 : ℝ) * a (kStar.val + 1)) *
            ((8 * (M : ℝ))⁻¹ * (S_lay.cellWidth k_lay)⁻¹ ^ ((d : ℝ) - α.toReal * β)) *
            (1 / (4 * (M : ℝ))) * S_lay.cellWidth k_lay ^ d) := by
          rw [← hw_exp]; ring
    _ ≤ S_lay.stripeDelta β L k_lay *
          ((TSet.card : ℝ) * ((S k_lay).card : ℝ) * (1 / (4 * (M : ℝ))) *
            S_lay.cellWidth k_lay ^ d) := by
          rw [S_lay.stripeDelta_def]
          gcongr
    _ ≤ supR := hsup_ge

private noncomputable def oracleA (T : ℕ) (h γ : ℝ) (k : ℕ) : ℝ :=
  (T : ℝ) ^ (h * ((1 - γ ^ k) / (1 - γ)))

private noncomputable def oracleBase (M : ℕ) (D : ℝ) (T : ℕ) (h γ : ℝ) (k : ℕ) : ℝ :=
  (4 * (M : ℝ) ^ 2 * oracleA T h γ k) ^ (1 / D)

private noncomputable def oracleCut (M T : ℕ) (h γ : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k < M then Nat.floor (oracleA T h γ k) else T

private theorem oracleA_pos {T : ℕ} (hT : 1 ≤ T) (h γ : ℝ) (k : ℕ) :
    0 < oracleA T h γ k :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)) _

private theorem oracleA_ge_one {T : ℕ} (hT : 1 ≤ T) {h γ : ℝ} (hh : 0 ≤ h) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (k : ℕ) : 1 ≤ oracleA T h γ k :=
  Real.one_le_rpow (by exact_mod_cast hT)
    (mul_nonneg hh (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ0 hγ1.le)) (sub_pos.mpr hγ1).le))

private theorem oracleA_last {M T : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : oracleA T (hFun M γ) γ M = T := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hden : 1 - γ ^ M ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))).ne'
  dsimp [oracleA]; rw [hFun_def]
  have hid : (1 - γ) / (1 - γ ^ M) * ((1 - γ ^ M) / (1 - γ)) = 1 := by field_simp [h1γ, hden]
  rw [hid, Real.rpow_one]

private theorem oracleA_ratio {M T : ℕ} (hT : 1 ≤ T) {h γ D : ℝ} (hh : 0 ≤ h) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 1 ≤ D) (hBig : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (h * γ ^ (M - 1)))
    {k : ℕ} (hk : k < M) :
    64 * oracleA T h γ k ≤ oracleA T h γ (k + 1) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  have h64 : (64 : ℝ) ≤ (64 : ℝ) ^ D := by
    calc (64 : ℝ) = (64 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 64).symm
      _ ≤ (64 : ℝ) ^ D := Real.rpow_le_rpow_of_exponent_le (by norm_num) hD
  have hexp : h * ((1 - γ ^ (k + 1)) / (1 - γ)) =
      h * γ ^ k + h * ((1 - γ ^ k) / (1 - γ)) := by
    rw [pow_succ]; field_simp [h1γ]; ring
  have hpow_ge : γ ^ (M - 1) ≤ γ ^ k := pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)
  have hT_step : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (h * γ ^ k) :=
    hBig.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (mul_le_mul_of_nonneg_left hpow_ge hh))
  dsimp [oracleA]; rw [hexp, Real.rpow_add hT_pos]
  exact mul_le_mul_of_nonneg_right (h64.trans hT_step) (Real.rpow_nonneg hT_pos.le _)

private theorem oracleA_mono {M T : ℕ} (hT : 1 ≤ T) {h γ D : ℝ} (hh : 0 ≤ h) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 1 ≤ D) (hBig : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (h * γ ^ (M - 1)))
    {k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2M : k₂ ≤ M) :
    oracleA T h γ k₁ ≤ oracleA T h γ k₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  revert hk2M
  induction r with
  | zero => intro _; exact le_rfl
  | succ r ih =>
    intro hk2M
    have hstep := oracleA_ratio hT hh hγ0 hγ1 hD hBig (k := k₁ + r) (by omega)
    have hprev := ih (by omega)
    have ha_pos := oracleA_pos hT h γ (k₁ + r)
    calc oracleA T h γ k₁ ≤ oracleA T h γ (k₁ + r) := hprev
      _ ≤ 64 * oracleA T h γ (k₁ + r) := by linarith
      _ ≤ oracleA T h γ (k₁ + r + 1) := hstep
      _ = oracleA T h γ (k₁ + (r + 1)) := by rw [add_assoc]

private theorem oracleA_comb {M T : ℕ} (hT : 1 ≤ T) {γ : ℝ} (hγ1 : γ < 1)
    (kStar : Fin M) :
    oracleA T (hFun M γ) γ (kStar.val + 1) * (oracleA T (hFun M γ) γ kStar.val) ^ (-γ) =
      (T : ℝ) ^ hFun M γ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  dsimp [oracleA]; rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
  congr 1; rw [hFun_def, pow_succ]; field_simp [h1γ]; ring

private theorem oracleBase_ge_one {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) {D h γ : ℝ} (hD : 0 < D)
    (hh : 0 ≤ h) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    1 ≤ oracleBase M D T h γ k := by
  have ha := oracleA_ge_one hT hh hγ0 hγ1 k
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h4M2 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
    linarith
  have hmul : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 * oracleA T h γ k := by nlinarith
  exact Real.one_le_rpow hmul (by positivity)

private theorem oracleBase_step {M T : ℕ} (hT : 1 ≤ T) {D h γ : ℝ} (hD : 0 < D) (hh : 0 ≤ h)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hBig : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (h * γ ^ (M - 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k + 1 ≤ M) :
    64 * oracleBase M D T h γ (k - 1) ≤ oracleBase M D T h γ k := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hexp : h * ((1 - γ ^ k) / (1 - γ)) =
      h * γ ^ (k - 1) + h * ((1 - γ ^ (k - 1)) / (1 - γ)) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    field_simp [h1γ]; ring
  have hpow_ge : γ ^ (M - 1) ≤ γ ^ (k - 1) := pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)
  have hT_step : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (h * γ ^ (k - 1)) :=
    hBig.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (mul_le_mul_of_nonneg_left hpow_ge hh))
  have hmul : (64 : ℝ) ^ D * (4 * (M : ℝ) ^ 2 * oracleA T h γ (k - 1)) ≤
      4 * (M : ℝ) ^ 2 * oracleA T h γ k := by
    dsimp [oracleA]; rw [hexp, Real.rpow_add hT_pos]
    calc (64 : ℝ) ^ D * (4 * (M : ℝ) ^ 2 * (T : ℝ) ^ (h * ((1 - γ ^ (k - 1)) / (1 - γ))))
        ≤ (T : ℝ) ^ (h * γ ^ (k - 1)) *
            (4 * (M : ℝ) ^ 2 * (T : ℝ) ^ (h * ((1 - γ ^ (k - 1)) / (1 - γ)))) := by gcongr
      _ = _ := by ring
  have ha_nn : 0 ≤ oracleA T h γ (k - 1) := (oracleA_pos hT h γ (k - 1)).le
  have hp := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 1 / D)
  rw [Real.mul_rpow (by positivity) (mul_nonneg (by positivity) ha_nn),
    ← Real.rpow_mul (by norm_num), mul_one_div_cancel hD.ne', Real.rpow_one] at hp
  exact hp

private theorem oracleCut_le_oracleA {M T : ℕ} (hT : 1 ≤ T) (h γ : ℝ) {k : ℕ} (hk : k < M) :
    (oracleCut M T h γ k : ℝ) ≤ oracleA T h γ k := by
  dsimp [oracleCut]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, Nat.cast_zero]; exact (oracleA_pos hT h γ 0).le
  · simp only [hk0, hk, ↓reduceIte]; exact Nat.floor_le (oracleA_pos hT h γ k).le

private theorem oracleCut_sub {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) {γ D : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 1 ≤ D) (hBig : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (hFun M γ * γ ^ (M - 1)))
    {k : ℕ} (hk : k < M) :
    (1 / 2 : ℝ) * oracleA T (hFun M γ) γ (k + 1) ≤
      ((oracleCut M T (hFun M γ) γ (k + 1) - oracleCut M T (hFun M γ) γ k : ℕ) : ℝ) := by
  have hden : 0 < 1 - γ ^ M := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
  have hh : 0 ≤ hFun M γ := by rw [hFun_def]; exact (div_pos (sub_pos.mpr hγ1) hden).le
  have hlo := oracleCut_le_oracleA hT (hFun M γ) γ hk
  have hrat := oracleA_ratio hT hh hγ0 hγ1 hD hBig hk
  have hge1 := oracleA_ge_one hT hh hγ0.le hγ1 k
  have ha_k1_64 : 64 ≤ oracleA T (hFun M γ) γ (k + 1) := by linarith
  have hhi : oracleA T (hFun M γ) γ (k + 1) - 1 ≤ (oracleCut M T (hFun M γ) γ (k + 1) : ℝ) := by
    by_cases hk1 : k + 1 < M
    · simp only [oracleCut, Nat.add_eq_zero_iff, one_ne_zero, and_false, hk1, ↓reduceIte]
      exact (Nat.sub_one_lt_floor _).le
    · have hkeq : k + 1 = M := by omega
      simp only [oracleCut, hkeq, show M ≠ 0 by omega, lt_irrefl M, ↓reduceIte,
        oracleA_last hM hγ0 hγ1]
      linarith
  have hlt_nat : oracleCut M T (hFun M γ) γ k ≤ oracleCut M T (hFun M γ) γ (k + 1) := by
    exact_mod_cast (by linarith :
      (oracleCut M T (hFun M γ) γ k : ℝ) ≤ (oracleCut M T (hFun M γ) γ (k + 1) : ℝ))
  rw [Nat.cast_sub hlt_nat]; linarith

private theorem monotone_oracleCut {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) {γ D : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 1 ≤ D) (hBig : (64 : ℝ) ^ D ≤ (T : ℝ) ^ (hFun M γ * γ ^ (M - 1))) :
    Monotone (oracleCut M T (hFun M γ) γ) := by
  have hstep : ∀ k < M, oracleCut M T (hFun M γ) γ k < oracleCut M T (hFun M γ) γ (k + 1) :=
    fun k hk ↦ by
      have h1 := oracleCut_sub hM hT hγ0 hγ1 hD hBig hk
      have h2 := oracleA_pos hT (hFun M γ) γ (k + 1)
      have hpos : 0 < oracleCut M T (hFun M γ) γ (k + 1) - oracleCut M T (hFun M γ) γ k := by
        exact_mod_cast (by linarith :
          (0 : ℝ) < ((oracleCut M T (hFun M γ) γ (k + 1) -
            oracleCut M T (hFun M γ) γ k : ℕ) : ℝ))
      omega
  have hchain : ∀ x s, x + s ≤ M →
      oracleCut M T (hFun M γ) γ x ≤ oracleCut M T (hFun M γ) γ (x + s) := fun x s ↦ by
    induction s with
    | zero => intro _; exact le_rfl
    | succ s ih =>
      intro hs; exact (ih (by omega)).trans (hstep (x + s) (by omega)).le
  intro x y hxy
  have hM0 : M ≠ 0 := by omega
  by_cases hy : y ≤ M
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hxy; exact hchain x s hy
  · have hyT : oracleCut M T (hFun M γ) γ y = T := by
      simp only [oracleCut, show y ≠ 0 by omega, show ¬ y < M by omega, ↓reduceIte]
    rw [hyT]
    by_cases hx : x ≤ M
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hx
      have hle := hchain x s (by omega)
      rw [← hs] at hle
      simpa [oracleCut, hM0] using hle
    · simp only [oracleCut, show x ≠ 0 by omega, show ¬ x < M by omega, ↓reduceIte, le_rfl]

private theorem finite_lower_small {d M T M₀ : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) (hM0_64 : 64 ≤ M₀)
    (hSmall : (T : ℝ) ^ (hFun M (batchGamma d β α) * (batchGamma d β α) ^ (M - 1)) ≤
      (64 : ℝ) ^ (2 * β + (d : ℝ))) :
    ((1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-(2 * β + (d : ℝ)))) *
        (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
      oracleRegret d M T β L cLow cHigh δ₀ D₀ α := by
  let D : ℝ := 2 * β + (d : ℝ)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  let γ := batchGamma d β α
  have hγ_mem := batchGamma_mem_Icc hd hβ0 hβ1 hα_top hα_le
  have hγ_pos : 0 < γ := lt_of_lt_of_le (gMin_pos hd hβ0) hγ_mem.1
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_mem.2 (gMax_lt_one hd hβ0)
  let h := hFun M γ
  have hor_eq : oracleExponent d M β α = h := by
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_top]
  rw [hor_eq]
  have hdenM_pos : 0 < 1 - γ ^ M := sub_pos.mpr (pow_lt_one₀ hγ_pos.le hγ_lt1 (by omega))
  have hh_pos : 0 < h := by dsimp [h]; rw [hFun_def]; exact div_pos (sub_pos.mpr hγ_lt1) hdenM_pos
  have hon := oracleRegret_online_lower_bound hd (by omega : 1 ≤ M) hMT hβ0 hβ1 hL
    hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀ hα_top hα_le
  have hh_sub : h - (1 - γ) = h * γ ^ M := by
    dsimp [h]; rw [hFun_def]; field_simp [hdenM_pos.ne']; ring
  have hpow_γM : γ ^ M ≤ γ ^ (M - 1) :=
    pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le (Nat.sub_le M 1)
  have hT_gap : (T : ℝ) ^ (h * γ ^ M) ≤ (64 : ℝ) ^ D :=
    (Real.rpow_le_rpow_of_exponent_le hT_ge1
      (mul_le_mul_of_nonneg_left hpow_γM hh_pos.le)).trans hSmall
  have hT_split : (T : ℝ) ^ h ≤ (64 : ℝ) ^ D * (T : ℝ) ^ (1 - γ) := by
    have heq : (T : ℝ) ^ h = (T : ℝ) ^ (h * γ ^ M) * (T : ℝ) ^ (1 - γ) := by
      rw [← Real.rpow_add hT_pos, show h * γ ^ M + (1 - γ) = h by linarith]
    rw [heq]; exact mul_le_mul_of_nonneg_right hT_gap (Real.rpow_nonneg hT_pos.le _)
  have hM4 : (M : ℝ) ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by norm_num)
  have hc1_le : (1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-D) ≤
      (1 / 8 : ℝ) * bumpConst β L * (1024 : ℝ) ^ (-D) := by
    have h1024_le : (1024 : ℝ) ≤ 16 * (M₀ : ℝ) := by
      have : (64 : ℝ) ≤ M₀ := by exact_mod_cast hM0_64
      linarith
    have hpow : (16 * (M₀ : ℝ)) ^ (-D) ≤ (1024 : ℝ) ^ (-D) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) h1024_le hD_pos.le)
    have hb_nn := (bumpConst_pos β hL).le
    gcongr; norm_num
  have h1024 : (1024 : ℝ) ^ (-D) = (16 : ℝ) ^ (-D) * (64 : ℝ) ^ (-D) := by
    rw [show (1024 : ℝ) = 16 * 64 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h64_cancel : (64 : ℝ) ^ (-D) * (64 : ℝ) ^ D = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hb_nn := (bumpConst_pos β hL).le
  have hcoef_nn : 0 ≤ (1 / 8 : ℝ) * bumpConst β L * (1024 : ℝ) ^ (-D) := by positivity
  calc ((1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-D)) * (M : ℝ) ^ (-4 : ℝ) *
          (T : ℝ) ^ h
      ≤ ((1 / 8 : ℝ) * bumpConst β L * (1024 : ℝ) ^ (-D)) * 1 *
          ((64 : ℝ) ^ D * (T : ℝ) ^ (1 - γ)) :=
        mul_le_mul
          (mul_le_mul hc1_le hM4 (Real.rpow_nonneg (Nat.cast_nonneg M) _) hcoef_nn)
          hT_split (Real.rpow_nonneg hT_pos.le _) (mul_nonneg hcoef_nn zero_le_one)
    _ = ((1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-D)) *
          ((64 : ℝ) ^ (-D) * (64 : ℝ) ^ D) * (T : ℝ) ^ (1 - γ) := by rw [h1024]; ring
    _ = ((1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-(2 * β + (d : ℝ)))) *
          (T : ℝ) ^ (1 - batchGamma d β α) := by rw [h64_cancel, mul_one]
    _ ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ α := hon

private theorem finite_lower_large_bigM {d M T M₀ : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) (hM0_64 : 64 ≤ M₀)
    (hM0_prop : 16 * (M : ℝ) ≤ (64 : ℝ) ^ ((gMax d β)⁻¹ ^ (M - 1)))
    (hBig : (64 : ℝ) ^ (2 * β + (d : ℝ)) ≤
      (T : ℝ) ^ (hFun M (batchGamma d β α) * (batchGamma d β α) ^ (M - 1)))
    (pol : BatchedPolicy d M T) :
    ((1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-(2 * β + (d : ℝ)))) *
        (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) := by
  let D : ℝ := 2 * β + (d : ℝ)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hT : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let γ := batchGamma d β α
  obtain ⟨hγ_mem, hγ_pos, hγ_lt1⟩ := batchGamma_pos_lt_one_and_mem hd hβ0 hβ1 hα_top hα_le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  let h := hFun M γ
  have hdenM_pos : 0 < 1 - γ ^ M := sub_pos.mpr (pow_lt_one₀ hγ_pos.le hγ_lt1 (by omega))
  have hh_pos : 0 < h := by dsimp [h]; rw [hFun_def]; exact div_pos h1γ_pos hdenM_pos
  let a := oracleA T h γ
  let cut := oracleCut M T h γ
  let base := oracleBase M D T h γ
  have ha_pos : ∀ k, 0 < a k := fun k ↦ oracleA_pos hT h γ k
  have ha_mono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ M → a k₁ ≤ a k₂ := fun _ _ hk12 hk2M ↦
    oracleA_mono hT hh_pos.le hγ_pos hγ_lt1 hD_ge1 hBig hk12 hk2M
  have ha_comb : ∀ kStar : Fin M, a (kStar.val + 1) * (a kStar.val) ^ (-γ) =
      (T : ℝ) ^ oracleExponent d M β α := fun kStar ↦ by
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_top]
    exact oracleA_comb hT hγ_lt1 kStar
  have hcut0 : cut 0 = 0 := by simp [cut, oracleCut]
  have hcutM : cut M = T := by simp [cut, oracleCut, show M ≠ 0 by omega]
  have hcut_le_a : ∀ k < M, (cut k : ℝ) ≤ a k := fun _ hk ↦ oracleCut_le_oracleA hT h γ hk
  have hcut_sub : ∀ k < M, (1 / 2 : ℝ) * a (k + 1) ≤ ((cut (k + 1) - cut k : ℕ) : ℝ) :=
    fun _ hk ↦ oracleCut_sub (by omega) hT hγ_pos hγ_lt1 hD_ge1 hBig hk
  have hcut_mono : Monotone cut := monotone_oracleCut (by omega) hT hγ_pos hγ_lt1 hD_ge1 hBig
  have hbase_ge1 : ∀ k, 1 ≤ base k := fun k ↦
    oracleBase_ge_one (by omega) hT hD_pos hh_pos.le hγ_pos.le hγ_lt1 k
  have hbase_pos : ∀ k, 0 < base k := fun k ↦ lt_of_lt_of_le zero_lt_one (hbase_ge1 k)
  have hbase_step : ∀ k, 1 ≤ k → k + 1 ≤ M → 64 * base (k - 1) ≤ base k := fun _ hk1 hkM ↦
    oracleBase_step hT hD_pos hh_pos.le hγ_pos hγ_lt1 hBig hk1 hkM
  have hgMax_pos : 0 < gMax d β := (gMin_pos hd hβ0).trans (gMin_lt_gMax hd hβ0 hβ1)
  have h16M_base : ∀ k, 1 ≤ k → k < M → 16 * (M : ℝ) ≤ base k := fun k hk1 hkM ↦ by
    have hγ_le : γ ≤ gMax d β := hγ_mem.2
    have hinv_le : (gMax d β)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ_pos hγ_le
    have hinv_pow : (gMax d β)⁻¹ ^ (M - 1) ≤ γ⁻¹ ^ (M - 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hgMax_pos.le) hinv_le (M - 1)
    have h64_pow : (64 : ℝ) ^ ((gMax d β)⁻¹ ^ (M - 1)) ≤ (64 : ℝ) ^ (γ⁻¹ ^ (M - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_pow
    have h16M := hM0_prop.trans h64_pow
    have hpow_D : (16 * (M : ℝ)) ^ D ≤ a 1 := by
      have hp := Real.rpow_le_rpow (by positivity) h16M hD_pos.le
      rw [← Real.rpow_mul (by norm_num)] at hp
      have hT_exp : ((64 : ℝ) ^ D) ^ (γ⁻¹ ^ (M - 1)) ≤ a 1 := by
        have hT_base := Real.rpow_le_rpow (by positivity) hBig
          (by positivity : 0 ≤ γ⁻¹ ^ (M - 1))
        have hγ_inv : γ ^ (M - 1) * (γ⁻¹) ^ (M - 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
        rw [← Real.rpow_mul hT_pos.le, mul_assoc, hγ_inv, mul_one] at hT_base
        dsimp [a, oracleA]
        rw [pow_one, div_self h1γ_pos.ne', mul_one]
        exact hT_base
      exact hp.trans_eq (by rw [mul_comm _ D, Real.rpow_mul (by norm_num)]) |>.trans hT_exp
    have h16M_ak : (16 * (M : ℝ)) ^ D ≤ 4 * (M : ℝ) ^ 2 * a k := by
      have ha1k := ha_mono 1 k hk1 hkM.le
      have h4M2 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
        linarith
      calc (16 * (M : ℝ)) ^ D ≤ a 1 := hpow_D
        _ ≤ a k := ha1k
        _ = 1 * a k := (one_mul _).symm
        _ ≤ 4 * (M : ℝ) ^ 2 * a k := mul_le_mul_of_nonneg_right h4M2 (ha_pos k).le
    have hp2 := Real.rpow_le_rpow (by positivity) h16M_ak (by positivity : 0 ≤ 1 / D)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hD_pos.ne', Real.rpow_one] at hp2
    exact hp2
  let z : Fin (M + 1) → ℕ := fun m ↦
    if m.val ≤ 1 then 1 else Nat.ceil (base (m.val - 1) / (4 * ((M - 1 : ℕ) : ℝ)))
  have hz : ∀ m, 1 ≤ z m := fun m ↦ by
    dsimp [z]; split_ifs
    · exact le_rfl
    · exact Nat.ceil_pos.mpr (div_pos (hbase_pos _) (by
        have : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
        positivity))
  have hM3 : 3 ≤ M + 1 := by omega
  have hM2_eq : M + 1 - 2 = M - 1 := by omega
  let S_lay := oracleBigStripeSpec d (M + 1) hd hM3 z hz
  have hM1_pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hz_ge4 : ∀ m : Fin (M + 1), 2 ≤ m.val → 4 ≤ z m := fun m hm ↦ by
    have hm1_ge1 : 1 ≤ m.val - 1 := by omega
    have hm1_lt : m.val - 1 < M := by omega
    have h16 := h16M_base (m.val - 1) hm1_ge1 hm1_lt
    have h4_le : (4 : ℝ) ≤ base (m.val - 1) / (4 * ((M - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
      linarith
    dsimp [z]; simp only [show ¬ m.val ≤ 1 by omega, ↓reduceIte]
    exact_mod_cast h4_le.trans (Nat.le_ceil _)
  have hw1_eq : S_lay.cellWidth ⟨1, by omega⟩ = 1 / 4 := by
    rw [StripeLayout.cellWidth_def]
    dsimp [S_lay]
    rw [oracleBigStripeSpec_invWidth, oracleBigStripeSpec_subdiv]
    norm_num
  have hwm_eq : ∀ m : Fin (M + 1), 2 ≤ m.val →
      S_lay.cellWidth m = (((4 * (M - 1) : ℕ) * z m : ℕ) : ℝ)⁻¹ := fun m hm ↦ by
    rw [StripeLayout.cellWidth_def]
    dsimp [S_lay]
    rw [oracleBigStripeSpec_invWidth, oracleBigStripeSpec_subdiv, hM2_eq]
    simp only [show m.val ≠ 0 by omega, show m.val ≠ 1 by omega, show ¬ m.val ≤ 1 by omega,
      ↓reduceIte]
  have hw_geom : ∀ m₁ m₂ : Fin (M + 1), 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁ := fun m₁ m₂ hm1 hlt ↦ by
    by_cases hm1_1 : m₁.val = 1
    · have hm1_eq : m₁ = ⟨1, by omega⟩ := Fin.ext hm1_1
      rw [hm1_eq, hw1_eq, hwm_eq m₂ (by omega)]
      have hz2 : 4 ≤ z m₂ := hz_ge4 m₂ (by omega)
      have hden : 8 ≤ 4 * (M - 1) * z m₂ := by
        calc 8 ≤ 4 * 1 * 4 := by norm_num
          _ ≤ 4 * (M - 1) * z m₂ :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega : 1 ≤ M - 1)) hz2
      have hden_r : (8 : ℝ) ≤ ((4 * (M - 1) * z m₂ : ℕ) : ℝ) := by exact_mod_cast hden
      rw [show (1 / 4 : ℝ) = 2 * ((8 : ℝ))⁻¹ by norm_num]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hden_r) (by norm_num)
    · have hm1_2 : 2 ≤ m₁.val := by omega
      have hm2_2 : 2 ≤ m₂.val := by omega
      rw [hwm_eq m₁ hm1_2, hwm_eq m₂ hm2_2]
      have hz_step : ∀ k (hk2 : 2 ≤ k) (hkM : k + 1 ≤ M),
          2 * z ⟨k, by omega⟩ ≤ z ⟨k + 1, by omega⟩ :=
        fun k hk2 hkM ↦ by
          have hbr := hbase_step k (by omega) hkM
          let q : ℝ := base (k - 1) / (4 * ((M - 1 : ℕ) : ℝ))
          have hq1 : 1 ≤ q := by
            have h16 := h16M_base (k - 1) (by omega) (by omega)
            dsimp [q]; rw [le_div_iff₀ (by positivity)]
            have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
            linarith
          have hceil1 : (Nat.ceil q : ℝ) ≤ 2 * q := by
            have := Nat.ceil_lt_add_one (by linarith : 0 ≤ q)
            linarith
          have hle_r : (2 * Nat.ceil q : ℝ) ≤
              (Nat.ceil (base k / (4 * ((M - 1 : ℕ) : ℝ))) : ℝ) := by
            have hdiv : 4 * q ≤ base k / (4 * ((M - 1 : ℕ) : ℝ)) := by
              dsimp [q]; rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
              linarith [hbase_pos (k - 1)]
            calc (2 * Nat.ceil q : ℝ) ≤ 4 * q := by linarith
              _ ≤ base k / (4 * ((M - 1 : ℕ) : ℝ)) := hdiv
              _ ≤ _ := Nat.le_ceil _
          have hnat : 2 * Nat.ceil q ≤ Nat.ceil (base k / (4 * ((M - 1 : ℕ) : ℝ))) := by
            exact_mod_cast hle_r
          dsimp [z]
          simp only [show ¬ k ≤ 1 by omega, show ¬ k + 1 ≤ 1 by omega, ↓reduceIte]
          exact hnat
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hrec : ∀ s (hsM : m₁.val + 1 + s ≤ M),
          2 * z m₁ ≤ z ⟨m₁.val + 1 + s, by omega⟩ := fun s ↦ by
        induction s with
        | zero =>
          intro hsM
          have heq : (⟨m₁.val, by omega⟩ : Fin (M + 1)) = m₁ := Fin.ext rfl
          simpa only [Nat.add_zero, heq] using hz_step m₁.val hm1_2 hsM
        | succ r ih =>
          intro hsM
          have h1 := ih (by omega)
          have h2 := hz_step (m₁.val + 1 + r) (by omega) hsM
          have h2' : 2 * z ⟨m₁.val + 1 + r, by omega⟩ ≤ z ⟨m₁.val + 1 + (r + 1), by omega⟩ :=
            by simpa [add_assoc] using h2
          omega
      have hz12 : 2 * z m₁ ≤ z m₂ := by
        have hfin : (⟨m₁.val + 1 + r, by omega⟩ : Fin (M + 1)) = m₂ :=
          Fin.ext (by dsimp; omega)
        simpa [hfin] using hrec r (by omega)
      exact inv_mul_le_of_two_mul (by omega) (hz m₁) (hz m₂) hz12
  have hZ_lb : ∀ m : Fin (M + 1), 1 ≤ m.val →
      ((4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d ≤ (S_lay.numCells m : ℝ)) :=
    fun m hm ↦ by
      by_cases hm1 : m.val = 1
      · have hmeq : m = ⟨1, by omega⟩ := Fin.ext hm1
        rw [hmeq, hw1_eq, inv_div, StripeLayout.numCells_eq]
        have hinv : S_lay.invWidth ⟨1, by omega⟩ = 4 := by
          dsimp [S_lay]; rw [oracleBigStripeSpec_invWidth]; simp
        have hsub : S_lay.subdiv ⟨1, by omega⟩ = 1 := by
          dsimp [S_lay]; rw [oracleBigStripeSpec_subdiv]; simp
        simp only [hinv, hsub, mul_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h14 : (1 / 4 : ℝ) * (4 : ℝ) ^ d = (4 : ℝ) ^ (d - 1) := by
          calc (1 / 4 : ℝ) * (4 : ℝ) ^ d = (1 / 4 : ℝ) * ((4 : ℝ) * (4 : ℝ) ^ (d - 1)) := by
                rw [← pow_succ' _ (d - 1), Nat.sub_add_cancel hd]
            _ = (4 : ℝ) ^ (d - 1) := by ring
        have hcoef : (4 * ((M + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 4 := by
          rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
          linarith
        calc (4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (4 / 1) ^ d
            = (4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (4 : ℝ) ^ d := by norm_num
          _ ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ d := by gcongr
          _ = (4 : ℝ) ^ (d - 1) := h14
      · have hm2 : 2 ≤ m.val := by omega
        have hinv : S_lay.invWidth m = 4 * (M - 1) := by
          dsimp [S_lay]
          rw [oracleBigStripeSpec_invWidth, hM2_eq]
          simp only [show m.val ≠ 0 by omega, hm1, ↓reduceIte]
        have hsub : S_lay.subdiv m = z m := by
          dsimp [S_lay]
          rw [oracleBigStripeSpec_subdiv]
          simp only [show ¬ m.val ≤ 1 by omega, ↓reduceIte]
        have hZ_eq : (S_lay.numCells m : ℝ) =
            ((4 * (M - 1) : ℕ) : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d := by
          rw [StripeLayout.numCells_eq, hinv, hsub, hwm_eq m hm2, inv_inv, Nat.cast_mul,
            Nat.cast_pow]
          have h4M_pos : (0 : ℝ) < (4 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
          have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
          conv_rhs => rw [hd_eq, pow_succ']
          push_cast; field_simp [h4M_pos.ne']
        rw [hZ_eq]
        have h4M_pos : (0 : ℝ) < (4 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcoef : (4 * ((M + 1 : ℕ) : ℝ))⁻¹ ≤ ((4 * (M - 1) : ℕ) : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) h4M_pos]
          exact_mod_cast (by omega : 4 * (M - 1) ≤ 4 * (M + 1))
        exact mul_le_mul_of_nonneg_right hcoef
          (pow_nonneg (inv_nonneg.mpr (S_lay.cellWidth_pos m).le) d)
  have hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩ := by
    rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def]
    have h0 : S_lay.invWidth ⟨0, by omega⟩ = 2 := by
      dsimp [S_lay]; rw [oracleBigStripeSpec_invWidth]; simp
    have hs0 : S_lay.subdiv ⟨0, by omega⟩ = 1 := by
      dsimp [S_lay]; rw [oracleBigStripeSpec_subdiv]; simp
    rw [h0, hs0, mul_one, Nat.cast_ofNat, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    exact hδ₀_gap
  have hw_ub : ∀ kStar : Fin M, 1 ≤ kStar.val →
      S_lay.cellWidth ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ ≤ (base kStar.val)⁻¹ :=
    fun kStar hk1 ↦ by
      rw [hwm_eq ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ (by dsimp; omega), Nat.cast_mul]
      refine inv_anti₀ (hbase_pos kStar.val) ?_
      have hceil : base kStar.val / (4 * ((M - 1 : ℕ) : ℝ)) ≤
          (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) := by
        dsimp [z]; simp only [show ¬ kStar.val + 1 ≤ 1 by omega, ↓reduceIte]
        exact Nat.le_ceil _
      have hle := (div_le_iff₀' (by positivity : (0 : ℝ) < 4 * ((M - 1 : ℕ) : ℝ))).mp hceil
      push_cast at hle ⊢; exact hle
  have hw_lb : ∀ kStar : Fin M, (4 : ℝ)⁻¹ * (base kStar.val)⁻¹ ≤
      S_lay.cellWidth ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ := fun kStar ↦ by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le kStar.val) with hk0 | hk1
    · have hk_eq : (⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : Fin (M + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hk_eq, hw1_eq]
      have hb1 : (base kStar.val)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (hbase_ge1 _))
      linarith
    · rw [hwm_eq ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ (by dsimp; omega),
        Nat.cast_mul, ← mul_inv]
      have hden_pos : (0 : ℝ) < ((4 * (M - 1) : ℕ) : ℝ) *
          (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (hz _))
      refine inv_anti₀ hden_pos ?_
      have h16 := h16M_base kStar.val hk1 kStar.isLt
      have hq1 : 1 ≤ base kStar.val / (4 * ((M - 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
        linarith
      have hz_ub : (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) ≤
          2 * (base kStar.val / (4 * ((M - 1 : ℕ) : ℝ))) := by
        dsimp [z]
        simp only [show ¬ kStar.val + 1 ≤ 1 by omega, ↓reduceIte]
        have := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ base kStar.val / (4 * ((M - 1 : ℕ) : ℝ)))
        linarith
      have hmul : ((4 * (M - 1) : ℕ) : ℝ) *
            (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) ≤ 2 * base kStar.val := by
        calc ((4 * (M - 1) : ℕ) : ℝ) * (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ)
            ≤ ((4 * (M - 1) : ℕ) : ℝ) * (2 * (base kStar.val / (4 * ((M - 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hz_ub (Nat.cast_nonneg _)
          _ = 2 * base kStar.val := by
              have h4_ne : ((4 * (M - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [show ((4 * (M - 1) : ℕ) : ℝ) = 4 * ((M - 1 : ℕ) : ℝ) by push_cast; rfl]
                at h4_ne ⊢
              field_simp [h4_ne]
      linarith [hbase_pos kStar.val]
  have hfin := finite_lower_of_stripeLayout hd hM hMT hβ0 hβ1 hL hδ₀ hD₀ hα_top hα_le
    (pol := pol) hcut0 hcutM hcut_mono hcut_le_a hcut_sub ha_pos ha_comb S_lay
    (hasBoundedDensity_oracleBigStripeSpec hd hM3 z hz hcLow_pos hcLow hcHigh)
    hgap0 hw_geom hZ_lb hw_ub (c_w := 4⁻¹) (by norm_num) (by norm_num) hw_lb
  have hc1_le : (1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-D) ≤
      (1 / 64 : ℝ) * bumpConst β L * (4⁻¹ : ℝ) ^ D * (4 : ℝ) ^ (-D) := by
    have h4_eq : (4⁻¹ : ℝ) ^ D * (4 : ℝ) ^ (-D) = (16 : ℝ) ^ (-D) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h16_le : (16 * (M₀ : ℝ)) ^ (-D) ≤ (16 : ℝ) ^ (-D) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num)
        (by have : (1 : ℝ) ≤ M₀ := by exact_mod_cast (by omega : 1 ≤ M₀)
            linarith) hD_pos.le)
    have hb_nn := (bumpConst_pos β hL).le
    calc (1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-D)
        ≤ (1 / 64 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-D) := by gcongr
      _ = (1 / 64 : ℝ) * bumpConst β L * (4⁻¹ : ℝ) ^ D * (4 : ℝ) ^ (-D) := by
          rw [← h4_eq]; ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_le (by positivity))
    (Real.rpow_nonneg hT_pos.le _)).trans hfin

private theorem finite_lower_large_smallM {d M T M₀ : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) (hM0_64 : 64 ≤ M₀)
    (hMsmall : M < M₀)
    (hBig : (64 : ℝ) ^ (2 * β + (d : ℝ)) ≤
      (T : ℝ) ^ (hFun M (batchGamma d β α) * (batchGamma d β α) ^ (M - 1)))
    (pol : BatchedPolicy d M T) :
    ((1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-(2 * β + (d : ℝ)))) *
        (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) := by
  let D : ℝ := 2 * β + (d : ℝ)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hT : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let γ := batchGamma d β α
  obtain ⟨_, hγ_pos, hγ_lt1⟩ := batchGamma_pos_lt_one_and_mem hd hβ0 hβ1 hα_top hα_le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  let h := hFun M γ
  have hdenM_pos : 0 < 1 - γ ^ M := sub_pos.mpr (pow_lt_one₀ hγ_pos.le hγ_lt1 (by omega))
  have hh_pos : 0 < h := by dsimp [h]; rw [hFun_def]; exact div_pos h1γ_pos hdenM_pos
  let a := oracleA T h γ
  let cut := oracleCut M T h γ
  let base := oracleBase M D T h γ
  have ha_pos : ∀ k, 0 < a k := fun k ↦ oracleA_pos hT h γ k
  have ha_comb : ∀ kStar : Fin M, a (kStar.val + 1) * (a kStar.val) ^ (-γ) =
      (T : ℝ) ^ oracleExponent d M β α := fun kStar ↦ by
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα_top]
    exact oracleA_comb hT hγ_lt1 kStar
  have hcut0 : cut 0 = 0 := by simp [cut, oracleCut]
  have hcutM : cut M = T := by simp [cut, oracleCut, show M ≠ 0 by omega]
  have hcut_le_a : ∀ k < M, (cut k : ℝ) ≤ a k := fun _ hk ↦ oracleCut_le_oracleA hT h γ hk
  have hcut_sub : ∀ k < M, (1 / 2 : ℝ) * a (k + 1) ≤ ((cut (k + 1) - cut k : ℕ) : ℝ) :=
    fun _ hk ↦ oracleCut_sub (by omega) hT hγ_pos hγ_lt1 hD_ge1 hBig hk
  have hcut_mono : Monotone cut := monotone_oracleCut (by omega) hT hγ_pos hγ_lt1 hD_ge1 hBig
  have hbase_ge1 : ∀ k, 1 ≤ base k := fun k ↦
    oracleBase_ge_one (by omega) hT hD_pos hh_pos.le hγ_pos.le hγ_lt1 k
  have hbase_pos : ∀ k, 0 < base k := fun k ↦ lt_of_lt_of_le zero_lt_one (hbase_ge1 k)
  have hbase_step : ∀ k, 1 ≤ k → k + 1 ≤ M → 64 * base (k - 1) ≤ base k := fun _ hk1 hkM ↦
    oracleBase_step hT hD_pos hh_pos.le hγ_pos hγ_lt1 hBig hk1 hkM
  let z : Fin (M + 1) → ℕ := fun m ↦ if m.val = 0 then 1 else Nat.ceil (base (m.val - 1))
  have hz : ∀ m, 1 ≤ z m := fun m ↦ by
    dsimp [z]; split_ifs
    · exact le_rfl
    · exact Nat.ceil_pos.mpr (hbase_pos _)
  have hz_geom : ∀ m₁ m₂ : Fin (M + 1), 1 ≤ m₁.val → m₁.val < m₂.val → 2 * z m₁ ≤ z m₂ := by
    have hz_step : ∀ k, 1 ≤ k → k + 1 ≤ M →
        2 * Nat.ceil (base (k - 1)) ≤ Nat.ceil (base k) := fun k hk1 hkM ↦ by
      have hbr := hbase_step k hk1 hkM
      have hceil1 : (Nat.ceil (base (k - 1)) : ℝ) ≤ 2 * base (k - 1) := by
        have := Nat.ceil_lt_add_one (hbase_pos (k - 1)).le
        linarith [hbase_ge1 (k - 1)]
      have hle_r : (2 * Nat.ceil (base (k - 1)) : ℝ) ≤ (Nat.ceil (base k) : ℝ) := by
        calc (2 * Nat.ceil (base (k - 1)) : ℝ) ≤ 4 * base (k - 1) := by linarith
          _ ≤ 64 * base (k - 1) := by linarith [hbase_pos (k - 1)]
          _ ≤ base k := hbr
          _ ≤ (Nat.ceil (base k) : ℝ) := Nat.le_ceil _
      exact_mod_cast hle_r
    intro m₁ m₂ hm1 hlt
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hrec : ∀ s (hsM : m₁.val + 1 + s ≤ M), 2 * z m₁ ≤ Nat.ceil (base (m₁.val + s)) :=
      fun s ↦ by
        induction s with
        | zero =>
          intro hsM
          change 2 * (if m₁.val = 0 then 1 else Nat.ceil (base (m₁.val - 1))) ≤
            Nat.ceil (base m₁.val)
          simp only [show m₁.val ≠ 0 by omega, ↓reduceIte]
          simpa using hz_step m₁.val hm1 hsM
        | succ r ih =>
          intro hsM
          have h1 := ih (by omega)
          have h2 := hz_step (m₁.val + 1 + r) (by omega) hsM
          rw [show m₁.val + 1 + r - 1 = m₁.val + r by omega,
            show m₁.val + 1 + r = m₁.val + (r + 1) by omega] at h2
          omega
    have hm20 : m₂.val ≠ 0 := by omega
    change 2 * z m₁ ≤ if m₂.val = 0 then 1 else Nat.ceil (base (m₂.val - 1))
    simp only [hm20, ↓reduceIte]
    simpa [show m₂.val - 1 = m₁.val + r by omega] using hrec r (by omega)
  let S_lay := splitStripeSpec d (M + 1) hd (by omega) z hz
  have hwm_eq : ∀ m : Fin (M + 1), 1 ≤ m.val →
      S_lay.cellWidth m = ((2 * M * z m : ℕ) : ℝ)⁻¹ := fun m hm ↦ by
    rw [StripeLayout.cellWidth_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
    simp [show m.val ≠ 0 by omega]
  have hw_geom : ∀ m₁ m₂ : Fin (M + 1), 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁ := fun m₁ m₂ hm1 hlt ↦ by
    rw [hwm_eq m₁ hm1, hwm_eq m₂ (by omega)]
    exact inv_mul_le_of_two_mul (by omega) (hz m₁) (hz m₂) (hz_geom m₁ m₂ hm1 hlt)
  have hZ_lb : ∀ m : Fin (M + 1), 1 ≤ m.val →
      ((4 * ((M + 1 : ℕ) : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d ≤ (S_lay.numCells m : ℝ)) :=
    fun m hm ↦ by
      have hZ_eq : (S_lay.numCells m : ℝ) =
          ((2 * M : ℕ) : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d := by
        rw [StripeLayout.numCells_eq, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
        simp only [show m.val ≠ 0 by omega, ↓reduceIte, hwm_eq m hm,
          inv_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2M_pos : (0 : ℝ) < (2 * M : ℕ) := Nat.cast_pos.mpr (by omega)
        have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
        conv_rhs => rw [hd_eq, pow_succ']
        push_cast; field_simp [h2M_pos.ne']
      rw [hZ_eq]
      have hcoef : (4 * ((M + 1 : ℕ) : ℝ))⁻¹ ≤ ((2 * M : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast (by omega : 2 * M ≤ 4 * (M + 1))
      exact mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (inv_nonneg.mpr (S_lay.cellWidth_pos m).le) d)
  have hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩ := by
    rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
      splitStripeSpec_subdiv]
    simp only [↓reduceIte, mul_one, Nat.cast_ofNat, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hδ₀_gap
  have hw_ub : ∀ kStar : Fin M, 1 ≤ kStar.val →
      S_lay.cellWidth ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ ≤ (base kStar.val)⁻¹ :=
    fun kStar _ ↦ by
      rw [hwm_eq ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ (by dsimp; omega),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      refine inv_anti₀ (hbase_pos kStar.val) ?_
      have hz_ge : base kStar.val ≤ z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ := by
        simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.le_ceil _
      have h2M_ge1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      calc base kStar.val = 1 * base kStar.val := (one_mul _).symm
        _ ≤ 2 * (M : ℝ) * base kStar.val := mul_le_mul_of_nonneg_right h2M_ge1 (hbase_pos _).le
        _ ≤ 2 * (M : ℝ) * (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) :=
            mul_le_mul_of_nonneg_left hz_ge (by positivity)
  have hw_lb : ∀ kStar : Fin M, (4 * (M₀ : ℝ))⁻¹ * (base kStar.val)⁻¹ ≤
      S_lay.cellWidth ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ := fun kStar ↦ by
    rw [hwm_eq ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ (by dsimp; omega), Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, ← mul_inv]
    refine inv_anti₀ (mul_pos (by positivity) (Nat.cast_pos.mpr (hz _))) ?_
    have hz_ub : (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ) ≤ 2 * base kStar.val := by
      simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have := Nat.ceil_lt_add_one (hbase_pos kStar.val).le
      linarith [hbase_ge1 kStar.val]
    have hMM0 : (M : ℝ) ≤ M₀ := by exact_mod_cast hMsmall.le
    calc 2 * (M : ℝ) * (z ⟨kStar.val + 1, Nat.succ_lt_succ kStar.isLt⟩ : ℝ)
        ≤ 2 * (M : ℝ) * (2 * base kStar.val) := mul_le_mul_of_nonneg_left hz_ub (by positivity)
      _ = 4 * (M : ℝ) * base kStar.val := by ring
      _ ≤ 4 * (M₀ : ℝ) * base kStar.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM0 (by norm_num))
            (hbase_pos kStar.val).le
  have hfin := finite_lower_of_stripeLayout hd hM hMT hβ0 hβ1 hL hδ₀ hD₀ hα_top hα_le
    (pol := pol) hcut0 hcutM hcut_mono hcut_le_a hcut_sub ha_pos ha_comb S_lay
    (hasBoundedDensity_splitStripeSpec hd (by omega) z hz hcLow_pos hcLow hcHigh)
    hgap0 hw_geom hZ_lb hw_ub (c_w := (4 * (M₀ : ℝ))⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ M₀ := by exact_mod_cast (by omega : 1 ≤ M₀)
      linarith)) hw_lb
  have hc1_eq : (1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-D) =
      (1 / 64 : ℝ) * bumpConst β L * ((4 * (M₀ : ℝ))⁻¹) ^ D * (4 : ℝ) ^ (-D) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      mul_assoc _ ((4 * (M₀ : ℝ)) ^ (-D)), ← Real.mul_rpow (by positivity) (by norm_num)]
    congr 2; ring
  exact hc1_eq ▸ hfin

/-- **Finite-margin (`α ≤ d / β`) oracle minimax lower bound**:
`c₁ * M^{-4} * T^{h_M(α)} ≤ oracleRegret` for ALL `2 ≤ M ≤ T`, `2 ≤ T`, and ALL finite
`α ≤ d / β`, with `c₁ > 0` independent of `M`, `T`, and `α`. -/
theorem proposition_oracle_rate_finite_lower {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞), 2 ≤ M → M ≤ T → 2 ≤ T → α ≠ ⊤ → α.toReal ≤ (d : ℝ) / β →
        c₁ * (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
          oracleRegret d M T β L cLow cHigh δ₀ D₀ α := by
  have hgMax_pos : 0 < gMax d β := (gMin_pos hd hβ0).trans (gMin_lt_gMax hd hβ0 hβ1)
  have hgMax_lt1 : gMax d β < 1 := gMax_lt_one hd hβ0
  obtain ⟨M₀, hM0_64, hM0_prop⟩ := exists_M0_sixteen_mul_le_sixtyFour_rpow hgMax_pos hgMax_lt1
  let c₁ : ℝ := (1 / 64 : ℝ) * bumpConst β L * (16 * (M₀ : ℝ)) ^ (-(2 * β + (d : ℝ)))
  have hc1_pos : 0 < c₁ := mul_pos (mul_pos (by norm_num) (bumpConst_pos β hL))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c₁, hc1_pos, fun M T α hM hMT _hT2 hα_top hα_le ↦ ?_⟩
  by_cases hSmall : (T : ℝ) ^ (hFun M (batchGamma d β α) * (batchGamma d β α) ^ (M - 1)) ≤
      (64 : ℝ) ^ (2 * β + (d : ℝ))
  · exact finite_lower_small hd hM hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀
      hα_top hα_le hM0_64 hSmall
  · push Not at hSmall
    rw [oracleRegret_def]
    refine le_csInf ⟨_, ⟨constFalsePolicy d M T, rfl⟩⟩ ?_
    rintro y ⟨pol, rfl⟩
    by_cases hMbig : M₀ ≤ M
    · exact finite_lower_large_bigM hd hM hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀
        hα_top hα_le hM0_64 (hM0_prop M hMbig) hSmall.le pol
    · push Not at hMbig
      exact finite_lower_large_smallM hd hM hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀
        hα_top hα_le hM0_64 hMbig hSmall.le pol

end FiniteOracleLower

end Papers.arxiv_2511_03708
