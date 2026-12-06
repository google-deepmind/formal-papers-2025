module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claus Kadelka, "On the number of
   non-degenerate canalizing Boolean functions", arXiv:2510.26556 (v1),
   https://arxiv.org/abs/2510.26556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26556.Enumeration

/-!
# Exact First-Layer Recurrence for $C(n, k)$

This module proves the exact first-layer recurrence for $C(n, k)$ (`numDepthBooleanFuns_rec_of_pos`)
and $C(n, 0)$ (`numDepthBooleanFuns_zero_eq_sub`), used in `Prevalence.lean` to evaluate $n = 4$
and $n = 5$ canalizing counts without brute-force enumeration over $2^{2^5}$ truth tables.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Exact First-Layer Recurrence for $C(n, k)$ and Values for $n \in \{4, 5\}$ -/

section DepthRecurrence

private def HasTwoCanalizedOutputs {ι : Type*} (f : (ι → Bool) → Bool) : Prop :=
  ∃ (i : ι) (a : Bool), IsCanalizingVar f i a false ∧ IsCanalizingVar f i (!a) true

private lemma hasTwoCanalizedOutputs_iff_exists_eq {ι : Type*} (f : (ι → Bool) → Bool) :
    HasTwoCanalizedOutputs f ↔ ∃ (i : ι) (a : Bool), f = fun x ↦ x i != a := by
  constructor
  · rintro ⟨i, a, h0, h1⟩
    refine ⟨i, a, funext fun x ↦ ?_⟩
    by_cases hxa : x i = a
    · rw [(isCanalizingVar_def f i a false).mp h0 |>.1 x hxa]
      simp [hxa]
    · have hxna : x i = !a := by cases hxi : x i <;> cases ha : a <;> simp_all
      rw [(isCanalizingVar_def f i (!a) true).mp h1 |>.1 x hxna]
      simp [hxna]
  · rintro ⟨i, a, rfl⟩
    refine ⟨i, a, ?_, ?_⟩
    · refine ⟨fun x hxa ↦ by simp [hxa], ⟨fun _ ↦ !a, ?_, ?_⟩⟩ <;> cases a <;> simp
    · refine ⟨fun x hxa ↦ by simp [hxa], ⟨fun _ ↦ a, ?_, ?_⟩⟩ <;> cases a <;> simp

private lemma canalizingDepth_of_hasTwoCanalizedOutputs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (h : HasTwoCanalizedOutputs f) :
    BooleanFunction.canalizingDepth f = 1 := by
  obtain ⟨i, a, h0, h1⟩ := h
  rw [BooleanFunction.canalizingDepth_eq_succ_of_isCanalizingVar h0]
  have hres : restrictVar i (!a) f = fun _ ↦ true := funext fun y ↦ by
    rw [restrictVar_apply]
    exact (isCanalizingVar_def f i (!a) true).mp h1 |>.1 _ (extendVar_apply_self i (!a) y)
  rw [hres, (BooleanFunction.canalizingDepth_eq_zero_iff _).mpr
    (BooleanFunction.not_isCanalizing_const true)]

private lemma card_hasTwoCanalizedOutputs (n : ℕ) :
    (by
      classical
      exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        HasTwoCanalizedOutputs f).card) = 2 * n := by
  classical
  let toPair : ∀ f : (Fin n → Bool) → Bool,
      f ∈ Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦ HasTwoCanalizedOutputs f) →
      Fin n × Bool := fun f hf ↦
    let h := (hasTwoCanalizedOutputs_iff_exists_eq f).mp (Finset.mem_filter.mp hf).2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hcard :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦ HasTwoCanalizedOutputs f).card =
        (Finset.univ : Finset (Fin n × Bool)).card := by
    refine Finset.card_bij toPair ?_ ?_ ?_
    · intro f _
      exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf1' := (hasTwoCanalizedOutputs_iff_exists_eq f₁).mp (Finset.mem_filter.mp hf₁).2
      have hf2' := (hasTwoCanalizedOutputs_iff_exists_eq f₂).mp (Finset.mem_filter.mp hf₂).2
      have h1 : f₁ = fun x ↦ x (toPair f₁ hf₁).1 != (toPair f₁ hf₁).2 :=
        Classical.choose_spec (Classical.choose_spec hf1')
      have h2 : f₂ = fun x ↦ x (toPair f₂ hf₂).1 != (toPair f₂ hf₂).2 :=
        Classical.choose_spec (Classical.choose_spec hf2')
      rw [h1, h2, heq]
    · rintro ⟨i, a⟩ _
      have hf : HasTwoCanalizedOutputs (fun x : Fin n → Bool ↦ x i != a) :=
        (hasTwoCanalizedOutputs_iff_exists_eq _).mpr ⟨i, a, rfl⟩
      have hf_mem : (fun x : Fin n → Bool ↦ x i != a) ∈
          Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦ HasTwoCanalizedOutputs f) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      refine ⟨fun x ↦ x i != a, hf_mem, ?_⟩
      have hf' := (hasTwoCanalizedOutputs_iff_exists_eq _).mp (Finset.mem_filter.mp hf_mem).2
      let i' := Classical.choose hf'
      let a' := Classical.choose (Classical.choose_spec hf')
      have heq : (fun x : Fin n → Bool ↦ x i != a) = (fun x ↦ x i' != a') :=
        Classical.choose_spec (Classical.choose_spec hf')
      have hii' : i' = i := by
        by_contra hne
        have hv := congrFun heq (fun j ↦ if j = i then a else !a')
        simp [hne] at hv
      have heq2 : (fun x : Fin n → Bool ↦ x i != a) = (fun x ↦ x i != a') := by
        simpa [hii'] using heq
      have haa' : a' = a := by
        have hv := congrFun heq2 (fun _ ↦ a)
        simp at hv
        exact hv.symm
      exact Prod.ext hii' haa'
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma output_eq_layerOutput_of_not_hasTwoCanalizedOutputs {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} (hcan : BooleanFunction.IsCanalizing f)
    (hnot : ¬ HasTwoCanalizedOutputs f) {i : ι} {a b : Bool}
    (hiab : IsCanalizingVar f i a b) :
    b = layerOutput f := by
  by_contra hne
  have hb : b = !(layerOutput f) := by
    cases hb' : b <;> cases hl : layerOutput f <;> simp_all
  obtain ⟨j, hj⟩ := canalizingLayerSet_nonempty_iff.mpr hcan
  have hjab := isCanalizingVar_layerInput_layerOutput hj
  by_cases hij : i = j
  · subst hij
    have ha_ne : a ≠ layerInput f i := by
      intro heq
      have h1 := hiab.1 (fun _ ↦ a) rfl
      have h2 := hjab.1 (fun _ ↦ a) heq
      rw [h1] at h2
      exact hne h2
    have ha_eq : a = !(layerInput f i) := by
      cases ha' : a <;> cases hl' : layerInput f i <;> simp_all
    apply hnot
    cases hl_out : layerOutput f
    · rw [hl_out] at hjab hb
      simp only [Bool.not_false] at hb
      refine ⟨i, layerInput f i, hjab, ?_⟩
      rwa [← ha_eq, ← hb]
    · rw [hl_out] at hjab hb
      simp only [Bool.not_true] at hb
      refine ⟨i, a, ?_, ?_⟩
      · rwa [← hb]
      · rw [ha_eq]; simpa using hjab
  · exact hne (hiab.output_eq_of_ne hij hjab)

private def reconstructFromLayer {n : ℕ} (S : Finset (Fin n)) (a : S → Bool) (b : Bool)
    (g : ({j : Fin n // j ∉ S} → Bool) → Bool) (x : Fin n → Bool) : Bool := by
  classical
  exact if ∃ i : S, x i.1 = a i then b else g (fun j ↦ x j.1)

private lemma reconstructFromLayer_apply_off {n : ℕ} (S : Finset (Fin n)) (a : S → Bool)
    (b : Bool) (g : ({j : Fin n // j ∉ S} → Bool) → Bool)
    (y : {j : Fin n // j ∉ S} → Bool) :
    reconstructFromLayer S a b g
        (fun j ↦ if h : j ∈ S then !(a ⟨j, h⟩) else y ⟨j, h⟩) = g y := by
  classical
  dsimp only [reconstructFromLayer]
  split_ifs with hex
  · exfalso
    rcases hex with ⟨⟨i, hi⟩, hxi⟩
    simp only [hi, ↓reduceDIte] at hxi
    cases a ⟨i, hi⟩ <;> simp at hxi
  · congr 1
    ext ⟨j, hj⟩
    simp [hj]

private lemma isCanalizingVar_reconstructFromLayer_mem {n : ℕ} {S : Finset (Fin n)}
    (a : S → Bool) (b : Bool) {g : ({j : Fin n // j ∉ S} → Bool) → Bool}
    (hg : g ≠ fun _ ↦ b) (i : S) :
    IsCanalizingVar (reconstructFromLayer S a b g) i.1 (a i) b := by
  classical
  refine ⟨fun x hxi ↦ ?_, ?_⟩
  · dsimp only [reconstructFromLayer]
    split_ifs with hex
    · rfl
    · exact False.elim (hex ⟨i, hxi⟩)
  · have hex : ∃ y, g y ≠ b := by
      by_contra hall
      push Not at hall
      exact hg (funext hall)
    obtain ⟨y, hy⟩ := hex
    refine ⟨fun j ↦ if h : j ∈ S then !(a ⟨j, h⟩) else y ⟨j, h⟩, ?_, ?_⟩
    · simp only [i.2, ↓reduceDIte]
      cases a i <;> decide
    · rwa [reconstructFromLayer_apply_off]

private lemma isCanalizingVar_reconstructFromLayer_notMem {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (a : S → Bool) (b : Bool) {g : ({j : Fin n // j ∉ S} → Bool) → Bool}
    (hg : g ≠ fun _ ↦ b) {j : Fin n} (hj : j ∉ S) (a' b' : Bool) :
    IsCanalizingVar (reconstructFromLayer S a b g) j a' b' ↔
      b' = b ∧ IsCanalizingVar g ⟨j, hj⟩ a' b := by
  classical
  constructor
  · intro hjab
    obtain ⟨i₀, hi₀⟩ := hS
    have hij : j ≠ i₀ := fun heq ↦ hj (heq ▸ hi₀)
    have hi0_can := isCanalizingVar_reconstructFromLayer_mem a b hg ⟨i₀, hi₀⟩
    have hbb' : b' = b := hjab.output_eq_of_ne hij hi0_can
    subst hbb'
    refine ⟨rfl, fun y hyj ↦ ?_, ?_⟩
    · have hx : (fun u : Fin n ↦ if h : u ∈ S then !(a ⟨u, h⟩) else y ⟨u, h⟩) j = a' := by
        simpa [hj] using hyj
      have hfx := hjab.1 (fun u ↦ if h : u ∈ S then !(a ⟨u, h⟩) else y ⟨u, h⟩) hx
      rwa [reconstructFromLayer_apply_off] at hfx
    · obtain ⟨x, hxj, hfx⟩ := hjab.2
      have hnotS : ¬ ∃ i : S, x i.1 = a i := by
        rintro ⟨i, hi⟩
        apply hfx
        dsimp only [reconstructFromLayer]
        split_ifs with hex
        · rfl
        · exact False.elim (hex ⟨i, hi⟩)
      have hgx : g (fun u ↦ x u.1) = reconstructFromLayer S a b' g x := by
        dsimp only [reconstructFromLayer]
        split_ifs
        rfl
      exact ⟨fun u ↦ x u.1, hxj, hgx ▸ hfx⟩
  · rintro ⟨rfl, h1, y, hy1, hy2⟩
    refine ⟨fun x hxj ↦ ?_, ?_⟩
    · dsimp only [reconstructFromLayer]
      split_ifs with hex
      · rfl
      · exact h1 (fun u ↦ x u.1) hxj
    · refine ⟨fun u ↦ if h : u ∈ S then !(a ⟨u, h⟩) else y ⟨u, h⟩, ?_, ?_⟩
      · simpa [hj] using hy1
      · rwa [reconstructFromLayer_apply_off]

private lemma canalizingLayerSet_reconstructFromLayer {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (a : S → Bool) (b : Bool) {g : ({j : Fin n // j ∉ S} → Bool) → Bool}
    (hg : g ≠ fun _ ↦ b)
    (hno : ∀ (j : {u : Fin n // u ∉ S}) (a' : Bool), ¬ IsCanalizingVar g j a' b) :
    canalizingLayerSet (reconstructFromLayer S a b g) = S := by
  ext j
  rw [mem_canalizingLayerSet_iff]
  constructor
  · rintro ⟨a', b', hjab⟩
    by_contra hjS
    have h := (isCanalizingVar_reconstructFromLayer_notMem hS a b hg hjS a' b').mp hjab
    exact hno ⟨j, hjS⟩ a' (h.1 ▸ h.2)
  · intro hjS
    exact ⟨a ⟨j, hjS⟩, b, isCanalizingVar_reconstructFromLayer_mem a b hg ⟨j, hjS⟩⟩

private lemma not_hasTwoCanalizedOutputs_reconstructFromLayer {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (a : S → Bool) (b : Bool) {g : ({j : Fin n // j ∉ S} → Bool) → Bool}
    (hg : g ≠ fun _ ↦ b)
    (hno : ∀ (j : {u : Fin n // u ∉ S}) (a' : Bool), ¬ IsCanalizingVar g j a' b)
    (hns : ¬ (S.card = 1 ∧ g = fun _ ↦ !b)) :
    ¬ HasTwoCanalizedOutputs (reconstructFromLayer S a b g) := by
  intro htwo
  obtain ⟨i, a', h0, h1⟩ := htwo
  have hi_mem : i ∈ S := by
    rw [← canalizingLayerSet_reconstructFromLayer hS a b hg hno, mem_canalizingLayerSet_iff]
    exact ⟨a', false, h0⟩
  have hS_sub : S ⊆ {i} := by
    intro j hj
    rw [Finset.mem_singleton]
    by_contra hji
    have hj_can := isCanalizingVar_reconstructFromLayer_mem a b hg ⟨j, hj⟩
    have hb0 := hj_can.output_eq_of_ne hji h0
    have hb1 := hj_can.output_eq_of_ne hji h1
    rw [hb0] at hb1
    cases hb1
  have hS_eq : S = {i} := Finset.Subset.antisymm hS_sub (Finset.singleton_subset_iff.mpr hi_mem)
  have hcard : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
  apply hns
  refine ⟨hcard, funext fun y ↦ ?_⟩
  let x : Fin n → Bool := fun u ↦ if h : u ∈ S then !(a ⟨u, h⟩) else y ⟨u, h⟩
  have hfx_eq : reconstructFromLayer S a b g x = g y := reconstructFromLayer_apply_off S a b g y
  have hi_can := isCanalizingVar_reconstructFromLayer_mem a b hg ⟨i, hi_mem⟩
  have hnot_eq : reconstructFromLayer S a b g x = !b := by
    by_cases hb : b = false
    · subst hb
      have ha_eq : a ⟨i, hi_mem⟩ = a' := by
        by_contra hne
        have ha_not : a ⟨i, hi_mem⟩ = !a' := by
          cases ha' : a' <;> cases hai : a ⟨i, hi_mem⟩ <;> simp_all
        have hv1 := h1.1 (fun _ ↦ !a') rfl
        have hv2 := hi_can.1 (fun _ ↦ !a') ha_not.symm
        rw [hv1] at hv2
        cases hv2
      have hxi : x i = !a' := by simp [x, hi_mem, ha_eq]
      exact h1.1 x hxi
    · have hbt : b = true := Bool.eq_true_of_not_eq_false hb
      subst hbt
      have ha_eq : a ⟨i, hi_mem⟩ = !a' := by
        by_contra hne
        have ha_not : a ⟨i, hi_mem⟩ = a' := by
          cases ha' : a' <;> cases hai : a ⟨i, hi_mem⟩ <;> simp_all
        have hv1 := h0.1 (fun _ ↦ a') rfl
        have hv2 := hi_can.1 (fun _ ↦ a') ha_not.symm
        rw [hv1] at hv2
        cases hv2
      have hxi : x i = a' := by simp [x, hi_mem, ha_eq]
      exact h0.1 x hxi
  rw [← hfx_eq, hnot_eq]

private lemma canalizingDepth_reconstructFromLayer {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (a : S → Bool) (b : Bool) {g : ({j : Fin n // j ∉ S} → Bool) → Bool}
    (hg : g ≠ fun _ ↦ b)
    (hno : ∀ (j : {u : Fin n // u ∉ S}) (a' : Bool), ¬ IsCanalizingVar g j a' b)
    (hns : ¬ (S.card = 1 ∧ g = fun _ ↦ !b)) :
    BooleanFunction.canalizingDepth (reconstructFromLayer S a b g) =
      BooleanFunction.canalizingDepth g + S.card := by
  let f := reconstructFromLayer S a b g
  have hS_eq : canalizingLayerSet f = S := canalizingLayerSet_reconstructFromLayer hS a b hg hno
  have hcan : BooleanFunction.IsCanalizing f :=
    canalizingLayerSet_nonempty_iff.mp (hS_eq ▸ hS)
  have hnot2 : ¬ HasTwoCanalizedOutputs f :=
    not_hasTwoCanalizedOutputs_reconstructFromLayer hS a b hg hno hns
  obtain ⟨i₀, hi₀⟩ := hS
  have hi0_can := isCanalizingVar_reconstructFromLayer_mem a b hg ⟨i₀, hi₀⟩
  have hb_eq : layerOutput f = b :=
    (output_eq_layerOutput_of_not_hasTwoCanalizedOutputs hcan hnot2 hi0_can).symm
  have ha_eq : ∀ i : S, layerInput f i.1 = a i := by
    intro i
    exact (isCanalizingVar_layerInput_layerOutput (by rw [hS_eq]; exact i.2)).input_eq_of_output_eq
      hb_eq (isCanalizingVar_reconstructFromLayer_mem a b hg i)
  let e : {u : Fin n // u ∉ S} ≃ {u : Fin n // u ∉ canalizingLayerSet f} :=
    Equiv.subtypeEquivRight (fun u ↦ by rw [hS_eq])
  have hpeel : relabelVars e (peelFirstLayer f) = g := by
    funext y
    rw [relabelVars_def, peelFirstLayer_def, peelLayerSubset_def]
    have hfun :
        (fun j : Fin n ↦ if h : j ∈ canalizingLayerSet f then !(layerInput f j)
          else y (e.symm ⟨j, h⟩)) =
        (fun j : Fin n ↦ if h : j ∈ S then !(a ⟨j, h⟩) else y ⟨j, h⟩) := by
      funext j
      by_cases hj : j ∈ S
      · have hj' : j ∈ canalizingLayerSet f := hS_eq ▸ hj
        simp only [hj', hj, ↓reduceDIte, ha_eq ⟨j, hj⟩]
      · have hj' : j ∉ canalizingLayerSet f := hS_eq ▸ hj
        simp only [hj', hj, ↓reduceDIte]
        rfl
    change f (fun j ↦ if h : j ∈ canalizingLayerSet f then !(layerInput f j)
        else y (e.symm ⟨j, h⟩)) = g y
    rw [hfun]
    exact reconstructFromLayer_apply_off S a b g y
  have hdep_peel :
      BooleanFunction.canalizingDepth g = BooleanFunction.canalizingDepth (peelFirstLayer f) := by
    rw [← hpeel, canalizingDepth_relabelVars]
  have hdep := canalizingDepth_peelFirstLayer_add_card f
  rw [← hdep_peel, hS_eq] at hdep
  exact hdep.symm

private lemma card_validPairs_zero (m s : ℕ) (_hs : 1 ≤ s) :
    (by
      classical
      exact (Finset.univ.filter fun bg : Bool × ((Fin m → Bool) → Bool) ↦
        BooleanFunction.canalizingDepth bg.2 = 0 ∧
        bg.2 ≠ (fun _ ↦ bg.1) ∧
        (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar bg.2 j a' bg.1) ∧
        ¬ (s = 1 ∧ bg.2 = fun _ ↦ !bg.1)).card) =
      if s = 1 then 2 * (numDepthBooleanFuns m 0 - 2)
      else 2 * (numDepthBooleanFuns m 0 - 1) := by
  classical
  have hconst_depth : ∀ c : Bool,
      BooleanFunction.canalizingDepth (fun _ : Fin m → Bool ↦ c) = 0 := fun c ↦
    (canalizingDepth_eq_zero_iff _).mpr (BooleanFunction.not_isCanalizing_const c)
  have hno_can : ∀ {g : (Fin m → Bool) → Bool}, BooleanFunction.canalizingDepth g = 0 →
      ∀ (j : Fin m) (a' b : Bool), ¬ IsCanalizingVar g j a' b := by
    intro g hg j a' b hjab
    have hnc := (canalizingDepth_eq_zero_iff g).mp hg
    exact hnc ⟨j, a', b, hjab⟩
  have hfib :
      ∀ b : Bool,
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          BooleanFunction.canalizingDepth g = 0 ∧
          g ≠ (fun _ ↦ b) ∧
          (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar g j a' b) ∧
          ¬ (s = 1 ∧ g = fun _ ↦ !b)).card =
        if s = 1 then numDepthBooleanFuns m 0 - 2 else numDepthBooleanFuns m 0 - 1 := by
    intro b
    let A : Finset ((Fin m → Bool) → Bool) :=
      Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦ BooleanFunction.canalizingDepth g = 0
    have hA_card : A.card = numDepthBooleanFuns m 0 := by
      rw [numDepthBooleanFuns_def]
    by_cases hs1 : s = 1
    · rw [show (if s = 1 then numDepthBooleanFuns m 0 - 2 else numDepthBooleanFuns m 0 - 1) =
          numDepthBooleanFuns m 0 - 2 from by split_ifs; rfl]
      have hsub :
          (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            BooleanFunction.canalizingDepth g = 0 ∧
            g ≠ (fun _ ↦ b) ∧
            (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar g j a' b) ∧
            ¬ (s = 1 ∧ g = fun _ ↦ !b)) =
          (A.erase (fun _ ↦ b)).erase (fun _ ↦ !b) := by
        ext g
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hs1,
          true_and]
        constructor
        · rintro ⟨hg0, hgb, _, hgnb⟩
          exact ⟨hgnb, hgb, hg0⟩
        · rintro ⟨hgnb, hgb, hg0⟩
          exact ⟨hg0, hgb, fun j a' ↦ hno_can hg0 j a' b, hgnb⟩
      rw [hsub]
      have hmem1 : (fun _ : Fin m → Bool ↦ b) ∈ A := by
        simp [A, hconst_depth b]
      have hne_const : (fun _ : Fin m → Bool ↦ !b) ≠ (fun _ : Fin m → Bool ↦ b) := by
        intro h
        have hv := congrFun h (fun _ ↦ false)
        cases b <;> simp at hv
      have hmem2 : (fun _ : Fin m → Bool ↦ !b) ∈ A.erase (fun _ ↦ b) :=
        Finset.mem_erase.mpr ⟨hne_const, by simp [A, hconst_depth (!b)]⟩
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, hA_card]
      omega
    · rw [show (if s = 1 then numDepthBooleanFuns m 0 - 2 else numDepthBooleanFuns m 0 - 1) =
          numDepthBooleanFuns m 0 - 1 from by split_ifs; rfl]
      have hsub :
          (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            BooleanFunction.canalizingDepth g = 0 ∧
            g ≠ (fun _ ↦ b) ∧
            (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar g j a' b) ∧
            ¬ (s = 1 ∧ g = fun _ ↦ !b)) =
          A.erase (fun _ ↦ b) := by
        ext g
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hs1,
          false_and, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hg0, hgb, _⟩
          exact ⟨hgb, hg0⟩
        · rintro ⟨hgb, hg0⟩
          exact ⟨hg0, hgb, fun j a' ↦ hno_can hg0 j a' b⟩
      rw [hsub]
      have hmem1 : (fun _ : Fin m → Bool ↦ b) ∈ A := by
        simp [A, hconst_depth b]
      rw [Finset.card_erase_of_mem hmem1, hA_card]
  have hprod :
      (Finset.univ.filter fun bg : Bool × ((Fin m → Bool) → Bool) ↦
        BooleanFunction.canalizingDepth bg.2 = 0 ∧
        bg.2 ≠ (fun _ ↦ bg.1) ∧
        (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar bg.2 j a' bg.1) ∧
        ¬ (s = 1 ∧ bg.2 = fun _ ↦ !bg.1)).card =
      ∑ b : Bool,
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          BooleanFunction.canalizingDepth g = 0 ∧
          g ≠ (fun _ ↦ b) ∧
          (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar g j a' b) ∧
          ¬ (s = 1 ∧ g = fun _ ↦ !b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := (Finset.univ : Finset Bool)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.card_bij (fun bg _ ↦ bg.2) ?_ ?_ ?_
    · intro bg hbg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbg ⊢
      rcases hbg with ⟨hcond, rfl⟩
      exact hcond
    · intro bg₁ hbg₁ bg₂ hbg₂ heq
      simp only [Finset.mem_filter] at hbg₁ hbg₂
      exact Prod.ext (hbg₁.2.trans hbg₂.2.symm) heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨(b, g),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩, rfl⟩
  rw [hprod, Finset.sum_congr rfl (fun b _ ↦ hfib b), Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, smul_eq_mul]
  split_ifs <;> ring

private lemma card_validPairs_pos (m s d : ℕ) (_hs : 1 ≤ s) (hd : 1 ≤ d) :
    (by
      classical
      exact (Finset.univ.filter fun bg : Bool × ((Fin m → Bool) → Bool) ↦
        BooleanFunction.canalizingDepth bg.2 = d ∧
        bg.2 ≠ (fun _ ↦ bg.1) ∧
        (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar bg.2 j a' bg.1) ∧
        ¬ (s = 1 ∧ bg.2 = fun _ ↦ !bg.1)).card) =
      if d = 1 then numDepthBooleanFuns m 1 - 2 * m
      else numDepthBooleanFuns m d := by
  classical
  have hbij :
      (Finset.univ.filter fun bg : Bool × ((Fin m → Bool) → Bool) ↦
        BooleanFunction.canalizingDepth bg.2 = d ∧
        bg.2 ≠ (fun _ ↦ bg.1) ∧
        (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar bg.2 j a' bg.1) ∧
        ¬ (s = 1 ∧ bg.2 = fun _ ↦ !bg.1)).card =
      (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
        BooleanFunction.canalizingDepth g = d ∧ ¬ HasTwoCanalizedOutputs g).card := by
    refine Finset.card_bij (fun bg _ ↦ bg.2) ?_ ?_ ?_
    · intro ⟨b, g⟩ hbg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbg ⊢
      rcases hbg with ⟨hdep, _, hno, _⟩
      refine ⟨hdep, fun htwo ↦ ?_⟩
      obtain ⟨i, a, h0, h1⟩ := htwo
      cases b
      · exact hno i a h0
      · exact hno i (!a) h1
    · intro ⟨b₁, g₁⟩ h1 ⟨b₂, g₂⟩ h2 heq
      dsimp only at heq
      subst heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hcan : BooleanFunction.IsCanalizing g₁ :=
        (one_le_canalizingDepth_iff g₁).mp (h1.1 ▸ hd)
      obtain ⟨j, hj⟩ := canalizingLayerSet_nonempty_iff.mpr hcan
      have hjab := isCanalizingVar_layerInput_layerOutput hj
      have hb₁ : b₁ = !(layerOutput g₁) := by
        cases hb : b₁ <;> cases hl : layerOutput g₁
        · exfalso; exact h1.2.2.1 j (layerInput g₁ j) (hb ▸ hl ▸ hjab)
        · rfl
        · rfl
        · exfalso; exact h1.2.2.1 j (layerInput g₁ j) (hb ▸ hl ▸ hjab)
      have hb₂ : b₂ = !(layerOutput g₁) := by
        cases hb : b₂ <;> cases hl : layerOutput g₁
        · exfalso; exact h2.2.2.1 j (layerInput g₁ j) (hb ▸ hl ▸ hjab)
        · rfl
        · rfl
        · exfalso; exact h2.2.2.1 j (layerInput g₁ j) (hb ▸ hl ▸ hjab)
      rw [hb₁, hb₂]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hcan : BooleanFunction.IsCanalizing g :=
        (one_le_canalizingDepth_iff g).mp (hg.1 ▸ hd)
      refine ⟨(!(layerOutput g), g), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hg.1, fun hc ↦ ?_, fun j a' hjab ↦ ?_, fun ⟨_, hc⟩ ↦ ?_⟩
      · exact BooleanFunction.not_isCanalizing_const (!(layerOutput g)) (hc ▸ hcan)
      · have heq := output_eq_layerOutput_of_not_hasTwoCanalizedOutputs hcan hg.2 hjab
        cases layerOutput g <;> simp at heq
      · exact BooleanFunction.not_isCanalizing_const (!(!(layerOutput g))) (hc ▸ hcan)
  rw [hbij]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    have hsplit :
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          BooleanFunction.canalizingDepth g = 1) =
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          BooleanFunction.canalizingDepth g = 1 ∧ ¬ HasTwoCanalizedOutputs g) ∪
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          HasTwoCanalizedOutputs g) := by
      ext g
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hg
        by_cases htwo : HasTwoCanalizedOutputs g
        · exact Or.inr htwo
        · exact Or.inl ⟨hg, htwo⟩
      · rintro (⟨hg, _⟩ | htwo)
        · exact hg
        · exact canalizingDepth_of_hasTwoCanalizedOutputs htwo
    have hdisj : Disjoint
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          BooleanFunction.canalizingDepth g = 1 ∧ ¬ HasTwoCanalizedOutputs g)
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          HasTwoCanalizedOutputs g) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h1.2.2 h2.2
    have hcard_all := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, ← numDepthBooleanFuns_def,
      card_hasTwoCanalizedOutputs] at hcard_all
    omega
  · simp only [hd1, ↓reduceIte]
    rw [numDepthBooleanFuns_def]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hg htwo
    exact hd1 (hg ▸ canalizingDepth_of_hasTwoCanalizedOutputs htwo)

/-- Exact first-layer recurrence for $C(n, k)$ when $1 \le k \le n$. -/
theorem numDepthBooleanFuns_rec_of_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    numDepthBooleanFuns n k =
      (if k = 1 then 2 * n else 0) +
        ∑ s ∈ Finset.Icc 1 k,
          Nat.choose n s * 2 ^ s *
            (if k - s = 0 then
              if s = 1 then 2 * (numDepthBooleanFuns (n - s) 0 - 2)
              else 2 * (numDepthBooleanFuns (n - s) 0 - 1)
            else if k - s = 1 then
              numDepthBooleanFuns (n - s) 1 - 2 * (n - s)
            else
              numDepthBooleanFuns (n - s) (k - s)) := by
  classical
  let F_two : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter fun f ↦
      BooleanFunction.canalizingDepth f = k ∧ HasTwoCanalizedOutputs f
  let F_uniq : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter fun f ↦
      BooleanFunction.canalizingDepth f = k ∧ ¬ HasTwoCanalizedOutputs f
  have hsplit_top :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        BooleanFunction.canalizingDepth f = k) = F_two ∪ F_uniq := by
    ext f
    simp only [F_two, F_uniq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj_top : Disjoint F_two F_uniq := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [F_two, F_uniq, Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  have htwo_card : F_two.card = if k = 1 then 2 * n else 0 := by
    by_cases hk_eq : k = 1
    · subst hk_eq
      simp only [↓reduceIte]
      have hF_two :
          F_two = Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦
            HasTwoCanalizedOutputs f) := by
        ext f
        simp only [F_two, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact canalizingDepth_of_hasTwoCanalizedOutputs
      rw [hF_two, card_hasTwoCanalizedOutputs]
    · simp only [hk_eq, ↓reduceIte, Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hdep, htwo⟩
      exact hk_eq (hdep ▸ canalizingDepth_of_hasTwoCanalizedOutputs htwo)
  let T : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ k
  have hfib_uniq :
      F_uniq.card = ∑ S ∈ T, (F_uniq.filter fun f ↦ canalizingLayerSet f = S).card := by
    rw [← Finset.card_eq_sum_card_fiberwise]
    intro f hf
    simp only [F_uniq, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have hcan : BooleanFunction.IsCanalizing f := (one_le_canalizingDepth_iff f).mp (hf.1 ▸ hk1)
    have hne : (canalizingLayerSet f).Nonempty := canalizingLayerSet_nonempty_iff.mpr hcan
    have hdep := canalizingDepth_peelFirstLayer_add_card f
    exact ⟨Finset.card_pos.mpr hne, by omega⟩
  have hS_fiber :
      ∀ S ∈ T,
        (F_uniq.filter fun f ↦ canalizingLayerSet f = S).card =
          2 ^ S.card *
            (if k - S.card = 0 then
              if S.card = 1 then 2 * (numDepthBooleanFuns (n - S.card) 0 - 2)
              else 2 * (numDepthBooleanFuns (n - S.card) 0 - 1)
            else if k - S.card = 1 then
              numDepthBooleanFuns (n - S.card) 1 - 2 * (n - S.card)
            else
              numDepthBooleanFuns (n - S.card) (k - S.card)) := by
    intro S hS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hs1, hsk⟩ := hS
    have hSne : S.Nonempty := Finset.card_pos.mp hs1
    let m : ℕ := n - S.card
    have hcard_compl : Fintype.card {j : Fin n // j ∉ S} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let e : Fin m ≃ {j : Fin n // j ∉ S} := (Fintype.equivFinOfCardEq hcard_compl).symm
    let ValidBG : Finset (Bool × ((Fin m → Bool) → Bool)) :=
      Finset.univ.filter fun bg ↦
        BooleanFunction.canalizingDepth bg.2 = k - S.card ∧
        bg.2 ≠ (fun _ ↦ bg.1) ∧
        (∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar bg.2 j a' bg.1) ∧
        ¬ (S.card = 1 ∧ bg.2 = fun _ ↦ !bg.1)
    have hbij_fiber :
        (F_uniq.filter fun f ↦ canalizingLayerSet f = S).card =
          ((Finset.univ : Finset (S → Bool)) ×ˢ ValidBG).card := by
      let toFun : (f : (Fin n → Bool) → Bool) →
          f ∈ F_uniq.filter (fun f ↦ canalizingLayerSet f = S) →
          (S → Bool) × (Bool × ((Fin m → Bool) → Bool)) :=
        fun f _ ↦
          (fun i ↦ layerInput f i.1,
            (layerOutput f, fun z ↦
              f (fun j ↦ if hj : j ∈ S then !(layerInput f j) else z (e.symm ⟨j, hj⟩))))
      have hf_eq_of :
          ∀ (f : (Fin n → Bool) → Bool) (hS_eq : canalizingLayerSet f = S),
            f = reconstructFromLayer S (fun i ↦ layerInput f i.1) (layerOutput f)
              (relabelVars e.symm (fun z ↦
                f (fun j ↦ if hj : j ∈ S then !(layerInput f j) else z (e.symm ⟨j, hj⟩)))) := by
        intro f hS_eq
        funext x
        dsimp only [reconstructFromLayer, relabelVars_def]
        split_ifs with hex
        · obtain ⟨⟨i, hi⟩, hxi⟩ := hex
          exact (isCanalizingVar_layerInput_layerOutput (hS_eq ▸ hi)).1 x hxi
        · congr 1
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte]
            have hne : x j ≠ layerInput f j := fun heq ↦ hex ⟨⟨j, hj⟩, heq⟩
            cases hx : x j <;> cases hl : layerInput f j <;> simp_all
          · simp only [hj, ↓reduceDIte, Equiv.symm_symm, Equiv.apply_symm_apply]
      refine Finset.card_bij toFun ?_ ?_ ?_
      · intro f hf
        simp only [F_uniq, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨⟨hdep, hnot2⟩, hS_eq⟩ := hf
        let a : S → Bool := fun i ↦ layerInput f i.1
        let b : Bool := layerOutput f
        let h : (Fin m → Bool) → Bool := fun z ↦
          f (fun j ↦ if hj : j ∈ S then !(layerInput f j) else z (e.symm ⟨j, hj⟩))
        have hf_eq := hf_eq_of f hS_eq
        have hcan : BooleanFunction.IsCanalizing f :=
          canalizingLayerSet_nonempty_iff.mp (hS_eq ▸ hSne)
        let e1 : Fin m ≃ {j : Fin n // j ∉ canalizingLayerSet f} :=
          e.trans (Equiv.subtypeEquivRight (fun u ↦ by rw [hS_eq]))
        have h_eq_peel : h = relabelVars e1 (peelFirstLayer f) := by
          funext z
          dsimp only [h]
          rw [relabelVars_def, peelFirstLayer_def, peelLayerSubset_def]
          congr 1
          funext j
          by_cases hj : j ∈ S
          · have hj' : j ∈ canalizingLayerSet f := hS_eq ▸ hj
            simp only [hj, hj', ↓reduceDIte]
          · have hj' : j ∉ canalizingLayerSet f := hS_eq ▸ hj
            simp only [hj, hj', ↓reduceDIte]
            rfl
        have hpeel_dep : BooleanFunction.canalizingDepth h = k - S.card := by
          have hdep1 :
              BooleanFunction.canalizingDepth h =
                BooleanFunction.canalizingDepth (peelFirstLayer f) := by
            rw [h_eq_peel, canalizingDepth_relabelVars]
          have hd := canalizingDepth_peelFirstLayer_add_card f
          rw [← hdep1, hS_eq, hdep] at hd
          omega
        have hne_b : h ≠ fun _ ↦ b := by
          intro hconst
          have hre_const : relabelVars e.symm h = fun _ ↦ b := by
            funext y; dsimp only [relabelVars_def]; rw [hconst]
          have hf_const : f = fun _ ↦ b := by
            funext x
            rw [hf_eq]
            dsimp only [reconstructFromLayer]
            rw [hre_const]
            split_ifs <;> rfl
          exact BooleanFunction.not_isCanalizing_const b (hf_const ▸ hcan)
        have hno : ∀ (j : Fin m) (a' : Bool), ¬ IsCanalizingVar h j a' b := by
          intro j a' hjab
          have hjab' : IsCanalizingVar (relabelVars e.symm h) (e j) a' b := by
            refine ⟨fun y hy ↦ ?_, ?_⟩
            · dsimp only [relabelVars_def]
              exact hjab.1 (fun k ↦ y (e k)) hy
            · obtain ⟨z, hz1, hz2⟩ := hjab.2
              refine ⟨fun u ↦ z (e.symm u), ?_, ?_⟩
              · simpa using hz1
              · simpa [relabelVars_def] using hz2
          have hg_ne : relabelVars e.symm h ≠ fun _ ↦ b := by
            intro hconst
            apply hne_b
            funext z
            have := congrFun hconst (fun u ↦ z (e.symm u))
            simpa [relabelVars_def] using this
          have hj_f : IsCanalizingVar f (e j).1 a' b := by
            rw [hf_eq]
            exact (isCanalizingVar_reconstructFromLayer_notMem hSne a b hg_ne (e j).2 a' b).mpr
              ⟨rfl, hjab'⟩
          have hj_mem : (e j).1 ∈ canalizingLayerSet f :=
            mem_canalizingLayerSet_iff.mpr ⟨a', b, hj_f⟩
          rw [hS_eq] at hj_mem
          exact (e j).2 hj_mem
        have hns : ¬ (S.card = 1 ∧ h = fun _ ↦ !b) := by
          rintro ⟨hcard1, hconst⟩
          obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
          have hre_const : relabelVars e.symm h = fun _ ↦ !b := by
            funext y; dsimp only [relabelVars_def]; rw [hconst]
          have hf_two : HasTwoCanalizedOutputs f := by
            refine (hasTwoCanalizedOutputs_iff_exists_eq f).mpr ?_
            let a0 := layerInput f i₀
            refine ⟨i₀, if layerOutput f = false then a0 else !a0, funext fun x ↦ ?_⟩
            conv_lhs => rw [hf_eq]
            change (if ∃ i : ({i₀} : Finset (Fin n)), x i.1 = layerInput f i.1
                then layerOutput f
                else relabelVars e.symm h (fun j ↦ x j.1)) =
              (x i₀ != if layerOutput f = false then a0 else !a0)
            rw [hre_const]
            have hex_iff : (∃ i : ({i₀} : Finset (Fin n)), x i.1 = layerInput f i.1) ↔
                x i₀ = a0 :=
              ⟨fun ⟨⟨i, hi⟩, hxi⟩ ↦ by
                have hii : i = i₀ := Finset.mem_singleton.mp hi
                subst hii; exact hxi,
               fun hxi ↦ ⟨⟨i₀, Finset.mem_singleton_self i₀⟩, hxi⟩⟩
            rw [ite_congr (propext hex_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
            change (if x i₀ = a0 then layerOutput f else !layerOutput f) =
              (x i₀ != if layerOutput f = false then a0 else !a0)
            cases hlo : layerOutput f <;> cases ha0 : a0 <;> cases hx : x i₀ <;> rfl
          exact hnot2 hf_two
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeel_dep, hne_b, hno, hns⟩⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have hS1 : canalizingLayerSet f₁ = S := (Finset.mem_filter.mp hf₁).2
        have hS2 : canalizingLayerSet f₂ = S := (Finset.mem_filter.mp hf₂).2
        have ha : (fun i : S ↦ layerInput f₁ i.1) = (fun i : S ↦ layerInput f₂ i.1) :=
          congrArg Prod.fst heq
        have hb : layerOutput f₁ = layerOutput f₂ :=
          congrArg (fun p : (S → Bool) × Bool × ((Fin m → Bool) → Bool) ↦ p.2.1) heq
        have hh :
            (fun z : Fin m → Bool ↦
              f₁ (fun j ↦ if hj : j ∈ S then !(layerInput f₁ j) else z (e.symm ⟨j, hj⟩))) =
            (fun z : Fin m → Bool ↦
              f₂ (fun j ↦ if hj : j ∈ S then !(layerInput f₂ j) else z (e.symm ⟨j, hj⟩))) :=
          congrArg (fun p : (S → Bool) × Bool × ((Fin m → Bool) → Bool) ↦ p.2.2) heq
        rw [hf_eq_of f₁ hS1, hf_eq_of f₂ hS2, ha, hb, hh]
      · rintro ⟨a, ⟨b, h⟩⟩ hmem
        rw [Finset.mem_product, Finset.mem_filter] at hmem
        obtain ⟨_, _, hdep, hne_b, hno, hns⟩ := hmem
        let g : ({j : Fin n // j ∉ S} → Bool) → Bool := relabelVars e.symm h
        let f := reconstructFromLayer S a b g
        have hg_ne : g ≠ fun _ ↦ b := by
          intro hc
          apply hne_b
          funext z
          have := congrFun hc (fun u ↦ z (e.symm u))
          simpa [g, relabelVars_def] using this
        have hno_g : ∀ (j : {u : Fin n // u ∉ S}) (a' : Bool), ¬ IsCanalizingVar g j a' b := by
          intro j a' hjab
          apply hno (e.symm j) a'
          refine ⟨fun z hz ↦ ?_, ?_⟩
          · have hy := hjab.1 (fun u ↦ z (e.symm u)) (by simpa using hz)
            simpa [g, relabelVars_def] using hy
          · obtain ⟨y, hy1, hy2⟩ := hjab.2
            refine ⟨fun k ↦ y (e k), ?_, ?_⟩
            · simpa using hy1
            · simpa [g, relabelVars_def] using hy2
        have hns_g : ¬ (S.card = 1 ∧ g = fun _ ↦ !b) := by
          rintro ⟨hc1, hc⟩
          apply hns
          refine ⟨hc1, funext fun z ↦ ?_⟩
          have := congrFun hc (fun u ↦ z (e.symm u))
          simpa [g, relabelVars_def] using this
        have hS_eq : canalizingLayerSet f = S :=
          canalizingLayerSet_reconstructFromLayer hSne a b hg_ne hno_g
        have hnot2 : ¬ HasTwoCanalizedOutputs f :=
          not_hasTwoCanalizedOutputs_reconstructFromLayer hSne a b hg_ne hno_g hns_g
        have hdep_g : BooleanFunction.canalizingDepth g = k - S.card := by
          simpa [g, canalizingDepth_relabelVars] using hdep
        have hdep_f : BooleanFunction.canalizingDepth f = k := by
          rw [canalizingDepth_reconstructFromLayer hSne a b hg_ne hno_g hns_g, hdep_g]
          omega
        have hcan_f : BooleanFunction.IsCanalizing f :=
          canalizingLayerSet_nonempty_iff.mp (hS_eq ▸ hSne)
        obtain ⟨i₀, hi₀⟩ := hSne
        have hb_eq : layerOutput f = b :=
          (output_eq_layerOutput_of_not_hasTwoCanalizedOutputs hcan_f hnot2
            (isCanalizingVar_reconstructFromLayer_mem a b hg_ne ⟨i₀, hi₀⟩)).symm
        have ha_eq : (fun i : S ↦ layerInput f i.1) = a := by
          ext i
          exact (isCanalizingVar_layerInput_layerOutput
            (by rw [hS_eq]; exact i.2)).input_eq_of_output_eq
            hb_eq (isCanalizingVar_reconstructFromLayer_mem a b hg_ne i)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep_f, hnot2⟩,
          hS_eq⟩, ?_⟩
        refine Prod.ext ha_eq (Prod.ext hb_eq ?_)
        funext z
        dsimp only [toFun]
        have hfun :
            (fun j : Fin n ↦ if hj : j ∈ S then !(layerInput f j) else z (e.symm ⟨j, hj⟩)) =
            (fun j : Fin n ↦ if hj : j ∈ S then !(a ⟨j, hj⟩) else z (e.symm ⟨j, hj⟩)) := by
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte]
            exact congrArg Bool.not (congrFun ha_eq ⟨j, hj⟩)
          · simp only [hj, ↓reduceDIte]
        change f _ = h z
        rw [hfun]
        have hrec := reconstructFromLayer_apply_off S a b g (fun u ↦ z (e.symm u))
        dsimp only [f]
        rw [hrec]
        simp [g, relabelVars_def]
    rw [hbij_fiber, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    have hvalid_card :
        ValidBG.card =
          if k - S.card = 0 then
            if S.card = 1 then 2 * (numDepthBooleanFuns m 0 - 2)
            else 2 * (numDepthBooleanFuns m 0 - 1)
          else if k - S.card = 1 then
            numDepthBooleanFuns m 1 - 2 * m
          else
            numDepthBooleanFuns m (k - S.card) := by
      by_cases hd0 : k - S.card = 0
      · simp only [hd0, ↓reduceIte]
        simpa [ValidBG, hd0] using card_validPairs_zero m S.card hs1
      · simp only [hd0, ↓reduceIte]
        have hd1 : 1 ≤ k - S.card := Nat.pos_of_ne_zero hd0
        simpa [ValidBG] using card_validPairs_pos m S.card (k - S.card) hs1 hd1
    rw [hvalid_card]
  have hT_split :
      ∑ S ∈ T,
        2 ^ S.card *
          (if k - S.card = 0 then
            if S.card = 1 then 2 * (numDepthBooleanFuns (n - S.card) 0 - 2)
            else 2 * (numDepthBooleanFuns (n - S.card) 0 - 1)
          else if k - S.card = 1 then
            numDepthBooleanFuns (n - S.card) 1 - 2 * (n - S.card)
          else
            numDepthBooleanFuns (n - S.card) (k - S.card)) =
      ∑ s ∈ Finset.Icc 1 k,
        Nat.choose n s * 2 ^ s *
          (if k - s = 0 then
            if s = 1 then 2 * (numDepthBooleanFuns (n - s) 0 - 2)
            else 2 * (numDepthBooleanFuns (n - s) 0 - 1)
          else if k - s = 1 then
            numDepthBooleanFuns (n - s) 1 - 2 * (n - s)
          else
            numDepthBooleanFuns (n - s) (k - s)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.Icc 1 k) (g := Finset.card)
      (fun S hS ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.mem_Icc.mpr hS)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hpow_filt :
        (T.filter fun S ↦ S.card = s) = Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, Finset.mem_Icc] at hs ⊢
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨hs, rfl⟩
    rw [hpow_filt]
    have hconst :
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          2 ^ S.card *
            (if k - S.card = 0 then
              if S.card = 1 then 2 * (numDepthBooleanFuns (n - S.card) 0 - 2)
              else 2 * (numDepthBooleanFuns (n - S.card) 0 - 1)
            else if k - S.card = 1 then
              numDepthBooleanFuns (n - S.card) 1 - 2 * (n - S.card)
            else
              numDepthBooleanFuns (n - S.card) (k - S.card)) =
        ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          2 ^ s *
            (if k - s = 0 then
              if s = 1 then 2 * (numDepthBooleanFuns (n - s) 0 - 2)
              else 2 * (numDepthBooleanFuns (n - s) 0 - 1)
            else if k - s = 1 then
              numDepthBooleanFuns (n - s) 1 - 2 * (n - s)
            else
              numDepthBooleanFuns (n - s) (k - s)) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  rw [numDepthBooleanFuns_def, hsplit_top, Finset.card_union_of_disjoint hdisj_top, htwo_card,
    hfib_uniq, Finset.sum_congr rfl hS_fiber, hT_split]

/-- Exact formula for $C(n, 0)$ via $N(n) = \sum_{k=0}^n C(n, k)$. -/
theorem numDepthBooleanFuns_zero_eq_sub (n : ℕ) :
    numDepthBooleanFuns n 0 =
      2 ^ (2 ^ n) - ∑ k ∈ Finset.Icc 1 n, numDepthBooleanFuns n k := by
  have hsum := numBooleanFuns_eq_sum_depth n
  rw [numBooleanFuns_eq_two_pow_two_pow] at hsum
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  omega


end DepthRecurrence

end Papers.arxiv_2510_26556
