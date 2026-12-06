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

public import Papers.arxiv_2510_26556.ExtendedMonomial

/-!
# First-Layer Peeling and Subcube Induction for Extended Monomial Forms

Provides the inductive layer-peeling and subcube-lifting machinery used to prove existence and
uniqueness of the extended monomial representation (Theorem 2.5, `thm:he`) in
`Papers.«arxiv-2510.26556».ExtendedMonomialForm` for Claus Kadelka,
*"On the number of non-degenerate canalizing Boolean functions"* (`arXiv:2510.26556v1`).

## Main declarations

- `Papers.«arxiv-2510.26556».evalNestedLayers_append_ne_of_all_one`: injectivity propagation across
  prefix layers whose variables take non-canalizing inputs.
- `Papers.«arxiv-2510.26556».pairwise_vars_disjoint_of_ne`: pairwise disjointness of distinct
  layers in a pairwise-disjoint layer list.
- `Papers.«arxiv-2510.26556».validForm_uniqueOutput_peel`: inductive step constructing and proving
  uniqueness of the extended monomial form when $f$ is canalizing with a unique canalized output.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Helper Lemmas for Nested Layer Evaluation and Lifting -/

private lemma zmod2_one_add_ne (q : ZMod 2) : 1 + q ≠ q := by
  rw [add_comm]; exact zmod2_add_one_ne q

lemma evalNestedLayers_cons_one_add {n : ℕ} (L : CanalizingLayer n)
    (rest : List (CanalizingLayer n)) (pC : (Fin n → Bool) → ZMod 2) (q : ZMod 2)
    (x : Fin n → Bool) :
    evalNestedLayers (L :: rest) pC (1 + q) x = evalNestedLayers (L :: rest) pC 1 x + q := by
  cases rest with
  | nil =>
    rw [evalNestedLayers_singleton, evalNestedLayers_singleton]
    rcases zmod2_eq_zero_or_one (L.eval x) with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul]; ring
  | cons L₂ rest₂ =>
    rw [evalNestedLayers_cons, evalNestedLayers_cons]
    split_ifs <;> ring

lemma evalNestedLayers_append_ne_of_all_one {n : ℕ} (tail : List (CanalizingLayer n))
    (pC : (Fin n → Bool) → ZMod 2) (x y : Fin n → Bool)
    (htail : ∀ r' : ZMod 2, evalNestedLayers tail pC r' x ≠ evalNestedLayers tail pC r' y) :
    ∀ (ls : List (CanalizingLayer n)) (q' : ZMod 2),
      (∀ L ∈ ls, L.eval x = 1 ∧ L.eval y = 1) →
      evalNestedLayers (ls ++ tail) pC q' x ≠ evalNestedLayers (ls ++ tail) pC q' y := by
  intro ls; induction ls with
  | nil => intro q' _; exact htail q'
  | cons L rest ih =>
    intro q' hall
    cases hlist : rest ++ tail with
    | nil =>
      have hrest_nil : rest = [] := (List.append_eq_nil_iff.mp hlist).1
      have htail_nil : tail = [] := (List.append_eq_nil_iff.mp hlist).2
      subst hrest_nil; subst htail_nil
      rw [List.cons_append, List.append_nil, evalNestedLayers_singleton,
        evalNestedLayers_singleton, (hall L List.mem_cons_self).1,
        (hall L List.mem_cons_self).2, one_mul, one_mul]
      simpa using htail q'
    | cons L₂ rest₂ =>
      have hstep : ∀ z : Fin n → Bool, L.eval z = 1 →
          evalNestedLayers (L :: (rest ++ tail)) pC q' z =
            evalNestedLayers (rest ++ tail) pC 1 z + q' := by
        intro z hLz
        rw [hlist, evalNestedLayers_cons,
          ite_eq_right_iff.mpr (fun h0 ↦ by rw [hLz] at h0; cases h0)]
      rw [List.cons_append, hstep x (hall L List.mem_cons_self).1,
        hstep y (hall L List.mem_cons_self).2]
      intro heq
      have h1 : evalNestedLayers (rest ++ tail) pC 1 x =
          evalNestedLayers (rest ++ tail) pC 1 y := by
        have := congrArg (· + q') heq
        simpa [add_assoc, zmod2_add_self] using this
      exact ih 1 (fun L' hL' ↦ hall L' (List.mem_cons_of_mem L hL')) h1

lemma pairwise_vars_disjoint_of_ne {n : ℕ} {ls : List (CanalizingLayer n)}
    (hpw : (ls.map CanalizingLayer.vars).Pairwise Disjoint)
    {L₁ L₂ : CanalizingLayer n} (h1 : L₁ ∈ ls) (h2 : L₂ ∈ ls) (hne : L₁ ≠ L₂) :
    Disjoint L₁.vars L₂.vars := by
  induction ls with
  | nil => cases h1
  | cons L rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hpw.1 L₂.vars (List.mem_map.mpr ⟨L₂, h2', rfl⟩)
    · exact (hpw.1 L₁.vars (List.mem_map.mpr ⟨L₁, h1', rfl⟩)).symm
    · exact ih hpw.2 h1' h2'

section PeelingHelpers

private noncomputable def firstCanalizingLayer {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hcan : BooleanFunction.IsCanalizing f) : CanalizingLayer n where
  vars := canalizingLayerSet f
  shift := fun j ↦ if j ∈ canalizingLayerSet f then boolEquivZMod2 (layerInput f j) else 0
  nonempty := canalizingLayerSet_nonempty_iff.mpr hcan
  support_shift := fun _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj

private lemma firstCanalizingLayer_eval_one_of_mem {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hcan : BooleanFunction.IsCanalizing f) (x : Fin n → Bool)
    (hx : ∀ v ∈ canalizingLayerSet f, x v = !(layerInput f v)) :
    (firstCanalizingLayer f hcan).eval x = 1 := by
  refine (layer_eval_eq_one_iff _ x).mpr fun v hv ↦ ?_
  dsimp only [firstCanalizingLayer] at hv ⊢
  rw [hx v hv, ite_eq_left_iff.mpr (fun h ↦ absurd hv h), boolEquivZMod2.symm_apply_apply]

private noncomputable def liftLayerInput {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (e : Fin m ≃ {u : Fin n // u ∉ canalizingLayerSet f}) (y : Fin m → Bool) : Fin n → Bool :=
  fun v ↦ if hv : v ∈ canalizingLayerSet f then !(layerInput f v) else y (e.symm ⟨v, hv⟩)

private lemma liftLayerInput_eval_one {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (hcan : BooleanFunction.IsCanalizing f)
    (e : Fin m ≃ {u : Fin n // u ∉ canalizingLayerSet f}) (y : Fin m → Bool) :
    (firstCanalizingLayer f hcan).eval (liftLayerInput e y) = 1 :=
  firstCanalizingLayer_eval_one_of_mem f hcan _ fun v hv ↦ by simp [liftLayerInput, hv]

private lemma liftLayerInput_proj {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (e : Fin m ≃ {u : Fin n // u ∉ canalizingLayerSet f}) (y : Fin m → Bool) :
    (fun k ↦ liftLayerInput e y (e k).1) = y := by
  funext k; simp [liftLayerInput, (e k).2]

private lemma evalNestedLayers_map_lift {n m : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ {u : Fin n // u ∉ S}) (ls : List (CanalizingLayer m))
    (core_g : (Fin m → Bool) → Bool) (q' : ZMod 2) (x : Fin n → Bool) :
    evalNestedLayers (ls.map (liftLayer e))
      (fun z ↦ boolEquivZMod2 (core_g (fun k ↦ z (e k).1))) q' x =
      evalNestedLayers ls (fun z ↦ boolEquivZMod2 (core_g z)) q' (fun k ↦ x (e k).1) := by
  induction ls generalizing q' with
  | nil => simp
  | cons L rest ih =>
    cases rest with
    | nil => simp only [List.map_cons, List.map_nil, evalNestedLayers_singleton, liftLayer_eval]
    | cons L₂ rest₂ =>
      rw [List.map_cons, List.map_cons, evalNestedLayers_cons, evalNestedLayers_cons,
        liftLayer_eval]
      split_ifs with h0
      · rfl
      · rw [← List.map_cons, ih 1]

private lemma essentialVars_liftCore_iff {n m : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ {u : Fin n // u ∉ S}) (core_g : (Fin m → Bool) → Bool) (k : Fin n) :
    k ∈ essentialVars (fun x : Fin n → Bool ↦ core_g (fun j ↦ x (e j).1)) ↔
      ∃ k' : Fin m, k = (e k').1 ∧ k' ∈ essentialVars core_g := by
  rw [mem_essentialVars_iff]
  refine ⟨fun ⟨x, hne⟩ ↦ ?_, fun ⟨k', hk', hk'_ess⟩ ↦ ?_⟩
  · by_cases hkS : k ∈ S
    · exfalso; apply hne; dsimp only; congr 1; funext j
      rw [flipCoord_of_ne x (fun heq : (e j).1 = k ↦ (e j).2 (heq ▸ hkS))]
    · refine ⟨e.symm ⟨k, hkS⟩, congrArg Subtype.val (e.apply_symm_apply ⟨k, hkS⟩).symm, ?_⟩
      rw [mem_essentialVars_iff]
      refine ⟨fun j ↦ x (e j).1, ?_⟩
      have hflip : flipCoord (e.symm ⟨k, hkS⟩) (fun j ↦ x (e j).1) =
          fun j ↦ flipCoord k x (e j).1 := by
        funext j
        by_cases hjk : j = e.symm ⟨k, hkS⟩
        · subst hjk; simp
        · have hne_k : (e j).1 ≠ k := fun heq ↦
            hjk ((e.symm_apply_eq.mpr (Subtype.ext heq.symm)).symm)
          rw [flipCoord_of_ne (fun j ↦ x (e j).1) hjk, flipCoord_of_ne x hne_k]
      rwa [hflip]
  · subst hk'
    obtain ⟨y, hy⟩ := mem_essentialVars_iff.mp hk'_ess
    let x : Fin n → Bool := fun u ↦ if hu : u ∈ S then false else y (e.symm ⟨u, hu⟩)
    refine ⟨x, ?_⟩
    have h1 : (fun j ↦ flipCoord (e k').1 x (e j).1) = flipCoord k' y := by
      funext j
      by_cases hjk : j = k'
      · subst hjk; simp [x, (e j).2]
      · have hne : (e j).1 ≠ (e k').1 := fun heq ↦ hjk (e.injective (Subtype.ext heq))
        rw [flipCoord_of_ne x hne, flipCoord_of_ne y hjk]; simp [x, (e j).2]
    have h2 : (fun j ↦ x (e j).1) = y := by funext j; simp [x, (e j).2]
    dsimp only; rw [h1, h2]; exact hy

private lemma isCanalizing_liftCore_iff {n m : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ {u : Fin n // u ∉ S}) (core_g : (Fin m → Bool) → Bool) :
    IsCanalizing (fun x : Fin n → Bool ↦ core_g (fun j ↦ x (e j).1)) ↔ IsCanalizing core_g := by
  refine ⟨fun hcan ↦ ?_, fun hcan ↦ ?_⟩
  · obtain ⟨u, a, b, huab⟩ := (isCanalizing_iff _).mp hcan
    obtain ⟨k', rfl, _⟩ := (essentialVars_liftCore_iff e core_g u).mp
      (mem_essentialVars_iff.mpr huab.isEssential)
    rw [isCanalizing_iff]
    refine ⟨k', a, b, fun y hyk ↦ ?_, ?_⟩
    · let x : Fin n → Bool := fun v ↦ if hv : v ∈ S then false else y (e.symm ⟨v, hv⟩)
      have hx_sub : (fun j ↦ x (e j).1) = y := by funext j; simp [x, (e j).2]
      have h1 := huab.1 x (by simpa [x, (e k').2] using hyk)
      dsimp only at h1; rwa [hx_sub] at h1
    · obtain ⟨x₀, hx₀k, hx₀b⟩ := huab.2
      exact ⟨fun j ↦ x₀ (e j).1, hx₀k, hx₀b⟩
  · obtain ⟨k', a, b, hk'ab⟩ := (isCanalizing_iff _).mp hcan
    rw [isCanalizing_iff]
    refine ⟨(e k').1, a, b, fun x hx ↦ hk'ab.1 (fun j ↦ x (e j).1) hx, ?_⟩
    obtain ⟨y₀, hy₀k, hy₀b⟩ := hk'ab.2
    let x₀ : Fin n → Bool := fun v ↦ if hv : v ∈ S then false else y₀ (e.symm ⟨v, hv⟩)
    have hsub : (fun j ↦ x₀ (e j).1) = y₀ := by funext j; simp [x₀, (e j).2]
    exact ⟨x₀, by simp [x₀, (e k').2, hy₀k], by dsimp only; rwa [hsub]⟩

private lemma not_isCanalizing_not {n : ℕ} {g : (Fin n → Bool) → Bool} (hnc : ¬IsCanalizing g) :
    ¬IsCanalizing (fun x ↦ !(g x)) := by
  intro hcan
  obtain ⟨i, a, b, hiab⟩ := (isCanalizing_iff _).mp hcan
  apply hnc; rw [isCanalizing_iff]
  refine ⟨i, a, !b, fun x hxi ↦ ?_, ?_⟩
  · have h1 := hiab.1 x hxi
    cases hgx : g x <;> cases b <;> simp_all
  · obtain ⟨x₀, hx₀i, hx₀b⟩ := hiab.2
    exact ⟨x₀, hx₀i, fun hgx ↦ hx₀b (by dsimp only; rw [hgx, Bool.not_not])⟩

private lemma validForm_head_unique {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hcan : BooleanFunction.IsCanalizing f)
    (hno_two : ¬∃ i a, IsCanalizingVar f i a false ∧ IsCanalizingVar f i (!a) true)
    {layers : List (CanalizingLayer n)} {core : (Fin n → Bool) → Bool} {q' : ZMod 2}
    (hvalid : IsValidExtendedMonomialForm f layers core q') :
    ∃ rest, layers = firstCanalizingLayer f hcan :: rest ∧
      q' = boolEquivZMod2 (layerOutput f) := by
  let S := canalizingLayerSet f
  let b₁ := layerOutput f
  let q := boolEquivZMod2 b₁
  let L₁ := firstCanalizingLayer f hcan
  have hunique_can : ∀ i a b, IsCanalizingVar f i a b →
      i ∈ S ∧ a = layerInput f i ∧ b = b₁ := by
    intro i a b hiab
    have hiS : i ∈ S := mem_canalizingLayerSet_iff.mpr ⟨a, b, hiab⟩
    have hstd := isCanalizingVar_layerInput_layerOutput hiS
    have hb : b = b₁ := by
      by_contra hne_b
      have hb_eq : b = !b₁ := by cases h1' : b <;> cases h2' : b₁ <;> simp_all
      by_cases ha : a = layerInput f i
      · have h1 := (isCanalizingVar_def f i a b).mp hiab |>.1 (fun _ ↦ layerInput f i) ha.symm
        have h2 :=
          (isCanalizingVar_def f i (layerInput f i) b₁).mp hstd |>.1 (fun _ ↦ layerInput f i) rfl
        exact hne_b (h1.symm.trans h2)
      · have ha_eq : a = !(layerInput f i) := by
          cases h1' : a <;> cases h2' : layerInput f i <;> simp_all
        rw [ha_eq, hb_eq] at hiab
        change IsCanalizingVar f i (!(layerInput f i)) (!(layerOutput f)) at hiab
        rcases Bool.eq_false_or_eq_true (layerOutput f) with hb₁ | hb₁
        · rw [hb₁] at hstd hiab
          exact hno_two ⟨i, !(layerInput f i), by simpa using hiab, by simpa using hstd⟩
        · rw [hb₁] at hstd hiab
          exact hno_two ⟨i, layerInput f i, hstd, by simpa using hiab⟩
    have ha : a = layerInput f i := by
      by_contra hne_a
      have ha_eq : a = !(layerInput f i) := by
        cases h1' : a <;> cases h2' : layerInput f i <;> simp_all
      rw [ha_eq, hb] at hiab
      have hconst : ∀ x : Fin n → Bool, f x = b₁ := fun x ↦ by
        by_cases hxi : x i = layerInput f i
        · exact (isCanalizingVar_def f i (layerInput f i) b₁).mp hstd |>.1 x hxi
        · have hxni : x i = !(layerInput f i) := by
            cases h1' : x i <;> cases h2' : layerInput f i <;> simp_all
          exact (isCanalizingVar_def f i (!(layerInput f i)) b₁).mp hiab |>.1 x hxni
      exact BooleanFunction.not_isCanalizing_const b₁ (funext hconst ▸ hcan)
    exact ⟨hiS, ha, hb⟩
  obtain ⟨L, rest, rfl⟩ : ∃ L rest, layers = L :: rest := by
    cases layers with
    | nil =>
      have hcore_eq : core = f := funext fun x ↦ by
        have hx := hvalid.1 x
        have hq'0 : q' = 0 := hvalid.2.2.2.2.2.2.2 rfl
        rw [evalNestedLayers_nil, hq'0, add_zero] at hx
        exact (boolEquivZMod2.injective hx).symm
      exact False.elim (hvalid.2.2.2.1 (hcore_eq ▸ ((isCanalizing_iff f).mpr hcan)))
    | cons L rest => exact ⟨L, rest, rfl⟩
  obtain ⟨i₀, hi₀⟩ := L.nonempty
  obtain ⟨_, _, hq'_eq⟩ := hunique_can i₀ _ _ (head_isCanalizingVar_of_validForm hvalid hi₀)
  have hq' : q' = q := by
    dsimp only [q]; rw [← hq'_eq, boolEquivZMod2.apply_symm_apply]
  have hvars : L.vars = S := by
    ext j
    refine ⟨fun hj ↦ (hunique_can j _ _ (head_isCanalizingVar_of_validForm hvalid hj)).1,
      fun hjS ↦ ?_⟩
    by_contra hjL
    have hcan_j := isCanalizingVar_layerInput_layerOutput hjS
    let mkX (w : Fin n → Bool) : Fin n → Bool := fun k ↦
      if k ∈ L.vars then !(boolEquivZMod2.symm (L.shift k))
      else if k = j then layerInput f j else w k
    have hmkX_L : ∀ w, L.eval (mkX w) = 1 := fun w ↦
      (layer_eval_eq_one_iff L _).mpr fun k hk ↦ by simp [mkX, hk]
    have hcontra : ∀ w : Fin n → Bool,
        evalNestedLayers (L :: rest) (fun y ↦ boolEquivZMod2 (core y)) q' (mkX w) = 1 + q' →
          False := by
      intro w heval
      have hfx := hvalid.1 (mkX w)
      rw [heval, hq', (isCanalizingVar_def f j (layerInput f j) b₁).mp hcan_j |>.1
        (mkX w) (by simp [mkX, hjL])] at hfx
      exact zmod2_one_add_ne q hfx.symm
    cases rest with
    | nil =>
      have hnot_all_true : core ≠ (fun _ ↦ true) := fun hct ↦
        hcontra (fun _ ↦ false) (by
          rw [evalNestedLayers_singleton, hmkX_L, hct, one_mul]; rfl)
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, core y₀ = false := by
        by_contra hall; exact hnot_all_true (funext fun y ↦ by cases h : core y <;> simp_all)
      by_cases hj_core : j ∈ essentialVars core
      · have hnot_can_j : ¬IsCanalizingVar core j (layerInput f j) b₁ :=
          fun hc ↦ hvalid.2.2.2.1 ((isCanalizing_iff core).mpr ⟨j, layerInput f j, b₁, hc⟩)
        rw [isCanalizingVar_def, not_and_or] at hnot_can_j
        rcases hnot_can_j with hna | hne'
        · push Not at hna
          obtain ⟨z, hzj, hzb⟩ := hna
          change ¬core z = layerOutput f at hzb
          rcases Bool.eq_false_or_eq_true (layerOutput f) with hb₁ | hb₁
          · have hcore_zero_on : ∀ w : Fin n → Bool, w j = layerInput f j → core w = false := by
              intro w hwj
              cases hcw : core w with
              | false => rfl
              | true =>
                exfalso; refine hcontra w ?_
                have hcore_w : core (mkX w) = true := by
                  rw [← hcw]
                  refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
                  have hkL : k ∉ L.vars := fun hm ↦
                    hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L] k).mpr ⟨L, by simp, hm⟩)
                  by_cases hkj : k = j
                  · subst hkj; simp [mkX, hkL, hwj]
                  · simp [mkX, hkL, hkj]
                rw [evalNestedLayers_singleton, hmkX_L, hcore_w, one_mul]; rfl
            obtain ⟨z₀, hz₀⟩ := hvalid.2.2.2.2.1
            have hzj0 : z₀ j ≠ layerInput f j := fun heq ↦ by
              have := hcore_zero_on z₀ heq; rw [hz₀] at this; cases this
            exact hvalid.2.2.2.1 ((isCanalizing_iff core).mpr
              ⟨j, layerInput f j, false,
                (isCanalizingVar_def core j (layerInput f j) false).mpr
                  ⟨hcore_zero_on, ⟨z₀, hzj0, by simp [hz₀]⟩⟩⟩)
          · have hz_true : core z = true := by
              rw [hb₁] at hzb
              cases hcz : core z with
              | false => exact absurd hcz hzb
              | true => rfl
            refine hcontra z ?_
            have hcore_z : core (mkX z) = true := by
              rw [← hz_true]
              refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
              have hkL : k ∉ L.vars := fun hm ↦
                hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L] k).mpr ⟨L, by simp, hm⟩)
              by_cases hkj : k = j
              · subst hkj; simp [mkX, hkL, hzj]
              · simp [mkX, hkL, hkj]
            rw [evalNestedLayers_singleton, hmkX_L, hcore_z, one_mul]; rfl
        · push Not at hne'
          change ∀ x : Fin n → Bool, x j ≠ layerInput f j → core x = layerOutput f at hne'
          rcases Bool.eq_false_or_eq_true (layerOutput f) with hb₁ | hb₁
          · have hcore_zero_on : ∀ z : Fin n → Bool, z j = layerInput f j → core z = false := by
              intro z hzj
              have hcore_z : core (mkX z) = core z := by
                refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
                have hkL : k ∉ L.vars := fun hm ↦
                  hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L] k).mpr ⟨L, by simp, hm⟩)
                by_cases hkj : k = j
                · subst hkj; simp [mkX, hkL, hzj]
                · simp [mkX, hkL, hkj]
              have hfx := hvalid.1 (mkX z)
              rw [evalNestedLayers_singleton, hmkX_L, hcore_z, one_mul, hq',
                (isCanalizingVar_def f j (layerInput f j) b₁).mp hcan_j |>.1
                  (mkX z) (by simp [mkX, hjL])] at hfx
              change boolEquivZMod2 (layerOutput f) = boolEquivZMod2 (core z) +
                boolEquivZMod2 (layerOutput f) at hfx
              rw [hb₁] at hfx
              cases hcz : core z
              · rfl
              · rw [hcz] at hfx; exact absurd hfx (by decide)
            obtain ⟨z₀, hz₀⟩ := hvalid.2.2.2.2.1
            have hzj0 : z₀ j ≠ layerInput f j := fun heq ↦ by
              have := hcore_zero_on z₀ heq; rw [hz₀] at this; cases this
            exact hvalid.2.2.2.1 ((isCanalizing_iff core).mpr
              ⟨j, layerInput f j, false,
                (isCanalizingVar_def core j (layerInput f j) false).mpr
                  ⟨hcore_zero_on, ⟨z₀, hzj0, by simp [hz₀]⟩⟩⟩)
          · obtain ⟨z₀, hz₀⟩ := hvalid.2.2.2.2.1
            by_cases hzj0 : z₀ j = layerInput f j
            · refine hcontra z₀ ?_
              have hcore_z : core (mkX z₀) = true := by
                rw [← hz₀]
                refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
                have hkL : k ∉ L.vars := fun hm ↦
                  hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L] k).mpr ⟨L, by simp, hm⟩)
                by_cases hkj : k = j
                · subst hkj; simp [mkX, hkL, hzj0]
                · simp [mkX, hkL, hkj]
              rw [evalNestedLayers_singleton, hmkX_L, hcore_z, one_mul]; rfl
            · have hzb := hne' z₀ hzj0; rw [hb₁, hz₀] at hzb; cases hzb
      · obtain ⟨z₀, hz₀⟩ := hvalid.2.2.2.2.1
        refine hcontra z₀ ?_
        have hcore_z : core (mkX z₀) = true := by
          rw [← hz₀]
          refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
          have hkL : k ∉ L.vars := fun hm ↦
            hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L] k).mpr ⟨L, by simp, hm⟩)
          have hkj : k ≠ j := fun heq ↦ hj_core (heq ▸ hk)
          simp [mkX, hkL, hkj]
        rw [evalNestedLayers_singleton, hmkX_L, hcore_z, one_mul]; rfl
    | cons L₂ rest₂ =>
      obtain ⟨k₂, hk₂⟩ := L₂.nonempty
      have hdisj12 : Disjoint L.vars L₂.vars :=
        (List.pairwise_cons.mp hvalid.2.1).1 L₂.vars (List.mem_map.mpr ⟨L₂, by simp, rfl⟩)
      let w₂ : Fin n → Bool := fun k ↦ boolEquivZMod2.symm (L₂.shift k)
      by_cases hjL2 : j ∈ L₂.vars
      · by_cases hcard2 : 2 ≤ L₂.vars.card
        · obtain ⟨j', hj', hj'ne⟩ := Finset.exists_mem_ne hcard2 j
          have hL2' : L₂.eval (mkX w₂) = 0 := (layer_eval_eq_zero_iff L₂ _).mpr
            ⟨j', hj', by simp [mkX, w₂, Finset.disjoint_right.mp hdisj12 hj', hj'ne]⟩
          refine hcontra w₂ ?_
          rw [evalNestedLayers_cons,
            ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
            evalNestedLayers_of_head_eq_zero hL2']
        · have hcard1 : L₂.vars.card = 1 :=
            Nat.le_antisymm (by omega) (Finset.card_pos.mpr ⟨j, hjL2⟩)
          have hL2_sing : L₂.vars = {j} := by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
            rw [hw] at hjL2; rw [hw, Finset.mem_singleton.mp hjL2]
          by_cases hshift_eq : layerInput f j = boolEquivZMod2.symm (L₂.shift j)
          · have hL2' : L₂.eval (mkX w₂) = 0 :=
              (layer_eval_eq_zero_iff L₂ _).mpr ⟨j, hjL2, by simp [mkX, hjL, hshift_eq]⟩
            refine hcontra w₂ ?_
            rw [evalNestedLayers_cons,
              ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
              evalNestedLayers_of_head_eq_zero hL2']
          · have hL2_1 : ∀ w, L₂.eval (mkX w) = 1 := fun w ↦
              (layer_eval_eq_one_iff L₂ _).mpr fun k hk ↦ by
                rw [hL2_sing, Finset.mem_singleton] at hk; subst hk
                simp only [mkX, hjL, ↓reduceIte]
                cases h1' : layerInput f k <;>
                  cases h2' : boolEquivZMod2.symm (L₂.shift k) <;> simp_all
            cases rest₂ with
            | nil =>
              have hnot_all_true : core ≠ (fun _ ↦ true) := fun hct ↦ by
                have hge2 := hvalid.2.2.2.2.2.1 hct (by simp) (List.cons_ne_nil L [L₂])
                simp [hcard1] at hge2
              obtain ⟨y₀, hy₀⟩ : ∃ y₀, core y₀ = false := by
                by_contra hall
                exact hnot_all_true (funext fun y ↦ by cases h : core y <;> simp_all)
              refine hcontra y₀ ?_
              have hcore_x : core (mkX y₀) = false := by
                rw [← hy₀]
                refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
                have hnot_u := hvalid.2.2.1 k hk
                have hkL : k ∉ L.vars := fun hm ↦
                  hnot_u ((mem_layerVarsUnion_iff [L, L₂] k).mpr ⟨L, by simp, hm⟩)
                have hkj : k ≠ j := fun heq ↦
                  hnot_u ((mem_layerVarsUnion_iff [L, L₂] k).mpr ⟨L₂, by simp, heq ▸ hjL2⟩)
                simp [mkX, hkL, hkj]
              rw [evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
                evalNestedLayers_singleton, hL2_1, hcore_x]
              change (1 * 0 + 1) + q' = 1 + q'; ring
            | cons L₃ rest₃ =>
              obtain ⟨k₃, hk₃⟩ := L₃.nonempty
              have hdisj23 : Disjoint L₂.vars L₃.vars :=
                (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).1 L₃.vars
                  (List.mem_map.mpr ⟨L₃, List.mem_cons_self, rfl⟩)
              have hdisj13 : Disjoint L.vars L₃.vars :=
                (List.pairwise_cons.mp hvalid.2.1).1 L₃.vars
                  (List.mem_map.mpr ⟨L₃, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
              cases rest₃ with
              | nil =>
                obtain ⟨z₀, hz₀⟩ := hvalid.2.2.2.2.1
                let w₃ : Fin n → Bool := fun k ↦
                  if k ∈ L₃.vars then !(boolEquivZMod2.symm (L₃.shift k)) else z₀ k
                have hL3_1 : L₃.eval (mkX w₃) = 1 :=
                  (layer_eval_eq_one_iff L₃ _).mpr fun k hk ↦ by
                    have hk3_ne : k ≠ j := fun heq ↦
                      Finset.disjoint_left.mp hdisj23 hjL2 (heq ▸ hk)
                    simp [mkX, w₃, Finset.disjoint_right.mp hdisj13 hk, hk3_ne, hk]
                have hcore_x : core (mkX w₃) = true := by
                  rw [← hz₀]
                  refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
                  have hnot_u := hvalid.2.2.1 k hk
                  have hkL : k ∉ L.vars := fun hm ↦
                    hnot_u ((mem_layerVarsUnion_iff [L, L₂, L₃] k).mpr ⟨L, by simp, hm⟩)
                  have hkj : k ≠ j := fun heq ↦
                    hnot_u ((mem_layerVarsUnion_iff [L, L₂, L₃] k).mpr
                      ⟨L₂, by simp, heq ▸ hjL2⟩)
                  have hkL3 : k ∉ L₃.vars := fun hm ↦
                    hnot_u ((mem_layerVarsUnion_iff [L, L₂, L₃] k).mpr ⟨L₃, by simp, hm⟩)
                  simp [mkX, w₃, hkL, hkj, hkL3]
                have hbt : boolEquivZMod2 true = 1 := by decide
                refine hcontra w₃ ?_
                rw [evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
                  evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL2_1] at h0; cases h0),
                  evalNestedLayers_singleton, hL3_1, hcore_x, one_mul, hbt,
                  zmod2_add_self 1, zero_add]
              | cons L₄ rest₄ =>
                obtain ⟨k₄, hk₄⟩ := L₄.nonempty
                have hdisj34 : Disjoint L₃.vars L₄.vars :=
                  (List.pairwise_cons.mp
                    (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).2).1 L₄.vars
                    (List.mem_map.mpr ⟨L₄, List.mem_cons_self, rfl⟩)
                have hdisj24 : Disjoint L₂.vars L₄.vars :=
                  (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).1 L₄.vars
                    (List.mem_map.mpr ⟨L₄, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
                have hdisj14 : Disjoint L.vars L₄.vars :=
                  (List.pairwise_cons.mp hvalid.2.1).1 L₄.vars
                    (List.mem_map.mpr
                      ⟨L₄, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                        rfl⟩)
                let w₃ : Fin n → Bool := fun k ↦
                  if k ∈ L₃.vars then !(boolEquivZMod2.symm (L₃.shift k))
                  else boolEquivZMod2.symm (L₄.shift k)
                have hL3_1 : L₃.eval (mkX w₃) = 1 :=
                  (layer_eval_eq_one_iff L₃ _).mpr fun k hk ↦ by
                    have hk3_ne : k ≠ j := fun heq ↦
                      Finset.disjoint_left.mp hdisj23 hjL2 (heq ▸ hk)
                    simp [mkX, w₃, Finset.disjoint_right.mp hdisj13 hk, hk3_ne, hk]
                have hL4_0 : L₄.eval (mkX w₃) = 0 :=
                  (layer_eval_eq_zero_iff L₄ _).mpr ⟨k₄, hk₄, by
                    have hk4_ne : k₄ ≠ j := fun heq ↦
                      Finset.disjoint_left.mp hdisj24 hjL2 (heq ▸ hk₄)
                    simp [mkX, w₃, Finset.disjoint_right.mp hdisj14 hk₄, hk4_ne,
                      Finset.disjoint_right.mp hdisj34 hk₄]⟩
                refine hcontra w₃ ?_
                rw [evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
                  evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL2_1] at h0; cases h0),
                  evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL3_1] at h0; cases h0),
                  evalNestedLayers_of_head_eq_zero hL4_0, zmod2_add_self 1, zero_add]
      · have hL2' : L₂.eval (mkX w₂) = 0 :=
          (layer_eval_eq_zero_iff L₂ _).mpr ⟨k₂, hk₂, by
            have hk2_ne : k₂ ≠ j := fun heq ↦ hjL2 (heq ▸ hk₂)
            simp [mkX, w₂, Finset.disjoint_right.mp hdisj12 hk₂, hk2_ne]⟩
        refine hcontra w₂ ?_
        rw [evalNestedLayers_cons,
          ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkX_L] at h0; cases h0),
          evalNestedLayers_of_head_eq_zero hL2']
  have hL_eq_L1 : L = L₁ := by
    refine CanalizingLayer.ext hvars (funext fun j ↦ ?_)
    by_cases hjS : j ∈ S
    · obtain ⟨_, ha_eq, _⟩ := hunique_can j _ _
        (head_isCanalizingVar_of_validForm hvalid (hvars ▸ hjS))
      have hshift_eq : L.shift j = boolEquivZMod2 (layerInput f j) :=
        boolEquivZMod2.symm.injective (ha_eq.trans (boolEquivZMod2.symm_apply_apply _).symm)
      dsimp only [L₁, firstCanalizingLayer]
      rw [hshift_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hjS h)]
    · rw [L.support_shift j (by rw [hvars]; exact hjS), L₁.support_shift j hjS]
  exact ⟨rest, by rw [hL_eq_L1], hq'⟩

end PeelingHelpers

/-- Inductive layer-peeling step for Theorem 2.5 (`thm:he`): if $f$ is canalizing and no single
variable canalizes $f$ to both `false` and `true`, then peeling the first canalizing layer
produces the unique valid extended monomial representation of $f$ together with the canalizing
depth and layer count identities. -/
lemma validForm_uniqueOutput_peel {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hcan : BooleanFunction.IsCanalizing f)
    (hno_two : ¬∃ i a, IsCanalizingVar f i a false ∧ IsCanalizingVar f i (!a) true)
    (ih : ∀ m < n, ∀ g : (Fin m → Bool) → Bool, g ≠ (fun _ ↦ false) →
      ∃ p : List (CanalizingLayer m) × ((Fin m → Bool) → Bool) × ZMod 2,
        IsValidExtendedMonomialForm g p.1 p.2.1 p.2.2 ∧
        (∀ p', IsValidExtendedMonomialForm g p'.1 p'.2.1 p'.2.2 → p' = p) ∧
        BooleanFunction.canalizingDepth g = (p.1.map (fun L ↦ L.vars.card)).sum ∧
        BooleanFunction.numCanalizingLayers g = p.1.length) :
    ∃ p : List (CanalizingLayer n) × ((Fin n → Bool) → Bool) × ZMod 2,
      IsValidExtendedMonomialForm f p.1 p.2.1 p.2.2 ∧
      (∀ p', IsValidExtendedMonomialForm f p'.1 p'.2.1 p'.2.2 → p' = p) ∧
      BooleanFunction.canalizingDepth f = (p.1.map (fun L ↦ L.vars.card)).sum ∧
      BooleanFunction.numCanalizingLayers f = p.1.length := by
  let S := canalizingLayerSet f
  have hS_ne : S.Nonempty := canalizingLayerSet_nonempty_iff.mpr hcan
  let b₁ := layerOutput f
  let q := boolEquivZMod2 b₁
  let L₁ := firstCanalizingLayer f hcan
  let mkLiftX (w : Fin n → Bool) : Fin n → Bool :=
    fun v ↦ if v ∈ S then !(layerInput f v) else w v
  have hmkLiftX_L1 : ∀ w, L₁.eval (mkLiftX w) = 1 := fun w ↦
    firstCanalizingLayer_eval_one_of_mem f hcan _ fun v hv ↦ by simp [mkLiftX, hv, S]
  have hL1_zero : ∀ x : Fin n → Bool, L₁.eval x = 0 → boolEquivZMod2 (f x) = q := by
    intro x h0
    obtain ⟨j, hj, hxj⟩ := (layer_eval_eq_zero_iff L₁ x).mp h0
    have hjS : j ∈ canalizingLayerSet f := hj
    have hxj' : x j = layerInput f j := by
      dsimp only [L₁, firstCanalizingLayer] at hxj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjS h), boolEquivZMod2.symm_apply_apply] at hxj
      exact hxj
    rw [(isCanalizingVar_def f j (layerInput f j) b₁).mp
      (isCanalizingVar_layerInput_layerOutput hj) |>.1 x hxj']
  have hL1_one : ∀ x : Fin n → Bool, L₁.eval x = 1 →
      f x = peelFirstLayer f (fun u ↦ x u.1) := by
    intro x h1
    have hall := (layer_eval_eq_one_iff L₁ x).mp h1
    rw [peelFirstLayer_def, peelLayerSubset_def]
    congr 1; funext u
    by_cases hu : u ∈ S
    · have hu' : u ∈ canalizingLayerSet f := hu
      simp only [hu', ↓reduceDIte]
      have hxu := hall u hu
      dsimp only [L₁, firstCanalizingLayer] at hxu
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu' h), boolEquivZMod2.symm_apply_apply] at hxu
      exact hxu
    · have hnu' : u ∉ canalizingLayerSet f := hu
      simp only [hnu', ↓reduceDIte]
  let g := peelFirstLayer f
  by_cases hg0 : g = (fun _ ↦ false)
  · have hb1_true : b₁ = true := by
      by_contra hnb
      have hb1_f : b₁ = false := by cases hb : b₁ <;> simp_all
      have hf_false : ∀ x : Fin n → Bool, f x = false := fun x ↦ by
        rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
        · have hx := hL1_zero x h0
          dsimp only [q] at hx; rw [hb1_f] at hx; exact boolEquivZMod2.injective hx
        · rw [hL1_one x h1]; change g _ = false; rw [hg0]
      exact BooleanFunction.not_isCanalizing_const false (funext hf_false ▸ hcan)
    have hq1 : q = 1 := by dsimp only [q]; rw [hb1_true]; rfl
    have hcard_ge2 : 2 ≤ S.card := by
      by_contra hlt2
      have hcard1 : S.card = 1 := Nat.le_antisymm (by omega) (Finset.card_pos.mpr hS_ne)
      obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp hcard1
      have hstd := isCanalizingVar_layerInput_layerOutput (hiS ▸ Finset.mem_singleton_self i)
      change IsCanalizingVar f i (layerInput f i) b₁ at hstd; rw [hb1_true] at hstd
      have hopp : IsCanalizingVar f i (!(layerInput f i)) false := by
        rw [isCanalizingVar_def]
        refine ⟨fun x hx ↦ ?_, ⟨fun _ ↦ layerInput f i,
          by cases layerInput f i <;> simp,
          by rw [(isCanalizingVar_def f i (layerInput f i) true).mp hstd |>.1
            (fun _ ↦ layerInput f i) rfl]; decide⟩⟩
        have hL1' : L₁.eval x = 1 :=
          (layer_eval_eq_one_iff L₁ x).mpr fun j hj ↦ by
            have hj' : j = i := Finset.mem_singleton.mp (hiS ▸ hj)
            subst hj'
            have hjS : j ∈ canalizingLayerSet f := hj
            dsimp only [L₁, firstCanalizingLayer]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjS h), boolEquivZMod2.symm_apply_apply]
            exact hx
        rw [hL1_one x hL1']; change g _ = false; rw [hg0]
      exact hno_two ⟨i, !(layerInput f i), hopp, by rwa [Bool.not_not]⟩
    have hdepth_peel := BooleanFunction.canalizingDepth_peelFirstLayer_add_card f
    change BooleanFunction.canalizingDepth g + S.card = BooleanFunction.canalizingDepth f
      at hdepth_peel
    rw [hg0, (BooleanFunction.canalizingDepth_eq_zero_iff _).mpr
      (BooleanFunction.not_isCanalizing_const false), zero_add] at hdepth_peel
    have hnl : BooleanFunction.numCanalizingLayers f = 1 := by
      rw [BooleanFunction.numCanalizingLayers_of_isCanalizing hcan]
      change 1 + BooleanFunction.numCanalizingLayers g = 1
      rw [hg0, (BooleanFunction.numCanalizingLayers_eq_zero_iff _).mpr
        (BooleanFunction.not_isCanalizing_const false)]
    refine ⟨([L₁], fun _ ↦ true, 1), ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x ↦ ?_, by simp [L₁], fun j hj ↦ ?_,
        not_isCanalizing_const true, ⟨fun _ ↦ false, rfl⟩,
        fun _ _ _ ↦ by change 2 ≤ S.card; exact hcard_ge2,
        fun _ ⟨L, hL, hcard⟩ ↦ by cases hL; change S.card = 1 at hcard; omega,
        fun hnil ↦ by cases hnil⟩
      · rw [evalNestedLayers_singleton]
        rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
        · rw [hL1_zero x h0, hq1, h0]; ring
        · rw [hL1_one x h1]; change boolEquivZMod2 (g _) = _; rw [hg0, h1]; dsimp only; rfl
      · rw [essentialVars_const] at hj; exact False.elim (Finset.notMem_empty j hj)
    · rintro ⟨layers, core, q'⟩ hvalid
      obtain ⟨rest, rfl, rfl⟩ := validForm_head_unique hcan hno_two hvalid
      dsimp only at hvalid
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons L₂ rest₂ =>
          have hdisj : Disjoint S L₂.vars :=
            (List.pairwise_cons.mp hvalid.2.1).1 L₂.vars (List.mem_map.mpr ⟨L₂, by simp, rfl⟩)
          have hex1 : ∃ x : Fin n → Bool, L₁.eval x = 1 ∧ L₂.eval x = 1 ∧
              evalNestedLayers (L₁ :: L₂ :: rest₂) (fun y ↦ boolEquivZMod2 (core y)) q x = q := by
            cases rest₂ with
            | nil =>
              obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.2.1
              let x := mkLiftX (fun v ↦
                if v ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift v)) else x₀ v)
              have hL2_1 : L₂.eval x = 1 :=
                (layer_eval_eq_one_iff L₂ x).mpr fun v hv ↦ by
                  simp [x, mkLiftX, Finset.disjoint_right.mp hdisj hv, hv]
              have hcore_x : core x = true := by
                rw [← hx₀]
                refine eq_of_eqOn_essentialVars core fun v hv ↦ ?_
                have hnot_u := hvalid.2.2.1 v hv
                have hvS : v ∉ S := fun hm ↦
                  hnot_u ((mem_layerVarsUnion_iff [L₁, L₂] v).mpr ⟨L₁, by simp, hm⟩)
                have hvL2 : v ∉ L₂.vars := fun hm ↦
                  hnot_u ((mem_layerVarsUnion_iff [L₁, L₂] v).mpr ⟨L₂, by simp, hm⟩)
                simp [x, mkLiftX, hvS, hvL2]
              refine ⟨x, hmkLiftX_L1 _, hL2_1, ?_⟩
              rw [evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkLiftX_L1] at h0; cases h0),
                evalNestedLayers_singleton, hL2_1, hcore_x, one_mul]
              change 1 + 1 + q = q
              rw [zmod2_add_self 1, zero_add]
            | cons L₃ rest₃ =>
              obtain ⟨j₃, hj₃⟩ := L₃.nonempty
              have hdisj23 : Disjoint L₂.vars L₃.vars :=
                (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).1 L₃.vars
                  (List.mem_map.mpr ⟨L₃, List.mem_cons_self, rfl⟩)
              have hdisj13 : Disjoint S L₃.vars :=
                (List.pairwise_cons.mp hvalid.2.1).1 L₃.vars
                  (List.mem_map.mpr ⟨L₃, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
              let x := mkLiftX (fun v ↦
                if v ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift v))
                else boolEquivZMod2.symm (L₃.shift v))
              have hL2_1 : L₂.eval x = 1 :=
                (layer_eval_eq_one_iff L₂ x).mpr fun v hv ↦ by
                  simp [x, mkLiftX, Finset.disjoint_right.mp hdisj hv, hv]
              have hL3_0 : L₃.eval x = 0 :=
                (layer_eval_eq_zero_iff L₃ x).mpr ⟨j₃, hj₃, by
                  simp [x, mkLiftX, Finset.disjoint_right.mp hdisj13 hj₃,
                    Finset.disjoint_right.mp hdisj23 hj₃]⟩
              refine ⟨x, hmkLiftX_L1 _, hL2_1, ?_⟩
              rw [evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkLiftX_L1] at h0; cases h0),
                evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL2_1] at h0; cases h0),
                evalNestedLayers_of_head_eq_zero hL3_0, zmod2_add_self 1, zero_add]
          obtain ⟨x, hL1_1, _, heval_q⟩ := hex1
          have hfx := hvalid.1 x
          rw [heval_q, hL1_one x hL1_1] at hfx
          change boolEquivZMod2 (g _) = q at hfx
          rw [hg0, hq1] at hfx
          dsimp only at hfx
          exact absurd hfx (by decide)
      subst hrest_nil
      have hcore_true : core = (fun _ ↦ true) := funext fun y ↦ by
        by_contra hfalse
        have hy0 : core y = false := Bool.eq_false_iff.mpr hfalse
        have hcore_x : core (mkLiftX y) = false := by
          rw [← hy0]
          refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
          have hkS : k ∉ S := fun hm ↦
            hvalid.2.2.1 k hk ((mem_layerVarsUnion_iff [L₁] k).mpr ⟨L₁, by simp, hm⟩)
          simp [mkLiftX, hkS]
        have hfx := hvalid.1 (mkLiftX y)
        rw [evalNestedLayers_singleton, hmkLiftX_L1, hcore_x,
          hL1_one (mkLiftX y) (hmkLiftX_L1 _)] at hfx
        change boolEquivZMod2 (g _) = 1 * boolEquivZMod2 false + q at hfx
        rw [hg0, hq1] at hfx; simp at hfx
      simp only [Prod.mk.injEq]
      exact ⟨rfl, hcore_true, by dsimp only [q] at hq1; exact hq1⟩
    · simp [L₁, firstCanalizingLayer, S] at hdepth_peel ⊢; omega
    · simp [hnl]
  · let m := Fintype.card {u : Fin n // u ∉ S}
    have hm_lt : m < n := by
      have hsum := Finset.card_filter_add_card_filter_not (p := fun u : Fin n ↦ u ∈ S)
        (s := Finset.univ)
      have h1 : (Finset.univ.filter (fun u : Fin n ↦ u ∈ S)).card = S.card := by simp
      have h2 : (Finset.univ.filter (fun u : Fin n ↦ u ∉ S)).card = m :=
        (Fintype.card_subtype _).symm
      have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
      simp only [Finset.card_univ, Fintype.card_fin] at hsum; omega
    obtain ⟨e⟩ : Nonempty (Fin m ≃ {u : Fin n // u ∉ S}) := ⟨(Fintype.equivFin _).symm⟩
    let g' : (Fin m → Bool) → Bool := relabelVars e g
    have hg'0 : g' ≠ (fun _ ↦ false) := fun hzero ↦ hg0 (funext fun y ↦ by
      have := congrFun hzero (fun k ↦ y (e k))
      dsimp only [g'] at this
      rw [relabelVars_def] at this
      dsimp only at this
      have heq : (fun u : {u // u ∉ S} ↦ y (e (e.symm u))) = y := by
        funext u; rw [e.apply_symm_apply]
      rwa [heq] at this)
    have hL1_one_g' : ∀ x : Fin n → Bool, L₁.eval x = 1 → f x = g' (fun k ↦ x (e k).1) :=
      fun x h1 ↦ by
        rw [hL1_one x h1]; dsimp only [g']; rw [relabelVars_def]; congr 1
        funext u; dsimp only; rw [e.apply_symm_apply]
    obtain ⟨⟨layers_g, core_g, q_g⟩, hg_valid, hg_uniq, hg_depth, hg_nl⟩ := ih m hm_lt g' hg'0
    have hdepth_g : BooleanFunction.canalizingDepth g = (layers_g.map (fun L ↦ L.vars.card)).sum :=
      (BooleanFunction.canalizingDepth_relabelVars e g).symm.trans hg_depth
    have hlayers_g : BooleanFunction.numCanalizingLayers g = layers_g.length :=
      (BooleanFunction.numCanalizingLayers_relabelVars e g).symm.trans hg_nl
    have hdepth_peel := BooleanFunction.canalizingDepth_peelFirstLayer_add_card f
    change BooleanFunction.canalizingDepth g + S.card = BooleanFunction.canalizingDepth f
      at hdepth_peel
    have hnl : BooleanFunction.numCanalizingLayers f = 1 + layers_g.length := by
      rw [BooleanFunction.numCanalizingLayers_of_isCanalizing hcan]
      change 1 + BooleanFunction.numCanalizingLayers g = 1 + layers_g.length; rw [hlayers_g]
    let liftCore : (Fin n → Bool) → Bool := fun x ↦ core_g (fun k ↦ x (e k).1)
    cases hlayers_g : layers_g with
    | nil =>
      subst hlayers_g; dsimp only at hg_valid
      have hq_g0 : q_g = 0 := hg_valid.2.2.2.2.2.2.2 rfl
      have hg'_eq_core : g' = core_g := funext fun y ↦ by
        have hy := hg_valid.1 y
        rw [evalNestedLayers_nil, hq_g0, add_zero] at hy
        exact boolEquivZMod2.injective hy
      let core_f : (Fin n → Bool) → Bool := fun x ↦ if b₁ then !(liftCore x) else liftCore x
      have hess_core_f : essentialVars core_f = essentialVars liftCore := by
        ext u; simp only [mem_essentialVars_iff, isEssential_iff, core_f]; cases b₁ <;> simp
      refine ⟨([L₁], core_f, q), ?_, ?_, ?_, ?_⟩
      · refine ⟨fun x ↦ ?_, by simp [L₁], fun u hu hmem ↦ ?_, ?_, ?_,
          fun _ hlen _ ↦ by simp at hlen,
          fun hct _ ↦ ?_, fun hnil ↦ by cases hnil⟩
        · rw [evalNestedLayers_singleton]
          rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
          · rw [hL1_zero x h0, h0]; ring
          · rw [hL1_one_g' x h1, hg'_eq_core, h1, one_mul]
            change boolEquivZMod2 (liftCore x) = boolEquivZMod2 (core_f x) + q
            dsimp only [core_f, q]; cases b₁ <;> cases liftCore x <;> decide
        · rw [hess_core_f] at hu
          obtain ⟨k', rfl, _⟩ := (essentialVars_liftCore_iff e core_g u).mp hu
          simp only [mem_layerVarsUnion_iff, List.mem_singleton, exists_eq_left,
            L₁, firstCanalizingLayer] at hmem
          exact (e k').2 hmem
        · have hnc_lift : ¬IsCanalizing liftCore :=
            fun hc ↦ hg_valid.2.2.2.1 ((isCanalizing_liftCore_iff e core_g).mp hc)
          dsimp only [core_f]; cases b₁
          · exact hnc_lift
          · exact not_isCanalizing_not hnc_lift
        · cases hb₁ : b₁
          · obtain ⟨y₀, hy₀⟩ := hg_valid.2.2.2.2.1
            exact ⟨liftLayerInput e y₀, by simp [core_f, hb₁, liftCore, liftLayerInput_proj, hy₀]⟩
          · have hnot_all_true : core_g ≠ (fun _ ↦ true) := by
              intro hct
              have hf_true : ∀ x : Fin n → Bool, f x = true := fun x ↦ by
                rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
                · have hx := hL1_zero x h0
                  dsimp only [q] at hx; rw [hb₁] at hx; exact boolEquivZMod2.injective hx
                · rw [hL1_one_g' x h1, hg'_eq_core, hct]
              exact BooleanFunction.not_isCanalizing_const true (funext hf_true ▸ hcan)
            obtain ⟨y₀, hy₀⟩ : ∃ y₀, core_g y₀ = false := by
              by_contra hall
              exact hnot_all_true (funext fun y ↦ by cases h : core_g y <;> simp_all)
            exact ⟨liftLayerInput e y₀, by simp [core_f, hb₁, liftCore, liftLayerInput_proj, hy₀]⟩
        · cases hb₁ : b₁
          · dsimp only [q]; rw [hb₁]; rfl
          · exfalso; apply hg'0; rw [hg'_eq_core]; funext y
            have hxt := congrFun hct (liftLayerInput e y)
            simp only [core_f, hb₁, ↓reduceIte, liftCore, liftLayerInput_proj] at hxt
            cases hgy : core_g y <;> simp_all
      · rintro ⟨layers, core, q'⟩ hvalid
        obtain ⟨rest, rfl, rfl⟩ := validForm_head_unique hcan hno_two hvalid
        dsimp only at hvalid
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons L₂ rest₂ =>
            exfalso; apply hg_valid.2.2.2.1; rw [← hg'_eq_core, isCanalizing_iff]
            obtain ⟨j₂, hj₂⟩ := L₂.nonempty
            have hdisj12 : Disjoint L₁.vars L₂.vars :=
              (List.pairwise_cons.mp hvalid.2.1).1 L₂.vars (List.mem_map.mpr ⟨L₂, by simp, rfl⟩)
            have hj₂S : j₂ ∉ S := Finset.disjoint_right.mp hdisj12 hj₂
            let k₂ : Fin m := e.symm ⟨j₂, hj₂S⟩
            have hk₂_val : (e k₂).1 = j₂ := congrArg Subtype.val (e.apply_symm_apply ⟨j₂, hj₂S⟩)
            let a₂ := boolEquivZMod2.symm (L₂.shift j₂)
            refine ⟨k₂, a₂, boolEquivZMod2.symm (1 + q), fun y hyk ↦ ?_, ?_⟩
            · let x := liftLayerInput e y
              have hL1' := liftLayerInput_eval_one hcan e y
              have hL2' : L₂.eval x = 0 :=
                (layer_eval_eq_zero_iff L₂ x).mpr ⟨j₂, hj₂, by
                  have hyk' : y (e.symm ⟨j₂, hj₂S⟩) = a₂ := hyk
                  simp [x, liftLayerInput, hj₂S, S, hyk', a₂]⟩
              have hfx := hvalid.1 x
              rw [evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL1'] at h0; cases h0),
                evalNestedLayers_of_head_eq_zero hL2', hL1_one_g' x hL1',
                liftLayerInput_proj] at hfx
              exact boolEquivZMod2.injective (hfx.trans (boolEquivZMod2.apply_symm_apply _).symm)
            · have hex_q : ∃ x : Fin n → Bool, L₁.eval x = 1 ∧ L₂.eval x = 1 ∧
                  boolEquivZMod2 (f x) = q := by
                cases rest₂ with
                | nil =>
                  obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.2.1
                  let x := mkLiftX
                    (fun v ↦ if v ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift v)) else x₀ v)
                  have hL2_1 : L₂.eval x = 1 :=
                    (layer_eval_eq_one_iff L₂ x).mpr fun v hv ↦ by
                      have hvS : v ∉ S := Finset.disjoint_right.mp
                        (by dsimp only [L₁, firstCanalizingLayer] at hdisj12; exact hdisj12) hv
                      simp [x, mkLiftX, hvS, hv]
                  refine ⟨x, hmkLiftX_L1 _, hL2_1, ?_⟩
                  have hcore_x : core x = true := by
                    rw [← hx₀]
                    refine eq_of_eqOn_essentialVars core fun v hv ↦ ?_
                    have hnot_u := hvalid.2.2.1 v hv
                    have hvS : v ∉ S := fun hm ↦
                      hnot_u ((mem_layerVarsUnion_iff [L₁, L₂] v).mpr ⟨L₁, by simp, hm⟩)
                    have hvL2 : v ∉ L₂.vars := fun hm ↦
                      hnot_u ((mem_layerVarsUnion_iff [L₁, L₂] v).mpr ⟨L₂, by simp, hm⟩)
                    simp [x, mkLiftX, hvS, hvL2]
                  have hfx := hvalid.1 x
                  rw [evalNestedLayers_cons,
                    ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkLiftX_L1] at h0; cases h0),
                    evalNestedLayers_singleton, hL2_1, hcore_x, one_mul] at hfx
                  change boolEquivZMod2 (f x) = 1 + 1 + q at hfx
                  rwa [zmod2_add_self 1, zero_add] at hfx
                | cons L₃ rest₃ =>
                  obtain ⟨j₃, hj₃⟩ := L₃.nonempty
                  have hdisj23 : Disjoint L₂.vars L₃.vars :=
                    (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).1 L₃.vars
                      (List.mem_map.mpr ⟨L₃, List.mem_cons_self, rfl⟩)
                  have hdisj13 : Disjoint L₁.vars L₃.vars :=
                    (List.pairwise_cons.mp hvalid.2.1).1 L₃.vars
                      (List.mem_map.mpr ⟨L₃, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
                  let x := mkLiftX (fun v ↦ if v ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift v))
                    else boolEquivZMod2.symm (L₃.shift v))
                  have hL2_1 : L₂.eval x = 1 :=
                    (layer_eval_eq_one_iff L₂ x).mpr fun v hv ↦ by
                      have hvS : v ∉ S := Finset.disjoint_right.mp
                        (by dsimp only [L₁, firstCanalizingLayer] at hdisj12; exact hdisj12) hv
                      simp [x, mkLiftX, hvS, hv]
                  have hL3_0 : L₃.eval x = 0 :=
                    (layer_eval_eq_zero_iff L₃ x).mpr ⟨j₃, hj₃, by
                      have hj3S : j₃ ∉ S := Finset.disjoint_right.mp
                        (by dsimp only [L₁, firstCanalizingLayer] at hdisj13; exact hdisj13) hj₃
                      simp [x, mkLiftX, hj3S, Finset.disjoint_right.mp hdisj23 hj₃]⟩
                  refine ⟨x, hmkLiftX_L1 _, hL2_1, ?_⟩
                  have hfx := hvalid.1 x
                  rw [evalNestedLayers_cons,
                    ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkLiftX_L1] at h0; cases h0),
                    evalNestedLayers_cons,
                    ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL2_1] at h0; cases h0),
                    evalNestedLayers_of_head_eq_zero hL3_0, zmod2_add_self 1, zero_add] at hfx
                  exact hfx
              obtain ⟨x, hL1_1, hL2_1, hfx⟩ := hex_q
              refine ⟨fun k ↦ x (e k).1, ?_, ?_⟩
              · have hx_j2 : x j₂ = !a₂ := (layer_eval_eq_one_iff L₂ x).mp hL2_1 j₂ hj₂
                simp only [hk₂_val, hx_j2]; cases a₂ <;> decide
              · rw [← hL1_one_g' x hL1_1]; intro heq
                have hq12 : q = 1 + q := hfx.symm.trans ((congrArg boolEquivZMod2 heq).trans
                  (boolEquivZMod2.apply_symm_apply _))
                exact zmod2_one_add_ne q hq12.symm
        subst hrest_nil
        have hcore_eq : core = core_f := funext fun z ↦ by
          let x := mkLiftX z
          have hcore_zx : core z = core x := by
            refine eq_of_eqOn_essentialVars core fun v hv ↦ ?_
            have hvS : v ∉ S := fun hm ↦
              hvalid.2.2.1 v hv ((mem_layerVarsUnion_iff [L₁] v).mpr ⟨L₁, by simp, hm⟩)
            simp [x, mkLiftX, hvS]
          have hfx := hvalid.1 x
          rw [evalNestedLayers_singleton, hmkLiftX_L1, one_mul] at hfx
          have hfg' : boolEquivZMod2 (f x) = boolEquivZMod2 (liftCore z) := by
            rw [hL1_one_g' x (hmkLiftX_L1 _), hg'_eq_core]
            congr 2; funext k; simp [x, mkLiftX, (e k).2]
          rw [hfx] at hfg'
          rw [hcore_zx]; dsimp only [core_f, b₁, q] at hfg' ⊢
          rcases Bool.eq_false_or_eq_true (layerOutput f) with hb | hb <;>
            rcases Bool.eq_false_or_eq_true (core x) with hc | hc <;>
            rcases Bool.eq_false_or_eq_true (liftCore z) with hl | hl <;>
            simp_all
        simp only [Prod.mk.injEq]; exact ⟨rfl, hcore_eq, rfl⟩
      · simp [L₁, firstCanalizingLayer, S] at hdepth_g hdepth_peel ⊢; omega
      · simp [hnl]
    | cons L₂ rest₂ =>
      subst hlayers_g
      obtain ⟨k₂, hk₂⟩ := L₂.nonempty
      let j := (e k₂).1
      have hjS : j ∉ S := (e k₂).2
      have hcan_g' := head_isCanalizingVar_of_validForm hg_valid hk₂
      have hcan_g : IsCanalizingVar g ⟨j, hjS⟩ (boolEquivZMod2.symm (L₂.shift k₂))
          (boolEquivZMod2.symm q_g) := by
        rw [isCanalizingVar_def] at hcan_g' ⊢
        refine ⟨fun y hyj ↦ ?_, ?_⟩
        · have h1 := hcan_g'.1 (fun k ↦ y (e k)) (by simpa [j] using hyj)
          dsimp only [g'] at h1
          rw [relabelVars_def] at h1
          dsimp only at h1
          have heq : (fun u : {u // u ∉ S} ↦ y (e (e.symm u))) = y := by
            funext u; rw [e.apply_symm_apply]
          rwa [heq] at h1
        · obtain ⟨y', hy'k, hy'b⟩ := hcan_g'.2
          refine ⟨fun u ↦ y' (e.symm u), ?_, hy'b⟩
          dsimp only [j]; rw [e.symm_apply_apply]; exact hy'k
      have hq_g_eq : q_g = 1 + q := by
        by_contra hne_q
        have hq_g_eq_q : q_g = q := by
          rcases zmod2_eq_zero_or_one q_g with h0 | h1 <;>
            rcases zmod2_eq_zero_or_one q with h0' | h1'
          · rw [h0, h0']
          · exfalso; apply hne_q; rw [h0, h1']; decide
          · exfalso; apply hne_q; rw [h1, h0']; decide
          · rw [h1, h1']
        have hcan_f_j : IsCanalizingVar f j (boolEquivZMod2.symm (L₂.shift k₂)) b₁ := by
          rw [isCanalizingVar_def]
          refine ⟨fun x hxj ↦ ?_, ?_⟩
          · rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
            · exact boolEquivZMod2.injective (hL1_zero x h0)
            · rw [hL1_one x h1]
              have hval :=
                (isCanalizingVar_def g ⟨j, hjS⟩ _ _).mp hcan_g |>.1 (fun u ↦ x u.1) hxj
              rw [hq_g_eq_q] at hval; dsimp only [q] at hval
              rwa [boolEquivZMod2.symm_apply_apply] at hval
          · obtain ⟨y', hy'j, hy'b⟩ := (isCanalizingVar_def g ⟨j, hjS⟩ _ _).mp hcan_g |>.2
            let x' : Fin n → Bool :=
              fun v ↦ if hv : v ∈ S then !(layerInput f v) else y' ⟨v, hv⟩
            have hL1_x' : L₁.eval x' = 1 :=
              firstCanalizingLayer_eval_one_of_mem f hcan x' fun u hu ↦ by simp [x', hu, S]
            refine ⟨x', by simpa [x', hjS] using hy'j, ?_⟩
            rw [hL1_one x' hL1_x']
            change g (fun u ↦ x' u.1) ≠ b₁
            have hrest_x' : (fun u : {u // u ∉ S} ↦ x' u.1) = y' := by funext u; simp [x', u.2]
            rw [hrest_x']; rw [hq_g_eq_q] at hy'b; dsimp only [q] at hy'b
            rwa [boolEquivZMod2.symm_apply_apply] at hy'b
        exact hjS (mem_canalizingLayerSet_iff.mpr ⟨_, b₁, hcan_f_j⟩)
      let layers_f := L₁ :: (L₂ :: rest₂).map (liftLayer e)
      refine ⟨(layers_f, liftCore, q), ?_, ?_, ?_, ?_⟩
      · refine ⟨fun x ↦ ?_, ?_, ?_,
          fun hc ↦ hg_valid.2.2.2.1 ((isCanalizing_liftCore_iff e core_g).mp hc), ?_,
          ?_, fun _ ⟨L, hL, _⟩ ↦ by { dsimp only [layers_f] at hL; cases hL },
          fun hnil ↦ by { dsimp only [layers_f] at hnil; cases hnil }⟩
        · dsimp only [layers_f]; rw [List.map_cons, evalNestedLayers_cons]
          rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
          · rw [hL1_zero x h0, h0]; simp
          · rw [h1, ite_eq_right_iff.mpr (fun h0 ↦ by cases h0),
              ← List.map_cons, evalNestedLayers_map_lift, hL1_one_g' x h1]
            have hgy := hg_valid.1 (fun k ↦ x (e k).1)
            rwa [hq_g_eq, evalNestedLayers_cons_one_add] at hgy
        · dsimp only [layers_f]; rw [List.map_cons, List.map_map, List.pairwise_cons]
          have hpw_g := List.pairwise_map.mp hg_valid.2.1
          refine ⟨fun V hV ↦ ?_, List.pairwise_map.mpr (hpw_g.imp fun {L_a L_b} hd ↦ ?_)⟩
          · rcases List.mem_map.mp hV with ⟨L, _, rfl⟩; exact (disjoint_liftLayer_vars e L).symm
          · rw [Finset.disjoint_left] at hd ⊢
            intro u hu_a hu_b
            rcases Finset.mem_map.mp hu_a with ⟨ka, hka, rfl⟩
            rcases Finset.mem_map.mp hu_b with ⟨kb, hkb, heq⟩
            exact hd hka ((e.injective (Subtype.ext heq)) ▸ hkb)
        · intro u hu
          obtain ⟨k', rfl, hk'_ess⟩ := (essentialVars_liftCore_iff e core_g u).mp hu
          rw [mem_layerVarsUnion_iff]; rintro ⟨L, hL, hmem⟩
          rcases List.mem_cons.mp hL with rfl | hL_tail
          · exact (e k').2 hmem
          · rcases List.mem_map.mp hL_tail with ⟨L', hL', rfl⟩
            rcases Finset.mem_map.mp hmem with ⟨k'', hk'', heq⟩
            exact hg_valid.2.2.1 k' hk'_ess ((mem_layerVarsUnion_iff (L₂ :: rest₂) k').mpr
              ⟨L', hL', (e.injective (Subtype.ext heq)) ▸ hk''⟩)
        · obtain ⟨y₀, hy₀⟩ := hg_valid.2.2.2.2.1
          dsimp only at hy₀
          exact ⟨liftLayerInput e y₀, by simp [liftCore, liftLayerInput_proj, hy₀]⟩
        · intro hct _ _
          have hct_g : core_g = (fun _ ↦ true) := funext fun y ↦ by
            simpa [liftCore, liftLayerInput_proj] using congrFun hct (liftLayerInput e y)
          cases rest₂ with
          | nil =>
            simp only [layers_f, List.map_cons, List.map_nil, List.getLast_cons_cons,
              List.getLast_singleton, liftLayer_vars_card]
            by_contra hlt2
            have hcard1 : L₂.vars.card = 1 :=
              Nat.le_antisymm (by omega) (Finset.card_pos.mpr L₂.nonempty)
            have hqg0 : q_g = 0 := hg_valid.2.2.2.2.2.2.1 hct_g ⟨L₂, rfl, hcard1⟩
            have hb1_t : b₁ = true := by
              cases hb : b₁
              · exfalso; dsimp only [q] at hq_g_eq; rw [hqg0, hb] at hq_g_eq; cases hq_g_eq
              · rfl
            have hL2_sing : L₂.vars = {k₂} := by
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
              rw [hw] at hk₂; rw [hw, Finset.mem_singleton.mp hk₂]
            let a₂ := boolEquivZMod2.symm (L₂.shift k₂)
            have hcan_j : IsCanalizingVar f j (!a₂) b₁ := by
              rw [isCanalizingVar_def]
              refine ⟨fun x hxj ↦ ?_, ?_⟩
              · rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
                · exact boolEquivZMod2.injective (hL1_zero x h0)
                · rw [hL1_one_g' x h1]
                  have hL2_1 : L₂.eval (fun k ↦ x (e k).1) = 1 :=
                    (layer_eval_eq_one_iff L₂ _).mpr fun k hk ↦ by
                      rw [hL2_sing, Finset.mem_singleton] at hk; subst hk; exact hxj
                  have hgy := hg_valid.1 (fun k ↦ x (e k).1)
                  rw [evalNestedLayers_singleton, hL2_1, hct_g, hqg0, one_mul, add_zero] at hgy
                  rw [boolEquivZMod2.injective hgy, hb1_t]
              · let x₀ := mkLiftX (fun _ ↦ a₂)
                refine ⟨x₀, by simp [x₀, mkLiftX, hjS], ?_⟩
                have hL2_0 : L₂.eval (fun k ↦ x₀ (e k).1) = 0 :=
                  (layer_eval_eq_zero_iff L₂ _).mpr ⟨k₂, hk₂, by simp [x₀, mkLiftX, (e k₂).2, a₂]⟩
                have hgy := hg_valid.1 (fun k ↦ x₀ (e k).1)
                rw [evalNestedLayers_singleton, hL2_0, hct_g, hqg0, zero_mul, add_zero] at hgy
                change boolEquivZMod2 (g' _) = boolEquivZMod2 false at hgy
                rw [hL1_one_g' x₀ (hmkLiftX_L1 _), boolEquivZMod2.injective hgy, hb1_t]; decide
            exact hjS (mem_canalizingLayerSet_iff.mpr ⟨!a₂, b₁, hcan_j⟩)
          | cons L₃ rest₃ =>
            have hge2 := hg_valid.2.2.2.2.2.1 hct_g (by simp)
              (List.cons_ne_nil L₂ (L₃ :: rest₃))
            have hne_map : ((L₂ :: L₃ :: rest₃).map (liftLayer e)) ≠ [] := by simp
            dsimp only [layers_f]
            rw [List.getLast_cons hne_map, List.getLast_map, liftLayer_vars_card]; exact hge2
      · rintro ⟨layers, core, q'⟩ hvalid
        obtain ⟨rest, rfl, rfl⟩ := validForm_head_unique hcan hno_two hvalid
        change IsValidExtendedMonomialForm f (L₁ :: rest) core q at hvalid
        have hdisj_rest : ∀ L ∈ rest, Disjoint L.vars S := fun L hL ↦
          ((List.pairwise_cons.mp hvalid.2.1).1 L.vars (List.mem_map.mpr ⟨L, hL, rfl⟩)).symm
        let rest_g : List (CanalizingLayer m) :=
          rest.attach.map fun ⟨L, hL⟩ ↦ restrictLayer e L (hdisj_rest L hL)
        have hrest_lift : rest_g.map (liftLayer e) = rest := by
          dsimp only [rest_g]; rw [List.map_map]
          have hfn : ((liftLayer e) ∘ fun p : {L // L ∈ rest} ↦
              restrictLayer e p.1 (hdisj_rest p.1 p.2)) = fun p ↦ p.1 :=
            funext fun ⟨L, hL⟩ ↦ liftLayer_restrictLayer e L (hdisj_rest L hL)
          simp [hfn]
        let core_g' : (Fin m → Bool) → Bool := fun y ↦ core (liftLayerInput e y)
        have hcore_lift : ∀ z : Fin n → Bool, core z = core_g' (fun k ↦ z (e k).1) := fun z ↦ by
          dsimp only [core_g']
          refine eq_of_eqOn_essentialVars core fun v hv ↦ ?_
          have hvS : v ∉ S := fun hm ↦
            hvalid.2.2.1 v hv ((mem_layerVarsUnion_iff (L₁ :: rest) v).mpr ⟨L₁, by simp, hm⟩)
          simp [liftLayerInput, hvS, S]
        have hrest_ne_nil : rest ≠ [] := by
          intro hnil; subst hnil
          have hcan_g'_ex : IsCanalizing g' := (isCanalizing_iff g').mpr ⟨k₂, _, _, hcan_g'⟩
          have hrel : g' = fun y ↦ if b₁ then !(core_g' y) else core_g' y := funext fun y ↦ by
            let x := liftLayerInput e y
            have hL1' := liftLayerInput_eval_one hcan e y
            have hfx := hvalid.1 x
            rw [evalNestedLayers_singleton, hL1', one_mul,
              hL1_one_g' x hL1', liftLayerInput_proj] at hfx
            dsimp only [core_g', x, q] at hfx ⊢
            cases hb₁ : b₁ <;> cases hcx : core (liftLayerInput e y) <;>
              cases hgy : g' y <;>
              simp only [hb₁, hcx, hgy, Bool.not_true, Bool.not_false, ↓reduceIte] at hfx ⊢ <;>
              first | rfl | exact absurd hfx (by decide)
          have hnc_cg' : ¬IsCanalizing core_g' := fun hc ↦
            hvalid.2.2.2.1 ((funext hcore_lift).symm ▸ (isCanalizing_liftCore_iff e core_g').mpr hc)
          rw [hrel] at hcan_g'_ex
          cases hb₁ : b₁
          · simp only [hb₁] at hcan_g'_ex; exact hnc_cg' hcan_g'_ex
          · simp only [hb₁] at hcan_g'_ex; exact not_isCanalizing_not hnc_cg' hcan_g'_ex
        have hrest_g_ne : rest_g ≠ [] :=
          fun hnil ↦ hrest_ne_nil (by rw [← hrest_lift, hnil, List.map_nil])
        have hvalid_g' : IsValidExtendedMonomialForm g' rest_g core_g' (1 + q) := by
          refine ⟨fun y ↦ ?_, ?_, fun k' hk' ↦ ?_, ?_, ?_, ?_, ?_,
            fun hnil ↦ False.elim (hrest_g_ne hnil)⟩
          · let x := liftLayerInput e y
            have hL1' := liftLayerInput_eval_one hcan e y
            have hfx := hvalid.1 x
            cases hrg : rest_g with
            | nil => exact False.elim (hrest_g_ne hrg)
            | cons R₁ restR =>
              have hrest_cons : rest = liftLayer e R₁ :: restR.map (liftLayer e) := by
                rw [← hrest_lift, hrg, List.map_cons]
              rw [hrest_cons, evalNestedLayers_cons,
                ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL1'] at h0; cases h0)] at hfx
              have heval_lift := evalNestedLayers_map_lift e (R₁ :: restR) core_g' 1 x
              rw [liftLayerInput_proj] at heval_lift
              have hcore_eq_fun : (fun z ↦ boolEquivZMod2 (core_g' (fun k ↦ z (e k).1))) =
                  (fun z ↦ boolEquivZMod2 (core z)) := funext fun z ↦ by rw [hcore_lift z]
              rw [hcore_eq_fun, List.map_cons] at heval_lift
              rw [hL1_one_g' x hL1', liftLayerInput_proj] at hfx
              rw [hfx, heval_lift]
              cases restR with
              | nil => rw [evalNestedLayers_singleton, evalNestedLayers_singleton]; ring
              | cons R₂ restR₂ =>
                rw [evalNestedLayers_cons, evalNestedLayers_cons]; split_ifs <;> ring
          · have hpw := (List.pairwise_cons.mp hvalid.2.1).2
            rw [← hrest_lift, List.map_map, List.pairwise_map] at hpw
            refine List.pairwise_map.mpr (hpw.imp fun {R_a R_b} hd ↦ ?_)
            rw [Finset.disjoint_left] at hd ⊢
            intro k hka hkb
            exact hd (Finset.mem_map.mpr ⟨k, hka, rfl⟩) (Finset.mem_map.mpr ⟨k, hkb, rfl⟩)
          · have hk'_ess : (e k').1 ∈ essentialVars core := by
              rw [funext hcore_lift]
              exact (essentialVars_liftCore_iff e core_g' (e k').1).mpr ⟨k', rfl, hk'⟩
            rw [mem_layerVarsUnion_iff]; rintro ⟨R, hR, hmem⟩
            exact hvalid.2.2.1 (e k').1 hk'_ess
              ((mem_layerVarsUnion_iff (L₁ :: rest) (e k').1).mpr
                ⟨liftLayer e R, List.mem_cons_of_mem _ (hrest_lift ▸ List.mem_map.mpr ⟨R, hR, rfl⟩),
                  Finset.mem_map.mpr ⟨k', hmem, rfl⟩⟩)
          · intro hc
            exact hvalid.2.2.2.1
              ((funext hcore_lift).symm ▸ (isCanalizing_liftCore_iff e core_g').mpr hc)
          · obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.2.1
            exact ⟨fun k ↦ x₀ (e k).1, by rw [← hcore_lift x₀]; exact hx₀⟩
          · intro hct hlen hne
            have hct_core : core = (fun _ ↦ true) := funext fun z ↦ by rw [hcore_lift z, hct]
            have hlen' : (L₁ :: rest).length ≠ 1 := by
              simp only [List.length_cons]; intro h1
              exact hrest_ne_nil (List.length_eq_zero_iff.mp (by omega))
            have hge2 := hvalid.2.2.2.2.2.1 hct_core hlen' (List.cons_ne_nil L₁ rest)
            rw [List.getLast_cons hrest_ne_nil] at hge2
            simp only [← hrest_lift, List.getLast_map, liftLayer_vars_card] at hge2; exact hge2
          · intro hct ⟨R, hR, hcard1⟩
            have hct_core : core = (fun _ ↦ true) := funext fun z ↦ by rw [hcore_lift z, hct]
            have hrest_sing : rest = [liftLayer e R] := by rw [← hrest_lift, hR, List.map_singleton]
            by_contra hne0
            have hb1_f : b₁ = false := by
              cases hb : b₁
              · rfl
              · exfalso; apply hne0; dsimp only [q]; rw [hb]; decide
            have hq0 : q = 0 := by dsimp only [q]; rw [hb1_f]; rfl
            obtain ⟨k_r, hk_r⟩ := R.nonempty
            have hR_sing : R.vars = {k_r} := by
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
              rw [hw] at hk_r; rw [hw, Finset.mem_singleton.mp hk_r]
            let a_r := boolEquivZMod2.symm (R.shift k_r)
            have hcan_er : IsCanalizingVar f (e k_r).1 (!a_r) b₁ := by
              rw [isCanalizingVar_def]
              refine ⟨fun x hxr ↦ ?_, ?_⟩
              · rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
                · exact boolEquivZMod2.injective (hL1_zero x h0)
                · rw [hL1_one_g' x h1]
                  have hR1 : R.eval (fun k ↦ x (e k).1) = 1 :=
                    (layer_eval_eq_one_iff R _).mpr fun k hk ↦ by
                      rw [hR_sing, Finset.mem_singleton] at hk; subst hk; exact hxr
                  have hfx := hvalid.1 x
                  rw [hrest_sing, evalNestedLayers_cons,
                    ite_eq_right_iff.mpr (fun h0 ↦ by rw [h1] at h0; cases h0),
                    evalNestedLayers_singleton, liftLayer_eval, hR1, hct_core] at hfx
                  change boolEquivZMod2 (f x) = 1 * 1 + 1 + q at hfx
                  rw [mul_one, zmod2_add_self 1, zero_add, hq0, hL1_one_g' x h1] at hfx
                  change boolEquivZMod2 (g' _) = boolEquivZMod2 false at hfx
                  rw [boolEquivZMod2.injective hfx, hb1_f]
              · let x₀ := mkLiftX (fun _ ↦ a_r)
                refine ⟨x₀, by simp [x₀, mkLiftX, (e k_r).2], ?_⟩
                have hR0 : R.eval (fun k ↦ x₀ (e k).1) = 0 :=
                  (layer_eval_eq_zero_iff R _).mpr
                    ⟨k_r, hk_r, by simp [x₀, mkLiftX, (e k_r).2, a_r]⟩
                have hfx := hvalid.1 x₀
                rw [hrest_sing, evalNestedLayers_cons,
                  ite_eq_right_iff.mpr (fun h0 ↦ by rw [hmkLiftX_L1] at h0; cases h0),
                  evalNestedLayers_of_head_eq_zero (by rw [liftLayer_eval]; exact hR0),
                  hq0, add_zero] at hfx
                change boolEquivZMod2 (f x₀) = boolEquivZMod2 true at hfx
                rw [boolEquivZMod2.injective hfx, hb1_f]; decide
            exact (e k_r).2 (mem_canalizingLayerSet_iff.mpr ⟨!a_r, b₁, hcan_er⟩)
        have huniq := hg_uniq (rest_g, core_g', 1 + q) hvalid_g'
        injection huniq with hrest_g_eq htail_eq
        injection htail_eq with hcore_g_eq _
        have hrest_eq : rest = (L₂ :: rest₂).map (liftLayer e) := by rw [← hrest_lift, hrest_g_eq]
        have hcore_eq : core = liftCore := funext fun z ↦ by rw [hcore_lift z, hcore_g_eq]
        rw [hrest_eq, hcore_eq]
      · dsimp only [layers_f]
        have hsum_lift : (((L₂ :: rest₂).map (liftLayer e)).map (fun L ↦ L.vars.card)).sum =
            ((L₂ :: rest₂).map (fun L ↦ L.vars.card)).sum := by
          rw [List.map_map]; congr 1
          exact List.map_congr_left fun L _ ↦ liftLayer_vars_card e L
        rw [List.map_cons, List.sum_cons, hsum_lift]
        simp [L₁, firstCanalizingLayer, S] at hdepth_g hdepth_peel ⊢; omega
      · dsimp only [layers_f]; simp only [List.length_cons, List.length_map] at hnl ⊢; omega

end Papers.arxiv_2510_26556
