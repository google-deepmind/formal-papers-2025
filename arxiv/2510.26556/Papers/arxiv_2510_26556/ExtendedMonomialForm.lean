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

public import Papers.arxiv_2510_26556.ExtendedMonomialPeeling

/-!
# Existence, Uniqueness, and Properties of the Extended Monomial Form (Theorem 2.5 & Example 2.7)

Formalizes **Theorem 2.5** (`thm:he`, Equation 2.2 `eq:matts_theorem`) and **Example 2.7**
(`main.tex:225-227`) of Claus Kadelka,
*"On the number of non-degenerate canalizing Boolean functions"* (`arXiv:2510.26556v1`).

## Main declarations

- `Papers.«arxiv-2510.26556».existsUnique_extendedMonomialForm`: **Theorem 2.5**, proving that every
  Boolean function $f : (\text{Fin } n \to \text{Bool}) \to \text{Bool}$ with $f \not\equiv 0$
  admits a unique valid extended monomial representation
  $f(x_1,\dots,x_n) = M_1(M_2(\cdots(M_{r-1}(M_r p_C + 1) + 1)\cdots)+1)+q$, reducing to
  $r = 0$, $p_C = f$, $q = 0$ when $f$ is not canalizing.
- `Papers.«arxiv-2510.26556».extendedMonomialForm_depth_eq_sum_card`: **Theorem 2.5**, showing that
  the canalizing depth of $f$ equals $\sum_{i=1}^r |V_i|$ and the number of canalizing layers
  equals $r$.
- `Papers.«arxiv-2510.26556».extendedMonomialForm_essentialVars_partition`: **Theorem 2.5**,
  showing that the essential variables of $f$ decompose as the disjoint union
  $\left(\bigsqcup_{i=1}^r V_i\right) \sqcup \mathrm{essentialVars}(p_C)$.
- `Papers.«arxiv-2510.26556».example27Fun`,
  `Papers.«arxiv-2510.26556».example27Fun_isNonDegenerate`,
  `Papers.«arxiv-2510.26556».example27Fun_layers_and_depth`,
  `Papers.«arxiv-2510.26556».example27Fun_extendedMonomialForm`: **Example 2.7** for
  $f(x_1, x_2, x_3, x_4) = x_1 \vee \bar{x}_2 \vee (x_3 \oplus x_4)$.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

private theorem existsUnique_extendedMonomialForm_full :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ≠ (fun _ ↦ false) →
      ∃ p : List (CanalizingLayer n) × ((Fin n → Bool) → Bool) × ZMod 2,
        IsValidExtendedMonomialForm f p.1 p.2.1 p.2.2 ∧
        (∀ p', IsValidExtendedMonomialForm f p'.1 p'.2.1 p'.2.2 → p' = p) ∧
        BooleanFunction.canalizingDepth f = (p.1.map (fun L ↦ L.vars.card)).sum ∧
        BooleanFunction.numCanalizingLayers f = p.1.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf0
    by_cases hcan : BooleanFunction.IsCanalizing f
    · by_cases htwo : ∃ i a, IsCanalizingVar f i a false ∧ IsCanalizingVar f i (!a) true
      · obtain ⟨i, a, h0, h1⟩ := htwo
        obtain ⟨p, hv, hu⟩ := validForm_singleVar_twoOutputs i a h0 h1
        let L₀ : CanalizingLayer n :=
          { vars := {i}
            shift := Pi.single i (boolEquivZMod2 a)
            nonempty := Finset.singleton_nonempty i
            support_shift := fun j hj ↦ Pi.single_eq_of_ne (Finset.notMem_singleton.mp hj) _ }
        have hL0_valid : IsValidExtendedMonomialForm f [L₀] (fun _ ↦ true) 0 := by
          refine ⟨fun x ↦ ?_, by simp [L₀], fun j hj ↦ ?_,
            not_isCanalizing_const true, ⟨fun _ ↦ false, rfl⟩,
            fun _ hlen _ ↦ absurd rfl hlen, fun _ _ ↦ rfl, fun hnil ↦ by cases hnil⟩
          · rw [evalNestedLayers_singleton]
            by_cases hxa : x i = a
            · have hL : L₀.eval x = 0 :=
                (layer_eval_eq_zero_iff L₀ x).mpr ⟨i, Finset.mem_singleton_self i, by
                  cases a <;> simp [L₀, hxa]⟩
              rw [(isCanalizingVar_def f i a false).mp h0 |>.1 x hxa, hL]; dsimp only; decide
            · have hxna : x i = !a := by cases hxi : x i <;> cases ha : a <;> simp_all
              have hL : L₀.eval x = 1 :=
                (layer_eval_eq_one_iff L₀ x).mpr fun j hj ↦ by
                  rw [Finset.mem_singleton.mp hj]; cases a <;> simp [L₀, hxna]
              rw [(isCanalizingVar_def f i (!a) true).mp h1 |>.1 x hxna, hL]; dsimp only; decide
          · rw [essentialVars_const] at hj; exact False.elim (Finset.notMem_empty j hj)
        have hp_eq : p = ([L₀], fun _ ↦ true, 0) := (hu ([L₀], fun _ ↦ true, 0) hL0_valid).symm
        have hres_const : restrictVar i (!a) f = fun _ ↦ true := funext fun y ↦ by
          rw [restrictVar_apply]
          exact (isCanalizingVar_def f i (!a) true).mp h1 |>.1 _ (extendVar_apply_self i (!a) y)
        have hdepth : BooleanFunction.canalizingDepth f = 1 := by
          rw [BooleanFunction.canalizingDepth_eq_succ_of_isCanalizingVar h0, hres_const,
            (BooleanFunction.canalizingDepth_eq_zero_iff _).mpr
              (BooleanFunction.not_isCanalizing_const true)]
        have hset_sing : canalizingLayerSet f = {i} := by
          ext j; simp only [mem_canalizingLayerSet_iff, Finset.mem_singleton]
          refine ⟨fun ⟨_, b', hjab⟩ ↦ ?_, fun hji ↦ hji ▸ ⟨a, false, h0⟩⟩
          by_contra hji
          have hb0 := hjab.output_eq_of_ne hji h0
          have hb1 := hjab.output_eq_of_ne hji h1
          rw [hb0] at hb1; cases hb1
        have hnc_peel : ¬BooleanFunction.IsCanalizing (peelFirstLayer f) := by
          have hstd := isCanalizingVar_layerInput_layerOutput
            (hset_sing ▸ Finset.mem_singleton_self i : i ∈ canalizingLayerSet f)
          rcases Bool.eq_false_or_eq_true (layerOutput f) with hout | hout
          · rw [hout] at hstd
            have hli : layerInput f i = !a := by
              cases hli_val : layerInput f i
              · cases ha_val : a
                · rw [hli_val] at hstd; rw [ha_val] at h0
                  have hf1 := (isCanalizingVar_def f i false true).mp hstd |>.1 (fun _ ↦ false) rfl
                  have hf2 := (isCanalizingVar_def f i false false).mp h0 |>.1 (fun _ ↦ false) rfl
                  rw [hf1] at hf2; cases hf2
                · rfl
              · cases ha_val : a
                · rfl
                · rw [hli_val] at hstd; rw [ha_val] at h0
                  have hf1 := (isCanalizingVar_def f i true true).mp hstd |>.1 (fun _ ↦ true) rfl
                  have hf2 := (isCanalizingVar_def f i true false).mp h0 |>.1 (fun _ ↦ true) rfl
                  rw [hf1] at hf2; cases hf2
            have hpeel_false : peelFirstLayer f = fun _ ↦ false := funext fun y ↦ by
              rw [peelFirstLayer_def, peelLayerSubset_def]
              exact (isCanalizingVar_def f i a false).mp h0 |>.1 _ (by simp [hset_sing, hli])
            rw [hpeel_false]
            exact BooleanFunction.not_isCanalizing_const false
          · rw [hout] at hstd
            have hli : layerInput f i = a := by
              cases hli_val : layerInput f i
              · cases ha_val : a
                · rfl
                · rw [hli_val] at hstd; rw [ha_val] at h1
                  have hf1 := (isCanalizingVar_def f i false false).mp hstd |>.1 (fun _ ↦ false) rfl
                  have hf2 := (isCanalizingVar_def f i false true).mp h1 |>.1 (fun _ ↦ false) rfl
                  rw [hf1] at hf2; cases hf2
              · cases ha_val : a
                · rw [hli_val] at hstd; rw [ha_val] at h1
                  have hf1 := (isCanalizingVar_def f i true false).mp hstd |>.1 (fun _ ↦ true) rfl
                  have hf2 := (isCanalizingVar_def f i true true).mp h1 |>.1 (fun _ ↦ true) rfl
                  rw [hf1] at hf2; cases hf2
                · rfl
            have hpeel_true : peelFirstLayer f = fun _ ↦ true := funext fun y ↦ by
              rw [peelFirstLayer_def, peelLayerSubset_def]
              exact (isCanalizingVar_def f i (!a) true).mp h1 |>.1 _ (by simp [hset_sing, hli])
            rw [hpeel_true]
            exact BooleanFunction.not_isCanalizing_const true
        have hnl : BooleanFunction.numCanalizingLayers f = 1 := by
          rw [BooleanFunction.numCanalizingLayers_of_isCanalizing hcan,
            (BooleanFunction.numCanalizingLayers_eq_zero_iff _).mpr hnc_peel]
        refine ⟨p, hv, hu, ?_, ?_⟩
        · rw [hp_eq, hdepth]; simp [L₀]
        · rw [hp_eq, hnl]; simp
      · exact validForm_uniqueOutput_peel hcan htwo (fun m hm g hg0 ↦ ih m hm hg0)
    · have hnc : ¬IsCanalizing f := fun hc ↦ hcan ((isCanalizing_iff f).mp hc)
      obtain ⟨hex, hunq⟩ := validForm_of_not_isCanalizing hnc hf0
      refine ⟨([], f, 0), hex, fun ⟨ls, c, q⟩ hv ↦ ?_, ?_, ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hunq ls c q hv; rfl
      · rw [(BooleanFunction.canalizingDepth_eq_zero_iff f).mpr hcan]; simp
      · rw [(BooleanFunction.numCanalizingLayers_eq_zero_iff f).mpr hcan]; simp

/-! ### Theorem 2.5: Existence, Uniqueness, Depth, and Variable Partition -/

/-- **Theorem 2.5** (`thm:he`, Equation 2.2 `eq:matts_theorem`): Every Boolean function
$f : (\text{Fin } n \to \text{Bool}) \to \text{Bool}$ with $f \not\equiv 0$ can be uniquely
written in the nested extended monomial form
$f(x_1, \dots, x_n) = M_1(M_2(\cdots(M_{r-1}(M_r p_C + 1) + 1)\cdots) + 1) + q$. -/
theorem existsUnique_extendedMonomialForm {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf0 : f ≠ (fun _ ↦ false)) :
    ∃! p : List (CanalizingLayer n) × ((Fin n → Bool) → Bool) × ZMod 2,
      IsValidExtendedMonomialForm f p.1 p.2.1 p.2.2 := by
  obtain ⟨p, hv, hu, _, _⟩ := existsUnique_extendedMonomialForm_full hf0
  exact ⟨p, hv, hu⟩

/-- **Theorem 2.5** (non-canalizing case): When $f \not\equiv 0$ is not canalizing ($k = 0$), its
unique extended monomial form has $r = 0$ layers, $p_C = f$, and $q = 0$. -/
theorem extendedMonomialForm_of_not_isCanalizing {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hnc : ¬IsCanalizing f) (hf0 : f ≠ (fun _ ↦ false))
    {layers : List (CanalizingLayer n)} {core : (Fin n → Bool) → Bool} {q : ZMod 2}
    (hvalid : IsValidExtendedMonomialForm f layers core q) :
    layers = [] ∧ core = f ∧ q = 0 :=
  (validForm_of_not_isCanalizing hnc hf0).2 layers core q hvalid

/-- **Theorem 2.5** (canalizing depth and layer count): In the extended monomial representation
`(layers, core, q)` of $f$, the canalizing depth equals $\sum_{i=1}^r |V_i|$ and the number of
canalizing layers equals $r = \text{layers.length}$. -/
theorem extendedMonomialForm_depth_eq_sum_card {n : ℕ} {f : (Fin n → Bool) → Bool}
    {layers : List (CanalizingLayer n)} {core : (Fin n → Bool) → Bool} {q : ZMod 2}
    (hvalid : IsValidExtendedMonomialForm f layers core q) :
    canalizingDepth f = (layers.map (fun L ↦ L.vars.card)).sum ∧
      numCanalizingLayers f = layers.length := by
  have hf0 : f ≠ (fun _ ↦ false) := by
    intro hzero; subst hzero
    obtain ⟨x, hx⟩ := hvalid.2.2.2.2.1
    cases layers with
    | nil =>
      have hq0 := hvalid.2.2.2.2.2.2.2 rfl
      have hfx := hvalid.1 x
      rw [evalNestedLayers_nil, hq0, add_zero] at hfx
      have hcx : core x = false := (boolEquivZMod2.injective hfx).symm
      rw [hcx] at hx; cases hx
    | cons L rest =>
      obtain ⟨i, hi⟩ := L.nonempty
      exact not_isCanalizing_const false
        ((isCanalizing_iff _).mpr ⟨i, _, _, head_isCanalizingVar_of_validForm hvalid hi⟩)
  obtain ⟨p, _, hu, hd, hnl⟩ := existsUnique_extendedMonomialForm_full hf0
  have hp1 : layers = p.1 := congrArg Prod.fst (hu (layers, core, q) hvalid)
  rw [hp1]
  exact ⟨hd, hnl⟩

/-- **Theorem 2.5** (essential variable partition): In the extended monomial representation
`(layers, core, q)` of $f$, the set of essential variables of $f$ equals the disjoint union of
the layer variable sets $\bigsqcup_{i=1}^r V_i$ and $\mathrm{essentialVars}(p_C)$. -/
theorem extendedMonomialForm_essentialVars_partition {n : ℕ} {f : (Fin n → Bool) → Bool}
    {layers : List (CanalizingLayer n)} {core : (Fin n → Bool) → Bool} {q : ZMod 2}
    (hvalid : IsValidExtendedMonomialForm f layers core q) :
    essentialVars f = layerVarsUnion layers ∪ essentialVars core ∧
      Disjoint (layerVarsUnion layers) (essentialVars core) := by
  classical
  refine ⟨?_, Finset.disjoint_left.mpr fun i hi_u hi_c ↦ hvalid.2.2.1 i hi_c hi_u⟩
  ext i; simp only [Finset.mem_union]
  refine ⟨fun hi_ess ↦ ?_, fun hi_or ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨hnot_u, hnot_c⟩ := hnot
    obtain ⟨x, hx⟩ := mem_essentialVars_iff.mp hi_ess
    have hcore_eq : core (flipCoord i x) = core x :=
      eq_of_eqOn_essentialVars core fun j hj ↦
        flipCoord_of_ne x (fun heq : j = i ↦ hnot_c (heq ▸ hj))
    have heval_eq : ∀ (ls : List (CanalizingLayer n)) (q' : ZMod 2),
        (∀ L ∈ ls, i ∉ L.vars) →
        evalNestedLayers ls (fun y ↦ boolEquivZMod2 (core y)) q' (flipCoord i x) =
          evalNestedLayers ls (fun y ↦ boolEquivZMod2 (core y)) q' x := by
      intro ls; induction ls with
      | nil => intro _ _; simp [hcore_eq]
      | cons L rest ih =>
        intro q' hnotL
        have hL_eval : L.eval (flipCoord i x) = L.eval x :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [flipCoord_of_ne x (fun heq : j = i ↦ hnotL L List.mem_cons_self (heq ▸ hj))]
        cases rest with
        | nil => rw [evalNestedLayers_singleton, evalNestedLayers_singleton, hL_eval, hcore_eq]
        | cons L₂ rest₂ =>
          rw [evalNestedLayers_cons, evalNestedLayers_cons, hL_eval,
            ih 1 (fun L' hL' ↦ hnotL L' (List.mem_cons_of_mem L hL'))]
    have hf1 := hvalid.1 (flipCoord i x)
    rw [heval_eq layers q (fun L hL hmem ↦
      hnot_u ((mem_layerVarsUnion_iff layers i).mpr ⟨L, hL, hmem⟩)), ← hvalid.1 x] at hf1
    exact hx (boolEquivZMod2.injective hf1).symm
  · rcases hi_or with hi_u | hi_c
    · obtain ⟨L_k, hLk_mem, hi_Lk⟩ := (mem_layerVarsUnion_iff layers i).mp hi_u
      obtain ⟨pref, suf, rfl⟩ := List.mem_iff_append.mp hLk_mem
      have hpw_app := List.pairwise_append.mp (List.map_append ▸ hvalid.2.1)
      have hdisj_Lk_suf : ∀ L ∈ suf, Disjoint L_k.vars L.vars := fun L hL ↦
        (List.pairwise_cons.mp hpw_app.2.1).1 L.vars (List.mem_map.mpr ⟨L, hL, rfl⟩)
      have hdisj_pref_Lk : ∀ L ∈ pref, Disjoint L.vars L_k.vars := fun L hL ↦
        hpw_app.2.2 L.vars (List.mem_map.mpr ⟨L, hL, rfl⟩) L_k.vars (by simp)
      obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.2.1
      let base : Fin n → Bool := fun u ↦
        if u ∈ L_k.vars then !(boolEquivZMod2.symm (L_k.shift u))
        else if h : ∃ L ∈ pref, u ∈ L.vars then !(boolEquivZMod2.symm (h.choose.shift u))
        else match suf with
          | [] => x₀ u
          | L_next :: _ => boolEquivZMod2.symm (L_next.shift u)
      let x : Fin n → Bool := fun u ↦ if u = i then boolEquivZMod2.symm (L_k.shift i) else base u
      refine mem_essentialVars_iff.mpr ⟨x, fun heq ↦ ?_⟩
      have hpref_all1 : ∀ L ∈ pref, L.eval x = 1 ∧ L.eval (flipCoord i x) = 1 := by
        intro L hL
        have hiL : i ∉ L.vars := Finset.disjoint_right.mp (hdisj_pref_Lk L hL) hi_Lk
        have hval : ∀ u ∈ L.vars, base u = !(boolEquivZMod2.symm (L.shift u)) := by
          intro u hu
          have hu_Lk : u ∉ L_k.vars := Finset.disjoint_left.mp (hdisj_pref_Lk L hL) hu
          have hex : ∃ L' ∈ pref, u ∈ L'.vars := ⟨L, hL, hu⟩
          have hch : hex.choose = L := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (pairwise_vars_disjoint_of_ne hpw_app.1 hex.choose_spec.1 hL hne)
              hex.choose_spec.2 hu
          simp [base, hu_Lk, hex, hch]
        refine ⟨(layer_eval_eq_one_iff L x).mpr fun u hu ↦ ?_,
          (layer_eval_eq_one_iff L (flipCoord i x)).mpr fun u hu ↦ ?_⟩
        · have hui : u ≠ i := fun heq' ↦ hiL (heq' ▸ hu)
          simp [x, hui, hval u hu]
        · have hui : u ≠ i := fun heq' ↦ hiL (heq' ▸ hu)
          rw [flipCoord_of_ne x hui]; simp [x, hui, hval u hu]
      have hLk0 : L_k.eval x = 0 := (layer_eval_eq_zero_iff L_k x).mpr ⟨i, hi_Lk, by simp [x]⟩
      have hLk1 : L_k.eval (flipCoord i x) = 1 :=
        (layer_eval_eq_one_iff L_k (flipCoord i x)).mpr fun u hu ↦ by
          by_cases hui : u = i
          · subst hui; rw [flipCoord_same]; simp [x]
          · rw [flipCoord_of_ne x hui]; simp [x, base, hui, hu]
      have hdiff_suf : ∀ r' : ZMod 2,
          evalNestedLayers (L_k :: suf) (fun y ↦ boolEquivZMod2 (core y)) r' x ≠
            evalNestedLayers (L_k :: suf) (fun y ↦ boolEquivZMod2 (core y)) r' (flipCoord i x) := by
        intro r'; cases suf with
        | nil =>
          have hcore1 : core (flipCoord i x) = true := by
            rw [← hx₀]; refine eq_of_eqOn_essentialVars core fun u hu ↦ ?_
            have hnot_u := hvalid.2.2.1 u hu
            have hui : u ≠ i := fun heq' ↦
              hnot_u
                ((mem_layerVarsUnion_iff (pref ++ L_k :: []) u).mpr ⟨L_k, by simp, heq' ▸ hi_Lk⟩)
            have hu_Lk : u ∉ L_k.vars := fun hm ↦
              hnot_u ((mem_layerVarsUnion_iff (pref ++ L_k :: []) u).mpr ⟨L_k, by simp, hm⟩)
            have hu_pref : ¬∃ L ∈ pref, u ∈ L.vars := fun ⟨L, hL, hm⟩ ↦
              hnot_u ((mem_layerVarsUnion_iff (pref ++ L_k :: []) u).mpr
                ⟨L, List.mem_append_left _ hL, hm⟩)
            rw [flipCoord_of_ne x hui]; simp [x, base, hui, hu_Lk, hu_pref]
          rw [evalNestedLayers_singleton, evalNestedLayers_singleton,
            hLk0, hLk1, hcore1, zero_mul, zero_add, one_mul, add_comm]
          exact (zmod2_add_one_ne r').symm
        | cons L_next rest_suf =>
          obtain ⟨u_next, hu_next⟩ := L_next.nonempty
          have hLnext0 : L_next.eval (flipCoord i x) = 0 := by
            refine (layer_eval_eq_zero_iff L_next (flipCoord i x)).mpr ⟨u_next, hu_next, ?_⟩
            have hui : u_next ≠ i := fun heq' ↦
              Finset.disjoint_left.mp (hdisj_Lk_suf L_next List.mem_cons_self) hi_Lk
                (heq' ▸ hu_next)
            have hu_Lk : u_next ∉ L_k.vars :=
              Finset.disjoint_right.mp (hdisj_Lk_suf L_next List.mem_cons_self) hu_next
            have hu_pref : ¬∃ L ∈ pref, u_next ∈ L.vars := fun ⟨L, hL, hm⟩ ↦
              Finset.disjoint_right.mp
                (hpw_app.2.2 L.vars (List.mem_map.mpr ⟨L, hL, rfl⟩) L_next.vars (by simp))
                hu_next hm
            rw [flipCoord_of_ne x hui]; simp [x, base, hui, hu_Lk, hu_pref]
          rw [evalNestedLayers_of_head_eq_zero hLk0, evalNestedLayers_cons,
            ite_eq_right_iff.mpr (fun h0 ↦ by rw [hLk1] at h0; cases h0),
            evalNestedLayers_of_head_eq_zero hLnext0, add_comm]
          exact (zmod2_add_one_ne r').symm
      apply evalNestedLayers_append_ne_of_all_one (L_k :: suf) _ x (flipCoord i x)
        hdiff_suf pref q hpref_all1
      rw [← hvalid.1 x, ← hvalid.1 (flipCoord i x), heq]
    · have hnot_u : i ∉ layerVarsUnion layers := hvalid.2.2.1 i hi_c
      obtain ⟨x₀, hx₀⟩ := mem_essentialVars_iff.mp hi_c
      let x : Fin n → Bool := fun u ↦
        if h : ∃ L ∈ layers, u ∈ L.vars then !(boolEquivZMod2.symm (h.choose.shift u)) else x₀ u
      have hlayers_all1 : ∀ L ∈ layers, L.eval x = 1 ∧ L.eval (flipCoord i x) = 1 := by
        intro L hL
        have hiL : i ∉ L.vars := fun hm ↦
          hnot_u ((mem_layerVarsUnion_iff layers i).mpr ⟨L, hL, hm⟩)
        have hval : ∀ u ∈ L.vars, x u = !(boolEquivZMod2.symm (L.shift u)) := fun u hu ↦ by
          have hex : ∃ L' ∈ layers, u ∈ L'.vars := ⟨L, hL, hu⟩
          have hch : hex.choose = L := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (pairwise_vars_disjoint_of_ne hvalid.2.1 hex.choose_spec.1 hL hne)
              hex.choose_spec.2 hu
          simp [x, hex, hch]
        refine ⟨(layer_eval_eq_one_iff L x).mpr hval,
          (layer_eval_eq_one_iff L (flipCoord i x)).mpr fun u hu ↦ ?_⟩
        rw [flipCoord_of_ne x (fun heq : u = i ↦ hiL (heq ▸ hu))]; exact hval u hu
      have hcore_x : core x = core x₀ := eq_of_eqOn_essentialVars core fun u hu ↦ by
        have hnot : ¬∃ L ∈ layers, u ∈ L.vars := fun h ↦
          hvalid.2.2.1 u hu ((mem_layerVarsUnion_iff layers u).mpr h)
        simp [x, hnot]
      have hcore_flip : core (flipCoord i x) = core (flipCoord i x₀) :=
        eq_of_eqOn_essentialVars core fun u hu ↦ by
          by_cases hui : u = i
          · subst hui; rw [flipCoord_same, flipCoord_same]
            have hnot : ¬∃ L ∈ layers, u ∈ L.vars := fun h ↦
              hnot_u ((mem_layerVarsUnion_iff layers u).mpr h)
            simp [x, hnot]
          · rw [flipCoord_of_ne x hui, flipCoord_of_ne x₀ hui]
            have hnot : ¬∃ L ∈ layers, u ∈ L.vars := fun h ↦
              hvalid.2.2.1 u hu ((mem_layerVarsUnion_iff layers u).mpr h)
            simp [x, hnot]
      refine mem_essentialVars_iff.mpr ⟨x, fun heq ↦ ?_⟩
      have htail : ∀ r' : ZMod 2,
          evalNestedLayers [] (fun y ↦ boolEquivZMod2 (core y)) r' x ≠
            evalNestedLayers [] (fun y ↦ boolEquivZMod2 (core y)) r' (flipCoord i x) := by
        intro r' heq'; rw [evalNestedLayers_nil, evalNestedLayers_nil] at heq'
        have hcx : core x = core (flipCoord i x) := boolEquivZMod2.injective
          (by have := congrArg (· + r') heq'; simpa [add_assoc, zmod2_add_self] using this)
        rw [hcore_x, hcore_flip] at hcx; exact hx₀ hcx
      have happ := evalNestedLayers_append_ne_of_all_one [] _ x (flipCoord i x)
        htail layers q hlayers_all1
      rw [List.append_nil, ← hvalid.1 x, ← hvalid.1 (flipCoord i x), heq] at happ
      exact happ rfl

/-! ### Example 2.7: $f(x_1, x_2, x_3, x_4) = x_1 \vee \bar{x}_2 \vee (x_3 \oplus x_4)$ -/

/-- **Example 2.7** (`main.tex:225-227`): The $4$-variable Boolean function
$f(x_1, x_2, x_3, x_4) = x_1 \vee \bar{x}_2 \vee (x_3 \oplus x_4)$. -/
@[expose, nolint defsWithUnderscore] def example27Fun (x : Fin 4 → Bool) : Bool :=
  x 0 || !x 1 || (x 2 != x 3)

/-- The first canalizing layer $M_1 = (x_1 + 1)(x_2 + 0)$ of `example27Fun`. -/
@[expose, nolint defsWithUnderscore] def example27Layer : CanalizingLayer 4 where
  vars := {0, 1}
  shift := fun j ↦ if j = 0 then 1 else 0
  nonempty := ⟨0, by simp⟩
  support_shift := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1]

/-- The core polynomial $p_C(x) = x_3 \oplus x_4 \oplus 1$ in the extended monomial form
$f(x) = M_1(x) p_C(x) + 1$ of `example27Fun`. -/
@[expose, nolint defsWithUnderscore] def example27Core (x : Fin 4 → Bool) : Bool :=
  !(x 2 != x 3)

/-- **Example 2.7**: `example27Fun` is non-degenerate (essential in all four variables). -/
theorem example27Fun_isNonDegenerate : IsNonDegenerate example27Fun := by
  intro i; fin_cases i <;> exact ⟨fun j ↦ if j = 1 then true else false, by decide⟩

/-- **Example 2.7**: Explicit valid extended monomial form of `example27Fun` with layer
$M_1 = (x_1 + 1)(x_2 + 0)$, core $p_C(x) = x_3 \oplus x_4 \oplus 1$, and $q = 1$. -/
theorem example27Fun_extendedMonomialForm :
    IsValidExtendedMonomialForm example27Fun [example27Layer] example27Core 1 := by
  refine ⟨?_, by simp [example27Layer], fun j hj ↦ ?_, ?_,
    ⟨fun _ ↦ false, by decide⟩,
    fun _ hlen _ ↦ by simp at hlen,
    fun _ ⟨L, hL, hcard⟩ ↦ by cases hL; simp [example27Layer] at hcard,
    fun hnil ↦ by cases hnil⟩
  · decide
  · obtain ⟨x, hx⟩ := mem_essentialVars_iff.mp hj
    fin_cases j
    · simp [example27Core, flipCoord_apply] at hx
    · simp [example27Core, flipCoord_apply] at hx
    · simp [example27Layer]
    · simp [example27Layer]
  · intro hc
    obtain ⟨j, a, b, hjab⟩ := (isCanalizing_iff example27Core).mp hc
    fin_cases j
    · have h1' := hjab.1 (fun _ ↦ a) rfl
      have h2' := hjab.1 (fun k ↦ if k = 2 then !a else a) rfl
      cases a <;> cases b <;> simp [example27Core] at h1' h2'
    · have h1' := hjab.1 (fun _ ↦ a) rfl
      have h2' := hjab.1 (fun k ↦ if k = 2 then !a else a) rfl
      cases a <;> cases b <;> simp [example27Core] at h1' h2'
    · have h1' := hjab.1 (fun k ↦ if k = 2 then a else false) rfl
      have h2' := hjab.1 (fun k ↦ if k = 2 then a else true) rfl
      cases a <;> cases b <;> simp [example27Core] at h1' h2'
    · have h1' := hjab.1 (fun k ↦ if k = 3 then a else false) rfl
      have h2' := hjab.1 (fun k ↦ if k = 3 then a else true) rfl
      cases a <;> cases b <;> simp [example27Core] at h1' h2'

/-- **Example 2.7**: `example27Fun` has first canalizing layer $\{0, 1\}$ with canalized output
`true`, $1$ canalizing layer, and canalizing depth $2$. -/
theorem example27Fun_layers_and_depth :
    canalizingLayerSet example27Fun = {0, 1} ∧
    layerOutput example27Fun = true ∧
    numCanalizingLayers example27Fun = 1 ∧
    canalizingDepth example27Fun = 2 := by
  have h0 : IsCanalizingVar example27Fun 0 true true :=
    ⟨fun x hx ↦ by simp [example27Fun, hx],
      ⟨fun j ↦ if j = 1 then true else false, by decide, by decide⟩⟩
  have h1 : IsCanalizingVar example27Fun 1 false true :=
    ⟨fun x hx ↦ by simp [example27Fun, hx],
      ⟨fun j ↦ if j = 1 then true else false, by decide, by decide⟩⟩
  have hset : canalizingLayerSet example27Fun = {0, 1} := by
    ext j; simp only [mem_canalizingLayerSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨a, b, hjab⟩ ↦ ?_, fun hj ↦ ?_⟩
    · fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; have hb : b = true := hjab.output_eq_of_ne (by decide) h0; subst hb
        have h1' :=
          hjab.1 (fun k ↦ if k = 0 then false else if k = 1 then true else a) (by simp)
        cases a <;> simp [example27Fun] at h1'
      · exfalso; have hb : b = true := hjab.output_eq_of_ne (by decide) h0; subst hb
        have h1' :=
          hjab.1 (fun k ↦ if k = 0 then false else if k = 1 then true else a) (by simp)
        cases a <;> simp [example27Fun] at h1'
    · rcases hj with rfl | rfl
      · exact ⟨true, true, h0⟩
      · exact ⟨false, true, h1⟩
  have hout : layerOutput example27Fun = true := by
    have hstd := isCanalizingVar_layerInput_layerOutput
      (hset ▸ (by simp : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
    cases hout_val : layerOutput example27Fun
    · rw [hout_val] at hstd
      cases hli_val : layerInput example27Fun 0
      · rw [hli_val] at hstd
        have hf := (isCanalizingVar_def example27Fun 0 false false).mp hstd |>.1
          (fun j ↦ if j = 1 then false else false) rfl
        simp [example27Fun] at hf
      · rw [hli_val] at hstd
        have hf := (isCanalizingVar_def example27Fun 0 true false).mp hstd |>.1
          (fun _ ↦ true) rfl
        simp [example27Fun] at hf
    · rfl
  obtain ⟨hdepth, hnl⟩ := extendedMonomialForm_depth_eq_sum_card example27Fun_extendedMonomialForm
  refine ⟨hset, hout, ?_, ?_⟩
  · simpa [example27Layer] using hnl
  · simpa [example27Layer] using hdepth

end Papers.arxiv_2510_26556
