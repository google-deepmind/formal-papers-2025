module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11419.DijkstraCorrectness
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partial Bidirectional Dijkstra (Theorem 10) and Counterexamples

Formalizes the partial bidirectional Dijkstra variant (Algorithm 2, Section 6) and the worked
counterexamples and non-vacuity witnesses of `arXiv:2501.11419`:

- **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`): `alg2Step` and `alg2`.
- **Theorem 10** (`thm:bi_correctness`, `main.tex:323-328`): `alg2_tdn_correct` and
  `alg2_ln_correct` on the zero-fee-at-source transformed LN `N.zeroSourceFees s` (`main.tex:311`).
- **Step-count domination** (`main.tex:356`): `alg2_steps_le_alg1_steps` and the hub-and-spoke
  strict improvement `hubSpoke_alg2_fewer_steps` (`fig:hub_spoke_ln`, `main.tex:299`).
- **Non-consistent counterexample** (`fig:consistent_map_eg_a/b`, `main.tex:272-285`):
  `nonconsistent_counterexample`.
- **Formalization-note witnesses**: `alg1_literal_line9_counterexample` (`main.tex:182, 347`),
  `alg2_requires_zeroSourceFees_counterexample` (`main.tex:311`), and joint non-vacuity
  `ln_path_planning_nonvacuity`.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti

/-! ## Definition and step equations of Algorithm 2 -/

section Algorithm2Def

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable [LinearOrder W] [AddCommMonoid W]

/-- Single iteration of **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`): extends
Algorithm 1 with the early-termination check at lines 8–9 (`main.tex:343-345`): if the popped
vertex `u` has an arc `(u, s) ∈ E(G^T)` with sufficient balance `a + c(u) ≤ b'(u, s)`, set
`c(s) := c(u)`, `p(s) := some u`, and terminate. -/
noncomputable def alg2Step (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    (st : DijkstraState V W) : DijkstraState V W :=
  if st.done then st
  else
    match extractMinVertex st with
    | none => { st with done := true }
    | some u =>
      if u = s then
        { st with settled := insert u st.settled, done := true, steps := st.steps + 1 }
      else
        match st.cost u with
        | ⊤ => { st with done := true }
        | (du : W) =>
          let _ : Decidable (G'.Adj u s ∧ a + du ≤ b' u s) := Classical.propDecidable _
          if G'.Adj u s ∧ a + du ≤ b' u s then
            { settled := insert u st.settled
              cost := Function.update st.cost s (du : WithTop W)
              parent := Function.update st.parent s (some u)
              done := true
              steps := st.steps + 1 }
          else
            { settled := insert u st.settled
              cost := fun v' =>
                let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                  Classical.propDecidable _
                if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                    ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
                then ((du + f' u v' (a + du) : W) : WithTop W)
                else st.cost v'
              parent := fun v' =>
                let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                  Classical.propDecidable _
                if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                    ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
                then some u
                else st.parent v'
              done := false
              steps := st.steps + 1 }

/-- Once `st.done = true`, `alg2Step` is a fixed point. -/
theorem alg2Step_of_done (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} (h : st.done = true) :
    alg2Step G' f' b' s a st = st := by
  unfold alg2Step
  simp [h]

/-- Step equation for `alg2Step` when the early-termination condition holds on popped `u ≠ s`. -/
theorem alg2Step_of_some_early (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V)
    (a : W) {st : DijkstraState V W} {u : V} {du : W} (hd : st.done = false)
    (hmin : extractMinVertex st = some u) (hus : u ≠ s) (hcu : st.cost u = (du : WithTop W))
    (hearly : G'.Adj u s ∧ a + du ≤ b' u s) :
    alg2Step G' f' b' s a st =
      { settled := insert u st.settled
        cost := Function.update st.cost s (du : WithTop W)
        parent := Function.update st.parent s (some u)
        done := true
        steps := st.steps + 1 } := by
  unfold alg2Step
  simp [hd, hmin, hus, hcu, hearly]

/-- Step equation for `alg2Step` when the early-termination condition does not hold on `u ≠ s`:
the transition coincides identically with `alg1Step`. -/
theorem alg2Step_eq_alg1Step_of_not_early (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    (s : V) (a : W) {st : DijkstraState V W} {u : V} {du : W} (hd : st.done = false)
    (hmin : extractMinVertex st = some u) (hus : u ≠ s) (hcu : st.cost u = (du : WithTop W))
    (hno : ¬ (G'.Adj u s ∧ a + du ≤ b' u s)) :
    alg2Step G' f' b' s a st = alg1Step G' f' b' s a st := by
  rw [alg1Step_of_some_ne G' f' b' s a hd hmin hus hcu]
  unfold alg2Step
  simp [hd, hmin, hus, hcu, hno]

/-- **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`): partial bidirectional Dijkstra
variant for LN path planning on `G^T`. -/
noncomputable def alg2 (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (t s : V) (a : W) :
    DijkstraState V W :=
  (alg2Step G' f' b' s a)^[Fintype.card V + 1] (initDijkstraState t)

/-- **Step-count domination** (`main.tex:356`): for any graph, fee map, balances, and payment
amount, Algorithm 2 executes at most as many vertex-extraction iterations as Algorithm 1. -/
theorem alg2_steps_le_alg1_steps (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    (t s : V) (a : W) :
    (alg2 G' f' b' t s a).steps ≤ (alg1 G' f' b' t s a).steps := by
  have hiter : ∀ k,
      (alg2Step G' f' b' s a)^[k] (initDijkstraState t) =
        (alg1Step G' f' b' s a)^[k] (initDijkstraState t) ∨
      (((alg2Step G' f' b' s a)^[k] (initDijkstraState t)).done = true ∧
        ((alg2Step G' f' b' s a)^[k] (initDijkstraState t)).steps ≤
          ((alg1Step G' f' b' s a)^[k] (initDijkstraState t)).steps) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with heq | ⟨hd2, hle⟩
      · rw [heq]
        set st := (alg1Step G' f' b' s a)^[k] (initDijkstraState t)
        by_cases hd : st.done = true
        · rw [alg2Step_of_done G' f' b' s a hd, alg1Step_of_done G' f' b' s a hd]
          exact Or.inl rfl
        · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
          cases hmin : extractMinVertex st with
          | none =>
            rw [alg1Step_of_none G' f' b' s a hdf hmin]
            unfold alg2Step; simp [hdf, hmin]
          | some u =>
            by_cases hus : u = s
            · subst hus
              rw [alg1Step_of_some_eq G' f' b' u a hdf hmin]
              unfold alg2Step; simp [hdf, hmin]
            · cases hcu : st.cost u with
              | top =>
                rw [alg1Step_of_some_top G' f' b' s a hdf hmin hus hcu]
                unfold alg2Step; simp [hdf, hmin, hus, hcu]
              | coe du =>
                by_cases hearly : G'.Adj u s ∧ a + du ≤ b' u s
                · rw [alg2Step_of_some_early G' f' b' s a hdf hmin hus hcu hearly,
                    alg1Step_of_some_ne G' f' b' s a hdf hmin hus hcu]
                  exact Or.inr ⟨rfl, le_rfl⟩
                · rw [alg2Step_eq_alg1Step_of_not_early G' f' b' s a hdf hmin hus hcu hearly]
                  exact Or.inl rfl
      · rw [alg2Step_of_done G' f' b' s a hd2]
        exact Or.inr ⟨hd2, hle.trans (alg1Step_steps_mono G' f' b' s a _)⟩
  rw [alg1_eq_iterate]
  rcases hiter (Fintype.card V + 1) with heq | ⟨_, hle⟩
  · exact le_of_eq (congrArg DijkstraState.steps heq)
  · exact hle

end Algorithm2Def

/-! ## Correctness of Algorithm 2 (Theorem 10) -/

section Algorithm2Proofs

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W]

/-- Additional invariant maintained by Algorithm 2 while running: no already-settled vertex `w`
had a feasible direct arc `(w, s)` in `G'`, since Algorithm 2 would have terminated on `w`. -/
private def Alg2Inv (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    [∀ u v x, Decidable (x ≤ b' u v)] (t s : V) (a : W)
    (st : DijkstraState V W) : Prop :=
  if st.done then
    TDNDoneSpec ⟨G', withBarrier b' f'⟩ t s a st
  else
    TDNInv ⟨G', withBarrier b' f'⟩ t a st ∧ s ∉ st.settled ∧
      ∀ w ∈ st.settled, ∀ dw : W, st.cost w = (dw : WithTop W) →
        G'.Adj w s → ¬ (a + dw ≤ b' w s)

private theorem alg2Step_preserves {G' : Digraph V} {f' : V → V → W → W} {b' : V → V → W}
    [∀ u v x, Decidable (x ≤ b' u v)] {t s : V} {a : W}
    (hcons : IsConsistentFee G' f')
    (hzero : ∀ u x, G'.Adj u s → f' u s x = 0)
    {st : DijkstraState V W} (h : Alg2Inv G' f' b' t s a st) :
    Alg2Inv G' f' b' t s a (alg2Step G' f' b' s a st) ∧
      ((alg2Step G' f' b' s a st).done = false →
        st.settled.card < (alg2Step G' f' b' s a st).settled.card) := by
  set T : TimeDependentNetwork V W := ⟨G', withBarrier b' f'⟩ with hT
  have hconsExt : IsConsistentExtFee T.graph T.travelTime := withBarrier_isConsistent hcons
  unfold Alg2Inv at h ⊢
  unfold alg2Step
  by_cases hdone : st.done = true
  · simp only [hdone, ↓reduceIte] at h ⊢
    exact ⟨h, fun hf => by simp at hf⟩
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
    simp only [hdone_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hinv, hs_not, hno_early⟩ := h
    cases hmin : extractMinVertex st with
    | none =>
      have hnone := (extractMinVertex_eq_none_iff st).mp hmin
      refine ⟨?_, fun hf => by simp at hf⟩
      simp only [↓reduceIte]
      exact Or.inl ⟨hnone s hs_not, fun q => hinv.unreachable_of_all_top hconsExt hnone hs_not q⟩
    | some u =>
      obtain ⟨hu_not, hu_fin, hu_min⟩ := extractMinVertex_eq_some_spec hmin
      by_cases hus : u = s
      · subst hus
        simp only [↓reduceIte]
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
        have hdu' : st.cost u = (du : WithTop W) := hdu.symm
        obtain ⟨q, hrec, hpath, _, harr⟩ := hinv.reconstruct_finite hu_fin
        refine ⟨Or.inr ⟨du, hdu', q, hrec, hpath, ?_, ?_⟩, fun hf => by simp at hf⟩
        · rw [harr, hdu', ← WithTop.coe_add]
        · rw [isMinTimeTDNPath_iff]
          intro q'
          rw [harr]
          exact hinv.min_unsettled_optimal hconsExt hu_not hu_min q'
      · simp only [ite_eq_right hus]
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
        have hdu' : st.cost u = (du : WithTop W) := hdu.symm
        rw [hdu']
        by_cases hearly : G'.Adj u s ∧ a + du ≤ b' u s
        · simp only [ite_eq_left hearly, ↓reduceIte]
          refine ⟨Or.inr ⟨du, by simp, ?_⟩, fun hf => by simp at hf⟩
          have hopt_s : ∀ q' : ArrowWalk T.graph.AdjHom t s,
              ((a + du : W) : WithTop W) ≤ tdnArrivalTime T q' (a : WithTop W) := by
            intro q'
            cases q' with
            | nil =>
              have hle0 : (du : WithTop W) ≤ (0 : WithTop W) := by
                rw [← hdu', ← hinv.source_cost]
                exact hu_min t hs_not
              have hdu0 : du = 0 :=
                le_antisymm (WithTop.coe_le_coe.mp hle0) (zero_le (a := du))
              change ((a + du : W) : WithTop W) ≤
                tdnArrivalTime T (ArrowWalk.nil t) (a : WithTop W)
              rw [tdnArrivalTime_nil, hdu0, add_zero]
            | @cons w _ q₀' e' =>
              change ((a + du : W) : WithTop W) ≤
                tdnArrivalTime T (ArrowWalk.cons q₀' e') (a : WithTop W)
              rw [tdnArrivalTime_cons]
              by_cases hw : w ∈ st.settled
              · obtain ⟨dw, hdw⟩ := WithTop.ne_top_iff_exists.mp (hinv.settled_finite w hw)
                have hdw' : st.cost w = (dw : WithTop W) := hdw.symm
                have hnot_bal := hno_early w hw dw hdw' e'.down
                have hlb := hinv.lower_bound w q₀' hw
                rw [hdw'] at hlb
                cases hq0 : tdnArrivalTime T q₀' (a : WithTop W) with
                | top => rw [extArcStep_top]; exact le_top
                | coe y =>
                  rw [hq0] at hlb
                  have hle_y : a + dw ≤ y := WithTop.coe_le_coe.mp hlb
                  have hnot_y : ¬ (y ≤ b' w s) := fun hy => hnot_bal (hle_y.trans hy)
                  rw [extArcStep_coe, hT]
                  simp only [withBarrier_of_not_le hnot_y, WithTop.add_top]
                  exact le_top
              · obtain ⟨x, hx, hxq⟩ := hinv.cut hconsExt q₀' hw
                have hle_x : ((a + du : W) : WithTop W) ≤ (a : WithTop W) + st.cost x := by
                  change (a : WithTop W) + (du : WithTop W) ≤ _
                  rw [← hdu']
                  exact (withTop_add_le_add_iff_left a _ _).mpr (hu_min x hx)
                have hmono := le_tdnArrivalTime T ((ArrowWalk.nil w).cons e')
                  (tdnArrivalTime T q₀' (a : WithTop W))
                simp only [tdnArrivalTime_cons, tdnArrivalTime_nil] at hmono
                exact hle_x.trans (hxq.trans hmono)
          by_cases hst : s = t
          · subst hst
            have hle0 : (du : WithTop W) ≤ (0 : WithTop W) := by
              rw [← hdu', ← hinv.source_cost]
              exact hu_min s hs_not
            have hdu0 : du = 0 :=
              le_antisymm (WithTop.coe_le_coe.mp hle0) (zero_le (a := du))
            refine ⟨ArrowWalk.nil s,
              reconstructWalk_self T.graph (Function.update st.parent s (some u)) s
                (Fintype.card V),
              ArrowWalk.isPath_nil s, ?_, ?_⟩
            · rw [tdnArrivalTime_nil, hdu0, add_zero]
            · rw [isMinTimeTDNPath_iff]
              intro q'
              rw [tdnArrivalTime_nil]
              simpa [hdu0] using hopt_s q'
          · obtain ⟨rank, hrb, hps⟩ := hinv.parent_spec
            have hcard_lt : st.settled.card < Fintype.card V := by
              have hss : st.settled ⊂ Finset.univ :=
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                  hs_not (heq ▸ Finset.mem_univ s)⟩
              exact Finset.card_lt_card hss
            have hrec_u : ∃ q₀ : ArrowWalk T.graph.AdjHom t u,
                reconstructWalk T.graph (Function.update st.parent s (some u)) t
                    (Fintype.card V - 1) u = some q₀ ∧
                q₀.IsPath ∧
                (∀ w ∈ q₀.vertices, w = u ∨ w ∈ st.settled) ∧
                tdnArrivalTime T q₀ (a : WithTop W) = ((a + du : W) : WithTop W) := by
              by_cases hut : u = t
              · subst hut
                refine ⟨ArrowWalk.nil u,
                  reconstructWalk_self T.graph (Function.update st.parent s (some u)) u _,
                  ArrowWalk.isPath_nil u, ?_, ?_⟩
                · intro w hw
                  rw [ArrowWalk.vertices_nil, List.mem_singleton] at hw
                  exact Or.inl hw
                · have hdu0 : du = 0 :=
                    WithTop.coe_injective (hdu'.symm.trans hinv.source_cost)
                  rw [tdnArrivalTime_nil, hdu0, add_zero]
              · obtain ⟨w₀, dw₀, hpu, hw₀_s, hadj₀, hcw₀, hcuw₀, _⟩ := hps u hut hu_fin
                have h2_le : st.settled.card + 2 ≤ Fintype.card V := by
                  have hsub : insert u (insert s st.settled) ⊆ Finset.univ := Finset.subset_univ _
                  have hcard := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by
                        simp only [Finset.mem_insert, not_or]; exact ⟨hus, hu_not⟩),
                    Finset.card_insert_of_notMem hs_not, Finset.card_univ] at hcard
                  omega
                obtain ⟨fuel, hfuel⟩ : ∃ fuel, Fintype.card V - 1 = fuel + 1 :=
                  ⟨Fintype.card V - 2, by omega⟩
                have hrw₀_lt : rank w₀ < fuel := by
                  have := hrb w₀ hw₀_s
                  omega
                obtain ⟨q₁, hrec₁, hpath₁, hverts₁, harr₁⟩ :=
                  reconstructWalk_of_settled hinv hps fuel w₀ hw₀_s hrw₀_lt
                have hcongr := reconstructWalk_of_settled_parent_congr (G' := T.graph) (t := t)
                  (S := st.settled) (p₁ := st.parent) (p₂ := Function.update st.parent s (some u))
                  (rank := rank)
                  (fun v hv =>
                    (Function.update_of_ne (fun hvs => hs_not (by rwa [← hvs])) _ _).symm)
                  (fun v hv hvt x hpx => by
                    obtain ⟨x', _, hpx', hx's, _, _, _, hrx'⟩ :=
                      hps v hvt (hinv.settled_finite v hv)
                    have : x' = x := Option.some.inj (hpx'.symm.trans hpx)
                    subst this
                    exact ⟨hx's, hrx' hv⟩)
                  fuel w₀ hw₀_s hrw₀_lt
                refine ⟨q₁.cons ⟨hadj₀⟩, ?_, ?_, ?_, ?_⟩
                · have hpu' : Function.update st.parent s (some u) u = some w₀ := by
                    rw [Function.update_of_ne hus, hpu]
                  rw [hfuel, reconstructWalk_succ_of_ne T.graph _ t fuel hut hpu' hadj₀,
                    ← hcongr, hrec₁]
                  rfl
                · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
                    List.nodup_append]
                  refine ⟨(ArrowWalk.isPath_def _).mp hpath₁, List.nodup_singleton u, ?_⟩
                  intro w hw u' hu' heq
                  rw [List.mem_singleton] at hu'
                  subst hu'; subst heq
                  exact hu_not (hverts₁ w hw).1
                · intro w hw
                  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                    List.mem_singleton] at hw
                  rcases hw with hw | rfl
                  · exact Or.inr (hverts₁ w hw).1
                  · exact Or.inl rfl
                · rw [tdnArrivalTime_cons, harr₁, hcw₀, ← WithTop.coe_add,
                    ← withTop_add_arcStep T.travelTime w₀ u a dw₀, ← hcuw₀, hdu', ← WithTop.coe_add]
            obtain ⟨q₀, hrec₀, hpath₀, hverts₀, harr₀⟩ := hrec_u
            obtain ⟨fuel_s, hfuel_s⟩ : ∃ fuel_s, Fintype.card V = fuel_s + 1 :=
              ⟨Fintype.card V - 1, by omega⟩
            have hfuel_eq : Fintype.card V - 1 = fuel_s := by omega
            rw [hfuel_eq] at hrec₀
            have harr_s : tdnArrivalTime T (q₀.cons ⟨hearly.1⟩) (a : WithTop W) =
                ((a + du : W) : WithTop W) := by
              rw [tdnArrivalTime_cons, harr₀, extArcStep_coe, hT]
              simp only [withBarrier_of_le hearly.2, hzero u (a + du) hearly.1]
              change ((a + du + 0 : W) : WithTop W) = ((a + du : W) : WithTop W)
              rw [add_zero]
            refine ⟨q₀.cons ⟨hearly.1⟩, ?_, ?_, harr_s, ?_⟩
            · rw [hfuel_s, reconstructWalk_succ_of_ne T.graph _ t fuel_s hst
                (Function.update_self s (some u) st.parent) hearly.1, hrec₀]
              rfl
            · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
                List.nodup_append]
              refine ⟨(ArrowWalk.isPath_def _).mp hpath₀, List.nodup_singleton s, ?_⟩
              intro w hw s' hs' heq
              rw [List.mem_singleton] at hs'
              subst hs'; subst heq
              rcases hverts₀ w hw with hsu | hss
              · exact hus hsu.symm
              · exact hs_not hss
            · rw [isMinTimeTDNPath_iff]
              intro q'
              rw [harr_s]
              exact hopt_s q'
        · simp only [ite_eq_right hearly, Bool.false_eq_true, ↓reduceIte]
          have hstep_eq :
              (⟨insert u st.settled,
                fun v' =>
                  let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                    ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                    Classical.propDecidable _
                  if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                      ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
                  then ((du + f' u v' (a + du) : W) : WithTop W)
                  else st.cost v',
                fun v' =>
                  let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                    ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                    Classical.propDecidable _
                  if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                      ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
                  then some u
                  else st.parent v',
                false, st.steps + 1⟩ : DijkstraState V W) =
              ⟨insert u st.settled,
                fun v' =>
                  let _ : Decidable (T.graph.Adj u v' ∧
                    (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                    Classical.propDecidable _
                  if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
                  then (du : WithTop W) + T.travelTime u v' (a + du)
                  else st.cost v',
                fun v' =>
                  let _ : Decidable (T.graph.Adj u v' ∧
                    (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                    Classical.propDecidable _
                  if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
                  then some u
                  else st.parent v',
                false, st.steps + 1⟩ := by
            have hcond : ∀ v',
                (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') ↔
                (T.graph.Adj u v' ∧
                  (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') := by
              intro v'
              by_cases hb : a + du ≤ b' u v'
              · simp [hb, hT, WithTop.coe_add]
              · simp [hb, hT]
            congr 1
            · funext v'
              by_cases hc : G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
              · have hc' := (hcond v').mp hc
                rw [ite_eq_left hc, ite_eq_left hc', hT]
                dsimp only
                rw [withBarrier_of_le hc.2.1, WithTop.coe_add]
              · have hc' : ¬ (T.graph.Adj u v' ∧
                    (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                  fun h => hc ((hcond v').mpr h)
                rw [ite_eq_right hc, ite_eq_right hc']
            · funext v'
              by_cases hc : G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
              · have hc' := (hcond v').mp hc
                rw [ite_eq_left hc, ite_eq_left hc']
              · have hc' : ¬ (T.graph.Adj u v' ∧
                    (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                  fun h => hc ((hcond v').mpr h)
                rw [ite_eq_right hc, ite_eq_right hc']
          rw [hstep_eq]
          have hinv' := hinv.relax_step hconsExt hu_not hdu' hu_min
          refine ⟨⟨hinv', ?_, ?_⟩, ?_⟩
          · intro hs_ins
            rcases Finset.mem_insert.mp hs_ins with hsu | hss
            · exact hus hsu.symm
            · exact hs_not hss
          · intro w hw dw hdw hadj_ws
            have hcw_old : st.cost w = (dw : WithTop W) := by
              have hno : ¬ (G'.Adj u w ∧ a + du ≤ b' u w ∧
                  ((du + f' u w (a + du) : W) : WithTop W) < st.cost w) := by
                intro hupd
                have hle : st.cost w ≤ st.cost u := by
                  rcases Finset.mem_insert.mp hw with rfl | hws
                  · exact le_rfl
                  · exact hinv.settled_le_unsettled w hws u hu_not
                have hge : st.cost u ≤ ((du + f' u w (a + du) : W) : WithTop W) := by
                  rw [hdu', WithTop.coe_add]
                  exact withTop_coe_le_add du _
                exact not_lt.mpr (hle.trans hge) hupd.2.2
              rw [ite_eq_right hno] at hdw
              exact hdw
            rcases Finset.mem_insert.mp hw with rfl | hws
            · have hdw_eq : dw = du := WithTop.coe_injective (hcw_old.symm.trans hdu')
              subst hdw_eq
              exact fun hb => hearly ⟨hadj_ws, hb⟩
            · exact hno_early w hws dw hcw_old hadj_ws
          · intro _
            rw [Finset.card_insert_of_notMem hu_not]
            omega

private theorem alg2_iter_inv (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    [∀ u v x, Decidable (x ≤ b' u v)] (t s : V) (a : W) (hcons : IsConsistentFee G' f')
    (hzero : ∀ u x, G'.Adj u s → f' u s x = 0) (k : ℕ) :
    let st := (alg2Step G' f' b' s a)^[k] (initDijkstraState t)
    Alg2Inv G' f' b' t s a st ∧ (st.done = false → k ≤ st.settled.card) := by
  induction k with
  | zero =>
    refine ⟨?_, fun _ => Nat.zero_le _⟩
    simp only [Function.iterate_zero, id_eq, Alg2Inv, initDijkstraState_done,
      initDijkstraState_settled, Bool.false_eq_true, ↓reduceIte]
    exact ⟨TDNInv.init _ t a, Finset.notMem_empty s, fun _ hw => absurd hw (Finset.notMem_empty _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hcard⟩ := ih
    obtain ⟨hinv', hinc⟩ := alg2Step_preserves hcons hzero hinv
    refine ⟨hinv', fun hnf => ?_⟩
    have hprev_nf : ((alg2Step G' f' b' s a)^[k] (initDijkstraState t)).done = false := by
      by_contra hpt
      have hpt' : ((alg2Step G' f' b' s a)^[k] (initDijkstraState t)).done = true := by
        cases h : ((alg2Step G' f' b' s a)^[k] (initDijkstraState t)).done <;> simp_all
      have hfix := alg2Step_of_done G' f' b' s a hpt'
      rw [hfix, hpt'] at hnf
      simp at hnf
    have hle := hcard hprev_nf
    have hlt := hinc hnf
    omega

/-- General correctness of **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`) on any
consistent transpose network whose arcs into `s` have zero fee (`main.tex:311`). -/
theorem alg2_tdn_correct {G' : Digraph V} {f' : V → V → W → W} {b' : V → V → W}
    [∀ u v x, Decidable (x ≤ b' u v)] (t s : V) (a : W) (hcons : IsConsistentFee G' f')
    (hzero : ∀ u x, G'.Adj u s → f' u s x = 0) :
    (alg2 G' f' b' t s a).done = true ∧
      TDNDoneSpec ⟨G', withBarrier b' f'⟩ t s a (alg2 G' f' b' t s a) := by
  obtain ⟨hinv, hcard⟩ := alg2_iter_inv G' f' b' t s a hcons hzero (Fintype.card V + 1)
  change Alg2Inv G' f' b' t s a (alg2 G' f' b' t s a) at hinv
  change (alg2 G' f' b' t s a).done = false →
    Fintype.card V + 1 ≤ (alg2 G' f' b' t s a).settled.card at hcard
  have hdone : (alg2 G' f' b' t s a).done = true := by
    by_contra hnt
    have hnf : (alg2 G' f' b' t s a).done = false := by
      cases h : (alg2 G' f' b' t s a).done <;> simp_all
    have hle := hcard hnf
    have hle' : (alg2 G' f' b' t s a).settled.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  refine ⟨hdone, ?_⟩
  unfold Alg2Inv at hinv
  simpa only [hdone, ↓reduceIte] using hinv

end Algorithm2Proofs

section Algorithm2LN

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- **Theorem 10** (`thm:bi_correctness`, `main.tex:323-328`): Algorithm 2 (`alg:dijkstra_alg_bi`)
for computing a lowest-fee path in the zero-fee-at-source transformed LN `N.zeroSourceFees s`
(`main.tex:311`) is correct. -/
theorem alg2_ln_correct (N : LNNetwork V) (s t : V) (a : NNReal) :
    let N' := N.zeroSourceFees s
    let st := alg2 N'.graph.reverse (transposeFee N'.linearFee) (transposeBalance N'.balance) t s a
    st.done = true ∧
      ((st.cost s = ⊤ ∧
          ∀ p : ArrowWalk N'.graph.AdjHom s t, ¬ lnWalkFeasible N'.linearFee N'.balance p a) ∨
        (∃ d : NNReal, st.cost s = (d : WithTop NNReal) ∧
          ∃ q : ArrowWalk N'.graph.reverse.AdjHom t s,
            reconstructWalk N'.graph.reverse st.parent t (Fintype.card V) s = some q ∧
            let p := (walkReverseEquiv N'.graph s t).symm q
            p.IsPath ∧
            IsLowestFeeLNPath N'.graph N'.linearFee N'.balance s t a p ∧
            lnWalkFee N'.linearFee p a = d)) := by
  classical
  intro N'
  have hcons : IsConsistentFee N'.graph.reverse (transposeFee N'.linearFee) := by
    rw [isConsistentFee_iff]
    intro u v huv x y hxy
    rw [transposeFee_apply, transposeFee_apply]
    exact isConsistentFee_iff.mp N'.linearFee_isConsistent (N'.graph.reverse_adj.mp huv) hxy
  have hzero : ∀ u x, N'.graph.reverse.Adj u s → transposeFee N'.linearFee u s x = 0 := by
    intro u x _
    rw [transposeFee_apply]
    exact N.linearFee_zeroSourceFees_of_eq s u x
  obtain ⟨hdone, hspec⟩ := alg2_tdn_correct (b' := transposeBalance N'.balance) t s a hcons hzero
  have htrav : withBarrier (transposeBalance N'.balance) (transposeFee N'.linearFee) =
      transposeFee N'.barrierFee := by
    funext u v x
    rw [transposeFee_apply, N'.barrierFee_eq_withBarrier]
    by_cases h : x ≤ N'.balance v u
    · have h' : x ≤ transposeBalance N'.balance u v := by simpa using h
      rw [withBarrier_of_le h', withBarrier_of_le h, transposeFee_apply]
    · have h' : ¬ x ≤ transposeBalance N'.balance u v := by simpa using h
      rw [withBarrier_of_not_le h', withBarrier_of_not_le h]
  have hspec' : TDNDoneSpec N'.toTransposeTDN t s a
      (alg2 N'.graph.reverse (transposeFee N'.linearFee) (transposeBalance N'.balance) t s a) := by
    have heqT : (⟨N'.graph.reverse,
        withBarrier (transposeBalance N'.balance) (transposeFee N'.linearFee)⟩ :
        TimeDependentNetwork V NNReal) = N'.toTransposeTDN := by
      change (⟨N'.graph.reverse, _⟩ : TimeDependentNetwork V NNReal) =
        ⟨N'.graph.reverse, transposeFee N'.barrierFee⟩
      rw [htrav]
    exact heqT ▸ hspec
  exact ⟨hdone, ln_correct_of_tdnDoneSpec N' s t a hspec'⟩

end Algorithm2LN

/-! ## Concrete Counterexamples, Hub-and-Spoke Strict Improvement, and Non-Vacuity Witnesses -/

/-- **Non-consistent fee-map counterexample** (`fig:consistent_map_eg_a/b`, `main.tex:272-285`):
On the 4-vertex transpose graph `G^T` with vertices `t = 0, i = 1, j = 2, s = 3`, arcs
`(t, i), (i, j), (j, s), (t, j)`, initial amount `a = 100`, and fees
`f((t, i), 100) = 10`, `f((i, j), 110) = 10`, `f((j, s), 120) = 5`, `f((t, j), 100) = 10`,
`f((j, s), 110) = 20`:
1. the fee map is not consistent (`110 + 20 = 130 > 125 = 120 + 5`);
2. Algorithm 1 computes `cost s = 30` (via `t → j → s`);
3. the path `t → i → j → s` is feasible with strictly lower total fee `25 < 30`, so Algorithm 1
   fails to find a lowest-fee path. -/
theorem nonconsistent_counterexample :
    let G' : Digraph (Fin 4) :=
      ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 2)⟩
    let f' : Fin 4 → Fin 4 → ℕ → ℕ := fun u v x =>
      if u = 0 ∧ v = 1 then 10
      else if u = 1 ∧ v = 2 then 10
      else if u = 0 ∧ v = 2 then 10
      else if u = 2 ∧ v = 3 then (if x ≤ 110 then 20 else 5)
      else 0
    let b' : Fin 4 → Fin 4 → ℕ := fun _ _ => 1000
    let qBest : ArrowWalk G'.AdjHom 0 3 :=
      (((ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).cons
        ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    ¬ IsConsistentFee G' f' ∧
      (alg1 G' f' b' 0 3 100).cost 3 = (30 : WithTop ℕ) ∧
      forwardFeasible f' b' qBest 100 ∧
      forwardFee f' qBest 100 = 25 := by
  intro G' f' b' qBest
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcons
    have hle := (isConsistentFee_iff.mp hcons) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (a := 110) (a' := 120) (by omega)
    norm_num [f'] at hle
  · set step := alg1Step G' f' b' 3 100
    set s0 : DijkstraState (Fin 4) ℕ := initDijkstraState 0
    have hmin0 : extractMinVertex s0 = some 0 := by
      apply extractMinVertex_eq_some_of_unique (by simp [s0]) (by simp [s0])
      intro v _ hv0
      exact Or.inl (by simp [s0, Function.update_of_ne hv0])
    set s1 := step s0
    have hs1_eq : s1 = _ := alg1Step_of_some_ne G' f' b' 3 100 (st := s0) (u := 0) (du := 0)
      (initDijkstraState_done 0) hmin0 (by decide) (by simp [s0])
    have hs1_set : s1.settled = {0} := by rw [hs1_eq]; simp [s0]
    have hs1_done : s1.done = false := by rw [hs1_eq]
    have hs1_cost : ∀ v : Fin 4, s1.cost v =
        if v = 0 then (0 : WithTop ℕ)
        else if v = 1 then (10 : WithTop ℕ)
        else if v = 2 then (10 : WithTop ℕ)
        else ⊤ := by
      intro v
      rw [hs1_eq]
      fin_cases v <;> simp [s0, G', f', b']
    have hmin1 : extractMinVertex s1 = some 1 := by
      apply extractMinVertex_eq_some_of_unique (by simp [hs1_set]) (by simp [hs1_cost])
      intro v hv hv1
      fin_cases v
      · simp [hs1_set] at hv
      · exact absurd rfl hv1
      · exact Or.inr ⟨by simp [hs1_cost], by decide⟩
      · exact Or.inl (by simp [hs1_cost, show (10 : WithTop ℕ) < ⊤ from WithTop.coe_lt_top 10])
    set s2 := step s1
    have hs2_eq : s2 = _ := alg1Step_of_some_ne G' f' b' 3 100 (st := s1) (u := 1) (du := 10)
      hs1_done hmin1 (by decide) (by simp [hs1_cost])
    have hs2_set : s2.settled = {0, 1} := by
      rw [hs2_eq]; ext v
      simp only [hs1_set, Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    have hs2_done : s2.done = false := by rw [hs2_eq]
    have hs2_cost : ∀ v : Fin 4, s2.cost v =
        if v = 0 then (0 : WithTop ℕ)
        else if v = 1 then (10 : WithTop ℕ)
        else if v = 2 then (10 : WithTop ℕ)
        else ⊤ := by
      intro v
      rw [hs2_eq]
      fin_cases v
      · simp [hs1_cost, G']
      · simp [hs1_cost, G']
      · simp [hs1_cost, G', f', b', show (10 : WithTop ℕ) ≤ 20 by norm_num]
      · simp [hs1_cost, G']
    have hmin2 : extractMinVertex s2 = some 2 := by
      apply extractMinVertex_eq_some_of_unique (by simp [hs2_set]) (by simp [hs2_cost])
      intro v hv hv2
      fin_cases v
      · simp [hs2_set] at hv
      · simp [hs2_set] at hv
      · exact absurd rfl hv2
      · exact Or.inl (by simp [hs2_cost, show (10 : WithTop ℕ) < ⊤ from WithTop.coe_lt_top 10])
    set s3 := step s2
    have hs3_eq : s3 = _ := alg1Step_of_some_ne G' f' b' 3 100 (st := s2) (u := 2) (du := 10)
      hs2_done hmin2 (by decide) (by simp [hs2_cost])
    have hs3_set : s3.settled = {0, 1, 2} := by
      rw [hs3_eq]; ext v
      simp only [hs2_set, Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    have hs3_done : s3.done = false := by rw [hs3_eq]
    have hs3_cost : ∀ v : Fin 4, s3.cost v =
        if v = 0 then (0 : WithTop ℕ)
        else if v = 1 then (10 : WithTop ℕ)
        else if v = 2 then (10 : WithTop ℕ)
        else (30 : WithTop ℕ) := by
      intro v
      rw [hs3_eq]
      fin_cases v <;> simp [hs2_cost, G', f', b']
    have hmin3 : extractMinVertex s3 = some 3 := by
      apply extractMinVertex_eq_some_of_unique (by simp [hs3_set]) (by simp [hs3_cost])
      intro v hv hv3
      fin_cases v
      · simp [hs3_set] at hv
      · simp [hs3_set] at hv
      · simp [hs3_set] at hv
      · exact absurd rfl hv3
    set s4 := step s3
    have hs4_eq : s4 = _ := alg1Step_of_some_eq G' f' b' 3 100 hs3_done hmin3
    have hs4_done : s4.done = true := by rw [hs4_eq]
    have hs4_cost3 : s4.cost 3 = (30 : WithTop ℕ) := by
      rw [hs4_eq]; simpa using hs3_cost 3
    have hs5 : step s4 = s4 := alg1Step_of_done G' f' b' 3 100 hs4_done
    have hiter5 : step^[5] s0 = s4 := by
      calc step^[5] s0 = step (step (step (step (step s0)))) := rfl
        _ = step s4 := rfl
        _ = s4 := hs5
    have halg : alg1 G' f' b' 0 3 100 = step^[5] s0 := by
      rw [alg1_eq_iterate]; simp [step, s0]
    rw [halg, hiter5, hs4_cost3]
  · simp [qBest, f', b']
  · rw [forwardFee_eq_sub]
    simp [qBest, f']

/-- **Hub-and-spoke strict step-count improvement** (`fig:hub_spoke_ln`, `main.tex:299`):
On a 4-vertex hub-and-spoke transpose network (`t = 0`, hub `r = 1`, extra spoke `w = 2`,
source `s = 3`, with arcs `(t, r)`, `(r, w)`, `(r, s)` and zero-fee arcs into `s`), Algorithm 2
terminates in `2` extractions (`t`, `r`) whereas Algorithm 1 takes `4` extractions (`t`, `r`,
`w`, `s`), strictly reducing the number of explored vertices. -/
theorem hubSpoke_alg2_fewer_steps :
    let G' : Digraph (Fin 4) :=
      ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)⟩
    let f' : Fin 4 → Fin 4 → ℕ → ℕ := fun u v _ =>
      if u = 0 ∧ v = 1 then 1 else 0
    let b' : Fin 4 → Fin 4 → ℕ := fun _ _ => 100
    (alg2 G' f' b' 0 3 10).steps = 2 ∧
      (alg1 G' f' b' 0 3 10).steps = 4 ∧
      (alg2 G' f' b' 0 3 10).steps < (alg1 G' f' b' 0 3 10).steps := by
  intro G' f' b'
  set step1 := alg1Step G' f' b' 3 10
  set step2 := alg2Step G' f' b' 3 10
  set s0 : DijkstraState (Fin 4) ℕ := initDijkstraState 0
  have hmin0 : extractMinVertex s0 = some 0 := by
    apply extractMinVertex_eq_some_of_unique (by simp [s0]) (by simp [s0])
    intro v _ hv0
    exact Or.inl (by simp [s0, Function.update_of_ne hv0])
  have hstep0 : step2 s0 = step1 s0 :=
    alg2Step_eq_alg1Step_of_not_early G' f' b' 3 10 (u := 0) (du := 0) (initDijkstraState_done 0)
      hmin0 (by decide) (by simp [s0]) (by simp [G'])
  set s1 := step1 s0
  have hs1_eq : s1 = _ := alg1Step_of_some_ne G' f' b' 3 10 (st := s0) (u := 0) (du := 0)
    (initDijkstraState_done 0) hmin0 (by decide) (by simp [s0])
  have hs1_set : s1.settled = {0} := by rw [hs1_eq]; simp [s0]
  have hs1_done : s1.done = false := by rw [hs1_eq]
  have hs1_steps : s1.steps = 1 := by rw [hs1_eq]; simp [s0]
  have hs1_cost : ∀ v : Fin 4, s1.cost v =
      if v = 0 then (0 : WithTop ℕ) else if v = 1 then (1 : WithTop ℕ) else ⊤ := by
    intro v
    rw [hs1_eq]
    fin_cases v <;> simp [s0, G', f', b']
  have hmin1 : extractMinVertex s1 = some 1 := by
    apply extractMinVertex_eq_some_of_unique (by simp [hs1_set]) (by simp [hs1_cost])
    intro v hv hv1
    fin_cases v
    · simp [hs1_set] at hv
    · exact absurd rfl hv1
    · exact Or.inl (by simp [hs1_cost])
    · exact Or.inl (by simp [hs1_cost])
  have halg2 : (alg2 G' f' b' 0 3 10).steps = 2 := by
    set t2 := step2 s1
    have ht2_eq : t2 = _ := alg2Step_of_some_early G' f' b' 3 10 (st := s1) (u := 1) (du := 1)
      hs1_done hmin1 (by decide) (by simp [hs1_cost]) (by simp [G', b'])
    have ht2_done : t2.done = true := by rw [ht2_eq]
    have ht2_steps : t2.steps = 2 := by rw [ht2_eq]; simp [hs1_steps]
    have hfix : step2 t2 = t2 := alg2Step_of_done G' f' b' 3 10 ht2_done
    have hiter5 : step2^[5] s0 = t2 := by
      calc step2^[5] s0 = step2 (step2 (step2 (step2 (step2 s0)))) := rfl
        _ = step2 (step2 (step2 (step2 s1))) := by rw [hstep0]
        _ = step2 (step2 (step2 t2)) := rfl
        _ = t2 := by rw [hfix, hfix, hfix]
    have halg : alg2 G' f' b' 0 3 10 = step2^[5] s0 := by
      unfold alg2; simp [step2, s0]
    rw [halg, hiter5, ht2_steps]
  have halg1 : (alg1 G' f' b' 0 3 10).steps = 4 := by
    set s2 := step1 s1
    have hs2_eq : s2 = _ := alg1Step_of_some_ne G' f' b' 3 10 (st := s1) (u := 1) (du := 1)
      hs1_done hmin1 (by decide) (by simp [hs1_cost])
    have hs2_set : s2.settled = {0, 1} := by
      rw [hs2_eq]; ext v
      simp only [hs1_set, Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    have hs2_done : s2.done = false := by rw [hs2_eq]
    have hs2_steps : s2.steps = 2 := by rw [hs2_eq]; simp [hs1_steps]
    have hs2_cost : ∀ v : Fin 4, s2.cost v =
        if v = 0 then (0 : WithTop ℕ) else (1 : WithTop ℕ) := by
      intro v
      rw [hs2_eq]
      fin_cases v <;> simp [hs1_cost, G', f', b']
    have hmin2 : extractMinVertex s2 = some 2 := by
      apply extractMinVertex_eq_some_of_unique (by simp [hs2_set]) (by simp [hs2_cost])
      intro v hv hv2
      fin_cases v
      · simp [hs2_set] at hv
      · simp [hs2_set] at hv
      · exact absurd rfl hv2
      · exact Or.inr ⟨by simp [hs2_cost], by decide⟩
    set s3 := step1 s2
    have hs3_eq : s3 = _ := alg1Step_of_some_ne G' f' b' 3 10 (st := s2) (u := 2) (du := 1)
      hs2_done hmin2 (by decide) (by simp [hs2_cost])
    have hs3_set : s3.settled = {0, 1, 2} := by
      rw [hs3_eq]; ext v
      simp only [hs2_set, Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    have hs3_done : s3.done = false := by rw [hs3_eq]
    have hs3_steps : s3.steps = 3 := by rw [hs3_eq]; simp [hs2_steps]
    have hs3_cost3 : s3.cost 3 = (1 : WithTop ℕ) := by
      rw [hs3_eq]; simp [hs2_cost, G']
    have hmin3 : extractMinVertex s3 = some 3 := by
      apply extractMinVertex_eq_some_of_unique (by simp [hs3_set]) (by simp [hs3_cost3])
      intro v hv hv3
      fin_cases v
      · simp [hs3_set] at hv
      · simp [hs3_set] at hv
      · simp [hs3_set] at hv
      · exact absurd rfl hv3
    set s4 := step1 s3
    have hs4_eq : s4 = _ := alg1Step_of_some_eq G' f' b' 3 10 hs3_done hmin3
    have hs4_done : s4.done = true := by rw [hs4_eq]
    have hs4_steps : s4.steps = 4 := by rw [hs4_eq]; simp [hs3_steps]
    have hfix : step1 s4 = s4 := alg1Step_of_done G' f' b' 3 10 hs4_done
    have hiter5 : step1^[5] s0 = s4 := by
      calc step1^[5] s0 = step1 (step1 (step1 (step1 (step1 s0)))) := rfl
        _ = step1 s4 := rfl
        _ = s4 := hfix
    have halg : alg1 G' f' b' 0 3 10 = step1^[5] s0 := by
      rw [alg1_eq_iterate]; simp [step1, s0]
    rw [halg, hiter5, hs4_steps]
  exact ⟨halg2, halg1, by omega⟩

/-- **Formalization Note witness (Algorithm 1 line 182 / Algorithm 2 line 347 pseudocode typo)**:
Evaluating the relaxation step with the literal line-182 formula `c(v) + f_{br}((v, v'), a)`
(passing `a` instead of `c(v) + a`) on the Figure 3 (`main.tex:155`) path `s → i → t` with
`a = 10`, `f_b = 2`, `f_r(i, t) = 0.1`, `f_r(s, i) = 0.2` computes fee `7`, disagreeing with the
true LN path fee `7.6`. -/
theorem alg1_literal_line9_counterexample :
    let G : Digraph (Fin 3) := ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    let N : LNNetwork (Fin 3) :=
      { graph := G
        balance := fun _ _ => 100
        baseFee := fun _ _ => 2
        feeRate := fun u v => if u = 0 ∧ v = 1 then (2 / 10 : NNReal) else (1 / 10 : NNReal) }
    let p : ArrowWalk N.graph.AdjHom 0 2 :=
      ((ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr ⟨rfl, rfl⟩⟩
    let c_i : NNReal := N.linearFee 1 2 10
    let literalLine9Fee : NNReal := c_i + N.linearFee 0 1 10
    (literalLine9Fee : ℝ) = 7 ∧
      ((lnWalkFee (W := NNReal) N.linearFee p 10 : NNReal) : ℝ) = (38 / 5 : ℝ) ∧
      literalLine9Fee ≠ lnWalkFee (W := NNReal) N.linearFee p 10 := by
  intro G N p c_i literalLine9Fee
  have hlit : (literalLine9Fee : ℝ) = 7 := by
    simp only [literalLine9Fee, c_i, NNReal.coe_add, LNNetwork.coe_linearFee, N]
    norm_num
  have hreq : ((lnRequiredAmount (W := NNReal) N.linearFee p 10 : NNReal) : ℝ) = (88 / 5 : ℝ) := by
    simp only [p, lnRequiredAmount_cons, lnRequiredAmount_nil, NNReal.coe_add,
      LNNetwork.coe_linearFee, N]
    norm_num
  have htrue : ((lnWalkFee (W := NNReal) N.linearFee p 10 : NNReal) : ℝ) = (38 / 5 : ℝ) := by
    have hge : (10 : NNReal) ≤ lnRequiredAmount (W := NNReal) N.linearFee p 10 :=
      le_lnRequiredAmount N.linearFee p 10
    rw [lnWalkFee_eq_sub, NNReal.coe_sub hge, hreq]
    norm_num
  refine ⟨hlit, htrue, fun heq => ?_⟩
  have := congrArg (fun x : NNReal => (x : ℝ)) heq
  linarith

/-- **Formalization Note witness (Algorithm 2 zero-fee-at-source prerequisite, `main.tex:311`)**:
Without applying the Section 6 zero-fee-at-source transformation (`N.zeroSourceFees s`),
Algorithm 2 sets `c(s) = c(t) = 0` on a single-arc LN `s → t` with base fee `5`, disagreeing with
the untransformed optimal fee `5`. -/
theorem alg2_requires_zeroSourceFees_counterexample :
    let G : Digraph (Fin 2) := ⟨fun u v => u = 0 ∧ v = 1⟩
    let N : LNNetwork (Fin 2) :=
      { graph := G
        balance := fun _ _ => 100
        baseFee := fun _ _ => 5
        feeRate := fun _ _ => 0 }
    let p : ArrowWalk N.graph.AdjHom 0 1 := (ArrowWalk.nil 0).cons ⟨⟨rfl, rfl⟩⟩
    (alg2 N.graph.reverse (transposeFee N.linearFee) (transposeBalance N.balance) 1 0 10).cost 0 =
        (0 : WithTop NNReal) ∧
      lnWalkFee (W := NNReal) N.linearFee p 10 = (5 : NNReal) := by
  intro G N p
  refine ⟨?_, ?_⟩
  · set step :=
      alg2Step N.graph.reverse (transposeFee N.linearFee) (transposeBalance N.balance) 0 10
    set s0 : DijkstraState (Fin 2) NNReal := initDijkstraState 1
    have hmin0 : extractMinVertex s0 = some 1 := by
      apply extractMinVertex_eq_some_of_unique (by simp [s0]) (by simp [s0])
      intro v _ hv1
      exact Or.inl (by simp [s0, Function.update_of_ne hv1])
    set s1 := step s0
    have hs1_eq : s1 = _ := alg2Step_of_some_early N.graph.reverse (transposeFee N.linearFee)
      (transposeBalance N.balance) 0 10 (st := s0) (u := 1) (du := 0)
      (initDijkstraState_done 1) hmin0 (by decide) (by simp [s0])
      ⟨by simp [N, G, Digraph.reverse_adj], by simp [N]; norm_num⟩
    have hs1_done : s1.done = true := by rw [hs1_eq]
    have hs1_cost0 : s1.cost 0 = (0 : WithTop NNReal) := by
      rw [hs1_eq]; simp
    have hfix : step s1 = s1 := alg2Step_of_done _ _ _ 0 10 hs1_done
    have hiter3 : step^[3] s0 = s1 := by
      calc step^[3] s0 = step (step (step s0)) := rfl
        _ = step (step s1) := rfl
        _ = s1 := by rw [hfix, hfix]
    have halg : alg2 N.graph.reverse (transposeFee N.linearFee) (transposeBalance N.balance)
        1 0 10 = step^[3] s0 := by
      unfold alg2; simp [step, s0]
    rw [halg, hiter3, hs1_cost0]
  · apply NNReal.coe_injective
    have hge : (10 : NNReal) ≤ lnRequiredAmount (W := NNReal) N.linearFee p 10 :=
      le_lnRequiredAmount N.linearFee p 10
    rw [lnWalkFee_eq_sub, NNReal.coe_sub hge]
    simp only [p, lnRequiredAmount_cons, lnRequiredAmount_nil, NNReal.coe_add,
      LNNetwork.coe_linearFee, N]
    norm_num

/-- **Joint non-vacuity witness** on the non-degenerate 4-vertex Figure 3 LN (`main.tex:155`):
demonstrates that `alg1_ln_correct` and `alg2_ln_correct` are jointly inhabited on an LN with
multiple competing feasible paths, distinct positive base fees, nonzero real fee rates, and finite
balances, yielding a finite optimal fee and a reconstructed simple path. -/
theorem ln_path_planning_nonvacuity :
    ∃ (N : LNNetwork (Fin 4)) (s t : Fin 4) (a : NNReal),
      s ≠ t ∧ 0 < a ∧
        (∃ p : ArrowWalk N.graph.AdjHom s t, p.IsPath ∧
          IsLowestFeeLNPath N.graph N.linearFee N.balance s t a p ∧
          (alg1 N.graph.reverse (transposeFee N.linearFee)
            (transposeBalance N.balance) t s a).cost s =
              ((lnWalkFee (W := NNReal) N.linearFee p a : NNReal) : WithTop NNReal)) ∧
        (∃ p' : ArrowWalk (N.zeroSourceFees s).graph.AdjHom s t, p'.IsPath ∧
          IsLowestFeeLNPath (N.zeroSourceFees s).graph (N.zeroSourceFees s).linearFee
            (N.zeroSourceFees s).balance s t a p' ∧
          (alg2 (N.zeroSourceFees s).graph.reverse
            (transposeFee (N.zeroSourceFees s).linearFee)
            (transposeBalance (N.zeroSourceFees s).balance) t s a).cost s =
              ((lnWalkFee (W := NNReal) (N.zeroSourceFees s).linearFee p' a : NNReal) :
                WithTop NNReal)) := by
  let G : Digraph (Fin 4) :=
    ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
  let N : LNNetwork (Fin 4) :=
    { graph := G
      balance := fun _ _ => 100
      baseFee := fun u v => if u = 2 ∧ v = 3 then 15 else 2
      feeRate := fun u v =>
        if u = 0 ∧ v = 1 then (2 / 10 : NNReal)
        else if u = 2 ∧ v = 3 then (5 / 10 : NNReal)
        else (1 / 10 : NNReal) }
  let p₁ : ArrowWalk N.graph.AdjHom 0 3 :=
    ((ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hp₁_feas : lnWalkFeasible N.linearFee N.balance p₁ (10 : NNReal) := by
    simp only [p₁, lnWalkFeasible_cons, lnWalkFeasible_nil, and_true, N]
    refine ⟨by norm_num, ?_⟩
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, LNNetwork.coe_linearFee, NNReal.coe_ofNat]
    norm_num
  have hp₁_feas' : lnWalkFeasible (N.zeroSourceFees 0).linearFee
      (N.zeroSourceFees 0).balance p₁ (10 : NNReal) := by
    simp only [p₁, lnWalkFeasible_cons, lnWalkFeasible_nil, and_true,
      LNNetwork.zeroSourceFees_balance,
      N.linearFee_zeroSourceFees_of_ne (by decide : (1 : Fin 4) ≠ 0), N]
    refine ⟨by norm_num, ?_⟩
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, LNNetwork.coe_linearFee, NNReal.coe_ofNat]
    norm_num
  refine ⟨N, 0, 3, 10, by decide, by norm_num, ?_, ?_⟩
  · obtain ⟨_, hspec⟩ := alg1_ln_correct N 0 3 10
    rcases hspec with ⟨_, hnone⟩ | ⟨d, hcs, q, _, hpath, hlow, hfee⟩
    · exact absurd hp₁_feas (hnone p₁)
    · exact ⟨(walkReverseEquiv N.graph 0 3).symm q, hpath, hlow, by rw [hcs, hfee]⟩
  · obtain ⟨_, hspec⟩ := alg2_ln_correct N 0 3 10
    rcases hspec with ⟨_, hnone⟩ | ⟨d, hcs, q, _, hpath, hlow, hfee⟩
    · exact absurd hp₁_feas' (hnone p₁)
    · exact ⟨(walkReverseEquiv (N.zeroSourceFees 0).graph 0 3).symm q, hpath, hlow,
        by rw [hcs, hfee]⟩

attribute [nolint defsWithUnderscore] alg2Step alg2

end Papers.arxiv_2501_11419
