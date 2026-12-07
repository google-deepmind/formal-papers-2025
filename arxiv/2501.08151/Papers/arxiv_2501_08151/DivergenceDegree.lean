module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.SubgraphDegree

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_08151.SpanningTreeBounds

/-!
# Convergence Criterion for Feynman Diagrams with Positive Subgraph Degrees

Formalization of the Hepp-sector convergence criterion (`prop:divergence_degree`, Section 2.2,
L1698–1701) of Yvain Bruned and Yingtong Hou, *Renormalising Feynman diagrams with multi-indices*
(`arXiv:2501.08151v3`), under standard Lean axioms.

## Main declarations

- `integrableOn_concretePiF`, `exists_bound_concretePiF`: integrability of the Feynman diagram
  integrand on `\Lambda^{|\mathcal{V}|}` and uniform boundedness of `concretePiF Λ K G` over all
  measurable kernels satisfying `|K(x - y)| \le C ‖x - y‖^\ell` whenever `HasPosSubgraphDeg d ℓ G`
  holds (`prop:divergence_degree`, L1698–1701).
- `integrableOn_out_piF`, `exists_bound_piF`, `piF_bounded_of_hasPosSubgraphDeg`: lifted
  integrability and uniform boundedness of `\Pi_{\mathbf{F}}(\Gamma)` on isomorphism classes
  `FeynmanDiagram` (`prop:divergence_degree`, L1698–1701).

## Source correspondence

- Convergence criterion for Feynman amplitudes (`multi_indices_QFT.tex`, `prop:divergence_degree`,
  L1698–1701)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators ENNReal
open MeasureTheory

public section

/-! ### Integrability and Uniform Boundedness (`prop:divergence_degree`) -/

private theorem volume_diag_zero {d : ℕ} (hd : 0 < d) (G : ConcreteDiagram) :
    (volume : Measure (Fin G.nv → EuclideanSpace ℝ (Fin d)))
      (⋃ e : Fin G.ne, {x | x (edgeEnd₁ G e) = x (edgeEnd₂ G e)}) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  refine measure_iUnion_null fun e ↦ ?_
  let u := edgeEnd₁ G e
  let v := edgeEnd₂ G e
  have huv : u ≠ v := edgeEnd₁_ne_edgeEnd₂ G e
  let U : Finset (Fin G.nv) := Finset.univ
  let eqvU : Fin G.nv ≃ U :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eU : (Fin G.nv → E) ≃ᵐ (U → E) := MeasurableEquiv.piCongrLeft (fun _ ↦ E) eqvU
  have heU_mp : MeasurePreserving eU volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ E) eqvU
  obtain ⟨sU, hsU_mp, hsU1, hsU2⟩ := exists_piSplit (d := d) U u (Finset.mem_univ u)
  let ψ := eU.trans sU
  have hψ_mp : MeasurePreserving ψ volume volume := heU_mp.trans hsU_mp
  let vSub : U.erase u := ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩⟩
  let S : Set (E × ((U.erase u) → E)) := {p | p.1 = p.2 vSub}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun measurable_fst (by fun_prop)
  have hpre : {x : Fin G.nv → E | x u = x v} = ψ ⁻¹' S := by
    ext x
    change x u = x v ↔ (sU (eU x)).1 = (sU (eU x)).2 vSub
    rw [hsU1, hsU2]
    change x u = x v ↔ (eU x) (eqvU u) = (eU x) (eqvU v)
    simp [eU, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hpre, hψ_mp.measure_preimage hS_meas.nullMeasurableSet]
  change (volume.prod volume) S = 0
  rw [Measure.prod_apply_symm hS_meas]
  have hzero : ∀ x' : (U.erase u) → E, (volume : Measure E) ((fun z ↦ (z, x')) ⁻¹' S) = 0 :=
    fun x' ↦ by
      have hsing : (fun z : E ↦ (z, x')) ⁻¹' S = {x' vSub} := by ext z; simp [S]
      rw [hsing, measure_singleton]
  simp [hzero]

private theorem lintegral_concreteIntegrand_le {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {C : ℝ} (hC : 0 ≤ C)
    (G : ConcreteDiagram) (hdeg : HasPosSubgraphDeg d ℓ G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : EuclideanSpace ℝ (Fin d) → ℝ), Measurable K →
      (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ) →
      ∫⁻ x in Set.pi Set.univ (fun _ : Fin G.nv ↦ Λ), ‖concreteIntegrand K G x‖ₑ ∂volume ≤
        ENNReal.ofReal B := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let Dom : Set (Fin G.nv → E) := Set.pi Set.univ fun _ ↦ Λ
  let Diag : Set (Fin G.nv → E) := ⋃ e : Fin G.ne, {x | x (edgeEnd₁ G e) = x (edgeEnd₂ G e)}
  have hDiag_null : (volume : Measure (Fin G.nv → E)) Diag = 0 := volume_diag_zero hd G
  have hΛ_fin : (volume : Measure E) Λ < ⊤ := hΛ_bdd.measure_lt_top
  obtain ⟨R₀, hR₀⟩ := hΛ_bdd.subset_closedBall (0 : E)
  let R : ℝ := max (2 * R₀) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hdiff_le : ∀ a ∈ Λ, ∀ b ∈ Λ, ‖a - b‖ ≤ R := fun a ha b hb ↦ by
    have h1 : ‖a‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ ha)
    have h2 : ‖b‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hb)
    calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ 2 * R₀ := by linarith
      _ ≤ R := le_max_left _ _
  have hpt : ∀ (K : E → ℝ),
      (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ) →
      ∀ x ∈ Dom \ Diag,
        ‖concreteIntegrand K G x‖ₑ ≤
          ENNReal.ofReal (C ^ G.ne) *
            ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ := by
    intro K hKb x ⟨hxDom, hxDiag⟩
    have hxΛ : ∀ v : Fin G.nv, x v ∈ Λ := fun v ↦ hxDom v (Set.mem_univ v)
    have hne : ∀ e : Fin G.ne, x (edgeEnd₁ G e) ≠ x (edgeEnd₂ G e) := fun e h ↦
      hxDiag (Set.mem_iUnion.mpr ⟨e, h⟩)
    rw [concreteIntegrand_def, ← ofReal_norm, Real.norm_eq_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
    calc ∏ e : Fin G.ne, ENNReal.ofReal |edgeWeight K G x e|
        ≤ ∏ e : Fin G.ne, (ENNReal.ofReal C * ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ) := by
          gcongr with e
          rw [edgeWeight_def]
          have hpos : 0 < ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (hne e))
          calc ENNReal.ofReal |K (x (edgeEnd₁ G e) - x (edgeEnd₂ G e))|
              ≤ ENNReal.ofReal (C * ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ ^ ℓ) :=
                ENNReal.ofReal_le_ofReal (hKb _ (hxΛ _) _ (hxΛ _) (hne e))
            _ = ENNReal.ofReal C * ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ := by
                rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
      _ = ENNReal.ofReal (C ^ G.ne) *
            ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow hC]
  by_cases hℓ : 0 ≤ ℓ
  · refine ⟨(C * R ^ ℓ) ^ G.ne * ((volume : Measure E).real Λ) ^ G.nv,
      mul_nonneg (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hR_nn ℓ)) _)
        (pow_nonneg ENNReal.toReal_nonneg _), fun K _ hKb ↦ ?_⟩
    have hae : ∀ᵐ x ∂((volume : Measure (Fin G.nv → E)).restrict Dom),
        ‖concreteIntegrand K G x‖ₑ ≤ ENNReal.ofReal ((C * R ^ ℓ) ^ G.ne) := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ hΛ_meas),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hDiag_null)] with x hxDom hxDiag
      calc ‖concreteIntegrand K G x‖ₑ
          ≤ ENNReal.ofReal (C ^ G.ne) *
              ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ :=
            hpt K hKb x ⟨hxDom, hxDiag⟩
        _ ≤ ENNReal.ofReal (C ^ G.ne) * ∏ _ : Fin G.ne, ENNReal.ofReal (R ^ ℓ) := by
            gcongr with e
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hℓ]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
              (hdiff_le _ (hxDom _ (Set.mem_univ _)) _ (hxDom _ (Set.mem_univ _))) hℓ)
        _ = ENNReal.ofReal ((C * R ^ ℓ) ^ G.ne) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (Real.rpow_nonneg hR_nn ℓ),
              ← ENNReal.ofReal_mul (pow_nonneg hC _), ← mul_pow]
    have hvolDom : (volume : Measure (Fin G.nv → E)) Dom =
        ENNReal.ofReal (((volume : Measure E).real Λ) ^ G.nv) := by
      change (Measure.pi fun _ : Fin G.nv ↦ (volume : Measure E)) (Set.pi Set.univ fun _ ↦ Λ) = _
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Measure.real,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΛ_fin.ne]
    calc ∫⁻ x in Dom, ‖concreteIntegrand K G x‖ₑ ∂volume
        ≤ ∫⁻ _ in Dom, ENNReal.ofReal ((C * R ^ ℓ) ^ G.ne) ∂volume := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((C * R ^ ℓ) ^ G.ne) * volume Dom := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal ((C * R ^ ℓ) ^ G.ne * ((volume : Measure E).real Λ) ^ G.nv) := by
          rw [hvolDom,
            ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hR_nn ℓ)) _)]
  · have hℓ_neg : ℓ < 0 := lt_of_not_ge hℓ
    let m : ℕ := G.nv - 1
    let cd : ℝ := (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1)
    have hcd_nn : 0 ≤ cd := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
    let D : Equiv.Perm (Fin G.ne) → Fin m → Finset (Fin G.ne) :=
      fun σ r ↦ kruskalClosure G σ (r.1 + 1) \ kruskalClosure G σ r.1
    let a : Equiv.Perm (Fin G.ne) → Fin m → ℝ := fun σ r ↦ ℓ * ((D σ r).card : ℝ)
    have hD_sum : ∀ (σ : Equiv.Perm (Fin G.ne)) (k : ℕ), k ≤ m →
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), (D σ j).card) =
          (kruskalClosure G σ k).card := by
      intro σ k
      induction k with
      | zero => intro _; simp [kruskalClosure_zero]
      | succ k ih =>
        intro hk
        have hflt : Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < k) := by simp
        rw [hflt, Finset.sum_insert hnot, ih (by omega)]
        exact Finset.card_sdiff_add_card_eq_card (kruskalClosure_mono G σ (Nat.le_succ k))
    have ha_pos : ∀ (σ : Equiv.Perm (Fin G.ne)) (r : Fin m),
        0 < (∑ j ∈ Finset.univ.filter (· ≤ r), a σ j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ) := by
      intro σ r
      have hflt : Finset.univ.filter (· ≤ r) =
          Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1 + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      have hsum : (∑ j ∈ Finset.univ.filter (· ≤ r), a σ j) =
          ℓ * ((kruskalClosure G σ (r.1 + 1)).card : ℝ) := by
        rw [hflt]; dsimp only [a]; rw [← Finset.mul_sum]
        congr 1; exact_mod_cast hD_sum σ (r.1 + 1) (Nat.succ_le_of_lt r.2)
      rw [hsum]
      exact kruskalClosure_deg_pos hdeg σ r
    let secBound : Equiv.Perm (Fin G.ne) → ℝ := fun σ ↦
      R ^ ((∑ r : Fin m, a σ r) + (d : ℝ) * (m : ℝ)) *
        ∏ r : Fin m, (cd /
          ((∑ j ∈ Finset.univ.filter (· ≤ r), a σ j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ)))
    have hsec_nn : ∀ σ, 0 ≤ secBound σ := fun σ ↦
      mul_nonneg (Real.rpow_nonneg hR_nn _)
        (Finset.prod_nonneg fun r _ ↦ div_nonneg hcd_nn (ha_pos σ r).le)
    let B : ℝ :=
      C ^ G.ne * (volume : Measure E).real Λ * ∑ σ : Equiv.Perm (Fin G.ne), secBound σ
    refine ⟨B, mul_nonneg (mul_nonneg (pow_nonneg hC _) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun σ _ ↦ hsec_nn σ), fun K _ hKb ↦ ?_⟩
    let Sec : Equiv.Perm (Fin G.ne) → Set (Fin G.nv → E) := fun σ ↦
      {x ∈ Dom \ Diag | Monotone fun k : Fin G.ne ↦
        ‖x (edgeEnd₁ G (σ k)) - x (edgeEnd₂ G (σ k))‖}
    have hDiag_meas : MeasurableSet Diag := MeasurableSet.iUnion fun e ↦
      (isClosed_eq (continuous_apply (edgeEnd₁ G e))
        (continuous_apply (edgeEnd₂ G e))).measurableSet
    have hSec_meas : ∀ σ : Equiv.Perm (Fin G.ne), MeasurableSet (Sec σ) := fun σ ↦ by
      have hmono_cl : IsClosed {x : Fin G.nv → E |
          Monotone fun k : Fin G.ne ↦ ‖x (edgeEnd₁ G (σ k)) - x (edgeEnd₂ G (σ k))‖} := by
        have hrew : {x : Fin G.nv → E |
            Monotone fun k : Fin G.ne ↦ ‖x (edgeEnd₁ G (σ k)) - x (edgeEnd₂ G (σ k))‖} =
            ⋂ k₁ : Fin G.ne, ⋂ k₂ : Fin G.ne, ⋂ (_ : k₁ ≤ k₂),
              {x : Fin G.nv → E |
                ‖x (edgeEnd₁ G (σ k₁)) - x (edgeEnd₂ G (σ k₁))‖ ≤
                  ‖x (edgeEnd₁ G (σ k₂)) - x (edgeEnd₂ G (σ k₂))‖} := by
          ext x; simp [Monotone]
        rw [hrew]
        exact isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ isClosed_iInter fun _ ↦
          isClosed_le (by fun_prop) (by fun_prop)
      exact ((MeasurableSet.univ_pi fun _ ↦ hΛ_meas).diff hDiag_meas).inter hmono_cl.measurableSet
    have hcov : Dom \ Diag ⊆ ⋃ σ : Equiv.Perm (Fin G.ne), Sec σ := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨Tuple.sort (fun e : Fin G.ne ↦
        ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖), hx, ?_⟩
      exact Tuple.monotone_sort (fun e : Fin G.ne ↦ ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖)
    have hsec_le : ∀ σ : Equiv.Perm (Fin G.ne),
        ∫⁻ x in Sec σ, ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume ≤
          ENNReal.ofReal ((volume : Measure E).real Λ * secBound σ) := by
      intro σ
      have hdom : ∀ x ∈ Sec σ,
          ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ≤
          ∏ r : Fin m, ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
            x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ₑ ^ (a σ r) := by
        intro x ⟨⟨_, hxDiag⟩, hmono⟩
        have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (D σ) := by
          intro r₁ _ r₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro e he₁ he₂
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact (Finset.mem_sdiff.mp he₂).2
              (kruskalClosure_mono G σ (Nat.succ_le_of_lt hlt) (Finset.mem_sdiff.mp he₁).1)
          · exact (Finset.mem_sdiff.mp he₁).2
              (kruskalClosure_mono G σ (Nat.succ_le_of_lt hlt) (Finset.mem_sdiff.mp he₂).1)
        have hbi : Finset.univ.biUnion (D σ) = (Finset.univ : Finset (Fin G.ne)) := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          have hmem_last : e ∈ kruskalClosure G σ m := by
            rw [kruskalClosure_last]; exact Finset.mem_univ e
          let S_e := Finset.univ.filter fun k : Fin (m + 1) ↦ e ∈ kruskalClosure G σ k.1
          have hne_e : S_e.Nonempty :=
            ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_last⟩⟩
          let k₀ := S_e.min' hne_e
          have hk₀_mem : e ∈ kruskalClosure G σ k₀.1 :=
            (Finset.mem_filter.mp (Finset.min'_mem S_e hne_e)).2
          have hk₀_pos : 0 < k₀.1 := by
            by_contra h0; push Not at h0
            have hk0 : k₀.1 = 0 := by omega
            rw [hk0, kruskalClosure_zero] at hk₀_mem
            exact Finset.notMem_empty e hk₀_mem
          refine ⟨⟨k₀.1 - 1, by omega⟩, Finset.mem_sdiff.mpr ⟨?_, fun hprev ↦ ?_⟩⟩
          · have : k₀.1 - 1 + 1 = k₀.1 := by omega
            rwa [this]
          · have hle := Finset.min'_le S_e ⟨k₀.1 - 1, by omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩)
            exact absurd hle (by simp [Fin.le_def]; omega)
        rw [← hbi, Finset.prod_biUnion hdisj]
        refine Finset.prod_le_prod fun r _ ↦ ?_
        have hterm : ∀ e ∈ D σ r,
            ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ≤
            ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
              x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ₑ ^ ℓ := by
          intro e he
          have hnot : ¬ ReachIn G (kruskalTree G σ r.1) (edgeEnd₁ G e) (edgeEnd₂ G e) :=
            fun hr ↦ (Finset.mem_sdiff.mp he).2 (mem_kruskalClosure.mpr hr)
          have hle_idx : kruskalIdx G σ r ≤ σ.symm e :=
            (kruskalIdx_spec G σ r).2.2 (σ.symm e) (by simpa using hnot)
          have hle_norm : ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
              x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ ≤
              ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ := by
            simpa using hmono hle_idx
          have hpos_r : 0 < ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
              x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
              hxDiag (Set.mem_iUnion.mpr ⟨σ (kruskalIdx G σ r), heq⟩))
          have hpos_e : 0 < ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ :=
            lt_of_lt_of_le hpos_r hle_norm
          rw [← ofReal_norm, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_pos hpos_e, ENNReal.ofReal_rpow_of_pos hpos_r]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos_r hle_norm hℓ_neg.le)
        calc ∏ e ∈ D σ r, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ
            ≤ ∏ _ ∈ D σ r, ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
                x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ₑ ^ ℓ :=
              Finset.prod_le_prod hterm
          _ = ‖x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
                x (edgeEnd₂ G (σ (kruskalIdx G σ r)))‖ₑ ^ (a σ r) := by
              rw [Finset.prod_const, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      let v₀ : Fin G.nv := ⟨0, by have := G.two_le_nv; omega⟩
      let V : Finset (Fin G.nv) := Finset.univ
      let T := kruskalTree G σ m
      have hTcard : T.card + 1 = V.card := by
        rw [(kruskalTree_props G σ m le_rfl).2, Finset.card_univ, Fintype.card_fin]
        have := G.two_le_nv; omega
      obtain ⟨Φ, hΦ_mp, hΦ_eq⟩ := exists_tree_change_of_vars (d := d) G G.nv V T v₀
        (by simp [V]) (Finset.mem_univ v₀) (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun u _ v _ ↦ kruskalTree_reach_all G σ u v) hTcard
      let eqvV : Fin G.nv ≃ V :=
        { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eV : (Fin G.nv → E) ≃ᵐ (V → E) := MeasurableEquiv.piCongrLeft (fun _ ↦ E) eqvV
      have heV_mp : MeasurePreserving eV volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ ↦ E) eqvV
      have hTimg : T = Finset.univ.image (fun r : Fin m ↦ σ (kruskalIdx G σ r)) :=
        kruskalTree_eq_image G σ
      have hinj : Function.Injective (fun r : Fin m ↦ σ (kruskalIdx G σ r)) :=
        σ.injective.comp (kruskalIdx_strictMono G σ).injective
      let toT : Fin m → T := fun r ↦ ⟨σ (kruskalIdx G σ r), by
        rw [hTimg]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      have htoT_bij : Function.Bijective toT := by
        refine ⟨fun r₁ r₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ ?_⟩
        rw [hTimg] at he
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨r, rfl⟩
      let eqvT : T ≃ Fin m := (Equiv.ofBijective toT htoT_bij).symm
      let eT : (T → E) ≃ᵐ (Fin m → E) := MeasurableEquiv.piCongrLeft (fun _ ↦ E) eqvT
      have heT_mp : MeasurePreserving eT volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ ↦ E) eqvT
      let Ψ : (Fin G.nv → E) ≃ᵐ E × (Fin m → E) :=
        (eV.trans Φ).trans ((MeasurableEquiv.refl E).prodCongr eT)
      have hΨ_mp : MeasurePreserving Ψ volume volume :=
        (heV_mp.trans hΦ_mp).trans ((MeasurePreserving.id _).prod heT_mp)
      have hΨ1 : ∀ x : Fin G.nv → E, (Ψ x).1 = x v₀ := fun x ↦ by
        change (Φ (eV x)).1 = x v₀
        rw [(hΦ_eq (eV x)).1]
        change (eV x) (eqvV v₀) = x v₀
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ E) eqvV x v₀
      have hΨ2 : ∀ (x : Fin G.nv → E) (r : Fin m),
          (Ψ x).2 r = x (edgeEnd₁ G (σ (kruskalIdx G σ r))) -
            x (edgeEnd₂ G (σ (kruskalIdx G σ r))) := fun x r ↦ by
        have heqv : eqvT (toT r) = r := Equiv.symm_apply_apply (Equiv.ofBijective toT htoT_bij) r
        have hstep : eT (Φ (eV x)).2 (eqvT (toT r)) = (Φ (eV x)).2 (toT r) :=
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ E) eqvT (Φ (eV x)).2 (toT r)
        rw [heqv] at hstep
        change eT (Φ (eV x)).2 r = _
        rw [hstep, (hΦ_eq (eV x)).2]
        change (eV x) (eqvV (edgeEnd₁ G (σ (kruskalIdx G σ r)))) -
          (eV x) (eqvV (edgeEnd₂ G (σ (kruskalIdx G σ r)))) = _
        simp [eV, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have hsub : Sec σ ⊆ Ψ ⁻¹' (Λ ×ˢ normCone d m R) := by
        intro x ⟨⟨hxDom, _⟩, hmono⟩
        refine Set.mem_prod.mpr ⟨by rw [hΨ1]; exact hxDom v₀ (Set.mem_univ v₀),
          mem_normCone.mpr ⟨fun r ↦ ?_, fun r₁ r₂ hle ↦ ?_⟩⟩
        · rw [hΨ2]; exact hdiff_le _ (hxDom _ (Set.mem_univ _)) _ (hxDom _ (Set.mem_univ _))
        · rw [hΨ2, hΨ2]; exact hmono ((kruskalIdx_strictMono G σ).monotone hle)
      let g : E × (Fin m → E) → ℝ≥0∞ := fun p ↦ ∏ r : Fin m, ‖p.2 r‖ₑ ^ (a σ r)
      have hg_meas : Measurable g :=
        Finset.measurable_prod Finset.univ fun r _ ↦
          (measurable_ennreal_rpow (a σ r)).comp
            ((measurable_pi_apply r).comp measurable_snd).eNorm
      have hpre_eq : ∫⁻ x in Ψ ⁻¹' (Λ ×ˢ normCone d m R), g (Ψ x) ∂volume =
          ∫⁻ p in Λ ×ˢ normCone d m R, g p ∂volume := by
        rw [← lintegral_indicator (Ψ.measurable (hΛ_meas.prod (measurableSet_normCone d m R))),
          ← lintegral_indicator (hΛ_meas.prod (measurableSet_normCone d m R))]
        have hcomp : Set.indicator (Ψ ⁻¹' (Λ ×ˢ normCone d m R)) (fun x ↦ g (Ψ x)) =
            fun x ↦ Set.indicator (Λ ×ˢ normCone d m R) g (Ψ x) := by
          ext x; by_cases hx : Ψ x ∈ Λ ×ˢ normCone d m R <;> simp [hx]
        rw [hcomp]
        exact hΨ_mp.lintegral_comp
          (hg_meas.indicator (hΛ_meas.prod (measurableSet_normCone d m R)))
      calc ∫⁻ x in Sec σ, ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume
          ≤ ∫⁻ x in Sec σ, g (Ψ x) ∂volume := by
            refine setLIntegral_mono' (hSec_meas σ) fun x hx ↦ ?_
            have := hdom x hx
            simpa [g, hΨ2] using this
        _ ≤ ∫⁻ x in Ψ ⁻¹' (Λ ×ˢ normCone d m R), g (Ψ x) ∂volume :=
            lintegral_mono_set hsub
        _ = ∫⁻ p in Λ ×ˢ normCone d m R, g p ∂volume := hpre_eq
        _ = (volume : Measure E) Λ *
              ∫⁻ y in normCone d m R, ∏ r : Fin m, ‖y r‖ₑ ^ (a σ r) ∂volume := by
            rw [← lintegral_indicator (hΛ_meas.prod (measurableSet_normCone d m R))]
            change ∫⁻ p, Set.indicator (Λ ×ˢ normCone d m R) g p ∂(volume.prod volume) = _
            rw [lintegral_prod _
              (hg_meas.indicator (hΛ_meas.prod (measurableSet_normCone d m R))).aemeasurable]
            have hslice : ∀ z : E,
                ∫⁻ y : Fin m → E, Set.indicator (Λ ×ˢ normCone d m R) g (z, y) ∂volume =
                Set.indicator Λ (fun _ ↦
                  ∫⁻ y in normCone d m R, ∏ r : Fin m, ‖y r‖ₑ ^ (a σ r) ∂volume) z := by
              intro z
              by_cases hz : z ∈ Λ
              · rw [Set.indicator_of_mem hz, ← lintegral_indicator (measurableSet_normCone d m R)]
                refine lintegral_congr fun y ↦ ?_
                by_cases hy : y ∈ normCone d m R
                · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hz, hy⟩), Set.indicator_of_mem hy]
                · rw [Set.indicator_of_notMem (fun h ↦ hy (Set.mem_prod.mp h).2),
                    Set.indicator_of_notMem hy]
              · rw [Set.indicator_of_notMem hz]
                have h0 : ∀ y : Fin m → E, Set.indicator (Λ ×ˢ normCone d m R) g (z, y) = 0 :=
                  fun y ↦ Set.indicator_of_notMem (fun h ↦ hz (Set.mem_prod.mp h).1) _
                simp [h0]
            simp_rw [hslice]
            rw [lintegral_indicator hΛ_meas, lintegral_const, Measure.restrict_apply_univ,
              mul_comm]
        _ ≤ (volume : Measure E) Λ * ENNReal.ofReal (secBound σ) := by
            have := lintegral_normCone_le hd m (a σ) (ha_pos σ) R hR_nn; gcongr
        _ = ENNReal.ofReal ((volume : Measure E).real Λ * secBound σ) := by
            rw [Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hΛ_fin.ne]
    have hae_sdiff : (volume : Measure (Fin G.nv → E)).restrict Dom =
        (volume : Measure (Fin G.nv → E)).restrict (Dom \ Diag) := by
      refine Measure.restrict_congr_set ?_
      symm
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, ?_⟩
      have hsub : Dom \ (Dom \ Diag) ⊆ Diag := fun x ⟨_, h⟩ ↦ by
        by_contra hx; exact h ⟨‹_›, hx⟩
      exact measure_mono_null hsub hDiag_null
    calc ∫⁻ x in Dom, ‖concreteIntegrand K G x‖ₑ ∂volume
        = ∫⁻ x in Dom \ Diag, ‖concreteIntegrand K G x‖ₑ ∂volume := by rw [hae_sdiff]
      _ ≤ ∫⁻ x in Dom \ Diag, ENNReal.ofReal (C ^ G.ne) *
            ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume := by
          refine lintegral_mono_ae ?_
          have hmeas_diff := (MeasurableSet.univ_pi fun _ ↦ hΛ_meas).diff hDiag_meas
          filter_upwards [ae_restrict_mem hmeas_diff] with x hx
          exact hpt K hKb x hx
      _ = ENNReal.ofReal (C ^ G.ne) *
            ∫⁻ x in Dom \ Diag,
              ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume := by
          have hm : Measurable (fun x : Fin G.nv → E ↦
              ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ) :=
            Finset.measurable_prod Finset.univ fun e _ ↦
              (measurable_ennreal_rpow ℓ).comp
                ((continuous_apply (edgeEnd₁ G e)).sub
                  (continuous_apply (edgeEnd₂ G e))).measurable.eNorm
          exact lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal (C ^ G.ne) *
            ∫⁻ x in ⋃ σ : Equiv.Perm (Fin G.ne), Sec σ,
              ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume := by
          have := lintegral_mono_set (μ := volume)
            (f := fun x : Fin G.nv → E ↦
              ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ)
            hcov
          gcongr
      _ ≤ ENNReal.ofReal (C ^ G.ne) *
            ∑ σ : Equiv.Perm (Fin G.ne),
              ∫⁻ x in Sec σ,
                ∏ e : Fin G.ne, ‖x (edgeEnd₁ G e) - x (edgeEnd₂ G e)‖ₑ ^ ℓ ∂volume := by
          gcongr
          exact (lintegral_iUnion_le Sec _).trans_eq (tsum_fintype _)
      _ ≤ ENNReal.ofReal (C ^ G.ne) *
            ∑ σ : Equiv.Perm (Fin G.ne),
              ENNReal.ofReal ((volume : Measure E).real Λ * secBound σ) := by
          gcongr with σ; exact hsec_le σ
      _ = ENNReal.ofReal B := by
          have hnn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin G.ne))),
              0 ≤ (volume : Measure E).real Λ * secBound σ :=
            fun σ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hsec_nn σ)
          rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum,
            ← ENNReal.ofReal_mul (pow_nonneg hC _)]
          dsimp only [B]; ring_nf

/-- If every nonempty connected subgraph of `G` has positive degree, then the integrand of
`\Pi_{\mathbf{F}}(G)` is Lebesgue-integrable on `\Lambda^{|\mathcal{V}|}` for any measurable
kernel `K` satisfying `|K(x - y)| \le C ‖x - y‖^\ell` off the diagonal. -/
theorem integrableOn_concretePiF {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K) {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ)
    (G : ConcreteDiagram) (hdeg : HasPosSubgraphDeg d ℓ G) :
    IntegrableOn (fun x ↦ ∏ e : Fin G.ne, edgeWeight K G x e)
      (Set.pi Set.univ fun _ ↦ Λ) volume := by
  obtain ⟨B, _, hB⟩ := lintegral_concreteIntegrand_le hd ℓ hΛ_meas hΛ_bdd hC G hdeg
  have hfun : (fun x ↦ ∏ e : Fin G.ne, edgeWeight K G x e) = concreteIntegrand K G :=
    funext fun x ↦ (concreteIntegrand_def K G x).symm
  rw [hfun]
  refine ⟨(measurable_concreteIntegrand hK_meas G).aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (hB K hK_meas hK_bound) ENNReal.ofReal_lt_top

/-- If every nonempty connected subgraph of `G` has positive degree, there is a finite bound `B`
independent of `K` such that `|concretePiF Λ K G| \le B` for every measurable kernel `K`
satisfying `|K(x - y)| \le C ‖x - y‖^\ell` off the diagonal on `\Lambda`. -/
theorem exists_bound_concretePiF {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {C : ℝ} (hC : 0 ≤ C)
    (G : ConcreteDiagram) (hdeg : HasPosSubgraphDeg d ℓ G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : EuclideanSpace ℝ (Fin d) → ℝ), Measurable K →
      (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ) →
      |concretePiF Λ K G| ≤ B := by
  obtain ⟨B, hB_nn, hB⟩ := lintegral_concreteIntegrand_le hd ℓ hΛ_meas hΛ_bdd hC G hdeg
  refine ⟨B, hB_nn, fun K hK_meas hKb ↦ ?_⟩
  have hle : ∫⁻ x in Set.pi Set.univ (fun _ : Fin G.nv ↦ Λ), ‖concreteIntegrand K G x‖ₑ ∂volume ≤
      ENNReal.ofReal B := hB K hK_meas hKb
  calc |concretePiF Λ K G|
      = ‖∫ x in Set.pi Set.univ (fun _ : Fin G.nv ↦ Λ), concreteIntegrand K G x‖ := by
        rw [concretePiF_def, ← Real.norm_eq_abs]
    _ ≤ ∫ x in Set.pi Set.univ (fun _ : Fin G.nv ↦ Λ), ‖concreteIntegrand K G x‖ :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ x in Set.pi Set.univ (fun _ : Fin G.nv ↦ Λ), ‖concreteIntegrand K G x‖ₑ).toReal :=
        integral_norm_eq_lintegral_eNorm
          (measurable_concreteIntegrand hK_meas G).aestronglyMeasurable
    _ ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = B := ENNReal.toReal_ofReal hB_nn

/-- Integrability of the integrand of `\Pi_{\mathbf{F}}(\Gamma)` on the chosen concrete
representative `Γ.out` whenever every nonempty connected subgraph of `Γ` has positive degree. -/
theorem integrableOn_out_piF {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K) {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ)
    (Γ : FeynmanDiagram) (hdeg : Γ.HasPosSubgraphDeg d ℓ) :
    IntegrableOn (fun x ↦ ∏ e : Fin Γ.out.ne, edgeWeight K Γ.out x e)
      (Set.pi Set.univ fun _ ↦ Λ) volume := by
  have hdeg' : HasPosSubgraphDeg d ℓ Γ.out := by
    rw [← FeynmanDiagram.hasPosSubgraphDeg_mk, Γ.out_eq]; exact hdeg
  exact integrableOn_concretePiF hd ℓ hΛ_meas hΛ_bdd hK_meas hC hK_bound Γ.out hdeg'

/-- For a Feynman diagram `\Gamma` with `Γ.HasPosSubgraphDeg d ℓ`, there exists a finite constant
`B \ge 0` depending only on `\Gamma, d, \ell, C, \Lambda` such that
`|\Pi_{\mathbf{F}}(\Gamma)| \le B` for every measurable symmetric kernel `K` satisfying
`|K(x - y)| \le C ‖x - y‖^\ell` off the diagonal on `\Lambda`. -/
theorem exists_bound_piF {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {C : ℝ} (hC : 0 ≤ C)
    (Γ : FeynmanDiagram) (hdeg : Γ.HasPosSubgraphDeg d ℓ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable K → ∀ (hK_symm : ∀ z, K (-z) = K z),
      (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ) →
      |piF Λ K hK_symm Γ| ≤ B := by
  have hdeg' : HasPosSubgraphDeg d ℓ Γ.out := by
    rw [← FeynmanDiagram.hasPosSubgraphDeg_mk, Γ.out_eq]; exact hdeg
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_concretePiF hd ℓ hΛ_meas hΛ_bdd hC Γ.out hdeg'
  refine ⟨B, hB_nn, fun K hK_meas hK_symm hKb ↦ ?_⟩
  rw [← Γ.out_eq, piF_mk]
  exact hB K hK_meas hKb

/-- Boundedness of `\Pi_{\mathbf{F}}(\Gamma)` for a single given symmetric measurable kernel `K`
satisfying `|K(x - y)| \le C ‖x - y‖^\ell` off the diagonal on `\Lambda` whenever every nonempty
connected subgraph of `\Gamma` has positive degree. -/
theorem piF_bounded_of_hasPosSubgraphDeg {d : ℕ} (hd : 0 < d) (ℓ : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_meas : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K) (hK_symm : ∀ z, K (-z) = K z) {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ ℓ)
    (Γ : FeynmanDiagram) (hdeg : Γ.HasPosSubgraphDeg d ℓ) :
    ∃ B : ℝ, 0 ≤ B ∧ |piF Λ K hK_symm Γ| ≤ B := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_piF hd ℓ hΛ_meas hΛ_bdd hC Γ hdeg
  exact ⟨B, hB_nn, hB K hK_meas hK_symm hK_bound⟩

end

end Papers.arxiv_2501_08151
