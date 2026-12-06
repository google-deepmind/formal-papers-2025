module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.LayerDeterminant
public import Papers.arxiv_2508_15677.SegmentalForests
public import Papers.arxiv_2508_15677.TowerMatrices
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_15677.TrivialVoltageCovers

/-!
# Motivating Examples and Definition 2.7(iv) Counterexample

Concrete finite-graph helpers, the Definition 2.7(iv) counterexample, and the Section 3
motivating `C_5` branched-tower examples from Debanjana Kundu and Katharina Mueller,
"Understanding ramification of branched `ℤ_p`-covers" (`arXiv:2508.15677`):

1. **Concrete graph helpers**: `mkFinGraph`, `mkFinVoltage`, `trivialVoltage`, Laplacian/valency
   formulas, `layerIsoTrivialOfGauge`, and `p`-adic valuation helper `padicInt_addVal_prime`.
2. **Definition 2.7(iv) counterexample (`main.tex:627-634`)**: the literal clause
   `i = j ∨ v_i ∈ R → 1` produces a non-diagonal matrix (`def_2_7_iv_counterexample`) whose
   Iwasawa determinant vanishes whenever `|R| ≥ 2` (`def_2_7_iv_det_counterexample`).
3. **Section 3 motivating example (`main.tex:660-896`, `C_5`)**: adjacent ramification `{3, 4}`
   versus non-adjacent ramification `{1, 4}`, voltage invariance across all voltage assignments
   (Section 3.3, Q1), exact spanning-tree counts `5 · p ^ n · 4 ^ (p ^ n - 1)` and
   `5 · p ^ n · 6 ^ (p ^ n - 1)`, and `μ`-invariant change at `p = 2` and `p = 3`.
-/

public section

namespace Papers.arxiv_2508_15677

open Matrix PowerSeries TauCeti
open scoped Graph

/-! ### 0. Reusable Helpers for Concrete Finite Graphs and Towers -/

section ConcreteHelpers

/-- Finite Serre graph on `Fin n` with `m` undirected edges given by endpoint pairs `ends`. -/
@[reducible, expose] def mkFinGraph (n m : ℕ) (ends : Fin m → Fin n × Fin n) : SerreGraph where
  V := Fin n
  E := Fin m × Bool
  src e := if e.2 then (ends e.1).2 else (ends e.1).1
  rev e := (e.1, !e.2)
  rev_rev e := by rcases e with ⟨i, b⟩; cases b <;> rfl
  rev_ne e h := by rcases e with ⟨i, b⟩; cases b <;> simp at h

/-- Construct a `Multiplicative ℤ_[p]`-valued voltage assignment on `mkFinGraph` from values on
the `m` forward darts `(i, false)`. -/
@[expose] noncomputable def mkFinVoltage {p n m : ℕ} [Fact p.Prime] {ends : Fin m → Fin n × Fin n}
    (g : Fin m → Multiplicative ℤ_[p]) :
    VoltageAssignment (mkFinGraph n m ends) (Multiplicative ℤ_[p]) :=
  ⟨fun e ↦ if e.2 then (g e.1)⁻¹ else g e.1, fun ⟨i, b⟩ ↦ by cases b <;> simp⟩

/-- Entrywise evaluation of `mkFinVoltage`. -/
@[simp] theorem mkFinVoltage_apply {p n m : ℕ} [Fact p.Prime] (ends : Fin m → Fin n × Fin n)
    (g : Fin m → Multiplicative ℤ_[p]) (e : Fin m × Bool) :
    (@mkFinVoltage p n m _ ends g).1 e = if e.2 then (g e.1)⁻¹ else g e.1 := rfl

/-- Constant trivial voltage assignment on any Serre graph. -/
@[expose] noncomputable def trivialVoltage (p : ℕ) [Fact p.Prime] (Γ : SerreGraph) :
    VoltageAssignment Γ (Multiplicative ℤ_[p]) :=
  ⟨fun _ ↦ 1, fun _ ↦ by simp⟩

/-- Entrywise evaluation of `trivialVoltage`. -/
@[simp] theorem trivialVoltage_apply (p : ℕ) [Fact p.Prime] (Γ : SerreGraph) (e : Γ.E) :
    (trivialVoltage p Γ).1 e = 1 := rfl

/-- Empty path at a vertex `v` in a Serre graph, avoiding `Quiver` instance clashes on `Fin n`. -/
@[reducible, expose] def serrePathNil (Γ : SerreGraph) (v : Γ.V) : Γ.Path v v :=
  @Quiver.Path.nil _ Γ.toQuiver v

/-- Concatenation of two paths in a Serre graph, avoiding `Quiver` instance clashes on `Fin n`. -/
@[reducible, expose] def serrePathComp (Γ : SerreGraph) {u v w : Γ.V}
    (p : Γ.Path u v) (q : Γ.Path v w) : Γ.Path u w :=
  @Quiver.Path.comp _ Γ.toQuiver _ _ _ p q

/-- Target vertex of a dart in `mkFinGraph`. -/
theorem tgt_mkFinGraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) (e : Fin m × Bool) :
    (mkFinGraph n m ends).tgt e = if e.2 then (ends e.1).1 else (ends e.1).2 := by
  rcases e with ⟨i, b⟩; cases b <;> rfl

/-- Explicit dart-count formula for the valency of a vertex in `mkFinGraph`. -/
theorem valency_mkFinGraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) (v : Fin n) :
    valency (mkFinGraph n m ends) v =
      (Finset.univ.filter fun e : Fin m × Bool ↦
        (if e.2 then (ends e.1).2 else (ends e.1).1) = v).card := by
  classical
  rw [valency_def]
  congr 1
  ext e
  rw [mem_incidentDarts]
  simp

/-- Explicit dart-set filter between two vertices of `mkFinGraph`. -/
theorem incidentDarts_filter_mkFinGraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) (u v : Fin n) :
    ((incidentDarts (mkFinGraph n m ends) v).filter fun e ↦ (mkFinGraph n m ends).tgt e = u) =
      Finset.univ.filter fun e : Fin m × Bool ↦
        (if e.2 then (ends e.1).2 else (ends e.1).1) = v ∧
          (if e.2 then (ends e.1).1 else (ends e.1).2) = u := by
  classical
  ext e
  rw [Finset.mem_filter, mem_incidentDarts, Finset.mem_filter, tgt_mkFinGraph]
  simp [mkFinGraph]

/-- Explicit entrywise formula for the Laplacian matrix of `mkFinGraph`. -/
theorem laplacianMatrix_mkFinGraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) (u v : Fin n) :
    laplacianMatrix (mkFinGraph n m ends) u v =
      (if u = v then (valency (mkFinGraph n m ends) v : ℤ) else 0) -
        (((Finset.univ.filter fun e : Fin m × Bool ↦
          (if e.2 then (ends e.1).2 else (ends e.1).1) = v ∧
            (if e.2 then (ends e.1).1 else (ends e.1).2) = u).card : ℕ) : ℤ) := by
  classical
  have hfilter := incidentDarts_filter_mkFinGraph ends u v
  rw [laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, adjMatrix_apply_self, valency_def]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := incidentDarts (mkFinGraph n m ends) u)
      (p := fun e ↦ (mkFinGraph n m ends).tgt e = u)
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops (mkFinGraph n m ends) u
    change _ + ((incidentDarts (mkFinGraph n m ends) u).filter
      fun e ↦ (mkFinGraph n m ends).tgt e ≠ u).card = _ at hsplit
    rw [← hfilter]; omega
  · simp only [huv, ↓reduceIte, adjMatrix_apply_of_ne (mkFinGraph n m ends) huv, zero_sub,
      neg_inj, Nat.cast_inj, ← hfilter]
    rw [card_darts_between_eq_undirectedEdgesBetween (mkFinGraph n m ends) (Ne.symm huv),
      undirectedEdgesBetween_symm]

/-- Connectivity criterion for `mkFinGraph` from reachability starting at vertex `0`. -/
theorem connected_mkFinGraph {n m : ℕ} (hn : 0 < n) (ends : Fin m → Fin n × Fin n)
    (hreach : ∀ v : Fin n, Nonempty ((mkFinGraph n m ends).Path ⟨0, hn⟩ v)) :
    (mkFinGraph n m ends).Connected :=
  (SerreGraph.connected_iff _).mpr
    ⟨⟨⟨0, hn⟩⟩, SerreGraph.preconnected_of_forall_nonempty_path _ ⟨0, hn⟩ hreach⟩

/-- Single-edge path constructor in `mkFinGraph`. -/
theorem mkFinGraph_edge_path {n m : ℕ} {ends : Fin m → Fin n × Fin n}
    (i : Fin m) (b : Bool) {u v : Fin n}
    (hu : (if b then (ends i).2 else (ends i).1) = u)
    (hv : (if b then (ends i).1 else (ends i).2) = v) :
    Nonempty ((mkFinGraph n m ends).Path u v) := by
  have hsrc : (mkFinGraph n m ends).src (i, b) = u := hu
  have htgt : (mkFinGraph n m ends).tgt (i, b) = v := by rw [tgt_mkFinGraph]; exact hv
  let dart : @Quiver.Hom (Fin n) (mkFinGraph n m ends).toQuiver u v :=
    @Quiver.Hom.cast (Fin n) (mkFinGraph n m ends).toQuiver _ _ _ _ hsrc htgt
      ((mkFinGraph n m ends).dart (i, b))
  exact ⟨@Quiver.Path.cons _ (mkFinGraph n m ends).toQuiver _ _ _
    (serrePathNil (mkFinGraph n m ends) u) dart⟩

private lemma padicGroupToPowerSeries_rev_mul {p : ℕ} [Fact p.Prime] {Γ : SerreGraph}
    (α : VoltageAssignment Γ (Multiplicative ℤ_[p])) (e : Γ.E) :
    padicGroupToPowerSeries p (α.1 e) * padicGroupToPowerSeries p (α.1 (Γ.rev e)) = 1 := by
  rw [← padicGroupToPowerSeries_mul, α.2, mul_inv_cancel, padicGroupToPowerSeries_one]

private lemma mul_right_cancel_aux {G : Type*} [CommGroup G] (a b c : G) :
    (a * c)⁻¹ * (b * c) = a⁻¹ * b := by
  rw [_root_.mul_inv_rev, mul_comm c⁻¹ a⁻¹, mul_assoc a⁻¹, ← mul_assoc c⁻¹ b c,
    mul_comm c⁻¹ b, mul_assoc b c⁻¹ c, inv_mul_cancel, mul_one]

/-- Gauge isomorphism between the trivial-voltage layer `n` and an arbitrary-voltage layer `n`
on the same totally ramified base `(Γ, R)`, given compatible vertex and dart gauge maps. -/
noncomputable def layerIsoTrivialOfGauge {p : ℕ} [Fact p.Prime]
    (Γ : SerreGraph) (R : Set Γ.V) (inert₀ inert : Γ.V → ℕ)
    (volt₀ volt : VoltageAssignment Γ (Multiplicative ℤ_[p]))
    (htot₀ : ({ base := Γ, ramified := R, inertiaLevel := inert₀, voltage := volt₀ } :
      BranchedTower p).IsTotallyRamified)
    (htot : ({ base := Γ, ramified := R, inertiaLevel := inert, voltage := volt } :
      BranchedTower p).IsTotallyRamified)
    (htriv₀ : ∀ e, volt₀.1 e = 1) (n : ℕ)
    (g : Γ.V → Multiplicative (ZMod (p ^ n)))
    (δ : Γ.E → Multiplicative (ZMod (p ^ n)))
    (hrev : ∀ e, δ (Γ.rev e) = δ e *
      (({ base := Γ, ramified := R, inertiaLevel := inert, voltage := volt } :
        BranchedTower p).layerVoltage n).1 e)
    (hsrc : ∀ e, Γ.src e ∉ R → δ e = g (Γ.src e)) :
    SerreGraphIso
      (({ base := Γ, ramified := R, inertiaLevel := inert₀, voltage := volt₀ } :
        BranchedTower p).layerGraph n)
      (({ base := Γ, ramified := R, inertiaLevel := inert, voltage := volt } :
        BranchedTower p).layerGraph n) := by
  let T₀ : BranchedTower p :=
    { base := Γ, ramified := R, inertiaLevel := inert₀, voltage := volt₀ }
  let T : BranchedTower p :=
    { base := Γ, ramified := R, inertiaLevel := inert, voltage := volt }
  change SerreGraphIso (T₀.layerGraph n) (T.layerGraph n)
  let G := Multiplicative (ZMod (p ^ n))
  have hI : ∀ v : Γ.V, T₀.layerInertiaSubgroup n v = T.layerInertiaSubgroup n v := fun v ↦ by
    by_cases hv : v ∈ R
    · rw [T₀.layerInertiaSubgroup_eq_top_of_zero n hv (htot₀ v hv),
        T.layerInertiaSubgroup_eq_top_of_zero n hv (htot v hv)]
    · rw [BranchedTower.layerInertiaSubgroup_def, BranchedTower.layerInertiaSubgroup_def,
        T₀.inertiaSubgroup_of_notMem hv, T.inertiaSubgroup_of_notMem hv]
  let mulQ : ∀ (v : Γ.V) (c : G),
      (G ⧸ T₀.layerInertiaSubgroup n v) → (G ⧸ T.layerInertiaSubgroup n v) := fun v c ↦
    Quotient.lift (fun h : G ↦ QuotientGroup.mk (h * c)) fun h₁ h₂ hr ↦
      Quotient.sound ((QuotientGroup.leftRel_apply).mpr <| by
        rw [mul_right_cancel_aux, ← hI v]
        exact (QuotientGroup.leftRel_apply).mp hr)
  let mulQInv : ∀ (v : Γ.V) (c : G),
      (G ⧸ T.layerInertiaSubgroup n v) → (G ⧸ T₀.layerInertiaSubgroup n v) := fun v c ↦
    Quotient.lift (fun h : G ↦ QuotientGroup.mk (h * c⁻¹)) fun h₁ h₂ hr ↦
      Quotient.sound ((QuotientGroup.leftRel_apply).mpr <| by
        rw [mul_right_cancel_aux, hI v]
        exact (QuotientGroup.leftRel_apply).mp hr)
  refine
    { toHom :=
        { mapV := fun x ↦ ⟨x.1, mulQ x.1 (g x.1) x.2⟩
          mapE := fun e ↦ (e.1, e.2 * δ e.1)
          map_src := fun e ↦ by
            rcases e with ⟨e, h⟩
            change (T.layerGraph n).src (e, h * δ e) =
              ⟨((T₀.layerGraph n).src (e, h)).1,
                mulQ ((T₀.layerGraph n).src (e, h)).1 (g ((T₀.layerGraph n).src (e, h)).1)
                  ((T₀.layerGraph n).src (e, h)).2⟩
            rw [BranchedTower.layerGraph_src T n (e, h * δ e),
              BranchedTower.layerGraph_src T₀ n (e, h)]
            apply Sigma.ext (rfl : T.base.src e = T₀.base.src e); apply heq_of_eq
            by_cases hs : Γ.src e ∈ R
            · have : Subsingleton (G ⧸ T.layerInertiaSubgroup n (Γ.src e)) := by
                rw [T.layerInertiaSubgroup_eq_top_of_zero n hs (htot _ hs)]
                exact QuotientGroup.subsingleton_quotient_top
              exact Subsingleton.elim _ _
            · change QuotientGroup.mk (h * δ e) = QuotientGroup.mk (h * g (Γ.src e))
              rw [hsrc e hs]
          map_rev := fun e ↦ by
            rcases e with ⟨e, h⟩
            change (((T₀.layerGraph n).rev (e, h)).1,
                ((T₀.layerGraph n).rev (e, h)).2 * δ ((T₀.layerGraph n).rev (e, h)).1) =
              (T.layerGraph n).rev (e, h * δ e)
            rw [BranchedTower.layerGraph_rev T₀ n (e, h),
              BranchedTower.layerGraph_rev T n (e, h * δ e)]
            refine Prod.ext rfl ?_
            change h * padicQuotientProj p n (volt₀.1 e) * δ (Γ.rev e) =
              h * δ e * (T.layerVoltage n).1 e
            rw [htriv₀ e, map_one, mul_one, hrev e, mul_assoc] }
      invHom :=
        { mapV := fun x ↦ ⟨x.1, mulQInv x.1 (g x.1) x.2⟩
          mapE := fun e ↦ (e.1, e.2 * (δ e.1)⁻¹)
          map_src := fun e ↦ by
            rcases e with ⟨e, h⟩
            change (T₀.layerGraph n).src (e, h * (δ e)⁻¹) =
              ⟨((T.layerGraph n).src (e, h)).1,
                mulQInv ((T.layerGraph n).src (e, h)).1 (g ((T.layerGraph n).src (e, h)).1)
                  ((T.layerGraph n).src (e, h)).2⟩
            rw [BranchedTower.layerGraph_src T₀ n (e, h * (δ e)⁻¹),
              BranchedTower.layerGraph_src T n (e, h)]
            apply Sigma.ext (rfl : T₀.base.src e = T.base.src e); apply heq_of_eq
            by_cases hs : Γ.src e ∈ R
            · have : Subsingleton (G ⧸ T₀.layerInertiaSubgroup n (Γ.src e)) := by
                rw [T₀.layerInertiaSubgroup_eq_top_of_zero n hs (htot₀ _ hs)]
                exact QuotientGroup.subsingleton_quotient_top
              exact Subsingleton.elim _ _
            · change QuotientGroup.mk (h * (δ e)⁻¹) =
                QuotientGroup.mk (h * (g (Γ.src e))⁻¹)
              rw [hsrc e hs]
          map_rev := fun e ↦ by
            rcases e with ⟨e, h⟩
            change (((T.layerGraph n).rev (e, h)).1,
                ((T.layerGraph n).rev (e, h)).2 * (δ ((T.layerGraph n).rev (e, h)).1)⁻¹) =
              (T₀.layerGraph n).rev (e, h * (δ e)⁻¹)
            rw [BranchedTower.layerGraph_rev T n (e, h),
              BranchedTower.layerGraph_rev T₀ n (e, h * (δ e)⁻¹)]
            refine Prod.ext rfl ?_
            change h * (T.layerVoltage n).1 e * (δ (Γ.rev e))⁻¹ =
              h * (δ e)⁻¹ * padicQuotientProj p n (volt₀.1 e)
            rw [htriv₀ e, map_one, mul_one, hrev e, _root_.mul_inv_rev, mul_assoc,
              ← mul_assoc ((T.layerVoltage n).1 e) ((T.layerVoltage n).1 e)⁻¹ (δ e)⁻¹,
              mul_inv_cancel, one_mul] }
      left_inv := by
        ext x
        · rcases x with ⟨v, q⟩; obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ q
          rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          change (⟨v, mulQInv v (g v) (mulQ v (g v) (QuotientGroup.mk h))⟩ : (T₀.layerGraph n).V) =
            ⟨v, QuotientGroup.mk h⟩
          simp only [mulQ, mulQInv, Quotient.lift_mk, mul_inv_cancel_right]
        · rcases x with ⟨e, h⟩; rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Prod.ext rfl (mul_inv_cancel_right h (δ e))
      right_inv := by
        ext x
        · rcases x with ⟨v, q⟩; obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ q
          rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          change (⟨v, mulQ v (g v) (mulQInv v (g v) (QuotientGroup.mk h))⟩ : (T.layerGraph n).V) =
            ⟨v, QuotientGroup.mk h⟩
          simp only [mulQ, mulQInv, Quotient.lift_mk, inv_mul_cancel_right]
        · rcases x with ⟨e, h⟩; rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Prod.ext rfl (inv_mul_cancel_right h (δ e)) }

/-- Additive DVR valuation of the uniformizer `(p : ℤ_[p])` is `1`. -/
theorem padicInt_addVal_prime (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing.addVal ℤ_[p] (p : ℤ_[p]) = 1 :=
  IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p

/-- Additive DVR valuation of a natural number coprime to `p` in `ℤ_[p]` is `0`. -/
theorem padicInt_addVal_natCast_eq_zero {p a : ℕ} [Fact p.Prime] (hnd : ¬ p ∣ a) :
    IsDiscreteValuationRing.addVal ℤ_[p] (a : ℤ_[p]) = 0 := by
  have hu : IsUnit (a : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation]
    · have hv : (a : ℤ_[p]).valuation = 0 := by
        rw [PadicInt.valuation_natCast, Nat.padicValNat_def]
        exact_mod_cast multiplicity_eq_zero_of_not_dvd hnd
      simp [hv]
    · exact Nat.cast_ne_zero.mpr fun ha ↦ hnd (ha ▸ dvd_zero p)
  exact (IsDiscreteValuationRing.addVal_eq_zero_iff (R := ℤ_[p])).mpr hu

/-- The `μ`-invariant of `(a : ℤ_[p]⟦X⟧) * X ^ k` equals the `p`-adic valuation of `a`. -/
theorem muInvariant_natCast_mul_X_pow {p : ℕ} [Fact p.Prime] (a k : ℕ) :
    ((a : ℤ_[p]⟦X⟧) * PowerSeries.X ^ k).muInvariant =
      IsDiscreteValuationRing.addVal ℤ_[p] (a : ℤ_[p]) := by
  rw [show (a : ℤ_[p]⟦X⟧) = PowerSeries.C (a : ℤ_[p]) by simp, PowerSeries.muInvariant_C_mul]
  have hXk : (PowerSeries.X ^ k : ℤ_[p]⟦X⟧).muInvariant = 0 := by
    rw [PowerSeries.muInvariant_eq_zero_iff]
    intro h0; have hc := congrArg (PowerSeries.coeff k) h0; simp at hc
  rw [hXk, add_zero]

/-- The `λ`-invariant of `(a : ℤ_[p]⟦X⟧) * X ^ k` for `a ≠ 0` equals `k`. -/
theorem lambdaInvariant_natCast_mul_X_pow {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a ≠ 0)
    (k : ℕ) : ((a : ℤ_[p]⟦X⟧) * PowerSeries.X ^ k).lambdaInvariant = k := by
  rw [show (a : ℤ_[p]⟦X⟧) = PowerSeries.C (a : ℤ_[p]) by simp,
    PowerSeries.lambdaInvariant_C_mul (Nat.cast_ne_zero.mpr ha), PowerSeries.lambdaInvariant_eq_iff]
  have hmu : (PowerSeries.X ^ k : ℤ_[p]⟦X⟧).muInvariant = 0 := by
    rw [PowerSeries.muInvariant_eq_zero_iff]
    intro h0; have hc := congrArg (PowerSeries.coeff k) h0; simp at hc
  rw [hmu]
  exact ⟨by simp [PowerSeries.coeff_X_pow], fun i hi ↦ by simp [PowerSeries.coeff_X_pow, hi.ne]⟩

end ConcreteHelpers

/-! ### 1. Definition 2.7(iv) Counterexample -/

section Def27ivCounterexample

/-- Literal printed version of the ramified valency matrix `D` (`main.tex:628-633`), where the
second clause writes `i = j ∨ v_i ∈ R` instead of `i = j ∧ v_i ∈ R`. -/
noncomputable def ramifiedValencyMatrixLiteral {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ := fun i j ↦ by
  classical
  exact if i = j ∧ i ∉ T.ramified then (valency T.base i : ℤ_[p]⟦X⟧)
    else if i = j ∨ i ∈ T.ramified then 1 else 0

/-- Unfolded definition of `ramifiedValencyMatrixLiteral`. -/
theorem ramifiedValencyMatrixLiteral_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] :
    ramifiedValencyMatrixLiteral T = fun i j ↦ by
      classical
      exact if i = j ∧ i ∉ T.ramified then (valency T.base i : ℤ_[p]⟦X⟧)
        else if i = j ∨ i ∈ T.ramified then 1 else 0 := by
  unfold ramifiedValencyMatrixLiteral; rfl

/-- Entrywise formula for `ramifiedValencyMatrixLiteral`. -/
@[simp, grind =] theorem ramifiedValencyMatrixLiteral_apply {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] [DecidableEq T.base.V]
    [DecidablePred (· ∈ T.ramified)] (i j : T.base.V) :
    ramifiedValencyMatrixLiteral T i j =
      if i = j ∧ i ∉ T.ramified then (valency T.base i : ℤ_[p]⟦X⟧)
      else if i = j ∨ i ∈ T.ramified then 1 else 0 := by
  classical
  rw [ramifiedValencyMatrixLiteral_def]
  by_cases h1 : i = j ∧ i ∉ T.ramified <;> simp [h1]

/-- The 2-vertex single-edge graph `K_2` on `Fin 2`. -/
@[reducible, expose] def k2Graph : SerreGraph := mkFinGraph 2 1 fun _ ↦ (0, 1)

/-- `k2Graph` is connected. -/
theorem k2Graph_connected : k2Graph.Connected :=
  connected_mkFinGraph (by omega) (fun _ ↦ (0, 1)) fun v ↦ by
    fin_cases v
    · exact ⟨serrePathNil k2Graph 0⟩
    · exact mkFinGraph_edge_path 0 false rfl rfl

/-- Trivial-voltage totally ramified tower on `K_2` with ramified set `{1}`. -/
@[reducible, expose] noncomputable def k2Tower (p : ℕ) [Fact p.Prime] : BranchedTower p where
  base := k2Graph
  ramified := ({1} : Set (Fin 2))
  inertiaLevel _ := 0
  voltage := trivialVoltage p k2Graph

/-- Trivial-voltage totally ramified tower on `K_2` with both vertices `{0, 1}` ramified. -/
@[reducible, expose] noncomputable def k2TowerBothRam (p : ℕ) [Fact p.Prime] : BranchedTower p where
  base := k2Graph
  ramified := ({0, 1} : Set (Fin 2))
  inertiaLevel _ := 0
  voltage := trivialVoltage p k2Graph

/-- Counterexample showing the literal printed clause `i = j ∨ v_i ∈ R` produces a non-diagonal
matrix on the finite connected tower `k2Tower p`, distinct from `ramifiedValencyMatrix`. -/
theorem def_2_7_iv_counterexample (p : ℕ) [Fact p.Prime] :
    (k2Tower p).base.Connected ∧ (k2Tower p).ramified.Nonempty ∧
      (k2Tower p).IsTotallyRamified ∧
      ramifiedValencyMatrixLiteral (k2Tower p) (1 : Fin 2) (0 : Fin 2) = 1 ∧
      ramifiedValencyMatrixLiteral (k2Tower p) (1 : Fin 2) (0 : Fin 2) ≠ 0 ∧
      ramifiedValencyMatrixLiteral (k2Tower p) ≠ ramifiedValencyMatrix (k2Tower p) := by
  have h10 : ramifiedValencyMatrixLiteral (k2Tower p) (1 : Fin 2) (0 : Fin 2) = 1 := by
    rw [ramifiedValencyMatrixLiteral_apply]; simp [k2Tower]
  refine ⟨k2Graph_connected, ⟨(1 : Fin 2), rfl⟩, fun _ _ ↦ rfl, h10,
    by rw [h10]; exact one_ne_zero, fun hEq ↦ ?_⟩
  have h0 : ramifiedValencyMatrix (k2Tower p) (1 : Fin 2) (0 : Fin 2) = 0 :=
    ramifiedValencyMatrix_apply_of_ne (k2Tower p) (by decide : (1 : Fin 2) ≠ 0)
  exact one_ne_zero (h10 ▸ h0 ▸ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[p]⟦X⟧ ↦ M 1 0) hEq)

/-- Determinant counterexample showing the literal printed clause causes the Iwasawa determinant to
vanish on the finite connected totally ramified tower `k2TowerBothRam p`. -/
theorem def_2_7_iv_det_counterexample (p : ℕ) [Fact p.Prime] :
    (k2TowerBothRam p).base.Connected ∧ (k2TowerBothRam p).ramified.Nonempty ∧
      (k2TowerBothRam p).IsTotallyRamified ∧
      (ramifiedValencyMatrixLiteral (k2TowerBothRam p) -
        ramifiedVoltageAdj (k2TowerBothRam p)).det = 0 ∧
      (iwasawaMatrix (k2TowerBothRam p)).det = 1 ∧
      (ramifiedValencyMatrixLiteral (k2TowerBothRam p) -
        ramifiedVoltageAdj (k2TowerBothRam p)).det ≠
        (iwasawaMatrix (k2TowerBothRam p)).det := by
  have hR : ∀ v : Fin 2, v ∈ (k2TowerBothRam p).ramified := fun v ↦ by
    fin_cases v <;> simp [k2TowerBothRam]
  have hA0 : ramifiedVoltageAdj (k2TowerBothRam p) = 0 :=
    Matrix.ext fun i j ↦ ramifiedVoltageAdj_apply_of_mem (k2TowerBothRam p) i (hR j)
  have hdet0 : (ramifiedValencyMatrixLiteral (k2TowerBothRam p) -
      ramifiedVoltageAdj (k2TowerBothRam p)).det = 0 := by
    have hlit : ramifiedValencyMatrixLiteral (k2TowerBothRam p) -
        ramifiedVoltageAdj (k2TowerBothRam p) = !![1, 1; 1, 1] := by
      rw [hA0, sub_zero]; refine Matrix.ext fun (i : Fin 2) (j : Fin 2) ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [ramifiedValencyMatrixLiteral_apply, k2TowerBothRam]
    rw [hlit, Matrix.det_fin_two]; simp
  have hdet1 : (iwasawaMatrix (k2TowerBothRam p)).det = 1 := by
    have hiw : iwasawaMatrix (k2TowerBothRam p) = !![1, 0; 0, 1] := by
      refine Matrix.ext fun (i : Fin 2) (j : Fin 2) ↦ ?_
      rw [iwasawaMatrix_apply, hA0, Matrix.zero_apply, sub_zero]
      fin_cases i <;> fin_cases j <;> simp [ramifiedValencyMatrix_apply, k2TowerBothRam]
    rw [hiw, Matrix.det_fin_two]; simp
  exact ⟨k2Graph_connected, ⟨(0 : Fin 2), hR 0⟩, fun _ _ ↦ rfl, hdet0, hdet1,
    by rw [hdet0, hdet1]; exact zero_ne_one⟩

end Def27ivCounterexample

/-! ### 2. Section 3 Motivating Example (`C_5`) and Voltage Invariance (Q1) -/

section Cycle5MotivatingExample

/-- Endpoint pairs of the 5-cycle `C_5` on `Fin 5` (`0-1-2-3-4-0`). -/
@[reducible, expose] def cycle5Ends : Fin 5 → Fin 5 × Fin 5 :=
  fun i ↦ (i, ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩)

/-- The 5-cycle `C_5` on `Fin 5` (`v_1 = 0, ..., v_5 = 4`). -/
@[reducible, expose] def cycle5 : SerreGraph := mkFinGraph 5 5 cycle5Ends

/-- `cycle5` is connected. -/
theorem cycle5_connected : cycle5.Connected :=
  connected_mkFinGraph (by omega) cycle5Ends fun v ↦ by
    obtain ⟨p01⟩ := mkFinGraph_edge_path (ends := cycle5Ends) 0 false rfl rfl
    obtain ⟨p12⟩ := mkFinGraph_edge_path (ends := cycle5Ends) 1 false rfl rfl
    obtain ⟨p23⟩ := mkFinGraph_edge_path (ends := cycle5Ends) 2 false rfl rfl
    obtain ⟨p34⟩ := mkFinGraph_edge_path (ends := cycle5Ends) 3 false rfl rfl
    fin_cases v
    · exact ⟨serrePathNil cycle5 0⟩
    · exact ⟨p01⟩
    · exact ⟨serrePathComp cycle5 p01 p12⟩
    · exact ⟨serrePathComp cycle5 (serrePathComp cycle5 p01 p12) p23⟩
    · exact ⟨serrePathComp cycle5 (serrePathComp cycle5 (serrePathComp cycle5 p01 p12) p23) p34⟩

private lemma valency_cycle5 (v : Fin 5) : valency cycle5 v = 2 := by
  rw [valency_mkFinGraph]; fin_cases v <;> decide

private lemma laplacianMatrix_cycle5 (u v : Fin 5) :
    laplacianMatrix cycle5 u v =
      (if u = v then 2 else 0) -
        (((Finset.univ.filter fun e : Fin 5 × Bool ↦
          (if e.2 then (cycle5Ends e.1).2 else (cycle5Ends e.1).1) = v ∧
            (if e.2 then (cycle5Ends e.1).1 else (cycle5Ends e.1).2) = u).card : ℕ) : ℤ) := by
  rw [laplacianMatrix_mkFinGraph, valency_cycle5]; simp

/-- The 5-cycle `C_5` has exactly `5` spanning trees. -/
theorem cycle5_spanningTreeCount : cycle5.toGraph.spanningTreeCount = 5 := by
  have hdet := det_unramifiedLaplacian_singleton_eq_spanningTreeCount cycle5 (0 : Fin 5)
  let e : Fin 4 ≃ {v : Fin 5 // v ∉ ({(0 : Fin 5)} : Set (Fin 5))} :=
    ⟨fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by fin_cases i <;> decide⟩,
     fun v ↦ ⟨v.1.1 - 1, by
       have hv : v.1 ≠ 0 := by simpa using v.2
       have := v.1.2; omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢⟩
  have hmat : (unramifiedLaplacian cycle5 ({(0 : Fin 5)} : Set (Fin 5))).submatrix e e =
      !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2] := by
    ext i j
    rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_cycle5]
    fin_cases i <;> fin_cases j <;> decide
  have h5 : (unramifiedLaplacian cycle5 ({(0 : Fin 5)} : Set (Fin 5))).det = 5 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
    decide
  omega

/-- Totally ramified tower on `C_5` with adjacent ramified vertices `{3, 4}` (`{v_4, v_5}`). -/
@[reducible, expose] def cycle5TowerAdj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) : BranchedTower p where
  base := cycle5
  ramified := ({3, 4} : Set (Fin 5))
  inertiaLevel _ := 0
  voltage := α

/-- Totally ramified tower on `C_5` with non-adjacent ramified vertices `{1, 4}` (`{v_2, v_5}`). -/
@[reducible, expose] def cycle5TowerNonadj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) : BranchedTower p where
  base := cycle5
  ramified := ({1, 4} : Set (Fin 5))
  inertiaLevel _ := 0
  voltage := α

private lemma cycle5_filter_eq (u v : Fin 5) :
    (Finset.univ.filter fun d : Fin 5 × Bool ↦
      (if d.2 then (cycle5Ends d.1).2 else (cycle5Ends d.1).1) = v ∧
        (if d.2 then (cycle5Ends d.1).1 else (cycle5Ends d.1).2) = u) =
      if (v.1 + 1) % 5 = u.1 then {(v, false)}
      else if (u.1 + 1) % 5 = v.1 then {(u, true)} else ∅ := by
  fin_cases u <;> fin_cases v <;> decide

/-- For any voltage assignment on `C_5` with adjacent ramification `{3, 4}`,
`det(iwasawaMatrix) = 4`. -/
theorem det_iwasawaMatrix_cycle5Adj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) :
    (iwasawaMatrix (cycle5TowerAdj p α)).det = 4 := by
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix (cycle5TowerAdj p α)]
  let e : Fin 3 ≃ {v : Fin 5 // v ∉ (cycle5TowerAdj p α).ramified} :=
    ⟨fun i ↦ ⟨⟨i.1, by omega⟩, by
        rintro (h | h) <;> have h' := congrArg Fin.val h <;> dsimp at h' <;> omega⟩,
     fun ⟨v, hv⟩ ↦ ⟨v.1, by
       have h3 : v.1 ≠ 3 := fun h ↦ hv (Or.inl (Fin.ext h))
       have h4 : v.1 ≠ 4 := fun h ↦ hv (Or.inr (Fin.ext h))
       omega⟩,
     fun i ↦ Fin.ext rfl, fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.ext rfl)⟩
  let u₀ := padicGroupToPowerSeries p (α.1 (0, false))
  let u₀' := padicGroupToPowerSeries p (α.1 (0, true))
  let u₁ := padicGroupToPowerSeries p (α.1 (1, false))
  let u₁' := padicGroupToPowerSeries p (α.1 (1, true))
  have hmat : (iwasawaUnramifiedMatrix (cycle5TowerAdj p α)).submatrix e e =
      !![2, -u₀', 0; -u₀, 2, -u₁'; 0, -u₁, 2] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.submatrix_apply, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
      ramifiedVoltageAdj_apply_of_notMem _ _ (e j).2]
    have hD : ramifiedValencyMatrix (cycle5TowerAdj p α) (e i).1 (e j).1 =
        if i = j then 2 else 0 := by
      rw [ramifiedValencyMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [(e i).2, cycle5TowerAdj, valency_cycle5]
      · simp [hij, show (e i).1 ≠ (e j).1 from fun h ↦ hij (e.injective (Subtype.ext h))]
    rw [hD]
    change (if i = j then (2 : ℤ_[p]⟦X⟧) else 0) -
        ∑ d ∈ (incidentDarts cycle5 (e j).1).filter (fun d ↦ cycle5.tgt d = (e i).1),
          padicGroupToPowerSeries p (α.1 d) = _
    rw [incidentDarts_filter_mkFinGraph, cycle5_filter_eq]
    fin_cases i <;> fin_cases j <;> simp [e, u₀, u₀', u₁, u₁']
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_three]
  have h0 : u₀ * u₀' = 1 := padicGroupToPowerSeries_rev_mul α (0, false)
  have h1 : u₁ * u₁' = 1 := padicGroupToPowerSeries_rev_mul α (1, false)
  calc
    (2 : ℤ_[p]⟦X⟧) * 2 * 2 - 2 * (-u₁') * (-u₁) - (-u₀') * (-u₀) * 2 +
        (-u₀') * (-u₁') * 0 + 0 * (-u₀) * (-u₁) - 0 * 2 * 0
      = 8 - 2 * (u₁ * u₁') - 2 * (u₀ * u₀') := by ring
    _ = 4 := by rw [h0, h1]; norm_num

/-- For any voltage assignment on `C_5` with adjacent ramification `{3, 4}`,
`det(modifiedIwasawaMatrix) = 4 * X ^ 2`. -/
theorem det_modifiedIwasawaMatrix_cycle5Adj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) :
    (modifiedIwasawaMatrix (cycle5TowerAdj p α)).det = 4 * (PowerSeries.X : ℤ_[p]⟦X⟧) ^ 2 := by
  have hcard : Nat.card (cycle5TowerAdj p α).ramified = 2 := by
    change Nat.card ({(3 : Fin 5), (4 : Fin 5)} : Set (Fin 5)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4)]
  rw [det_modifiedIwasawaMatrix_eq_X_pow_mul (cycle5TowerAdj p α), hcard,
    det_iwasawaMatrix_cycle5Adj, mul_comm]

/-- For `C_5` with adjacent ramification `{3, 4}`, `det(unramifiedLaplacian) = 4`. -/
theorem det_unramifiedLaplacian_cycle5Adj :
    (unramifiedLaplacian cycle5 ({(3 : Fin 5), (4 : Fin 5)} : Set (Fin 5))).det = 4 := by
  have hc := constantCoeff_det_iwasawaMatrix (cycle5TowerAdj 2 (trivialVoltage 2 cycle5))
  rw [det_iwasawaMatrix_cycle5Adj, map_ofNat] at hc
  exact Int.cast_injective
    (show ((unramifiedLaplacian cycle5 ({(3 : Fin 5), (4 : Fin 5)} : Set (Fin 5))).det : ℤ_[2]) =
      ((4 : ℤ) : ℤ_[2]) by simpa [cycle5TowerAdj] using hc.symm)

/-- For `C_5` with adjacent ramification `{3, 4}`, `segmentalForestCount = 4`. -/
theorem segmentalForestCount_cycle5Adj :
    segmentalForestCount cycle5 ({(3 : Fin 5), (4 : Fin 5)} : Set (Fin 5)) = 4 := by
  have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian cycle5
    (by decide : (3 : Fin 5) ≠ 4) cycle5_connected
  rw [det_unramifiedLaplacian_cycle5Adj] at h; omega

/-- Gauge isomorphism showing every branched tower on `(C_5, {3, 4})` is layerwise isomorphic to
the trivial-voltage tower (Section 3.3, Q1). -/
noncomputable def cycle5AdjLayerIsoTrivial (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) (n : ℕ) :
    SerreGraphIso ((cycle5TowerAdj p (trivialVoltage p cycle5)).layerGraph n)
      ((cycle5TowerAdj p α).layerGraph n) := by
  let v := ((cycle5TowerAdj p α).layerVoltage n).1
  let g : Fin 5 → Multiplicative (ZMod (p ^ n)) :=
    ![1, v (0, false), v (0, false) * v (1, false), 1, 1]
  let δ : Fin 5 × Bool → Multiplicative (ZMod (p ^ n)) := fun ⟨i, b⟩ ↦
    match i.1, b with
    | 0, false => 1 | 0, true => v (0, false)
    | 1, false => v (0, false) | 1, true => v (0, false) * v (1, false)
    | 2, false => v (0, false) * v (1, false)
    | 2, true => v (0, false) * v (1, false) * v (2, false)
    | 3, false => 1 | 3, true => v (3, false)
    | 4, false => (v (4, false))⁻¹ | _, _ => 1
  have hinv : ∀ i : Fin 5,
      (padicQuotientProj p n) (α.1 (i, true)) = ((padicQuotientProj p n) (α.1 (i, false)))⁻¹ :=
    fun i ↦ by rw [← map_inv, show (α.1 (i, false))⁻¹ = α.1 (i, true) from (α.2 (i, false)).symm]
  refine layerIsoTrivialOfGauge cycle5 {3, 4} (fun _ ↦ 0) (fun _ ↦ 0)
    (trivialVoltage p cycle5) α (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) n g δ ?_ ?_
  · rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [δ, v, hinv, mul_assoc]
  · rintro ⟨i, b⟩ hs; fin_cases i <;> cases b <;> simp [δ, g] at hs ⊢

private lemma spanningTreeCount_cycle5_of_pair (p : ℕ) [Fact p.Prime]
    {a b : Fin 5} (hab : a ≠ b) (ha : a ∈ ({a, b} : Set (Fin 5))) (detVal : ℕ)
    (hdet : (unramifiedLaplacian cycle5 ({a, b} : Set (Fin 5))).det = detVal)
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) (n : ℕ)
    (hiso : SerreGraphIso
      (({ base := cycle5, ramified := ({a, b} : Set (Fin 5)),
          inertiaLevel := fun _ ↦ 0, voltage := trivialVoltage p cycle5 } :
        BranchedTower p).layerGraph n)
      (({ base := cycle5, ramified := ({a, b} : Set (Fin 5)),
          inertiaLevel := fun _ ↦ 0, voltage := α } :
        BranchedTower p).layerGraph n)) :
    (({ base := cycle5, ramified := ({a, b} : Set (Fin 5)),
          inertiaLevel := fun _ ↦ 0, voltage := α } :
        BranchedTower p).layerGraph n).toGraph.spanningTreeCount =
      5 * p ^ n * detVal ^ (p ^ n - 1) := by
  let T₀ : BranchedTower p :=
    { base := cycle5, ramified := ({a, b} : Set (Fin 5)),
      inertiaLevel := fun _ ↦ 0, voltage := trivialVoltage p cycle5 }
  rw [← spanningTreeCount_congr_iso hiso]
  have htriv := spanningTreeCount_layerGraph_of_trivial_voltage T₀ cycle5_connected ⟨a, ha⟩
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) n
  have hcard : Nat.card T₀.ramified = 2 := by
    change Nat.card ({a, b} : Set (Fin 5)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair hab]
  rw [hcard, show 2 - 1 = 1 from rfl, mul_one] at htriv
  have hcast : (((T₀.layerGraph n).toGraph.spanningTreeCount : ℕ) : ℤ) =
      ((5 * p ^ n * detVal ^ (p ^ n - 1) : ℕ) : ℤ) := by
    rw [htriv, cycle5_spanningTreeCount]
    convert congrArg (fun x : ℤ ↦ (p : ℤ) ^ n * 5 * x ^ (p ^ n - 1)) hdet using 2
    · push_cast; ring
  exact Int.ofNat.inj hcast

/-- For any voltage assignment on `C_5` with adjacent totally ramified vertices `{3, 4}`,
`κ(X_n) = 5 * p ^ n * 4 ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_cycle5Adj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) (n : ℕ) :
    ((cycle5TowerAdj p α).layerGraph n).toGraph.spanningTreeCount =
      5 * p ^ n * 4 ^ (p ^ n - 1) :=
  spanningTreeCount_cycle5_of_pair p (by decide : (3 : Fin 5) ≠ 4) (Or.inl rfl) 4
    det_unramifiedLaplacian_cycle5Adj α n (cycle5AdjLayerIsoTrivial p α n)

/-- For any voltage assignment on `C_5` with non-adjacent ramification `{1, 4}`,
`det(iwasawaMatrix) = 6`. -/
theorem det_iwasawaMatrix_cycle5Nonadj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) :
    (iwasawaMatrix (cycle5TowerNonadj p α)).det = 6 := by
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix (cycle5TowerNonadj p α)]
  let f : Fin 3 → Fin 5 := ![0, 2, 3]
  let e : Fin 3 ≃ {v : Fin 5 // v ∉ (cycle5TowerNonadj p α).ramified} :=
    ⟨fun i ↦ ⟨f i, by
        rintro (h | h) <;> have h' := congrArg Fin.val h <;> fin_cases i <;> simp [f] at h'⟩,
     fun ⟨v, hv⟩ ↦ ⟨if v.1 = 0 then 0 else if v.1 = 2 then 1 else 2, by split_ifs <;> omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨v, hv⟩ ↦ by
       have h1 : v.1 ≠ 1 := fun h ↦ hv (Or.inl (Fin.ext h))
       have h4 : v.1 ≠ 4 := fun h ↦ hv (Or.inr (Fin.ext h))
       ext; fin_cases v <;> simp_all [f]⟩
  let u₂ := padicGroupToPowerSeries p (α.1 (2, false))
  let u₂' := padicGroupToPowerSeries p (α.1 (2, true))
  have hmat : (iwasawaUnramifiedMatrix (cycle5TowerNonadj p α)).submatrix e e =
      !![2, 0, 0; 0, 2, -u₂'; 0, -u₂, 2] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.submatrix_apply, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
      ramifiedVoltageAdj_apply_of_notMem _ _ (e j).2]
    have hD : ramifiedValencyMatrix (cycle5TowerNonadj p α) (e i).1 (e j).1 =
        if i = j then 2 else 0 := by
      rw [ramifiedValencyMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [(e i).2, cycle5TowerNonadj, valency_cycle5]
      · simp [hij, show (e i).1 ≠ (e j).1 from fun h ↦ hij (e.injective (Subtype.ext h))]
    rw [hD]
    change (if i = j then (2 : ℤ_[p]⟦X⟧) else 0) -
        ∑ d ∈ (incidentDarts cycle5 (e j).1).filter (fun d ↦ cycle5.tgt d = (e i).1),
          padicGroupToPowerSeries p (α.1 d) = _
    rw [incidentDarts_filter_mkFinGraph, cycle5_filter_eq]
    fin_cases i <;> fin_cases j <;> simp [e, f, u₂, u₂']
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_three]
  have h2 : u₂ * u₂' = 1 := padicGroupToPowerSeries_rev_mul α (2, false)
  calc
    (2 : ℤ_[p]⟦X⟧) * 2 * 2 - 2 * (-u₂') * (-u₂) - 0 * 0 * 2 + 0 * (-u₂') * 0 +
        0 * 0 * (-u₂) - 0 * 2 * 0
      = 8 - 2 * (u₂ * u₂') := by ring
    _ = 6 := by rw [h2]; norm_num

/-- For any voltage assignment on `C_5` with non-adjacent ramification `{1, 4}`,
`det(modifiedIwasawaMatrix) = 6 * X ^ 2`. -/
theorem det_modifiedIwasawaMatrix_cycle5Nonadj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) :
    (modifiedIwasawaMatrix (cycle5TowerNonadj p α)).det = 6 * (PowerSeries.X : ℤ_[p]⟦X⟧) ^ 2 := by
  have hcard : Nat.card (cycle5TowerNonadj p α).ramified = 2 := by
    change Nat.card ({(1 : Fin 5), (4 : Fin 5)} : Set (Fin 5)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (1 : Fin 5) ≠ 4)]
  rw [det_modifiedIwasawaMatrix_eq_X_pow_mul (cycle5TowerNonadj p α), hcard,
    det_iwasawaMatrix_cycle5Nonadj, mul_comm]

/-- For `C_5` with non-adjacent ramification `{1, 4}`, `det(unramifiedLaplacian) = 6`. -/
theorem det_unramifiedLaplacian_cycle5Nonadj :
    (unramifiedLaplacian cycle5 ({(1 : Fin 5), (4 : Fin 5)} : Set (Fin 5))).det = 6 := by
  have hc := constantCoeff_det_iwasawaMatrix (cycle5TowerNonadj 2 (trivialVoltage 2 cycle5))
  rw [det_iwasawaMatrix_cycle5Nonadj, map_ofNat] at hc
  exact Int.cast_injective
    (show ((unramifiedLaplacian cycle5 ({(1 : Fin 5), (4 : Fin 5)} : Set (Fin 5))).det : ℤ_[2]) =
      ((6 : ℤ) : ℤ_[2]) by simpa [cycle5TowerNonadj] using hc.symm)

/-- For `C_5` with non-adjacent ramification `{1, 4}`, `segmentalForestCount = 6`. -/
theorem segmentalForestCount_cycle5Nonadj :
    segmentalForestCount cycle5 ({(1 : Fin 5), (4 : Fin 5)} : Set (Fin 5)) = 6 := by
  have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian cycle5
    (by decide : (1 : Fin 5) ≠ 4) cycle5_connected
  rw [det_unramifiedLaplacian_cycle5Nonadj] at h; omega

/-- Gauge isomorphism showing every branched tower on `(C_5, {1, 4})` is layerwise isomorphic to
the trivial-voltage tower. -/
noncomputable def cycle5NonadjLayerIsoTrivial (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) (n : ℕ) :
    SerreGraphIso ((cycle5TowerNonadj p (trivialVoltage p cycle5)).layerGraph n)
      ((cycle5TowerNonadj p α).layerGraph n) := by
  let v := ((cycle5TowerNonadj p α).layerVoltage n).1
  let g : Fin 5 → Multiplicative (ZMod (p ^ n)) := ![1, 1, 1, v (2, false), 1]
  let δ : Fin 5 × Bool → Multiplicative (ZMod (p ^ n)) := fun ⟨i, b⟩ ↦
    match i.1, b with
    | 0, false => 1 | 0, true => v (0, false)
    | 1, false => (v (1, false))⁻¹ | 1, true => 1
    | 2, false => 1 | 2, true => v (2, false)
    | 3, false => v (2, false) | 3, true => v (2, false) * v (3, false)
    | 4, false => (v (4, false))⁻¹ | _, _ => 1
  have hinv : ∀ i : Fin 5,
      (padicQuotientProj p n) (α.1 (i, true)) = ((padicQuotientProj p n) (α.1 (i, false)))⁻¹ :=
    fun i ↦ by rw [← map_inv, show (α.1 (i, false))⁻¹ = α.1 (i, true) from (α.2 (i, false)).symm]
  refine layerIsoTrivialOfGauge cycle5 {1, 4} (fun _ ↦ 0) (fun _ ↦ 0)
    (trivialVoltage p cycle5) α (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) n g δ ?_ ?_
  · rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [δ, v, hinv, mul_assoc]
  · rintro ⟨i, b⟩ hs; fin_cases i <;> cases b <;> simp [δ, g] at hs ⊢

/-- For any voltage assignment on `C_5` with non-adjacent totally ramified vertices `{1, 4}`,
`κ(X_n) = 5 * p ^ n * 6 ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_cycle5Nonadj (p : ℕ) [Fact p.Prime]
    (α : VoltageAssignment cycle5 (Multiplicative ℤ_[p])) (n : ℕ) :
    ((cycle5TowerNonadj p α).layerGraph n).toGraph.spanningTreeCount =
      5 * p ^ n * 6 ^ (p ^ n - 1) :=
  spanningTreeCount_cycle5_of_pair p (by decide : (1 : Fin 5) ≠ 4) (Or.inl rfl) 6
    det_unramifiedLaplacian_cycle5Nonadj α n (cycle5NonadjLayerIsoTrivial p α n)

private lemma muInvariant_mul_prime_natCast_X_sq (p q : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ q) :
    (((p * q : ℕ) : ℤ_[p]⟦X⟧) * PowerSeries.X ^ 2).muInvariant = 1 := by
  rw [muInvariant_natCast_mul_X_pow, Nat.cast_mul, AddValuation.map_mul,
    padicInt_addVal_prime p, padicInt_addVal_natCast_eq_zero hnd, add_zero]

/-- Moving the ramified pair on `C_5` from `{3, 4}` to `{1, 4}` changes both the modified Iwasawa
determinant and its `μ`-invariant at `p = 2` (`μ = 2` vs `μ = 1`) and `p = 3` (`μ = 0` vs
`μ = 1`). -/
theorem cycle5_ramification_changes_invariants :
    (modifiedIwasawaMatrix (cycle5TowerAdj 2 (trivialVoltage 2 cycle5))).det ≠
        (modifiedIwasawaMatrix (cycle5TowerNonadj 2 (trivialVoltage 2 cycle5))).det ∧
      (modifiedIwasawaMatrix (cycle5TowerAdj 2 (trivialVoltage 2 cycle5))).det.muInvariant = 2 ∧
      (modifiedIwasawaMatrix (cycle5TowerNonadj 2 (trivialVoltage 2 cycle5))).det.muInvariant = 1 ∧
      (modifiedIwasawaMatrix (cycle5TowerAdj 3 (trivialVoltage 3 cycle5))).det ≠
        (modifiedIwasawaMatrix (cycle5TowerNonadj 3 (trivialVoltage 3 cycle5))).det ∧
      (modifiedIwasawaMatrix (cycle5TowerAdj 3 (trivialVoltage 3 cycle5))).det.muInvariant = 0 ∧
      (modifiedIwasawaMatrix (cycle5TowerNonadj 3 (trivialVoltage 3 cycle5))).det.muInvariant =
        1 := by
  have h2a := det_modifiedIwasawaMatrix_cycle5Adj 2 (trivialVoltage 2 cycle5)
  have h2b := det_modifiedIwasawaMatrix_cycle5Nonadj 2 (trivialVoltage 2 cycle5)
  have h3a := det_modifiedIwasawaMatrix_cycle5Adj 3 (trivialVoltage 3 cycle5)
  have h3b := det_modifiedIwasawaMatrix_cycle5Nonadj 3 (trivialVoltage 3 cycle5)
  have hmu2a : (4 * PowerSeries.X ^ 2 : ℤ_[2]⟦X⟧).muInvariant = 2 := by
    rw [show (4 : ℤ_[2]⟦X⟧) = ((4 : ℕ) : ℤ_[2]⟦X⟧) by norm_num, muInvariant_natCast_mul_X_pow,
      show ((4 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) by norm_num,
      AddValuation.map_mul, padicInt_addVal_prime 2]; rfl
  have hmu2b : (6 * PowerSeries.X ^ 2 : ℤ_[2]⟦X⟧).muInvariant = 1 :=
    muInvariant_mul_prime_natCast_X_sq 2 3 (by decide)
  have hmu3a : (4 * PowerSeries.X ^ 2 : ℤ_[3]⟦X⟧).muInvariant = 0 := by
    rw [show (4 : ℤ_[3]⟦X⟧) = ((4 : ℕ) : ℤ_[3]⟦X⟧) by norm_num, muInvariant_natCast_mul_X_pow,
      padicInt_addVal_natCast_eq_zero (by decide)]
  have hmu3b : (6 * PowerSeries.X ^ 2 : ℤ_[3]⟦X⟧).muInvariant = 1 :=
    muInvariant_mul_prime_natCast_X_sq 3 2 (by decide)
  rw [h2a, h2b, h3a, h3b]
  refine ⟨fun h ↦ by rw [h, hmu2b] at hmu2a; exact absurd hmu2a (by decide), hmu2a, hmu2b,
    fun h ↦ by rw [h, hmu3b] at hmu3a; exact absurd hmu3a (by decide), hmu3a, hmu3b⟩

end Cycle5MotivatingExample

end Papers.arxiv_2508_15677
