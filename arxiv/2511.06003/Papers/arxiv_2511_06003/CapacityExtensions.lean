module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06003.CapacityConverse

import Mathlib.Tactic

/-!
# Byzantine Error-Correctability Equivalence and Non-Uniform Row-Height Converses

Extends `Papers.arxiv_2511_06003.CapacityConverse` with:

* **$B$-Byzantine Error-Correctability Equivalence** (`LinearPIRQuery.IsByzantineCorrectable`,
  `LinearPIRQuery.isByzantineCorrectable_iff_forall_subset_correctness`,
  `byzantine_downloadRate_le_byzantineCapacity_of_isByzantineCorrectable`,
  `forall_byzantine_downloadRate_eq_byzantineCapacity_iff_of_isByzantineCorrectable`,
  `forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal_of_isByzantineCorrectable`):
  proves over any field $K$ that existence of an arbitrary (even non-linear) $B$-Byzantine decoder
  across $S + 2B$ servers is equivalent to linear correctness on every $S$-server subset.
* **General Non-Uniform Per-Server Row-Height Converses (`ℓ : Fin N → ℕ`)**
  (`downloadRate_le_colludingCapacity_nonuniform`,
  `forall_downloadRate_eq_colludingCapacity_iff_nonuniform`,
  `downloadRate_le_robustCapacity_nonuniform`,
  `forall_downloadRate_eq_robustCapacity_iff_nonuniform`,
  `robust_subset_downloadRate_le_robustCapacity_nonuniform`,
  `robust_full_downloadRate_le_robustCapacity_nonuniform`,
  `forall_robust_subset_downloadRate_eq_robustCapacity_iff_nonuniform`,
  `forall_robust_subset_downloadRate_eq_robustCapacity_iff_literal_nonuniform`,
  `byzantine_downloadRate_le_byzantineCapacity_nonuniform`,
  `forall_byzantine_downloadRate_eq_byzantineCapacity_iff_nonuniform`,
  `forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal_nonuniform`, and
  `byzantine_downloadRate_eq_capacity_iff_literal_nonuniform_of_isByzantineCorrectable`):
  lifts the uniform-height (`fun _ ↦ Lq`) converses and repaired / literal Theorem 3 ($U > 0$,
  $B > 0$) capacity-rank characterizations to arbitrary dependent per-server query heights
  `ℓ : Fin N → ℕ` via zero-row padding (`padToUniformHeight`).
-/

public section

namespace Papers.arxiv_2511_06003

open Matrix InformationTheory
open scoped BigOperators ENNReal

/-! ## $B$-Byzantine Error-Correctability Equivalence -/

section ByzantineCorrectability

/-- A linear PIR query realization $Q$ across $S + 2B$ servers is
**$B$-Byzantine error-correctable** for desired message $m$ if there exists an arbitrary
(not necessarily linear) decoding function `dec` that recovers $W_m$ whenever at most $B$ servers
return arbitrarily corrupted answers. -/
@[expose] def LinearPIRQuery.IsByzantineCorrectable (S B : ℕ)
    {M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {R : Type*} [CommSemiring R]
    (Q : LinearPIRQuery (S + 2 * B) M Lw ℓ R) (m : Fin M) : Prop :=
  ∃ dec : (LinearPIRQuery.StackedRow (S + 2 * B) ℓ → R) → (Fin Lw → R),
    ∀ (W : Fin M → Fin Lw → R) (E : Finset (Fin (S + 2 * B))), E.card ≤ B →
      ∀ (y : LinearPIRQuery.StackedRow (S + 2 * B) ℓ → R),
        (∀ j : Fin (S + 2 * B), j ∉ E → ∀ r : Fin (ℓ j), y ⟨j, r⟩ = Q.serverResponse j W r) →
        dec y = W m

/-- **Equivalence of $B$-Byzantine Error-Correctability and $S$-Subset Linear Correctness**:
Over a field $K$, a linear PIR query realization $Q$ across $S + 2B$ servers admits an arbitrary
(even non-linear) $B$-Byzantine decoder for $W_m$ if and only if every $S$-server restriction
`Q.restrictServersDep e` satisfies the Theorem 1 linear correctness condition. -/
theorem LinearPIRQuery.isByzantineCorrectable_iff_forall_subset_correctness
    {S B M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {K : Type*} [Field K]
    (Q : LinearPIRQuery (S + 2 * B) M Lw ℓ K) (m : Fin M) :
    Q.IsByzantineCorrectable S B m ↔
      ∀ (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
        (Q.restrictServersDep e).SatisfiesCorrectnessCondition m := by
  classical
  constructor
  · rintro ⟨dec, hdec⟩ κ e
    let Qκ := Q.restrictServersDep e
    have hker0 : ∀ W : Fin M → Fin Lw → K, Qκ.stackedResponse W = 0 → W m = 0 := by
      intro W hW
      have hκ_zero : ∀ j ∈ κ, ∀ r : Fin (ℓ j), Q.serverResponse j W r = 0 := by
        intro j hj r
        let i := e.symm ⟨j, hj⟩
        have hi : (e i).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
        have hsrv : Qκ.serverResponse i W (Fin.cast (congrArg ℓ hi.symm) r) =
            Q.serverResponse j W r := by
          have heq : ∀ (j' : Fin (S + 2 * B)) (hj' : j' = j),
              Q.serverResponse j' W (Fin.cast (congrArg ℓ hj'.symm) r) =
                Q.serverResponse j W r := by
            rintro j' rfl; rfl
          exact heq (e i).1 hi
        have h := congr_fun hW ⟨i, Fin.cast (congrArg ℓ hi.symm) r⟩
        exact hsrv.symm.trans h
      have hκ_card : κ.card = S := by
        rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin S)
      have hκc_card : (κᶜ : Finset (Fin (S + 2 * B))).card = 2 * B := by
        rw [Finset.card_compl, Fintype.card_fin, hκ_card]; omega
      obtain ⟨E₁, hE₁_sub, hE₁_card⟩ := Finset.exists_subset_card_eq (by omega : B ≤ κᶜ.card)
      let E₂ := κᶜ \ E₁
      have hE₂_card : E₂.card ≤ B := by
        rw [Finset.card_sdiff_of_subset hE₁_sub, hκc_card, hE₁_card]; omega
      let y : LinearPIRQuery.StackedRow (S + 2 * B) ℓ → K :=
        fun ⟨j, r⟩ ↦ if j ∈ E₁ then Q.serverResponse j W r else 0
      have hyW : ∀ j, j ∉ E₂ → ∀ r, y ⟨j, r⟩ = Q.serverResponse j W r := by
        intro j hjE₂ r
        by_cases hjE₁ : j ∈ E₁
        · simp [y, hjE₁]
        · have hjκ : j ∈ κ := by
            by_contra hjc
            exact hjE₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hjc, hjE₁⟩)
          simp [y, hjE₁, hκ_zero j hjκ r]
      have hy0 : ∀ j, j ∉ E₁ → ∀ r, y ⟨j, r⟩ = Q.serverResponse j 0 r := by
        intro j hjE₁ r
        have hsrv0 : Q.serverResponse j 0 = 0 := by
          change Q.serverMatrix j *ᵥ LinearPIRQuery.flattenMessages 0 = 0
          have hfl :
              LinearPIRQuery.flattenMessages (M := M) (Lw := Lw) (0 : Fin M → Fin Lw → K) = 0 :=
            rfl
          rw [hfl, Matrix.mulVec_zero]
        simp [y, hjE₁, hsrv0]
      have h1 : dec y = W m := hdec W E₂ hE₂_card y hyW
      have h2 : dec y = (0 : Fin M → Fin Lw → K) m := hdec 0 E₁ hE₁_card.le y hy0
      exact h1.symm.trans h2
    let A := Qκ.stackedMatrix
    let T : Matrix (Fin Lw) (LinearPIRQuery.MessageCol M Lw) K := targetBlockMatrix m
    have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker T.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      let W : Fin M → Fin Lw → K := fun k c ↦ v (k, c)
      have hv_eq : LinearPIRQuery.flattenMessages W = v := by ext ⟨k, c⟩; rfl
      have hresp0 : Qκ.stackedResponse W = 0 := by
        rw [LinearPIRQuery.stackedResponse_def, hv_eq]; exact hv
      have hWm0 := hker0 W hresp0
      change T *ᵥ v = 0
      rw [← hv_eq, targetBlockMatrix_mulVec_flattenMessages]; exact hWm0
    let V := LinearMap.range A.mulVecLin
    obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
    let proj := V.projectionOnto V' hcompl
    let b := Module.Basis.ofVectorSpace K V
    let pre (i) : LinearPIRQuery.MessageCol M Lw → K :=
      (LinearMap.mem_range.mp (b i).2).choose
    have hpre (i) : A.mulVecLin (pre i) = (b i : LinearPIRQuery.StackedRow S _ → K) :=
      (LinearMap.mem_range.mp (b i).2).choose_spec
    let s : V →ₗ[K] (LinearPIRQuery.MessageCol M Lw → K) := b.constr K pre
    have hs (u : V) : A.mulVecLin (s u) = (u : LinearPIRQuery.StackedRow S _ → K) := by
      have hcomp : A.mulVecLin.comp s = V.subtype := by
        refine b.ext fun i ↦ ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype]
        rw [show s (b i) = pre i from b.constr_basis K pre i, hpre i]
      exact congr_fun (congr_arg DFunLike.coe hcomp) u
    let D_lin : (LinearPIRQuery.StackedRow S _ → K) →ₗ[K] (Fin Lw → K) :=
      T.mulVecLin.comp (s.comp proj)
    let Dm : Matrix (Fin Lw) (LinearPIRQuery.StackedRow S _) K :=
      Matrix.of fun r jr ↦ D_lin (Pi.single jr 1) r
    rw [Qκ.satisfiesCorrectnessCondition_iff]
    refine ⟨Dm, ?_⟩
    have hD_mulVec (y : LinearPIRQuery.StackedRow S _ → K) : Dm *ᵥ y = D_lin y := by
      ext r
      rw [Matrix.mulVec, dotProduct]
      have hy : y = ∑ jr, y jr • Pi.single jr (1 : K) := by
        ext jr'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Dm,
        Matrix.of_apply, mul_comm]
    ext r kc
    have hcol : (Dm * A) *ᵥ Pi.single kc (1 : K) = T *ᵥ Pi.single kc (1 : K) := by
      rw [← Matrix.mulVec_mulVec, hD_mulVec]
      let u := s (proj (A.mulVecLin (Pi.single kc 1)))
      let vA : V := ⟨A.mulVecLin (Pi.single kc 1), ⟨Pi.single kc 1, rfl⟩⟩
      have hproj : proj (A.mulVecLin (Pi.single kc 1)) = vA :=
        V.projectionOnto_apply_left hcompl vA
      have hAu : A.mulVecLin u = A.mulVecLin (Pi.single kc 1) := by
        exact (hs (proj (A.mulVecLin (Pi.single kc 1)))).trans (congrArg Subtype.val hproj)
      have hsub_ker : u - Pi.single kc 1 ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker, map_sub, hAu, sub_self]
      have hTu : T.mulVecLin u = T.mulVecLin (Pi.single kc 1) :=
        sub_eq_zero.mp (map_sub T.mulVecLin u (Pi.single kc 1) ▸ hker_le hsub_ker)
      exact hTu
    have hr := congr_fun hcol r
    dsimp [A, T] at hr
    simpa [Matrix.mulVec_single, mul_one] using hr
  · intro hsub
    let Valid (y : LinearPIRQuery.StackedRow (S + 2 * B) ℓ → K) (w : Fin Lw → K) : Prop :=
      ∃ (W : Fin M → Fin Lw → K) (E : Finset (Fin (S + 2 * B))), E.card ≤ B ∧
        (∀ j, j ∉ E → ∀ r, y ⟨j, r⟩ = Q.serverResponse j W r) ∧ W m = w
    refine ⟨fun y ↦ if h : ∃ w, Valid y w then h.choose else 0, ?_⟩
    intro W E hE y hy
    have hex : ∃ w, Valid y w := ⟨W m, W, E, hE, hy, rfl⟩
    simp only [hex, ↓reduceDIte]
    rcases hex.choose_spec with ⟨W', E', hE', hy', hW'⟩
    have hEE'_card : (E ∪ E').card ≤ 2 * B :=
      (Finset.card_union_le E E').trans (by omega)
    have hcompl_card : S ≤ (E ∪ E')ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨κ, hκ_sub, hκ_card⟩ := Finset.exists_subset_card_eq hcompl_card
    let e : Fin S ≃ κ :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ_card, Fintype.card_fin])).symm
    have hresp_eq : (Q.restrictServersDep e).stackedResponse W =
        (Q.restrictServersDep e).stackedResponse W' := by
      ext ⟨j', r⟩
      have hj_not : (e j').1 ∉ E ∪ E' := Finset.mem_compl.mp (hκ_sub (e j').2)
      have hjE : (e j').1 ∉ E := fun h ↦ hj_not (Finset.mem_union_left E' h)
      have hjE' : (e j').1 ∉ E' := fun h ↦ hj_not (Finset.mem_union_right E h)
      change Q.serverResponse (e j').1 W r = Q.serverResponse (e j').1 W' r
      exact (hy (e j').1 hjE r).symm.trans (hy' (e j').1 hjE' r)
    obtain ⟨D, hD⟩ := ((Q.restrictServersDep e).exists_correctDecoder_iff m).mpr (hsub κ e)
    calc hex.choose = W' m := hW'.symm
      _ = D *ᵥ (Q.restrictServersDep e).stackedResponse W' := (hD W').symm
      _ = D *ᵥ (Q.restrictServersDep e).stackedResponse W := by rw [hresp_eq]
      _ = W m := hD W

private lemma restrictServers_eq_restrictServersDep {N S M Lw Lq : ℕ} {R : Type*}
    (Q : LinearPIRQuery N M Lw (fun _ ↦ Lq) R) {κ : Finset (Fin N)} (e : Fin S ≃ κ) :
    Q.restrictServers e = Q.restrictServersDep e := rfl

/-- **Byzantine PIR Download Rate Upper Bound under $B$-Byzantine Error-Correctability**. -/
theorem byzantine_downloadRate_le_byzantineCapacity_of_isByzantineCorrectable
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hbyz : ∀ m f, (Q m f).IsByzantineCorrectable S B m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) ≤ byzantineCapacity S B M :=
  byzantine_downloadRate_le_byzantineCapacity hS hM hLw Q
    (fun m' f κ e ↦ (restrictServers_eq_restrictServersDep (Q m' f) e) ▸
      ((Q m' f).isByzantineCorrectable_iff_forall_subset_correctness m').mp (hbyz m' f) κ e)
    hpriv m

/-- **Repaired Theorem 3 (Byzantine PIR) under $B$-Byzantine Error-Correctability**. -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff_of_isByzantineCorrectable
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hbyz : ∀ m f, (Q m f).IsByzantineCorrectable S B m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedByzantineCapacityRankCondition m :=
  forall_byzantine_downloadRate_eq_byzantineCapacity_iff hS hM hLw Q
    (fun m' f κ e ↦ (restrictServers_eq_restrictServersDep (Q m' f) e) ▸
      ((Q m' f).isByzantineCorrectable_iff_forall_subset_correctness m').mp (hbyz m' f) κ e)
    hpriv

/-- **Literal Theorem 3 (Byzantine PIR) under $B$-Byzantine Error-Correctability (`0 < B`)**. -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal_of_isByzantineCorrectable
    {S B M Lw Lq : ℕ} {F K : Type*} [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hB : 0 < B) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw (fun _ ↦ Lq) K)
    (hbyz : ∀ m f, (Q m f).IsByzantineCorrectable S B m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesByzantineCapacityRankCondition m :=
  forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal hS hB hM hLw Q
    (fun m' f κ e ↦ (restrictServers_eq_restrictServersDep (Q m' f) e) ▸
      ((Q m' f).isByzantineCorrectable_iff_forall_subset_correctness m').mp (hbyz m' f) κ e)
    hpriv

end ByzantineCorrectability

/-! ## General Non-Uniform Per-Server Row-Height Generalizations (`ℓ : Fin N → ℕ`) -/

section NonUniformRowHeights

private lemma card_feasibleFactors_padToUniformHeight_eq {N T M Lw Lq : ℕ} {ℓ : Fin N → ℕ}
    {F K : Type*} [Fintype F] [Zero K] [DecidableEq K]
    (hLq : ∀ j, ℓ j ≤ Lq) (Q : Fin M → F → LinearPIRQuery N M Lw ℓ K)
    (hpriv : ∀ T_set : Finset (Fin N), T_set.card = T →
      ∀ (m m' : Fin M) (qT : ∀ j : T_set, Fin M → Matrix (Fin (ℓ j.1)) (Fin Lw) K),
        (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m f).block j.1) = qT).card =
          (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m' f).block j.1) = qT).card)
    (T_set : Finset (Fin N)) (hT : T_set.card = T) (m m' : Fin M)
    (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)) :
    (feasibleFactors (linearQueryConstructor fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq)
      m T_set qT).card =
    (feasibleFactors (linearQueryConstructor fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq)
      m' T_set qT).card := by
  classical
  by_cases hzero : ∀ (j : T_set) (k : Fin M) (r : Fin Lq) (c : Fin Lw),
      ¬((r : ℕ) < ℓ j.1) → qT j k r c = 0
  · let qT' : ∀ j : T_set, Fin M → Matrix (Fin (ℓ j.1)) (Fin Lw) K :=
      fun j k ↦ Matrix.of fun r c ↦ qT j k (Fin.castLE (hLq j.1) r) c
    have hfilt (m₀ : Fin M) :
        feasibleFactors (linearQueryConstructor fun m₁ f ↦ (Q m₁ f).padToUniformHeight Lq hLq)
          m₀ T_set qT =
        Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m₀ f).block j.1) = qT' := by
      ext f
      simp only [mem_feasibleFactors_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; ext j k r c
        have hrc := congr_fun (congr_fun (congr_fun (congr_fun h j) k) (Fin.castLE (hLq j.1) r)) c
        simpa [qT', Fin.is_lt] using hrc
      · intro h; ext j k r c
        by_cases hr : (r : ℕ) < ℓ j.1
        · have hrc := congr_fun (congr_fun (congr_fun (congr_fun h j) k) ⟨r, hr⟩) c
          simpa [qT', hr] using hrc
        · simp [hr, hzero j k r c hr]
    rw [hfilt m, hfilt m']
    exact hpriv T_set hT m m' qT'
  · have hempty (m₀ : Fin M) :
        feasibleFactors (linearQueryConstructor fun m₁ f ↦ (Q m₁ f).padToUniformHeight Lq hLq)
          m₀ T_set qT = ∅ := by
      ext f
      simp only [mem_feasibleFactors_iff, Finset.notMem_empty, iff_false]
      intro h
      apply hzero
      intro j k r c hr
      have hrc := congr_fun (congr_fun (congr_fun (congr_fun h j) k) r) c
      simpa [hr] using hrc.symm
    rw [hempty m, hempty m']

private lemma card_feasibleFactorsSingle_padToUniformHeight_eq {N M Lw Lq : ℕ} {ℓ : Fin N → ℕ}
    {F K : Type*} [Fintype F] [Zero K] [DecidableEq K]
    (hLq : ∀ j, ℓ j ≤ Lq) (Q : Fin M → F → LinearPIRQuery N M Lw ℓ K)
    (hpriv : ∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K) :
    (feasibleFactorsSingle (linearQueryConstructor fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq)
      m j qj).card =
    (feasibleFactorsSingle (linearQueryConstructor fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq)
      m' j qj).card := by
  classical
  by_cases hzero : ∀ (k : Fin M) (r : Fin Lq) (c : Fin Lw), ¬((r : ℕ) < ℓ j) → qj k r c = 0
  · let qj' : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K :=
      fun k ↦ Matrix.of fun r c ↦ qj k (Fin.castLE (hLq j) r) c
    have hfilt (m₀ : Fin M) :
        feasibleFactorsSingle
          (linearQueryConstructor fun m₁ f ↦ (Q m₁ f).padToUniformHeight Lq hLq) m₀ j qj =
        Finset.univ.filter fun f : F ↦ (Q m₀ f).block j = qj' := by
      ext f
      simp only [mem_feasibleFactorsSingle_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; ext k r c
        have hrc := congr_fun (congr_fun (congr_fun h k) (Fin.castLE (hLq j) r)) c
        simpa [qj', Fin.is_lt] using hrc
      · intro h; ext k r c
        by_cases hr : (r : ℕ) < ℓ j
        · have hrc := congr_fun (congr_fun (congr_fun h k) ⟨r, hr⟩) c
          simpa [qj', hr] using hrc
        · simp [hr, hzero k r c hr]
    rw [hfilt m, hfilt m']
    exact hpriv j m m' qj'
  · have hempty (m₀ : Fin M) :
        feasibleFactorsSingle
          (linearQueryConstructor fun m₁ f ↦ (Q m₁ f).padToUniformHeight Lq hLq) m₀ j qj = ∅ := by
      ext f
      simp only [mem_feasibleFactorsSingle_iff, Finset.notMem_empty, iff_false]
      intro h
      apply hzero
      intro k r c hr
      have hrc := congr_fun (congr_fun (congr_fun h k) r) c
      simpa [hr] using hrc.symm
    rw [hempty m, hempty m']

/-- **Non-Uniform Height Sun–Jafar Linear PIR Converse** (generalizing
`downloadRate_le_colludingCapacity` to arbitrary per-server query heights `ℓ : Fin S → ℕ`). -/
theorem downloadRate_le_colludingCapacity_nonuniform
    {S T M Lw : ℕ} {ℓ : Fin S → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw ℓ K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : ∀ j : T_set, Fin M → Matrix (Fin (ℓ j.1)) (Fin Lw) K),
        (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m f).block j.1) = qT).card =
          (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m' f).block j.1) = qT).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) ≤ colludingCapacity S T M := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hle := downloadRate_le_colludingCapacity hM hT hTS hLw Qpad
    (fun m₀ f ↦ ((Q m₀ f).padToUniformHeight_satisfiesCorrectnessCondition_iff Lq hLq m₀).mpr
      (hcorr m₀ f))
    (card_feasibleFactors_padToUniformHeight_eq hLq Q hpriv) m
  dsimp only [Qpad] at hle
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight] using hle

/-- **Non-Uniform Height Repaired Theorem 5** (generalizing
`forall_downloadRate_eq_colludingCapacity_iff` to arbitrary `ℓ : Fin S → ℕ`). -/
theorem forall_downloadRate_eq_colludingCapacity_iff_nonuniform
    {S T M Lw : ℕ} {ℓ : Fin S → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hTS : T < S) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw ℓ K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ T_set : Finset (Fin S), T_set.card = T →
      ∀ (m m' : Fin M) (qT : ∀ j : T_set, Fin M → Matrix (Fin (ℓ j.1)) (Fin Lw) K),
        (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m f).block j.1) = qT).card =
          (Finset.univ.filter fun f : F ↦ (fun j : T_set ↦ (Q m' f).block j.1) = qT).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) = colludingCapacity S T M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedColludingCapacityRankCondition T m := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hiff := forall_downloadRate_eq_colludingCapacity_iff hM hT hTS hLw Qpad
    (fun m₀ f ↦ ((Q m₀ f).padToUniformHeight_satisfiesCorrectnessCondition_iff Lq hLq m₀).mpr
      (hcorr m₀ f))
    (card_feasibleFactors_padToUniformHeight_eq hLq Q hpriv)
  dsimp only [Qpad] at hiff
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight,
    LinearPIRQuery.padToUniformHeight_satisfiesRepairedColludingCapacityRankCondition_iff]
    using hiff

/-- **Non-Uniform Height Basic PIR Download Rate Upper Bound** (generalizing
`downloadRate_le_robustCapacity` to arbitrary `ℓ : Fin S → ℕ`). -/
theorem downloadRate_le_robustCapacity_nonuniform
    {S M Lw : ℕ} {ℓ : Fin S → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 1 < S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw ℓ K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) ≤ robustCapacity S M := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hle := downloadRate_le_robustCapacity hS hM hLw Qpad
    (fun m₀ f ↦ ((Q m₀ f).padToUniformHeight_satisfiesCorrectnessCondition_iff Lq hLq m₀).mpr
      (hcorr m₀ f))
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv) m
  dsimp only [Qpad] at hle
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight] using hle

/-- **Non-Uniform Height Repaired Lemma 4** (generalizing
`forall_downloadRate_eq_robustCapacity_iff` to arbitrary `ℓ : Fin S → ℕ`). -/
theorem forall_downloadRate_eq_robustCapacity_iff_nonuniform
    {S M Lw : ℕ} {ℓ : Fin S → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 1 < S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery S M Lw ℓ K)
    (hcorr : ∀ m f, (Q m f).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) = robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedBasicCapacityRankCondition m := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hiff := forall_downloadRate_eq_robustCapacity_iff hS hM hLw Qpad
    (fun m₀ f ↦ ((Q m₀ f).padToUniformHeight_satisfiesCorrectnessCondition_iff Lq hLq m₀).mpr
      (hcorr m₀ f))
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv)
  dsimp only [Qpad] at hiff
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight,
    LinearPIRQuery.padToUniformHeight_satisfiesRepairedBasicCapacityRankCondition_iff] using hiff

/-- **Non-Uniform Height Robust PIR Subset Download Rate Upper Bound** (generalizing
`robust_subset_downloadRate_le_robustCapacity` to arbitrary `ℓ : Fin (S + U) → ℕ`). -/
theorem robust_subset_downloadRate_le_robustCapacity_nonuniform
    {S U M Lw : ℕ} {ℓ : Fin (S + U) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M) :
    downloadRate (Lw : ℝ)
      (expectedServerDownloadRankDep (fun m' f ↦ (Q m' f).restrictServersDep e) m) ≤
        robustCapacity S M := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hle := robust_subset_downloadRate_le_robustCapacity hS hM hLw Qpad
    (fun m₀ f κ' e' ↦ by
      rw [← LinearPIRQuery.padToUniformHeight_restrictServersDep (Q m₀ f) e' Lq hLq,
        LinearPIRQuery.padToUniformHeight_satisfiesCorrectnessCondition_iff]
      exact hcorr m₀ f κ' e')
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv) κ e m
  dsimp only [Qpad] at hle
  simpa [downloadRate_def, ← LinearPIRQuery.padToUniformHeight_restrictServersDep,
    expectedServerDownloadRank_padToUniformHeight] using hle

/-- **Non-Uniform Height Robust PIR Full-Server Download Rate Upper Bound** (generalizing
`robust_full_downloadRate_le_robustCapacity` to arbitrary `ℓ : Fin (S + U) → ℕ`). -/
theorem robust_full_downloadRate_le_robustCapacity_nonuniform
    {S U M Lw : ℕ} {ℓ : Fin (S + U) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) ≤ robustCapacity S M := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hle := robust_full_downloadRate_le_robustCapacity hS hM hLw Qpad
    (fun m₀ f κ' e' ↦ by
      rw [← LinearPIRQuery.padToUniformHeight_restrictServersDep (Q m₀ f) e' Lq hLq,
        LinearPIRQuery.padToUniformHeight_satisfiesCorrectnessCondition_iff]
      exact hcorr m₀ f κ' e')
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv) m
  dsimp only [Qpad] at hle
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight] using hle

/-- **Non-Uniform Height Repaired Theorem 3 (Robust PIR)** (generalizing
`forall_robust_subset_downloadRate_eq_robustCapacity_iff` to arbitrary `ℓ : Fin (S + U) → ℕ`). -/
theorem forall_robust_subset_downloadRate_eq_robustCapacity_iff_nonuniform
    {S U M Lw : ℕ} {ℓ : Fin (S + U) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
      downloadRate (Lw : ℝ)
        (expectedServerDownloadRankDep (fun m' f ↦ (Q m' f).restrictServersDep e) m) =
          robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedRobustCapacityRankCondition m := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hiff := forall_robust_subset_downloadRate_eq_robustCapacity_iff hS hM hLw Qpad
    (fun m₀ f κ' e' ↦ by
      rw [← LinearPIRQuery.padToUniformHeight_restrictServersDep (Q m₀ f) e' Lq hLq,
        LinearPIRQuery.padToUniformHeight_satisfiesCorrectnessCondition_iff]
      exact hcorr m₀ f κ' e')
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv)
  dsimp only [Qpad] at hiff
  simpa [downloadRate_def, ← LinearPIRQuery.padToUniformHeight_restrictServersDep,
    expectedServerDownloadRank_padToUniformHeight,
    LinearPIRQuery.padToUniformHeight_satisfiesRepairedAdversarialCapacityRankCondition_iff]
    using hiff

/-- **Non-Uniform Height Byzantine PIR Download Rate Upper Bound** (generalizing
`byzantine_downloadRate_le_byzantineCapacity` to arbitrary `ℓ : Fin (S + 2 * B) → ℕ`). -/
theorem byzantine_downloadRate_le_byzantineCapacity_nonuniform
    {S B M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card)
    (m : Fin M) :
    downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) ≤ byzantineCapacity S B M := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hle := byzantine_downloadRate_le_byzantineCapacity hS hM hLw Qpad
    (fun m₀ f κ' e' ↦ by
      rw [← LinearPIRQuery.padToUniformHeight_restrictServersDep (Q m₀ f) e' Lq hLq,
        LinearPIRQuery.padToUniformHeight_satisfiesCorrectnessCondition_iff]
      exact hcorr m₀ f κ' e')
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv) m
  dsimp only [Qpad] at hle
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight] using hle

/-- **Non-Uniform Height Repaired Theorem 3 (Byzantine PIR)** (generalizing
`forall_byzantine_downloadRate_eq_byzantineCapacity_iff` to arbitrary `ℓ : Fin (S + 2 * B) → ℕ`). -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff_nonuniform
    {S B M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRepairedByzantineCapacityRankCondition m := by
  let Lq := Finset.univ.sup ℓ
  have hLq : ∀ j, ℓ j ≤ Lq := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  let Qpad := fun m₀ f ↦ (Q m₀ f).padToUniformHeight Lq hLq
  have hiff := forall_byzantine_downloadRate_eq_byzantineCapacity_iff hS hM hLw Qpad
    (fun m₀ f κ' e' ↦ by
      rw [← LinearPIRQuery.padToUniformHeight_restrictServersDep (Q m₀ f) e' Lq hLq,
        LinearPIRQuery.padToUniformHeight_satisfiesCorrectnessCondition_iff]
      exact hcorr m₀ f κ' e')
    (card_feasibleFactorsSingle_padToUniformHeight_eq hLq Q hpriv)
  dsimp only [Qpad] at hiff
  simpa [downloadRate_def, expectedServerDownloadRank_padToUniformHeight,
    LinearPIRQuery.padToUniformHeight_satisfiesRepairedAdversarialCapacityRankCondition_iff]
    using hiff

/-- **Non-Uniform Height Literal Theorem 3 (Robust PIR, `0 < U`)** (generalizing
`forall_robust_subset_downloadRate_eq_robustCapacity_iff_literal` to arbitrary
`ℓ : Fin (S + U) → ℕ`). -/
theorem forall_robust_subset_downloadRate_eq_robustCapacity_iff_literal_nonuniform
    {S U M Lw : ℕ} {ℓ : Fin (S + U) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hU : 0 < U) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + U) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + U)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin M),
      downloadRate (Lw : ℝ)
        (expectedServerDownloadRankDep (fun m' f ↦ (Q m' f).restrictServersDep e) m) =
          robustCapacity S M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesRobustCapacityRankCondition m := by
  rw [forall_robust_subset_downloadRate_eq_robustCapacity_iff_nonuniform hS hM hLw Q hcorr hpriv]
  exact ⟨fun h m f ↦ (h m f).to_literal,
    literal_theorem3_implies_repaired_nonuniform
      (by omega : 1 ≤ S) (by omega : S < S + U) Q hcorr hpriv⟩

/-- **Non-Uniform Height Literal Theorem 3 (Byzantine PIR, `0 < B`)** (generalizing
`forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal` to arbitrary
`ℓ : Fin (S + 2 * B) → ℕ`). -/
theorem forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal_nonuniform
    {S B M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hB : 0 < B) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw ℓ K)
    (hcorr : ∀ (m : Fin M) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServersDep e).SatisfiesCorrectnessCondition m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesByzantineCapacityRankCondition m := by
  rw [forall_byzantine_downloadRate_eq_byzantineCapacity_iff_nonuniform hS hM hLw Q hcorr hpriv]
  exact ⟨fun h m f ↦ (h m f).to_literal,
    literal_theorem3_implies_repaired_nonuniform
      (by omega : 1 ≤ S) (by omega : S < S + 2 * B) Q hcorr hpriv⟩

/-- **Non-Uniform Height Literal Theorem 3 (Byzantine PIR, `0 < B`) under
$B$-Byzantine Error-Correctability**. -/
theorem byzantine_downloadRate_eq_capacity_iff_literal_nonuniform_of_isByzantineCorrectable
    {S B M Lw : ℕ} {ℓ : Fin (S + 2 * B) → ℕ} {F K : Type*}
    [Field K] [DecidableEq K] [Fintype F] [Nonempty F]
    (hS : 2 ≤ S) (hB : 0 < B) (hM : 1 ≤ M) (hLw : 0 < Lw)
    (Q : Fin M → F → LinearPIRQuery (S + 2 * B) M Lw ℓ K)
    (hbyz : ∀ m f, (Q m f).IsByzantineCorrectable S B m)
    (hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin M) (qj : Fin M → Matrix (Fin (ℓ j)) (Fin Lw) K),
      (Finset.univ.filter fun f : F ↦ (Q m f).block j = qj).card =
        (Finset.univ.filter fun f : F ↦ (Q m' f).block j = qj).card) :
    (∀ m : Fin M,
      downloadRate (Lw : ℝ) (expectedServerDownloadRankDep Q m) = byzantineCapacity S B M) ↔
      ∀ (m : Fin M) (f : F), (Q m f).SatisfiesByzantineCapacityRankCondition m :=
  forall_byzantine_downloadRate_eq_byzantineCapacity_iff_literal_nonuniform hS hB hM hLw Q
    (fun m' f κ e ↦
      ((Q m' f).isByzantineCorrectable_iff_forall_subset_correctness m').mp (hbyz m' f) κ e)
    hpriv

end NonUniformRowHeights

end Papers.arxiv_2511_06003
