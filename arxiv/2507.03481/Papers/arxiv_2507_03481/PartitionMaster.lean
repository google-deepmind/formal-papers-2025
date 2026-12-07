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

public import Papers.arxiv_2507_03481.ExpurgationLemma

/-!
# Partition Master Bound and Exponent Diagonalization (`arXiv:2507.03481v3`)

Shared infrastructure connecting the simultaneous type-by-type expurgation lemma
(`ExpurgationLemma.lean`) to the primal, dual, two-class, and single-class JSCC error-exponent
theorems in Sections III–V of Moeini and Guillén i Fàbregas (`arXiv:2507.03481v3`):

* Fiberwise partition identities for `ClassPartition.types` and `ClassPartition.seqs`.
* Diagonalization lemma `exists_achievable_code_of_forall_lt` (and
  `isAchievableJSCCExponent_of_forall_lt`) constructing a single sequence of block codes achieving
  all real target exponents `E' < E` simultaneously while preserving structural code predicates.
* Finite-blocklength (`jscc_partition_master_nonasymp`) and asymptotic
  (`jscc_partition_master_asymp`) MAP-tilted partitioned expurgation bounds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Source-Type Partition Combinatorics -/

section PartitionCombinatorics

variable {V : Type*} [Fintype V]

/-- Membership in `part.types c`. -/
theorem mem_classPartition_types_iff {k m : ℕ} (part : ClassPartition V k m) (c : Fin m)
    (P : PMF V) :
    P ∈ part.types c ↔ P ∈ empTypes V k ∧ part.assign P = c := by
  classical
  change P ∈ @Finset.filter (PMF V) (fun P ↦ part.assign P = c) (Classical.decPred _)
    (empTypes V k) ↔ _
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- Membership in `part.seqs hk c`. -/
theorem mem_classPartition_seqs_iff {k m : ℕ} (part : ClassPartition V k m) (hk : 0 < k)
    (c : Fin m) (v : Fin k → V) :
    v ∈ part.seqs hk c ↔ part.assign (empType hk v) = c := by
  classical
  change v ∈ @Finset.filter (Fin k → V) (fun v ↦ part.assign (empType hk v) = c)
    (Classical.decPred _) Finset.univ ↔ _
  simp [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- Summing over all classes `c : Fin m` and `P ∈ part.types c` recovers the sum over
`empTypes V k`. -/
theorem sum_classPartition_types {β : Type*} [AddCommMonoid β] {k m : ℕ}
    (part : ClassPartition V k m) (f : PMF V → β) :
    (∑ c : Fin m, ∑ P ∈ part.types c, f P) = ∑ P ∈ empTypes V k, f P := by
  classical
  have hfilter : ∀ c : Fin m, part.types c =
      (empTypes V k).filter (fun P ↦ part.assign P = c) := fun c ↦ by
    ext P
    rw [mem_classPartition_types_iff, Finset.mem_filter]
  simp_rw [hfilter]
  exact Finset.sum_fiberwise_of_maps_to (fun P _ ↦ Finset.mem_univ (part.assign P)) f

/-- Summing over `P ∈ part.types c` and `v ∈ typeClassFin hk P` equals summing over
`v ∈ part.seqs hk c`. -/
theorem sum_classPartition_seqs {β : Type*} [AddCommMonoid β] {k m : ℕ}
    (part : ClassPartition V k m) (hk : 0 < k) (c : Fin m) (g : (Fin k → V) → β) :
    (∑ P ∈ part.types c, ∑ v ∈ typeClassFin hk P, g v) = ∑ v ∈ part.seqs hk c, g v := by
  classical
  have hseqs : part.seqs hk c =
      Finset.univ.filter (fun v : Fin k → V ↦ part.assign (empType hk v) = c) := by
    ext v
    rw [mem_classPartition_seqs_iff, Finset.mem_filter]
    simp
  have htypes : ∀ P, typeClassFin hk P =
      (part.seqs hk c).filter (fun v ↦ empType hk v = P) → True := fun _ _ ↦ trivial
  let _ := htypes
  rw [hseqs]
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin k → V ↦ part.assign (empType hk v) = c),
      empType hk v ∈ part.types c := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [mem_classPartition_types_iff]
    exact ⟨empType_mem_empTypes hk v, hv.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPc : part.assign P = c := (mem_classPartition_types_iff part c P).1 hP |>.2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  rw [mem_typeClassFin_iff, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun hv ↦ ⟨hv.symm ▸ hPc, hv⟩, fun hv ↦ hv.2⟩

end PartitionCombinatorics

/-! ### Blocklength Diagonalization for `IsAchievableJSCCExponent` -/

section Diagonalization

private lemma exists_achievable_code_of_monotone_seq
    {V X Y : Type*} [Fintype V] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n : ℕ → ℕ}
    (P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop)
    (hne : ∀ r, ∃ c₀, P_code r c₀) {e : ℕ → ℝ} (he_mono : Monotone e)
    (he_step : ∀ m : ℕ, ∃ C' : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r, P_code r (C' r)) ∧
      ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C' r) ≤ Real.exp (-(n r : ℝ) * e m)) :
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r, P_code r (C r)) ∧
      ∀ m : ℕ, ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * e m) := by
  choose C_seq hC_code hC_ev using he_step
  have hR₀_ex : ∀ m : ℕ, ∃ R_m : ℕ, ∀ r : ℕ, R_m ≤ r →
      jsccAvgErrProb P_V W (C_seq m r) ≤ Real.exp (-(n r : ℝ) * e m) :=
    fun m ↦ Filter.eventually_atTop.1 (hC_ev m)
  choose R₀ hR₀ using hR₀_ex
  let R : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (R₀ 0) (fun j r_prev ↦ max (r_prev + 1) (R₀ (j + 1)))
  have hR_ge_R₀ : ∀ m : ℕ, R₀ m ≤ R m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hR_strict : StrictMono R :=
    strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (R j)) (le_max_left _ _)
  let S : ℕ → Finset ℕ := fun r ↦
    @Finset.filter ℕ (fun m ↦ R m ≤ r) (fun m ↦ Nat.decLe (R m) r) (Finset.range (r + 1))
  have hmem_S : ∀ {r m : ℕ}, m ∈ S r ↔ m < r + 1 ∧ R m ≤ r := fun {r m} ↦ by
    dsimp only [S]
    rw [@Finset.mem_filter _ _ (fun m ↦ Nat.decLe (R m) r), Finset.mem_range]
  have hS_ne : ∀ {r : ℕ}, R 0 ≤ r → (S r).Nonempty := fun {r} hr0 ↦
    ⟨0, hmem_S.2 ⟨Nat.zero_lt_succ r, hr0⟩⟩
  let C : ∀ r : ℕ, JSCCCode V X Y (k r) (n r) := fun r ↦
    match Nat.decLe (R 0) r with
    | isTrue hr0 => C_seq ((S r).max' (hS_ne hr0)) r
    | isFalse _ => (hne r).choose
  refine ⟨C, fun r ↦ ?_, fun m ↦ Filter.eventually_atTop.2 ⟨R m, fun r hr ↦ ?_⟩⟩
  · dsimp only [C]
    cases Nat.decLe (R 0) r with
    | isTrue hr0 => exact hC_code _ r
    | isFalse _ => exact (hne r).choose_spec
  · have hr0 : R 0 ≤ r := (hR_strict.monotone (Nat.zero_le m)).trans hr
    have hC_eq' : C r = C_seq ((S r).max' (hS_ne hr0)) r := by
      dsimp only [C]
      cases Nat.decLe (R 0) r with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hr0)
    let idx := (S r).max' (hS_ne hr0)
    have hm_le_r : m ≤ r := (hR_strict.id_le m).trans hr
    have hm_mem : m ∈ S r := hmem_S.2 ⟨Nat.lt_succ_of_le hm_le_r, hr⟩
    have hm_le_idx : m ≤ idx := Finset.le_max' (S r) m hm_mem
    have hidx_mem : idx ∈ S r := Finset.max'_mem (S r) (hS_ne hr0)
    have hR_idx_le : R idx ≤ r := (hmem_S.1 hidx_mem).2
    have hR₀_idx_le : R₀ idx ≤ r := (hR_ge_R₀ idx).trans hR_idx_le
    rw [hC_eq']
    refine (hR₀ idx r hR₀_idx_le).trans (Real.exp_le_exp.2 ?_)
    have he_le : e m ≤ e idx := he_mono hm_le_idx
    have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Diagonalization lemma constructing a single sequence of JSCC codes `C r` satisfying a
per-blocklength structural predicate `P_code r (C r)` and achieving every real exponent `E' < E`
from target-by-target achievability. -/
theorem exists_achievable_code_of_forall_lt
    {V X Y : Type*} [Fintype V] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n : ℕ → ℕ}
    (P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop)
    (hne : ∀ r, ∃ c₀, P_code r c₀) (E : EReal)
    (hstep : ∀ E' : ℝ, (E' : EReal) < E →
      ∃ C' : ∀ r, JSCCCode V X Y (k r) (n r),
        (∀ r, P_code r (C' r)) ∧
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C' r) ≤ Real.exp (-(n r : ℝ) * E')) :
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r, P_code r (C r)) ∧
      ∀ E' : ℝ, (E' : EReal) < E →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  induction E using EReal.rec with
  | bot =>
    exact ⟨fun r ↦ (hne r).choose, fun r ↦ (hne r).choose_spec,
      fun _ hlt ↦ False.elim (not_lt_bot hlt)⟩
  | coe e₀ =>
    let e : ℕ → ℝ := fun m ↦ e₀ - 1 / ((m : ℝ) + 1)
    have he_mono : Monotone e := fun m₁ m₂ hm ↦ by
      dsimp only [e]
      have h1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
      have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
      linarith [one_div_le_one_div_of_le h1 hle]
    have he_lt : ∀ m : ℕ, (e m : EReal) < (e₀ : EReal) := fun m ↦ by
      rw [EReal.coe_lt_coe_iff]
      dsimp only [e]
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨C, hC_code, hC_ev⟩ := exists_achievable_code_of_monotone_seq P_V W P_code hne he_mono
      (fun m ↦ hstep (e m) (he_lt m))
    refine ⟨C, hC_code, fun E' hE' ↦ ?_⟩
    have hE'_lt : E' < e₀ := EReal.coe_lt_coe_iff.1 hE'
    obtain ⟨M, hM⟩ := exists_nat_ge (1 / (e₀ - E'))
    have he_ge : E' ≤ e M := by
      dsimp only [e]
      have hdiff_pos : 0 < e₀ - E' := sub_pos.2 hE'_lt
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hlt_M1 : 1 / (e₀ - E') < (M : ℝ) + 1 := by linarith
      have hprod : 1 < (e₀ - E') * ((M : ℝ) + 1) := by
        have h1 := (div_lt_iff₀ hdiff_pos).1 hlt_M1
        nlinarith
      have hinv : 1 / ((M : ℝ) + 1) < e₀ - E' := (div_lt_iff₀ hM1_pos).2 hprod
      linarith
    filter_upwards [hC_ev M] with r hr
    refine hr.trans (Real.exp_le_exp.2 ?_)
    have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
    nlinarith
  | top =>
    let e : ℕ → ℝ := fun m ↦ (m : ℝ)
    have he_mono : Monotone e := fun _ _ hm ↦ Nat.cast_le.2 hm
    obtain ⟨C, hC_code, hC_ev⟩ := exists_achievable_code_of_monotone_seq P_V W P_code hne he_mono
      (fun m ↦ hstep (e m) (EReal.coe_lt_top _))
    refine ⟨C, hC_code, fun E' _ ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge E'
    filter_upwards [hC_ev M] with r hr
    refine hr.trans (Real.exp_le_exp.2 ?_)
    dsimp only [e]
    have hn_nn : (0 : ℝ) ≤ (n r : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Target-by-target criterion for `IsAchievableJSCCExponent`: if every real `E' < E` is
individually achievable along `(k r, n r)`, then `E` is achievable by a single code sequence. -/
theorem isAchievableJSCCExponent_of_forall_lt
    {V X Y : Type*} [Fintype V] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) (E : EReal)
    (h : ∀ (k n : ℕ → ℕ), (∀ r, 0 < k r) → (∀ r, 0 < n r) →
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∀ E' : ℝ, (E' : EReal) < E →
        ∃ C' : ∀ r, JSCCCode V X Y (k r) (n r),
          ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C' r) ≤ Real.exp (-(n r : ℝ) * E')) :
    IsAchievableJSCCExponent P_V W t E := by
  rw [isAchievableJSCCExponent_def]
  intro k n hk hn hn_top hrate
  have x₀ : X := Classical.arbitrary X
  have v₀ : V := P_V.support_nonempty.choose
  obtain ⟨C, _, hC⟩ := exists_achievable_code_of_forall_lt P_V W (k := k) (n := n)
    (fun _ _ ↦ True)
    (fun r ↦ ⟨⟨fun _ _ ↦ x₀, fun _ _ ↦ v₀⟩, trivial⟩) E
    (fun E' hE' ↦ by
      obtain ⟨C', hC'⟩ := h k n hk hn hn_top hrate E' hE'
      exact ⟨C', fun _ ↦ trivial, hC'⟩)
  exact ⟨C, hC⟩

end Diagonalization

/-! ### Master Finite-Blocklength and Asymptotic Partitioned JSCC Bounds -/

section PartitionMasterBound

/-- MAP-tilted source-type weight `w(P) = exp(-2 k D(P || P_V))` on `P.support ⊆ P_V.support`
and `0` off `P_V.support`. -/
def mapTypeWeight {V : Type*} [Fintype V] (P_V : PMF V) (k : ℕ) (P : PMF V) : ℝ :=
  @ite ℝ (P.support ⊆ P_V.support) (Classical.propDecidable _)
    (Real.exp (-2 * (k : ℝ) *
      discreteKLDiv (fun u ↦ (P u).toReal) (fun u ↦ (P_V u).toReal)))
    0

/-- Definitional unfolding of `mapTypeWeight`. -/
lemma mapTypeWeight_def {V : Type*} [Fintype V] (P_V : PMF V) (k : ℕ) (P : PMF V) :
    mapTypeWeight P_V k P =
      @ite ℝ (P.support ⊆ P_V.support) (Classical.propDecidable _)
        (Real.exp (-2 * (k : ℝ) *
          discreteKLDiv (fun u ↦ (P u).toReal) (fun u ↦ (P_V u).toReal)))
        0 := by rfl

private lemma expectedTypewise_mapTypeWeight_bound
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (part : ClassPartition V k m) {Q : Fin m → PMF X} (hQ : ∀ c, Q c ∈ empTypes X n)
    {P_i : PMF V} (P_j : PMF V) (hPi_supp : P_i.support ⊆ P_V.support)
    {v : Fin k → V} (hv : v ∈ typeClassFin hk P_i)
    {ρ_j : ℝ} (hρ_j : 1 ≤ ρ_j) :
    (expectedTypewiseErrProbRpow W hk
        (fun P x y ↦ (InformationTheory.dmcExtend n W x y).toReal * mapTypeWeight P_V k P)
        (fun P ↦ uniformTypeClassPMF hn (hQ (part.assign P))) v P_j ρ_j) ^ ρ_j ≤
      (1 / Real.exp (-(k : ℝ) *
          discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))) *
        @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
          (((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
            Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n : ℝ) * (exPrime W (Q (part.assign P_j)) ρ_j -
              ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))))
          0 := by
  have hρ_pos : 0 < ρ_j := lt_of_lt_of_le zero_lt_one hρ_j
  have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
  let P_X : PMF V → PMF (Fin n → X) := fun P ↦ uniformTypeClassPMF hn (hQ (part.assign P))
  let q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ :=
    fun P x y ↦ (dmcExtend n W x y).toReal * mapTypeWeight P_V k P
  have hw_Pi : mapTypeWeight P_V k P_i = Real.exp (-2 * (k : ℝ) *
      discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal)) := by
    rw [mapTypeWeight_def, ite_eq_left hPi_supp]
  have hw_Pi_pos : 0 < mapTypeWeight P_V k P_i := by rw [hw_Pi]; exact Real.exp_pos _
  by_cases hPj_supp : P_j.support ⊆ P_V.support
  · rw [ite_eq_left hPj_supp]
    let wPos : PMF V → ℝ := fun P ↦
      @ite ℝ (P.support ⊆ P_V.support) (Classical.propDecidable _) (mapTypeWeight P_V k P) 1
    have hwPos_pos : ∀ P, 0 < wPos P := fun P ↦ by
      dsimp only [wPos]
      split_ifs with hP
      · rw [mapTypeWeight_def, ite_eq_left hP]; exact Real.exp_pos _
      · exact zero_lt_one
    have hexp_eq : expectedTypewiseErrProbRpow W hk q P_X v P_j ρ_j =
        expectedTypewiseErrProbRpow W hk
          (fun P x y ↦ (dmcExtend n W x y).toReal * wPos P) P_X v P_j ρ_j := by
      rw [expectedTypewiseErrProbRpow_def, expectedTypewiseErrProbRpow_def]
      refine tsum_congr fun c ↦ ?_
      congr 2
      rw [typewiseMetricErrProb_def, typewiseMetricErrProb_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hPi_eq : wPos (empType hk v) = mapTypeWeight P_V k (empType hk v) := by
        rw [hv_type]; dsimp only [wPos]; exact ite_eq_left hPi_supp
      have hPj_eq : wPos P_j = mapTypeWeight P_V k P_j := by
        dsimp only [wPos]; exact ite_eq_left hPj_supp
      have hcond : (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧
          q (empType hk v) (c v) y ≤ q P_j (c v') y) ↔
        (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧
          (dmcExtend n W (c v) y).toReal * wPos (empType hk v) ≤
            (dmcExtend n W (c v') y).toReal * wPos P_j) := by
        dsimp only [q]
        rw [hPi_eq, hPj_eq]
      by_cases h1 : ∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧ q (empType hk v) (c v) y ≤ q P_j (c v') y
      · rw [ite_eq_left h1, ite_eq_left (hcond.1 h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hcond.2 h2))]
    rw [hexp_eq]
    have hbhatt := expectedTypewiseErrProbRpow_le_bhattacharyya W hk hwPos_pos P_X hv P_j hρ_j
    have hexp_nn := expectedTypewiseErrProbRpow_nonneg W hk
      (fun P x y ↦ (dmcExtend n W x y).toReal * wPos P) P_X v P_j ρ_j
    have hrpow := Real.rpow_le_rpow hexp_nn hbhatt hρ_pos.le
    let pairZ : ℝ := ∑ x : Fin n → X, ∑ x' : Fin n → X,
      (P_X P_i x).toReal * (P_X P_j x').toReal *
        (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ_j)
    have hpairZ_nn : 0 ≤ pairZ := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg (dmcExtend n W) x x') _)
    have hsqrt_nn : 0 ≤ (Real.sqrt (wPos P_j / wPos P_i)) ^ (1 / ρ_j) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hcard_nn : (0 : ℝ) ≤ ((typeClassFin hk P_j).card : ℝ) := Nat.cast_nonneg _
    rw [Real.mul_rpow (mul_nonneg hsqrt_nn hcard_nn) hpairZ_nn,
      Real.mul_rpow hsqrt_nn hcard_nn,
      ← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel hρ_pos.ne', Real.rpow_one] at hrpow
    have hw_Pj : wPos P_j = Real.exp (-2 * (k : ℝ) *
        discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) := by
      dsimp only [wPos]; rw [ite_eq_left hPj_supp, mapTypeWeight_def, ite_eq_left hPj_supp]
    have hw_Pi' : wPos P_i = Real.exp (-2 * (k : ℝ) *
        discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal)) := by
      dsimp only [wPos]; rw [ite_eq_left hPi_supp, hw_Pi]
    have hsqrt_eq : Real.sqrt (wPos P_j / wPos P_i) =
        (1 / Real.exp (-(k : ℝ) *
          discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))) *
        Real.exp (-(k : ℝ) *
          discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) := by
      rw [hw_Pj, hw_Pi', ← Real.exp_sub]
      have h2 : -2 * (k : ℝ) * discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal) -
          -2 * (k : ℝ) * discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal) =
          (2 : ℕ) * (-(k : ℝ) * discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal) -
            -(k : ℝ) * discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal)) := by
        push_cast; ring
      rw [h2, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_sub,
        div_eq_mul_inv, one_div, mul_comm]
    have hcard_le : ((typeClassFin hk P_j).card : ℝ) ^ ρ_j ≤
        Real.exp ((n : ℝ) * (ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))) := by
      have hc := Real.rpow_le_rpow hcard_nn (card_typeClassFin_le_exp hk P_j) hρ_pos.le
      rw [← Real.exp_mul] at hc
      refine hc.trans_eq ?_
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      field_simp [hn_ne]
    have hpair_le : pairZ ^ ρ_j ≤
        ((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
          Real.exp (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j) := by
      have hswap := coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp_swap hn W
        (hQ (part.assign P_i)) (hQ (part.assign P_j)) hρ_pos
      have hex_le := coe_exPrime_le_exPrimeAux W (Q (part.assign P_j)) (Q (part.assign P_i)) hρ_pos
      have hneg_le : -(n : EReal) * exPrimeAux W (Q (part.assign P_j)) (Q (part.assign P_i)) ρ_j ≤
          (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j : ℝ) := by
        have hnn_aux := exPrimeAux_nonneg W (Q (part.assign P_j)) (Q (part.assign P_i)) hρ_pos
        rw [← EReal.coe_natCast, ← EReal.coe_neg]
        have hrec : ∀ z : EReal, (0 : EReal) ≤ z →
            ((exPrime W (Q (part.assign P_j)) ρ_j : ℝ) : EReal) ≤ z →
            (-(n : ℝ) : EReal) * z ≤ (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j : ℝ) := by
          intro z
          induction z using EReal.rec with
          | bot =>
            intro h0 _
            rw [← EReal.coe_zero] at h0
            exact False.elim (not_le_of_gt (EReal.bot_lt_coe 0) h0)
          | coe u =>
            intro _ hu_le
            rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            have hu : exPrime W (Q (part.assign P_j)) ρ_j ≤ u := EReal.coe_le_coe_iff.1 hu_le
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
          | top =>
            intro _ _
            rw [← EReal.coe_neg, EReal.coe_mul_top_of_neg (neg_lt_zero.2 (Nat.cast_pos.2 hn))]
            exact bot_le
        exact hrec _ hnn_aux hex_le
      have hexp_mon :
          ((EReal.exp (-(n : EReal) *
              exPrimeAux W (Q (part.assign P_j)) (Q (part.assign P_i)) ρ_j) : ℝ≥0∞) : EReal) ≤
            ((EReal.exp ((-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j : ℝ) : EReal) :
              ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (EReal.exp_monotone hneg_le)
      have hexp_ereal : ((pairZ ^ ρ_j : ℝ) : EReal) ≤
          ((((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
            Real.exp (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j) : ℝ) : EReal) := by
        refine (hswap.trans (mul_le_mul_of_nonneg_left hexp_mon
          (EReal.coe_nonneg.2 (by positivity)))).trans_eq ?_
        rw [EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _),
          ← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.1 hexp_ereal
    calc (expectedTypewiseErrProbRpow W hk
          (fun P x y ↦ (dmcExtend n W x y).toReal * wPos P) P_X v P_j ρ_j) ^ ρ_j
        ≤ Real.sqrt (wPos P_j / wPos P_i) * ((typeClassFin hk P_j).card : ℝ) ^ ρ_j *
            pairZ ^ ρ_j := hrpow
      _ ≤ ((1 / Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))) *
            Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal))) *
            Real.exp ((n : ℝ) * (ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))) *
            (((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
              Real.exp (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j)) := by
          rw [hsqrt_eq]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hcard_le (by positivity))
            hpair_le (Real.rpow_nonneg hpairZ_nn _) (by positivity)
      _ = (1 / Real.exp (-(k : ℝ) *
            discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))) *
          (((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
            Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n : ℝ) * (exPrime W (Q (part.assign P_j)) ρ_j -
              ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j)))) := by
          have hexp_comb : Real.exp ((n : ℝ) * (ρ_j * ((k : ℝ) / (n : ℝ) *
                pmfShannonEntropyReal P_j))) *
              Real.exp (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j) =
              Real.exp (-(n : ℝ) * (exPrime W (Q (part.assign P_j)) ρ_j -
                ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc _ = (1 / Real.exp (-(k : ℝ) *
                discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))) *
              (((n + 1 : ℝ) ^ (ρ_j * Fintype.card X)) *
                Real.exp (-(k : ℝ) *
                  discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
                (Real.exp ((n : ℝ) * (ρ_j * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))) *
                  Real.exp (-(n : ℝ) * exPrime W (Q (part.assign P_j)) ρ_j))) := by ring
            _ = _ := by rw [hexp_comb]
  · rw [ite_eq_right hPj_supp, mul_zero]
    have hw_Pj0 : mapTypeWeight P_V k P_j = 0 := by rw [mapTypeWeight_def, ite_eq_right hPj_supp]
    have htw_zero : ∀ c : (Fin k → V) → (Fin n → X),
        typewiseMetricErrProb W hk q c v P_j = 0 := fun c ↦ by
      rw [typewiseMetricErrProb_def]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hex
      · obtain ⟨v', _, _, hq_le⟩ := hex
        dsimp only [q] at hq_le
        rw [hv_type, hw_Pj0, mul_zero] at hq_le
        have hnn : 0 ≤ (dmcExtend n W (c v) y).toReal := ENNReal.toReal_nonneg
        nlinarith
      · rfl
    have hexp_zero : expectedTypewiseErrProbRpow W hk q P_X v P_j ρ_j = 0 := by
      classical
      rw [expectedTypewiseErrProbRpow_eq_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [htw_zero c, Real.zero_rpow (one_div_ne_zero hρ_pos.ne'), mul_zero]
    rw [hexp_zero, Real.zero_rpow hρ_pos.ne']

/-- Master finite-blocklength partitioned JSCC expurgation bound under the MAP-tilted metric:
there exists a single codebook `C` (with codewords of class `c` in `typeClassFin hn (Q c)`)
satisfying the simultaneous partitioned error bound for all parameters `ρ P_j c ∈ [1, ρ₀]`. -/
theorem jscc_partition_master_nonasymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (part : ClassPartition V k m) {Q : Fin m → PMF X} (hQ : ∀ c, Q c ∈ empTypes X n)
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : JSCCCode V X Y k n,
      (∀ v : Fin k → V, C.encoder v ∈ typeClassFin hn (Q (part.assign (empType hk v)))) ∧
      ∀ ρ : PMF V → Fin m → ℝ,
        (∀ P_j ∈ empTypes V k, 1 ≤ ρ P_j (part.assign P_j) ∧ ρ P_j (part.assign P_j) ≤ ρ₀) →
        jsccAvgErrProb P_V W C ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) *
            ∑ c : Fin m, ∑ P_j ∈ part.types c,
              @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
                (((n + 1 : ℝ) ^ (ρ P_j c * Fintype.card X)) *
                  Real.exp (-(k : ℝ) *
                    discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
                  Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_j c) -
                    ρ P_j c * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))))
                0 := by
  let q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ :=
    fun P x y ↦ (dmcExtend n W x y).toReal * mapTypeWeight P_V k P
  let P_X : PMF V → PMF (Fin n → X) := fun P ↦ uniformTypeClassPMF hn (hQ (part.assign P))
  obtain ⟨C, hC_supp, hC_bound⟩ := lem_expurgation_jscc_nonasymp W hk q P_X hρ₀
  refine ⟨C, fun v ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hv := hC_supp v
    dsimp only [P_X] at hv
    rwa [uniformTypeClassPMF_support, Finset.mem_coe] at hv
  · let term : PMF V → ℝ := fun P_j ↦
      @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
        (((n + 1 : ℝ) ^ (ρ P_j (part.assign P_j) * Fintype.card X)) *
          Real.exp (-(k : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
          Real.exp (-(n : ℝ) * (exPrime W (Q (part.assign P_j)) (ρ P_j (part.assign P_j)) -
            ρ P_j (part.assign P_j) * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))))
        0
    have hterm_nn : ∀ P_j, 0 ≤ term P_j := fun P_j ↦ by
      dsimp only [term]; split_ifs <;> positivity
    have hsum_term_nn : 0 ≤ ∑ P_j ∈ empTypes V k, term P_j :=
      Finset.sum_nonneg fun P_j _ ↦ hterm_nn P_j
    have hpart_sum : (∑ c : Fin m, ∑ P_j ∈ part.types c,
        @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
          (((n + 1 : ℝ) ^ (ρ P_j c * Fintype.card X)) *
            Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_j c) -
              ρ P_j c * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))))
          0) = ∑ P_j ∈ empTypes V k, term P_j := by
      have hcongr : ∀ c : Fin m, (∑ P_j ∈ part.types c,
          @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
            (((n + 1 : ℝ) ^ (ρ P_j c * Fintype.card X)) *
              Real.exp (-(k : ℝ) *
                discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
              Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_j c) -
                ρ P_j c * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))))
            0) = ∑ P_j ∈ part.types c, term P_j := fun c ↦
        Finset.sum_congr rfl fun P_j hPj ↦ by
          have hc : part.assign P_j = c := (mem_classPartition_types_iff part c P_j).1 hPj |>.2
          dsimp only [term]
          rw [hc]
      simp_rw [hcongr]
      exact sum_classPartition_types part term
    rw [hpart_sum, jsccAvgErrProb_def,
      sum_fiberwise_empTypes hk (fun v ↦ (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v)]
    have houter : ∀ P_i ∈ empTypes V k,
        (∑ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v) ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ∑ P_j ∈ empTypes V k, term P_j := by
      intro P_i hPi
      by_cases hPi_supp : P_i.support ⊆ P_V.support
      · let E_i : ℝ := Real.exp (-(k : ℝ) *
          discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal))
        have hEi_pos : 0 < E_i := Real.exp_pos _
        have hv_le : ∀ v ∈ typeClassFin hk P_i, jsccCodewordErrProb W C v ≤
            (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
              ((1 / E_i) * ∑ P_j ∈ empTypes V k, term P_j) := by
          intro v hv
          have h1 := hC_bound P_i hPi v hv (fun _ P_j ↦ ρ P_j (part.assign P_j)) fun P_j hPj ↦
            ⟨lt_of_lt_of_le zero_lt_one (hρ P_j hPj).1, (hρ P_j hPj).2⟩
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun P_j hPj ↦
            expectedTypewise_mapTypeWeight_bound P_V W hk hn part hQ P_j hPi_supp hv
              (hρ P_j hPj).1
        calc (∑ v ∈ typeClassFin hk P_i,
                (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v)
            ≤ ∑ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal *
                ((12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
                  ((1 / E_i) * ∑ P_j ∈ empTypes V k, term P_j)) :=
              Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv_le v hv)
                ENNReal.toReal_nonneg
          _ = (∑ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal) *
                ((12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
                  ((1 / E_i) * ∑ P_j ∈ empTypes V k, term P_j)) := by
              rw [← Finset.sum_mul]
          _ ≤ E_i * ((12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
                ((1 / E_i) * ∑ P_j ∈ empTypes V k, term P_j)) :=
              mul_le_mul_of_nonneg_right (sum_iidPMF_typeClassFin_le P_V hk hPi_supp)
                (by positivity)
          _ = (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ∑ P_j ∈ empTypes V k, term P_j := by
              field_simp [hEi_pos.ne']
      · have hzero := sum_iidPMF_typeClassFin_eq_zero_of_not_support_subset P_V hk hPi_supp
        have hall0 : ∀ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1 hzero
        have hsum0 : (∑ v ∈ typeClassFin hk P_i,
            (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by rw [hall0 v hv, zero_mul]
        rw [hsum0]
        exact mul_nonneg (by positivity) hsum_term_nn
    refine (Finset.sum_le_sum houter).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring

/-- Asymptotic partitioned JSCC master bound along `(k r, n r)` with `n r → ∞` and
`k r / n r → t`: produces a single code sequence `C r` and subexponential prefactor `A r`
(`Real.log (A r) / n r → 0`) valid for any eventually bounded family `ρ r P_j c ∈ [1, ρ_max]`. -/
theorem jscc_partition_master_asymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} {k n : ℕ → ℕ} {m : ℕ → ℕ}
    (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) (m r))
    {Q : ∀ r, Fin (m r) → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (ρ : ∀ r, PMF V → Fin (m r) → ℝ) (ρ_max : ℝ),
        (∀ᶠ r in Filter.atTop, ∀ P_j ∈ empTypes V (k r),
          1 ≤ ρ r P_j ((part r).assign P_j) ∧ ρ r P_j ((part r).assign P_j) ≤ ρ_max) →
        ∀ᶠ r in Filter.atTop,
          jsccAvgErrProb P_V W (C r) ≤ A r *
            ∑ c : Fin (m r), ∑ P_j ∈ (part r).types c,
              @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
                (((n r + 1 : ℝ) ^ (ρ r P_j c * Fintype.card X)) *
                  Real.exp (-(k r : ℝ) *
                    discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
                  Real.exp (-(n r : ℝ) * (exPrime W (Q r c) (ρ r P_j c) -
                    ρ r P_j c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j))))
                0 := by
  have h12_ge1 : ∀ r, (1 : ℝ) ≤ 12 * ((empTypes V (k r)).card : ℝ) ^ 2 := fun r ↦ by
    have h1 : (1 : ℝ) ≤ ((empTypes V (k r)).card : ℝ) :=
      Nat.one_le_cast.2 (empTypes_nonempty (hk r)).card_pos
    nlinarith
  let L : ℕ → ℝ := fun r ↦ Real.log (12 * ((empTypes V (k r)).card : ℝ) ^ 2) + 1
  have hL_ge_one : ∀ r, 1 ≤ L r := fun r ↦ by linarith [Real.log_nonneg (h12_ge1 r)]
  let ρ₀ : ℕ → ℝ := fun r ↦ max 1 (Real.sqrt ((n r : ℝ) / L r))
  have hρ₀_ge : ∀ r, 1 ≤ ρ₀ r := fun r ↦ le_max_left _ _
  choose C hC_supp hC_bound using fun r ↦
    jscc_partition_master_nonasymp P_V W (hk r) (hn r) (part r) (hQ r) (hρ₀_ge r)
  let A : ℕ → ℝ := fun r ↦
    (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ (ρ₀ r) * ((empTypes V (k r)).card : ℝ)
  have hcard_ge1 : ∀ r, (1 : ℝ) ≤ ((empTypes V (k r)).card : ℝ) := fun r ↦
    Nat.one_le_cast.2 (empTypes_nonempty (hk r)).card_pos
  have hA_ge_one : ∀ r, 1 ≤ A r := fun r ↦
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (h12_ge1 r) (by linarith [hρ₀_ge r]))
      (hcard_ge1 r)
  have hlog_le_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx ↦ by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)]
  have hn_real_top : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hsqrt_top : Tendsto (fun r ↦ Real.sqrt (n r : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.1 hn_real_top (max 0 b ^ 2)
    exact ⟨N₀, fun r hr ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt (hN₀ r hr)))⟩
  have hLn_zero : Tendsto (fun r ↦ L r / (n r : ℝ)) atTop (nhds 0) := by
    let d : ℕ := Fintype.card V
    let C₁ : ℝ := Real.log 12 + 1
    let C₂ : ℝ := (2 * d : ℕ) * (2 * Real.sqrt (|t| + 2))
    have hup0 : Tendsto (fun r ↦ C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ))⁻¹)
        atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hn_real_top).const_mul C₁).add
        ((tendsto_inv_atTop_zero.comp hsqrt_top).const_mul C₂)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup0
      (Eventually.of_forall fun r ↦ div_nonneg (by linarith [hL_ge_one r]) (Nat.cast_nonneg _)) ?_
    filter_upwards [hrate.eventually (gt_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t])),
      hn_top.eventually (eventually_ge_atTop 1)] with r hr_lt hn1
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hn_ge1 : (1 : ℝ) ≤ (n r : ℝ) := Nat.one_le_cast.2 hn1
    have hk_le : (k r : ℝ) + 1 ≤ (|t| + 2) * (n r : ℝ) := by
      linarith [(div_lt_iff₀ hn_pos).1 hr_lt, hn_ge1]
    have hcard_le : ((empTypes V (k r)).card : ℝ) ≤ ((|t| + 2) * (n r : ℝ)) ^ d := by
      have hc : ((empTypes V (k r)).card : ℝ) ≤ ((k r : ℝ) + 1) ^ d := by
        exact_mod_cast card_empTypes_le (k r)
      exact hc.trans (pow_le_pow_left₀ (by positivity) hk_le d)
    have h12_le : 12 * ((empTypes V (k r)).card : ℝ) ^ 2 ≤
        12 * ((|t| + 2) * (n r : ℝ)) ^ (2 * d) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
      rw [← pow_mul, mul_comm d 2] at hsq; linarith
    have h12_pos : (0 : ℝ) < 12 * ((empTypes V (k r)).card : ℝ) ^ 2 := by linarith [h12_ge1 r]
    have hbase_pos : (0 : ℝ) < (|t| + 2) * (n r : ℝ) := mul_pos (by positivity) hn_pos
    have hL_le : L r ≤ C₁ + C₂ * Real.sqrt (n r : ℝ) := by
      have hlog1 := Real.log_le_log h12_pos h12_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbase_pos.ne'), Real.log_pow] at hlog1
      have hlog2 := hlog_le_sqrt _ hbase_pos; rw [Real.sqrt_mul (by positivity)] at hlog2
      have hmul2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (2 * d))
      dsimp only [L, C₁, C₂]; linarith
    calc L r / (n r : ℝ) ≤ (C₁ + C₂ * Real.sqrt (n r : ℝ)) / (n r : ℝ) :=
          div_le_div_of_nonneg_right hL_le hn_pos.le
      _ = C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ) / (n r : ℝ)) := by ring
      _ = C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ))⁻¹ := by
          congr 2; have hsq_ne : Real.sqrt (n r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
          rw [div_eq_iff hn_pos.ne']; symm
          rw [inv_mul_eq_iff_eq_mul₀ hsq_ne, Real.mul_self_sqrt hn_pos.le]
  refine ⟨C, A, hC_supp, hA_ge_one, ?_, ?_⟩
  · have hup : Tendsto (fun r ↦ 2 * (L r / (n r : ℝ)) + Real.sqrt (L r / (n r : ℝ)))
        atTop (nhds 0) := by
      have hsq0 : Tendsto (fun r ↦ Real.sqrt (L r / (n r : ℝ))) atTop (nhds 0) := by
        have hc := (Real.continuous_sqrt.tendsto 0).comp hLn_zero; rwa [Real.sqrt_zero] at hc
      simpa using (hLn_zero.const_mul 2).add hsq0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun r ↦
        div_nonneg (Real.log_nonneg (hA_ge_one r)) (Nat.cast_nonneg _))
      (Eventually.of_forall fun r ↦ ?_)
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hL_pos : 0 < L r := by linarith [hL_ge_one r]
    have hcard_le_12 : ((empTypes V (k r)).card : ℝ) ≤
        12 * ((empTypes V (k r)).card : ℝ) ^ 2 := by nlinarith [hcard_ge1 r]
    have hL_def : L r = Real.log (12 * ((empTypes V (k r)).card : ℝ) ^ 2) + 1 := rfl
    have hlog_card_le : Real.log ((empTypes V (k r)).card : ℝ) ≤ L r := by
      have h1 := Real.log_le_log (by linarith [hcard_ge1 r]) hcard_le_12
      linarith
    have hlog12_le_L : Real.log (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ≤ L r := by
      linarith [hL_def]
    have hlogA_le : Real.log (A r) ≤ (2 + Real.sqrt ((n r : ℝ) / L r)) * L r := by
      dsimp only [A]
      have hcard_ne0 : ((empTypes V (k r)).card : ℝ) ≠ 0 := by linarith [hcard_ge1 r]
      rw [Real.log_mul (by positivity) hcard_ne0, Real.log_rpow (by linarith [h12_ge1 r])]
      have hρ_le : ρ₀ r ≤ 1 + Real.sqrt ((n r : ℝ) / L r) :=
        max_le (by linarith [Real.sqrt_nonneg ((n r : ℝ) / L r)])
          (by linarith [Real.sqrt_nonneg ((n r : ℝ) / L r)])
      have hm1 := mul_le_mul hρ_le hlog12_le_L
        (Real.log_nonneg (h12_ge1 r)) (by positivity)
      linarith
    calc Real.log (A r) / (n r : ℝ)
        ≤ ((2 + Real.sqrt ((n r : ℝ) / L r)) * L r) / (n r : ℝ) :=
          div_le_div_of_nonneg_right hlogA_le hn_pos.le
      _ = 2 * (L r / (n r : ℝ)) + Real.sqrt ((n r : ℝ) / L r) * (L r / (n r : ℝ)) := by ring
      _ = 2 * (L r / (n r : ℝ)) + Real.sqrt (L r / (n r : ℝ)) := by
          congr 1
          have hlhs_nn : 0 ≤ Real.sqrt ((n r : ℝ) / L r) * (L r / (n r : ℝ)) := by positivity
          rw [← Real.sqrt_sq hlhs_nn, mul_pow, Real.sq_sqrt (by positivity)]; congr 1; field_simp
  · intro ρ ρ_max hρ_ev
    let M : ℝ := max 1 ρ_max
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ρ_max)
    have hev_M : ∀ᶠ r in atTop, ρ_max ≤ ρ₀ r := by
      filter_upwards [hLn_zero.eventually (gt_mem_nhds (inv_pos.2 (pow_pos hM_pos 2)))] with r hr
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hL_pos : 0 < L r := by linarith [hL_ge_one r]
      have hsq_le : M ^ 2 ≤ (n r : ℝ) / L r := by
        have h1 := (lt_inv_comm₀ (div_pos hL_pos hn_pos) (pow_pos hM_pos 2)).1 hr
        rw [inv_div] at h1; exact h1.le
      calc ρ_max ≤ M := le_max_right 1 ρ_max
        _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_pos.le).symm
        _ ≤ Real.sqrt ((n r : ℝ) / L r) := Real.sqrt_le_sqrt hsq_le
        _ ≤ ρ₀ r := le_max_right 1 _
    filter_upwards [hρ_ev, hev_M] with r hρ_r hM_r
    exact hC_bound r (ρ r) fun P_j hPj ↦
      ⟨(hρ_r P_j hPj).1, (hρ_r P_j hPj).2.trans hM_r⟩

end PartitionMasterBound

end Papers.arxiv_2507_03481

end
