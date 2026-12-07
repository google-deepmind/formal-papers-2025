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

public import Papers.arxiv_2507_03481.DualPartition

import PaperLib.Data.EReal.Lattice
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Csiszár's Second Exponent Dual Corollary (`arXiv:2507.03481v3`)

Recovery of Csiszár's second expurgated JSCC exponent from the dual partitioned exponent for
Moeini and Guillén i Fàbregas (`arXiv:2507.03481v3`, Secs. III.B, VI.B):
* `dualRatewiseObj` and `dualRatewiseObj_eq`
* `cor_csiszar_dual_two_class_eq`, `cor_csiszar_dual_eq`
* `cor_csiszar_dual_two_class_achievable`, `cor_csiszar_dual_achievable`
* `cor_csiszar_dual_ratewise_eq`, `cor_csiszar_dual_typewise_asymp`
* `cor_csiszar_dual_finite_k_counterexample` (and `CsiszarDualCounterexample` for the
  zero-Bhattacharyya asymptotic counterexample)
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Csiszár's Second Exponent Dual Corollary (`cor-csiszar-dual`) -/

section CsiszarDualCorollary

private lemma support_ncard_pos {V : Type*} [Finite V] (P_V : PMF V) :
    0 < P_V.support.ncard :=
  (Set.ncard_pos (Set.toFinite P_V.support)).2 P_V.support_nonempty

private lemma exists_partitioned_code_nonempty {V X Y : Type*} [Fintype V] [Nonempty V]
    [Fintype X] [Nonempty X] {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) :
    ∃ C : JSCCCode V X Y k n, ∃ (part : ClassPartition V k m) (Q : Fin m → PMF X),
      (∀ c, Q c ∈ empTypes X n) ∧
      ∀ v, C.encoder v ∈ typeClassFin hn (Q (part.assign (empType hk v))) := by
  classical
  let x₀ : X := Classical.arbitrary X
  refine ⟨⟨fun _ _ ↦ x₀, fun _ _ ↦ Classical.arbitrary V⟩, ⟨fun _ ↦ ⟨0, hm⟩⟩,
    fun _ ↦ empType hn (fun _ : Fin n ↦ x₀), fun _ ↦ empType_mem_empTypes hn _,
    fun v ↦ (mem_typeClassFin_iff hn _ _).2 rfl⟩

private lemma ereal_coe_mul_iSup {ι : Sort*} [Nonempty ι] {t : ℝ} (ht : 0 < t) (φ : ι → ℝ) :
    (t : EReal) * (⨆ i : ι, (φ i : EReal)) = ⨆ i : ι, ((t * φ i : ℝ) : EReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm ?_ (iSup_le fun i ↦ (EReal.coe_mul _ _).symm ▸
    mul_le_mul_of_nonneg_left (le_iSup (fun j ↦ (φ j : EReal)) i) (EReal.coe_nonneg.2 ht.le))
  set S : EReal := ⨆ i : ι, ((t * φ i : ℝ) : EReal)
  have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (t * φ i₀))
    (le_iSup (fun j ↦ ((t * φ j : ℝ) : EReal)) i₀)).ne'
  induction hS : S with
  | bot => exact False.elim (hS_bot hS)
  | top => exact le_top
  | coe M =>
    have hle : (⨆ i : ι, (φ i : EReal)) ≤ ((M / t : ℝ) : EReal) := iSup_le fun i ↦ by
      rw [EReal.coe_le_coe_iff, le_div_iff₀' ht]
      exact EReal.coe_le_coe_iff.1 ((le_iSup (fun j ↦ ((t * φ j : ℝ) : EReal)) i).trans_eq hS)
    exact (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 ht.le)).trans_eq
      (by rw [← EReal.coe_mul, mul_div_cancel₀ _ ht.ne'])

private lemma ereal_iSup_pair_add_eq {α β : Type*} [Nonempty α] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) :
    (⨆ p : α × β, ((f p.1 + g p.2 : ℝ) : EReal)) =
      (⨆ a : α, (f a : EReal)) + ⨆ b : β, (g b : EReal) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  set F : EReal := ⨆ a : α, (f a : EReal); set G : EReal := ⨆ b : β, (g b : EReal)
  have hFb : F ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun a : α ↦ (f a : EReal)) a₀)).ne'
  have hGb : G ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun b : β ↦ (g b : EReal)) b₀)).ne'
  refine le_antisymm (iSup_le fun p ↦ EReal.coe_add (f p.1) (g p.2) ▸
    add_le_add (le_iSup (fun a : α ↦ (f a : EReal)) p.1)
      (le_iSup (fun b : β ↦ (g b : EReal)) p.2)) ?_
  by_cases hFt : F = ⊤
  · rw [hFt, EReal.top_add_of_ne_bot hGb]
    have ht : (⨆ a : α, ((f a + g b₀ : ℝ) : EReal)) = ⊤ := by
      simp_rw [EReal.coe_add]; rw [← EReal.iSup_add_coe]
      change F + (g b₀ : EReal) = ⊤; rw [hFt, EReal.top_add_coe]
    exact ht.ge.trans (iSup_le fun a ↦
      le_iSup (fun p : α × β ↦ ((f p.1 + g p.2 : ℝ) : EReal)) (a, b₀))
  by_cases hGt : G = ⊤
  · rw [hGt, add_comm, EReal.top_add_of_ne_bot hFb]
    have ht : (⨆ b : β, ((f a₀ + g b : ℝ) : EReal)) = ⊤ := by
      simp_rw [EReal.coe_add]; rw [← EReal.add_iSup_coe]
      change (f a₀ : EReal) + G = ⊤; rw [hGt, EReal.coe_add_top]
    exact ht.ge.trans (iSup_le fun b ↦
      le_iSup (fun p : α × β ↦ ((f p.1 + g p.2 : ℝ) : EReal)) (a₀, b))
  set S : EReal := ⨆ p : α × β, ((f p.1 + g p.2 : ℝ) : EReal)
  have hSb : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _)
    (le_iSup (fun p : α × β ↦ ((f p.1 + g p.2 : ℝ) : EReal)) (a₀, b₀))).ne'
  by_cases hSt : S = ⊤; · rw [hSt]; exact le_top
  rw [← EReal.coe_toReal hFt hFb, ← EReal.coe_toReal hGt hGb, ← EReal.coe_toReal hSt hSb,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hF_lt : ((F.toReal - ε / 2 : ℝ) : EReal) < ⨆ a : α, (f a : EReal) :=
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal hFt hFb)
  obtain ⟨a', ha'⟩ := lt_iSup_iff.1 hF_lt
  have hG_lt : ((G.toReal - ε / 2 : ℝ) : EReal) < ⨆ b : β, (g b : EReal) :=
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal hGt hGb)
  obtain ⟨b', hb'⟩ := lt_iSup_iff.1 hG_lt
  rw [EReal.coe_lt_coe_iff] at ha' hb'
  have hs := EReal.coe_le_coe_iff.1 ((le_iSup (fun p : α × β ↦ ((f p.1 + g p.2 : ℝ) : EReal))
    (a', b')).trans (EReal.coe_toReal hSt hSb).symm.le)
  linarith

/-- Rate-point optimization objective from `cor-csiszar-dual`:
$\sup_{\rho \ge 1,\, \lambda > 0} \{ E_{\mathrm{x}}'(Q', \rho) + (\lambda - \rho) R -
t E_s(\lambda, P_V) \}$. -/
def dualRatewiseObj {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) (Q' : PMF X) (R : ℝ) : EReal :=
  ⨆ p : {lam : ℝ // 0 < lam} × {ρ : ℝ // 1 ≤ ρ},
    ((exPrime W Q' p.2.1 + (p.1.1 - p.2.1) * R -
      t * sourceExpGallager p.1.1 P_V : ℝ) : EReal)

/-- Definitional unfolding of `dualRatewiseObj`. -/
lemma dualRatewiseObj_def {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) (Q' : PMF X) (R : ℝ) :
    dualRatewiseObj P_V W t Q' R =
      ⨆ p : {lam : ℝ // 0 < lam} × {ρ : ℝ // 1 ≤ ρ},
        ((exPrime W Q' p.2.1 + (p.1.1 - p.2.1) * R -
          t * sourceExpGallager p.1.1 P_V : ℝ) : EReal) := by rfl

/-- Exact decoupled identity for `dualRatewiseObj`:
`dualRatewiseObj P_V W t Q' R = (t : EReal) * sourceExponent (R / t) P_V + exExPrime W Q' R`. -/
theorem dualRatewiseObj_eq {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) (Q' : PMF X) (R : ℝ) :
    dualRatewiseObj P_V W t Q' R =
      (t : EReal) * sourceExponent (R / t) P_V + exExPrime W Q' R := by
  let f : {lam : ℝ // 0 < lam} → ℝ := fun lam ↦ lam.1 * R - t * sourceExpGallager lam.1 P_V
  let g : {ρ : ℝ // 1 ≤ ρ} → ℝ := fun ρ ↦ exPrime W Q' ρ.1 - ρ.1 * R
  let F : EReal := ⨆ lam : {lam : ℝ // 0 < lam}, (f lam : EReal)
  have hF_eq : F = (t : EReal) * sourceExponent (R / t) P_V := by
    rw [sourceExponent_eq_dual (R / t) P_V,
      ereal_coe_mul_iSup ht (fun ρ : {ρ : ℝ // 0 ≤ ρ} ↦ ρ.1 * (R / t) - sourceExpGallager ρ.1 P_V),
      show (⨆ i : {ρ : ℝ // 0 ≤ ρ},
          ((t * (i.1 * (R / t) - sourceExpGallager i.1 P_V) : ℝ) : EReal)) =
        ⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((ρ.1 * R - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) from
      iSup_congr fun ρ ↦ by congr 1; field_simp [ht.ne']]
    refine le_antisymm (iSup_le fun ⟨l, hl⟩ ↦ le_iSup (fun ρ : {ρ : ℝ // 0 ≤ ρ} ↦
      ((ρ.1 * R - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ⟨l, hl.le⟩)
      (iSup_le fun ⟨l, hl⟩ ↦ ?_)
    rcases hl.eq_or_lt with rfl | hl_pos
    · have hcont : ContinuousWithinAt (fun x : ℝ ↦ x * R - t * sourceExpGallager x P_V)
          (Set.Ici 0) 0 := (continuous_id.mul continuous_const).continuousWithinAt.sub
        (continuousOn_const.mul (continuousOn_sourceExpGallager P_V) 0 (Set.mem_Ici.2 le_rfl))
      have h0_le : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ F := fun ε hε ↦ by
        obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
        let x := min (δ / 2) 1
        have hx_pos : 0 < x := lt_min (half_pos hδ) zero_lt_one
        have hd := hδ_prop (Set.mem_Ici.2 hx_pos.le) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
        rw [Real.dist_eq, zero_mul, sourceExpGallager_zero, mul_zero, sub_zero, sub_zero,
          abs_lt] at hd
        exact (EReal.coe_le_coe_iff.2 hd.1.le).trans
          (le_iSup (fun lam : {lam : ℝ // 0 < lam} ↦ (f lam : EReal)) ⟨x, hx_pos⟩)
      have hbot : F ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (-1)) (h0_le 1 zero_lt_one)).ne'
      simp only [zero_mul, sourceExpGallager_zero, mul_zero, sub_zero, EReal.coe_zero]
      induction hF : F with
      | bot => exact False.elim (hbot hF)
      | top => exact le_top
      | coe v =>
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ by
          linarith [EReal.coe_le_coe_iff.1 ((h0_le ε hε).trans_eq hF)]
    · exact le_iSup (fun lam : {lam : ℝ // 0 < lam} ↦ (f lam : EReal)) ⟨l, hl_pos⟩
  have : Nonempty {lam : ℝ // 0 < lam} := ⟨⟨1, zero_lt_one⟩⟩
  have : Nonempty {ρ : ℝ // 1 ≤ ρ} := ⟨⟨1, le_rfl⟩⟩
  rw [← hF_eq, exExPrime_eq_dual, dualRatewiseObj_def,
    show (⨆ p : {lam : ℝ // 0 < lam} × {ρ : ℝ // 1 ≤ ρ},
      ((exPrime W Q' p.2.1 + (p.1.1 - p.2.1) * R -
        t * sourceExpGallager p.1.1 P_V : ℝ) : EReal)) =
      ⨆ p : {lam : ℝ // 0 < lam} × {ρ : ℝ // 1 ≤ ρ}, ((f p.1 + g p.2 : ℝ) : EReal) from
    iSup_congr fun p ↦ by congr 1; dsimp [f, g]; ring]
  exact ereal_iSup_pair_add_eq f g

/-- Two-class reduction of Csiszár's second JSCC expurgated exponent:
`csiszarSecondExp P_V W t = ⨆ Q : Fin 2 → PMF X, dualPartitionExp P_V W t Q`. -/
theorem cor_csiszar_dual_two_class_eq
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    csiszarSecondExp P_V W t = ⨆ Q : Fin 2 → PMF X, dualPartitionExp P_V W t Q := by
  rw [csiszarSecondExp_eq_dual P_V W ht]
  have hcongr : (⨆ lam : {lam : ℝ // 1 ≤ lam},
      (concaveHullIciOne (exPrimeGlobal W) lam.1 -
        ((t * sourceExpGallager lam.1 P_V : ℝ) : EReal))) =
      ⨆ lam : {lam : ℝ // 1 ≤ lam}, ⨆ Q : Fin 2 → PMF X,
        (exPrimeOverline W Q lam.1 - ((t * sourceExpGallager lam.1 P_V : ℝ) : EReal)) :=
    iSup_congr fun ⟨lam, hlam⟩ ↦ by
      rw [concaveHullIciOne_exPrimeGlobal_eq_iSup_pair W hlam, sub_eq_add_neg, ← EReal.coe_neg,
        EReal.iSup_add_coe]
      exact iSup_congr fun Q ↦ by rw [sub_eq_add_neg, EReal.coe_neg]
  rw [hcongr, iSup_comm]; exact iSup_congr fun Q ↦ (dualPartitionExp_def P_V W t Q).symm

/-- **Corollary `cor-csiszar-dual`** (`eq-csiszar-dual`): equality between Csiszár's second JSCC
expurgated exponent, the supremum of `dualPartitionExp` over all `m ≥ 1` and `Q : Fin m → PMF X`,
and the global dual concave-hull supremum. -/
theorem cor_csiszar_dual_eq
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    csiszarSecondExp P_V W t =
      (⨆ m : {m : ℕ // 0 < m}, ⨆ Q : Fin m.1 → PMF X, dualPartitionExp P_V W t Q) ∧
    csiszarSecondExp P_V W t =
      ⨆ lam : {lam : ℝ // 1 ≤ lam},
        (concaveHullIciOne (exPrimeGlobal W) lam.1 -
          ((t * sourceExpGallager lam.1 P_V : ℝ) : EReal)) := by
  refine ⟨le_antisymm ?_ ?_, csiszarSecondExp_eq_dual P_V W ht⟩
  · rw [cor_csiszar_dual_two_class_eq P_V W ht]
    exact le_iSup (fun m : {m : ℕ // 0 < m} ↦ ⨆ Q : Fin m.1 → PMF X, dualPartitionExp P_V W t Q)
      ⟨2, by decide⟩
  · refine iSup₂_le fun ⟨m, hm⟩ Q ↦ ?_
    rw [dualPartitionExp_def, csiszarSecondExp_eq_dual P_V W ht]
    refine iSup_mono fun ⟨lam, hlam⟩ ↦ EReal.sub_le_sub ?_ le_rfl
    rw [exPrimeOverline_eq_concaveHullIciOne W Q hlam, concaveHullIciOne_def, concaveHullIciOne_def]
    refine iSup_mono fun ⟨⟨r, w, ρ⟩, hw, _, hρ, _⟩ ↦ EReal.coe_le_coe_iff.2
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k))
    rw [exPrimeFamily_def, dite_eq_left hm]; classical
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hy
    exact exPrime_le_exPrimeGlobal W (Q c) (ρ k)

/-- Explicit two-class partitioned achievability of `csiszarSecondExp P_V W t`: along any
`(k r, n r)` with `n r → ∞` and `k r / n r → t > 0`, 2-class partitioned codes achieve every
real exponent `E' < csiszarSecondExp P_V W t`. -/
theorem cor_csiszar_dual_two_class_achievable
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      (∀ r, ∃ (part_r : ClassPartition V (k r) 2) (Q_r : Fin 2 → PMF X),
        (∀ c, Q_r c ∈ empTypes X (n r)) ∧
        ∀ v, (C r).encoder v ∈ typeClassFin (hn r) (Q_r (part_r.assign (empType (hk r) v)))) ∧
      ∀ E' : ℝ, (E' : EReal) < csiszarSecondExp P_V W t →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  refine exists_achievable_code_of_forall_lt P_V W
    (fun r C ↦ ∃ (part_r : ClassPartition V (k r) 2) (Q_r : Fin 2 → PMF X),
      (∀ c, Q_r c ∈ empTypes X (n r)) ∧
      ∀ v, C.encoder v ∈ typeClassFin (hn r) (Q_r (part_r.assign (empType (hk r) v))))
    (fun r ↦ exists_partitioned_code_nonempty (hk r) (hn r) (by decide : 0 < 2))
    (csiszarSecondExp P_V W t) fun E' hE' ↦ ?_
  rw [cor_csiszar_dual_two_class_eq P_V W ht, lt_iSup_iff] at hE'; obtain ⟨Q, hQ⟩ := hE'
  obtain ⟨C', part', Q_r', hQ_mem, _, _, hC'_supp, hC'_bound⟩ :=
    thm_dual_best_partition_witness P_V W ht (by decide : 0 < 2) Q hk hn hn_top hrate
  exact ⟨C', fun r ↦ ⟨part' r, Q_r' r, hQ_mem r, hC'_supp r⟩, hC'_bound E' hQ⟩

/-- Operational achievability of Csiszár's second JSCC expurgated exponent (`cor-csiszar-dual`). -/
theorem cor_csiszar_dual_achievable
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    IsAchievableJSCCExponent P_V W t (csiszarSecondExp P_V W t) := by
  rw [isAchievableJSCCExponent_def]; intro k n hk hn hn_top hrate
  obtain ⟨C, _, hC⟩ := cor_csiszar_dual_two_class_achievable P_V W ht hk hn hn_top hrate
  exact ⟨C, hC⟩

private lemma sourceExponent_eq_zero_of_nonpos {V : Type*} [Fintype V] (P_V : PMF V)
    {u : ℝ} (hu : u ≤ 0) : sourceExponent u P_V = 0 := by
  refine le_antisymm ?_ (sourceExponent_nonneg u P_V)
  rw [sourceExponent_def]
  exact (iInf_le (fun Q : {Q : PMF V // u ≤ pmfShannonEntropyReal Q} ↦ klDivPMF Q.1 P_V)
    ⟨P_V, hu.trans (pmfShannonEntropyReal_nonneg P_V)⟩).trans_eq (klDivPMF_self P_V)

/-- Unconditional rate-wise dual optimality equivalence (`cor-csiszar-dual`): if `Q_rate`
maximizes `dualRatewiseObj P_V W t · R` at every rate `R ∈ [0, t * log |supp P_V|]`, then `Q_rate`
recovers `csiszarSecondExp P_V W t` in both primal and dual concave-hull forms. -/
theorem cor_csiszar_dual_ratewise_eq
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (Q_rate : Set.Icc (0 : ℝ) (t * Real.log (P_V.support.ncard : ℝ)) → PMF X)
    (hopt : ∀ R : Set.Icc (0 : ℝ) (t * Real.log (P_V.support.ncard : ℝ)), ∀ Q' : PMF X,
      dualRatewiseObj P_V W t Q' R.1 ≤ dualRatewiseObj P_V W t (Q_rate R) R.1) :
    csiszarSecondExp P_V W t =
      (⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
        ⨆ r : Set.Icc (0 : ℝ) (t * Real.log (P_V.support.ncard : ℝ)),
          exExPrime W (Q_rate r) R)) ∧
    csiszarSecondExp P_V W t =
      ⨆ lam : {lam : ℝ // 1 ≤ lam},
        (concaveHullIciOne (fun ρ ↦
          ⨆ r : Set.Icc (0 : ℝ) (t * Real.log (P_V.support.ncard : ℝ)),
            exPrime W (Q_rate r) ρ) lam.1 -
          ((t * sourceExpGallager lam.1 P_V : ℝ) : EReal)) := by
  let R_max : ℝ := t * Real.log (P_V.support.ncard : ℝ)
  have hR_max_nn : 0 ≤ R_max :=
    mul_nonneg ht.le (Real.log_nonneg (Nat.one_le_cast.2 (support_ncard_pos P_V)))
  let r₀ : Set.Icc (0 : ℝ) R_max := ⟨0, le_rfl, hR_max_nn⟩
  have : Nonempty (Set.Icc (0 : ℝ) R_max) := ⟨r₀⟩
  have hprimal_eq : csiszarSecondExp P_V W t =
      ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
        ⨆ r : Set.Icc (0 : ℝ) R_max, exExPrime W (Q_rate r) R) := by
    refine le_antisymm ?_ (csiszarSecondExp_def P_V W t ▸ iInf_mono fun R ↦ add_le_add le_rfl
      (iSup_le fun r ↦ le_iSup (fun Q : PMF X ↦ exExPrime W Q R) (Q_rate r)))
    rw [csiszarSecondExp_def]; refine le_iInf fun R ↦ ?_
    rcases lt_or_ge R 0 with hR_neg | hR_nn
    · have hs0 : sourceExponent (R / t) P_V = 0 :=
        sourceExponent_eq_zero_of_nonpos P_V (div_nonpos_of_nonpos_of_nonneg hR_neg.le ht.le)
      have hs0' : sourceExponent 0 P_V = 0 := sourceExponent_eq_zero_of_nonpos P_V le_rfl
      refine (iInf_le (fun R' : ℝ ↦ (t : EReal) * sourceExponent (R' / t) P_V +
        ⨆ Q' : PMF X, exExPrime W Q' R') 0).trans ?_
      rw [hs0, zero_div, hs0', mul_zero, zero_add, zero_add]; refine iSup_le fun Q' ↦ ?_
      have ho := hopt r₀ Q'
      rw [dualRatewiseObj_eq P_V W ht Q' 0, dualRatewiseObj_eq P_V W ht (Q_rate r₀) 0,
        zero_div, hs0', mul_zero, zero_add, zero_add] at ho
      exact ho.trans ((exExPrime_antitone W (Q_rate r₀) hR_neg.le).trans
        (le_iSup (fun r ↦ exExPrime W (Q_rate r) R) r₀))
    · rcases le_or_gt R R_max with hR_le | hR_gt
      · refine (iInf_le (fun R' : ℝ ↦ (t : EReal) * sourceExponent (R' / t) P_V +
          ⨆ Q' : PMF X, exExPrime W Q' R') R).trans ?_
        have hfin_src := sourceExponent_lt_top_of_le P_V ((div_le_iff₀ ht).2 (by linarith))
        have hsrc_coe : (t : EReal) * sourceExponent (R / t) P_V =
            ((t * (sourceExponent (R / t) P_V).toReal : ℝ) : EReal) := by
          rw [EReal.coe_mul, EReal.coe_toReal hfin_src.ne
            (lt_of_lt_of_le (EReal.bot_lt_coe 0) (sourceExponent_nonneg _ P_V)).ne']
        rw [hsrc_coe, EReal.add_iSup_coe]; refine iSup_le fun Q' ↦ ?_
        have ho := hopt ⟨R, hR_nn, hR_le⟩ Q'
        rw [dualRatewiseObj_eq P_V W ht Q' R,
          dualRatewiseObj_eq P_V W ht (Q_rate ⟨R, hR_nn, hR_le⟩) R, hsrc_coe] at ho
        exact ho.trans (add_le_add le_rfl (le_iSup (fun r ↦ exExPrime W (Q_rate r) R)
          ⟨R, hR_nn, hR_le⟩))
      · have htop_src := sourceExponent_eq_top_of_gt P_V ((lt_div_iff₀ ht).2 (by linarith))
        have h1 : ((exPrime W (Q_rate r₀) 1 - 1 * R : ℝ) : EReal) ≤
            exExPrime W (Q_rate r₀) R := (exExPrime_eq_dual W (Q_rate r₀) R).symm ▸
          le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
            ((exPrime W (Q_rate r₀) ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩
        have hsup_bot : (⨆ r : Set.Icc (0 : ℝ) R_max, exExPrime W (Q_rate r) R) ≠ ⊥ :=
          (lt_of_lt_of_le (EReal.bot_lt_coe _)
            (h1.trans (le_iSup (fun r ↦ exExPrime W (Q_rate r) R) r₀))).ne'
        rw [htop_src, EReal.coe_mul_top_of_pos ht, EReal.top_add_of_ne_bot hsup_bot]; exact le_top
  let g : ℝ → ℝ := fun ρ ↦ ⨆ r : Set.Icc (0 : ℝ) R_max, exPrime W (Q_rate r) ρ
  have hbdd : ∀ ρ, BddAbove (Set.range fun r : Set.Icc (0 : ℝ) R_max ↦ exPrime W (Q_rate r) ρ) :=
    fun ρ ↦ (bddAbove_range_exPrime W ρ).mono (fun _ ⟨r, hr⟩ ↦ hr ▸ ⟨Q_rate r, rfl⟩)
  have hg_lip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁| := by
    refine ⟨Real.log (Fintype.card X : ℝ),
      Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos), fun ρ₁ h1 ρ₂ h2 ↦ ?_⟩
    have hs : ∀ u v, 0 < u → 0 < v → g v - g u ≤ Real.log (Fintype.card X : ℝ) * |v - u| :=
      fun u v hu hv ↦ sub_le_iff_le_add'.2 (ciSup_le fun r ↦ by
        linarith [(abs_sub_le_iff.1 (exPrime_lipschitz_Ioi W (Q_rate r) hu hv)).1,
          le_ciSup (hbdd u) r])
    exact abs_sub_le_iff.2 ⟨hs ρ₁ ρ₂ (by linarith) (by linarith),
      by rw [abs_sub_comm ρ₂ ρ₁]; exact hs ρ₂ ρ₁ (by linarith) (by linarith)⟩
  have hsup_eq : ∀ R : ℝ, (⨆ r : Set.Icc (0 : ℝ) R_max, exExPrime W (Q_rate r) R) =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 - ρ.1 * R : ℝ) : EReal) := fun R ↦ by
    simp_rw [exExPrime_eq_dual]; rw [iSup_comm]; refine iSup_congr fun ρ ↦ ?_
    set S : EReal :=
      ⨆ r : Set.Icc (0 : ℝ) R_max, ((exPrime W (Q_rate r) ρ.1 - ρ.1 * R : ℝ) : EReal)
    have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (le_iSup (fun r ↦ ((exPrime W (Q_rate r) ρ.1 - ρ.1 * R : ℝ) : EReal)) r₀)).ne'
    refine le_antisymm
      (iSup_le fun r ↦ EReal.coe_le_coe_iff.2 (by linarith [le_ciSup (hbdd ρ.1) r])) ?_
    induction hS : S with
    | bot => exact False.elim (hS_bot hS)
    | top => exact le_top
    | coe s =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r, hr⟩ := (lt_ciSup_iff (hbdd ρ.1)).1 (by linarith : g ρ.1 - ε < g ρ.1)
      linarith [EReal.coe_le_coe_iff.1 ((le_iSup (fun r' ↦
        ((exPrime W (Q_rate r') ρ.1 - ρ.1 * R : ℝ) : EReal)) r).trans_eq hS)]
  refine ⟨hprimal_eq, hprimal_eq.trans ?_⟩
  simp_rw [hsup_eq]; exact iInf_sourceExponent_add_biconjugate_eq P_V ht g hg_lip

private lemma map_fst_apply_eq_sum {α β : Type*} [Finite α] [Fintype β]
    (P : PMF (α × β)) (a : α) : P.map Prod.fst a = ∑ b : β, P (a, b) := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]; simp

private lemma map_snd_apply_eq_sum {α β : Type*} [Fintype α] [Finite β]
    (P : PMF (α × β)) (b : β) : P.map Prod.snd b = ∑ a : α, P (a, b) := by
  classical
  let _ := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]; simp

private lemma pmf_l1_le_sqrt_two_mul_mutualInfo {X : Type*} [Fintype X] (Q : PMF X)
    (P : PMF (X × X)) (hfst : P.map Prod.fst = Q) (P₀ : PMF (X × X))
    (hP₀ : ∀ z : X × X, P₀ z = Q z.1 * P.map Prod.snd z.2) :
    (∑ z : X × X, |(P z).toReal - (P₀ z).toReal|) ≤ Real.sqrt (2 * pmfMutualInfo P) := by
  classical
  let _ : MeasurableSpace (X × X) := ⊤
  have _ : MeasurableSingletonClass (X × X) := ⟨fun _ ↦ trivial⟩
  let s : Finset (X × X) := Finset.univ.filter (fun z : X × X ↦ (P₀ z).toReal ≤ (P z).toReal)
  have hsum_zero : (∑ z : X × X, ((P z).toReal - (P₀ z).toReal)) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_toReal_eq_one, P₀.sum_toReal_eq_one, sub_self]
  have hsplit := (Finset.sum_add_sum_compl s (fun z ↦ (P z).toReal - (P₀ z).toReal)).symm
  have hl1_eq : (∑ z : X × X, |(P z).toReal - (P₀ z).toReal|) =
      2 * (∑ z ∈ s, ((P z).toReal - (P₀ z).toReal)) := by
    have hcomp : (∑ z ∈ sᶜ, |(P z).toReal - (P₀ z).toReal|) =
        -(∑ z ∈ sᶜ, ((P z).toReal - (P₀ z).toReal)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hlt : (P z).toReal < (P₀ z).toReal := by
        simpa [s, Finset.mem_compl, Finset.mem_filter, not_le] using hz
      rw [abs_of_neg (sub_neg.2 hlt), neg_sub]
    rw [← Finset.sum_add_sum_compl s (fun z ↦ |(P z).toReal - (P₀ z).toReal|),
      Finset.sum_congr rfl fun z hz ↦ abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hz).2),
      hcomp]
    linarith
  have hmeas_sub : P.toMeasure.real (s : Set (X × X)) - P₀.toMeasure.real (s : Set (X × X)) =
      ∑ z ∈ s, ((P z).toReal - (P₀ z).toReal) := by
    have hpm : ∀ M : PMF (X × X), M.toMeasure.real (s : Set (X × X)) = ∑ z ∈ s, (M z).toReal :=
      fun M ↦ by
        rw [measureReal_def, M.toMeasure_apply (by simp), tsum_fintype,
          Finset.sum_indicator_subset _ (Finset.subset_univ s),
          ENNReal.toReal_sum (fun z _ ↦ M.apply_ne_top z)]
    rw [hpm P, hpm P₀, Finset.sum_sub_distrib]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := P.toMeasure)
    (ν := P₀.toMeasure) (s := (s : Set (X × X))) (by simp)
  have hsupp : P.support ⊆ P₀.support := fun ⟨x, x'⟩ hx ↦ by
    rw [PMF.mem_support_iff] at hx ⊢; rw [hP₀]
    refine mul_ne_zero (ne_of_gt ?_) (ne_of_gt ?_)
    · rw [← hfst, map_fst_apply_eq_sum]
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 hx)
        (Finset.single_le_sum (f := fun b ↦ P (x, b)) (fun _ _ ↦ bot_le) (Finset.mem_univ x'))
    · rw [map_snd_apply_eq_sum]
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 hx)
        (Finset.single_le_sum (f := fun a ↦ P (a, x')) (fun _ _ ↦ bot_le) (Finset.mem_univ x))
  have hkl_eq : klDiv P.toMeasure P₀.toMeasure = ENNReal.ofReal (pmfMutualInfo P) := by
    have h1 := klDivPMF_eq_sanovRate P P₀
    rw [klDivPMF_of_support_subset hsupp, TauCeti.Probability.sanovRate_def] at h1
    simp only [Measure.coe_toProbabilityMeasure] at h1
    rw [show discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (P₀ z).toReal) = pmfMutualInfo P by
      rw [pmfMutualInfo_def, hfst]; congr 1; ext z; rw [hP₀, ENNReal.toReal_mul]] at h1
    have htop : klDiv P.toMeasure P₀.toMeasure ≠ ⊤ := fun h ↦ by
      rw [h, EReal.coe_ennreal_top] at h1; exact (EReal.coe_lt_top _).not_ge h1.symm.le
    have h1' : (pmfMutualInfo P : EReal) = ((klDiv P.toMeasure P₀.toMeasure : ℝ≥0∞) : EReal) := h1
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      EReal.coe_eq_coe_iff] at h1'
    rw [h1', ENNReal.ofReal_toReal htop]
  rw [hkl_eq, hmeas_sub, ENNReal.ofReal_le_ofReal_iff (pmfMutualInfo_nonneg P)] at hpinsker
  exact Real.le_sqrt_of_sq_le (by rw [hl1_eq]; nlinarith [hpinsker])

private lemma exExPrime_uniform_cont_of_pos_bhatt
    {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) :
    let D_max : ℝ := 1 + ∑ x : X, ∑ x' : X, bhattacharyyaDist W x x'
    (∀ Q : PMF X, ∀ R : ℝ, 0 ≤ R →
      ((-R : ℝ) : EReal) ≤ exExPrime W Q R ∧ exExPrime W Q R ≤ (D_max : EReal)) ∧
    ∀ (Q : PMF X) {R₁ R₂ η : ℝ}, 0 ≤ R₁ → R₁ ≤ R₂ → 0 < η → R₂ - R₁ ≤ η →
      (exExPrime W Q R₁).toReal - (exExPrime W Q R₂).toReal ≤
        η + Real.sqrt η + D_max * Real.sqrt η + D_max * Real.sqrt (2 * Real.sqrt η) := by
  classical
  intro D_max
  have hD_pos : 0 < D_max := by
    have : 0 ≤ ∑ x : X, ∑ x' : X, bhattacharyyaDist W x x' :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦ bhattacharyyaDist_nonneg W x x'
    dsimp only [D_max]; linarith
  have hmkP0 : ∀ (Q Q' : PMF X), ∃ P₀ : PMF (X × X),
      (∀ z : X × X, P₀ z = Q z.1 * Q' z.2) ∧ P₀ ∈ admissibleJointSet W Q ∧
      pmfMutualInfo P₀ = 0 := fun Q Q' ↦ by
    let P₀ : PMF (X × X) := PMF.ofFintype (fun z : X × X ↦ Q z.1 * Q' z.2) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (tsum_fintype (Q' : X → ℝ≥0∞)).symm.trans Q'.tsum_coe, mul_one]
      exact (tsum_fintype (Q : X → ℝ≥0∞)).symm.trans Q.tsum_coe)
    have hfst : P₀.map Prod.fst = Q := PMF.ext fun x ↦ by
      rw [map_fst_apply_eq_sum]
      simp_rw [show ∀ x', P₀ (x, x') = Q x * Q' x' from fun _ ↦ rfl, ← Finset.mul_sum,
        (tsum_fintype (Q' : X → ℝ≥0∞)).symm.trans Q'.tsum_coe, mul_one]
    have hsnd : P₀.map Prod.snd = Q' := PMF.ext fun x' ↦ by
      rw [map_snd_apply_eq_sum]
      simp_rw [show ∀ x, P₀ (x, x') = Q x * Q' x' from fun _ ↦ rfl, ← Finset.sum_mul,
        (tsum_fintype (Q : X → ℝ≥0∞)).symm.trans Q.tsum_coe, one_mul]
    exact ⟨P₀, fun _ ↦ rfl, ⟨hfst, fun x x' _ ↦ hZ x x'⟩, by
      rw [pmfMutualInfo_def, hfst, hsnd, show (fun z : X × X ↦ (P₀ z).toReal) =
          fun z : X × X ↦ (Q z.1).toReal * (Q' z.2).toReal from funext fun z ↦ by
        change (Q z.1 * Q' z.2).toReal = _; rw [ENNReal.toReal_mul], discreteKLDiv_self]⟩
  have hE_ub : ∀ P : PMF (X × X),
      (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') ≤ D_max := fun P ↦
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (bhattacharyyaDist_nonneg W x x')).trans
      (by simp only [ENNReal.toReal_one, one_mul]; dsimp [D_max]; linarith)
  have hex_bds : ∀ (Q : PMF X) (R : ℝ), 0 ≤ R →
      ((-R : ℝ) : EReal) ≤ exExPrime W Q R ∧ exExPrime W Q R ≤ (D_max : EReal) := fun Q R hR ↦ by
    obtain ⟨P₀, _, hP₀_adm, hP₀_mi⟩ := hmkP0 Q Q
    refine ⟨(EReal.coe_le_coe_iff.2 (by linarith [exPrime_nonneg W Q 1])).trans
      ((exExPrime_eq_dual W Q R).symm ▸ le_iSup
        (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩),
      (exExPrime_antitone W Q hR).trans ?_⟩
    dsimp only; rw [exExPrime_def]
    refine (iInf_le (fun P' : {P' : PMF (X × X) //
        P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ 0} ↦
      (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - 0 : ℝ) : EReal)) ⟨P₀, hP₀_adm, hP₀_mi.le⟩).trans
      (EReal.coe_le_coe_iff.2 (by dsimp only; rw [hP₀_mi, add_zero, sub_zero]; exact hE_ub P₀))
  refine ⟨hex_bds, fun Q R₁ R₂ η hR1 hR12 hη hdiff ↦ ?_⟩
  have hfin : ∀ R ≥ 0, (((exExPrime W Q R).toReal : ℝ) : EReal) = exExPrime W Q R := fun R hR ↦
    EReal.coe_toReal ((hex_bds Q R hR).2.trans_lt (EReal.coe_lt_top D_max)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe (-R)) (hex_bds Q R hR).1).ne'
  suffices h : exExPrime W Q R₁ ≤ exExPrime W Q R₂ + ((η + Real.sqrt η +
      D_max * Real.sqrt η + D_max * Real.sqrt (2 * Real.sqrt η) : ℝ) : EReal) by
    rw [← hfin R₁ hR1, ← hfin R₂ (hR1.trans hR12), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith
  rw [exExPrime_def W Q R₂, EReal.iInf_add_coe]
  refine le_iInf fun ⟨P, hP_adm, hP_mi⟩ ↦ ?_; rw [← EReal.coe_add]
  obtain ⟨P₀, hP₀_apply, hP₀_adm, hP₀_mi⟩ := hmkP0 Q (P.map Prod.snd)
  rcases le_or_gt R₂ (Real.sqrt η) with hsmall | hbig
  · have hdb_le : ∀ x x' : X, bhattacharyyaDist W x x' ≤ D_max := fun x x' ↦ by
      have h1 := Finset.single_le_sum (f := fun u : X ↦ ∑ v : X, bhattacharyyaDist W u v)
        (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ bhattacharyyaDist_nonneg W u v) (Finset.mem_univ x)
      have h2 := Finset.single_le_sum (f := fun v : X ↦ bhattacharyyaDist W x v)
        (fun v _ ↦ bhattacharyyaDist_nonneg W x v) (Finset.mem_univ x')
      dsimp only [D_max]; linarith
    have hE_diff : (∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x') -
        (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') ≤
        D_max * Real.sqrt (2 * pmfMutualInfo P) := by
      have h1 : (∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x') -
          (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') ≤
          ∑ z : X × X, |(P z).toReal - (P₀ z).toReal| * D_max := by
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun x _ ↦ ?_; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun x' _ ↦ ?_; rw [← sub_mul, abs_sub_comm]
        exact (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (bhattacharyyaDist_nonneg W x x')]
          exact mul_le_mul_of_nonneg_left (hdb_le x x') (abs_nonneg _))
      rw [← Finset.sum_mul, mul_comm _ D_max] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pmf_l1_le_sqrt_two_mul_mutualInfo Q P hP_adm.1 P₀ hP₀_apply) hD_pos.le)
    have hP0_le : exExPrime W Q 0 ≤
        ((∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x' : ℝ) : EReal) :=
      (exExPrime_def W Q 0).symm ▸ (iInf_le (fun P' : {P' : PMF (X × X) //
          P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ 0} ↦
        (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          pmfMutualInfo P'.1 - 0 : ℝ) : EReal)) ⟨P₀, hP₀_adm, hP₀_mi.le⟩).trans_eq
        (by dsimp only; rw [hP₀_mi, add_zero, sub_zero])
    refine ((exExPrime_antitone W Q hR1).trans hP0_le).trans (EReal.coe_le_coe_iff.2 ?_)
    have hdm := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : 2 * pmfMutualInfo P ≤ 2 * Real.sqrt η)) hD_pos.le
    linarith [pmfMutualInfo_nonneg P, hη.le, mul_nonneg hD_pos.le (Real.sqrt_nonneg η)]
  · have hR2_pos : 0 < R₂ := lt_of_le_of_lt (Real.sqrt_nonneg _) hbig
    let b : ℝ≥0 := ⟨R₁ / R₂, div_nonneg hR1 hR2_pos.le⟩
    let a : ℝ≥0 := ⟨1 - R₁ / R₂, sub_nonneg.2 ((div_le_one hR2_pos).2 hR12)⟩
    have hab : a + b = 1 := Subtype.ext (by change (1 - R₁ / R₂) + R₁ / R₂ = 1; ring)
    let Pθ : PMF (X × X) := P₀.mix hab P
    have hθ_fst : Pθ.map Prod.fst = Q := PMF.ext fun x ↦ by
      rw [map_fst_apply_eq_sum]
      simp_rw [Pθ, PMF.mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← map_fst_apply_eq_sum, hP₀_adm.1, hP_adm.1, ← add_mul, ← ENNReal.coe_add, hab,
        ENNReal.coe_one, one_mul]
    have hθ_mi : pmfMutualInfo Pθ ≤ (b : ℝ) * pmfMutualInfo P := by
      have hm := pmfMutualInfo_convex_fixed_fst hP₀_adm.1 hP_adm.1 hab
      rwa [hP₀_mi, mul_zero, zero_add] at hm
    have hθ_mi_R1 : pmfMutualInfo Pθ ≤ R₁ :=
      hθ_mi.trans ((mul_le_mul_of_nonneg_left hP_mi (div_nonneg hR1 hR2_pos.le)).trans_eq
        (div_mul_cancel₀ _ hR2_pos.ne'))
    have hPθ_real : ∀ z : X × X,
        (Pθ z).toReal = (a : ℝ) * (P₀ z).toReal + (b : ℝ) * (P z).toReal := fun z ↦ by
      rw [PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (P₀.apply_ne_top z))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (P.apply_ne_top z)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    have hb_eq : (b : ℝ) = R₁ / R₂ := rfl
    have hsum_eq : (∑ x : X, ∑ x' : X, (Pθ (x, x')).toReal * bhattacharyyaDist W x x') =
        (a : ℝ) * (∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x') +
        (R₁ / R₂) * (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') := by
      rw [← hb_eq]; simp_rw [hPθ_real, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have ha_le : (a : ℝ) ≤ Real.sqrt η := by
      rw [show (a : ℝ) = (R₂ - R₁) / R₂ by change 1 - R₁ / R₂ = _; field_simp [hR2_pos.ne'],
        div_le_iff₀ hR2_pos]
      exact hdiff.trans ((Real.mul_self_sqrt hη.le).symm.trans_le
        (mul_le_mul_of_nonneg_left hbig.le (Real.sqrt_nonneg _)))
    have hEP_nn : 0 ≤ ∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x' :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (bhattacharyyaDist_nonneg W x x')
    have hEP0_nn : 0 ≤ ∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x' :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (bhattacharyyaDist_nonneg W x x')
    have hθ_db : (∑ x : X, ∑ x' : X, (Pθ (x, x')).toReal * bhattacharyyaDist W x x') ≤
        (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') +
        D_max * Real.sqrt η := by
      have h1 := mul_le_mul ha_le (hE_ub P₀) hEP0_nn (Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right ((div_le_one hR2_pos).2 hR12) hEP_nn
      linarith
    have hθ_mi_leP : pmfMutualInfo Pθ ≤ pmfMutualInfo P :=
      hθ_mi.trans (mul_le_of_le_one_left (pmfMutualInfo_nonneg P) ((div_le_one hR2_pos).2 hR12))
    refine (exExPrime_def W Q R₁ ▸ iInf_le (fun P' : {P' : PMF (X × X) //
        P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ R₁} ↦
      (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - R₁ : ℝ) : EReal))
      ⟨Pθ, ⟨hθ_fst, fun x x' _ ↦ hZ x x'⟩, hθ_mi_R1⟩).trans (EReal.coe_le_coe_iff.2 ?_)
    dsimp only
    linarith [Real.sqrt_nonneg η, mul_nonneg hD_pos.le (Real.sqrt_nonneg (2 * Real.sqrt η))]

/-- Asymptotic type-wise optimality convergence under positive Bhattacharyya overlap: when
`P_enum k` enumerates all `k`-types supported in `P_V.support` and `Q_k k i` maximizes
`dualRatewiseObj P_V W t · (t * H(P_enum k i))`, `dualPartitionExp P_V W t (Q_k k)` converges to
`csiszarSecondExp P_V W t` as `k → ∞`. Both the finite-`k` equality in Eq. (405) (see
`cor_csiszar_dual_finite_k_counterexample`) and the `k → ∞` limit without `hZ` (see
`cor_csiszar_dual_asymp_zero_bhatt_counterexample`) fail in general. -/
theorem cor_csiszar_dual_typewise_asymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (P_enum : ∀ k, Fin (m k) → PMF V)
    (hP_cov : ∀ k, 0 < k → ∀ P ∈ empTypes V k, P.support ⊆ P_V.support →
      ∃ i : Fin (m k), P_enum k i = P)
    (Q_k : ∀ k, Fin (m k) → PMF X)
    (hopt : ∀ k (i : Fin (m k)) (Q' : PMF X),
      dualRatewiseObj P_V W t Q' (t * pmfShannonEntropyReal (P_enum k i)) ≤
      dualRatewiseObj P_V W t (Q_k k i) (t * pmfShannonEntropyReal (P_enum k i))) :
    Filter.Tendsto (fun k ↦ dualPartitionExp P_V W t (Q_k k))
      Filter.atTop (nhds (csiszarSecondExp P_V W t)) := by
  classical
  obtain ⟨hEx_bds, hEx_uc⟩ := exExPrime_uniform_cont_of_pos_bhatt W hZ
  let D_max : ℝ := 1 + ∑ x : X, ∑ x' : X, bhattacharyyaDist W x x'
  let R_max : ℝ := t * Real.log (P_V.support.ncard : ℝ)
  have hR_max_nn : 0 ≤ R_max :=
    mul_nonneg ht.le (Real.log_nonneg (Nat.one_le_cast.2 (support_ncard_pos P_V)))
  have hex_lb : ∀ (Q : PMF X) (R : ℝ), ((exPrime W Q 1 - R : ℝ) : EReal) ≤ exExPrime W Q R :=
    fun Q R ↦ (exExPrime_eq_dual W Q R).symm ▸ (by
      simpa using le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal))
        ⟨1, le_rfl⟩)
  have hcs_fin : ∃ E_star : ℝ, csiszarSecondExp P_V W t = (E_star : EReal) := by
    have hup : csiszarSecondExp P_V W t ≤ (D_max : EReal) := by
      rw [csiszarSecondExp_def]; refine (iInf_le _ 0).trans ?_
      rw [zero_div, sourceExponent_eq_zero_of_nonpos P_V le_rfl, mul_zero, zero_add]
      exact iSup_le fun Q ↦ (hEx_bds Q 0 le_rfl).2
    have hlow : ((-R_max : ℝ) : EReal) ≤ csiszarSecondExp P_V W t := by
      rw [csiszarSecondExp_def]; refine le_iInf fun R ↦ ?_
      rcases le_or_gt R R_max with hR_le | hR_gt
      · have hex_lb' : ((-R_max : ℝ) : EReal) ≤ ⨆ Q : PMF X, exExPrime W Q R :=
          (EReal.coe_le_coe_iff.2 (by linarith [exPrime_nonneg W (PMF.uniformFintype X) 1])).trans
            ((hex_lb (PMF.uniformFintype X) R).trans
              (le_iSup (fun Q : PMF X ↦ exExPrime W Q R) (PMF.uniformFintype X)))
        simpa using add_le_add (mul_nonneg (EReal.coe_nonneg.2 ht.le)
          (sourceExponent_nonneg _ P_V)) hex_lb'
      · have htop_src := sourceExponent_eq_top_of_gt P_V ((lt_div_iff₀ ht).2 (by linarith))
        have hsup_bot : (⨆ Q : PMF X, exExPrime W Q R) ≠ ⊥ :=
          (lt_of_lt_of_le (EReal.bot_lt_coe _) ((hex_lb (PMF.uniformFintype X) R).trans
            (le_iSup (fun Q : PMF X ↦ exExPrime W Q R) (PMF.uniformFintype X)))).ne'
        rw [htop_src, EReal.coe_mul_top_of_pos ht, EReal.top_add_of_ne_bot hsup_bot]; exact le_top
    exact ⟨(csiszarSecondExp P_V W t).toReal, (EReal.coe_toReal
      (hup.trans_lt (EReal.coe_lt_top D_max)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe (-R_max)) hlow).ne').symm⟩
  obtain ⟨E_star, hE_star⟩ := hcs_fin
  have hle_ub : ∀ k, dualPartitionExp P_V W t (Q_k k) ≤ csiszarSecondExp P_V W t := fun k ↦ by
    rw [← primalPartitionExp_eq_dualPartitionExp P_V W ht (hm k) (Q_k k),
      primalPartitionExp_def, csiszarSecondExp_def]
    exact iInf_mono fun R ↦ add_le_add le_rfl
      (iSup_le fun i ↦ le_iSup (fun Q : PMF X ↦ exExPrime W Q R) (Q_k k i))
  let E_k : ℕ → ℝ := fun k ↦ (dualPartitionExp P_V W t (Q_k k)).toReal
  have hEk_coe : ∀ k, (E_k k : EReal) = dualPartitionExp P_V W t (Q_k k) := fun k ↦ by
    have hlow : ((-(t * sourceExpGallager 1 P_V) : ℝ) : EReal) ≤
        dualPartitionExp P_V W t (Q_k k) := by
      have hfam_nn : 0 ≤ exPrimeFamily W (Q_k k) 1 :=
        (exPrimeFamily_bounds W (Q_k k) zero_le_one).1
      have h1 : ((-(t * sourceExpGallager 1 P_V) : ℝ) : EReal) ≤
          exPrimeOverline W (Q_k k) 1 - ((t * sourceExpGallager 1 P_V : ℝ) : EReal) := by
        rw [exPrimeOverline_eq_concaveHullIciOne W (Q_k k) le_rfl]
        have h0 : ((0 : ℝ) : EReal) ≤ concaveHullIciOne (exPrimeFamily W (Q_k k)) 1 :=
          (EReal.coe_le_coe_iff.2 hfam_nn).trans
            (concaveHullIciOne_ge_self (exPrimeFamily W (Q_k k)) le_rfl)
        simpa [EReal.coe_zero, zero_sub, EReal.coe_neg] using EReal.sub_le_sub h0 le_rfl
      exact h1.trans (dualPartitionExp_def P_V W t (Q_k k) ▸
        le_iSup (fun lam : {lam : ℝ // 1 ≤ lam} ↦
          exPrimeOverline W (Q_k k) lam.1 - ((t * sourceExpGallager lam.1 P_V : ℝ) : EReal))
          ⟨1, le_rfl⟩)
    exact EReal.coe_toReal ((hle_ub k).trans_eq hE_star |>.trans_lt (EReal.coe_lt_top E_star)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe _) hlow).ne'
  have hEk_le : ∀ k, E_k k ≤ E_star := fun k ↦
    EReal.coe_le_coe_iff.1 ((hEk_coe k).symm ▸ (hle_ub k).trans_eq hE_star)
  have hEk_tend : Tendsto E_k atTop (nhds E_star) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hmod_tend : Tendsto (fun η : ℝ ↦
        η + Real.sqrt η + D_max * Real.sqrt η + D_max * Real.sqrt (2 * Real.sqrt η))
        (nhds 0) (nhds 0) := by
      have h1 : Tendsto Real.sqrt (nhds 0) (nhds 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      have h2 : Tendsto (fun η : ℝ ↦ Real.sqrt (2 * Real.sqrt η)) (nhds 0) (nhds 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp (by simpa using h1.const_mul 2)
      simpa using (((tendsto_id.add h1).add (h1.const_mul D_max)).add (h2.const_mul D_max))
    obtain ⟨η₀, hη₀_pos, hη₀_bound⟩ := Metric.tendsto_nhds_nhds.1 hmod_tend (ε / 2) (half_pos hε)
    let η : ℝ := min (η₀ / 2) 1
    have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) zero_lt_one
    have hη_mod : η + Real.sqrt η + D_max * Real.sqrt η + D_max * Real.sqrt (2 * Real.sqrt η) <
        ε / 2 := (abs_lt.1 (by simpa [Real.dist_eq] using hη₀_bound (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη₀_pos)))).2
    have huc_ereal : ∀ (Q : PMF X) {R₁ R₂ : ℝ}, 0 ≤ R₁ → R₁ ≤ R₂ → R₂ - R₁ ≤ η →
        exExPrime W Q R₁ ≤ exExPrime W Q R₂ + ((ε / 2 : ℝ) : EReal) :=
      fun Q R₁ R₂ h1 h12 hdiff ↦ by
        have hfin : ∀ R ≥ 0, (((exExPrime W Q R).toReal : ℝ) : EReal) = exExPrime W Q R :=
          fun R hR ↦ EReal.coe_toReal ((hEx_bds Q R hR).2.trans_lt (EReal.coe_lt_top D_max)).ne
            (lt_of_lt_of_le (EReal.bot_lt_coe (-R)) (hEx_bds Q R hR).1).ne'
        rw [← hfin R₁ h1, ← hfin R₂ (h1.trans h12), ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [hEx_uc Q h1 h12 hη_pos hdiff]
    let S := P_V.support.toFinset
    obtain ⟨v₀, hv₀⟩ := P_V.support_nonempty
    have hS_ne : S.Nonempty := ⟨v₀, Set.mem_toFinset.2 hv₀⟩
    let P_dirac : PMF V := PMF.pure v₀
    let P_unif : PMF V := PMF.ofFintype (fun v ↦ if v ∈ S then ((S.card : ℝ≥0∞))⁻¹ else 0) (by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun v : V ↦ v ∈ S) = S by ext; simp,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hS_ne.card_pos.ne') (ENNReal.natCast_ne_top _)])
    let H_mix : ℝ → ℝ := fun s ↦
      ∑ v : V, Real.negMulLog ((1 - s) * (P_dirac v).toReal + s * (P_unif v).toReal)
    have hH0 : H_mix 0 = 0 := by
      have heq : H_mix 0 = pmfShannonEntropyReal P_dirac := by
        rw [pmfShannonEntropyReal_def]; dsimp only [H_mix]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [sub_zero, one_mul, zero_mul, add_zero]
      rw [heq, pmfShannonEntropyReal_def, Finset.sum_eq_single v₀]
      · simp [P_dirac]
      · intro v _ hvv; simp [P_dirac, PMF.pure_apply, hvv]
      · intro h; exact False.elim (h (Finset.mem_univ v₀))
    have hH1 : H_mix 1 = Real.log (P_V.support.ncard : ℝ) := by
      have heq : H_mix 1 = ∑ v : V, Real.negMulLog (P_unif v).toReal := by
        dsimp only [H_mix]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [sub_self, zero_mul, zero_add, one_mul]
      rw [heq, show (P_V.support.ncard : ℝ) = (S.card : ℝ) by
          rw [Set.ncard_eq_toFinset_card' P_V.support],
        (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [P_unif, hv]).symm,
        Finset.sum_congr rfl fun v hv ↦ show Real.negMulLog (P_unif v).toReal =
          Real.log (S.card : ℝ) / (S.card : ℝ) from by
            rw [show (P_unif v).toReal = (S.card : ℝ)⁻¹ by simp [P_unif, hv, ENNReal.toReal_inv],
              Real.negMulLog, Real.log_inv]; ring,
        Finset.sum_const, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.2 hS_ne.card_pos.ne']
    have hcont : Continuous H_mix := by dsimp only [H_mix]; fun_prop
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn)
      (η / (t * Fintype.card V)) (div_pos hη_pos (mul_pos ht (Nat.cast_pos.2 Fintype.card_pos)))
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
    refine ⟨max N₁ 1, fun k hkN ↦ ?_⟩
    have hk_pos : 0 < k := by omega
    have hk_lt_δ : (Fintype.card V : ℝ) / (k : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.2 hk_pos)).2
      (calc (Fintype.card V : ℝ) < (N₁ : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hN₁
        _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 ((le_max_left N₁ 1).trans hkN)) hδ_pos.le
        _ = δ * (k : ℝ) := mul_comm _ _)
    have hdist_ok : (E_star : EReal) ≤ (E_k k : EReal) + ((ε / 2 : ℝ) : EReal) := by
      rw [hEk_coe k, ← primalPartitionExp_eq_dualPartitionExp P_V W ht (hm k) (Q_k k),
        primalPartitionExp_def, EReal.iInf_add_coe]
      refine le_iInf fun R ↦ ?_
      rcases lt_or_ge R_max R with hR_gt | hR_le
      · have htop_src := sourceExponent_eq_top_of_gt P_V ((lt_div_iff₀ ht).2 (by linarith))
        have hsup_bot : (⨆ j : Fin (m k), exExPrime W (Q_k k j) R) ≠ ⊥ :=
          (lt_of_lt_of_le (EReal.bot_lt_coe _) ((hex_lb (Q_k k ⟨0, hm k⟩) R).trans
            (le_iSup (fun j : Fin (m k) ↦ exExPrime W (Q_k k j) R) ⟨0, hm k⟩))).ne'
        rw [htop_src, EReal.coe_mul_top_of_pos ht, EReal.top_add_of_ne_bot hsup_bot,
          EReal.top_add_coe]
        exact le_top
      · have hred : ∀ R' ∈ Set.Icc (0 : ℝ) R_max,
            (⨆ Q' : PMF X, exExPrime W Q' R') ≤
              (⨆ j : Fin (m k), exExPrime W (Q_k k j) R') + ((ε / 2 : ℝ) : EReal) :=
            fun R' hR' ↦ by
          have hle0 : H_mix 0 ≤ R' / t := by rw [hH0]; exact div_nonneg hR'.1 ht.le
          have hle1 : R' / t ≤ H_mix 1 := by
            rw [hH1]; exact (div_le_iff₀ ht).2 (by linarith [hR'.2])
          obtain ⟨s, hs, hs_eq⟩ :=
            intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hle0, hle1⟩
          let a : ℝ≥0 := ⟨1 - s, sub_nonneg.2 hs.2⟩
          let b : ℝ≥0 := ⟨s, hs.1⟩
          have hab : a + b = 1 := Subtype.ext (by change 1 - s + s = 1; ring)
          let Q_mix : PMF V := P_dirac.mix hab P_unif
          have hQ_mix_supp : Q_mix.support ⊆ P_V.support := fun v hv ↦ by
            rw [PMF.mem_support_iff] at hv; by_contra hnv
            have hvd : P_dirac v = 0 := by
              simp [P_dirac, PMF.pure_apply, show v ≠ v₀ from fun heq ↦ hnv (heq ▸ hv₀)]
            have hvu : P_unif v = 0 := by simp [P_unif, show v ∉ S by simpa [S] using hnv]
            apply hv; simp [Q_mix, hvd, hvu]
          have hH_mix_eq : pmfShannonEntropyReal Q_mix = R' / t := by
            rw [pmfShannonEntropyReal_def, ← hs_eq]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [PMF.mix_apply, ENNReal.toReal_add
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (P_dirac.apply_ne_top v))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (P_unif.apply_ne_top v)),
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; rfl
          obtain ⟨P_k, hPk_mem, hPk_supp, hPk_l1⟩ :=
            exists_empTypes_support_subset_l1_le hk_pos Q_mix
          have hH_diff : |pmfShannonEntropyReal P_k - pmfShannonEntropyReal Q_mix| ≤ η / t := by
            rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦
              (hδ_uc _ ⟨ENNReal.toReal_nonneg,
                  ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
                _ ⟨ENNReal.toReal_nonneg,
                  ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
                (by
                  rw [Real.dist_eq]
                  exact ((Finset.single_le_sum (fun u _ ↦ abs_nonneg ((P_k u).toReal -
                    (Q_mix u).toReal)) (Finset.mem_univ v)).trans hPk_l1).trans_lt
                    hk_lt_δ)).le).trans_eq ?_)
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [(Nat.cast_ne_zero.2 Fintype.card_pos.ne'), ht.ne']
          have hRi_diff : |t * pmfShannonEntropyReal P_k - R'| ≤ η := by
            rw [show t * pmfShannonEntropyReal P_k - R' =
                t * (pmfShannonEntropyReal P_k - pmfShannonEntropyReal Q_mix) by
              rw [hH_mix_eq]; field_simp [ht.ne'], abs_mul, abs_of_pos ht]
            exact (mul_le_mul_of_nonneg_left hH_diff ht.le).trans_eq (mul_div_cancel₀ _ ht.ne')
          have hPk_V : P_k.support ⊆ P_V.support := hPk_supp.trans hQ_mix_supp
          obtain ⟨i, hi⟩ := hP_cov k hk_pos P_k hPk_mem hPk_V
          let R_i : ℝ := t * pmfShannonEntropyReal P_k
          have hRi_nn : 0 ≤ R_i := mul_nonneg ht.le (pmfShannonEntropyReal_nonneg P_k)
          have hsrc_lt_top : sourceExponent (R_i / t) P_V < ⊤ := by
            rw [show R_i / t = pmfShannonEntropyReal P_k by dsimp [R_i]; field_simp [ht.ne']]
            exact (iInf_le (fun Q₀ : {Q₀ : PMF V // pmfShannonEntropyReal P_k ≤
                pmfShannonEntropyReal Q₀} ↦ klDivPMF Q₀.1 P_V) ⟨P_k, le_rfl⟩).trans_lt
              (by rw [klDivPMF_of_support_subset hPk_V]; exact EReal.coe_lt_top _)
          have hsrc_coe : (t : EReal) * sourceExponent (R_i / t) P_V =
              ((t * (sourceExponent (R_i / t) P_V).toReal : ℝ) : EReal) := by
            rw [EReal.coe_mul, EReal.coe_toReal hsrc_lt_top.ne
              (lt_of_lt_of_le (EReal.bot_lt_coe 0) (sourceExponent_nonneg _ P_V)).ne']
          have hQ_opt : ∀ Q' : PMF X, exExPrime W Q' R_i ≤ exExPrime W (Q_k k i) R_i := fun Q' ↦ by
            have ho := hopt k i Q'
            rwa [hi, dualRatewiseObj_eq P_V W ht Q' R_i, dualRatewiseObj_eq P_V W ht (Q_k k i) R_i,
              hsrc_coe, EReal.add_le_add_iff_coe_left] at ho
          refine iSup_le fun Q' ↦ ?_
          have hQi : exExPrime W Q' R' ≤ exExPrime W (Q_k k i) R' + ((ε / 2 : ℝ) : EReal) := by
            rcases le_or_gt R_i R' with hle | hgt
            · exact (exExPrime_antitone W Q' hle).trans ((hQ_opt Q').trans
                (huc_ereal (Q_k k i) hRi_nn hle (by linarith [(abs_le.1 hRi_diff).1])))
            · exact (huc_ereal Q' hR'.1 hgt.le (by linarith [(abs_le.1 hRi_diff).2])).trans
                (add_le_add ((hQ_opt Q').trans (exExPrime_antitone W (Q_k k i) hgt.le)) le_rfl)
          exact hQi.trans (add_le_add (le_iSup (fun j ↦ exExPrime W (Q_k k j) R') i) le_rfl)
        have hstep : ∀ R' ∈ Set.Icc (0 : ℝ) R_max,
            (E_star : EReal) ≤ (t : EReal) * sourceExponent (R' / t) P_V +
              (⨆ j : Fin (m k), exExPrime W (Q_k k j) R') + ((ε / 2 : ℝ) : EReal) := fun R' hR' ↦
          ((hE_star ▸ csiszarSecondExp_def P_V W t ▸ iInf_le _ R').trans
            (add_le_add le_rfl (hred R' hR'))).trans_eq (add_assoc _ _ _).symm
        rcases lt_or_ge R 0 with hR_neg | hR_nn
        · refine (hstep 0 ⟨le_rfl, hR_max_nn⟩).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
          · rw [sourceExponent_eq_zero_of_nonpos P_V
                (div_nonpos_of_nonpos_of_nonneg hR_neg.le ht.le),
              zero_div, sourceExponent_eq_zero_of_nonpos P_V le_rfl]
          · exact iSup_mono fun j ↦ exExPrime_antitone W (Q_k k j) hR_neg.le
        · exact hstep R ⟨hR_nn, hR_le⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hdist_ok
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hEk_le k))]; linarith
  rw [show (fun k ↦ dualPartitionExp P_V W t (Q_k k)) = fun k ↦ (E_k k : EReal) from
      funext fun k ↦ (hEk_coe k).symm, hE_star, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦
    (EReal.coe_le_coe_iff.2 (hEk_le k)).trans_lt hb⟩
  induction a with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_lt_of_ge le_top ha)
  | coe r =>
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hEk_tend (E_star - r)
      (sub_pos.2 (EReal.coe_lt_coe_iff.1 ha))
    exact Filter.eventually_atTop.2 ⟨N, fun k hk ↦ by
      have hk' := hN k hk; rw [Real.dist_eq, abs_lt] at hk'
      exact EReal.coe_lt_coe_iff.2 (by linarith)⟩

private lemma finiteK_bhattCoeff
    (W : DiscreteChannel (Option (Fin 9)) (Option (Option (Fin 9))))
    (hWnone : W none = (PMF.pure none).mix
      (add_tsub_cancel_of_le (pow_le_one₀ (by positivity) (by norm_num)) :
        ((2 : ℝ≥0)⁻¹ ^ 25 : ℝ≥0) + (1 - (2 : ℝ≥0)⁻¹ ^ 25 : ℝ≥0) = 1)
      (PMF.pure (some none)))
    (hWsome : ∀ j : Fin 9, W (some j) = (PMF.pure none).mix
      (add_tsub_cancel_of_le (pow_le_one₀ (by positivity) (by norm_num)) :
        ((2 : ℝ≥0)⁻¹ ^ 7 : ℝ≥0) + (1 - (2 : ℝ≥0)⁻¹ ^ 7 : ℝ≥0) = 1)
      (PMF.pure (some (some j)))) :
    (∀ j : Fin 9, InformationTheory.bhattacharyyaCoeff W none (some j) = (2 : ℝ)⁻¹ ^ 16) ∧
    (∀ i j : Fin 9, i ≠ j →
      InformationTheory.bhattacharyyaCoeff W (some i) (some j) = (2 : ℝ)⁻¹ ^ 7) := by
  have hsq16 : Real.sqrt ((2 : ℝ)⁻¹ ^ 25 * (2 : ℝ)⁻¹ ^ 7) = (2 : ℝ)⁻¹ ^ 16 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
  have hsq7 : Real.sqrt ((2 : ℝ)⁻¹ ^ 7 * (2 : ℝ)⁻¹ ^ 7) = (2 : ℝ)⁻¹ ^ 7 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hnone_apply : ∀ y : Option (Option (Fin 9)), (W none y).toReal =
      if y = none then (2 : ℝ)⁻¹ ^ 25 else if y = some none then 1 - (2 : ℝ)⁻¹ ^ 25 else 0 := by
    intro y; rw [hWnone, PMF.mix_apply]
    rcases y with _ | (_ | j)
    · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))]
      simp
    · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))]
      simp; norm_num
    · simp
  have hsome_apply : ∀ (j : Fin 9) (y : Option (Option (Fin 9))), (W (some j) y).toReal =
      if y = none then (2 : ℝ)⁻¹ ^ 7
      else if y = some (some j) then 1 - (2 : ℝ)⁻¹ ^ 7 else 0 := by
    intro j y; rw [hWsome j, PMF.mix_apply]
    rcases y with _ | (_ | i)
    · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))]
      simp
    · simp
    · by_cases hij : i = j
      · subst hij
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))]
        simp; norm_num
      · simp [hij]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_option, Fintype.sum_option]
    simp only [hnone_apply, hsome_apply, ↓reduceIte, Option.some.injEq, reduceCtorEq, mul_zero,
      zero_mul, Real.sqrt_zero, Finset.sum_const_zero, add_zero]
    exact hsq16
  · rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_option, Fintype.sum_option]
    simp only [hsome_apply, ↓reduceIte, Option.some.injEq, reduceCtorEq, mul_zero, Real.sqrt_zero]
    have hsum0 : ∑ x : Fin 9, Real.sqrt ((if x = i then 1 - (2 : ℝ)⁻¹ ^ 7 else 0) *
        (if x = j then 1 - (2 : ℝ)⁻¹ ^ 7 else 0)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxi : x = i
        · subst hxi; simp [hij]
        · simp [hxi]
    rw [hsum0, add_zero, add_zero]; exact hsq7

private lemma finiteK_bhattDist_eval
    {W : DiscreteChannel (Option (Fin 9)) (Option (Option (Fin 9)))}
    (hns : ∀ j : Fin 9, InformationTheory.bhattacharyyaCoeff W none (some j) = (2 : ℝ)⁻¹ ^ 16)
    (hss : ∀ i j : Fin 9, i ≠ j →
      InformationTheory.bhattacharyyaCoeff W (some i) (some j) = (2 : ℝ)⁻¹ ^ 7) :
    (∀ j : Fin 9, bhattacharyyaDist W none (some j) = 16 * Real.log 2) ∧
    (∀ j : Fin 9, bhattacharyyaDist W (some j) none = 16 * Real.log 2) ∧
    (∀ i j : Fin 9, i ≠ j → bhattacharyyaDist W (some i) (some j) = 7 * Real.log 2) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [bhattacharyyaDist_def, hns j, inv_pow, Real.log_inv, Real.log_pow, neg_neg]; norm_num
  · rw [bhattacharyyaDist_def, InformationTheory.bhattacharyyaCoeff_comm, hns j, inv_pow,
      Real.log_inv, Real.log_pow, neg_neg]; norm_num
  · rw [bhattacharyyaDist_def, hss i j hij, inv_pow, Real.log_inv, Real.log_pow, neg_neg]
    norm_num

/-- Finite-`k` counterexample to the literal type-wise equality Eq. (405) in Corollary
`cor-csiszar-dual` even under `∀ x x', bhattacharyyaCoeff W x x' ≠ 0` and full source-type
coverage: for `V = Fin 8`, `P_V = uniformFintype (Fin 8)`, `t = 1`, `k = 1`,
`X = Option (Fin 9)`, `Y = Option (Option (Fin 9))`, every `1`-type has `H(P_i) = 0`, forcing
the rate-wise optimizer `Q_1 i = Q_star` (`11/29` at `none`, `2/29` at each `some j`), which
achieves `dualPartitionExp P_V W 1 Q_1 < 0 < csiszarSecondExp P_V W 1`. -/
theorem cor_csiszar_dual_finite_k_counterexample :
    let P_V : PMF (Fin 8) := PMF.uniformFintype (Fin 8)
    let W : DiscreteChannel (Option (Fin 9)) (Option (Option (Fin 9))) := fun x ↦ match x with
      | none => (PMF.pure none).mix
          (add_tsub_cancel_of_le (pow_le_one₀ (by positivity) (by norm_num)) :
            ((2 : ℝ≥0)⁻¹ ^ 25 : ℝ≥0) + (1 - (2 : ℝ≥0)⁻¹ ^ 25 : ℝ≥0) = 1)
          (PMF.pure (some none))
      | some j => (PMF.pure none).mix
          (add_tsub_cancel_of_le (pow_le_one₀ (by positivity) (by norm_num)) :
            ((2 : ℝ≥0)⁻¹ ^ 7 : ℝ≥0) + (1 - (2 : ℝ≥0)⁻¹ ^ 7 : ℝ≥0) = 1)
          (PMF.pure (some (some j)))
    let Q_star : PMF (Option (Fin 9)) := (PMF.pure none).mix
      (by norm_num : (11 / 29 : ℝ≥0) + (18 / 29 : ℝ≥0) = 1)
      ((PMF.uniformFintype (Fin 9)).map some)
    let P_enum : Fin 8 → PMF (Fin 8) := fun i ↦ PMF.pure i
    let Q_1 : Fin 8 → PMF (Option (Fin 9)) := fun _ ↦ Q_star
    (∀ x x' : Option (Fin 9), InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) ∧
    (∀ P ∈ empTypes (Fin 8) 1, P.support ⊆ P_V.support → ∃ i : Fin 8, P_enum i = P) ∧
    (∀ (i : Fin 8) (Q' : PMF (Option (Fin 9))),
      dualRatewiseObj P_V W 1 Q' (1 * pmfShannonEntropyReal (P_enum i)) ≤
        dualRatewiseObj P_V W 1 (Q_1 i) (1 * pmfShannonEntropyReal (P_enum i))) ∧
    dualPartitionExp P_V W 1 Q_1 < 0 ∧
    (0 : EReal) < csiszarSecondExp P_V W 1 ∧
    dualPartitionExp P_V W 1 Q_1 < csiszarSecondExp P_V W 1 := by
  classical
  intro P_V W Q_star P_enum Q_1
  obtain ⟨hZ_ns, hZ_ss⟩ := finiteK_bhattCoeff W rfl (fun _ ↦ rfl)
  obtain ⟨hd_ns, hd_sn, hd_ss⟩ := finiteK_bhattDist_eval hZ_ns hZ_ss
  have hZ : ∀ x x' : Option (Fin 9), InformationTheory.bhattacharyyaCoeff W x x' ≠ 0 := by
    intro x x'
    rcases x with _ | i <;> rcases x' with _ | j
    · rw [InformationTheory.bhattacharyyaCoeff_self]; exact one_ne_zero
    · rw [hZ_ns j]; positivity
    · rw [InformationTheory.bhattacharyyaCoeff_comm, hZ_ns i]; positivity
    · by_cases hij : i = j
      · subst hij; rw [InformationTheory.bhattacharyyaCoeff_self]; exact one_ne_zero
      · rw [hZ_ss i j hij]; positivity
  have hcov : ∀ P ∈ empTypes (Fin 8) 1, P.support ⊆ P_V.support →
      ∃ i : Fin 8, P_enum i = P := fun P hP _ ↦ by
    obtain ⟨v, rfl⟩ := (mem_empTypes_iff zero_lt_one P).1 hP
    refine ⟨v 0, PMF.ext fun a ↦ ?_⟩
    rw [empType_apply, Finset.card_filter]; simp only [Fin.sum_univ_one, P_enum, PMF.pure_apply]
    by_cases h : a = v 0
    · subst h; simp
    · simp [h, Ne.symm h]
  have hH0 : ∀ i : Fin 8, pmfShannonEntropyReal (P_enum i) = 0 := fun i ↦ by
    rw [pmfShannonEntropyReal_def, Finset.sum_eq_single i]
    · simp [P_enum]
    · intro b _ hb; simp [P_enum, PMF.pure_apply, hb]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hQstar_none : (Q_star none).toReal = 11 / 29 := by
    have hmap : ((PMF.uniformFintype (Fin 9)).map some) none = 0 := by
      rw [PMF.map_apply, tsum_fintype]; simp
    simp only [Q_star, PMF.mix_apply, PMF.pure_apply, ↓reduceIte, mul_one, hmap, mul_zero,
      add_zero]
    rw [ENNReal.coe_div (by norm_num), ENNReal.toReal_div]; norm_num
  have hQstar_some : ∀ j : Fin 9, (Q_star (some j)).toReal = 2 / 29 := fun j ↦ by
    have hmap : ((PMF.uniformFintype (Fin 9)).map some) (some j) = (9 : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
      · simp [PMF.uniformFintype_apply]
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp only [Q_star, PMF.mix_apply, PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero,
      zero_add, hmap]
    rw [ENNReal.toReal_mul, ENNReal.coe_div (by norm_num), ENNReal.toReal_div,
      ENNReal.toReal_inv]; norm_num
  have hrow_sum : ∀ x : Option (Fin 9),
      (∑ x' : Option (Fin 9), (Q_star x').toReal * bhattacharyyaDist W x x') =
        (288 / 29) * Real.log 2 := fun x ↦ by
    rw [Fintype.sum_option]
    rcases x with _ | i
    · rw [bhattacharyyaDist_self, mul_zero, zero_add]
      simp_rw [hd_ns, hQstar_some]; simp [Finset.sum_const]; ring
    · rw [hd_sn i, hQstar_none, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        bhattacharyyaDist_self, mul_zero, zero_add]
      have hsub : ∑ j ∈ Finset.univ.erase i, (Q_star (some j)).toReal *
          bhattacharyyaDist W (some i) (some j) =
          ∑ _ ∈ Finset.univ.erase i, (2 / 29) * (7 * Real.log 2) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hQstar_some j, hd_ss i j (Ne.symm (Finset.mem_erase.1 hj).1)]
      rw [hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      norm_num; ring
  have hcol_sum : ∀ x' : Option (Fin 9),
      (∑ x : Option (Fin 9), (Q_star x).toReal * bhattacharyyaDist W x x') =
        (288 / 29) * Real.log 2 := fun x' ↦ by
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (hrow_sum x')
    rw [bhattacharyyaDist_def, bhattacharyyaDist_def, InformationTheory.bhattacharyyaCoeff_comm]
  have hEx_ub : ∀ Q' : PMF (Option (Fin 9)),
      exExPrime W Q' 0 ≤ (((288 / 29) * Real.log 2 : ℝ) : EReal) := fun Q' ↦ by
    let P_prod : PMF (Option (Fin 9) × Option (Fin 9)) :=
      PMF.ofFintype (fun z ↦ Q' z.1 * Q_star z.2) (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (tsum_fintype _).symm.trans Q_star.tsum_coe, mul_one]
        exact (tsum_fintype _).symm.trans Q'.tsum_coe)
    have hfst : P_prod.map Prod.fst = Q' := PMF.ext fun x ↦ by
      rw [map_fst_apply_eq_sum]
      simp_rw [show ∀ x', P_prod (x, x') = Q' x * Q_star x' from fun _ ↦ rfl,
        ← Finset.mul_sum, (tsum_fintype _).symm.trans Q_star.tsum_coe, mul_one]
    have hsnd : P_prod.map Prod.snd = Q_star := PMF.ext fun x' ↦ by
      rw [map_snd_apply_eq_sum]
      simp_rw [show ∀ x, P_prod (x, x') = Q' x * Q_star x' from fun _ ↦ rfl,
        ← Finset.sum_mul, (tsum_fintype _).symm.trans Q'.tsum_coe, one_mul]
    have hmi : pmfMutualInfo P_prod = 0 := by
      rw [pmfMutualInfo_def, hfst, hsnd, show (fun z : Option (Fin 9) × Option (Fin 9) ↦
          (P_prod z).toReal) = fun z ↦ (Q' z.1).toReal * (Q_star z.2).toReal from funext fun z ↦ by
        change (Q' z.1 * Q_star z.2).toReal = _; rw [ENNReal.toReal_mul], discreteKLDiv_self]
    rw [exExPrime_def]
    refine (iInf_le (fun P' : {P' : PMF (Option (Fin 9) × Option (Fin 9)) //
        P' ∈ admissibleJointSet W Q' ∧ pmfMutualInfo P' ≤ 0} ↦
      (((∑ x, ∑ x', (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - 0 : ℝ) : EReal))
      ⟨P_prod, ⟨hfst, fun x x' _ ↦ hZ x x'⟩, hmi.le⟩).trans_eq ?_
    dsimp only; rw [hmi, add_zero, sub_zero]; congr 1
    simp_rw [show ∀ x x', (P_prod (x, x')).toReal = (Q' x).toReal * (Q_star x').toReal from
      fun x x' ↦ by change (Q' x * Q_star x').toReal = _; rw [ENNReal.toReal_mul],
      mul_assoc, ← Finset.mul_sum, hrow_sum, ← Finset.sum_mul, Q'.sum_toReal_eq_one, one_mul]
  have hEx_Qstar : exExPrime W Q_star 0 = (((288 / 29) * Real.log 2 : ℝ) : EReal) := by
    refine le_antisymm (hEx_ub Q_star) ?_
    rw [exExPrime_def]; refine le_iInf fun ⟨P, hP_adm, hP_mi⟩ ↦ ?_
    dsimp only
    have hmi0 : pmfMutualInfo P = 0 := le_antisymm hP_mi (pmfMutualInfo_nonneg P)
    let P₀ : PMF (Option (Fin 9) × Option (Fin 9)) :=
      PMF.ofFintype (fun z ↦ Q_star z.1 * P.map Prod.snd z.2) (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (P.map Prod.snd).tsum_coe, mul_one]
        exact (tsum_fintype _).symm.trans Q_star.tsum_coe)
    have hl1_0 : ∑ z : Option (Fin 9) × Option (Fin 9), |(P z).toReal - (P₀ z).toReal| = 0 := by
      have hle := pmf_l1_le_sqrt_two_mul_mutualInfo Q_star P hP_adm.1 P₀ (fun _ ↦ rfl)
      rw [hmi0, mul_zero, Real.sqrt_zero] at hle
      exact le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hP_eq : ∀ x x', (P (x, x')).toReal = (Q_star x).toReal * (P.map Prod.snd x').toReal :=
      fun x x' ↦ by
        have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1 hl1_0
          (x, x') (Finset.mem_univ _)
        rw [abs_eq_zero, sub_eq_zero] at hmem
        simpa [P₀, ENNReal.toReal_mul] using hmem
    rw [hmi0, add_zero, sub_zero, EReal.coe_le_coe_iff]
    refine le_of_eq ?_
    calc (288 / 29) * Real.log 2
        = ∑ x' : Option (Fin 9), (P.map Prod.snd x').toReal * ((288 / 29) * Real.log 2) := by
          rw [← Finset.sum_mul, (P.map Prod.snd).sum_toReal_eq_one, one_mul]
      _ = ∑ x' : Option (Fin 9), ∑ x : Option (Fin 9),
            ((Q_star x).toReal * (P.map Prod.snd x').toReal) * bhattacharyyaDist W x x' := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [← hcol_sum x', Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : Option (Fin 9), ∑ x' : Option (Fin 9),
            (P (x, x')).toReal * bhattacharyyaDist W x x' := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun x' _ ↦ by rw [hP_eq x x']
  have hopt : ∀ (i : Fin 8) (Q' : PMF (Option (Fin 9))),
      dualRatewiseObj P_V W 1 Q' (1 * pmfShannonEntropyReal (P_enum i)) ≤
        dualRatewiseObj P_V W 1 (Q_1 i) (1 * pmfShannonEntropyReal (P_enum i)) := fun i Q' ↦ by
    rw [hH0 i, mul_zero, dualRatewiseObj_eq P_V W one_pos, dualRatewiseObj_eq P_V W one_pos,
      zero_div, sourceExponent_eq_zero_of_nonpos P_V le_rfl, mul_zero, zero_add, zero_add]
    exact (hEx_ub Q').trans_eq hEx_Qstar.symm
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hdual_neg : dualPartitionExp P_V W 1 Q_1 < 0 := by
    rw [← primalPartitionExp_eq_dualPartitionExp P_V W one_pos (by decide : 0 < 8) Q_1,
      primalPartitionExp_def]
    have hsrc0 : sourceExponent (Real.log 8 / 1) P_V = 0 := by
      rw [div_one]; refine le_antisymm ?_ (sourceExponent_nonneg _ P_V)
      have hH_PV : pmfShannonEntropyReal P_V = Real.log 8 := by
        rw [pmfShannonEntropyReal_def]
        have heq : ∀ v : Fin 8, Real.negMulLog (P_V v).toReal = Real.log 8 / 8 := fun v ↦ by
          simp [P_V, PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]; ring
        simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [sourceExponent_def]
      exact (iInf_le (fun Q : {Q : PMF (Fin 8) // Real.log 8 ≤ pmfShannonEntropyReal Q} ↦
        klDivPMF Q.1 P_V) ⟨P_V, hH_PV.ge⟩).trans_eq (klDivPMF_self P_V)
    let P_diag : PMF (Option (Fin 9) × Option (Fin 9)) :=
      PMF.ofFintype (fun z ↦ if z.1 = z.2 then Q_star z.1 else 0) (by
        rw [Fintype.sum_prod_type]
        have heq : ∑ x : Option (Fin 9), ∑ x' : Option (Fin 9),
            (if (x, x').1 = (x, x').2 then Q_star (x, x').1 else 0) =
            ∑ x : Option (Fin 9), Q_star x :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_eq_single x]
            · simp
            · intro b _ hb; simp [hb.symm]
            · simp
        rw [heq]; exact (tsum_fintype _).symm.trans Q_star.tsum_coe)
    have hdiag_fst : P_diag.map Prod.fst = Q_star := PMF.ext fun x ↦ by
      rw [map_fst_apply_eq_sum]
      simp [P_diag, Finset.mem_univ]
    have hdiag_snd : P_diag.map Prod.snd = Q_star := PMF.ext fun x' ↦ by
      rw [map_snd_apply_eq_sum]
      simp [P_diag, eq_comm, Finset.mem_univ]
    have hdiag_mi : pmfMutualInfo P_diag = pmfShannonEntropyReal Q_star := by
      rw [pmfMutualInfo_def, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, Fintype.sum_prod_type,
        hdiag_fst, hdiag_snd]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · by_cases hqx : Q_star x = 0
        · simp [P_diag, hqx]
        · have hx_pos : 0 < (Q_star x).toReal := ENNReal.toReal_pos hqx (Q_star.apply_ne_top x)
          have hp_eq : (P_diag (x, x)).toReal = (Q_star x).toReal := by simp [P_diag]
          dsimp only
          rw [hp_eq, div_mul_eq_div_div, div_self hx_pos.ne', one_div, Real.log_inv,
            Real.negMulLog]; ring
      · intro x' _ hx'; simp [P_diag, hx'.symm]
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    have hH_Qstar : pmfShannonEntropyReal Q_star < Real.log 8 := by
      rw [pmfShannonEntropyReal_def, Fintype.sum_option, hQstar_none]
      simp_rw [hQstar_some]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hsimp : Real.negMulLog (11 / 29) + 9 * Real.negMulLog (2 / 29) =
          (29 * Real.log 29 - 11 * Real.log 11 - 18 * Real.log 2) / 29 := by
        rw [Real.negMulLog, Real.negMulLog, Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num)]; ring
      rw [hsimp, div_lt_iff₀ (by norm_num), hlog8]
      have hpow : (29 : ℝ) ^ 29 < (11 : ℝ) ^ 11 * (2 : ℝ) ^ 105 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog
      push_cast at hlog; linarith
    have hex_neg : exExPrime W Q_star (Real.log 8) < 0 := by
      rw [exExPrime_def]
      refine (iInf_le (fun P' : {P' : PMF (Option (Fin 9) × Option (Fin 9)) //
          P' ∈ admissibleJointSet W Q_star ∧ pmfMutualInfo P' ≤ Real.log 8} ↦
        (((∑ x, ∑ x', (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          pmfMutualInfo P'.1 - Real.log 8 : ℝ) : EReal))
        ⟨P_diag, ⟨hdiag_fst, fun x x' _ ↦ hZ x x'⟩, hdiag_mi ▸ hH_Qstar.le⟩).trans_lt ?_
      dsimp only
      have hsum0 : ∑ x : Option (Fin 9), ∑ x' : Option (Fin 9),
          (P_diag (x, x')).toReal * bhattacharyyaDist W x x' = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x' _ ↦ by
          by_cases hxx : x = x'
          · subst hxx; simp
          · simp [P_diag, hxx]
      rw [hsum0, zero_add, hdiag_mi, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      linarith
    refine (iInf_le _ (Real.log 8)).trans_lt ?_
    rw [hsrc0, EReal.coe_one, one_mul, zero_add,
      show (⨆ c : Fin 8, exExPrime W (Q_1 c) (Real.log 8)) =
        exExPrime W Q_star (Real.log 8) from by dsimp only [Q_1]; exact iSup_const]
    exact hex_neg
  have hcs_pos : ((Real.log (18 / 17) : ℝ) : EReal) ≤ csiszarSecondExp P_V W 1 := by
    let Q_unif : PMF (Option (Fin 9)) := (PMF.uniformFintype (Fin 9)).map some
    have hQunif_none : Q_unif none = 0 := by
      rw [PMF.map_apply, tsum_fintype]; simp
    have hQunif_some : ∀ j : Fin 9, (Q_unif (some j)).toReal = 1 / 9 := fun j ↦ by
      have hmap : Q_unif (some j) = (9 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
        · simp [PMF.uniformFintype_apply]
        · intro b _ hbj; simp [hbj.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hmap, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have hexPrime_lb : Real.log (144 / 17) ≤ exPrime W Q_unif 1 := by
      rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W Q_unif one_pos]
      refine le_iInf fun Q' ↦ ?_
      have hS_pos : ∀ j : Fin 9, 0 < ∑ x' : Option (Fin 9), (Q' x').toReal *
          InformationTheory.bhattacharyyaCoeff W (some j) x' := fun j ↦ by
        have hmin : (2 : ℝ)⁻¹ ^ 16 ≤ ∑ x' : Option (Fin 9), (Q' x').toReal *
            InformationTheory.bhattacharyyaCoeff W (some j) x' := by
          rw [show (2 : ℝ)⁻¹ ^ 16 = ∑ x' : Option (Fin 9), (Q' x').toReal * (2 : ℝ)⁻¹ ^ 16 by
            rw [← Finset.sum_mul, Q'.sum_toReal_eq_one, one_mul]]
          refine Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rcases x' with _ | i
          · rw [InformationTheory.bhattacharyyaCoeff_comm, hZ_ns j]
          · by_cases hij : j = i
            · subst hij; rw [InformationTheory.bhattacharyyaCoeff_self]; norm_num
            · rw [hZ_ss j i hij]; norm_num
        linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 16 by positivity]
      have hpos : ∀ x ∈ Q_unif.support, 0 < ∑ x' : Option (Fin 9), (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ)) := by
        rintro (_ | j) hx
        · exact False.elim (hx hQunif_none)
        · simpa using hS_pos j
      rw [exPrimeAux_of_pos W Q_unif Q' 1 hpos, EReal.coe_le_coe_iff]
      let a : Fin 9 → ℝ := fun j ↦ ∑ x' : Option (Fin 9),
        (Q' x').toReal * InformationTheory.bhattacharyyaCoeff W (some j) x'
      have havg_le : (1 / 9 : ℝ) * ∑ j : Fin 9, a j ≤ 17 / 144 := by
        have hcol : ∀ x' : Option (Fin 9),
            (1 / 9 : ℝ) * ∑ j : Fin 9, InformationTheory.bhattacharyyaCoeff W (some j) x' ≤
              17 / 144 := fun x' ↦ by
          rcases x' with _ | i
          · simp_rw [InformationTheory.bhattacharyyaCoeff_comm, hZ_ns]
            simp; norm_num
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              InformationTheory.bhattacharyyaCoeff_self]
            have hsub : ∑ j ∈ Finset.univ.erase i,
                InformationTheory.bhattacharyyaCoeff W (some j) (some i) =
                ∑ _ ∈ Finset.univ.erase i, (2 : ℝ)⁻¹ ^ 7 :=
              Finset.sum_congr rfl fun j hj ↦ hZ_ss j i (Finset.mem_erase.1 hj).1
            rw [hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            norm_num
        calc (1 / 9 : ℝ) * ∑ j : Fin 9, a j
            = ∑ j : Fin 9, ∑ x' : Option (Fin 9), (1 / 9 : ℝ) *
                ((Q' x').toReal * InformationTheory.bhattacharyyaCoeff W (some j) x') := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
          _ = ∑ x' : Option (Fin 9), (Q' x').toReal * ((1 / 9 : ℝ) *
                ∑ j : Fin 9, InformationTheory.bhattacharyyaCoeff W (some j) x') := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ x' : Option (Fin 9), (Q' x').toReal * (17 / 144) :=
              Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hcol x') ENNReal.toReal_nonneg
          _ = 17 / 144 := by rw [← Finset.sum_mul, Q'.sum_toReal_eq_one, one_mul]
      have hlog_le : (1 / 9 : ℝ) * ∑ j : Fin 9, Real.log (a j) ≤ Real.log (17 / 144) := by
        have hstep : ∀ j : Fin 9, Real.log (a j) ≤ Real.log (17 / 144) + a j / (17 / 144) - 1 :=
          fun j ↦ by
            have h1 := Real.log_le_sub_one_of_pos
              (div_pos (hS_pos j) (by norm_num : (0 : ℝ) < 17 / 144))
            rw [Real.log_div (hS_pos j).ne' (by norm_num)] at h1; linarith
        calc (1 / 9 : ℝ) * ∑ j : Fin 9, Real.log (a j)
            ≤ (1 / 9 : ℝ) * ∑ j : Fin 9, (Real.log (17 / 144) + a j / (17 / 144) - 1) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hstep j) (by norm_num)
          _ = Real.log (17 / 144) + ((1 / 9 : ℝ) * ∑ j : Fin 9, a j) / (17 / 144) - 1 := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]; ring
          _ ≤ Real.log (17 / 144) + (17 / 144) / (17 / 144) - 1 := by linarith
          _ = Real.log (17 / 144) := by norm_num
      have hsum_eq : -1 * ∑ x : Option (Fin 9), (Q_unif x).toReal *
            Real.log (∑ x' : Option (Fin 9), (Q' x').toReal *
              (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ))) =
          -((1 / 9 : ℝ) * ∑ j : Fin 9, Real.log (a j)) := by
        rw [Fintype.sum_option, hQunif_none, ENNReal.toReal_zero, zero_mul, zero_add]
        simp_rw [hQunif_some, div_one, Real.rpow_one, ← Finset.mul_sum]
        rw [neg_one_mul]
      rw [hsum_eq, show Real.log (144 / 17) = -Real.log (17 / 144) by
        rw [← Real.log_inv]; norm_num]
      linarith
    have hexEx_lb : ((Real.log (18 / 17) : ℝ) : EReal) ≤ exExPrime W Q_unif (Real.log 8) := by
      have h1 : ((exPrime W Q_unif 1 - 1 * Real.log 8 : ℝ) : EReal) ≤
          exExPrime W Q_unif (Real.log 8) :=
        (exExPrime_eq_dual W Q_unif (Real.log 8)).symm ▸
          le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
            ((exPrime W Q_unif ρ.1 - ρ.1 * Real.log 8 : ℝ) : EReal)) ⟨1, le_rfl⟩
      refine (EReal.coe_le_coe_iff.2 ?_).trans h1
      have hdiv : Real.log (144 / 17) - Real.log 8 = Real.log (18 / 17) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      linarith
    rw [csiszarSecondExp_def]; refine le_iInf fun R ↦ ?_
    rcases le_or_gt R (Real.log 8) with hR_le | hR_gt
    · have h1 : ((Real.log (18 / 17) : ℝ) : EReal) ≤ ⨆ Q : PMF (Option (Fin 9)), exExPrime W Q R :=
        hexEx_lb.trans ((exExPrime_antitone W Q_unif hR_le).trans
          (le_iSup (fun Q : PMF (Option (Fin 9)) ↦ exExPrime W Q R) Q_unif))
      simpa using add_le_add
        (mul_nonneg (EReal.coe_nonneg.2 zero_le_one) (sourceExponent_nonneg _ P_V)) h1
    · have hPV_ncard : P_V.support.ncard = 8 := by
        have hsupp : P_V.support = Set.univ := Set.eq_univ_of_forall fun v ↦ by
          rw [PMF.mem_support_iff]; simp [P_V, PMF.uniformFintype_apply]
        rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      have htop_src := sourceExponent_eq_top_of_gt P_V
        (show Real.log (P_V.support.ncard : ℝ) < R / 1 by
          rw [div_one, hPV_ncard]; exact_mod_cast hR_gt)
      have hsup_bot : (⨆ Q : PMF (Option (Fin 9)), exExPrime W Q R) ≠ ⊥ := by
        have h1 : ((exPrime W Q_unif 1 - 1 * R : ℝ) : EReal) ≤
            ⨆ Q : PMF (Option (Fin 9)), exExPrime W Q R :=
          ((exExPrime_eq_dual W Q_unif R).symm ▸
            le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
              ((exPrime W Q_unif ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩).trans
            (le_iSup (fun Q : PMF (Option (Fin 9)) ↦ exExPrime W Q R) Q_unif)
        exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h1).ne'
      rw [htop_src, EReal.coe_one, one_mul, EReal.top_add_of_ne_bot hsup_bot]; exact le_top
  have hcs_pos_strict : (0 : EReal) < csiszarSecondExp P_V W 1 :=
    (EReal.coe_lt_coe_iff.2 (Real.log_pos (by norm_num : (1 : ℝ) < 18 / 17))).trans_le hcs_pos
  exact ⟨hZ, hcov, hopt, hdual_neg, hcs_pos_strict, hdual_neg.trans hcs_pos_strict⟩

end CsiszarDualCorollary

end Papers.arxiv_2507_03481

end
