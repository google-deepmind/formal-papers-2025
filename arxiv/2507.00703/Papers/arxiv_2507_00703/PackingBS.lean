module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2507_00703.BasicBS
import Mathlib.Analysis.PSeries

/-!
# BS Packing Dimension, Closure Regularity, and Bowen's Packing Equation

Monotonicity, subadditivity, closure invariance, Borel hull regularity, equivalence of the two BS
packing dimensions, `bsDim ≤ bsPackingDim`, countable union stability, and Bowen's packing pressure
equation (`arXiv:2507.00703v2`).
-/

public section
open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

private noncomputable abbrev scaleInf (f : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : f s = 0), (s : ℝ≥0∞)
private lemma scaleInf_mono {f₁ f₂ : ℝ≥0 → ℝ≥0∞} (h : ∀ s, f₁ s ≤ f₂ s) :
    scaleInf f₁ ≤ scaleInf f₂ :=
  iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp (hs ▸ h s), le_rfl⟩
private lemma scaleInf_lt_imp_eq_zero {f : ℝ≥0 → ℝ≥0∞} (hanti : Antitone f) {t : ℝ≥0}
    (hlt : scaleInf f < (t : ℝ≥0∞)) : f t = 0 := by
  simp only [scaleInf, iInf_lt_iff] at hlt; obtain ⟨s, hs0, hst⟩ := hlt
  exact nonpos_iff_eq_zero.mp ((hanti (ENNReal.coe_lt_coe.mp hst).le).trans_eq hs0)
private lemma tendsto_one_div_add (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
private lemma inv_nat_add_one_le_nnreal (r : ℝ≥0) (hr : 0 < r) :
    ∃ k : ℕ, (1 / ((k : ℝ≥0) + 1) : ℝ≥0) ≤ r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r : ℝ)); refine ⟨k, ?_⟩; rw [← NNReal.coe_le_coe]; push_cast
  have h0 : (0 : ℝ) < r := hr; rw [div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ h0).mp hk]
private lemma exp_neg_mono {w : ℝ} (hw : 0 ≤ w) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    ENNReal.ofReal (Real.exp (-s₂ * w)) ≤ ENNReal.ofReal (Real.exp (-s₁ * w)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) hw))
private lemma ereal_add_coe_le_iff (a b : EReal) (c : ℝ) :
    a + (c : EReal) ≤ b ↔ a ≤ b + ((-c : ℝ) : EReal) := by
  cases a using EReal.rec <;> cases b using EReal.rec <;> simp only [EReal.bot_add,
    EReal.top_add_coe, bot_le, le_top, top_le_iff, le_bot_iff, EReal.coe_ne_bot, EReal.coe_ne_top,
    ← EReal.coe_add, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma ereal_root_eq_zero_iff {f : ℝ → EReal} {d : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hshift : ∀ t τ : ℝ, 0 ≤ τ → f (t + τ) + ((τ * c : ℝ) : EReal) ≤ f t) (hf0 : 0 ≤ f 0)
    (hle : ∀ t : ℝ, 0 ≤ t → d ≤ ENNReal.ofReal t → f t ≤ 0)
    (hge : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ d → 0 ≤ f t) (t : ℝ) :
    f t = 0 ↔ 0 ≤ t ∧ d = ENNReal.ofReal t := by
  have hc0 : ∀ u v : ℝ, u < v → (0 : EReal) ≤ f v → f u ≤ 0 → False := fun u v huv hfv hfu ↦ by
    have h1 := ((by simpa using add_le_add hfv le_rfl : (((v - u) * c : ℝ) : EReal) ≤ _).trans
      (hshift u (v - u) (sub_pos.mpr huv).le)).trans hfu
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h1; linarith [mul_pos (sub_pos.mpr huv) hc]
  refine ⟨fun ht0 ↦ ?_, fun ⟨ht, hd⟩ ↦ le_antisymm (hle t ht hd.le) (hge t ht hd.ge)⟩
  have htn : 0 ≤ t := by_contra fun hn ↦ hc0 t 0 (not_le.mp hn) hf0 ht0.le
  refine ⟨htn, le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)⟩
  · rcases eq_or_ne d ⊤ with rfl | htop
    · exact hc0 t (t + 1) (lt_add_one t) (hge _ (by linarith) le_top) ht0.le
    have := (ENNReal.ofReal_lt_iff_lt_toReal htn htop).mp hlt
    exact hc0 t ((t + d.toReal) / 2) (by linarith) (hge _ (by linarith)
      ((ENNReal.ofReal_le_iff_le_toReal htop).mpr (by linarith))) ht0.le
  · have hfin : d ≠ ⊤ := (hlt.trans_le le_top).ne
    have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hlt
    have hu : 0 ≤ (t + d.toReal) / 2 := by linarith [ENNReal.toReal_nonneg (a := d)]
    exact hc0 _ t (by linarith) ht0.ge
      (hle _ hu ((ENNReal.le_ofReal_iff_toReal_le hfin hu).mpr (by linarith)))
private lemma le_of_mul_tendsto_one {c : ℕ → ℝ} {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (hc : Tendsto c atTop (𝓝 1)) (h : ∀ k : ℕ, ENNReal.ofReal (c k) * a ≤ b) : a ≤ b := by
  have ht := ENNReal.Tendsto.mul_const (by simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 1).comp hc) (Or.inr ha)
  rw [one_mul] at ht; exact le_of_tendsto ht (Eventually.of_forall h)

section PackingCarriers
variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X] (F : ℕ → Finset G)

private noncomputable def packPre (H : Set X) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (u : ℕ → Option (X × ℕ)) (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H) (_ : Pairwise fun i j ↦
    ∀ p ∈ u i, ∀ q ∈ u j, Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
      (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
    ∑' i : ℕ, match u i with | none => 0 | some p => w p
private noncomputable def packMeas (H : Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ N : ℕ, packPre F H N ε w
private noncomputable def packOuter (H : Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, packMeas F (U i) ε w
private lemma packPre_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₂ p ≤ w₁ p) :
    packPre F H₁ N₂ ε₂ w₂ ≤ packPre F H₂ N₁ ε₁ w₁ :=
  iSup_mono fun u ↦ iSup_mono' fun hu ↦ ⟨fun i p hp ↦ ⟨hN.trans (hu i p hp).1, hH (hu i p hp).2⟩,
    iSup_mono' fun hdisj ↦ ⟨fun _ _ hij p hp q hq ↦ (hdisj hij p hp q hq).mono
      (actionBowenClosedBall_mono _ _ hε) (actionBowenClosedBall_mono _ _ hε),
      tsum_le_tsum fun i ↦ by cases u i with | none => exact le_rfl | some p => exact hw p⟩⟩
private lemma packMeas_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₂ p ≤ w₁ p) : packMeas F H₁ ε₂ w₂ ≤ packMeas F H₂ ε₁ w₁ :=
  iInf_mono fun _ ↦ packPre_mono F hH le_rfl hε hw
private lemma packOuter_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₂ p ≤ w₁ p) : packOuter F H₁ ε₂ w₂ ≤ packOuter F H₂ ε₁ w₁ :=
  iInf_mono fun _ ↦ iInf_mono' fun hc ↦
    ⟨hH.trans hc, tsum_le_tsum fun _ ↦ packMeas_mono F .rfl hε hw⟩
private lemma packOuter_mono_exp (H : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {f₁ f₂ : X × ℕ → ℝ}
    (hf : ∀ p, f₂ p ≤ f₁ p) : packOuter F H ε₂ (fun p ↦ ENNReal.ofReal (Real.exp (f₂ p))) ≤
      packOuter F H ε₁ (fun p ↦ ENNReal.ofReal (Real.exp (f₁ p))) :=
  packOuter_mono F Subset.rfl hε fun p ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hf p))
private lemma packPre_empty (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : packPre F ∅ N ε w = 0 :=
  nonpos_iff_eq_zero.mp <| iSup₂_le fun u hu ↦ iSup_le fun _ ↦ by
    simp_rw [show ∀ i, u i = none from fun i ↦ by
      cases h : u i with | none => rfl | some p => exact (hu i p h).2.elim]; exact tsum_zero.le
private lemma packMeas_empty (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : packMeas F ∅ ε w = 0 :=
  nonpos_iff_eq_zero.mp ((iInf_le (fun N ↦ packPre F ∅ N ε w) 0).trans_eq (packPre_empty F 0 ε w))
private lemma packOuter_empty (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : packOuter F ∅ ε w = 0 :=
  nonpos_iff_eq_zero.mp <| (iInf₂_le (f := fun (U : ℕ → Set X) (_ : ∅ ⊆ ⋃ i, U i) ↦
    ∑' i : ℕ, packMeas F (U i) ε w) (fun _ ↦ ∅) (empty_subset _)).trans_eq
    (by simp_rw [packMeas_empty]; exact tsum_zero)
private lemma packOuter_le_packMeas (H : Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    packOuter F H ε w ≤ packMeas F H ε w :=
  (iInf_le_of_le (fun n ↦ if n = 0 then H else ∅) (iInf_le _ fun _ hx ↦ mem_iUnion.mpr
    ⟨0, by simpa using hx⟩)).trans_eq
    (by rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn, packMeas_empty])]; simp)
private lemma finset_sum_le_packPre {ι : Type*} (H : Set X) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞)
    (J : Finset ι) (p : ι → X × ℕ) (hp : ∀ j ∈ J, N ≤ (p j).2 ∧ (p j).1 ∈ H)
    (hdisj : (J : Set ι).Pairwise fun i j ↦ Disjoint
      (actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε)
      (actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε)) :
    ∑ j ∈ J, w (p j) ≤ packPre F H N ε w := by
  classical let e := (Finset.equivFin J).symm
  let u := fun k : ℕ ↦ if hk : k < J.card then some (p (e ⟨k, hk⟩).1) else none
  refine (le_iSup_of_le u (le_iSup₂_of_le (fun k q hk ↦ by
    dsimp only [u] at hk; split_ifs at hk with h; cases hk; exact hp _ (e ⟨k, h⟩).2)
    (fun i j hij q₁ h₁ q₂ h₂ ↦ by
      simp only [u, Option.mem_def] at h₁ h₂; split_ifs at h₁ with hi; cases h₁
      split_ifs at h₂ with hj; cases h₂; exact hdisj (e ⟨i, hi⟩).2 (e ⟨j, hj⟩).2 fun h ↦
        hij (congrArg Fin.val (e.injective (Subtype.ext h)))) le_rfl)).trans_eq' ?_
  rw [tsum_eq_sum (s := Finset.range J.card) (fun k hk ↦ by simp [u, Finset.mem_range.not.mp hk]),
    ← Fin.sum_univ_eq_sum_range]; exact (Finset.sum_congr rfl fun k _ ↦ by simp [u, k.2]).trans
    ((e.sum_comp (fun j : J ↦ w (p j.1))).trans (Finset.sum_coe_sort J (fun j ↦ w (p j))))
private lemma exists_lt_packOuter {F : ℕ → Finset G} {H : Set X} {ε : ℝ} {w : X × ℕ → ℝ≥0∞}
    {r : ℝ≥0∞} (hr : packOuter F H ε w < r) :
    ∃ U : ℕ → Set X, H ⊆ ⋃ i, U i ∧ ∑' i : ℕ, packMeas F (U i) ε w < r := by
  rw [packOuter, iInf_lt_iff] at hr; obtain ⟨U, hU⟩ := hr
  exact let ⟨hc, hl⟩ := iInf_lt_iff.mp hU; ⟨U, hc, hl⟩
private lemma packOuter_iUnion_le (H : ℕ → Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    packOuter F (⋃ m, H m) ε w ≤ ∑' m : ℕ, packOuter F (H m) ε w := by
  rcases eq_or_ne (∑' m : ℕ, packOuter F (H m) ε w) ⊤ with htop | htop; · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  choose U hUcov hUcost using fun m : ℕ ↦ exists_lt_packOuter (ENNReal.lt_add_right
    (lt_of_le_of_lt (le_tsum (f := fun k ↦ packOuter F (H k) ε w) m) htop.lt_top).ne
    (ENNReal.mul_pos (ENNReal.coe_pos.mpr hr).ne'
      (pow_ne_zero (m + 1) (a := (2⁻¹ : ℝ≥0∞)) (by simp))).ne')
  let V : ℕ → Set X := fun k ↦ U (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  refine (iInf_le_of_le V (iInf_le _ fun x hx ↦ by
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hx; obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov m hxm)
    exact mem_iUnion.mpr ⟨Nat.pairEquiv (m, i), by simpa [V] using hxi⟩)).trans ?_
  rw [(Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ packMeas F (U p.1 p.2) ε w)).trans tsum_prod']
  have hgeo : (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) = 1 := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  exact (tsum_le_tsum fun m ↦ (hUcost m).le).trans_eq
    (by rw [tsum_add, ENNReal.tsum_mul_left, hgeo, mul_one])
private lemma packPre_le_of_finset_bound (H : Set X) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) {M : ℝ≥0∞}
    (hfin : ∀ (J : Finset ℕ) (p : ℕ → X × ℕ), (∀ j ∈ J, N ≤ (p j).2 ∧ (p j).1 ∈ H) →
      ((J : Set ℕ).Pairwise fun i j ↦ Disjoint (actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε)
        (actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε)) → ∑ j ∈ J, w (p j) ≤ M) :
    packPre F H N ε w ≤ M := by
  classical rcases isEmpty_or_nonempty X with _ | hne
  · obtain rfl := Set.eq_empty_of_isEmpty H; rw [packPre_empty]; exact zero_le
  obtain ⟨x₀⟩ := hne; refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hdisj ↦ ?_
  rw [_root_.tsum_eq_iSup_sum]; refine iSup_le fun J ↦ ?_
  let J₀ := J.filter fun i ↦ (u i).isSome; let p : ℕ → X × ℕ := fun i ↦ (u i).getD (x₀, N)
  have hp : ∀ i ∈ J₀, u i = some (p i) := fun i hi ↦ by
    have hs := (Finset.mem_filter.mp hi).2
    cases h : u i with | none => simp [h] at hs | some q => simp [p, h]
  rw [show (∑ i ∈ J, match u i with | none => 0 | some q => w q) = ∑ i ∈ J₀, w (p i) from by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
      cases h : u i with | none => simp | some q => simp [p, h]]
  exact hfin J₀ p (fun i hi ↦ hu i (p i) (hp i hi))
    (fun i hi j hj hij ↦ hdisj hij (p i) (hp i hi) (p j) (hp j hj))
private lemma packPre_anti_N (H : Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : Antitone (packPre F H · ε w)
    := fun _ _ hN ↦ packPre_mono F Subset.rfl hN le_rfl fun _ ↦ le_rfl

section Weights
variable (Φ : C(X, ℝ)) (H : Set X) (s : ℝ)
private noncomputable def bsPackW (ε : ℝ) (p : X × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * closedSupOrbitPotentialSum (F p.2) Φ p.1 ε))
private noncomputable def altBSPackW (p : X × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))
private noncomputable def packW (p : X × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1))
private lemma bsPre_eq (N : ℕ) (ε : ℝ) :
    bsPackingPremeasure F Φ H s N ε = packPre F H N ε (bsPackW F Φ s ε) :=
  bsPackingPremeasure_def ..
private lemma altPre_eq (N : ℕ) (ε : ℝ) :
    altBSPackingPremeasure F Φ H s N ε = packPre F H N ε (altBSPackW F Φ s) :=
  altBSPackingPremeasure_def ..
private lemma pPre_eq (N : ℕ) (ε : ℝ) :
    packingPremeasure F Φ H s N ε = packPre F H N ε (packW F Φ s) := packingPremeasure_def ..
private lemma bsMeas_eq (ε : ℝ) : bsPackingMeasure F Φ H s ε = packMeas F H ε (bsPackW F Φ s ε) :=
  by rw [bsPackingMeasure_def]; simp_rw [bsPackingPremeasure_def]; rfl
private lemma bsOuter_eq (ε : ℝ) :
    bsPackingOuterMeasure F Φ H s ε = packOuter F H ε (bsPackW F Φ s ε) := by
  rw [bsPackingOuterMeasure_def]; simp_rw [bsMeas_eq]; rfl
private lemma altMeas_eq (ε : ℝ) :
    altBSPackingMeasure F Φ H s ε = packMeas F H ε (altBSPackW F Φ s) := by
  rw [altBSPackingMeasure_def]; simp_rw [altBSPackingPremeasure_def]; rfl
private lemma altOuter_eq (ε : ℝ) :
    altBSPackingOuterMeasure F Φ H s ε = packOuter F H ε (altBSPackW F Φ s) := by
  rw [altBSPackingOuterMeasure_def]; simp_rw [altMeas_eq]; rfl
private lemma pMeas_eq (ε : ℝ) : packingMeasure F Φ H s ε = packMeas F H ε (packW F Φ s) := by
  rw [packingMeasure_def]; simp_rw [packingPremeasure_def]; rfl
private lemma pOuter_eq (ε : ℝ) : packingOuterMeasure F Φ H s ε = packOuter F H ε (packW F Φ s) :=
  by rw [packingOuterMeasure_def]; simp_rw [pMeas_eq]; rfl
end Weights
end PackingCarriers

section PackingTheory
variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X] (F : ℕ → Finset G)

section BasicProps
variable (Φ : C(X, ℝ))

/-- Antitonicity of `bsPackingPremeasure` in horizon `N`. -/
theorem bsPackingPremeasure_anti_horizon (H : Set X) (s ε : ℝ) :
    Antitone (bsPackingPremeasure F Φ H s · ε) := by simp_rw [bsPre_eq]; apply packPre_anti_N
/-- Antitonicity of `altBSPackingPremeasure` in horizon `N`. -/
theorem altBSPackingPremeasure_anti_horizon (H : Set X) (s ε : ℝ) :
    Antitone (altBSPackingPremeasure F Φ H s · ε) := by simp_rw [altPre_eq]; apply packPre_anti_N
/-- Antitonicity of `packingPremeasure` in horizon `N`. -/
theorem packingPremeasure_anti_horizon (H : Set X) (s ε : ℝ) :
    Antitone (packingPremeasure F Φ H s · ε) := by simp_rw [pPre_eq]; apply packPre_anti_N
/-- Subset monotonicity of `bsPackingPremeasure`. -/
theorem bsPackingPremeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s : ℝ) (N : ℕ) (ε : ℝ) :
    bsPackingPremeasure F Φ H₁ s N ε ≤ bsPackingPremeasure F Φ H₂ s N ε := by
  simp_rw [bsPre_eq]; exact packPre_mono F hH le_rfl le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `altBSPackingPremeasure`. -/
theorem altBSPackingPremeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s : ℝ) (N : ℕ)
    (ε : ℝ) : altBSPackingPremeasure F Φ H₁ s N ε ≤ altBSPackingPremeasure F Φ H₂ s N ε := by
  simp_rw [altPre_eq]; exact packPre_mono F hH le_rfl le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `packingPremeasure`. -/
theorem packingPremeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s : ℝ) (N : ℕ) (ε : ℝ) :
    packingPremeasure F Φ H₁ s N ε ≤ packingPremeasure F Φ H₂ s N ε := by
  simp_rw [pPre_eq]; exact packPre_mono F hH le_rfl le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `bsPackingMeasure`. -/
theorem bsPackingMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    bsPackingMeasure F Φ H₁ s ε ≤ bsPackingMeasure F Φ H₂ s ε := by
  simp_rw [bsMeas_eq]; exact packMeas_mono F hH le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `altBSPackingMeasure`. -/
theorem altBSPackingMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    altBSPackingMeasure F Φ H₁ s ε ≤ altBSPackingMeasure F Φ H₂ s ε := by
  simp_rw [altMeas_eq]; exact packMeas_mono F hH le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `packingMeasure`. -/
theorem packingMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    packingMeasure F Φ H₁ s ε ≤ packingMeasure F Φ H₂ s ε := by
  simp_rw [pMeas_eq]; exact packMeas_mono F hH le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `bsPackingOuterMeasure`. -/
theorem bsPackingOuterMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    bsPackingOuterMeasure F Φ H₁ s ε ≤ bsPackingOuterMeasure F Φ H₂ s ε := by
  simp_rw [bsOuter_eq]; exact packOuter_mono F hH le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `altBSPackingOuterMeasure`. -/
theorem altBSPackingOuterMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    altBSPackingOuterMeasure F Φ H₁ s ε ≤ altBSPackingOuterMeasure F Φ H₂ s ε := by
  simp_rw [altOuter_eq]; exact packOuter_mono F hH le_rfl fun _ ↦ le_rfl
/-- Subset monotonicity of `packingOuterMeasure`. -/
theorem packingOuterMeasure_mono_subset {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (s ε : ℝ) :
    packingOuterMeasure F Φ H₁ s ε ≤ packingOuterMeasure F Φ H₂ s ε := by
  simp_rw [pOuter_eq]; exact packOuter_mono F hH le_rfl fun _ ↦ le_rfl
/-- Outer-measure upper bound `bsPackingOuterMeasure ≤ bsPackingMeasure`. -/
theorem bsPackingOuterMeasure_le_bsPackingMeasure (H : Set X) (s ε : ℝ) :
    bsPackingOuterMeasure F Φ H s ε ≤ bsPackingMeasure F Φ H s ε := by
  rw [bsOuter_eq, bsMeas_eq]; apply packOuter_le_packMeas
/-- Outer-measure upper bound `altBSPackingOuterMeasure ≤ altBSPackingMeasure`. -/
theorem altBSPackingOuterMeasure_le_altBSPackingMeasure (H : Set X) (s ε : ℝ) :
    altBSPackingOuterMeasure F Φ H s ε ≤ altBSPackingMeasure F Φ H s ε := by
  rw [altOuter_eq, altMeas_eq]; apply packOuter_le_packMeas
/-- Outer-measure upper bound `packingOuterMeasure ≤ packingMeasure`. -/
theorem packingOuterMeasure_le_packingMeasure (H : Set X) (s ε : ℝ) :
    packingOuterMeasure F Φ H s ε ≤ packingMeasure F Φ H s ε := by
  rw [pOuter_eq, pMeas_eq]; apply packOuter_le_packMeas
/-- Countable subadditivity of `bsPackingOuterMeasure`. -/
theorem bsPackingOuterMeasure_iUnion_le (H : ℕ → Set X) (s ε : ℝ) :
    bsPackingOuterMeasure F Φ (⋃ i, H i) s ε ≤ ∑' i : ℕ, bsPackingOuterMeasure F Φ (H i) s ε := by
  simp_rw [bsOuter_eq]; apply packOuter_iUnion_le
/-- Countable subadditivity of `altBSPackingOuterMeasure`. -/
theorem altBSPackingOuterMeasure_iUnion_le (H : ℕ → Set X) (s ε : ℝ) :
    altBSPackingOuterMeasure F Φ (⋃ i, H i) s ε ≤
      ∑' i : ℕ, altBSPackingOuterMeasure F Φ (H i) s ε := by
  simp_rw [altOuter_eq]; apply packOuter_iUnion_le
/-- Countable subadditivity of `packingOuterMeasure`. -/
theorem packingOuterMeasure_iUnion_le (H : ℕ → Set X) (s ε : ℝ) :
    packingOuterMeasure F Φ (⋃ i, H i) s ε ≤ ∑' i : ℕ, packingOuterMeasure F Φ (H i) s ε := by
  simp_rw [pOuter_eq]; apply packOuter_iUnion_le
/-- Empty-set value of `bsPackingPremeasure`. -/
theorem bsPackingPremeasure_empty (s : ℝ) (N : ℕ) (ε : ℝ) : bsPackingPremeasure F Φ ∅ s N ε = 0 :=
  (bsPre_eq F Φ ∅ s N ε).trans (packPre_empty F N ε _)
/-- Empty-set value of `altBSPackingPremeasure`. -/
theorem altBSPackingPremeasure_empty (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPackingPremeasure F Φ ∅ s N ε = 0 := (altPre_eq F Φ ∅ s N ε).trans (packPre_empty F N ε _)
/-- Empty-set value of `packingPremeasure`. -/
theorem packingPremeasure_empty (s : ℝ) (N : ℕ) (ε : ℝ) : packingPremeasure F Φ ∅ s N ε = 0 :=
  (pPre_eq F Φ ∅ s N ε).trans (packPre_empty F N ε _)
/-- Empty-set value of `bsPackingMeasure`. -/
theorem bsPackingMeasure_empty (s ε : ℝ) : bsPackingMeasure F Φ ∅ s ε = 0 :=
  (bsMeas_eq F Φ ∅ s ε).trans (packMeas_empty F ε _)
/-- Empty-set value of `altBSPackingMeasure`. -/
theorem altBSPackingMeasure_empty (s ε : ℝ) : altBSPackingMeasure F Φ ∅ s ε = 0 :=
  (altMeas_eq F Φ ∅ s ε).trans (packMeas_empty F ε _)
/-- Empty-set value of `packingMeasure`. -/
theorem packingMeasure_empty (s ε : ℝ) : packingMeasure F Φ ∅ s ε = 0 :=
  (pMeas_eq F Φ ∅ s ε).trans (packMeas_empty F ε _)
/-- Empty-set value of `bsPackingOuterMeasure`. -/
theorem bsPackingOuterMeasure_empty (s ε : ℝ) : bsPackingOuterMeasure F Φ ∅ s ε = 0 :=
  (bsOuter_eq F Φ ∅ s ε).trans (packOuter_empty F ε _)
/-- Empty-set value of `altBSPackingOuterMeasure`. -/
theorem altBSPackingOuterMeasure_empty (s ε : ℝ) : altBSPackingOuterMeasure F Φ ∅ s ε = 0 :=
  (altOuter_eq F Φ ∅ s ε).trans (packOuter_empty F ε _)
/-- Empty-set value of `packingOuterMeasure`. -/
theorem packingOuterMeasure_empty (s ε : ℝ) : packingOuterMeasure F Φ ∅ s ε = 0 :=
  (pOuter_eq F Φ ∅ s ε).trans (packOuter_empty F ε _)
/-- Empty-set value of `bsPackingScaleDim`. -/
theorem bsPackingScaleDim_empty (ε : ℝ) : bsPackingScaleDim F Φ ∅ ε = 0 :=
  nonpos_iff_eq_zero.mp ((bsPackingScaleDim_def F Φ ∅ ε).le.trans
    (iInf₂_le (0 : ℝ≥0) (bsPackingOuterMeasure_empty F Φ 0 ε)))
/-- Empty-set value of `altBSPackingScaleDim`. -/
theorem altBSPackingScaleDim_empty (ε : ℝ) : altBSPackingScaleDim F Φ ∅ ε = 0 :=
  nonpos_iff_eq_zero.mp ((altBSPackingScaleDim_def F Φ ∅ ε).le.trans
    (iInf₂_le (0 : ℝ≥0) (altBSPackingOuterMeasure_empty F Φ 0 ε)))
/-- Empty-set value of `bsPackingDim`. -/
theorem bsPackingDim_empty : bsPackingDim F Φ ∅ = 0 := by
  simp [bsPackingDim_def, bsPackingScaleDim_empty]
/-- Empty-set value of `altBSPackingDim`. -/
theorem altBSPackingDim_empty : altBSPackingDim F Φ ∅ = 0 := by
  simp [altBSPackingDim_def, altBSPackingScaleDim_empty]
/-- Antitonicity of `packingPremeasure` in `s`. -/
theorem packingPremeasure_antitone_s (H : Set X) (N : ℕ) (ε : ℝ) :
    Antitone (packingPremeasure F Φ H · N ε) := fun _ _ hs ↦ by
  simp_rw [pPre_eq]; exact packPre_mono F Subset.rfl le_rfl le_rfl fun p ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (F p.2).card]))
/-- Antitonicity of `packingOuterMeasure` in `s`. -/
theorem packingOuterMeasure_antitone_s (H : Set X) (ε : ℝ) :
    Antitone (packingOuterMeasure F Φ H · ε) := fun _ _ hs ↦ by
  simp_rw [pOuter_eq]; exact packOuter_mono_exp F H le_rfl fun p ↦ by
    nlinarith [Nat.cast_nonneg (α := ℝ) (F p.2).card]
/-- Antitonicity of `altBSPackingScaleDim` in radius `ε`. -/
theorem altBSPackingScaleDim_antitone_radius (H : Set X) : Antitone (altBSPackingScaleDim F Φ H) :=
  fun _ _ hε ↦ by
    simp_rw [altBSPackingScaleDim_def, altOuter_eq]
    exact scaleInf_mono fun _ ↦ packOuter_mono F Subset.rfl hε fun _ ↦ le_rfl
/-- Antitonicity of `packingScalePressure` in radius `ε`. -/
theorem packingScalePressure_antitone_radius (H : Set X) : Antitone (packingScalePressure F Φ H) :=
  fun _ _ hε ↦ by
    simp_rw [packingScalePressure_def]; refine sInf_le_sInf fun _ ⟨s, hs, hs0⟩ ↦ ⟨s, hs, ?_⟩
    rw [pOuter_eq] at hs0 ⊢
    exact nonpos_iff_eq_zero.mp ((packOuter_mono F Subset.rfl hε fun _ ↦ le_rfl).trans_eq hs0)
/-- Subset monotonicity of `bsPackingScaleDim`. -/
theorem bsPackingScaleDim_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (ε : ℝ) :
    bsPackingScaleDim F Φ H₁ ε ≤ bsPackingScaleDim F Φ H₂ ε := by
  simp_rw [bsPackingScaleDim_def]; exact scaleInf_mono fun s ↦
    bsPackingOuterMeasure_mono_subset F Φ hH (s : ℝ) ε
/-- Subset monotonicity of `altBSPackingScaleDim`. -/
theorem altBSPackingScaleDim_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) (ε : ℝ) :
    altBSPackingScaleDim F Φ H₁ ε ≤ altBSPackingScaleDim F Φ H₂ ε := by
  simp_rw [altBSPackingScaleDim_def]; exact scaleInf_mono fun s ↦
    altBSPackingOuterMeasure_mono_subset F Φ hH (s : ℝ) ε
/-- Subset monotonicity of `bsPackingDim`. -/
theorem bsPackingDim_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    bsPackingDim F Φ H₁ ≤ bsPackingDim F Φ H₂ := by
  simp_rw [bsPackingDim_def]; exact iSup₂_mono fun ε _ ↦ bsPackingScaleDim_mono F Φ hH ε
/-- Subset monotonicity of `altBSPackingDim`. -/
theorem altBSPackingDim_mono {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    altBSPackingDim F Φ H₁ ≤ altBSPackingDim F Φ H₂ := by
  simp_rw [altBSPackingDim_def]; exact iSup₂_mono fun ε _ ↦ altBSPackingScaleDim_mono F Φ hH ε
end BasicProps

/-- Finite-packing lower bound for `bsPackingPremeasure`. -/
theorem finset_sum_le_bsPackingPremeasure {ι : Type*} (Φ : C(X, ℝ)) (H : Set X) (s : ℝ) (N : ℕ)
    (ε : ℝ) (J : Finset ι) (p : ι → X × ℕ) (hp : ∀ j ∈ J, N ≤ (p j).2 ∧ (p j).1 ∈ H)
    (hdisj : (J : Set ι).Pairwise fun i j ↦ Disjoint
      (actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε)
      (actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε)) :
    ∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * closedSupOrbitPotentialSum (F (p j).2) Φ (p j).1 ε)) ≤
      bsPackingPremeasure F Φ H s N ε :=
  (finset_sum_le_packPre F H N ε (bsPackW F Φ s ε) J p hp hdisj).trans_eq
    (bsPre_eq F Φ H s N ε).symm
/-- Finite-packing lower bound for `altBSPackingPremeasure`. -/
theorem finset_sum_le_altBSPackingPremeasure {ι : Type*} (Φ : C(X, ℝ)) (H : Set X) (s : ℝ) (N : ℕ)
    (ε : ℝ) (J : Finset ι) (p : ι → X × ℕ) (hp : ∀ j ∈ J, N ≤ (p j).2 ∧ (p j).1 ∈ H)
    (hdisj : (J : Set ι).Pairwise fun i j ↦ Disjoint
      (actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε)
      (actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε)) :
    ∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F (p j).2) Φ (p j).1)) ≤
      altBSPackingPremeasure F Φ H s N ε :=
  (finset_sum_le_packPre F H N ε (altBSPackW F Φ s) J p hp hdisj).trans_eq
    (altPre_eq F Φ H s N ε).symm
/-- Finite-packing lower bound for `packingPremeasure`. -/
theorem finset_sum_le_packingPremeasure {ι : Type*} (Φ : C(X, ℝ)) (H : Set X) (s : ℝ) (N : ℕ)
    (ε : ℝ) (J : Finset ι) (p : ι → X × ℕ) (hp : ∀ j ∈ J, N ≤ (p j).2 ∧ (p j).1 ∈ H)
    (hdisj : (J : Set ι).Pairwise fun i j ↦ Disjoint
      (actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε)
      (actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε)) :
    ∑ j ∈ J, ENNReal.ofReal
      (Real.exp (-s * ((F (p j).2).card : ℝ) + orbitPotentialSum (F (p j).2) Φ (p j).1)) ≤
        packingPremeasure F Φ H s N ε :=
  (finset_sum_le_packPre F H N ε (packW F Φ s) J p hp hdisj).trans_eq (pPre_eq F Φ H s N ε).symm

omit F in
/-- When `Φ ≥ 0` and `0 ≤ ε`, `closedSupOrbitPotentialSum` is nonnegative on compact `X`. -/
theorem closedSupOrbitPotentialSum_nonneg [CompactSpace X] [ContinuousConstSMul G X]
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (K : Finset G) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ closedSupOrbitPotentialSum K Φ x ε := (orbitPotentialSum_nonneg hΦ K x).trans
  (orbitPotentialSum_le_closedSupOrbitPotentialSum_self K Φ x hε)
/-- Antitonicity of `altBSPackingPremeasure` in `s` when `Φ ≥ 0`. -/
theorem altBSPackingPremeasure_antitone_s {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) (N : ℕ)
    (ε : ℝ) : Antitone (altBSPackingPremeasure F Φ H · N ε) := fun _ _ hs ↦ by
  simp_rw [altPre_eq]; exact packPre_mono F Subset.rfl le_rfl le_rfl fun p ↦
    exp_neg_mono (orbitPotentialSum_nonneg hΦ (F p.2) p.1) hs
/-- Antitonicity of `bsPackingPremeasure` in `s` on compact `X` when `Φ ≥ 0` and `0 ≤ ε`. -/
theorem bsPackingPremeasure_antitone_s [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone (bsPackingPremeasure F Φ H · N ε) := fun _ _ hs ↦ by
  simp_rw [bsPre_eq]; exact packPre_mono F Subset.rfl le_rfl le_rfl fun p ↦
    exp_neg_mono (closedSupOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε) hs
/-- Antitonicity of `altBSPackingOuterMeasure` in `s` when `Φ ≥ 0`. -/
theorem altBSPackingOuterMeasure_antitone_s {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) (ε : ℝ) :
    Antitone (altBSPackingOuterMeasure F Φ H · ε) := fun _ _ hs ↦ by
  simp_rw [altOuter_eq]; exact packOuter_mono F Subset.rfl le_rfl fun p ↦
    exp_neg_mono (orbitPotentialSum_nonneg hΦ (F p.2) p.1) hs
/-- Antitonicity of `bsPackingOuterMeasure` in `s` on compact `X` when `Φ ≥ 0` and `0 ≤ ε`. -/
theorem bsPackingOuterMeasure_antitone_s [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone (bsPackingOuterMeasure F Φ H · ε) := fun _ _ hs ↦ by
  simp_rw [bsOuter_eq]; exact packOuter_mono F Subset.rfl le_rfl fun p ↦
    exp_neg_mono (closedSupOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε) hs
/-- Antitonicity of `bsPackingScaleDim` in radius `ε ≥ 0`. -/
theorem bsPackingScaleDim_antitoneOn_radius [CompactSpace X] [ContinuousConstSMul G X]
    (Φ : C(X, ℝ)) (H : Set X) : AntitoneOn (bsPackingScaleDim F Φ H) (Set.Ici 0) :=
  fun _ hε₁ _ _ hε ↦ by
    simp_rw [bsPackingScaleDim_def, bsOuter_eq]; refine scaleInf_mono fun s ↦
      packOuter_mono_exp F H hε fun p ↦ mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr s.2)
    rw [closedSupOrbitPotentialSum_def]; exact csSup_le
      (Set.Nonempty.image _ ⟨p.1, mem_actionBowenClosedBall_self _ _ hε₁⟩) fun _ ⟨_, hy, heq⟩ ↦
        heq ▸ orbitPotentialSum_le_closedSupOrbitPotentialSum _ Φ
          (actionBowenClosedBall_mono _ _ hε hy)

omit F in
private lemma exists_empty_iInter_bowen [CompactSpace X] [ContinuousConstSMul G X] (K : Set G)
    (x : X) (ε : ℝ) (S : ℕ → Set X) (hScl : ∀ k, IsClosed (S k)) (hSanti : ∀ k, S (k + 1) ⊆ S k)
    (hdisj : ∀ z ∈ actionBowenClosedBall K x ε, ∃ k, z ∉ S k) :
    ∃ k : ℕ, Disjoint (actionBowenClosedBall K x (ε + 1 / ((k : ℝ) + 1))) (S k) := by
  by_contra! hne; have hcl : ∀ k : ℕ, IsClosed
      (actionBowenClosedBall K x (ε + 1 / ((k : ℝ) + 1)) ∩ S k) := fun k ↦
    (isClosed_actionBowenClosedBall _ _ _).inter (hScl k)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun k ↦ inter_subset_inter (actionBowenClosedBall_mono _ _ (add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))) (hSanti k))
    (fun k ↦ Set.not_disjoint_iff_nonempty_inter.mp (hne k)) (hcl 0).isCompact hcl
  obtain ⟨k, hzk⟩ := hdisj z (mem_actionBowenClosedBall_iff.mpr fun g hg ↦ ge_of_tendsto'
    (by simpa only [add_zero] using (tendsto_const_nhds (x := ε)).add (tendsto_one_div_add 1))
    fun m ↦ mem_actionBowenClosedBall_iff.mp (mem_iInter.mp hz m).1 g hg)
  exact hzk (mem_iInter.mp hz k).2
omit F in
private lemma exists_pos_pairwise_disjoint_add {ι : Type*} [CompactSpace X]
    [ContinuousConstSMul G X] (J : Finset ι) (K : ι → Set G) (x : ι → X) (ε : ℝ)
    (hdisj : (J : Set ι).Pairwise fun i j ↦
      Disjoint (actionBowenClosedBall (K i) (x i) ε) (actionBowenClosedBall (K j) (x j) ε)) :
    ∃ η > 0, (J : Set ι).Pairwise fun i j ↦ Disjoint (actionBowenClosedBall (K i) (x i) (ε + η))
      (actionBowenClosedBall (K j) (x j) (ε + η)) := by
  classical
  have ht : Tendsto (fun k : ℕ ↦ ε + 1 / ((k : ℝ) + 1)) atTop (𝓝 ε) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ε)).add (tendsto_one_div_add 1)
  choose k hk using fun p (hp : p ∈ J.offDiag) ↦ by
    rw [Finset.mem_offDiag] at hp; refine exists_empty_iInter_bowen (K p.1) (x p.1) ε
      (fun m ↦ actionBowenClosedBall (K p.2) (x p.2) (ε + 1 / ((m : ℝ) + 1)))
      (fun _ ↦ isClosed_actionBowenClosedBall _ _ _) (fun m ↦ actionBowenClosedBall_mono _ _
        (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))))
      fun z hz₁ ↦ by_contra fun h ↦ Set.disjoint_left.mp (hdisj hp.1 hp.2.1 hp.2.2) hz₁
        (mem_actionBowenClosedBall_iff.mpr fun g hg ↦ ge_of_tendsto' ht
          fun m ↦ mem_actionBowenClosedBall_iff.mp (not_exists.mp h m |> not_not.mp) g hg)
  let M : ℕ := J.offDiag.attach.sup fun p ↦ k p.1 p.2
  refine ⟨1 / ((M : ℝ) + 1), by positivity, fun i hi j hj hij ↦ ?_⟩
  have hm : (i, j) ∈ J.offDiag := Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩
  have hη : (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 / ((k (i, j) hm : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right
      (Finset.le_sup (f := fun p : J.offDiag ↦ k p.1 p.2) (Finset.mem_attach _ ⟨(i, j), hm⟩)) 1
  exact (hk (i, j) hm).mono
    (actionBowenClosedBall_mono _ _ (by linarith)) (actionBowenClosedBall_mono _ _ (by linarith))
omit F in
private lemma exists_pos_closedSupOrbitPotentialSum_lt [CompactSpace X] [ContinuousConstSMul G X]
    (K : Finset G) (Φ : C(X, ℝ)) (x : X) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ η > 0, closedSupOrbitPotentialSum K Φ x (ε + η) < closedSupOrbitPotentialSum K Φ x ε + δ := by
  let M := closedSupOrbitPotentialSum K Φ x ε
  obtain ⟨k, hk⟩ := exists_empty_iInter_bowen (K : Set G) x ε
    (fun _ ↦ {z | M + δ / 2 ≤ orbitPotentialSum K Φ z})
    (fun _ ↦ isClosed_le (continuous_const (y := M + δ / 2)) (continuous_orbitPotentialSum K Φ))
    (fun _ ↦ Subset.rfl) fun z hz ↦ ⟨0, fun hle : M + δ / 2 ≤ orbitPotentialSum K Φ z ↦ by
      linarith [orbitPotentialSum_le_closedSupOrbitPotentialSum K Φ hz]⟩
  refine ⟨1 / ((k : ℝ) + 1), by positivity, lt_of_le_of_lt ?_ (show M + δ / 2 < M + δ by linarith)⟩
  rw [closedSupOrbitPotentialSum_def]; exact csSup_le
    (Set.Nonempty.image _ ⟨x, mem_actionBowenClosedBall_self _ x (by positivity)⟩)
    fun _ ⟨z, hz, heq⟩ ↦ heq ▸ le_of_not_gt fun hgt ↦ Set.disjoint_left.mp hk hz hgt.le
omit F in
private lemma bowenClosedBall_subset_of_mem_ball {K : Set G} {x y : X} {ε η : ℝ}
    (hy : y ∈ actionBowenBall K x η) :
    actionBowenClosedBall K y ε ⊆ actionBowenClosedBall K x (ε + η) := fun z hz ↦
  mem_actionBowenClosedBall_iff.mpr fun g hg ↦ by
    linarith [dist_triangle (g • z) (g • y) (g • x), mem_actionBowenClosedBall_iff.mp hz g hg,
      (mem_actionBowenBall_iff.mp hy g hg).le]
omit F in
private lemma exists_closure_approx_ball [ContinuousConstSMul G X] (K : Finset G) {A : Set X}
    {x : X} (hx : x ∈ closure A) {η : ℝ} (hη : 0 < η) {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ A, y ∈ actionBowenBall (K : Set G) x η ∧ y ∈ U := by
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.mp hx (actionBowenBall (K : Set G) x η ∩ U)
    ((isOpen_actionBowenBall K.finite_toSet x η).inter hUo) ⟨mem_actionBowenBall_self _ x hη, hxU⟩
  exact ⟨y, hyA, hy.1, hy.2⟩

/-- Closure invariance of `altBSPackingPremeasure`. -/
theorem altBSPackingPremeasure_closure [CompactSpace X] [ContinuousConstSMul G X] (Φ : C(X, ℝ))
    (A : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPackingPremeasure F Φ (closure A) s N ε = altBSPackingPremeasure F Φ A s N ε := by
  refine le_antisymm ?_ (altBSPackingPremeasure_mono_subset F Φ subset_closure s N ε)
  rw [altPre_eq, altPre_eq]; refine packPre_le_of_finset_bound F (closure A) N ε _
    fun J p hp hd ↦ ?_
  rcases J.eq_empty_or_nonempty with rfl | hJne; · simp
  obtain ⟨η, hη, hdη⟩ := exists_pos_pairwise_disjoint_add J
    (fun j ↦ (F (p j).2 : Set G)) (fun j ↦ (p j).1) ε hd
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  let δ : ℝ≥0∞ := (r : ℝ≥0∞) / (J.card : ℝ≥0∞)
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hr).ne' (ENNReal.natCast_ne_top _)
  choose y hyA hyb hyw using fun j (hj : j ∈ J) ↦ exists_closure_approx_ball (F (p j).2)
    (hp j hj).2 hη (isOpen_lt (continuous_const (y := altBSPackW F Φ s (p j)))
      ((Continuous.add (f := fun z ↦ altBSPackW F Φ s (z, (p j).2)) (g := fun _ ↦ δ))
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_orbitPotentialSum (F (p j).2) Φ)))) continuous_const))
    (ENNReal.lt_add_right ENNReal.ofReal_ne_top hδ.ne')
  exact ((Finset.sum_attach J _).symm.trans_le ((Finset.sum_le_sum fun j _ ↦
    (hyw j.1 j.2 : altBSPackW F Φ s (p j.1) < altBSPackW F Φ s (y j.1 j.2, (p j.1).2) + δ).le)
    |>.trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      Finset.univ_eq_attach]))).trans ((add_le_add le_rfl ENNReal.mul_div_le).trans
    (add_le_add (finset_sum_le_packPre F A N ε _ Finset.univ
      (fun j : J ↦ (y j.1 j.2, (p j.1).2)) (fun j _ ↦ ⟨(hp j.1 j.2).1, hyA j.1 j.2⟩)
      fun i _ j _ hij ↦ (hdη i.2 j.2 (Subtype.coe_injective.ne hij)).mono
        (bowenClosedBall_subset_of_mem_ball (hyb i.1 i.2))
        (bowenClosedBall_subset_of_mem_ball (hyb j.1 j.2))) le_rfl))
/-- Closure invariance of `altBSPackingMeasure`. -/
theorem altBSPackingMeasure_closure [CompactSpace X] [ContinuousConstSMul G X] (Φ : C(X, ℝ))
    (A : Set X) (s ε : ℝ) : altBSPackingMeasure F Φ (closure A) s ε = altBSPackingMeasure F Φ A s ε
    := by simp_rw [altBSPackingMeasure_def, altBSPackingPremeasure_closure]
/-- Closure invariance of `bsPackingPremeasure` for `0 ≤ s` and `0 ≤ ε`. -/
theorem bsPackingPremeasure_closure [CompactSpace X] [ContinuousConstSMul G X] (Φ : C(X, ℝ))
    (A : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (N : ℕ) :
    bsPackingPremeasure F Φ (closure A) s N ε = bsPackingPremeasure F Φ A s N ε := by
  refine le_antisymm ?_ (bsPackingPremeasure_mono_subset F Φ subset_closure s N ε)
  rw [bsPre_eq, bsPre_eq]; refine packPre_le_of_finset_bound F (closure A) N ε _ fun J p hp hd ↦ ?_
  rcases J.eq_empty_or_nonempty with rfl | hJne; · simp
  obtain ⟨η, hη, hdη⟩ := exists_pos_pairwise_disjoint_add
    J (fun j ↦ (F (p j).2 : Set G)) (fun j ↦ (p j).1) ε hd
  have hmul : ∀ δ > 0, ENNReal.ofReal (Real.exp (-s * δ)) * (∑ j ∈ J, bsPackW F Φ s ε (p j)) ≤
      packPre F A N ε (bsPackW F Φ s ε) := fun δ hδ ↦ by
    choose d hd0 hdlt using fun j (_ : j ∈ J) ↦
      exists_pos_closedSupOrbitPotentialSum_lt (F (p j).2) Φ (p j).1 hε hδ
    let η' : ℝ := min η (J.attach.inf' (Finset.attach_nonempty_iff.mpr hJne) fun j ↦ d j.1 j.2)
    have hη' : 0 < η' := lt_min hη ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hd0 j.1 j.2)
    have hη'η : ε + η' ≤ ε + η := add_le_add_right (min_le_left _ _) ε
    choose y hyA hyb _ using fun j (hj : j ∈ J) ↦
      exists_closure_approx_ball (F (p j).2) (hp j hj).2 hη' isOpen_univ trivial
    rw [Finset.mul_sum, ← Finset.sum_attach J _]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (finset_sum_le_packPre F A N ε (bsPackW F Φ s ε) J.attach
        (fun j : J ↦ (y j.1 j.2, (p j.1).2)) (fun j _ ↦ ⟨(hp j.1 j.2).1, hyA j.1 j.2⟩)
        fun i _ j _ hij ↦ (hdη i.2 j.2 (Subtype.coe_injective.ne hij)).mono
          ((bowenClosedBall_subset_of_mem_ball (hyb i.1 i.2)).trans
            (actionBowenClosedBall_mono _ _ hη'η))
          ((bowenClosedBall_subset_of_mem_ball (hyb j.1 j.2)).trans
            (actionBowenClosedBall_mono _ _ hη'η)))
    dsimp only [bsPackW]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hle : η' ≤ d j.1 j.2 := (min_le_right _ _).trans
      (Finset.inf'_le (fun k : J ↦ d k.1 k.2) (Finset.mem_attach _ j))
    have hsy : closedSupOrbitPotentialSum (F (p j.1).2) Φ (y j.1 j.2) ε ≤
        closedSupOrbitPotentialSum (F (p j.1).2) Φ (p j.1).1 (ε + d j.1 j.2) := by
      rw [closedSupOrbitPotentialSum_def]; exact csSup_le
        (Set.Nonempty.image _ ⟨y j.1 j.2, mem_actionBowenClosedBall_self _ _ hε⟩)
        fun _ ⟨z, hz, heq⟩ ↦ heq ▸ orbitPotentialSum_le_closedSupOrbitPotentialSum (F (p j.1).2) Φ
          (actionBowenClosedBall_mono _ _ (by linarith)
            (bowenClosedBall_subset_of_mem_ball (hyb j.1 j.2) hz))
    nlinarith [hsy.trans (hdlt j.1 j.2).le]
  have h0 : Tendsto (fun k : ℕ ↦ -s * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := -s)).mul (tendsto_one_div_add 1)
  have he : Tendsto (fun k : ℕ ↦ Real.exp (-s * (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  exact le_of_mul_tendsto_one (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top) he
    fun k ↦ hmul _ (by positivity)
/-- Closure invariance of `bsPackingMeasure` for `0 ≤ s` and `0 ≤ ε`. -/
theorem bsPackingMeasure_closure [CompactSpace X] [ContinuousConstSMul G X] (Φ : C(X, ℝ))
    (A : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    bsPackingMeasure F Φ (closure A) s ε = bsPackingMeasure F Φ A s ε := by
  simp_rw [bsPackingMeasure_def, bsPackingPremeasure_closure F Φ A hs hε]

private lemma exists_measurableSet_superset_packOuter_eq [MeasurableSpace X]
    [OpensMeasurableSpace X] (ε : ℝ) (w : X × ℕ → ℝ≥0∞)
    (hclos : ∀ A : Set X, packMeas F (closure A) ε w = packMeas F A ε w) (H : Set X) :
    ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧ packOuter F B ε w = packOuter F H ε w := by
  by_cases htop : packOuter F H ε w = ⊤; · exact ⟨univ, subset_univ H, MeasurableSet.univ,
    le_antisymm (htop ▸ le_top) (htop ▸ packOuter_mono F (subset_univ H) le_rfl fun _ ↦ le_rfl)⟩
  choose U hUcov hUcost using fun k : ℕ ↦ exists_lt_packOuter (ENNReal.lt_add_right htop
    (ENNReal.coe_pos.mpr (show (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1) by positivity)).ne')
  let B : Set X := ⋂ k : ℕ, ⋃ i : ℕ, closure (U k i)
  have hHB : H ⊆ B := subset_iInter fun k ↦ (hUcov k).trans (iUnion_mono fun _ ↦ subset_closure)
  refine ⟨B, hHB, MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    isClosed_closure.measurableSet, le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_)
      (packOuter_mono F hHB le_rfl fun _ ↦ le_rfl)⟩
  obtain ⟨k, hk_le⟩ := inv_nat_add_one_le_nnreal r hr
  exact ((packOuter_mono F (iInter_subset (fun m ↦ ⋃ i, closure (U m i)) k) le_rfl
    fun _ ↦ le_rfl).trans ((iInf_le_of_le (fun i ↦ closure (U k i))
      (iInf_le _ le_rfl)).trans_eq (by simp_rw [hclos]))).trans
    ((hUcost k).le.trans (add_le_add le_rfl (ENNReal.coe_le_coe.mpr hk_le)))
private lemma exists_measurableSet_superset_packScaleInf_eq [MeasurableSpace X]
    [OpensMeasurableSpace X] (ε : ℝ) (w : ℝ≥0 → X × ℕ → ℝ≥0∞)
    (hw_anti : ∀ p, Antitone (fun s ↦ w s p))
    (hclos : ∀ (s : ℝ≥0) (A : Set X), packMeas F (closure A) ε (w s) = packMeas F A ε (w s))
    (H : Set X) : ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧
      scaleInf (fun s ↦ packOuter F B ε (w s)) = scaleInf (fun s ↦ packOuter F H ε (w s)) := by
  have hmono : ∀ {A B}, A ⊆ B → ∀ s, packOuter F A ε (w s) ≤ packOuter F B ε (w s) :=
    fun hAB _ ↦ packOuter_mono F hAB le_rfl fun _ ↦ le_rfl
  by_cases htop : scaleInf (fun s ↦ packOuter F H ε (w s)) = ⊤
  · exact ⟨univ, subset_univ H, MeasurableSet.univ,
      le_antisymm (htop ▸ le_top) (scaleInf_mono fun s ↦ hmono (subset_univ H) s)⟩
  lift scaleInf (fun s ↦ packOuter F H ε (w s)) to ℝ≥0 using htop with M hM
  let sq : ℕ → ℝ≥0 := fun k ↦ M + 1 / ((k : ℝ≥0) + 1)
  have hz : ∀ k : ℕ, packOuter F H ε (w (sq k)) = 0 := fun k ↦ scaleInf_lt_imp_eq_zero
    (fun _ _ hs ↦ packOuter_mono F Subset.rfl le_rfl fun p ↦ hw_anti p hs)
    (by rw [← hM, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right M (by positivity))
  choose B hHB hBm hBeq using fun k : ℕ ↦
    exists_measurableSet_superset_packOuter_eq F ε (w (sq k)) (hclos (sq k)) H
  refine ⟨⋂ k : ℕ, B k, subset_iInter hHB, MeasurableSet.iInter hBm, le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_)
      (hM ▸ scaleInf_mono fun s ↦ hmono (subset_iInter hHB) s)⟩
  obtain ⟨k, hk_le⟩ := inv_nat_add_one_le_nnreal r hr
  exact (iInf₂_le (sq k) (nonpos_iff_eq_zero.mp
    ((hmono (iInter_subset B k) (sq k)).trans_eq ((hBeq k).trans (hz k))))).trans
    (by rw [← ENNReal.coe_add, ENNReal.coe_le_coe]; exact add_le_add le_rfl hk_le)
/-- Borel measurable hull regularity for `altBSPackingScaleDim`. -/
theorem exists_measurableSet_superset_altBSPackingScaleDim_eq [CompactSpace X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [OpensMeasurableSpace X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) (ε : ℝ) : ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧
      altBSPackingScaleDim F Φ B ε = altBSPackingScaleDim F Φ H ε := by
  simp_rw [altBSPackingScaleDim_def, altOuter_eq]
  exact exists_measurableSet_superset_packScaleInf_eq F ε (fun s ↦ altBSPackW F Φ s)
    (fun p _ _ hs ↦ exp_neg_mono
      (orbitPotentialSum_nonneg hΦ (F p.2) p.1) (NNReal.coe_le_coe.mpr hs))
    (fun s U ↦ by
      have h := altBSPackingMeasure_closure F Φ U (s : ℝ) ε; rwa [altMeas_eq, altMeas_eq] at h) H
/-- Borel measurable hull regularity for `bsPackingScaleDim` (`0 ≤ ε`). -/
theorem exists_measurableSet_superset_bsPackingScaleDim_eq [CompactSpace X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [OpensMeasurableSpace X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) {ε : ℝ} (hε : 0 ≤ ε) : ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧
      bsPackingScaleDim F Φ B ε = bsPackingScaleDim F Φ H ε := by
  simp_rw [bsPackingScaleDim_def, bsOuter_eq]
  exact exists_measurableSet_superset_packScaleInf_eq F ε (fun s ↦ bsPackW F Φ s ε)
    (fun p _ _ hs ↦ exp_neg_mono
      (closedSupOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε) (NNReal.coe_le_coe.mpr hs))
    (fun s U ↦ by
      have h := bsPackingMeasure_closure F Φ U s.2 hε; rwa [bsMeas_eq, bsMeas_eq] at h) H

private lemma packScaleInf_iUnion_eq_iSup (ε : ℝ) (w : ℝ≥0 → X × ℕ → ℝ≥0∞)
    (hw_anti : ∀ p, Antitone (fun s ↦ w s p)) (H : ℕ → Set X) :
    scaleInf (fun s ↦ packOuter F (⋃ i, H i) ε (w s)) =
      ⨆ i : ℕ, scaleInf (fun s ↦ packOuter F (H i) ε (w s)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ scaleInf_mono fun s ↦
    packOuter_mono F (subset_iUnion H i) le_rfl fun _ ↦ le_rfl)
  rcases eq_or_ne (⨆ i : ℕ, scaleInf (fun s ↦ packOuter F (H i) ε (w s))) ⊤ with htop | htop
  · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  have hlt := ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hr).ne'
  lift (⨆ i : ℕ, scaleInf (fun s ↦ packOuter F (H i) ε (w s))) to ℝ≥0 using htop with M hM
  have ht : ∀ i : ℕ, packOuter F (H i) ε (w (M + r)) = 0 := fun i ↦ scaleInf_lt_imp_eq_zero
    (fun _ _ hs ↦ packOuter_mono F Subset.rfl le_rfl fun p ↦ hw_anti p hs)
    ((le_iSup (fun j ↦ scaleInf (fun s ↦ packOuter F (H j) ε (w s))) i).trans_lt
      (by simpa [hM] using hlt))
  exact (iInf₂_le (M + r) (nonpos_iff_eq_zero.mp <|
    (packOuter_iUnion_le F H ε (w (M + r))).trans (by simp [ht]))).trans_eq (by simp)
/-- Countable union stability of `bsPackingScaleDim` (`0 ≤ ε`, `Φ ≥ 0`). -/
theorem bsPackingScaleDim_iUnion_eq_iSup [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    bsPackingScaleDim F Φ (⋃ i, H i) ε = ⨆ i : ℕ, bsPackingScaleDim F Φ (H i) ε := by
  simp_rw [bsPackingScaleDim_def, bsOuter_eq]; exact packScaleInf_iUnion_eq_iSup F ε
    (fun s ↦ bsPackW F Φ s ε) (fun p _ _ hs ↦ exp_neg_mono
      (closedSupOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε) (NNReal.coe_le_coe.mpr hs)) H
/-- Countable union stability of `altBSPackingScaleDim` (`Φ ≥ 0`). -/
theorem altBSPackingScaleDim_iUnion_eq_iSup {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X)
    (ε : ℝ) :
    altBSPackingScaleDim F Φ (⋃ i, H i) ε = ⨆ i : ℕ, altBSPackingScaleDim F Φ (H i) ε := by
  simp_rw [altBSPackingScaleDim_def, altOuter_eq]; exact packScaleInf_iUnion_eq_iSup F ε
    (fun s ↦ altBSPackW F Φ s) (fun p _ _ hs ↦ exp_neg_mono
      (orbitPotentialSum_nonneg hΦ (F p.2) p.1) (NNReal.coe_le_coe.mpr hs)) H
/-- Countable union stability of `bsPackingDim` (`Φ ≥ 0`). -/
theorem bsPackingDim_iUnion_eq_iSup [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X) :
    bsPackingDim F Φ (⋃ i, H i) = ⨆ i : ℕ, bsPackingDim F Φ (H i) := by
  simp_rw [bsPackingDim_def]; rw [iSup_comm]; refine iSup_congr fun ε ↦ ?_
  by_cases hε : 0 < ε; · simp only [iSup_pos hε, bsPackingScaleDim_iUnion_eq_iSup F hΦ H hε.le]
  simp only [iSup_neg hε, iSup_const]
/-- Countable union stability of `altBSPackingDim` (`Φ ≥ 0`). -/
theorem altBSPackingDim_iUnion_eq_iSup {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X) :
    altBSPackingDim F Φ (⋃ i, H i) = ⨆ i : ℕ, altBSPackingDim F Φ (H i) := by
  simp_rw [altBSPackingDim_def, altBSPackingScaleDim_iUnion_eq_iSup F hΦ H]
  rw [iSup_comm]; refine iSup_congr fun ε ↦ ?_; by_cases hε : 0 < ε <;> simp [hε]

omit [Monoid G] [PseudoMetricSpace X] [MulAction G X] F in
private lemma exists_measurableSet_superset_iSup_radius_eq [MeasurableSpace X] (d : Set X → ℝ →
    ℝ≥0∞) (hmono : ∀ {A B}, A ⊆ B → ∀ ε, d A ε ≤ d B ε) (hanti : ∀ A, AntitoneOn (d A) (Set.Ici 0))
    (hhull : ∀ (A : Set X) (k : ℕ), ∃ B : Set X, A ⊆ B ∧ MeasurableSet B ∧
      d B (1 / ((k : ℝ) + 1)) = d A (1 / ((k : ℝ) + 1))) (H : Set X) :
    ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧
      (⨆ (ε : ℝ) (_ : 0 < ε), d B ε) = ⨆ (ε : ℝ) (_ : 0 < ε), d H ε := by
  choose B hHB hBm hBeq using fun k : ℕ ↦ hhull H k
  refine ⟨⋂ k : ℕ, B k, subset_iInter hHB, MeasurableSet.iInter hBm,
    le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_mono fun ε _ ↦ hmono (subset_iInter hHB) ε)⟩
  obtain ⟨k, hk⟩ := inv_nat_add_one_le_nnreal ⟨ε, hε.le⟩ hε
  exact ((hmono (iInter_subset B k) ε).trans
    (hanti (B k) (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity) hε.le (by exact_mod_cast hk)))
    |>.trans ((hBeq k).le.trans (le_iSup₂ (f := fun e (_ : 0 < e) ↦ d H e) _ (by positivity)))
/-- Borel measurable hull regularity for `altBSPackingDim` (`Φ ≥ 0`). -/
theorem exists_measurableSet_superset_altBSPackingDim_eq [CompactSpace X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) :
    ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧ altBSPackingDim F Φ B = altBSPackingDim F Φ H := by
  simp_rw [altBSPackingDim_def]; exact exists_measurableSet_superset_iSup_radius_eq
    (altBSPackingScaleDim F Φ) (fun h ε ↦ altBSPackingScaleDim_mono F Φ h ε)
    (fun A _ _ _ _ hle ↦ altBSPackingScaleDim_antitone_radius F Φ A hle)
    (fun A _ ↦ exists_measurableSet_superset_altBSPackingScaleDim_eq F hΦ A _) H
/-- Borel measurable hull regularity for `bsPackingDim` (`Φ ≥ 0`). -/
theorem exists_measurableSet_superset_bsPackingDim_eq [CompactSpace X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) :
    ∃ B : Set X, H ⊆ B ∧ MeasurableSet B ∧ bsPackingDim F Φ B = bsPackingDim F Φ H := by
  simp_rw [bsPackingDim_def]; exact exists_measurableSet_superset_iSup_radius_eq
    (bsPackingScaleDim F Φ) (fun h ε ↦ bsPackingScaleDim_mono F Φ h ε)
    (fun A ↦ bsPackingScaleDim_antitoneOn_radius F Φ A)
    (fun A _ ↦ exists_measurableSet_superset_bsPackingScaleDim_eq F hΦ A (by positivity)) H

/-- At fixed `ε ≥ 0`, `bsPackingScaleDim ≤ altBSPackingScaleDim`. -/
theorem bsPackingScaleDim_le_altBSPackingScaleDim [CompactSpace X] [ContinuousConstSMul G X]
    (Φ : C(X, ℝ)) (H : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    bsPackingScaleDim F Φ H ε ≤ altBSPackingScaleDim F Φ H ε := by
  simp_rw [bsPackingScaleDim_def, altBSPackingScaleDim_def, bsOuter_eq, altOuter_eq]
  exact scaleInf_mono fun s ↦ packOuter_mono_exp F H le_rfl fun p ↦ mul_le_mul_of_nonpos_left
    (orbitPotentialSum_le_closedSupOrbitPotentialSum_self (F p.2) Φ p.1 hε) (neg_nonpos.mpr s.2)
/-- Oscillation comparison for small `ε > 0` (`potOsc Φ ε ≤ minPotential Φ`). -/
theorem mul_altBSPackingScaleDim_le_bsPackingScaleDim [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) {ε : ℝ} (hε : 0 < ε)
    (hosc : potOsc Φ ε ≤ minPotential Φ) :
    ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) * altBSPackingScaleDim F Φ H ε ≤
      bsPackingScaleDim F Φ H ε := by
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let c : ℝ := 1 - potOsc Φ ε / minPotential Φ
  rcases eq_or_lt_of_le (sub_nonneg.mpr ((div_le_one hmin).mpr hosc) : 0 ≤ c) with hc0 | hc
  · simp [← hc0]
  rw [bsPackingScaleDim_def]; refine le_iInf₂ fun u hu ↦ ?_
  let t : ℝ≥0 := ⟨(u : ℝ) / c, div_nonneg u.2 hc.le⟩
  have hct : c * (t : ℝ) = (u : ℝ) := mul_div_cancel₀ _ hc.ne'
  have hcs : altBSPackingOuterMeasure F Φ H (t : ℝ) ε ≤ bsPackingOuterMeasure F Φ H (u : ℝ) ε := by
    rw [altOuter_eq, bsOuter_eq]; refine packOuter_mono_exp F H le_rfl fun p ↦ ?_
    let S := closedSupOrbitPotentialSum (F p.2) Φ p.1 ε
    have hdiv : ((F p.2).card : ℝ) ≤ S / minPotential Φ :=
      (le_div_iff₀ hmin).mpr ((card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1).trans
        (orbitPotentialSum_le_closedSupOrbitPotentialSum_self _ _ _ hε.le))
    have hmul : c * S ≤ orbitPotentialSum (F p.2) Φ p.1 := by
      dsimp only [c]; rw [sub_mul, one_mul]
      linarith [(closedSupOrbitPotentialSum_le_add_osc (F p.2) Φ p.1 hε : S ≤ _),
        mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε),
        show S / minPotential Φ * potOsc Φ ε = potOsc Φ ε / minPotential Φ * S by ring]
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact (show (u : ℝ) * S = (t : ℝ) * (c * S) by rw [← hct]; ring).trans_le
      (mul_le_mul_of_nonneg_left hmul t.2)
  have htd : altBSPackingScaleDim F Φ H ε ≤ (t : ℝ≥0∞) := by
    rw [altBSPackingScaleDim_def]; exact iInf₂_le t (nonpos_iff_eq_zero.mp (hu ▸ hcs))
  refine (mul_le_mul_right htd _).trans_eq ?_
  rw [ENNReal.ofReal_eq_coe_nnreal hc.le, ← ENNReal.coe_mul]
  exact congrArg _ (NNReal.coe_injective hct)
/-- Equivalence `bsPackingDim F Φ H = altBSPackingDim F Φ H`. -/
theorem bsPackingDim_eq_altBSPackingDim [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 < Φ x) (H : Set X) : bsPackingDim F Φ H = altBSPackingDim F Φ H := by
  refine le_antisymm ?_ ?_
  · rw [bsPackingDim_def, altBSPackingDim_def]
    exact iSup₂_mono fun ε hε ↦ bsPackingScaleDim_le_altBSPackingScaleDim F Φ H hε.le
  rcases isEmpty_or_nonempty X with _ | _
  · obtain rfl := Set.eq_empty_of_isEmpty H; simp [altBSPackingDim_empty]
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  rw [altBSPackingDim_def]; refine iSup₂_le fun ε₀ hε₀ ↦ ?_
  have h_mul : ∀ r : ℝ, r < 1 → 0 < r →
      ENNReal.ofReal r * altBSPackingScaleDim F Φ H ε₀ ≤ bsPackingDim F Φ H := fun r hr1 _ ↦ by
    obtain ⟨η, hη, huc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
      ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
    let ε : ℝ := min (η / 2) (ε₀ / 2); have hε : 0 < ε := lt_min (half_pos hη) (half_pos hε₀)
    have hlt : potOsc Φ ε < (1 - r) * minPotential Φ := by
      have h1 := huc hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact
        (min_le_left _ _).trans_lt (half_lt_self hη))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
    have hr_le : r ≤ 1 - potOsc Φ ε / minPotential Φ := by linarith [(div_le_iff₀ hmin).mpr hlt.le]
    rw [bsPackingDim_def]
    exact ((mul_le_mul (ENNReal.ofReal_le_ofReal hr_le) (altBSPackingScaleDim_antitone_radius F Φ H
      ((min_le_right (η / 2) (ε₀ / 2)).trans_lt (half_lt_self hε₀)).le) zero_le zero_le).trans
      (mul_altBSPackingScaleDim_le_bsPackingScaleDim F hΦ H hε
        (hlt.trans_le (mul_le_of_le_one_left hmin.le (by linarith))).le)).trans
      (le_iSup₂ (f := fun (e : ℝ) (_ : 0 < e) ↦ bsPackingScaleDim F Φ H e) ε hε)
  rcases eq_or_ne (altBSPackingScaleDim F Φ H ε₀) ⊤ with htop | htop
  · have hh := h_mul (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (by simp)] at hh; exact htop ▸ hh
  · refine le_of_mul_tendsto_one htop (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add 2)) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact h_mul (1 - 1 / ((k : ℝ) + 2)) (by linarith) (by linarith)

private lemma altBSPremeasure_le_altBSPackingPremeasure_of_two_mul_add [CompactSpace X]
    [ContinuousConstSMul G X] (Φ : C(X, ℝ)) (U : Set X) (s : ℝ) (n : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) : altBSPremeasure F Φ U s n (2 * ε + δ) ≤ altBSPackingPremeasure F Φ U s n ε := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ actionBowenBall (F n : Set G) c (ε / 2))
    (fun c ↦ isOpen_actionBowenBall (F n).finite_toSet c (ε / 2))
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_actionBowenBall_self _ y (half_pos hε)⟩)
  let S : Set ℕ := {k : ℕ | ∃ J : Finset U, J.card = k ∧ (J : Set U).Pairwise fun i j ↦
    Disjoint (actionBowenClosedBall (F n : Set G) i.1 ε)
      (actionBowenClosedBall (F n : Set G) j.1 ε)}
  have hbdd : BddAbove S := ⟨t.card, by
    rintro _ ⟨J, rfl, hJ⟩; choose φ hφt hφb using fun i : J ↦ show ∃ c ∈ t,
      i.1.1 ∈ actionBowenBall (F n : Set G) c (ε / 2) by simpa using ht (mem_univ i.1.1)
    have hinj : Function.Injective (fun i : J ↦ (⟨φ i, hφt i⟩ : t)) := fun i j hij ↦ by
      by_contra hne; have hceq : φ i = φ j := congrArg Subtype.val hij
      refine Set.disjoint_left.mp (hJ i.2 j.2 (Subtype.coe_injective.ne hne))
        (mem_actionBowenClosedBall_self _ i.1.1 hε.le)
        (mem_actionBowenClosedBall_iff.mpr fun g hg ↦ ?_)
      have hb : dist (g • φ i) (g • j.1.1) < ε / 2 := by rw [dist_comm, hceq]; exact hφb j g hg
      linarith [dist_triangle (g • i.1.1) (g • φ i) (g • j.1.1), hφb i g hg]
    rw [← Fintype.card_coe J, ← Fintype.card_coe t]; exact Fintype.card_le_of_injective _ hinj⟩
  have h0S : (0 : ℕ) ∈ S := ⟨∅, Finset.card_empty, by simp⟩
  obtain ⟨J, hJc, hJd⟩ := Nat.sSup_mem ⟨0, h0S⟩ hbdd
  have hcov : U ⊆ ⋃ j ∈ J, actionBowenBall (F n : Set G) j.1 (2 * ε + δ) := fun y hy ↦ by
    obtain ⟨j, hj, hnd⟩ : ∃ j ∈ J, ¬ Disjoint (actionBowenClosedBall (F n : Set G) y ε)
        (actionBowenClosedBall (F n : Set G) j.1 ε) := by
      by_contra! hd; by_cases hyJ : (⟨y, hy⟩ : U) ∈ J
      · exact Set.disjoint_left.mp (hd ⟨y, hy⟩ hyJ)
          (mem_actionBowenClosedBall_self _ y hε.le) (mem_actionBowenClosedBall_self _ y hε.le)
      · have hle := le_csSup hbdd ⟨insert (⟨y, hy⟩ : U) J, rfl, by
          rw [Finset.coe_insert]; exact Set.pairwise_insert.mpr
            ⟨hJd, fun j hj _ ↦ ⟨hd j hj, (hd j hj).symm⟩⟩⟩
        rw [Finset.card_insert_of_notMem hyJ, hJc] at hle; omega
    obtain ⟨z, hzy, hzj⟩ := Set.not_disjoint_iff.mp hnd
    refine mem_iUnion₂.mpr ⟨j, hj, mem_actionBowenBall_iff.mpr fun g hg ↦ ?_⟩
    have h1 := mem_actionBowenClosedBall_iff.mp hzy g hg; rw [dist_comm] at h1
    linarith [dist_triangle (g • y) (g • z) (g • j.1), mem_actionBowenClosedBall_iff.mp hzj g hg]
  exact (altBSPremeasure_le_finset_sum F Φ U s n (2 * ε + δ) J (fun j ↦ (j.1, n))
    (fun _ _ ↦ le_rfl) hcov).trans (finset_sum_le_altBSPackingPremeasure F Φ U s n ε J
      (fun j ↦ (j.1, n)) (fun j _ ↦ ⟨le_rfl, j.2⟩) hJd)
/-- Comparison `altBSMeasure F Φ H s (2 * ε + δ) ≤ altBSPackingOuterMeasure F Φ H s ε`. -/
theorem altBSMeasure_le_altBSPackingOuterMeasure [CompactSpace X] [ContinuousConstSMul G X]
    (Φ : C(X, ℝ)) (H : Set X) (s : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    altBSMeasure F Φ H s (2 * ε + δ) ≤ altBSPackingOuterMeasure F Φ H s ε := by
  rw [altBSPackingOuterMeasure_def]; refine le_iInf₂ fun U hcov ↦
    (((altBSMeasure_mono_subset F Φ hcov s _).trans (altBSMeasure_iUnion_le F Φ U s _)).trans
      (tsum_le_tsum fun i ↦ ?_))
  rw [altBSMeasure_def, altBSPackingMeasure_def]; refine iSup_le fun N ↦ le_iInf fun n ↦
    ((altBSPremeasure_mono_horizon F Φ (U i) s _ (le_max_left N n)).trans
      (altBSPremeasure_le_altBSPackingPremeasure_of_two_mul_add F Φ (U i) s (max N n) hε hδ)).trans
      (altBSPackingPremeasure_anti_horizon F Φ (U i) s ε (le_max_right N n))
/-- Scale-level comparison `altBSScaleDim F Φ H (2 * ε + δ) ≤ altBSPackingScaleDim F Φ H ε`. -/
theorem altBSScaleDim_le_altBSPackingScaleDim [CompactSpace X] [ContinuousConstSMul G X]
    (Φ : C(X, ℝ)) (H : Set X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    altBSScaleDim F Φ H (2 * ε + δ) ≤ altBSPackingScaleDim F Φ H ε := by
  rw [altBSScaleDim_def, altBSPackingScaleDim_def]
  exact scaleInf_mono fun s ↦ altBSMeasure_le_altBSPackingOuterMeasure F Φ H (s : ℝ) hε hδ
/-- BS dimension is bounded above by BS packing dimension: `bsDim F Φ H ≤ bsPackingDim F Φ H`. -/
theorem bsDim_le_bsPackingDim [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 < Φ x) (H : Set X) : bsDim F Φ H ≤ bsPackingDim F Φ H := by
  rw [bsDim_eq_altBSDim F hΦ H, bsPackingDim_eq_altBSPackingDim F hΦ H,
    altBSDim_def, altBSPackingDim_def]; refine iSup₂_le fun r hr ↦ ?_
  have hr3 : 0 < r / 3 := by positivity
  exact ((show altBSScaleDim F Φ H r = altBSScaleDim F Φ H (2 * (r / 3) + r / 3) by ring_nf).le
    |>.trans (altBSScaleDim_le_altBSPackingScaleDim F Φ H hr3 hr3)).trans
    (le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSPackingScaleDim F Φ H e) (r / 3) hr3)

private lemma packingScalePressure_add_le [CompactSpace X] (Φ : C(X, ℝ)) (H : Set X) (ε t : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) : packingScalePressure F (-((t + τ) • Φ)) H ε +
      ((τ * minPotential Φ : ℝ) : EReal) ≤ packingScalePressure F (-(t • Φ)) H ε := by
  simp only [packingScalePressure_def]; refine le_sInf ?_; rintro _ ⟨s, rfl, hs0⟩
  have hm : packingOuterMeasure F (-((t + τ) • Φ)) H (s - τ * minPotential Φ) ε ≤
      packingOuterMeasure F (-(t • Φ)) H s ε := by
    simp_rw [pOuter_eq]; exact packOuter_mono_exp F H le_rfl fun p ↦ by
      simp only [orbitPotentialSum_neg, orbitPotentialSum_smul]
      nlinarith [card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1]
  have hs' : ((s - τ * minPotential Φ : ℝ) : EReal) ∈ {u : EReal | ∃ r : ℝ,
      u = (r : EReal) ∧ packingOuterMeasure F (-((t + τ) • Φ)) H r ε = 0} :=
    ⟨s - τ * minPotential Φ, rfl, nonpos_iff_eq_zero.mp (hs0 ▸ hm)⟩
  exact (add_le_add (sInf_le hs') le_rfl).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)
/-- Monotonicity shift inequality for `packingPressure` (`τ ≥ 0`). -/
theorem packingPressure_add_le [CompactSpace X] (Φ : C(X, ℝ)) (H : Set X) (t : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : packingPressure F (-((t + τ) • Φ)) H + ((τ * minPotential Φ : ℝ) : EReal) ≤
      packingPressure F (-(t • Φ)) H :=
  (ereal_add_coe_le_iff _ _ _).mpr <| by
    rw [packingPressure_def]; refine iSup₂_le fun ε hε ↦ (ereal_add_coe_le_iff _ _ _).mp <|
      (packingScalePressure_add_le F Φ H ε t hτ).trans ?_; rw [packingPressure_def]
    exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ packingScalePressure F (-(t • Φ)) H e) ε hε
private lemma packingPressure_zero_nonneg {H : Set X} (hH : H.Nonempty) :
    (0 : EReal) ≤ packingPressure F 0 H := by
  have h1 : (0 : EReal) ≤ packingScalePressure F 0 H 1 := by
    rw [packingScalePressure_def]; refine le_sInf ?_; rintro _ ⟨s, rfl, hs0⟩
    by_contra! hlt; obtain ⟨x₀, hx₀⟩ := hH
    refine (zero_lt_one.trans_le ?_).ne' hs0; rw [packingOuterMeasure_def]
    refine le_iInf₂ fun U hcov ↦ ?_; obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx₀)
    refine (show (1 : ℝ≥0∞) ≤ packingMeasure F 0 (U i) s 1 from ?_).trans
      (le_tsum (f := fun j ↦ packingMeasure F 0 (U j) s 1) i)
    rw [packingMeasure_def]; refine le_iInf fun N ↦ (show (1 : ℝ≥0∞) ≤ _ from ?_).trans
      (finset_sum_le_packingPremeasure F 0 (U i) s N 1 ({()} : Finset Unit) (fun _ ↦ (x₀, N))
        (fun _ _ ↦ ⟨le_rfl, hi⟩) (by simp))
    simp only [Finset.sum_singleton, orbitPotentialSum_def, ContinuousMap.zero_apply,
      Finset.sum_const_zero, add_zero]; exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp
        (mul_nonneg (neg_pos.mpr (EReal.coe_lt_coe_iff.mp hlt)).le (Nat.cast_nonneg _)))
  rw [packingPressure_def]; exact h1.trans
    (le_iSup₂ (f := fun e (_ : 0 < e) ↦ packingScalePressure F 0 H e) 1 zero_lt_one)
private lemma packingOuterMeasure_neg_smul_bound [CompactSpace X] [Nonempty X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 < Φ x) (H : Set X) (t ε : ℝ) {r : ℝ} :
    (0 ≤ r → packingOuterMeasure F (-(t • Φ)) H r ε ≤
      altBSPackingOuterMeasure F Φ H (t + r / maxPotential Φ) ε) ∧
    (0 ≤ r → altBSPackingOuterMeasure F Φ H (t - r / maxPotential Φ) ε ≤
      packingOuterMeasure F (-(t • Φ)) H (-r) ε) := by
  have hmax : 0 < maxPotential Φ := maxPotential_pos hΦ; simp_rw [pOuter_eq, altOuter_eq]
  refine ⟨fun hr ↦ packOuter_mono_exp F H le_rfl fun p ↦ ?_,
    fun hr ↦ packOuter_mono_exp F H le_rfl fun p ↦ ?_⟩ <;>
  · simp only [orbitPotentialSum_neg, orbitPotentialSum_smul]
    have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hmax).mpr
      (orbitPotentialSum_le_card_mul_maxPotential (F p.2) Φ p.1)) hr
    linarith [show r * (orbitPotentialSum (F p.2) Φ p.1 / maxPotential Φ) =
      (r / maxPotential Φ) * orbitPotentialSum (F p.2) Φ p.1 from by ring]
private lemma packingPressure_neg_smul_le_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) {t : ℝ} (ht : 0 ≤ t)
    (hdim : bsPackingDim F Φ H ≤ ENNReal.ofReal t) : packingPressure F (-(t • Φ)) H ≤ 0 := by
  have hmax : 0 < maxPotential Φ := maxPotential_pos hΦ
  rw [bsPackingDim_eq_altBSPackingDim F hΦ H] at hdim
  rw [packingPressure_def]; refine iSup₂_le fun ε hε ↦ ?_
  have hs_le : ∀ s : ℝ, 0 < s → packingScalePressure F (-(t • Φ)) H ε ≤ (s : EReal) := fun s hs ↦ by
    rw [packingScalePressure_def]; refine sInf_le ⟨s, rfl, nonpos_iff_eq_zero.mp ?_⟩
    let u₀ : ℝ≥0 := ⟨t + s / maxPotential Φ, by positivity⟩
    have hlt : altBSPackingDim F Φ H < (u₀ : ℝ≥0∞) := by
      rw [ENNReal.coe_nnreal_eq]; exact hdim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (by change 0 < t + s / maxPotential Φ; linarith [div_pos hs hmax])).mpr
        (by change t < t + s / maxPotential Φ; linarith [div_pos hs hmax]))
    rw [altBSPackingDim_def] at hlt; have hε_lt := (le_iSup₂ (f := fun e (_ : 0 < e) ↦
      altBSPackingScaleDim F Φ H e) ε hε).trans_lt hlt; rw [altBSPackingScaleDim_def] at hε_lt
    exact ((packingOuterMeasure_neg_smul_bound F hΦ H t ε).1 hs.le).trans_eq
      (scaleInf_lt_imp_eq_zero
        (fun _ _ h ↦ altBSPackingOuterMeasure_antitone_s F (fun x ↦ (hΦ x).le) H ε h) hε_lt)
  cases hP : packingScalePressure F (-(t • Φ)) H ε using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (hP ▸ hs_le 1 zero_lt_one) (EReal.coe_lt_top 1).not_ge
  | coe x =>
    by_contra! hgt; have hh := hs_le (x / 2) (half_pos (EReal.coe_lt_coe_iff.mp hgt))
    rw [hP, EReal.coe_le_coe_iff] at hh; linarith [EReal.coe_lt_coe_iff.mp hgt]
private lemma packingPressure_neg_smul_ge_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : H.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (hdim : ENNReal.ofReal t ≤ bsPackingDim F Φ H) :
    0 ≤ packingPressure F (-(t • Φ)) H := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [zero_smul, neg_zero] using packingPressure_zero_nonneg F hH
  have hmax : 0 < maxPotential Φ := maxPotential_pos hΦ
  rw [bsPackingDim_eq_altBSPackingDim F hΦ H] at hdim
  have h_neg : ∀ s : ℝ, s < 0 → (s : EReal) < packingPressure F (-(t • Φ)) H := fun s hs ↦ by
    let r : ℝ := min ((-s) / 2) (t * maxPotential Φ / 2)
    have hr : 0 < r := lt_min (half_pos (neg_pos.mpr hs)) (by positivity)
    let u : ℝ := t - r / maxPotential Φ; have hu : 0 < u := by
      have h1 : r / maxPotential Φ ≤ t / 2 :=
        (div_le_iff₀ hmax).mpr (by linarith [min_le_right ((-s) / 2) (t * maxPotential Φ / 2)])
      dsimp only [u]; linarith
    have hlt : ENNReal.ofReal u < altBSPackingDim F Φ H := ((ENNReal.ofReal_lt_ofReal_iff
      ht_pos).mpr (by dsimp only [u]; linarith [div_pos hr hmax])).trans_le hdim
    simp only [altBSPackingDim_def, lt_iSup_iff] at hlt; obtain ⟨ε, hε, hε_lt⟩ := hlt
    have hne0 : altBSPackingOuterMeasure F Φ H u ε ≠ 0 := fun h0 ↦ by
      let u₀ : ℝ≥0 := ⟨u, hu.le⟩; have hle : altBSPackingScaleDim F Φ H ε ≤ (u₀ : ℝ≥0∞) := by
        rw [altBSPackingScaleDim_def]; exact iInf₂_le u₀ h0
      exact (hle.trans_eq (ENNReal.ofReal_eq_coe_nnreal hu.le).symm).not_gt hε_lt
    have hm : packingOuterMeasure F (-(t • Φ)) H (-r) ε ≠ 0 := fun h0 ↦ hne0 <|
      nonpos_iff_eq_zero.mp <| h0 ▸ (packingOuterMeasure_neg_smul_bound F hΦ H t ε).2 hr.le
    have hp_ge : ((-r : ℝ) : EReal) ≤ packingScalePressure F (-(t • Φ)) H ε := by
      rw [packingScalePressure_def]; refine le_sInf ?_; rintro _ ⟨s', rfl, hs'0⟩; by_contra! hlt'
      exact hm (nonpos_iff_eq_zero.mp ((packingOuterMeasure_antitone_s F _ H ε
        (EReal.coe_lt_coe_iff.mp hlt').le).trans_eq hs'0))
    have hsr : s < -r := by have : r ≤ (-s) / 2 := min_le_left _ _; linarith
    rw [packingPressure_def]; exact (EReal.coe_lt_coe_iff.mpr hsr).trans_le (hp_ge.trans
      (le_iSup₂ (f := fun e (_ : 0 < e) ↦ packingScalePressure F (-(t • Φ)) H e) ε hε))
  refine le_of_forall_lt fun a ha ↦ ?_; cases a using EReal.rec with
  | bot => exact (EReal.bot_lt_coe (-1)).trans (h_neg (-1) (by norm_num))
  | top => exact absurd ha (by simp)
  | coe s => exact h_neg s (EReal.coe_lt_coe_iff.mp ha)
/-- Characterization of roots of Bowen's packing pressure equation `P^P_H(F, -t • Φ) = 0`. -/
theorem packingPressure_neg_smul_eq_zero_iff [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : H.Nonempty)
    (t : ℝ) : packingPressure F (-(t • Φ)) H = 0 ↔ 0 ≤ t ∧ bsPackingDim F Φ H = ENNReal.ofReal t :=
  ereal_root_eq_zero_iff (minPotential_pos hΦ) (fun u τ hτ ↦ packingPressure_add_le F Φ H u hτ)
    (by simpa using packingPressure_zero_nonneg F hH)
    (fun u hu hdim ↦ packingPressure_neg_smul_le_zero F hΦ H hu hdim)
    (fun u hu hdim ↦ packingPressure_neg_smul_ge_zero F hΦ hH hu hdim) t
/-- **Bowen's equation for BS packing dimension**: `(bsPackingDim F Φ H).toReal` is the unique
real root of `packingPressure F (-(t • Φ)) H = 0` when `H` is nonempty and `bsPackingDim < ⊤`. -/
theorem existsUnique_packingPressure_eq_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : H.Nonempty)
    (hfin : bsPackingDim F Φ H < ⊤) : ∃! t : ℝ, packingPressure F (-(t • Φ)) H = 0 := by
  refine ⟨(bsPackingDim F Φ H).toReal, (packingPressure_neg_smul_eq_zero_iff F hΦ hH _).mpr
    ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin.ne).symm⟩, fun t ht ↦ ?_⟩
  obtain ⟨ht0, heq⟩ := (packingPressure_neg_smul_eq_zero_iff F hΦ hH t).mp ht
  rw [heq, ENNReal.toReal_ofReal ht0]
/-- If `packingPressure F (-(t • Φ)) H = 0`, then `bsPackingDim F Φ H = ENNReal.ofReal t`. -/
theorem bsPackingDim_eq_ofReal_of_packingPressure_eq_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : H.Nonempty)
    {t : ℝ} (ht : packingPressure F (-(t • Φ)) H = 0) : bsPackingDim F Φ H = ENNReal.ofReal t :=
  ((packingPressure_neg_smul_eq_zero_iff F hΦ hH t).mp ht).2
end PackingTheory

end Papers.arxiv_2507_00703
