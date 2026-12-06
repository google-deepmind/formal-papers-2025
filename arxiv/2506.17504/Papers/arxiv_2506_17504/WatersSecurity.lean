module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Nishino, Kazumasa Omote, Keita
   Emura, "A Smart Contract-based Non-Transferable Signature Verification System using
   Nominative Signatures", arXiv:2506.17504, https://arxiv.org/abs/2506.17504. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Papers.arxiv_2506_17504.GroupAssignment
public import Papers.arxiv_2506_17504.HanaokaSchuldt
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Asymmetric Waters Signature Scheme and EUF-CMA Reduction to Asymmetric CDH

Formalization of the modified Waters signature evaluation in Section 5 of Nishino, Omote, and
Emura (*"A Smart Contract-based Non-Transferable Signature Verification System using Nominative
Signatures"*, `arXiv:2506.17504`, `main.tex:513-521`).

## Main definitions

* `Papers.arxiv_2506_17504.WatersPK`, `WatersSK`, `WatersSig`, `watersScheme`: the modified
  asymmetric Waters signature scheme with signatures `(g₁^r, g₂^r, h^α H_W(m)^r) ∈ G₁ × G₂²`
  (`main.tex:513`), directly instantiating `Cslib.Crypto.Signature.Scheme`.
* `Papers.arxiv_2506_17504.asymCdhExperiment`: the modified asymmetric CDH experiment
  (`main.tex:520`): given `(g₁, g₁^a, g₂, g₂^a, g₂^b) ∈ G₁² × G₂³`, compute `g₂^{ab}`.
* `Papers.arxiv_2506_17504.WatersTrapdoor`, `watersFInt`, `watersFZMod`: Waters programmable
  hash trapdoor parameters and modular exponent `F(m)`.
* `Papers.arxiv_2506_17504.watersCoCdhReduction`: explicit EUF-CMA to asymmetric CDH reduction
  using the implicit signing randomness `r̃ = r - a / F(m)` (`main.tex:517-520`).

## Main results

* `Papers.arxiv_2506_17504.watersScheme_correct`: correctness of the modified asymmetric Waters
  signature scheme (`Signature.Scheme.Correct`).
* `Papers.arxiv_2506_17504.asymCdhExperiment_eq_coCdhExperiment`: exact equivalence between
  the paper's modified asymmetric CDH problem and `Cslib.Crypto.coCdhExperiment`.
* `Papers.arxiv_2506_17504.watersSim_signature_algebra` and `watersSim_extraction_algebra`:
  exact algebraic cancellation of `g₂^{ab}` during simulated signing (`r̃ = r - a / F(m)`) and
  exact extraction of `g₂^{ab}` from a valid forgery with `F(m*) = 0`.
* `Papers.arxiv_2506_17504.waters_good_prob_lower_bound`: exact Waters abort-avoidance lower
  bound `≥ 1 / (4 q_s (ℓ + 1))` for any list of at most `q_s` queries avoiding `m*`.
* `Papers.arxiv_2506_17504.waters_eufCma_to_asymCdh`: full quantitative EUF-CMA security
  reduction `Adv^{EUF-CMA}(A) ≤ 4 q_s (ℓ + 1) · Adv^{AsymCDH}(watersCoCdhReduction A)`
  (`main.tex:520`).
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Modified Asymmetric Waters Signature Scheme (`main.tex:513-521`) -/

/-- Public key `(g_S = α • g₁, h, u₀, ..., u_ℓ)` for the modified asymmetric Waters signature
scheme (`main.tex:513`). -/
@[ext] structure WatersPK (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- `g_S = α • g₁ ∈ G₁`. -/
  gS : P.G₀.Carrier d
  /-- Random base `h ∈ G₂`. -/
  h : P.G₁.Carrier d
  /-- Base Waters element `u₀ ∈ G₂`. -/
  u0 : P.G₁.Carrier d
  /-- Bit Waters elements `u_i ∈ G₂`. -/
  u : Fin ℓ → P.G₁.Carrier d

/-- Secret key `(α, h, u₀, ..., u_ℓ)` for the modified asymmetric Waters signature scheme. -/
@[ext] structure WatersSK (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- Secret signing exponent `α ∈ Z_p`. -/
  alpha : ZMod (P.G₀.order d)
  /-- Public `h ∈ G₂`. -/
  h : P.G₁.Carrier d
  /-- Public `u₀ ∈ G₂`. -/
  u0 : P.G₁.Carrier d
  /-- Public `u_i ∈ G₂`. -/
  u : Fin ℓ → P.G₁.Carrier d

/-- Signature `(δ₁, δ₂, δ₃) = (g₁^r, g₂^r, h^α H_W(m)^r) ∈ G₁ × G₂²` of the modified asymmetric
Waters signature scheme (`main.tex:513`). -/
@[ext] structure WatersSig (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- `δ₁ = r • g₁ ∈ G₁`. -/
  delta1 : P.G₀.Carrier d
  /-- `δ₂ = r • g₂ ∈ G₂`. -/
  delta2 : P.G₁.Carrier d
  /-- `δ₃ = α • h + r • H_W(m) ∈ G₂`. -/
  delta3 : P.G₁.Carrier d

/-- Canonical default signature `(0, 0, 0)` for `WatersSig`. -/
instance instInhabitedWatersSig (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Inhabited (WatersSig P d) :=
  ⟨⟨0, 0, 0⟩⟩

/-- Verification predicate for the modified asymmetric Waters signature scheme (`main.tex:436, 439,
513`): checks `e(δ₁, g₂) = e(g₁, δ₂)` and `e(g_S, h) + e(δ₁, H_W(m)) = e(g₁, δ₃)`. -/
@[expose] def watersVerify (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (pk : WatersPK P d ℓ) (m : Fin ℓ → Bool) (σ : WatersSig P d) : Bool :=
  decide (P.pair d σ.delta1 (P.G₁.generator d) = P.pair d (P.G₀.generator d) σ.delta2) &&
  decide (P.pair d pk.gS pk.h + P.pair d σ.delta1 (watersHash pk.u0 pk.u m) =
    P.pair d (P.G₀.generator d) σ.delta3)

/-- The modified asymmetric Waters signature scheme (`main.tex:513`), packaged as a
`Cslib.Crypto.Signature.Scheme`. -/
@[expose] noncomputable def watersScheme (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    Signature.Scheme (WatersPK P d ℓ) (WatersSK P d ℓ) (Fin ℓ → Bool) (WatersSig P d) where
  keyGen := do
    let alpha ← $ᵗ ZMod (P.G₀.order d)
    let beta ← $ᵗ ZMod (P.G₀.order d)
    let w0 ← $ᵗ ZMod (P.G₀.order d)
    let w ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
    let h := beta • P.G₁.generator d
    let u0 := w0 • P.G₁.generator d
    let u := fun i => w i • P.G₁.generator d
    return (⟨alpha • P.G₀.generator d, h, u0, u⟩, ⟨alpha, h, u0, u⟩)
  sign sk m := do
    let r ← $ᵗ ZMod (P.G₀.order d)
    return ⟨r • P.G₀.generator d, r • P.G₁.generator d,
      sk.alpha • sk.h + r • watersHash sk.u0 sk.u m⟩
  verify := watersVerify P d ℓ

/-- Correctness of the modified asymmetric Waters signature scheme (`Signature.Scheme.Correct`). -/
theorem watersScheme_correct (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    (watersScheme P d ℓ).Correct := by
  intro keys hkeys m σ hσ
  simp only [watersScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hσ
  obtain ⟨alpha, _, beta, _, w0, _, w, _, rfl⟩ := hkeys
  obtain ⟨r, _, rfl⟩ := hσ
  simp only [watersScheme, watersVerify, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨(pair_eq_iff_same_dlog P d _ _).mpr ⟨r, rfl, rfl⟩, ?_⟩
  simp only [map_add, map_smul, LinearMap.smul_apply]
  rw [smul_smul, smul_smul, mul_comm]

/-! ### Modified Asymmetric CDH Problem (`main.tex:520`) -/

/-- Modified asymmetric CDH experiment (`main.tex:520`): given `(a • g₁, a • g₂, b • g₂)` (with
public generators `g₁ ∈ G₁`, `g₂ ∈ G₂`), the adversary `B` wins by outputting `(a * b) • g₂`. -/
@[expose] noncomputable def asymCdhExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (B : P.G₀.Carrier d → P.G₁.Carrier d → P.G₁.Carrier d → ProbComp (P.G₁.Carrier d)) :
    Experiment := do
  let a ← $ᵗ ZMod (P.G₀.order d)
  let b ← $ᵗ ZMod (P.G₀.order d)
  let z ← B (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₁.generator d)
  return decide (z = (a * b) • P.G₁.generator d)

/-- The modified asymmetric CDH experiment of `main.tex:520` coincides identically with
`Cslib.Crypto.coCdhExperiment` with base group `G₂` and companion `G₁`. -/
theorem asymCdhExperiment_eq_coCdhExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (B : P.G₀.Carrier d → P.G₁.Carrier d → P.G₁.Carrier d → ProbComp (P.G₁.Carrier d)) :
    asymCdhExperiment P d B =
      coCdhExperiment (P.G₀.order d) (P.G₁.generator d) (P.G₀.generator d)
        (fun a2 a1 b2 => B a1 a2 b2) :=
  rfl

/-! ### Waters Programmable Hash Analysis (`main.tex:517-520`) -/

/-- Trapdoor parameters `(k, x₀, x₁, ..., x_ℓ)` for the Waters programmable hash, where
`k ∈ {0, ..., ℓ}` and `x₀, x_i ∈ {0, ..., mW - 1}`. -/
abbrev WatersTrapdoor (ℓ mW : ℕ) :=
  Fin (ℓ + 1) × Fin mW × (Fin ℓ → Fin mW)

/-- Nonnegative integer sum `x₀ + ∑_{m_i = 1} x_i` in the Waters hash. -/
@[expose] def watersSum {ℓ mW : ℕ} (x0 : Fin mW) (x : Fin ℓ → Fin mW) (m : Fin ℓ → Bool) : ℕ :=
  x0.val + ∑ i : Fin ℓ, if m i then (x i).val else 0

/-- Integer Waters function `F(m) = x₀ + ∑_{m_i = 1} x_i - mW · k`. -/
@[expose] def watersFInt {ℓ mW : ℕ} (td : WatersTrapdoor ℓ mW) (m : Fin ℓ → Bool) : ℤ :=
  (watersSum td.2.1 td.2.2 m : ℤ) - (mW : ℤ) * (td.1.val : ℤ)

/-- Modular Waters function `F(m) ∈ ZMod q`. -/
@[expose] def watersFZMod (q : ℕ) {ℓ mW : ℕ} (td : WatersTrapdoor ℓ mW) (m : Fin ℓ → Bool) :
    ZMod q :=
  (watersFInt td m : ZMod q)

private theorem watersSum_lt {ℓ mW : ℕ} (hm : 0 < mW) (x0 : Fin mW) (x : Fin ℓ → Fin mW)
    (m : Fin ℓ → Bool) :
    watersSum x0 x m < mW * (ℓ + 1) := by
  have hsum : (∑ i : Fin ℓ, if m i then (x i).val else 0) ≤ ℓ * (mW - 1) := by
    calc (∑ i : Fin ℓ, if m i then (x i).val else 0)
        ≤ ∑ _i : Fin ℓ, (mW - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact Nat.le_sub_one_of_lt (x i).isLt
          · exact Nat.zero_le _
      _ = ℓ * (mW - 1) := by simp
  have hx0 : x0.val ≤ mW - 1 := Nat.le_sub_one_of_lt x0.isLt
  have h1 : x0.val + ℓ * (mW - 1) < mW * (ℓ + 1) := by
    have hmul : (ℓ + 1) * (mW - 1) + (ℓ + 1) = (ℓ + 1) * mW := by
      calc (ℓ + 1) * (mW - 1) + (ℓ + 1) = (ℓ + 1) * (mW - 1 + 1) := by ring
        _ = (ℓ + 1) * mW := by rw [Nat.sub_add_cancel hm]
    nlinarith
  unfold watersSum
  omega

/-- No wrap-around modulo `q`: whenever `mW * (ℓ + 1) < q` and `0 < mW`, `F(m) ≡ 0 (mod q)` holds
if and only if `F(m) = 0` in `ℤ`. -/
theorem watersFZMod_eq_zero_iff {q ℓ mW : ℕ} (hm : 0 < mW) (hord : mW * (ℓ + 1) < q)
    (td : WatersTrapdoor ℓ mW) (m : Fin ℓ → Bool) :
    watersFZMod q td m = 0 ↔ watersFInt td m = 0 := by
  rw [watersFZMod, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hsum := watersSum_lt hm td.2.1 td.2.2 m
    have hk : mW * td.1.val < mW * (ℓ + 1) := Nat.mul_lt_mul_of_pos_left td.1.isLt hm
    have hlow : -(q : ℤ) < watersFInt td m := by
      unfold watersFInt
      omega
    have hhigh : watersFInt td m < (q : ℤ) := by
      unfold watersFInt
      omega
    have hc0 : c = 0 := by nlinarith
    simp [hc, hc0]
  · intro h0
    rw [h0]
    exact dvd_zero _

/-- Exact count of Waters trapdoors satisfying `F(m*) = 0`: for every `x : Fin ℓ → Fin mW`,
there is a unique `(k, x₀) : Fin (ℓ + 1) × Fin mW` solving `F((k, x₀, x), m*) = 0`, so the
number of solutions is `mW ^ ℓ`. -/
theorem card_watersFInt_eq_zero {ℓ mW : ℕ} (hm : 0 < mW) (mStar : Fin ℓ → Bool) :
    (Finset.univ.filter fun td : WatersTrapdoor ℓ mW => watersFInt td mStar = 0).card =
      mW ^ ℓ := by
  have : NeZero mW := ⟨Nat.ne_of_gt hm⟩
  have hbij : (Finset.univ.filter fun td : WatersTrapdoor ℓ mW => watersFInt td mStar = 0).card =
      (Finset.univ : Finset (Fin ℓ → Fin mW)).card := by
    refine Finset.card_bij (fun td _ => td.2.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro td₁ h₁ td₂ h₂ hxeq
      have h₁' : watersFInt td₁ mStar = 0 := (Finset.mem_filter.mp h₁).2
      have h₂' : watersFInt td₂ mStar = 0 := (Finset.mem_filter.mp h₂).2
      simp only [watersFInt, watersSum] at h₁' h₂'
      have hS : (∑ i : Fin ℓ, if mStar i then (td₁.2.2 i).val else 0) =
          (∑ i : Fin ℓ, if mStar i then (td₂.2.2 i).val else 0) := by rw [hxeq]
      have hk_eq : td₁.1.val = td₂.1.val := by
        have h1 : (td₁.2.1.val : ℤ) +
            (∑ i : Fin ℓ, if mStar i then (td₁.2.2 i).val else 0 : ℕ) =
            (mW : ℤ) * (td₁.1.val : ℤ) := by omega
        have h2 : (td₂.2.1.val : ℤ) +
            (∑ i : Fin ℓ, if mStar i then (td₁.2.2 i).val else 0 : ℕ) =
            (mW : ℤ) * (td₂.1.val : ℤ) := by rw [hS]; omega
        have hlt1 : (td₁.2.1.val : ℤ) < mW := by exact_mod_cast td₁.2.1.isLt
        have hlt2 : (td₂.2.1.val : ℤ) < mW := by exact_mod_cast td₂.2.1.isLt
        have hdiff : (td₁.2.1.val : ℤ) - (td₂.2.1.val : ℤ) =
            (mW : ℤ) * ((td₁.1.val : ℤ) - (td₂.1.val : ℤ)) := by linarith
        have hkz : (td₁.1.val : ℤ) - (td₂.1.val : ℤ) = 0 := by nlinarith
        omega
      have hx0_eq : td₁.2.1.val = td₂.2.1.val := by
        rw [hk_eq, hS] at h₁'
        omega
      exact Prod.ext (Fin.ext hk_eq) (Prod.ext (Fin.ext hx0_eq) hxeq)
    · intro x _
      set S := ∑ i : Fin ℓ, if mStar i then (x i).val else 0
      let x0Val := (mW - S % mW) % mW
      have hx0Lt : x0Val < mW := Nat.mod_lt _ hm
      let x0 : Fin mW := ⟨x0Val, hx0Lt⟩
      have hdvd : mW ∣ x0Val + S := by
        have hmod : S % mW < mW := Nat.mod_lt _ hm
        have h1 : (x0Val + S) % mW = 0 := by
          by_cases h0 : S % mW = 0
          · simp [x0Val, h0]
          · have hsub : mW - S % mW < mW := by omega
            have hx0eq : x0Val = mW - S % mW := Nat.mod_eq_of_lt hsub
            rw [hx0eq, Nat.add_mod, Nat.mod_eq_of_lt hsub]
            have : mW - S % mW + S % mW = mW := by omega
            rw [this, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero h1
      have htotLt : x0Val + S < mW * (ℓ + 1) := watersSum_lt hm x0 x mStar
      let kVal := (x0Val + S) / mW
      have hkLt : kVal < ℓ + 1 := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact htotLt)
      let k : Fin (ℓ + 1) := ⟨kVal, hkLt⟩
      refine ⟨(k, x0, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hmul : mW * kVal = x0Val + S := Nat.mul_div_cancel' hdvd
      change ((x0Val + S : ℕ) : ℤ) - (mW : ℤ) * (kVal : ℤ) = 0
      omega
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp

/-- Pairwise collision upper bound: for any distinct `m ≠ mStar`, at most `mW ^ (ℓ - 1)` Waters
trapdoors satisfy both `F(mStar) = 0` and `F(m) = 0` (so `mW * card ≤ mW ^ ℓ`). -/
theorem mul_card_watersFInt_both_zero_le {ℓ mW : ℕ}
    {mStar m : Fin ℓ → Bool} (hne : m ≠ mStar) :
    mW * (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
      watersFInt td mStar = 0 ∧ watersFInt td m = 0).card ≤ mW ^ ℓ := by
  have hex : ∃ i0 : Fin ℓ, m i0 ≠ mStar i0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have hℓ : 1 ≤ ℓ := Fin.pos i0
  let drop : WatersTrapdoor ℓ mW → ({i : Fin ℓ // i ≠ i0} → Fin mW) :=
    fun td j => td.2.2 j.1
  have hinj : Set.InjOn drop
      (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
        watersFInt td mStar = 0 ∧ watersFInt td m = 0) := by
    intro td₁ h₁ td₂ h₂ hEq
    have h₁' : watersFInt td₁ mStar = 0 ∧ watersFInt td₁ m = 0 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have h₂' : watersFInt td₂ mStar = 0 ∧ watersFInt td₂ m = 0 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    simp only [watersFInt, watersSum] at h₁' h₂'
    have hrest : ∀ i : Fin ℓ, i ≠ i0 → td₁.2.2 i = td₂.2.2 i :=
      fun i hi => congrFun hEq ⟨i, hi⟩
    have hsum_split : ∀ (td : WatersTrapdoor ℓ mW) (msg : Fin ℓ → Bool),
        (∑ i : Fin ℓ, if msg i then (td.2.2 i).val else 0) =
          (if msg i0 then (td.2.2 i0).val else 0) +
          ∑ i ∈ Finset.univ.erase i0, if msg i then (td.2.2 i).val else 0 := fun td msg => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest_sum : ∀ msg : Fin ℓ → Bool,
        (∑ i ∈ Finset.univ.erase i0, if msg i then (td₁.2.2 i).val else 0) =
        (∑ i ∈ Finset.univ.erase i0, if msg i then (td₂.2.2 i).val else 0) := fun msg => by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hrest i (Finset.ne_of_mem_erase hi)]
    have huniq : ∀ (a b : Fin mW) (k₁ k₂ : Fin (ℓ + 1)) (C : ℕ),
        a.val + C = mW * k₁.val → b.val + C = mW * k₂.val → a = b ∧ k₁ = k₂ := by
      intro a b k₁ k₂ C hA hB
      have hltA : (a.val : ℤ) < mW := by exact_mod_cast a.isLt
      have hltB : (b.val : ℤ) < mW := by exact_mod_cast b.isLt
      have hdiff : (a.val : ℤ) - (b.val : ℤ) =
          (mW : ℤ) * ((k₁.val : ℤ) - (k₂.val : ℤ)) := by
        have hAz : (a.val : ℤ) + (C : ℤ) = (mW : ℤ) * (k₁.val : ℤ) := by exact_mod_cast hA
        have hBz : (b.val : ℤ) + (C : ℤ) = (mW : ℤ) * (k₂.val : ℤ) := by exact_mod_cast hB
        linarith
      have hkz : (k₁.val : ℤ) - (k₂.val : ℤ) = 0 := by nlinarith
      have hk : k₁.val = k₂.val := by omega
      have ha : a.val = b.val := by
        rw [hk] at hA
        omega
      exact ⟨Fin.ext ha, Fin.ext hk⟩
    have hstep : td₁.2.1 = td₂.2.1 ∧ td₁.1 = td₂.1 ∧ td₁.2.2 i0 = td₂.2.2 i0 := by
      cases hms : mStar i0 <;> cases hmm : m i0
      · exact absurd (hmm.trans hms.symm) hi0
      · have hs1 := h₁'.1; have hs2 := h₂'.1
        rw [hsum_split td₁ mStar, hms] at hs1
        rw [hsum_split td₂ mStar, hms, ← hrest_sum mStar] at hs2
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hs1 hs2
        have ⟨hx0, hk⟩ := huniq td₁.2.1 td₂.2.1 td₁.1 td₂.1
          (∑ i ∈ Finset.univ.erase i0, if mStar i then (td₁.2.2 i).val else 0)
          (by omega) (by omega)
        have hm1 := h₁'.2; have hm2 := h₂'.2
        rw [hsum_split td₁ m, hmm] at hm1
        rw [hsum_split td₂ m, hmm, ← hrest_sum m, ← hx0, ← hk] at hm2
        simp only [↓reduceIte] at hm1 hm2
        exact ⟨hx0, hk, Fin.ext (by omega)⟩
      · have hm1 := h₁'.2; have hm2 := h₂'.2
        rw [hsum_split td₁ m, hmm] at hm1
        rw [hsum_split td₂ m, hmm, ← hrest_sum m] at hm2
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hm1 hm2
        have ⟨hx0, hk⟩ := huniq td₁.2.1 td₂.2.1 td₁.1 td₂.1
          (∑ i ∈ Finset.univ.erase i0, if m i then (td₁.2.2 i).val else 0)
          (by omega) (by omega)
        have hs1 := h₁'.1; have hs2 := h₂'.1
        rw [hsum_split td₁ mStar, hms] at hs1
        rw [hsum_split td₂ mStar, hms, ← hrest_sum mStar, ← hx0, ← hk] at hs2
        simp only [↓reduceIte] at hs1 hs2
        exact ⟨hx0, hk, Fin.ext (by omega)⟩
      · exact absurd (hmm.trans hms.symm) hi0
    rcases hstep with ⟨hx0, hk, hxi0⟩
    refine Prod.ext hk (Prod.ext hx0 ?_)
    funext i
    by_cases hi : i = i0
    · exact hi ▸ hxi0
    · exact hrest i hi
  have hle : (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
      watersFInt td mStar = 0 ∧ watersFInt td m = 0).card ≤
      Fintype.card ({i : Fin ℓ // i ≠ i0} → Fin mW) := by
    have hcard := Finset.card_le_card_of_injOn drop (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ] using hcard
  have hcard_rest : Fintype.card ({i : Fin ℓ // i ≠ i0} → Fin mW) = mW ^ (ℓ - 1) := by
    rw [Fintype.card_pi]
    simp only [Finset.prod_const, Fintype.card_fin]
    have hc : (Finset.univ : Finset {i : Fin ℓ // i ≠ i0}).card = ℓ - 1 := by
      have h1 : Fintype.card {i : Fin ℓ // i ≠ i0} = ℓ - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simpa only [Finset.card_univ] using h1
    rw [hc]
  rw [hcard_rest] at hle
  calc mW * (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
        watersFInt td mStar = 0 ∧ watersFInt td m = 0).card
      ≤ mW * mW ^ (ℓ - 1) := Nat.mul_le_mul_left mW hle
    _ = mW ^ ℓ := by
      conv_rhs => rw [← Nat.sub_add_cancel hℓ]
      rw [pow_succ']

/-- Good-event cardinality lower bound for `mW = 2 * q_s`: for any list `Q` of at most `q_s`
messages not containing `mStar`, at least `Fintype.card / (4 * q_s * (ℓ + 1))` trapdoors satisfy
`F(mStar) = 0` and `∀ m ∈ Q, F(m) ≠ 0`. -/
theorem card_watersGood_lower_bound {ℓ q_s : ℕ} (hq : 1 ≤ q_s)
    (Q : List (Fin ℓ → Bool)) (hlen : Q.length ≤ q_s)
    (mStar : Fin ℓ → Bool) (hfresh : mStar ∉ Q) :
    Fintype.card (WatersTrapdoor ℓ (2 * q_s)) ≤
      (4 * q_s * (ℓ + 1)) *
        (Finset.univ.filter fun td : WatersTrapdoor ℓ (2 * q_s) =>
          watersFInt td mStar = 0 ∧ ∀ m ∈ Q, watersFInt td m ≠ 0).card := by
  set mW := 2 * q_s
  have hm : 0 < mW := by omega
  set Sstar := Finset.univ.filter fun td : WatersTrapdoor ℓ mW => watersFInt td mStar = 0
  set Sgood := Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
    watersFInt td mStar = 0 ∧ ∀ m ∈ Q, watersFInt td m ≠ 0
  set Sbad := Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
    watersFInt td mStar = 0 ∧ ∃ m ∈ Q, watersFInt td m = 0
  have hpart : Sstar.card = Sgood.card + Sbad.card := by
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_filter]
      rintro td _ ⟨_, hall⟩ ⟨_, m, hmQ, hm0⟩
      exact hall m hmQ hm0
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext td
    simp only [Sstar, Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hex : ∃ m ∈ Q, watersFInt td m = 0
    · simp [hex]
    · have hall : ∀ m ∈ Q, watersFInt td m ≠ 0 := fun m hmQ h0 => hex ⟨m, hmQ, h0⟩
      simp only [hex, and_false, or_false]
      exact ⟨fun h => ⟨h, hall⟩, fun h => h.1⟩
  have hbad_le : mW * Sbad.card ≤ Q.length * mW ^ ℓ := by
    have hsub : Sbad ⊆ Q.toFinset.biUnion (fun m =>
        Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
          watersFInt td mStar = 0 ∧ watersFInt td m = 0) := by
      intro td htd
      simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at htd
      rcases htd with ⟨h0, m, hmQ, hm0⟩
      exact Finset.mem_biUnion.mpr ⟨m, List.mem_toFinset.mpr hmQ, by simp [h0, hm0]⟩
    calc mW * Sbad.card
        ≤ mW * (Q.toFinset.biUnion fun m =>
            Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
              watersFInt td mStar = 0 ∧ watersFInt td m = 0).card :=
          Nat.mul_le_mul_left mW (Finset.card_le_card hsub)
      _ ≤ mW * ∑ m ∈ Q.toFinset, (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
            watersFInt td mStar = 0 ∧ watersFInt td m = 0).card :=
          Nat.mul_le_mul_left mW Finset.card_biUnion_le
      _ = ∑ m ∈ Q.toFinset, mW * (Finset.univ.filter fun td : WatersTrapdoor ℓ mW =>
            watersFInt td mStar = 0 ∧ watersFInt td m = 0).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _m ∈ Q.toFinset, mW ^ ℓ := by
          refine Finset.sum_le_sum fun m hmQ => ?_
          have hne : m ≠ mStar := fun heq => hfresh (heq ▸ List.mem_toFinset.mp hmQ)
          exact mul_card_watersFInt_both_zero_le hne
      _ = Q.toFinset.card * mW ^ ℓ := by simp
      _ ≤ Q.length * mW ^ ℓ := Nat.mul_le_mul_right _ (List.toFinset_card_le Q)
  have hstar : Sstar.card = mW ^ ℓ := card_watersFInt_eq_zero hm mStar
  have hgood_mul : q_s * mW ^ ℓ ≤ mW * Sgood.card := by
    have h1 : Q.length * mW ^ ℓ ≤ q_s * mW ^ ℓ := Nat.mul_le_mul_right _ hlen
    have h2 : mW * Sstar.card = mW * Sgood.card + mW * Sbad.card := by
      rw [hpart, mul_add]
    rw [hstar] at h2
    have hmW : mW = 2 * q_s := rfl
    nlinarith
  have hcard_total : Fintype.card (WatersTrapdoor ℓ mW) = (ℓ + 1) * mW * mW ^ ℓ := by
    simp only [WatersTrapdoor, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ]
    ring
  rw [hcard_total]
  have hstep1 : (ℓ + 1) * mW * mW ^ ℓ = 2 * (ℓ + 1) * (q_s * mW ^ ℓ) := by
    change (ℓ + 1) * (2 * q_s) * mW ^ ℓ = _
    ring
  have hstep2 : 2 * (ℓ + 1) * (mW * Sgood.card) = 4 * q_s * (ℓ + 1) * Sgood.card := by
    change 2 * (ℓ + 1) * (2 * q_s * Sgood.card) = _
    ring
  rw [hstep1, ← hstep2]
  exact Nat.mul_le_mul_left (2 * (ℓ + 1)) hgood_mul

/-- Uniform probability lower bound for the Waters good event in `ℝ≥0∞`:
`(4 * q_s * (ℓ + 1))⁻¹ ≤ Pr_{td}[F(mStar) = 0 ∧ ∀ m ∈ Q, F(m) ≠ 0]`. -/
theorem waters_good_prob_lower_bound {ℓ q_s : ℕ} [NeZero (2 * q_s)] (hq : 1 ≤ q_s)
    (Q : List (Fin ℓ → Bool)) (hlen : Q.length ≤ q_s)
    (mStar : Fin ℓ → Bool) (hfresh : mStar ∉ Q) :
    ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤
      ∑' td : WatersTrapdoor ℓ (2 * q_s),
        (PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s)) td) *
          (if watersFInt td mStar = 0 ∧ ∀ m ∈ Q, watersFInt td m ≠ 0 then 1 else 0) := by
  set N := Fintype.card (WatersTrapdoor ℓ (2 * q_s))
  set Sgood := Finset.univ.filter fun td : WatersTrapdoor ℓ (2 * q_s) =>
    watersFInt td mStar = 0 ∧ ∀ m ∈ Q, watersFInt td m ≠ 0
  have hNpos : 0 < N := Fintype.card_pos
  have hsum : (∑' td : WatersTrapdoor ℓ (2 * q_s),
        (PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s)) td) *
          (if watersFInt td mStar = 0 ∧ ∀ m ∈ Q, watersFInt td m ≠ 0 then 1 else 0)) =
      (Sgood.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp [Sgood, N, mul_comm]
  rw [hsum]
  have hcard := card_watersGood_lower_bound hq Q hlen mStar hfresh
  have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hK_ne : ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hK_top : ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast : (N : ℝ≥0∞) ≤ ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞) * (Sgood.card : ℝ≥0∞) := by
    exact_mod_cast hcard
  calc ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹
      = ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hN_ne hN_top, mul_one]
    _ ≤ ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ *
          ((((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0∞) * (Sgood.card : ℝ≥0∞)) * (N : ℝ≥0∞)⁻¹) := by
          gcongr
    _ = (Sgood.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hK_ne hK_top, one_mul]

/-! ### Waters Simulator, Algebraic Cancellation & Extraction (`main.tex:517-520`) -/

/-- Simulated Waters public key built from CDH challenge `(g₁^a, g₂^b)` and trapdoor
`(td, y₀, y)` (`main.tex:517-520`). -/
@[expose] def watersSimPK (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (g1a : P.G₀.Carrier d) (g2b : P.G₁.Carrier d)
    (td : WatersTrapdoor ℓ mW) (y0 : ZMod (P.G₀.order d))
    (y : Fin ℓ → ZMod (P.G₀.order d)) : WatersPK P d ℓ where
  gS := g1a
  h := g2b
  u0 := ((td.2.1.val : ZMod (P.G₀.order d)) -
          (mW : ZMod (P.G₀.order d)) * (td.1.val : ZMod (P.G₀.order d))) • g2b +
        y0 • P.G₁.generator d
  u i := ((td.2.2 i).val : ZMod (P.G₀.order d)) • g2b + y i • P.G₁.generator d

/-- Fundamental Waters hash identity for the simulated public key:
`H_W(m) = F(m) • g₂^b + J(m) • g₂`. -/
theorem watersHash_watersSimPK (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (g1a : P.G₀.Carrier d) (g2b : P.G₁.Carrier d)
    (td : WatersTrapdoor ℓ mW) (y0 : ZMod (P.G₀.order d))
    (y : Fin ℓ → ZMod (P.G₀.order d)) (m : Fin ℓ → Bool) :
    let pk := watersSimPK P d ℓ mW g1a g2b td y0 y
    watersHash pk.u0 pk.u m =
      watersFZMod (P.G₀.order d) td m • g2b + watersExp y0 y m • P.G₁.generator d := by
  dsimp only [watersSimPK, watersFZMod, watersFInt, watersSum]
  rw [watersHash_add, watersHash_of_smul, watersHash_of_smul, watersExp_sub_const,
    watersExp_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast]

/-- Deterministic simulated Waters signature for `F(m) ≠ 0` using implicit randomness
`r̃ = r - a / F(m)` (`main.tex:517-520`). -/
@[expose] def watersSimSignDet (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (g1a : P.G₀.Carrier d) (g2a g2b : P.G₁.Carrier d)
    (td : WatersTrapdoor ℓ mW) (y0 : ZMod (P.G₀.order d))
    (y : Fin ℓ → ZMod (P.G₀.order d)) (m : Fin ℓ → Bool) (r : ZMod (P.G₀.order d)) :
    WatersSig P d :=
  let pk := watersSimPK P d ℓ mW g1a g2b td y0 y
  let f := watersFZMod (P.G₀.order d) td m
  let j := watersExp y0 y m
  ⟨r • P.G₀.generator d - f⁻¹ • g1a,
   r • P.G₁.generator d - f⁻¹ • g2a,
   -(j * f⁻¹) • g2a + r • watersHash pk.u0 pk.u m⟩

/-- **Exact algebraic cancellation of `g₂^{ab}` during Waters signing simulation**
(`main.tex:517-520`): when `F(m) ≠ 0` in `ZMod q`, setting `r̃ = r - a / F(m)` makes
`watersSimSignDet` identically equal to an honest signature `(r̃ • g₁, r̃ • g₂, a • (b • g₂) +
r̃ • H_W(m))`. -/
theorem watersSim_signature_algebra (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (a b : ZMod (P.G₀.order d)) (td : WatersTrapdoor ℓ mW)
    (y0 : ZMod (P.G₀.order d)) (y : Fin ℓ → ZMod (P.G₀.order d))
    (m : Fin ℓ → Bool) (hf : watersFZMod (P.G₀.order d) td m ≠ 0)
    (r : ZMod (P.G₀.order d)) :
    let pk := watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y
    let rTilde := r - a * (watersFZMod (P.G₀.order d) td m)⁻¹
    watersSimSignDet P d ℓ mW (a • P.G₀.generator d) (a • P.G₁.generator d)
        (b • P.G₁.generator d) td y0 y m r =
      ⟨rTilde • P.G₀.generator d, rTilde • P.G₁.generator d,
        a • pk.h + rTilde • watersHash pk.u0 pk.u m⟩ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set f := watersFZMod (P.G₀.order d) td m
  set j := watersExp y0 y m
  set pk := watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y
  ext
  · dsimp only [watersSimSignDet]
    rw [sub_smul, smul_smul, mul_comm a f⁻¹]
  · dsimp only [watersSimSignDet]
    rw [sub_smul, smul_smul, mul_comm a f⁻¹]
  · dsimp only [watersSimSignDet]
    have hH : watersHash pk.u0 pk.u m = f • (b • P.G₁.generator d) + j • P.G₁.generator d :=
      watersHash_watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y m
    have hcancel : a • (b • P.G₁.generator d) -
        (a * f⁻¹) • (f • (b • P.G₁.generator d) + j • P.G₁.generator d) =
        -(j * f⁻¹) • (a • P.G₁.generator d) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : a * f⁻¹ * f = a := by rw [mul_assoc, inv_mul_cancel₀ hf, mul_one]
      have h2 : a * f⁻¹ * j = j * f⁻¹ * a := by ring
      rw [h1, h2, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, smul_smul]
    calc -(j * f⁻¹) • (a • P.G₁.generator d) + r • watersHash pk.u0 pk.u m
        = (a • (b • P.G₁.generator d) -
            (a * f⁻¹) • (f • (b • P.G₁.generator d) + j • P.G₁.generator d)) +
          r • watersHash pk.u0 pk.u m := by rw [hcancel]
      _ = a • pk.h + (r - a * f⁻¹) • watersHash pk.u0 pk.u m := by
          rw [← hH, sub_smul]
          change a • pk.h - (a * f⁻¹) • watersHash pk.u0 pk.u m + r • watersHash pk.u0 pk.u m = _
          abel

/-- **Exact extraction of `g₂^{ab}` from a valid Waters forgery with `F(m*) = 0`**
(`main.tex:517-520`): if `watersVerify pk mStar σ = true` and `F(mStar) = 0`, then
`σ.delta3 - J(mStar) • σ.delta2 = (a * b) • g₂`. -/
theorem watersSim_extraction_algebra (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (a b : ZMod (P.G₀.order d)) (td : WatersTrapdoor ℓ mW)
    (y0 : ZMod (P.G₀.order d)) (y : Fin ℓ → ZMod (P.G₀.order d))
    (mStar : Fin ℓ → Bool) (hf : watersFZMod (P.G₀.order d) td mStar = 0)
    (σ : WatersSig P d)
    (hver : watersVerify P d ℓ
      (watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y) mStar σ = true) :
    σ.delta3 - watersExp y0 y mStar • σ.delta2 = (a * b) • P.G₁.generator d := by
  simp only [watersVerify, Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨hlog, hpair⟩
  obtain ⟨rStar, hr1, hr2⟩ := (pair_eq_iff_same_dlog P d σ.delta1 σ.delta2).mp hlog
  have hH : watersHash
      (watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y).u0
      (watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y).u mStar =
      watersExp y0 y mStar • P.G₁.generator d := by
    rw [watersHash_watersSimPK, hf, zero_smul, zero_add]
  have hδ3 : P.pair d (P.G₀.generator d) σ.delta3 =
      P.pair d (P.G₀.generator d)
        ((a * b) • P.G₁.generator d + watersExp y0 y mStar • σ.delta2) := by
    rw [← hpair, hH, hr1, hr2]
    dsimp only [watersSimPK]
    rw [map_add, P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator,
      smul_smul]
    have h1 : P.pair d (P.G₀.generator d) ((a * b) • P.G₁.generator d) =
        (a * b) • P.GT.generator d := by
      simpa only [one_smul, one_mul] using
        P.pair_smul_generator_smul_generator (d := d) 1 (a * b)
    have h2 : P.pair d (P.G₀.generator d)
        ((watersExp y0 y mStar * rStar) • P.G₁.generator d) =
        (watersExp y0 y mStar * rStar) • P.GT.generator d := by
      simpa only [one_smul, one_mul] using
        P.pair_smul_generator_smul_generator (d := d) 1 (watersExp y0 y mStar * rStar)
    rw [h1, h2, mul_comm (watersExp y0 y mStar) rStar]
  have hδ3_eq : σ.delta3 = (a * b) • P.G₁.generator d + watersExp y0 y mStar • σ.delta2 :=
    pair_left_generator_injective P d hδ3
  rw [hδ3_eq, add_sub_cancel_right]

/-- Probabilistic simulated signing oracle for `watersCoCdhReduction`. -/
@[expose] noncomputable def watersSimSignOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (g1a : P.G₀.Carrier d) (g2a g2b : P.G₁.Carrier d)
    (td : WatersTrapdoor ℓ mW) (y0 : ZMod (P.G₀.order d))
    (y : Fin ℓ → ZMod (P.G₀.order d)) (m : Fin ℓ → Bool) : ProbComp (WatersSig P d) :=
  if watersFZMod (P.G₀.order d) td m = 0 then
    pure default
  else do
    let r ← $ᵗ ZMod (P.G₀.order d)
    return watersSimSignDet P d ℓ mW g1a g2a g2b td y0 y m r

/-- Explicit EUF-CMA to modified asymmetric CDH reduction (`main.tex:517-520`): given
`(g₁^a, g₂^a, g₂^b)`, simulates the modified Waters signature scheme for any forger `A` with
query budget `q_s` (`mW = 2 * q_s`) and extracts `g₂^{ab}` from a forgery. -/
@[expose] noncomputable def watersCoCdhReduction (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ q_s : ℕ) [NeZero (2 * q_s)]
    (A : Signature.Forger (WatersPK P d ℓ) (Fin ℓ → Bool) (WatersSig P d))
    (g1a : P.G₀.Carrier d) (g2a g2b : P.G₁.Carrier d) : ProbComp (P.G₁.Carrier d) := do
  let td ← $ᵗ WatersTrapdoor ℓ (2 * q_s)
  let y0 ← $ᵗ ZMod (P.G₀.order d)
  let y ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
  let pk := watersSimPK P d ℓ (2 * q_s) g1a g2b td y0 y
  let ((mStar, sigStar), _) ←
    (A pk).runLog (watersSimSignOracle P d ℓ (2 * q_s) g1a g2a g2b td y0 y)
  return sigStar.delta3 - watersExp y0 y mStar • sigStar.delta2

/-! ### Oracle Coupling Lemma for Identical Non-Aborting Oracles -/

private theorem mem_log_of_eval_runState_ne_zero {Q R α : Type}
    (O : Q → ProbComp R) (prog : ProbOracleComp (fun _ : Q => R) α) :
    ∀ (s : List (Q × R)) (a : α) (log : List (Q × R)),
      ProbComp.eval ((prog.runState fun q l => (fun r => (r, l ++ [(q, r)])) <$> O q).run s)
        (a, log) ≠ 0 →
      ∀ p ∈ s, p ∈ log := by
  induction prog using OracleComp.induction with
  | pure b =>
    intro s a log hne p hp
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      Prod.mk.injEq] at hne
    exact hne.2 ▸ hp
  | query_bind q cont ih =>
    intro s a log hne p hp
    cases q with
    | inl n =>
      change ProbComp.eval (((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O q).run s) (a, log) ≠ 0 at hne
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
        ProbComp.eval_bind] at hne
      have hlift : ProbComp.eval
          ((StateT.lift (m := ProbComp) (σ := List (Q × R)) (ProbComp.unifFin n)).run s) =
          (ProbComp.eval (ProbComp.unifFin n)).bind fun x => PMF.pure (x, s) := by
        change ProbComp.eval (ProbComp.unifFin n >>= fun x => pure (x, s)) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      rw [hlift, PMF.bind_bind] at hne
      simp only [PMF.pure_bind, PMF.bind_apply, ne_eq, tsum_eq_zero_iff, not_forall,
        mul_eq_zero, not_or] at hne
      obtain ⟨x, _, hx⟩ := hne
      exact ih x s a log hx p hp
    | inr m =>
      change ProbComp.eval (((ProbOracleComp.query m >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O q).run s) (a, log) ≠ 0 at hne
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
        ProbComp.eval_bind] at hne
      have hstep : ProbComp.eval
          (StateT.run (fun l => (fun r => (r, l ++ [(m, r)])) <$> O m) s) =
          (ProbComp.eval (O m)).map (fun r => (r, s ++ [(m, r)])) := by
        change ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> O m) = _
        exact ProbComp.eval_map _ _
      rw [hstep, PMF.bind_map] at hne
      simp only [PMF.bind_apply, ne_eq, tsum_eq_zero_iff, not_forall, mul_eq_zero, not_or] at hne
      obtain ⟨r, _, hr⟩ := hne
      exact ih r (s ++ [(m, r)]) a log hr p (List.mem_append_left _ hp)

private theorem eval_runState_log_apply_eq_of_ok {Q R α : Type}
    (ok : Q → Prop) (O₁ O₂ : Q → ProbComp R)
    (hagree : ∀ q, ok q → ProbComp.eval (O₁ q) = ProbComp.eval (O₂ q))
    (prog : ProbOracleComp (fun _ : Q => R) α) :
    ∀ (s : List (Q × R)) (a : α) (log : List (Q × R)),
      (∀ p ∈ log, ok p.1) →
      ProbComp.eval ((prog.runState fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₁ q).run s)
        (a, log) =
      ProbComp.eval ((prog.runState fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₂ q).run s)
        (a, log) := by
  induction prog using OracleComp.induction with
  | pure b =>
    intro s a log _
    rfl
  | query_bind q cont ih =>
    intro s a log hlog
    cases q with
    | inl n =>
      change ProbComp.eval (((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₁ q).run s) (a, log) =
        ProbComp.eval (((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₂ q).run s) (a, log)
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
        ProbComp.eval_bind]
      have hlift : ProbComp.eval
          ((StateT.lift (m := ProbComp) (σ := List (Q × R)) (ProbComp.unifFin n)).run s) =
          (ProbComp.eval (ProbComp.unifFin n)).bind fun x => PMF.pure (x, s) := by
        change ProbComp.eval (ProbComp.unifFin n >>= fun x => pure (x, s)) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      rw [hlift, PMF.bind_bind, PMF.bind_bind]
      simp only [PMF.pure_bind, PMF.bind_apply]
      congr 1; funext x
      rw [ih x s a log hlog]
    | inr m =>
      change ProbComp.eval (((ProbOracleComp.query m >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₁ q).run s) (a, log) =
        ProbComp.eval (((ProbOracleComp.query m >>= cont).runState
        fun q l => (fun r => (r, l ++ [(q, r)])) <$> O₂ q).run s) (a, log)
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
        ProbComp.eval_bind]
      have hstep₁ : ProbComp.eval
          (StateT.run (fun l => (fun r => (r, l ++ [(m, r)])) <$> O₁ m) s) =
          (ProbComp.eval (O₁ m)).map (fun r => (r, s ++ [(m, r)])) := by
        change ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> O₁ m) = _
        exact ProbComp.eval_map _ _
      have hstep₂ : ProbComp.eval
          (StateT.run (fun l => (fun r => (r, l ++ [(m, r)])) <$> O₂ m) s) =
          (ProbComp.eval (O₂ m)).map (fun r => (r, s ++ [(m, r)])) := by
        change ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> O₂ m) = _
        exact ProbComp.eval_map _ _
      rw [hstep₁, hstep₂, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      by_cases hm : ok m
      · rw [hagree m hm]
        congr 1; funext r
        dsimp only [Function.comp_apply]
        rw [ih r (s ++ [(m, r)]) a log hlog]
      · have hzero₁ : ∀ r : R, ProbComp.eval
            ((ProbOracleComp.runState (cont r)
              fun q l => (fun r' => (r', l ++ [(q, r')])) <$> O₁ q).run (s ++ [(m, r)]))
            (a, log) = 0 := by
          intro r
          by_contra hne
          have hmem := mem_log_of_eval_runState_ne_zero O₁ (cont r) (s ++ [(m, r)]) a log hne
            (m, r) (by simp)
          exact hm (hlog (m, r) hmem)
        have hzero₂ : ∀ r : R, ProbComp.eval
            ((ProbOracleComp.runState (cont r)
              fun q l => (fun r' => (r', l ++ [(q, r')])) <$> O₂ q).run (s ++ [(m, r)]))
            (a, log) = 0 := by
          intro r
          by_contra hne
          have hmem := mem_log_of_eval_runState_ne_zero O₂ (cont r) (s ++ [(m, r)]) a log hne
            (m, r) (by simp)
          exact hm (hlog (m, r) hmem)
        simp only [Function.comp_apply, hzero₁, hzero₂, mul_zero, tsum_zero]

private theorem eval_watersSimSignOracle_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ mW : ℕ)
    (a b : ZMod (P.G₀.order d)) (td : WatersTrapdoor ℓ mW)
    (y0 : ZMod (P.G₀.order d)) (y : Fin ℓ → ZMod (P.G₀.order d))
    (m : Fin ℓ → Bool) (hf : watersFZMod (P.G₀.order d) td m ≠ 0) :
    let pk := watersSimPK P d ℓ mW (a • P.G₀.generator d) (b • P.G₁.generator d) td y0 y
    let sk : WatersSK P d ℓ := ⟨a, pk.h, pk.u0, pk.u⟩
    ProbComp.eval (watersSimSignOracle P d ℓ mW (a • P.G₀.generator d) (a • P.G₁.generator d)
        (b • P.G₁.generator d) td y0 y m) =
      ProbComp.eval ((watersScheme P d ℓ).sign sk m) := by
  simp only [watersSimSignOracle, watersScheme, hf, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have hbij : Function.Bijective
      (fun r : ZMod (P.G₀.order d) => r - a * (watersFZMod (P.G₀.order d) td m)⁻¹) :=
    (Equiv.subRight (a * (watersFZMod (P.G₀.order d) td m)⁻¹)).bijective
  refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective hbij fun r => ?_
  rw [watersSim_signature_algebra P d ℓ mW a b td y0 y m hf r]

private theorem mul_bind_apply_le {α β : Type} (c : ℝ≥0∞) (μ : PMF α) (f g : α → PMF β) (b : β)
    (h : ∀ a, c * f a b ≤ g a b) : c * μ.bind f b ≤ μ.bind g b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  exact mul_le_mul_right (h a) _

/-! ### Main Quantitative EUF-CMA Security Reduction (`main.tex:513-521`) -/

/-- **EUF-CMA security of the modified asymmetric Waters signature scheme under modified
asymmetric CDH** (`main.tex:520`): for any forger `A` making at most `q_s ≥ 1` signing queries
with `2 * q_s * (ℓ + 1) < P.G₀.order d`, `A`'s existential forgery probability is bounded by
`4 * q_s * (ℓ + 1)` times the asymmetric CDH advantage of `watersCoCdhReduction`. -/
theorem waters_eufCma_to_asymCdh (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ q_s : ℕ)
    [NeZero (2 * q_s)] (hq : 1 ≤ q_s) (hord : 2 * q_s * (ℓ + 1) < P.G₀.order d)
    (A : Signature.Forger (WatersPK P d ℓ) (Fin ℓ → Bool) (WatersSig P d))
    (hbound : ∀ pk, (A pk).IsQueryBounded q_s) :
    ((watersScheme P d ℓ).eufCmaExperiment A).succProbability ≤
      ((4 * q_s * (ℓ + 1) : ℕ) : ℝ≥0) *
        (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)).succProbability := by
  have hm : 0 < 2 * q_s := by omega
  set q := P.G₀.order d
  set K : ℕ := 4 * q_s * (ℓ + 1)
  have hK_ne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hK_top : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  -- Work directly at the `ℝ≥0∞` mass-of-`true` level and prove `K⁻¹ * real_true ≤ cdh_true`.
  suffices hmass :
      (K : ℝ≥0∞)⁻¹ * ProbComp.eval ((watersScheme P d ℓ).eufCmaExperiment A) true ≤
        ProbComp.eval (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)) true by
    have hmul : ProbComp.eval ((watersScheme P d ℓ).eufCmaExperiment A) true ≤
        (K : ℝ≥0∞) *
          ProbComp.eval (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)) true := by
      have h1 := mul_le_mul_right hmass (K : ℝ≥0∞)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul] at h1
    have hneTop : (K : ℝ≥0∞) *
        ProbComp.eval (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)) true ≠ ⊤ :=
      ENNReal.mul_ne_top hK_top (PMF.apply_ne_top _ true)
    have hnn := ENNReal.toNNReal_mono hneTop hmul
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] at hnn
    exact hnn
  -- Step 1: Express `cdh_true` with `(y0, y)` reparametrized to `(w0, w)` for fixed `(a, b, td)`.
  let pkOf (a b w0 : ZMod q) (w : Fin ℓ → ZMod q) : WatersPK P d ℓ :=
    ⟨a • P.G₀.generator d, b • P.G₁.generator d, w0 • P.G₁.generator d,
      fun i => w i • P.G₁.generator d⟩
  let skOf (a b w0 : ZMod q) (w : Fin ℓ → ZMod q) : WatersSK P d ℓ :=
    ⟨a, b • P.G₁.generator d, w0 • P.G₁.generator d, fun i => w i • P.G₁.generator d⟩
  let y0Of (b : ZMod q) (td : WatersTrapdoor ℓ (2 * q_s)) (w0 : ZMod q) : ZMod q :=
    w0 - b * ((td.2.1.val : ZMod q) - ((2 * q_s : ℕ) : ZMod q) * (td.1.val : ZMod q))
  let yOf (b : ZMod q) (td : WatersTrapdoor ℓ (2 * q_s)) (w : Fin ℓ → ZMod q) :
      Fin ℓ → ZMod q :=
    fun i => w i - b * ((td.2.2 i).val : ZMod q)
  have hpk_reparam : ∀ (a b w0 : ZMod q) (w : Fin ℓ → ZMod q) (td : WatersTrapdoor ℓ (2 * q_s)),
      watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d) (b • P.G₁.generator d) td
        (y0Of b td w0) (yOf b td w) = pkOf a b w0 w := by
    intro a b w0 w td
    ext
    · rfl
    · rfl
    · dsimp only [watersSimPK, pkOf, y0Of]
      rw [smul_smul, ← add_smul]
      congr 1; ring
    · dsimp only [watersSimPK, pkOf, yOf]
      rw [smul_smul, ← add_smul]
      congr 1; ring
  have hcdh_eq :
      ProbComp.eval (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)) true =
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
         (PMF.uniformOfFintype (ZMod q)).bind fun b =>
         (PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
         (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
         (PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s))).bind fun td =>
         (ProbComp.eval ((A (pkOf a b w0 w)).runLog
           (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
             (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)))).bind fun res =>
           PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
             res.1.2.delta2 = (a * b) • P.G₁.generator d))) true := by
    suffices hpmf :
        ProbComp.eval (asymCdhExperiment P d (watersCoCdhReduction P d ℓ q_s A)) =
          (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
          (PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s))).bind fun td =>
          (ProbComp.eval ((A (pkOf a b w0 w)).runLog
            (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
              (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)))).bind fun res =>
            PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
              res.1.2.delta2 = (a * b) • P.G₁.generator d)) by
      rw [hpmf]
    simp only [asymCdhExperiment, watersCoCdhReduction, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    congr 1; funext a
    congr 1; funext b
    simp only [PMF.bind_bind, PMF.pure_bind]
    have hre : ∀ td : WatersTrapdoor ℓ (2 * q_s),
        ((PMF.uniformOfFintype (ZMod q)).bind fun y0 =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun y =>
          (ProbComp.eval ((A (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
            (b • P.G₁.generator d) td y0 y)).runLog
              (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
                (b • P.G₁.generator d) td y0 y))).bind fun res =>
            PMF.pure (decide (res.1.2.delta3 - watersExp y0 y res.1.1 • res.1.2.delta2 =
              (a * b) • P.G₁.generator d))) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
          (ProbComp.eval ((A (pkOf a b w0 w)).runLog
            (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
              (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)))).bind fun res =>
            PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
              res.1.2.delta2 = (a * b) • P.G₁.generator d))) := by
      intro td
      symm
      refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective
        (f := y0Of b td) (Equiv.subRight _).bijective fun w0 => ?_
      refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective
        (f := yOf b td)
        (Equiv.subRight (fun i => b * ((td.2.2 i).val : ZMod q))).bijective fun w => ?_
      rw [hpk_reparam]
    have hre' :
        ((PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s))).bind fun td =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y0 =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun y =>
          (ProbComp.eval ((A (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
            (b • P.G₁.generator d) td y0 y)).runLog
              (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
                (b • P.G₁.generator d) td y0 y))).bind fun res =>
            PMF.pure (decide (res.1.2.delta3 - watersExp y0 y res.1.1 • res.1.2.delta2 =
              (a * b) • P.G₁.generator d))) =
        ((PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s))).bind fun td =>
          (PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
          (ProbComp.eval ((A (pkOf a b w0 w)).runLog
            (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
              (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)))).bind fun res =>
            PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
              res.1.2.delta2 = (a * b) • P.G₁.generator d))) :=
      congrArg (PMF.bind _) (funext hre)
    trans
      ((PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s))).bind fun td =>
        (PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
        (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
        (ProbComp.eval ((A (pkOf a b w0 w)).runLog
          (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
            (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)))).bind fun res =>
          PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
            res.1.2.delta2 = (a * b) • P.G₁.generator d)))
    · exact hre'
    · rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun w0 => ?_)
      rw [PMF.bind_comm]
  -- Step 2: Express `real_true` with the same outer key sampling `(a, b, w0, w)`.
  have hreal_eq :
      ProbComp.eval ((watersScheme P d ℓ).eufCmaExperiment A) true =
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
         (PMF.uniformOfFintype (ZMod q)).bind fun b =>
         (PMF.uniformOfFintype (ZMod q)).bind fun w0 =>
         (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun w =>
         (ProbComp.eval ((A (pkOf a b w0 w)).runLog
           ((watersScheme P d ℓ).sign (skOf a b w0 w)))).bind fun res =>
           PMF.pure (watersVerify P d ℓ (pkOf a b w0 w) res.1.1 res.1.2 &&
             freshMessage res.1.1 res.1.2 res.2)) true := by
    simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, watersScheme,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  rw [hcdh_eq, hreal_eq]
  refine mul_bind_apply_le _ _ _ _ _ fun a =>
    mul_bind_apply_le _ _ _ _ _ fun b =>
    mul_bind_apply_le _ _ _ _ _ fun w0 =>
    mul_bind_apply_le _ _ _ _ _ fun w => ?_
  -- Step 3: For fixed `(a, b, w0, w)`, compare the real run against the `td`-averaged sim run.
  simp only [PMF.bind_apply]
  set pk := pkOf a b w0 w
  set sk := skOf a b w0 w
  set realRun := ProbComp.eval ((A pk).runLog ((watersScheme P d ℓ).sign sk))
  let good (td : WatersTrapdoor ℓ (2 * q_s))
      (res : ((Fin ℓ → Bool) × WatersSig P d) × List ((Fin ℓ → Bool) × WatersSig P d)) : Prop :=
    watersFInt td res.1.1 = 0 ∧ ∀ m ∈ res.2.map Prod.fst, watersFInt td m ≠ 0
  let winPred
      (res : ((Fin ℓ → Bool) × WatersSig P d) × List ((Fin ℓ → Bool) × WatersSig P d)) : Bool :=
    watersVerify P d ℓ pk res.1.1 res.1.2 && freshMessage res.1.1 res.1.2 res.2
  classical
  have hpoint : ∀ td : WatersTrapdoor ℓ (2 * q_s),
      ∀ res : ((Fin ℓ → Bool) × WatersSig P d) × List ((Fin ℓ → Bool) × WatersSig P d),
        realRun res * (if winPred res = true ∧ good td res then 1 else 0) ≤
        ProbComp.eval ((A pk).runLog
          (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
            (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w))) res *
          PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
            res.1.2.delta2 = (a * b) • P.G₁.generator d)) true := by
    intro td res
    split_ifs with h
    · rcases h with ⟨hwin, hgood⟩
      simp only [winPred, Bool.and_eq_true] at hwin
      have hfm : watersFZMod q td res.1.1 = 0 :=
        (watersFZMod_eq_zero_iff hm hord td res.1.1).mpr hgood.1
      have hlog_ok : ∀ p ∈ res.2, watersFZMod q td p.1 ≠ 0 := by
        intro p hp h0
        have hint := (watersFZMod_eq_zero_iff hm hord td p.1).mp h0
        exact hgood.2 p.1 (List.mem_map_of_mem hp) hint
      have hrun_eq :
          ProbComp.eval ((A pk).runLog
            (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
              (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w))) res =
          realRun res := by
        rcases res with ⟨ans, log⟩
        exact eval_runState_log_apply_eq_of_ok
          (fun m => watersFZMod q td m ≠ 0)
          (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
            (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w))
          ((watersScheme P d ℓ).sign sk)
          (fun m hm_ok => by
            have h1 := eval_watersSimSignOracle_eq P d ℓ (2 * q_s) a b td
              (y0Of b td w0) (yOf b td w) m hm_ok
            have hsk : (⟨a, (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
                (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)).h,
                (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
                (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)).u0,
                (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
                (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)).u⟩ : WatersSK P d ℓ) =
                sk := by
              have hpkeq := hpk_reparam a b w0 w td
              ext <;> simp only [sk, skOf, watersSimPK]
              · have := congrArg WatersPK.u0 hpkeq; exact this
              · have := congrArg WatersPK.u hpkeq; exact congrFun this _
            simpa only [hsk] using h1)
          (A pk) [] ans log hlog_ok
      have hextract : res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
          res.1.2.delta2 = (a * b) • P.G₁.generator d := by
        have hver' : watersVerify P d ℓ (watersSimPK P d ℓ (2 * q_s) (a • P.G₀.generator d)
            (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w)) res.1.1 res.1.2 = true := by
          rw [hpk_reparam]
          exact hwin.1
        exact watersSim_extraction_algebra P d ℓ (2 * q_s) a b td (y0Of b td w0) (yOf b td w)
          res.1.1 hfm res.1.2 hver'
      rw [hrun_eq, hextract]
      simp
    · simp
  -- Sum over `td` and `res`, swap via `tsum_comm`, and apply `waters_good_prob_lower_bound`.
  calc (K : ℝ≥0∞)⁻¹ * ∑' res, realRun res * PMF.pure (winPred res) true
      = ∑' res, realRun res * ((K : ℝ≥0∞)⁻¹ * PMF.pure (winPred res) true) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext res; ring
    _ ≤ ∑' res, realRun res *
          ∑' td, PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s)) td *
            (if winPred res = true ∧ good td res then 1 else 0) := by
        refine tsum_le_tsum fun res => ?_
        by_cases hsupp : res ∈ realRun.support
        · by_cases hwin : winPred res = true
          · refine mul_le_mul_right ?_ _
            simp only [hwin, PMF.pure_apply, ↓reduceIte, mul_one, true_and]
            have hlen : (res.2.map Prod.fst).length ≤ q_s := by
              rw [List.length_map]
              exact (hbound pk).length_runLog_le ((watersScheme P d ℓ).sign sk) res hsupp
            have hfresh : res.1.1 ∉ res.2.map Prod.fst := by
              simp only [winPred, Bool.and_eq_true, freshMessage, decide_eq_true_eq] at hwin
              exact hwin.2
            exact waters_good_prob_lower_bound hq (res.2.map Prod.fst) hlen res.1.1 hfresh
          · have hfalse : winPred res = false := Bool.eq_false_iff.mpr hwin
            simp [hfalse]
        · have h0 : realRun res = 0 := (PMF.apply_eq_zero_iff realRun res).mpr hsupp
          simp [h0]
    _ = ∑' td, PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s)) td *
          ∑' res, realRun res * (if winPred res = true ∧ good td res then 1 else 0) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        congr 1; funext td; congr 1; funext res; ring
    _ ≤ ∑' td, PMF.uniformOfFintype (WatersTrapdoor ℓ (2 * q_s)) td *
          ∑' res,
            ProbComp.eval ((A pk).runLog
              (watersSimSignOracle P d ℓ (2 * q_s) (a • P.G₀.generator d) (a • P.G₁.generator d)
                (b • P.G₁.generator d) td (y0Of b td w0) (yOf b td w))) res *
              PMF.pure (decide (res.1.2.delta3 - watersExp (y0Of b td w0) (yOf b td w) res.1.1 •
                res.1.2.delta2 = (a * b) • P.G₁.generator d)) true := by
        refine tsum_le_tsum fun td =>
          mul_le_mul_right (tsum_le_tsum fun res => hpoint td res) _

end Papers.arxiv_2506_17504
