module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Chen, Yanrong Li, Xiao-Lin Wang,
   Zhi-Sheng Ye, "Joint Bundle Design and Pricing for Extended Warranty Providers Servicing
   Multi-Tier Products", arXiv:2501.18203v2, https://arxiv.org/abs/2501.18203v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2501_18203.Model

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Direct $\mathrm{NP}$-Hardness of `JDPEW` via Set Cover

Formalizes unconditional $\mathrm{NP}$-hardness of the actual joint extended-warranty bundle design
and pricing problem (`JDPEW`) from Section 3.2 of Chen, Li, Wang, and Ye (`arXiv:2501.18203v2`) —
retaining the uniform marginal advertising cost $\theta$, the subsystem-coverage constraints
$\sum_i \mathbb{I}_{ik} x_{ij} \ge 1$, the discount monotonicity constraints, and the standing
domain assumptions `JDPEWParams.HasValidDomain` — under standard Lean axioms.

Because the Appendix C reduction in `arXiv:2501.18203v2` targets the relaxed two-group assortment
model (`CAP`) with contract-dependent advertising costs $\theta_i$ (see `Hardness.lean` and
`README.md`), we establish direct $\mathrm{NP}$-hardness of `JDPEW` by a polynomial-time Karp
reduction from `Computability.setCoverLanguage`: setting a single customer group ($m = 1$), a
single discount level ($l = 1$, $d_1 = 1$), uniform advertising cost $\theta = 1$, zero valuations,
prices, and failure costs ($v_{k1} = P^0_{k1} = F_{k1} = c_{k1} = 0$), and $u_{01} = \beta_1 =
\lambda_1 = 1$ collapses the `JDPEW` profit objective identically to $-\sum_i y_i$, while the
subsystem-coverage constraints $\sum_i \mathbb{I}_{ik} x_{i1} \ge 1$ and $x_{i1} \le y_i$ enforce
exact Set Cover feasibility.

## Main declarations

- `JDPEWDecisionInstance`, `JDPEWDecisionInstance.toJDPEWParams`,
  `JDPEWDecisionInstance.targetVal`, `jdpewLanguage`.
- `JDPEWAlphabet`, `jdpewInclBits`, `jdpewParamNats`, `encodeJDPEW`, `encodeJDPEW_injective`.
- `setCoverToJDPEW`, `setCoverToJDPEW_hasValidDomain`, `setCoverToJDPEW_jdpewObj`,
  `setCoverToJDPEW_mem_iff`.
- `computableInPolyTime_setCoverToJDPEW`, `polyTimeManyOneReducible_setCover_jdpew`,
  `prop1_jdpewLanguage_isNPHard`.
- `setCoverToJDPEW_yesWitness_mem`, `setCoverToJDPEW_noWitness_not_mem`,
  `exists_mem_and_not_mem_jdpewLanguage`.
-/

public section

namespace Papers.arxiv_2501_18203

open Computability Optimization

/-! ### Section 1: Rational `JDPEW` Decision Carrier and Language -/

/-- Rational decision instance of the joint extended-warranty bundle design and pricing problem
(`JDPEW`) with common positive parameter denominator `paramDen` and signed rational profit
threshold `(if targetNeg then -targetAbs else targetAbs) / targetDen`. -/
@[ext]
structure JDPEWDecisionInstance where
  /-- Number of candidate EW contracts `n`. -/
  numContracts : ℕ
  /-- Number of product groups `m`. -/
  numGroups : ℕ
  /-- Number of subsystems `w`. -/
  numSubsys : ℕ
  /-- Number of discount ladder levels `l`. -/
  numDisc : ℕ
  /-- Binary subsystem inclusion indicator `𝕀_{ik} ∈ {0, 1}`. -/
  incl : Fin numContracts → Fin numSubsys → Bool
  /-- Numerator of customer group share `λ_j`. -/
  lamNum : Fin numGroups → ℕ
  /-- Numerator of subsystem attraction value `v_{kj}`. -/
  valNum : Fin numSubsys → Fin numGroups → ℕ
  /-- Numerator of outside-option preference weight `u_{0j}`. -/
  u0Num : Fin numGroups → ℕ
  /-- Numerator of initial subsystem EW price `P^0_{kj}`. -/
  initPriceNum : Fin numSubsys → Fin numGroups → ℕ
  /-- Numerator of price sensitivity `β_j`. -/
  betaNum : Fin numGroups → ℕ
  /-- Numerator of failure probability `F_{kj}`. -/
  failProbNum : Fin numSubsys → Fin numGroups → ℕ
  /-- Numerator of average replacement cost `c_{kj}`. -/
  failCostNum : Fin numSubsys → Fin numGroups → ℕ
  /-- Numerator of discount ladder level `d_h`. -/
  discNum : Fin numDisc → ℕ
  /-- Numerator of uniform marginal advertising cost `θ`. -/
  thetaNum : ℕ
  /-- Common denominator for all nonnegative model parameters. -/
  paramDen : ℕ
  /-- Sign flag for the profit threshold (`true` means negative `-targetAbs / targetDen`). -/
  targetNeg : Bool
  /-- Absolute numerator of the target profit threshold. -/
  targetAbs : ℕ
  /-- Denominator of the target profit threshold. -/
  targetDen : ℕ

/-- Real-valued `JDPEWParams` induced by a rational `JDPEWDecisionInstance`. -/
noncomputable def JDPEWDecisionInstance.toJDPEWParams (I : JDPEWDecisionInstance) :
    JDPEWParams (Fin I.numContracts) (Fin I.numGroups) (Fin I.numSubsys) (Fin I.numDisc) where
  incl i k := if I.incl i k then 1 else 0
  lam j := (I.lamNum j : ℝ) / (I.paramDen : ℝ)
  val k j := (I.valNum k j : ℝ) / (I.paramDen : ℝ)
  u0 j := (I.u0Num j : ℝ) / (I.paramDen : ℝ)
  initPrice k j := (I.initPriceNum k j : ℝ) / (I.paramDen : ℝ)
  beta j := (I.betaNum j : ℝ) / (I.paramDen : ℝ)
  failProb k j := (I.failProbNum k j : ℝ) / (I.paramDen : ℝ)
  failCost k j := (I.failCostNum k j : ℝ) / (I.paramDen : ℝ)
  disc h := (I.discNum h : ℝ) / (I.paramDen : ℝ)
  theta := (I.thetaNum : ℝ) / (I.paramDen : ℝ)

/-- Definitional unfolding of `JDPEWDecisionInstance.toJDPEWParams`. -/
lemma JDPEWDecisionInstance.toJDPEWParams_def (I : JDPEWDecisionInstance) :
    I.toJDPEWParams =
      { incl := fun i k ↦ if I.incl i k then 1 else 0
        lam := fun j ↦ (I.lamNum j : ℝ) / (I.paramDen : ℝ)
        val := fun k j ↦ (I.valNum k j : ℝ) / (I.paramDen : ℝ)
        u0 := fun j ↦ (I.u0Num j : ℝ) / (I.paramDen : ℝ)
        initPrice := fun k j ↦ (I.initPriceNum k j : ℝ) / (I.paramDen : ℝ)
        beta := fun j ↦ (I.betaNum j : ℝ) / (I.paramDen : ℝ)
        failProb := fun k j ↦ (I.failProbNum k j : ℝ) / (I.paramDen : ℝ)
        failCost := fun k j ↦ (I.failCostNum k j : ℝ) / (I.paramDen : ℝ)
        disc := fun h ↦ (I.discNum h : ℝ) / (I.paramDen : ℝ)
        theta := (I.thetaNum : ℝ) / (I.paramDen : ℝ) } := by rfl

/-- Inclusion entry projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_incl (I : JDPEWDecisionInstance)
    (i : Fin I.numContracts) (k : Fin I.numSubsys) :
    I.toJDPEWParams.incl i k = if I.incl i k then 1 else 0 := by rfl

/-- Group-share projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_lam (I : JDPEWDecisionInstance) (j : Fin I.numGroups) :
    I.toJDPEWParams.lam j = (I.lamNum j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Valuation projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_val (I : JDPEWDecisionInstance)
    (k : Fin I.numSubsys) (j : Fin I.numGroups) :
    I.toJDPEWParams.val k j = (I.valNum k j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Outside-weight projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_u0 (I : JDPEWDecisionInstance) (j : Fin I.numGroups) :
    I.toJDPEWParams.u0 j = (I.u0Num j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Initial-price projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_initPrice (I : JDPEWDecisionInstance)
    (k : Fin I.numSubsys) (j : Fin I.numGroups) :
    I.toJDPEWParams.initPrice k j = (I.initPriceNum k j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Price-sensitivity projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_beta (I : JDPEWDecisionInstance) (j : Fin I.numGroups) :
    I.toJDPEWParams.beta j = (I.betaNum j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Failure-probability projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_failProb (I : JDPEWDecisionInstance)
    (k : Fin I.numSubsys) (j : Fin I.numGroups) :
    I.toJDPEWParams.failProb k j = (I.failProbNum k j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Failure-cost projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_failCost (I : JDPEWDecisionInstance)
    (k : Fin I.numSubsys) (j : Fin I.numGroups) :
    I.toJDPEWParams.failCost k j = (I.failCostNum k j : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Discount-ladder projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_disc (I : JDPEWDecisionInstance) (h : Fin I.numDisc) :
    I.toJDPEWParams.disc h = (I.discNum h : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Advertising-cost projection of `JDPEWDecisionInstance.toJDPEWParams`. -/
@[simp]
lemma JDPEWDecisionInstance.toJDPEWParams_theta (I : JDPEWDecisionInstance) :
    I.toJDPEWParams.theta = (I.thetaNum : ℝ) / (I.paramDen : ℝ) := by rfl

/-- Signed rational profit threshold `(± targetAbs) / targetDen` of a `JDPEWDecisionInstance`. -/
noncomputable def JDPEWDecisionInstance.targetVal (I : JDPEWDecisionInstance) : ℝ :=
  (if I.targetNeg then -(I.targetAbs : ℝ) else (I.targetAbs : ℝ)) / (I.targetDen : ℝ)

/-- Definitional unfolding of `JDPEWDecisionInstance.targetVal`. -/
lemma JDPEWDecisionInstance.targetVal_def (I : JDPEWDecisionInstance) :
    I.targetVal =
      (if I.targetNeg then -(I.targetAbs : ℝ) else (I.targetAbs : ℝ)) / (I.targetDen : ℝ) :=
  by rfl

/-- Decision language of `JDPEW`: well-formed rational instances admitting a feasible solution
`(X, y, Z, P)` whose expected total profit `jdpewObj` is at least `targetVal`. -/
def jdpewLanguage : Set JDPEWDecisionInstance :=
  {I | 0 < I.numGroups ∧ 0 < I.numDisc ∧ 0 < I.paramDen ∧ 0 < I.targetDen ∧
    I.toJDPEWParams.HasValidDomain ∧
    ∃ X y Z P, IsJDPEWFeasible I.toJDPEWParams X y Z P ∧
      I.targetVal ≤ jdpewObj I.toJDPEWParams X y P}

/-- Definitional unfolding of `jdpewLanguage`. -/
lemma jdpewLanguage_def :
    jdpewLanguage =
      {I : JDPEWDecisionInstance | 0 < I.numGroups ∧ 0 < I.numDisc ∧ 0 < I.paramDen ∧
        0 < I.targetDen ∧ I.toJDPEWParams.HasValidDomain ∧
        ∃ X y Z P, IsJDPEWFeasible I.toJDPEWParams X y Z P ∧
          I.targetVal ≤ jdpewObj I.toJDPEWParams X y P} := by rfl

/-- Membership characterization for `jdpewLanguage`. -/
@[simp]
lemma mem_jdpewLanguage_iff (I : JDPEWDecisionInstance) :
    I ∈ jdpewLanguage ↔
      0 < I.numGroups ∧ 0 < I.numDisc ∧ 0 < I.paramDen ∧ 0 < I.targetDen ∧
      I.toJDPEWParams.HasValidDomain ∧
      ∃ X y Z P, IsJDPEWFeasible I.toJDPEWParams X y Z P ∧
        I.targetVal ≤ jdpewObj I.toJDPEWParams X y P := by rfl

/-! ### Section 2: Canonical Finite-Alphabet Encoding of `JDPEWDecisionInstance` -/

/-- Finite tape alphabet used by the canonical encoding `encodeJDPEW`. -/
abbrev JDPEWAlphabet : Type :=
  (((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ Bool) ⊕ (Bool ⊕ (Bool ⊕ (Unit ⊕ Unit)))

/-- Row-major subsystem-inclusion bit-string of `I : JDPEWDecisionInstance`. -/
def jdpewInclBits (I : JDPEWDecisionInstance) : List Bool :=
  (List.finRange I.numContracts).flatMap fun i ↦
    (List.finRange I.numSubsys).map fun k ↦ I.incl i k

/-- Definitional unfolding of `jdpewInclBits`. -/
lemma jdpewInclBits_def (I : JDPEWDecisionInstance) :
    jdpewInclBits I =
      ((List.finRange I.numContracts).flatMap fun i ↦
        (List.finRange I.numSubsys).map fun k ↦ I.incl i k) := by rfl

/-- Flattened list of natural-number parameter numerators and common denominator of `I`. -/
def jdpewParamNats (I : JDPEWDecisionInstance) : List ℕ :=
  [I.paramDen, I.thetaNum] ++
  (List.finRange I.numGroups).map I.lamNum ++
  (List.finRange I.numGroups).map I.u0Num ++
  (List.finRange I.numGroups).map I.betaNum ++
  (List.finRange I.numDisc).map I.discNum ++
  ((List.finRange I.numSubsys).flatMap fun k ↦ (List.finRange I.numGroups).map (I.valNum k)) ++
  ((List.finRange I.numSubsys).flatMap fun k ↦
    (List.finRange I.numGroups).map (I.initPriceNum k)) ++
  ((List.finRange I.numSubsys).flatMap fun k ↦ (List.finRange I.numGroups).map (I.failProbNum k)) ++
  ((List.finRange I.numSubsys).flatMap fun k ↦ (List.finRange I.numGroups).map (I.failCostNum k))

/-- Definitional unfolding of `jdpewParamNats`. -/
lemma jdpewParamNats_def (I : JDPEWDecisionInstance) :
    jdpewParamNats I =
      [I.paramDen, I.thetaNum] ++
      (List.finRange I.numGroups).map I.lamNum ++
      (List.finRange I.numGroups).map I.u0Num ++
      (List.finRange I.numGroups).map I.betaNum ++
      (List.finRange I.numDisc).map I.discNum ++
      ((List.finRange I.numSubsys).flatMap fun k ↦ (List.finRange I.numGroups).map (I.valNum k)) ++
      ((List.finRange I.numSubsys).flatMap fun k ↦
        (List.finRange I.numGroups).map (I.initPriceNum k)) ++
      ((List.finRange I.numSubsys).flatMap fun k ↦
        (List.finRange I.numGroups).map (I.failProbNum k)) ++
      ((List.finRange I.numSubsys).flatMap fun k ↦
        (List.finRange I.numGroups).map (I.failCostNum k)) := by rfl

/-- Canonical finite-alphabet encoding of `JDPEWDecisionInstance`, combining unary dimensions
`((w, n), (m, l))`, the row-major inclusion bit-string `jdpewInclBits`, the prefix-free binary
list of parameter numerators `jdpewParamNats`, and the target triple `(targetNeg, (targetAbs,
targetDen))`. -/
def encodeJDPEW (I : JDPEWDecisionInstance) : List JDPEWAlphabet :=
  encodeProdList
    (encodeProdList
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool))
    (encodeProdList encodeBinaryNatList
      (encodeProdList encodeBool (encodeProdList unaryUnit unaryUnit)))
    ((((I.numSubsys, I.numContracts), (I.numGroups, I.numDisc)), jdpewInclBits I),
      (jdpewParamNats I, (I.targetNeg, (I.targetAbs, I.targetDen))))

/-- Definitional unfolding of `encodeJDPEW`. -/
lemma encodeJDPEW_def (I : JDPEWDecisionInstance) :
    encodeJDPEW I =
      encodeProdList
        (encodeProdList
          (encodeProdList (encodeProdList unaryUnit unaryUnit)
            (encodeProdList unaryUnit unaryUnit))
          (id : List Bool → List Bool))
        (encodeProdList encodeBinaryNatList
          (encodeProdList encodeBool (encodeProdList unaryUnit unaryUnit)))
        ((((I.numSubsys, I.numContracts), (I.numGroups, I.numDisc)), jdpewInclBits I),
          (jdpewParamNats I, (I.targetNeg, (I.targetAbs, I.targetDen)))) := by rfl

private lemma prodList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hb : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (hea ha) (heb hb)

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [unaryUnit_def] using congrArg List.length h

private lemma encodeBool_injective : Function.Injective encodeBool := fun a b h ↦ by
  cases a <;> cases b <;> simp [encodeBool] at h ⊢

private lemma map_finRange_injective {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g := by
  funext i
  have hget := congrArg (fun L ↦ L[i.1]?) h
  simpa [List.getElem?_map, i.2] using hget

private lemma flatMap_eq_of_const_length {α β : Type*} {m : ℕ}
    {f g : α → List β} (hf : ∀ a, (f a).length = m) (hg : ∀ a, (g a).length = m)
    {L : List α} (h : L.flatMap f = L.flatMap g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro _ ha; cases ha
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((hf a).trans (hg a).symm)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih h2 x hx

private lemma flatMap_finRange_injective {α : Type*} {n m : ℕ} {f g : Fin n → Fin m → α}
    (h : (List.finRange n).flatMap (fun i ↦ (List.finRange m).map (f i)) =
         (List.finRange n).flatMap (fun i ↦ (List.finRange m).map (g i))) : f = g := by
  funext i
  exact map_finRange_injective
    (flatMap_eq_of_const_length (m := m) (fun _ ↦ by simp) (fun _ ↦ by simp) h i
      (List.mem_finRange i))

private lemma length_flatMap_finRange {α : Type*} (n m : ℕ) (f : Fin n → Fin m → α) :
    ((List.finRange n).flatMap fun i ↦ (List.finRange m).map (f i)).length = n * m := by
  rw [List.length_flatMap]; simp [List.map_const']

/-- `encodeJDPEW` is injective on `JDPEWDecisionInstance`. -/
theorem encodeJDPEW_injective : Function.Injective encodeJDPEW := by
  intro I₁ I₂ h
  have hu2 := prodList_injective unaryUnit_injective unaryUnit_injective
  have hraw := prodList_injective
    (prodList_injective (prodList_injective hu2 hu2) Function.injective_id)
    (prodList_injective encodeBinaryNatList_injective (prodList_injective encodeBool_injective hu2))
    h
  rcases Prod.mk.inj hraw with ⟨hleft, hright⟩
  rcases Prod.mk.inj hleft with ⟨hdims, hbits⟩
  rcases Prod.mk.inj hdims with ⟨hwn, hml⟩
  rcases Prod.mk.inj hwn with ⟨hw, hn⟩
  rcases Prod.mk.inj hml with ⟨hm, hl⟩
  rcases Prod.mk.inj hright with ⟨hparam, htgt⟩
  rcases Prod.mk.inj htgt with ⟨htneg, htabsden⟩
  rcases Prod.mk.inj htabsden with ⟨htabs, htden⟩
  cases I₁ with | mk n₁ m₁ w₁ l₁ inc₁ lam₁ val₁ u0₁ ip₁ bet₁ fp₁ fc₁ dsc₁ th₁ pd₁ tn₁ ta₁ td₁ =>
  cases I₂ with | mk n₂ m₂ w₂ l₂ inc₂ lam₂ val₂ u0₂ ip₂ bet₂ fp₂ fc₂ dsc₂ th₂ pd₂ tn₂ ta₂ td₂ =>
  dsimp only at hw hn hm hl hbits hparam htneg htabs htden
  subst hw hn hm hl htneg htabs htden
  rw [jdpewParamNats_def, jdpewParamNats_def] at hparam
  simp only [List.append_assoc] at hparam
  obtain ⟨hpdth, hp1⟩ := List.append_inj hparam rfl
  simp only [List.cons.injEq, and_true] at hpdth
  rcases hpdth with ⟨rfl, rfl⟩
  obtain ⟨hlam, hp2⟩ := List.append_inj hp1 (by simp)
  obtain ⟨hu0, hp3⟩ := List.append_inj hp2 (by simp)
  obtain ⟨hbet, hp4⟩ := List.append_inj hp3 (by simp)
  obtain ⟨hdsc, hp5⟩ := List.append_inj hp4 (by simp)
  obtain ⟨hval, hp6⟩ := List.append_inj hp5 (by simp)
  obtain ⟨hip, hp7⟩ := List.append_inj hp6 (by simp)
  obtain ⟨hfp, hfc⟩ := List.append_inj hp7 (by simp)
  rw [jdpewInclBits_def, jdpewInclBits_def] at hbits
  have hinc : inc₁ = inc₂ := by simpa using flatMap_finRange_injective hbits
  have hlam' := map_finRange_injective hlam
  have hu0' := map_finRange_injective hu0
  have hbet' := map_finRange_injective hbet
  have hdsc' := map_finRange_injective hdsc
  have hval' := flatMap_finRange_injective hval
  have hip' := flatMap_finRange_injective hip
  have hfp' := flatMap_finRange_injective hfp
  have hfc' := flatMap_finRange_injective hfc
  subst hinc hlam' hu0' hbet' hdsc' hval' hip' hfp' hfc'
  rfl

/-! ### Section 3: Set Cover to `JDPEW` Reduction and Faithfulness -/

/-- Polynomial-time reduction mapping a `SetCoverDecisionInstance` `(H, k)` to a rational `JDPEW`
decision instance with `n = H.numSets` contracts, `m = 1` customer group, `w = H.numElems`
subsystems, `l = 1` discount level (`d_1 = 1`), uniform advertising cost `θ = 1`, zero valuations,
prices, and failure costs, and profit threshold `-k`. -/
def setCoverToJDPEW (I : SetCoverDecisionInstance) : JDPEWDecisionInstance where
  numContracts := I.1.numSets
  numGroups := 1
  numSubsys := I.1.numElems
  numDisc := 1
  incl i v := decide (v ∈ I.1.sets i)
  lamNum _ := 1
  valNum _ _ := 0
  u0Num _ := 1
  initPriceNum _ _ := 0
  betaNum _ := 1
  failProbNum _ _ := 0
  failCostNum _ _ := 0
  discNum _ := 1
  thetaNum := 1
  paramDen := 1
  targetNeg := true
  targetAbs := I.2
  targetDen := 1

/-- Definitional unfolding of `setCoverToJDPEW`. -/
lemma setCoverToJDPEW_def (I : SetCoverDecisionInstance) :
    setCoverToJDPEW I =
      { numContracts := I.1.numSets
        numGroups := 1
        numSubsys := I.1.numElems
        numDisc := 1
        incl := fun i v ↦ decide (v ∈ I.1.sets i)
        lamNum := fun _ ↦ 1
        valNum := fun _ _ ↦ 0
        u0Num := fun _ ↦ 1
        initPriceNum := fun _ _ ↦ 0
        betaNum := fun _ ↦ 1
        failProbNum := fun _ _ ↦ 0
        failCostNum := fun _ _ ↦ 0
        discNum := fun _ ↦ 1
        thetaNum := 1
        paramDen := 1
        targetNeg := true
        targetAbs := I.2
        targetDen := 1 } := by rfl

/-- Field projections of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_numContracts (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).numContracts = I.1.numSets := by rfl

/-- Group-count projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_numGroups (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).numGroups = 1 := by rfl

/-- Subsystem-count projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_numSubsys (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).numSubsys = I.1.numElems := by rfl

/-- Discount-ladder-count projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_numDisc (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).numDisc = 1 := by rfl

/-- Group-share numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_lamNum (I : SetCoverDecisionInstance)
    (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).lamNum j = 1 := by rfl

/-- Valuation numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_valNum (I : SetCoverDecisionInstance)
    (k : Fin (setCoverToJDPEW I).numSubsys) (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).valNum k j = 0 := by rfl

/-- Outside-weight numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_u0Num (I : SetCoverDecisionInstance)
    (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).u0Num j = 1 := by rfl

/-- Initial-price numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_initPriceNum (I : SetCoverDecisionInstance)
    (k : Fin (setCoverToJDPEW I).numSubsys) (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).initPriceNum k j = 0 := by rfl

/-- Price-sensitivity numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_betaNum (I : SetCoverDecisionInstance)
    (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).betaNum j = 1 := by rfl

/-- Failure-probability numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_failProbNum (I : SetCoverDecisionInstance)
    (k : Fin (setCoverToJDPEW I).numSubsys) (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).failProbNum k j = 0 := by rfl

/-- Failure-cost numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_failCostNum (I : SetCoverDecisionInstance)
    (k : Fin (setCoverToJDPEW I).numSubsys) (j : Fin (setCoverToJDPEW I).numGroups) :
    (setCoverToJDPEW I).failCostNum k j = 0 := by rfl

/-- Discount-level numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_discNum (I : SetCoverDecisionInstance)
    (h : Fin (setCoverToJDPEW I).numDisc) :
    (setCoverToJDPEW I).discNum h = 1 := by rfl

/-- Advertising-cost numerator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_thetaNum (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).thetaNum = 1 := by rfl

/-- Parameter-denominator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_paramDen (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).paramDen = 1 := by rfl

/-- Target-sign projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_targetNeg (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).targetNeg = true := by rfl

/-- Target-magnitude projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_targetAbs (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).targetAbs = I.2 := by rfl

/-- Target-denominator projection of `setCoverToJDPEW I`. -/
@[simp]
lemma setCoverToJDPEW_targetDen (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).targetDen = 1 := by rfl

/-- Every reduced instance `setCoverToJDPEW I` satisfies all standing domain assumptions
`JDPEWParams.HasValidDomain`. -/
theorem setCoverToJDPEW_hasValidDomain (I : SetCoverDecisionInstance) :
    (setCoverToJDPEW I).toJDPEWParams.HasValidDomain where
  incl_binary i v := by
    rw [JDPEWDecisionInstance.toJDPEWParams_incl]
    exact isBinary_ite _
  lam_nonneg _ := by simp
  lam_sum_eq_one := by
    change ∑ _ : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    simp
  val_nonneg _ _ := by simp
  u0_pos _ := by simp
  initPrice_nonneg _ _ := by simp
  beta_pos _ := by simp
  failProb_mem_Icc _ _ := by simp
  failCost_nonneg _ _ := by simp
  disc_mem_Icc _ := by simp
  prefWeight_nonneg i j h := by
    simp [VHat_def, PHat_def]

/-- For every pricing matrix `P` satisfying the bundle-price equation Eq. (8), the `JDPEW`
expected-profit objective on `setCoverToJDPEW I` equals `-∑ i, y i`. -/
theorem setCoverToJDPEW_jdpewObj (I : SetCoverDecisionInstance)
    (X : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numGroups → ℝ)
    (y : Fin (setCoverToJDPEW I).numContracts → ℝ)
    (Z : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numDisc → ℝ)
    (P : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numGroups → ℝ)
    (hP : ∀ i j, P i j = bundlePrice (setCoverToJDPEW I).toJDPEWParams Z i j) :
    jdpewObj (setCoverToJDPEW I).toJDPEWParams X y P = -∑ i, y i := by
  rw [jdpewObj_def]
  have hrev :
      ∑ j : Fin (setCoverToJDPEW I).numGroups, (setCoverToJDPEW I).toJDPEWParams.lam j *
        ∑ i : Fin (setCoverToJDPEW I).numContracts,
          choiceProb (setCoverToJDPEW I).toJDPEWParams P X i j *
            (P i j - CHat (setCoverToJDPEW I).toJDPEWParams i j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner :
        ∑ i : Fin (setCoverToJDPEW I).numContracts,
          choiceProb (setCoverToJDPEW I).toJDPEWParams P X i j *
            (P i j - CHat (setCoverToJDPEW I).toJDPEWParams i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hP i j, bundlePrice_def, PHat_def, CHat_def]
      simp
    rw [hinner, mul_zero]
  rw [hrev, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Exact Karp equivalence: `setCoverToJDPEW I ∈ jdpewLanguage ↔ I ∈ setCoverLanguage`. -/
theorem setCoverToJDPEW_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToJDPEW I ∈ jdpewLanguage ↔ I ∈ setCoverLanguage := by
  classical
  rw [mem_jdpewLanguage_iff, mem_setCoverLanguage_iff]
  constructor
  · rintro ⟨_, _, _, _, _, X, y, Z, P, hfeas, hobj⟩
    rcases (isJDPEWFeasible_iff.mp hfeas) with ⟨hdes, hpri⟩
    rcases (isDesignFeasible_iff.mp hdes) with ⟨hXy, hcov, hy, hX⟩
    rcases (isPricingFeasible_iff.mp hpri) with ⟨_, _, hP, _⟩
    let j0 : Fin (setCoverToJDPEW I).numGroups := ⟨0, by simp⟩
    let C : Finset (Fin I.1.numSets) := Finset.univ.filter fun i ↦ y i = 1
    refine ⟨C, ?_, ?_⟩
    · rw [SetCoverInstance.isCover_iff]
      intro v
      have hv : (1 : ℝ) ≤ ∑ i : Fin I.1.numSets,
          (setCoverToJDPEW I).toJDPEWParams.incl i v * X i j0 := hcov v j0
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ i : Fin I.1.numSets,
          (setCoverToJDPEW I).toJDPEWParams.incl i v * X i j0 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hmem : v ∈ I.1.sets i
        · have hy0 : y i ≠ 1 := fun hy1 ↦
            hnone i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy1⟩) hmem
          have hyz : y i = 0 := ((isBinary_iff (y i)).mp (hy i)).resolve_right hy0
          have hX0 : X i j0 = 0 := by
            rcases (isBinary_iff (X i j0)).mp (hX i j0) with h0 | h1
            · exact h0
            · linarith [hXy i j0]
          rw [hX0, mul_zero]
        · have hinc0 : (setCoverToJDPEW I).toJDPEWParams.incl i v = 0 := by
            change (if decide (v ∈ I.1.sets i) then (1 : ℝ) else 0) = 0
            simp [hmem]
          rw [hinc0, zero_mul]
      linarith
    · have hsum_y : ∑ i : Fin (setCoverToJDPEW I).numContracts, y i = (C.card : ℝ) := by
        have hpt : ∀ i : Fin (setCoverToJDPEW I).numContracts,
            y i = if y i = 1 then (1 : ℝ) else 0 := fun i ↦ by
          rcases (isBinary_iff (y i)).mp (hy i) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
        change ∑ i : Fin I.1.numSets, (if y i = 1 then (1 : ℝ) else 0) = (C.card : ℝ)
        simp [C]
      rw [setCoverToJDPEW_jdpewObj I X y Z P hP, JDPEWDecisionInstance.targetVal_def] at hobj
      simp only [setCoverToJDPEW_targetNeg, setCoverToJDPEW_targetAbs, setCoverToJDPEW_targetDen,
        ↓reduceIte, Nat.cast_one, div_one] at hobj
      rw [hsum_y] at hobj
      exact Nat.cast_le.mp (by linarith : (C.card : ℝ) ≤ (I.2 : ℝ))
  · rintro ⟨C, hcov, hcard⟩
    let y : Fin (setCoverToJDPEW I).numContracts → ℝ := fun i ↦ if i ∈ C then 1 else 0
    let X : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numGroups → ℝ :=
      fun i _ ↦ y i
    let Z : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numDisc → ℝ :=
      fun _ _ ↦ 1
    let P : Fin (setCoverToJDPEW I).numContracts → Fin (setCoverToJDPEW I).numGroups → ℝ :=
      fun _ _ ↦ 0
    have hP : ∀ i j, P i j = bundlePrice (setCoverToJDPEW I).toJDPEWParams Z i j := fun i j ↦ by
      rw [bundlePrice_def, PHat_def]
      simp [P]
    refine ⟨by simp, by simp, by simp, by simp,
      setCoverToJDPEW_hasValidDomain I, X, y, Z, P, ?_, ?_⟩
    · rw [isJDPEWFeasible_iff, isDesignFeasible_iff, isPricingFeasible_iff]
      refine ⟨⟨fun _ _ ↦ le_rfl, ?_, ?_, ?_⟩, ⟨?_, ?_, hP, fun _ _ ↦ le_rfl⟩⟩
      · intro v j
        obtain ⟨i₀, hi₀C, hv⟩ := (SetCoverInstance.isCover_iff.mp hcov) v
        have hinc1 : (setCoverToJDPEW I).toJDPEWParams.incl i₀ v = 1 := by
          dsimp only [setCoverToJDPEW, JDPEWDecisionInstance.toJDPEWParams]
          simp [hv]
        have hterm : (setCoverToJDPEW I).toJDPEWParams.incl i₀ v * X i₀ j = 1 := by
          rw [hinc1, one_mul]
          dsimp only [X, y]
          split_ifs with h
          · rfl
          · exact (h hi₀C).elim
        calc (1 : ℝ)
            = (setCoverToJDPEW I).toJDPEWParams.incl i₀ v * X i₀ j := hterm.symm
          _ ≤ ∑ i : Fin (setCoverToJDPEW I).numContracts,
                (setCoverToJDPEW I).toJDPEWParams.incl i v * X i j := by
              refine Finset.single_le_sum
                (f := fun i ↦ (setCoverToJDPEW I).toJDPEWParams.incl i v * X i j)
                (fun i _ ↦ ?_) (Finset.mem_univ i₀)
              dsimp only [X, y]
              rw [JDPEWDecisionInstance.toJDPEWParams_incl]
              split_ifs <;> positivity
      · intro i; exact isBinary_ite _
      · intro i _; exact isBinary_ite _
      · intro i
        rw [isSos1_iff]
        refine ⟨fun _ ↦ isBinary_one, ?_⟩
        change ∑ _ : Fin 1, (1 : ℝ) = 1
        simp
      · intro i i'
        have hd : ∀ k, discountFactor (setCoverToJDPEW I).toJDPEWParams Z k = 1 := fun k ↦ by
          rw [discountFactor_def]
          simp only [Z, JDPEWDecisionInstance.toJDPEWParams_disc, setCoverToJDPEW_discNum,
            setCoverToJDPEW_paramDen, Nat.cast_one, div_one, mul_one]
          change ∑ _ : Fin 1, (1 : ℝ) = 1
          simp
        rw [hd i, hd i', sub_self, zero_mul]
    · rw [setCoverToJDPEW_jdpewObj I X y Z P hP, JDPEWDecisionInstance.targetVal_def]
      simp only [setCoverToJDPEW_targetNeg, setCoverToJDPEW_targetAbs, setCoverToJDPEW_targetDen,
        ↓reduceIte, Nat.cast_one, div_one]
      have hsum_y : ∑ i : Fin (setCoverToJDPEW I).numContracts, y i = (C.card : ℝ) := by
        dsimp only [y]
        rw [Finset.sum_boole]
        exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl))
      rw [hsum_y]
      have hcardR : (C.card : ℝ) ≤ (I.2 : ℝ) := Nat.cast_le.mpr hcard
      linarith

/-! ### Section 4: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Hardness -/

private lemma flatMap_finRange_const_zero (w : ℕ) :
    ((List.finRange w).flatMap fun _ ↦ [0]) = List.replicate w 0 := by
  have hlen : ((List.finRange w).flatMap fun _ ↦ [0]).length = w := by
    rw [List.length_flatMap]; simp [List.map_const']
  refine List.eq_replicate_iff.mpr ⟨hlen, fun x hx ↦ ?_⟩
  rcases List.mem_flatMap.mp hx with ⟨_, _, hx0⟩
  exact List.mem_singleton.mp hx0

private lemma jdpewParamNats_setCoverToJDPEW (I : SetCoverDecisionInstance) :
    jdpewParamNats (setCoverToJDPEW I) =
      (List.range (6 + 4 * I.1.numElems)).map (fun t ↦ if decide (t < 6) then 1 else 0) := by
  rw [jdpewParamNats_def]
  have h1 : (List.finRange 1).map (fun _ : Fin 1 ↦ (1 : ℕ)) = [1] := by decide
  have h0 : (List.finRange 1).map (fun _ : Fin 1 ↦ (0 : ℕ)) = [0] := by decide
  have hhead : (List.range 6).map (fun t ↦ if decide (t < 6) then 1 else 0) =
      [1, 1, 1, 1, 1, 1] := by decide
  have htail :
      (List.range (4 * I.1.numElems)).map
        ((fun t ↦ if decide (t < 6) then 1 else 0) ∘ (6 + ·)) =
      List.replicate (4 * I.1.numElems) 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    simp [Function.comp_apply, show ¬ (6 + t < 6) by omega]
  have hlhs :
      [1, 1] ++
      (List.finRange 1).map (fun _ : Fin 1 ↦ (1 : ℕ)) ++
      (List.finRange 1).map (fun _ : Fin 1 ↦ (1 : ℕ)) ++
      (List.finRange 1).map (fun _ : Fin 1 ↦ (1 : ℕ)) ++
      (List.finRange 1).map (fun _ : Fin 1 ↦ (1 : ℕ)) ++
      ((List.finRange I.1.numElems).flatMap fun _ ↦
        (List.finRange 1).map (fun _ : Fin 1 ↦ (0 : ℕ))) ++
      ((List.finRange I.1.numElems).flatMap fun _ ↦
        (List.finRange 1).map (fun _ : Fin 1 ↦ (0 : ℕ))) ++
      ((List.finRange I.1.numElems).flatMap fun _ ↦
        (List.finRange 1).map (fun _ : Fin 1 ↦ (0 : ℕ))) ++
      ((List.finRange I.1.numElems).flatMap fun _ ↦
        (List.finRange 1).map (fun _ : Fin 1 ↦ (0 : ℕ))) =
      [1, 1, 1, 1, 1, 1] ++ List.replicate (4 * I.1.numElems) 0 := by
    simp only [h1, h0, flatMap_finRange_const_zero, List.cons_append, List.nil_append,
      List.append_assoc]
    have h4 : 4 * I.1.numElems =
        I.1.numElems + (I.1.numElems + (I.1.numElems + I.1.numElems)) := by omega
    rw [h4, List.replicate_add, List.replicate_add, List.replicate_add]
  rw [List.range_add, List.map_append, List.map_map, hhead, htail]
  exact hlhs

/-- `setCoverToJDPEW` is computable in polynomial time from `encodeSetCoverDecision` to
`encodeJDPEW`. -/
theorem computableInPolyTime_setCoverToJDPEW :
    ComputableInPolyTime encodeSetCoverDecision encodeJDPEW setCoverToJDPEW := by
  have hfst : ComputableInPolyTime encodeSetCoverDecision encodeSetCover Prod.fst :=
    computableInPolyTime_fst encodeSetCover unaryUnit
  have hsnd : ComputableInPolyTime encodeSetCoverDecision unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeSetCover unaryUnit
  have hElems : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numElems) :=
    hfst.comp computableInPolyTime_numElems_setCover
  have hSets : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numSets) :=
    hfst.comp computableInPolyTime_numSets_setCover
  have hBits : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ jdpewInclBits (setCoverToJDPEW I)) :=
    (hfst.comp computableInPolyTime_bits_setCover).of_eq fun _ ↦ rfl
  have hOneU : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun _ ↦ 1) :=
    computableInPolyTime_const encodeSetCoverDecision unaryUnit 1
  have hDims : ComputableInPolyTime encodeSetCoverDecision
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit))
      (fun I ↦ ((I.1.numElems, I.1.numSets), (1, 1))) :=
    (hElems.prodMk hSets).prodMk (hOneU.prodMk hOneU)
  have hParamLen : ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ 6 + 4 * I.1.numElems) :=
    ((computableInPolyTime_const encodeSetCoverDecision unaryUnit 6).prodMk
      (((computableInPolyTime_const encodeSetCoverDecision unaryUnit 4).prodMk hElems).comp
        computableInPolyTime_mul_unary)).comp computableInPolyTime_add_unary
  have hLt6 : ComputableInPolyTime (encodeProdList encodeSetCoverDecision unaryUnit) encodeBool
      (fun q : SetCoverDecisionInstance × ℕ ↦ decide (q.2 < 6)) :=
    ((computableInPolyTime_snd encodeSetCoverDecision unaryUnit).prodMk
      (computableInPolyTime_const _ unaryUnit 6)).comp computableInPolyTime_lt_unary
  have hElem :
      ComputableInPolyTime (encodeProdList encodeSetCoverDecision unaryUnit) encodeBinaryNat
        (fun q : SetCoverDecisionInstance × ℕ ↦ if decide (q.2 < 6) then 1 else 0) :=
    ComputableInPolyTime.ite hLt6
      (computableInPolyTime_const _ encodeBinaryNat 1)
      (computableInPolyTime_const _ encodeBinaryNat 0)
  have hParams : ComputableInPolyTime encodeSetCoverDecision encodeBinaryNatList
      (fun I ↦ jdpewParamNats (setCoverToJDPEW I)) :=
    (hParamLen.build_binaryNatList hElem).of_eq fun I ↦ (jdpewParamNats_setCoverToJDPEW I).symm
  have hTarget : ComputableInPolyTime encodeSetCoverDecision
      (encodeProdList encodeBool (encodeProdList unaryUnit unaryUnit))
      (fun I ↦ (true, (I.2, 1))) :=
    (computableInPolyTime_const encodeSetCoverDecision encodeBool true).prodMk (hsnd.prodMk hOneU)
  have hRaw := (hDims.prodMk hBits).prodMk (hParams.prodMk hTarget)
  rcases computableInPolyTime_iff.mp hRaw with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm
       inputAlphabet := M.inputAlphabet
       outputAlphabet := M.outputAlphabet
       time := M.time
       outputsFun := fun I ↦ M.outputsFun I }⟩

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `jdpewLanguage`. -/
theorem polyTimeManyOneReducible_setCover_jdpew :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeJDPEW setCoverLanguage jdpewLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToJDPEW, computableInPolyTime_setCoverToJDPEW,
      fun I ↦ (setCoverToJDPEW_mem_iff I).symm⟩

/-- Proposition 1 (direct formulation): the rational decision problem `jdpewLanguage` for the
actual `JDPEW` model (uniform advertising cost `θ`, subsystem-coverage constraints, discount
monotonicity, and `HasValidDomain`) is unconditionally $\mathrm{NP}$-hard under the canonical
injective finite-alphabet encoding `encodeJDPEW`. -/
theorem prop1_jdpewLanguage_isNPHard : IsNPHard encodeJDPEW jdpewLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_jdpew)

/-! ### Section 5: Concrete Yes/No Witnesses and Non-Vacuity -/

/-- Concrete yes-instance witness: `setCoverToJDPEW yesWitnessSetCover` belongs to
`jdpewLanguage`. -/
theorem setCoverToJDPEW_yesWitness_mem : setCoverToJDPEW yesWitnessSetCover ∈ jdpewLanguage :=
  (setCoverToJDPEW_mem_iff yesWitnessSetCover).mpr yesWitnessSetCover_mem

/-- Concrete no-instance witness: `setCoverToJDPEW noWitnessSetCover` does not belong to
`jdpewLanguage`. -/
theorem setCoverToJDPEW_noWitness_not_mem : setCoverToJDPEW noWitnessSetCover ∉ jdpewLanguage := by
  rw [setCoverToJDPEW_mem_iff]
  exact noWitnessSetCover_not_mem

/-- Non-vacuity: `jdpewLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_jdpewLanguage :
    ∃ I₁ I₂ : JDPEWDecisionInstance, I₁ ∈ jdpewLanguage ∧ I₂ ∉ jdpewLanguage :=
  ⟨setCoverToJDPEW yesWitnessSetCover, setCoverToJDPEW noWitnessSetCover,
    setCoverToJDPEW_yesWitness_mem, setCoverToJDPEW_noWitness_not_mem⟩

end Papers.arxiv_2501_18203
