module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.AsymptoticPartition
public import Papers.arxiv_2512_24196.MacMahonRatios
public import Papers.arxiv_2512_24196.VertexOperators
public import Papers.arxiv_2512_24196.SymmetricInterlacing

/-!
# Transfer-Matrix Operator Products and Generating Series (`arXiv:2512.24196v2`, Section 4.1)

First half of Section 4.1 (lines 1923–2010) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean axioms
(with the color weight operators and staircase factorizations of lines 1926–2295 in
`StaircaseTransfer.lean`):

1. **Polymorphic tail-stabilizing infinite operator products**: `transferStep`, `transferRangeProd`,
   `infRightTailKet`, `infLeftTailBra`, `biInfTransferExpect`, and ring-homomorphism covariance
   `IsOrderPreservingSeriesHom` over `MvPowerSeries σ ℚ` (`rename`, `expand`, `doubleExpRingHom`).
2. **Combinatorial chain master theorem & restricted pyramid generating series**:
   guarded finiteness of fixed-multidegree slices in $\mathfrak{RP}_\pm(\nu, l)$ and $\mathfrak{P}$,
   `rpcPlusPowerSeries`, `rpcMinusPowerSeries`, `pyramidPowerSeries`, `rpcGenFunPlusL`,
   `rpcGenFunMinusL`, Definition 4.2 (`\label{GF-RPC}`: `rpcGenFunPlus`, `rpcGenFunMinus`), and
   Remark 4.3 (`\label{empty2}`: `remark4_3_rpcGenFun_bot`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open scoped BigOperators
open MvPowerSeries (coeff constantCoeff FormalSeriesField)
open AlgebraicGeometry

/-! ### 1. Polymorphic tail-stabilizing transfer-matrix operator products -/

section PolymorphicTransfer

variable {σ τ : Type*}

/-- Single-color weight operator $Q_g$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
@[expose] noncomputable def z2z2SingleWeight (q : Z2Z2 → MvPowerSeries σ ℚ) (g : Z2Z2) :
    CompEnd (MvPowerSeries σ ℚ) := compWeightOp (q g)
/-- Checkerboard two-color weight operator $Q_{gh}$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
@[expose] noncomputable def z2z2CheckerWeight (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    CompEnd (MvPowerSeries σ ℚ) := compCheckerWeightOp (q g) (q h)
theorem compWeightOp_eq_compCheckerWeightOp (a : MvPowerSeries σ ℚ) :
    compWeightOp a = compCheckerWeightOp a a := by
  ext Ψ μ; rw [compWeightOp_apply, compCheckerWeightOp_apply, ← pow_add,
    evenParityCount_add_oddParityCount]
theorem z2z2SingleWeight_eq_checker (q : Z2Z2 → MvPowerSeries σ ℚ) (g : Z2Z2) :
    z2z2SingleWeight q g = z2z2CheckerWeight q g g := compWeightOp_eq_compCheckerWeightOp (q g)

/-- One transfer step $Q \cdot \Gamma^{\sharp}_{\mathrm{sign}(s)}(1)$ on completed kets:
lowering (`evalLoweringFn`) when `0 ≤ s`, raising (`gammaMinus`/`gammaPrimeMinus`) when `s < 0`. -/
@[expose] noncomputable def transferStep (Q : CompEnd (MvPowerSeries σ ℚ)) (isPrime : Bool) (s : ℤ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries σ ℚ) :=
  if 0 ≤ s then Q (evalLoweringFn (if isPrime then gammaPrimePlus 1 else gammaPlus 1) Ψ)
  else Q ((if isPrime then gammaPrimeMinus 1 else gammaMinus 1) Ψ)
theorem transferStep_of_nonneg (Q : CompEnd (MvPowerSeries σ ℚ)) (isPrime : Bool) {s : ℤ}
    (hs : 0 ≤ s) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    transferStep Q isPrime s Ψ =
      Q (evalLoweringFn (if isPrime then gammaPrimePlus 1 else gammaPlus 1) Ψ) := ite_eq_left hs
theorem transferStep_of_neg (Q : CompEnd (MvPowerSeries σ ℚ)) (isPrime : Bool) {s : ℤ}
    (hs : s < 0) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    transferStep Q isPrime s Ψ = Q ((if isPrime then gammaPrimeMinus 1 else gammaMinus 1) Ψ) :=
  ite_eq_right (not_le.mpr hs)
theorem transferStep_smul (Q : CompEnd (MvPowerSeries σ ℚ)) (isPrime : Bool) (s : ℤ)
    (c : MvPowerSeries σ ℚ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    transferStep Q isPrime s (c • Ψ) = c • transferStep Q isPrime s Ψ := by
  by_cases hs : 0 ≤ s
  · rw [transferStep_of_nonneg _ _ hs, transferStep_of_nonneg _ _ hs,
      evalLoweringFn_smul (Or.inr hΨ), map_smul]
  · rw [transferStep_of_neg _ _ (not_le.mp hs), transferStep_of_neg _ _ (not_le.mp hs)]
    cases isPrime <;> simp [map_smul]

private noncomputable def transferIter
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)
  | 0, Ψ => Ψ | n + 1, Ψ => f a (transferIter f (a + 1) n Ψ)
private lemma transferIter_add
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) (m n : ℕ) (Ψ) :
    transferIter f a (m + n) Ψ = transferIter f a m (transferIter f (a + (m : ℤ)) n Ψ) := by
  induction m generalizing a with
  | zero => simp [transferIter]
  | succ m ih => rw [Nat.succ_add, transferIter, transferIter, ih (a + 1)]; congr 3; omega

/-- Finite ordered product $\overrightarrow{\prod_{t = a}^b} f(t)$ applying $f(a) \circ \cdots \circ
f(b)$ when $a \le b$, and `id` when $b < a$. -/
noncomputable def transferRangeProd
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a b : ℤ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries σ ℚ) :=
  transferIter f a (b - a + 1).toNat Ψ
theorem transferRangeProd_of_gt
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    {a b : ℤ} (h : b < a) (Ψ) : transferRangeProd f a b Ψ = Ψ := by
  rw [transferRangeProd, show (b - a + 1).toNat = 0 by omega, transferIter]
theorem transferRangeProd_self
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) (Ψ) : transferRangeProd f a a Ψ = f a Ψ := by
  rw [transferRangeProd, show (a - a + 1).toNat = 1 by omega, transferIter, transferIter]
theorem transferRangeProd_cons_left
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    {a b : ℤ} (h : a ≤ b) (Ψ) :
    transferRangeProd f a b Ψ = f a (transferRangeProd f (a + 1) b Ψ) := by
  rw [transferRangeProd, transferRangeProd,
    show (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 by omega, transferIter]
theorem transferRangeProd_snoc_right
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    {a b : ℤ} (h : a ≤ b) (Ψ) :
    transferRangeProd f a b Ψ = transferRangeProd f a (b - 1) (f b Ψ) := by
  rw [transferRangeProd, transferRangeProd,
    show (b - a + 1).toNat = (b - 1 - a + 1).toNat + 1 by omega, transferIter_add,
    transferIter, transferIter]; congr 2; omega
theorem transferRangeProd_append
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    {a m b : ℤ} (h1 : a ≤ m + 1) (h2 : m ≤ b) (Ψ) :
    transferRangeProd f a b Ψ = transferRangeProd f a m (transferRangeProd f (m + 1) b Ψ) := by
  rw [transferRangeProd, transferRangeProd, transferRangeProd,
    show (b - a + 1).toNat = (m - a + 1).toNat + (b - (m + 1) + 1).toNat by omega,
    transferIter_add]; congr 2; omega
private lemma transferRangeProd_append_eq
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    {a m₁ m₂ b : ℤ} (hm : m₂ = m₁ + 1) (h1 : a ≤ m₂) (h2 : m₁ ≤ b) (Ψ) :
    transferRangeProd f a m₁ (transferRangeProd f m₂ b Ψ) = transferRangeProd f a b Ψ := by
  subst hm; exact (transferRangeProd_append f h1 h2 Ψ).symm
theorem transferRangeProd_congr
    {f g : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    {a b : ℤ} (hfg : ∀ t : ℤ, a ≤ t → t ≤ b → ∀ Ψ, f t Ψ = g t Ψ) (Ψ) :
    transferRangeProd f a b Ψ = transferRangeProd g a b Ψ := by
  unfold transferRangeProd; generalize hn : (b - a + 1).toNat = n
  have hle : ∀ t : ℤ, a ≤ t → t < a + (n : ℤ) → ∀ Φ, f t Φ = g t Φ := fun t h1 h2 ↦
    hfg t h1 (by omega)
  clear hfg hn b; induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [transferIter, transferIter, hle a le_rfl (by omega),
      ih (a := a + 1) (fun t h1 h2 ↦ hle t (by omega) (by omega))]
theorem transferRangeProd_shift
    (f : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a b c : ℤ) (Ψ) :
    transferRangeProd (fun t ↦ f (t + c)) a b Ψ = transferRangeProd f (a + c) (b + c) Ψ := by
  rw [transferRangeProd, transferRangeProd, show b + c - (a + c) + 1 = b - a + 1 by ring]
  generalize (b - a + 1).toNat = n; induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [transferIter, transferIter, ih (a + 1)]; congr 2; ring
theorem transferRangeProd_const_iterate
    (B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) (n : ℕ) (Ψ) :
    transferRangeProd (fun _ ↦ B) a (a + (n : ℤ) - 1) Ψ = B^[n] Ψ := by
  induction n generalizing a with
  | zero => rw [transferRangeProd_of_gt _ (by omega)]; rfl
  | succ n ih =>
    rw [transferRangeProd_cons_left _ (by omega),
      show a + ((n + 1 : ℕ) : ℤ) - 1 = (a + 1) + (n : ℤ) - 1 by omega,
      ih (a + 1), Function.iterate_succ_apply']

private lemma one_le_card_of_ne_bot {μ : YoungDiagram} (h : μ ≠ ⊥) : 1 ≤ μ.card := by
  have hne : μ.card ≠ 0 := fun hc ↦ h (YoungDiagram.ext (Finset.card_eq_zero.mp hc)); omega
private def stepRel (isPrime : Bool) (lam μ : YoungDiagram) : Prop :=
  if isPrime then lam.IsVerticalStrip μ else lam.InterlacedBy μ
private instance instDecidableStepRel (isPrime : Bool) (lam μ : YoungDiagram) :
    Decidable (stepRel isPrime lam μ) := by unfold stepRel; infer_instance
private lemma stepRel_le {isPrime : Bool} {lam μ : YoungDiagram} (h : stepRel isPrime lam μ) :
    μ ≤ lam := by cases isPrime <;> exact h.le
private lemma stepRel_bot (isPrime : Bool) : stepRel isPrime ⊥ ⊥ := by
  cases isPrime <;> simp [stepRel, YoungDiagram.interlacedBy_iff]
private lemma coeff_mul_eq_zero_lt {f g : MvPowerSeries σ ℚ} {d : σ →₀ ℕ} {a b : ℕ}
    (hab : d.degree < a + b) (hf : ∀ r : σ →₀ ℕ, r.degree < a → coeff r f = 0)
    (hg : ∀ r : σ →₀ ℕ, r.degree < b → coeff r g = 0) : coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    by_cases h : p.1.degree < a <;> [rw [hf p.1 h, zero_mul]; rw [hg p.2 (by omega), mul_zero]]
private lemma coeff_pow_eq_zero_lt {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → coeff d (x ^ n) = 0
  | 0, _, hd => by omega
  | n + 1, _, hd => by
    rw [pow_succ']; exact coeff_mul_eq_zero_lt (a := 1) (b := n) (by omega)
      (fun r hr ↦ by rw [(Finsupp.degree_eq_zero_iff r).mp (by omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hx]) fun _ ↦ coeff_pow_eq_zero_lt hx
private lemma coeff_checkerWeight_eq_zero_lt {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (μ : YoungDiagram) {d : σ →₀ ℕ}
    (hd : d.degree < μ.card) : coeff d (a ^ evenParityCount μ * b ^ oddParityCount μ) = 0 :=
  coeff_mul_eq_zero_lt (a := evenParityCount μ) (b := oddParityCount μ)
    (by have := evenParityCount_add_oddParityCount μ; omega)
    (fun _ ↦ coeff_pow_eq_zero_lt ha) (fun _ ↦ coeff_pow_eq_zero_lt hb)
private lemma coeff_mul_eq_of_eq_below {w f g : MvPowerSeries σ ℚ} {N a : ℕ} {d : σ →₀ ℕ}
    (hw : ∀ r : σ →₀ ℕ, r.degree < a → coeff r w = 0)
    (hfg : ∀ r : σ →₀ ℕ, r.degree < N → coeff r f = coeff r g)
    (hd : d.degree < N + a) : coeff d (w * f) = coeff d (w * g) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
  by_cases ha : p.1.degree < a <;> [rw [hw p.1 ha, zero_mul, zero_mul]; rw [hfg p.2 (by omega)]]
private lemma coeff_evalLoweringFn_unit_eq (isPrime : Bool)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (μ : YoungDiagram) (d : σ →₀ ℕ) :
    coeff d (evalLoweringFn (if isPrime then gammaPrimePlus 1 else gammaPlus 1) Ψ μ) =
      ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
        if stepRel isPrime lam μ then coeff d (Ψ lam) else 0 := by
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d ((if isPrime then gammaPrimePlus 1 else gammaPlus 1)
      (partKet (MvPowerSeries σ ℚ) lam) μ * Ψ lam)) = _
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  cases isPrime <;> simp only [Bool.false_eq_true, ↓reduceIte, gammaPlus_partKet_apply,
    gammaPrimePlus_partKet_apply, stepRel] <;> split_ifs <;> simp
private lemma raising_unit_bot (isPrime : Bool) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    (if isPrime then gammaPrimeMinus 1 else gammaMinus 1) Ψ ⊥ = Ψ ⊥ := by
  cases isPrime
  · have hb : (⊥ : YoungDiagram).InterlacedBy ⊥ := stepRel_bot false
    simp only [Bool.false_eq_true, ↓reduceIte, gammaMinus_apply, YoungDiagram.subdiagrams_bot,
      Finset.filter_singleton, hb, ↓reduceIte, Finset.sum_singleton, one_pow, one_mul]
  · have hb : (⊥ : YoungDiagram).IsVerticalStrip ⊥ := stepRel_bot true
    simp only [↓reduceIte, gammaPrimeMinus_apply, YoungDiagram.subdiagrams_bot,
      Finset.filter_singleton, hb, ↓reduceIte, Finset.sum_singleton, one_pow, one_mul]

/-- Agreement of two completed kets at every partition `μ` and every multidegree `d.degree < N`. -/
@[expose] def KetEqBelow (N : ℕ) (Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)) : Prop :=
  ∀ (μ : YoungDiagram) (d : σ →₀ ℕ), d.degree < N → coeff d (Ψ μ) = coeff d (Φ μ)
/-- Predicate for a raising transfer block stabilizing the vacuum ket in degree. -/
structure IsRaisingBlock
    (B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) : Prop where
  bot_of_bot : ∀ Ψ, Ψ ⊥ = 1 → B Ψ ⊥ = 1
  weightGraded : ∀ Ψ, IsWeightGradedKet (B Ψ)
  step_agree : ∀ {N : ℕ} {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)},
    Ψ ⊥ = 1 → Φ ⊥ = 1 → KetEqBelow N Ψ Φ → KetEqBelow (N + 1) (B Ψ) (B Φ)
theorem IsRaisingBlock.comp
    {A B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hA : IsRaisingBlock A) (hB : IsRaisingBlock B) : IsRaisingBlock (A ∘ B) where
  bot_of_bot Ψ hΨ := hA.bot_of_bot _ (hB.bot_of_bot Ψ hΨ)
  weightGraded Ψ := hA.weightGraded (B Ψ)
  step_agree hΨ hΦ hEq μ d hd := hA.step_agree (hB.bot_of_bot _ hΨ) (hB.bot_of_bot _ hΦ)
    (hB.step_agree hΨ hΦ hEq) μ d (by omega)
private lemma parityCount_bot : evenParityCount ⊥ = 0 ∧ oddParityCount ⊥ = 0 := by
  have h := evenParityCount_add_oddParityCount ⊥; simp [YoungDiagram.card] at h; omega
theorem isRaisingBlock_transferStep_checker {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (isPrime : Bool) {s : ℤ} (hs : s < 0) :
    IsRaisingBlock (transferStep (compCheckerWeightOp a b) isPrime s) where
  bot_of_bot Ψ hΨ := by
    rw [transferStep_of_neg _ _ hs, compCheckerWeightOp_apply, parityCount_bot.1, parityCount_bot.2]
    simp [raising_unit_bot, hΨ]
  weightGraded Ψ := by
    rw [transferStep_of_neg _ _ hs]; exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
  step_agree {N} {Ψ} {Φ} hΨ hΦ hEq μ d hd := by
    rw [transferStep_of_neg _ _ hs, transferStep_of_neg _ _ hs, compCheckerWeightOp_apply,
      compCheckerWeightOp_apply]
    by_cases hμ : μ = ⊥
    · subst hμ; rw [parityCount_bot.1, parityCount_bot.2]; simp [raising_unit_bot, hΨ, hΦ]
    · have := one_le_card_of_ne_bot hμ
      refine coeff_mul_eq_of_eq_below (a := 1)
        (fun r hr ↦ coeff_checkerWeight_eq_zero_lt ha hb μ (by omega)) (fun r hr ↦ ?_) hd
      cases isPrime <;> simp only [Bool.false_eq_true, ↓reduceIte, gammaMinus_apply,
        gammaPrimeMinus_apply, one_pow, one_mul, map_sum] <;>
        exact Finset.sum_congr rfl fun lam _ ↦ hEq lam r hr
theorem isRaisingBlock_transferStep_weight {a : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (isPrime : Bool) {s : ℤ} (hs : s < 0) :
    IsRaisingBlock (transferStep (compWeightOp a) isPrime s) := by
  rw [compWeightOp_eq_compCheckerWeightOp a]
  exact isRaisingBlock_transferStep_checker ha ha isPrime hs

/-- Finite right-tail partial product `R 0 (R 1 (⋯ (R (N - 1) |∅⟩) ⋯))`. -/
noncomputable def rightTailPartial
    (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) :
    ℕ → CompPartFock (MvPowerSeries σ ℚ)
  | 0 => compVacuum (MvPowerSeries σ ℚ) | N + 1 => R 0 (rightTailPartial (fun i ↦ R (i + 1)) N)
/-- Base-case equational lemma `rightTailPartial R 0`. -/
theorem rightTailPartial_zero (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) →
    CompPartFock (MvPowerSeries σ ℚ)) :
    rightTailPartial R 0 = compVacuum (MvPowerSeries σ ℚ) := by rfl
/-- Step equational lemma `rightTailPartial R (N + 1)`. -/
theorem rightTailPartial_succ (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) →
    CompPartFock (MvPowerSeries σ ℚ)) (N : ℕ) :
    rightTailPartial R (N + 1) = R 0 (rightTailPartial (fun i ↦ R (i + 1)) N) := by rfl
private lemma rightTailPartial_bot
    (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (hR : ∀ i, IsRaisingBlock (R i)) : ∀ N : ℕ, rightTailPartial R N ⊥ = 1
  | 0 => by simp [rightTailPartial, compVacuum]
  | N + 1 => (hR 0).bot_of_bot _ (rightTailPartial_bot _ (fun i ↦ hR (i + 1)) N)
private lemma rightTailPartial_step_agree
    (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (hR : ∀ i, IsRaisingBlock (R i)) :
    ∀ N : ℕ, KetEqBelow N (rightTailPartial R N) (rightTailPartial R (N + 1))
  | 0 => fun _ _ hd ↦ by omega
  | N + 1 => (hR 0).step_agree (rightTailPartial_bot _ (fun i ↦ hR (i + 1)) N)
      (rightTailPartial_bot _ (fun i ↦ hR (i + 1)) (N + 1))
      (rightTailPartial_step_agree _ (fun i ↦ hR (i + 1)) N)
private lemma rightTailPartial_eq_below_of_le
    (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (hR : ∀ i, IsRaisingBlock (R i)) {N M : ℕ} (hNM : N ≤ M) :
    KetEqBelow N (rightTailPartial R N) (rightTailPartial R M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro μ d hd
    exact (ih μ d hd).trans (rightTailPartial_step_agree R hR (N + k) μ d (by omega))
/-- Infinite right-tail ket `∏_{i=0}^∞ R_i |∅⟩` via coefficientwise degree stabilization. -/
noncomputable def infRightTailKet
    (R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) := fun μ d ↦ coeff d (rightTailPartial R (d.degree + 1) μ)
theorem coeff_infRightTailKet_eq_of_lt
    {R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hR : ∀ i, IsRaisingBlock (R i)) (μ : YoungDiagram) (d : σ →₀ ℕ) {N : ℕ} (hN : d.degree < N) :
    coeff d (infRightTailKet R μ) = coeff d (rightTailPartial R N μ) :=
  rightTailPartial_eq_below_of_le R hR (by omega) μ d (Nat.lt_succ_self d.degree)
theorem infRightTailKet_bot
    {R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hR : ∀ i, IsRaisingBlock (R i)) : infRightTailKet R ⊥ = 1 := by
  ext d; rw [coeff_infRightTailKet_eq_of_lt hR ⊥ d (Nat.lt_succ_self d.degree),
    rightTailPartial_bot R hR]
theorem isWeightGradedKet_infRightTailKet
    {R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hR : ∀ i, IsRaisingBlock (R i)) : IsWeightGradedKet (infRightTailKet R) := fun μ d hd ↦ by
  rw [coeff_infRightTailKet_eq_of_lt hR μ d (Nat.lt_succ_self d.degree)]
  exact (hR 0).weightGraded _ μ d hd
theorem infRightTailKet_unfold
    {R : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hR : ∀ i, IsRaisingBlock (R i)) :
    R 0 (infRightTailKet (fun i ↦ R (i + 1))) = infRightTailKet R := by
  funext μ; ext d
  exact ((hR 0).step_agree (infRightTailKet_bot (fun i ↦ hR (i + 1)))
    (rightTailPartial_bot _ (fun i ↦ hR (i + 1)) d.degree)
    (fun ξ r hr ↦ coeff_infRightTailKet_eq_of_lt (fun i ↦ hR (i + 1)) ξ r hr) μ d
    (Nat.lt_succ_self d.degree)).trans
    (coeff_infRightTailKet_eq_of_lt hR μ d (Nat.lt_succ_self d.degree)).symm
theorem infRightTailKet_const_fixed
    {B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hB : IsRaisingBlock B) : B (infRightTailKet (fun _ ↦ B)) = infRightTailKet (fun _ ↦ B) :=
  infRightTailKet_unfold (R := fun _ ↦ B) (fun _ ↦ hB)
theorem rightTailPartial_eq_transferRangeProd
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) (N : ℕ) :
    rightTailPartial (fun i ↦ S (a + (i : ℤ))) N =
      transferRangeProd S a (a + (N : ℤ) - 1) (compVacuum (MvPowerSeries σ ℚ)) := by
  induction N generalizing a with
  | zero => rw [rightTailPartial, transferRangeProd_of_gt _ (by omega)]
  | succ N ih =>
    rw [rightTailPartial, Int.ofNat_zero, add_zero,
      transferRangeProd_cons_left S (by omega : a ≤ a + ((N + 1 : ℕ) : ℤ) - 1),
      show a + ((N + 1 : ℕ) : ℤ) - 1 = (a + 1) + (N : ℤ) - 1 by omega, ← ih (a + 1)]
    congr 1; exact congrArg (fun g ↦ rightTailPartial g N) (funext fun i ↦ congrArg S (by omega))

/-- Shifted weight-grading: at `μ ≠ ⊥`, all coefficients of degree `< k + μ.card` vanish. -/
@[expose] def IsShiftedWeightGraded (k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : Prop :=
  ∀ (μ : YoungDiagram) (d : σ →₀ ℕ), μ ≠ ⊥ → d.degree < k + μ.card → coeff d (Ψ μ) = 0
/-- Predicate for a lowering transfer block stabilizing vacuum expectation in degree. -/
structure IsLoweringBlock
    (B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) : Prop where
  bot_agree : ∀ {k : ℕ} {Ψ : CompPartFock (MvPowerSeries σ ℚ)},
    IsShiftedWeightGraded k Ψ → ∀ d : σ →₀ ℕ, d.degree < k + 1 → coeff d (B Ψ ⊥) = coeff d (Ψ ⊥)
  shift_succ : ∀ {k : ℕ} {Ψ : CompPartFock (MvPowerSeries σ ℚ)},
    IsShiftedWeightGraded k Ψ → IsShiftedWeightGraded (k + 1) (B Ψ)
  preserves_eq_below : ∀ {N : ℕ} {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)},
    IsWeightGradedKet Ψ → IsWeightGradedKet Φ → KetEqBelow N Ψ Φ → KetEqBelow N (B Ψ) (B Φ)
  preserves_weightGraded : ∀ {Ψ : CompPartFock (MvPowerSeries σ ℚ)},
    IsWeightGradedKet Ψ → IsWeightGradedKet (B Ψ)
theorem IsLoweringBlock.comp
    {A B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hA : IsLoweringBlock A) (hB : IsLoweringBlock B) : IsLoweringBlock (A ∘ B) where
  bot_agree hΨ d hd := (hA.bot_agree (hB.shift_succ hΨ) d (by omega)).trans (hB.bot_agree hΨ d hd)
  shift_succ hΨ μ d hμ hd := hA.shift_succ (hB.shift_succ hΨ) μ d hμ (by omega)
  preserves_eq_below hΨ hΦ hEq := hA.preserves_eq_below (hB.preserves_weightGraded hΨ)
    (hB.preserves_weightGraded hΦ) (hB.preserves_eq_below hΨ hΦ hEq)
  preserves_weightGraded hΨ := hA.preserves_weightGraded (hB.preserves_weightGraded hΨ)
theorem isLoweringBlock_transferStep_checker {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (isPrime : Bool) {s : ℤ} (hs : 0 ≤ s) :
    IsLoweringBlock (transferStep (compCheckerWeightOp a b) isPrime s) where
  bot_agree {k} {Ψ} hΨ d hd := by
    rw [transferStep_of_nonneg _ _ hs, compCheckerWeightOp_apply, parityCount_bot.1,
      parityCount_bot.2, pow_zero, pow_zero, mul_one, one_mul, coeff_evalLoweringFn_unit_eq]
    rw [Finset.sum_eq_single ⊥]
    · simp [stepRel_bot isPrime]
    · intro lam _ hne; split_ifs
      · have := one_le_card_of_ne_bot hne; exact hΨ lam d hne (by omega)
      · rfl
    · intro hnot; exact absurd (mem_youngDiagramsLeCard.mpr (by simp [YoungDiagram.card])) hnot
  shift_succ {k} {Ψ} hΨ μ d hμ hd := by
    rw [transferStep_of_nonneg _ _ hs, compCheckerWeightOp_apply]
    have := one_le_card_of_ne_bot hμ
    refine coeff_mul_eq_zero_lt (a := μ.card) (b := k + 1) (by omega)
      (fun r hr ↦ coeff_checkerWeight_eq_zero_lt ha hb μ hr) fun r hr ↦ ?_
    rw [coeff_evalLoweringFn_unit_eq]; refine Finset.sum_eq_zero fun lam _ ↦ ?_
    split_ifs with hrel
    · have hle := stepRel_le hrel
      have hlam_ne : lam ≠ ⊥ := fun h0 ↦ hμ (le_bot_iff.mp (h0 ▸ hle))
      have : μ.card ≤ lam.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
      exact hΨ lam r hlam_ne (by omega)
    · rfl
  preserves_eq_below {N} {Ψ} {Φ} _ _ hEq μ d hd := by
    rw [transferStep_of_nonneg _ _ hs, transferStep_of_nonneg _ _ hs, compCheckerWeightOp_apply,
      compCheckerWeightOp_apply]
    refine coeff_mul_eq_of_eq_below (a := 0) (fun _ h ↦ by omega) (fun r hr ↦ ?_) hd
    rw [coeff_evalLoweringFn_unit_eq, coeff_evalLoweringFn_unit_eq]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases hrel : stepRel isPrime lam μ <;> simp [hrel, hEq lam r hr]
  preserves_weightGraded _ := by
    rw [transferStep_of_nonneg _ _ hs]; exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
theorem isLoweringBlock_transferStep_weight {a : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (isPrime : Bool) {s : ℤ} (hs : 0 ≤ s) :
    IsLoweringBlock (transferStep (compWeightOp a) isPrime s) := by
  rw [compWeightOp_eq_compCheckerWeightOp a]
  exact isLoweringBlock_transferStep_checker ha ha isPrime hs

/-- Finite left-tail partial ket `L (N - 1) (⋯ (L 0 Ψ) ⋯)`. -/
noncomputable def leftTailPartialKet
    (L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : ℕ → CompPartFock (MvPowerSeries σ ℚ)
  | 0 => Ψ | N + 1 => L N (leftTailPartialKet L Ψ N)
/-- Base-case equational lemma `leftTailPartialKet L Ψ 0`. -/
theorem leftTailPartialKet_zero (L : ℕ → CompPartFock (MvPowerSeries σ ℚ) →
    CompPartFock (MvPowerSeries σ ℚ)) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    leftTailPartialKet L Ψ 0 = Ψ := by rfl
/-- Step equational lemma `leftTailPartialKet L Ψ (N + 1)`. -/
theorem leftTailPartialKet_succ (L : ℕ → CompPartFock (MvPowerSeries σ ℚ) →
    CompPartFock (MvPowerSeries σ ℚ)) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (N : ℕ) :
    leftTailPartialKet L Ψ (N + 1) = L N (leftTailPartialKet L Ψ N) := by rfl
private lemma isShiftedWeightGraded_leftTailPartialKet
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {Ψ} (hΨ : IsWeightGradedKet Ψ) :
    ∀ N : ℕ, IsShiftedWeightGraded N (leftTailPartialKet L Ψ N)
  | 0 => fun μ d _ hd ↦ hΨ μ d (by omega)
  | N + 1 => (hL N).shift_succ (isShiftedWeightGraded_leftTailPartialKet hL hΨ N)
private lemma coeff_leftTailPartialKet_bot_eq_of_le
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {Ψ} (hΨ : IsWeightGradedKet Ψ) {N M : ℕ} (hNM : N ≤ M)
    {d : σ →₀ ℕ} (hd : d.degree ≤ N) :
    coeff d (leftTailPartialKet L Ψ N ⊥) = coeff d (leftTailPartialKet L Ψ M ⊥) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans <| ((hL (N + k)).bot_agree
      (isShiftedWeightGraded_leftTailPartialKet hL hΨ (N + k)) d (by omega)).symm
/-- Infinite left-tail bra `⟨∅| ∏_{i=0}^∞ L_i` applied to `Ψ` via degree stabilization. -/
noncomputable def infLeftTailBra
    (L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : MvPowerSeries σ ℚ :=
  fun d ↦ coeff d (leftTailPartialKet L Ψ d.degree ⊥)
theorem coeff_infLeftTailBra_eq_of_le
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {Ψ} (hΨ : IsWeightGradedKet Ψ) (d : σ →₀ ℕ) {N : ℕ}
    (hN : d.degree ≤ N) : coeff d (infLeftTailBra L Ψ) = coeff d (leftTailPartialKet L Ψ N ⊥) :=
  coeff_leftTailPartialKet_bot_eq_of_le hL hΨ hN le_rfl
theorem infLeftTailBra_unfold
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {Ψ} (hΨ : IsWeightGradedKet Ψ) :
    infLeftTailBra (fun i ↦ L (i + 1)) (L 0 Ψ) = infLeftTailBra L Ψ := by
  have hshift : ∀ N, leftTailPartialKet (fun i ↦ L (i + 1)) (L 0 Ψ) N =
      leftTailPartialKet L Ψ (N + 1) := fun N ↦ by
    induction N with | zero => rfl | succ N ih => simp only [leftTailPartialKet, ih]
  ext d; rw [coeff_infLeftTailBra_eq_of_le (fun i ↦ hL (i + 1)) ((hL 0).preserves_weightGraded hΨ)
      d le_rfl, hshift d.degree, coeff_infLeftTailBra_eq_of_le hL hΨ d (Nat.le_succ d.degree)]
theorem infLeftTailBra_const_apply
    {B : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hB : IsLoweringBlock B) {Ψ} (hΨ : IsWeightGradedKet Ψ) :
    infLeftTailBra (fun _ ↦ B) (B Ψ) = infLeftTailBra (fun _ ↦ B) Ψ :=
  infLeftTailBra_unfold (L := fun _ ↦ B) (fun _ ↦ hB) hΨ
theorem infLeftTailBra_smul
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) (c : MvPowerSeries σ ℚ) {Ψ} (hΨ : IsWeightGradedKet Ψ)
    (hsmul : ∀ i Φ, IsWeightGradedKet Φ → L i (c • Φ) = c • L i Φ) :
    infLeftTailBra L (c • Ψ) = c * infLeftTailBra L Ψ := by
  have hwg_smul : IsWeightGradedKet (c • Ψ) := fun μ d hd ↦
    coeff_mul_eq_zero_lt (a := 0) (b := μ.card) (by omega)
      (fun _ h ↦ by omega) (fun r hr ↦ hΨ μ r hr)
  have hwg_part : ∀ M, IsWeightGradedKet (leftTailPartialKet L Ψ M) := fun M ↦ by
    induction M with | zero => exact hΨ | succ k hk => exact (hL k).preserves_weightGraded hk
  have hpart : ∀ N, leftTailPartialKet L (c • Ψ) N = c • leftTailPartialKet L Ψ N := fun N ↦ by
    induction N with
    | zero => rfl
    | succ N ih => rw [leftTailPartialKet, leftTailPartialKet, ih, hsmul N _ (hwg_part N)]
  ext d; rw [coeff_infLeftTailBra_eq_of_le hL hwg_smul d le_rfl, hpart d.degree]
  change coeff d (c * leftTailPartialKet L Ψ d.degree ⊥) = coeff d (c * infLeftTailBra L Ψ)
  exact coeff_mul_eq_of_eq_below (N := d.degree + 1) (a := 0) (fun _ h ↦ by omega)
    (fun r hr ↦ (coeff_infLeftTailBra_eq_of_le hL hΨ r (by omega)).symm) (by omega)
theorem leftTailPartialKet_eq_transferRangeProd
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (b : ℤ) (Ψ) (N : ℕ) :
    leftTailPartialKet (fun i ↦ S (b - (i : ℤ))) Ψ N =
      transferRangeProd S (b - (N : ℤ) + 1) b Ψ := by
  induction N with
  | zero => rw [leftTailPartialKet, transferRangeProd_of_gt _ (by omega)]
  | succ N ih =>
    rw [leftTailPartialKet, ih,
      transferRangeProd_cons_left S (by omega : b - ((N + 1 : ℕ) : ℤ) + 1 ≤ b)]
    congr 1; · omega
    · congr 1; omega

/-- Bi-infinite vacuum expectation $\langle \emptyset | \overrightarrow{\prod_{t \in \mathbb{Z}}}
S(t) | \emptyset \rangle$ split at cutoff $T_0 \ge 0$. -/
@[expose] noncomputable def biInfTransferExpect
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (T₀ : ℕ) : MvPowerSeries σ ℚ :=
  infLeftTailBra (fun i ↦ S (-(T₀ : ℤ) - 1 - (i : ℤ)))
    (transferRangeProd S (-(T₀ : ℤ)) (T₀ : ℤ)
      (infRightTailKet (fun i ↦ S ((T₀ : ℤ) + 1 + (i : ℤ)))))
theorem biInfTransferExpect_def
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) (T₀ : ℕ) :
    biInfTransferExpect S T₀ = infLeftTailBra (fun i ↦ S (-(T₀ : ℤ) - 1 - (i : ℤ)))
      (transferRangeProd S (-(T₀ : ℤ)) (T₀ : ℤ)
        (infRightTailKet (fun i ↦ S ((T₀ : ℤ) + 1 + (i : ℤ))))) := rfl
private lemma ketEqBelow_leftTailPartialKet
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {N : ℕ} {Ψ Φ} (hΨ : IsWeightGradedKet Ψ)
    (hΦ : IsWeightGradedKet Φ) (hEq : KetEqBelow N Ψ Φ) :
    ∀ M : ℕ, KetEqBelow N (leftTailPartialKet L Ψ M) (leftTailPartialKet L Φ M)
  | 0 => hEq
  | M + 1 => (hL M).preserves_eq_below
      (by induction M with | zero => exact hΨ | succ k ih => exact (hL k).preserves_weightGraded ih)
      (by induction M with | zero => exact hΦ | succ k ih => exact (hL k).preserves_weightGraded ih)
      (ketEqBelow_leftTailPartialKet hL hΨ hΦ hEq M)
private lemma transferRangeProd_preserves_weightGraded
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hWg : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    (a b : ℤ) {Ψ} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (transferRangeProd S a b Ψ) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
    clear hab; induction k generalizing a with
    | zero => rw [Int.ofNat_zero, add_zero, transferRangeProd_self]; exact hWg a Ψ hΨ
    | succ k ih =>
      rw [transferRangeProd_cons_left S (by omega),
        show a + ((k + 1 : ℕ) : ℤ) = (a + 1) + (k : ℤ) by omega]
      exact hWg a _ (ih (a + 1))
  · rw [transferRangeProd_of_gt S (not_le.mp hab)]; exact hΨ
private lemma ketEqBelow_transferRangeProd
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hS : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S t Ψ) (S t Φ))
    (hWg : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    (a b : ℤ) {N : ℕ} {Ψ Φ} (hΨ : IsWeightGradedKet Ψ) (hΦ : IsWeightGradedKet Φ)
    (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (transferRangeProd S a b Ψ) (transferRangeProd S a b Φ) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
    clear hab; induction k generalizing a with
    | zero => rw [Int.ofNat_zero, add_zero, transferRangeProd_self, transferRangeProd_self]
              exact hS a hΨ hΦ hEq
    | succ k ih =>
      rw [transferRangeProd_cons_left S (a := a) (b := a + ((k + 1 : ℕ) : ℤ)) (by omega),
        transferRangeProd_cons_left S (a := a) (b := a + ((k + 1 : ℕ) : ℤ)) (by omega),
        show a + ((k + 1 : ℕ) : ℤ) = (a + 1) + (k : ℤ) by omega]
      exact hS a (transferRangeProd_preserves_weightGraded hWg _ _ hΨ)
        (transferRangeProd_preserves_weightGraded hWg _ _ hΦ) (ih (a + 1))
  · rw [transferRangeProd_of_gt S (not_le.mp hab), transferRangeProd_of_gt S (not_le.mp hab)]
    exact hEq
theorem transferStep_checker_preserves_eq_below {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (isPrime : Bool) (s : ℤ)
    {N : ℕ} {Ψ Φ} (hΨ : IsWeightGradedKet Ψ) (hΦ : IsWeightGradedKet Φ) (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (transferStep (compCheckerWeightOp a b) isPrime s Ψ)
      (transferStep (compCheckerWeightOp a b) isPrime s Φ) := by
  by_cases hs : 0 ≤ s
  · exact (isLoweringBlock_transferStep_checker ha hb isPrime hs).preserves_eq_below hΨ hΦ hEq
  · intro μ d hd
    rw [transferStep_of_neg _ _ (not_le.mp hs), transferStep_of_neg _ _ (not_le.mp hs),
      compCheckerWeightOp_apply, compCheckerWeightOp_apply]
    refine coeff_mul_eq_of_eq_below (a := 0) (fun _ h ↦ by omega) (fun r hr ↦ ?_) hd
    cases isPrime <;> simp only [Bool.false_eq_true, ↓reduceIte, gammaMinus_apply,
      gammaPrimeMinus_apply, one_pow, one_mul, map_sum] <;>
      exact Finset.sum_congr rfl fun lam _ ↦ hEq lam r hr
private lemma isWeightGradedKet_transferStep_checker {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (isPrime : Bool) (s : ℤ) (Ψ) :
    IsWeightGradedKet (transferStep (compCheckerWeightOp a b) isPrime s Ψ) := by
  by_cases hs : 0 ≤ s
  · rw [transferStep_of_nonneg _ _ hs]; exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
  · rw [transferStep_of_neg _ _ (not_le.mp hs)]
    exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
theorem coeff_biInfTransferExpect_eq_transferRangeProd
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)} {T₀ : ℕ}
    (hL : ∀ t : ℤ, t < -(T₀ : ℤ) → IsLoweringBlock (S t))
    (hR : ∀ t : ℤ, (T₀ : ℤ) < t → IsRaisingBlock (S t))
    (hEqS : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S t Ψ) (S t Φ))
    (hWgS : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    (d : σ →₀ ℕ) {M₁ M₂ : ℕ} (hM₁ : T₀ + d.degree ≤ M₁) (hM₂ : T₀ + d.degree < M₂) :
    coeff d (biInfTransferExpect S T₀) =
      coeff d (transferRangeProd S (-(M₁ : ℤ)) (M₂ : ℤ) (compVacuum (MvPowerSeries σ ℚ)) ⊥) := by
  have hLseq : ∀ i : ℕ, IsLoweringBlock (S (-(T₀ : ℤ) - 1 - (i : ℤ))) := fun i ↦ hL _ (by omega)
  have hRseq : ∀ i : ℕ, IsRaisingBlock (S ((T₀ : ℤ) + 1 + (i : ℤ))) := fun i ↦ hR _ (by omega)
  set K₁ : ℕ := M₁ - T₀; set K₂ : ℕ := M₂ - T₀
  have hWgR := isWeightGradedKet_infRightTailKet hRseq
  have hWgM := transferRangeProd_preserves_weightGraded hWgS (-(T₀ : ℤ)) (T₀ : ℤ) hWgR
  have hWgP : IsWeightGradedKet (rightTailPartial (fun i ↦ S ((T₀ : ℤ) + 1 + (i : ℤ))) K₂) := by
    rw [rightTailPartial_eq_transferRangeProd]
    exact transferRangeProd_preserves_weightGraded hWgS _ _ isWeightGradedKet_compVacuum
  have hEqM := ketEqBelow_transferRangeProd hEqS hWgS (-(T₀ : ℤ)) (T₀ : ℤ) hWgR hWgP
    (N := d.degree + 1) (fun μ r hr ↦ coeff_infRightTailKet_eq_of_lt hRseq μ r (by omega))
  rw [biInfTransferExpect, coeff_infLeftTailBra_eq_of_le (N := K₁) hLseq hWgM d (by omega),
    ketEqBelow_leftTailPartialKet hLseq hWgM
      (transferRangeProd_preserves_weightGraded hWgS _ _ hWgP) hEqM K₁ ⊥ d
      (Nat.lt_succ_self d.degree),
    leftTailPartialKet_eq_transferRangeProd, rightTailPartial_eq_transferRangeProd,
    transferRangeProd_append_eq S rfl (by omega) (by omega),
    transferRangeProd_append_eq S (by omega) (by omega) (by omega),
    show -(T₀ : ℤ) - 1 - (K₁ : ℤ) + 1 = -(M₁ : ℤ) by omega,
    show (T₀ : ℤ) + 1 + (K₂ : ℤ) - 1 = (M₂ : ℤ) by omega]
theorem biInfTransferExpect_congr_cutoff
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)} {T₁ T₂ : ℕ}
    (hL₁ : ∀ t : ℤ, t < -(T₁ : ℤ) → IsLoweringBlock (S t))
    (hR₁ : ∀ t : ℤ, (T₁ : ℤ) < t → IsRaisingBlock (S t))
    (hL₂ : ∀ t : ℤ, t < -(T₂ : ℤ) → IsLoweringBlock (S t))
    (hR₂ : ∀ t : ℤ, (T₂ : ℤ) < t → IsRaisingBlock (S t))
    (hEqS : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S t Ψ) (S t Φ))
    (hWgS : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ)) :
    biInfTransferExpect S T₁ = biInfTransferExpect S T₂ := by
  ext d; let M := max T₁ T₂ + d.degree + 1
  rw [coeff_biInfTransferExpect_eq_transferRangeProd hL₁ hR₁ hEqS hWgS d (M₁ := M) (M₂ := M)
      (by omega) (by omega),
    coeff_biInfTransferExpect_eq_transferRangeProd hL₂ hR₂ hEqS hWgS d (M₁ := M) (M₂ := M)
      (by omega) (by omega)]
/-- Factoring `biInfTransferExpect S T₀` at window `[a, b]` with `p`-periodic left block `BL` below
`a` and `p`-periodic right block `BR` above `b`. -/
theorem biInfTransferExpect_eq_periodic_tails
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)} {T₀ : ℕ}
    (hL : ∀ t : ℤ, t < -(T₀ : ℤ) → IsLoweringBlock (S t))
    (hR : ∀ t : ℤ, (T₀ : ℤ) < t → IsRaisingBlock (S t))
    (hEqS : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S t Ψ) (S t Φ))
    (hWgS : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    {p : ℕ} (hp : 1 ≤ p) {a b : ℤ} (hab : a ≤ b + 1)
    {BL BR : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hBL : IsLoweringBlock BL) (hBR : IsRaisingBlock BR)
    (hBL_eq : ∀ k : ℕ, ∀ Ψ,
      transferRangeProd S (a - (p : ℤ) * ((k + 1 : ℕ) : ℤ)) (a - (p : ℤ) * (k : ℤ) - 1) Ψ = BL Ψ)
    (hBR_eq : ∀ k : ℕ, ∀ Ψ,
      transferRangeProd S (b + 1 + (p : ℤ) * (k : ℤ)) (b + (p : ℤ) * ((k + 1 : ℕ) : ℤ)) Ψ =
        BR Ψ) :
    biInfTransferExpect S T₀ =
      infLeftTailBra (fun _ ↦ BL) (transferRangeProd S a b (infRightTailKet (fun _ ↦ BR))) := by
  have hWgBR := isWeightGradedKet_infRightTailKet (fun _ : ℕ ↦ hBR)
  have hWgMid := transferRangeProd_preserves_weightGraded hWgS a b hWgBR
  have hPartL (K : ℕ) (Ψ) : leftTailPartialKet (fun _ ↦ BL) Ψ K =
      transferRangeProd S (a - (p : ℤ) * (K : ℤ)) (a - 1) Ψ := by
    induction K with
    | zero => rw [leftTailPartialKet, Int.ofNat_zero, mul_zero, sub_zero,
        transferRangeProd_of_gt _ (by omega)]
    | succ K ih =>
      rw [leftTailPartialKet, ih, ← hBL_eq K,
        transferRangeProd_append_eq S (by ring) (by push_cast; nlinarith) (by nlinarith)]
  have hPartR (K : ℕ) : rightTailPartial (fun _ ↦ BR) K =
      transferRangeProd S (b + 1) (b + (p : ℤ) * (K : ℤ)) (compVacuum (MvPowerSeries σ ℚ)) := by
    have hiter : ∀ M, rightTailPartial (fun _ ↦ BR) M =
        BR^[M] (compVacuum (MvPowerSeries σ ℚ)) := fun M ↦ by
      induction M with
      | zero => rfl | succ M ih => rw [rightTailPartial, ih, Function.iterate_succ_apply']
    have hgen : ∀ M Ψ, BR^[M] Ψ = transferRangeProd S (b + 1) (b + (p : ℤ) * (M : ℤ)) Ψ := by
      intro M; induction M with
      | zero => intro Ψ; rw [Function.iterate_zero_apply, Int.ofNat_zero, mul_zero, add_zero,
          transferRangeProd_of_gt _ (by omega)]
      | succ M ih =>
        intro Ψ; rw [Function.iterate_succ_apply, ih (BR Ψ), ← hBR_eq M,
          transferRangeProd_append_eq S (by ring) (by nlinarith) (by push_cast; nlinarith)]
    exact (hiter K).trans (hgen K _)
  ext d; set K : ℕ := T₀ + a.natAbs + b.natAbs + d.degree + 2
  have hpK : (K : ℤ) ≤ (p : ℤ) * (K : ℤ) := by nlinarith
  have ha1 : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
  have hb1 : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by omega
  set M₁ : ℕ := ((p : ℤ) * (K : ℤ) - a).toNat; set M₂ : ℕ := (b + (p : ℤ) * (K : ℤ)).toNat
  have hM1_eq : -(M₁ : ℤ) = a - (p : ℤ) * (K : ℤ) := by omega
  have hM2_eq : (M₂ : ℤ) = b + (p : ℤ) * (K : ℤ) := by omega
  have hWgPR : IsWeightGradedKet (rightTailPartial (fun _ ↦ BR) K) := by
    rw [hPartR]
    exact transferRangeProd_preserves_weightGraded hWgS _ _ isWeightGradedKet_compVacuum
  have hEqR : KetEqBelow (d.degree + 1) (infRightTailKet (fun _ ↦ BR))
      (rightTailPartial (fun _ ↦ BR) K) := fun μ r hr ↦
    coeff_infRightTailKet_eq_of_lt (fun _ ↦ hBR) μ r (by omega)
  rw [coeff_biInfTransferExpect_eq_transferRangeProd hL hR hEqS hWgS d (M₁ := M₁) (M₂ := M₂)
      (by omega) (by omega),
    coeff_infLeftTailBra_eq_of_le (N := K) (fun _ ↦ hBL) hWgMid d (by omega),
    ketEqBelow_leftTailPartialKet (fun _ ↦ hBL) hWgMid
      (transferRangeProd_preserves_weightGraded hWgS a b hWgPR)
      (ketEqBelow_transferRangeProd hEqS hWgS a b hWgBR hWgPR hEqR) K ⊥ d
      (Nat.lt_succ_self d.degree),
    hPartL K, hPartR K, transferRangeProd_append_eq S rfl hab (by omega),
    transferRangeProd_append_eq S (by ring) (by omega) (by omega), hM1_eq, hM2_eq]

/-- Order-preserving ring homomorphisms `MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ` commuting with
`constantCoeff` and degree-`< N` agreement (`id`, `comp`, `rename`, `expand`, `doubleExpRingHom`).
-/
structure IsOrderPreservingSeriesHom (φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ) : Prop where
  map_constantCoeff : ∀ f : MvPowerSeries σ ℚ, constantCoeff (φ f) = constantCoeff f
  map_eq_below : ∀ (N : ℕ) (f g : MvPowerSeries σ ℚ),
    (∀ r : σ →₀ ℕ, r.degree < N → coeff r f = coeff r g) →
    ∀ d : τ →₀ ℕ, d.degree < N → coeff d (φ f) = coeff d (φ g)
theorem isOrderPreservingSeriesHom_id :
    IsOrderPreservingSeriesHom (RingHom.id (MvPowerSeries σ ℚ)) :=
  ⟨fun _ ↦ rfl, fun _ _ _ hfg d hd ↦ hfg d hd⟩
theorem IsOrderPreservingSeriesHom.comp {υ : Type*}
    {ψ : MvPowerSeries τ ℚ →+* MvPowerSeries υ ℚ} {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ}
    (hψ : IsOrderPreservingSeriesHom ψ) (hφ : IsOrderPreservingSeriesHom φ) :
    IsOrderPreservingSeriesHom (ψ.comp φ) :=
  ⟨fun f ↦ by rw [RingHom.comp_apply, hψ.map_constantCoeff, hφ.map_constantCoeff],
   fun N f g hfg ↦ hψ.map_eq_below N (φ f) (φ g) (hφ.map_eq_below N f g hfg)⟩
theorem isOrderPreservingSeriesHom_rename (e : σ ↪ τ) :
    IsOrderPreservingSeriesHom (MvPowerSeries.rename (R := ℚ) e).toRingHom where
  map_constantCoeff f := MvPowerSeries.constantCoeff_rename e f
  map_eq_below N f g hfg d hd := by
    classical by_cases hmem : ∃ r : σ →₀ ℕ, Finsupp.embDomain e r = d
    · rcases hmem with ⟨r, rfl⟩
      have hdeg : r.degree = (Finsupp.embDomain e r).degree := by
        change r.sum (fun _ n ↦ n) = (Finsupp.embDomain e r).sum (fun _ n ↦ n)
        rw [Finsupp.embDomain_eq_mapDomain,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      change coeff _ (MvPowerSeries.rename e f) = coeff _ (MvPowerSeries.rename e g)
      rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
      exact hfg r (by omega)
    · have hnot : ¬∃ r : σ →₀ ℕ, Finsupp.mapDomain e r = d := fun ⟨r, hr⟩ ↦
        hmem ⟨r, by rwa [Finsupp.embDomain_eq_mapDomain]⟩
      change coeff d (MvPowerSeries.rename e f) = coeff d (MvPowerSeries.rename e g)
      rw [MvPowerSeries.coeff_rename_eq_zero e f hnot, MvPowerSeries.coeff_rename_eq_zero e g hnot]
theorem isOrderPreservingSeriesHom_expand (p : ℕ) (hp : p ≠ 0) :
    IsOrderPreservingSeriesHom (MvPowerSeries.expand (σ := σ) (R := ℚ) p hp).toRingHom where
  map_constantCoeff _ := by simp
  map_eq_below N f g hfg d hd := by
    classical by_cases hdvd : ∀ i : σ, p ∣ d i
    · obtain ⟨m, hm⟩ : ∃ m : σ →₀ ℕ, p • m = d :=
        ⟨d.mapRange (· / p) (Nat.zero_div p),
          Finsupp.ext fun i ↦ by simp [Nat.mul_div_cancel' (hdvd i)]⟩
      have hdeg : m.degree ≤ d.degree := by
        rw [← hm, map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp)
      change coeff d (MvPowerSeries.expand p hp f) = coeff d (MvPowerSeries.expand p hp g)
      rw [← hm, MvPowerSeries.coeff_expand_smul, MvPowerSeries.coeff_expand_smul]
      exact hfg m (by omega)
    · push Not at hdvd; obtain ⟨i, hi⟩ := hdvd
      change coeff d (MvPowerSeries.expand p hp f) = coeff d (MvPowerSeries.expand p hp g)
      rw [MvPowerSeries.coeff_expand_of_not_dvd p hp f hi,
        MvPowerSeries.coeff_expand_of_not_dvd p hp g hi]
/-- `MvPowerSeries.doubleExpRingHom σ` ($X_i \mapsto X_{\mathrm{inl}\,i}^2$) is order-preserving. -/
theorem isOrderPreservingSeriesHom_doubleExpRingHom (σ : Type*) :
    IsOrderPreservingSeriesHom (MvPowerSeries.doubleExpRingHom σ).toRingHom :=
  (isOrderPreservingSeriesHom_expand 2 (OfNat.ofNat_ne_zero 2)).comp
    (isOrderPreservingSeriesHom_rename Function.Embedding.inl)

/-- Pointwise application of a ring homomorphism `φ` to a completed ket `Ψ`. -/
@[expose] def mapKet (φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries τ ℚ) := fun μ ↦ φ (Ψ μ)
@[simp] theorem mapKet_apply (φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ) (Ψ) (μ) :
    mapKet φ Ψ μ = φ (Ψ μ) := rfl
@[simp] theorem mapKet_compVacuum (φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ) :
    mapKet φ (compVacuum (MvPowerSeries σ ℚ)) = compVacuum (MvPowerSeries τ ℚ) := by
  funext μ; change φ (compKet _ ⊥ μ) = compKet _ ⊥ μ
  rw [compKet_apply, compKet_apply]; split_ifs <;> simp
theorem mapKet_transferStep_checker {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ}
    (hφ : IsOrderPreservingSeriesHom φ) (a b : MvPowerSeries σ ℚ) (isPrime : Bool) (s : ℤ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    mapKet φ (transferStep (compCheckerWeightOp a b) isPrime s Ψ) =
      transferStep (compCheckerWeightOp (φ a) (φ b)) isPrime s (mapKet φ Ψ) := by
  by_cases hs : 0 ≤ s
  · funext μ
    rw [mapKet_apply, transferStep_of_nonneg _ _ hs, transferStep_of_nonneg _ _ hs,
      compCheckerWeightOp_apply, compCheckerWeightOp_apply, map_mul, map_mul, map_pow, map_pow]
    congr 1; ext d
    let P : MvPowerSeries σ ℚ := ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      if stepRel isPrime lam μ then Ψ lam else 0
    have hEqP : ∀ r : σ →₀ ℕ, r.degree < d.degree + 1 →
        coeff r (evalLoweringFn (if isPrime then gammaPrimePlus 1 else gammaPlus 1) Ψ μ) =
          coeff r P := fun r hr ↦ by
      rw [coeff_evalLoweringFn_unit_eq, map_sum]; simp_rw [apply_ite (coeff r), map_zero]
      refine Finset.sum_subset (fun lam hl ↦ mem_youngDiagramsLeCard.mpr <| by
        have := mem_youngDiagramsLeCard.mp hl; omega) fun lam _ hnot ↦ ?_
      have hcard : μ.card + r.degree < lam.card := not_le.mp (mt mem_youngDiagramsLeCard.mpr hnot)
      split_ifs <;> [exact hΨ lam r (by omega); rfl]
    rw [hφ.map_eq_below (d.degree + 1) _ P hEqP d (Nat.lt_succ_self d.degree)]
    simp only [P, map_sum, coeff_evalLoweringFn_unit_eq]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_; split_ifs <;> simp
  · funext μ
    rw [mapKet_apply, transferStep_of_neg _ _ (not_le.mp hs),
      transferStep_of_neg _ _ (not_le.mp hs), compCheckerWeightOp_apply,
      compCheckerWeightOp_apply, map_mul, map_mul, map_pow, map_pow]
    congr 1; cases isPrime <;> simp [gammaMinus_apply, gammaPrimeMinus_apply, map_sum]
theorem mapKet_transferRangeProd {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ}
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    {S' : ℤ → CompPartFock (MvPowerSeries τ ℚ) → CompPartFock (MvPowerSeries τ ℚ)}
    (hWgS : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    (hComm : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → mapKet φ (S t Ψ) = S' t (mapKet φ Ψ))
    (a b : ℤ) {Ψ} (hΨ : IsWeightGradedKet Ψ) :
    mapKet φ (transferRangeProd S a b Ψ) = transferRangeProd S' a b (mapKet φ Ψ) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
    clear hab; induction k generalizing a with
    | zero => rw [Int.ofNat_zero, add_zero, transferRangeProd_self, transferRangeProd_self]
              exact hComm a Ψ hΨ
    | succ k ih =>
      rw [transferRangeProd_cons_left S (by omega), transferRangeProd_cons_left S' (by omega),
        show a + ((k + 1 : ℕ) : ℤ) = (a + 1) + (k : ℤ) by omega,
        hComm a _ (transferRangeProd_preserves_weightGraded hWgS _ _ hΨ), ih (a + 1)]
  · rw [transferRangeProd_of_gt S (not_le.mp hab), transferRangeProd_of_gt S' (not_le.mp hab)]
theorem map_biInfTransferExpect {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ}
    (hφ : IsOrderPreservingSeriesHom φ)
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    {S' : ℤ → CompPartFock (MvPowerSeries τ ℚ) → CompPartFock (MvPowerSeries τ ℚ)} {T₀ : ℕ}
    (hL : ∀ t : ℤ, t < -(T₀ : ℤ) → IsLoweringBlock (S t))
    (hR : ∀ t : ℤ, (T₀ : ℤ) < t → IsRaisingBlock (S t))
    (hEqS : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S t Ψ) (S t Φ))
    (hWgS : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S t Ψ))
    (hL' : ∀ t : ℤ, t < -(T₀ : ℤ) → IsLoweringBlock (S' t))
    (hR' : ∀ t : ℤ, (T₀ : ℤ) < t → IsRaisingBlock (S' t))
    (hEqS' : ∀ t : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S' t Ψ) (S' t Φ))
    (hWgS' : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S' t Ψ))
    (hComm : ∀ t : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → mapKet φ (S t Ψ) = S' t (mapKet φ Ψ)) :
    φ (biInfTransferExpect S T₀) = biInfTransferExpect S' T₀ := by
  ext d; let M : ℕ := T₀ + d.degree + 1
  have hEq : ∀ r : σ →₀ ℕ, r.degree < d.degree + 1 →
      coeff r (biInfTransferExpect S T₀) =
        coeff r (transferRangeProd S (-(M : ℤ)) (M : ℤ) (compVacuum (MvPowerSeries σ ℚ)) ⊥) :=
    fun r hr ↦ coeff_biInfTransferExpect_eq_transferRangeProd hL hR hEqS hWgS r
      (by dsimp only [M]; omega) (by dsimp only [M]; omega)
  rw [hφ.map_eq_below (d.degree + 1) _ _ hEq d (Nat.lt_succ_self d.degree),
    coeff_biInfTransferExpect_eq_transferRangeProd hL' hR' hEqS' hWgS' d
      (M₁ := M) (M₂ := M) (by dsimp only [M]; omega) (by dsimp only [M]; omega)]
  have hmap := congrArg (fun Ψ ↦ Ψ ⊥)
    (mapKet_transferRangeProd hWgS hComm (-(M : ℤ)) (M : ℤ) isWeightGradedKet_compVacuum)
  rw [mapKet_apply, mapKet_compVacuum] at hmap; rw [hmap]

end PolymorphicTransfer

/-! ### 2. Combinatorial chain-counting theorem & restricted pyramid generating series -/

section ChainCountingAndGenFun

variable {G : Type*}

/-- Signed row (`isPrime = false`) or column (`isPrime = true`) interlacing step relation. -/
@[expose] def signedStepRel (isPrime : Bool) (s : ℤ) (μ lam : YoungDiagram) : Prop :=
  if isPrime then YoungDiagram.SignedColInterlaced s μ lam
  else YoungDiagram.SignedInterlaced s μ lam
private lemma signedStepRel_iff {isPrime : Bool} {s : ℤ} (hs : s = 1 ∨ s = -1)
    {μ lam : YoungDiagram} :
    signedStepRel isPrime s μ lam ↔
      (if 0 ≤ s then stepRel isPrime lam μ else stepRel isPrime μ lam) := by
  rcases hs with rfl | rfl <;> cases isPrime <;>
    simp [signedStepRel, stepRel, YoungDiagram.signedInterlaced_one,
      YoungDiagram.signedInterlaced_neg_one, YoungDiagram.signedColInterlaced_one,
      YoungDiagram.signedColInterlaced_neg_one]

/-- Checkerboard multidegree contribution of a 2D slice `μ` with parity colors `c₀, c₁`. -/
@[expose] noncomputable def checkerFinsupp (c₀ c₁ : G) (μ : YoungDiagram) : G →₀ ℕ :=
  Finsupp.single c₀ (evenParityCount μ) + Finsupp.single c₁ (oddParityCount μ)
theorem degree_checkerFinsupp (c₀ c₁ : G) (μ : YoungDiagram) :
    (checkerFinsupp c₀ c₁ μ).degree = μ.card := by
  rw [checkerFinsupp, map_add, Finsupp.degree_single, Finsupp.degree_single,
    evenParityCount_add_oddParityCount]
theorem checkerFinsupp_bot (c₀ c₁ : G) : checkerFinsupp c₀ c₁ ⊥ = 0 := by
  simp [checkerFinsupp, parityCount_bot.1, parityCount_bot.2]
theorem checkerFinsupp_eq_sum_cells (c₀ c₁ : G) (μ : YoungDiagram) :
    checkerFinsupp c₀ c₁ μ =
      ∑ p ∈ μ.cells, Finsupp.single (if (p.1 + p.2) % 2 = 0 then c₀ else c₁) 1 := by
  classical
  have hdisj : Disjoint (μ.cells.filter fun p ↦ (p.1 + p.2) % 2 = 0)
      (μ.cells.filter fun p ↦ (p.1 + p.2) % 2 = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : μ.cells = (μ.cells.filter fun p ↦ (p.1 + p.2) % 2 = 0) ∪
      (μ.cells.filter fun p ↦ (p.1 + p.2) % 2 = 1) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h : (p.1 + p.2) % 2 = 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have h0 : (∑ p ∈ μ.cells.filter (fun p ↦ (p.1 + p.2) % 2 = 0),
      Finsupp.single (if (p.1 + p.2) % 2 = 0 then c₀ else c₁) (1 : ℕ)) =
      Finsupp.single c₀ (evenParityCount μ) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left (Finset.mem_filter.mp hp).2],
      Finset.sum_const, Finsupp.smul_single, smul_eq_mul, mul_one]
    change _ = Finsupp.single c₀ (μ.cells.filter fun c ↦ c.1 % 2 = c.2 % 2).card
    congr 2; ext p; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have h1 : (∑ p ∈ μ.cells.filter (fun p ↦ (p.1 + p.2) % 2 = 1),
      Finsupp.single (if (p.1 + p.2) % 2 = 0 then c₀ else c₁) (1 : ℕ)) =
      Finsupp.single c₁ (oddParityCount μ) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
        have := (Finset.mem_filter.mp hp).2; rw [ite_eq_right (by omega)],
      Finset.sum_const, Finsupp.smul_single, smul_eq_mul, mul_one]
    change _ = Finsupp.single c₁ (μ.cells.filter fun c ↦ c.1 % 2 ≠ c.2 % 2).card
    congr 2; ext p; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  conv_rhs => rw [hunion, Finset.sum_union hdisj, h0, h1]
  rfl
private lemma checkerWeight_X_eq_monomial (c₀ c₁ : G) (μ : YoungDiagram) :
    (MvPowerSeries.X c₀ : MvPowerSeries G ℚ) ^ evenParityCount μ *
      (MvPowerSeries.X c₁ : MvPowerSeries G ℚ) ^ oddParityCount μ =
      MvPowerSeries.monomial (checkerFinsupp c₀ c₁ μ) 1 := by
  have hpow (g : G) (n : ℕ) : (MvPowerSeries.X g : MvPowerSeries G ℚ) ^ n =
      MvPowerSeries.monomial (Finsupp.single g n) 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
        one_mul, ← Finsupp.single_add]
  rw [hpow, hpow, MvPowerSeries.monomial_mul_monomial, one_mul, checkerFinsupp]
private lemma coeff_monomial_mul_one (e : G →₀ ℕ) (f : MvPowerSeries G ℚ) (d : G →₀ ℕ) :
    coeff d (MvPowerSeries.monomial e (1 : ℚ) * f) = if e ≤ d then coeff (d - e) f else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]; by_cases hle : e ≤ d
  · rw [ite_eq_left hle, Finset.sum_eq_single (e, d - e)]
    · rw [MvPowerSeries.coeff_monomial_same, one_mul]
    · intro p hp hne
      have hp1 : p.1 ≠ e := fun he ↦ hne (Prod.ext he <| by
        have hadd := Finset.mem_antidiagonal.mp hp; rw [he] at hadd
        exact eq_tsub_of_add_eq ((add_comm p.2 e).trans hadd))
      rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) hnot
  · rw [ite_eq_right hle]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp1 : p.1 ≠ e := fun he ↦ hle (by
      have hadd := Finset.mem_antidiagonal.mp hp; rw [he] at hadd; rw [← hadd]; exact le_self_add)
    rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul]

private lemma coeff_transferIter_X_eq_card
    (isPrime : ℤ → Bool) (s : ℤ → ℤ) (hs : ∀ t, s t = 1 ∨ s t = -1) (c₀ c₁ : ℤ → G) :
    ∀ (n : ℕ) (a : ℤ) (μ : YoungDiagram) (d : G →₀ ℕ),
      coeff d (transferIter (fun t ↦ transferStep (compCheckerWeightOp (MvPowerSeries.X (c₀ t))
        (MvPowerSeries.X (c₁ t))) (isPrime t) (s t)) a n (compVacuum (MvPowerSeries G ℚ)) μ) =
      (Nat.card {η : ℤ → YoungDiagram //
        η a = μ ∧ (∀ t : ℤ, t < a ∨ a + (n : ℤ) ≤ t → η t = ⊥) ∧
        (∀ t : ℤ, a ≤ t → t < a + (n : ℤ) → signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) ∧
        (∑ k ∈ Finset.range n, checkerFinsupp (c₀ (a + k)) (c₁ (a + k)) (η (a + k))) = d} : ℚ)
  | 0, a, μ, d => by
    classical
    simp only [transferIter, compVacuum, compKet_apply, Int.ofNat_zero, add_zero,
      Finset.range_zero, Finset.sum_empty]
    by_cases hμd : μ = ⊥ ∧ d = 0
    · rcases hμd with ⟨rfl, rfl⟩
      have huniq : Unique {η : ℤ → YoungDiagram // η a = ⊥ ∧
          (∀ t : ℤ, t < a ∨ a ≤ t → η t = ⊥) ∧
          (∀ t : ℤ, a ≤ t → t < a → signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) ∧
          (0 : G →₀ ℕ) = 0} :=
        ⟨⟨fun _ ↦ ⊥, rfl, fun _ _ ↦ rfl, fun _ h1 h2 ↦ by omega, rfl⟩,
         fun ⟨η, _, hout, _, _⟩ ↦ Subtype.ext (funext fun t ↦ hout t (lt_or_ge t a))⟩
      rw [ite_eq_left rfl, MvPowerSeries.coeff_zero_eq_constantCoeff, map_one,
        Nat.card_unique, Nat.cast_one]
    · have hemp : IsEmpty {η : ℤ → YoungDiagram // η a = μ ∧
          (∀ t : ℤ, t < a ∨ a ≤ t → η t = ⊥) ∧
          (∀ t : ℤ, a ≤ t → t < a → signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) ∧
          (0 : G →₀ ℕ) = d} :=
        ⟨fun ⟨η, ha, hout, _, hd0⟩ ↦ hμd ⟨ha.symm.trans (hout a (Or.inr le_rfl)), hd0.symm⟩⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero]
      by_cases hμ : μ = ⊥
      · subst hμ; rw [ite_eq_left rfl, MvPowerSeries.coeff_one, ite_eq_right fun h ↦ hμd ⟨rfl, h⟩]
      · rw [ite_eq_right hμ, map_zero]
  | n + 1, a, μ, d => by
    classical
    let S := fun t ↦ transferStep (compCheckerWeightOp (MvPowerSeries.X (c₀ t))
      (MvPowerSeries.X (c₁ t))) (isPrime t) (s t)
    let Ψ := transferIter S (a + 1) n (compVacuum (MvPowerSeries G ℚ))
    have hΨwg : IsWeightGradedKet Ψ := by
      cases n with
      | zero => exact isWeightGradedKet_compVacuum
      | succ _ =>
        exact isWeightGradedKet_transferStep_checker (MvPowerSeries.constantCoeff_X _)
          (MvPowerSeries.constantCoeff_X _) (isPrime (a + 1)) (s (a + 1)) _
    let wμ := checkerFinsupp (c₀ a) (c₁ a) μ
    change coeff d (S a Ψ μ) = _
    have hstep : coeff d (S a Ψ μ) = if wμ ≤ d then ∑ lam ∈ youngDiagramsLeCard (d - wμ).degree,
        if signedStepRel (isPrime a) (s a) μ lam then coeff (d - wμ) (Ψ lam) else 0 else 0 := by
      dsimp only [S]; by_cases hsign : 0 ≤ s a
      · rw [transferStep_of_nonneg _ _ hsign, compCheckerWeightOp_apply,
          checkerWeight_X_eq_monomial, coeff_monomial_mul_one]
        by_cases hle : wμ ≤ d
        · rw [ite_eq_left hle, ite_eq_left hle, coeff_evalLoweringFn_unit_eq]
          have hsub : youngDiagramsLeCard (d - wμ).degree ⊆
              youngDiagramsLeCard (μ.card + (d - wμ).degree) := fun lam hl ↦
            mem_youngDiagramsLeCard.mpr (by have := mem_youngDiagramsLeCard.mp hl; omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun lam _ ↦ ?_
            have hiff : signedStepRel (isPrime a) (s a) μ lam ↔ stepRel (isPrime a) lam μ := by
              rw [signedStepRel_iff (hs a), ite_eq_left hsign]
            split_ifs <;> [rfl; tauto; tauto; rfl]
          · intro lam _ hnot
            split_ifs <;> [exact hΨwg lam _ (not_le.mp (mt mem_youngDiagramsLeCard.mpr hnot)); rfl]
        · rw [ite_eq_right hle, ite_eq_right hle]
      · rw [transferStep_of_neg _ _ (not_le.mp hsign), compCheckerWeightOp_apply,
          checkerWeight_X_eq_monomial, coeff_monomial_mul_one]
        by_cases hle : wμ ≤ d
        · rw [ite_eq_left hle, ite_eq_left hle]
          have hsub_eq : coeff (d - wμ) ((if isPrime a then gammaPrimeMinus 1 else gammaMinus 1)
              Ψ μ) = ∑ lam ∈ μ.subdiagrams,
                if stepRel (isPrime a) μ lam then coeff (d - wμ) (Ψ lam) else 0 := by
            cases isPrime a <;>
              simp [gammaMinus_apply, gammaPrimeMinus_apply, stepRel, Finset.sum_filter,
                apply_ite (coeff (d - wμ))]
          rw [hsub_eq]; let U := μ.subdiagrams ∪ youngDiagramsLeCard (d - wμ).degree
          have h1 : (∑ lam ∈ μ.subdiagrams,
              if stepRel (isPrime a) μ lam then coeff (d - wμ) (Ψ lam) else 0) =
              ∑ lam ∈ U, if stepRel (isPrime a) μ lam then coeff (d - wμ) (Ψ lam) else 0 :=
            Finset.sum_subset Finset.subset_union_left fun lam _ hnot ↦
              ite_eq_right fun hr ↦ hnot (YoungDiagram.mem_subdiagrams.mpr (stepRel_le hr))
          have h2 : (∑ lam ∈ youngDiagramsLeCard (d - wμ).degree,
              if stepRel (isPrime a) μ lam then coeff (d - wμ) (Ψ lam) else 0) =
              ∑ lam ∈ U, if stepRel (isPrime a) μ lam then coeff (d - wμ) (Ψ lam) else 0 :=
            Finset.sum_subset Finset.subset_union_right fun lam _ hnot ↦ by
              split_ifs <;>
                [exact hΨwg lam _ (not_le.mp (mt mem_youngDiagramsLeCard.mpr hnot)); rfl]
          rw [h1, ← h2]
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          have hiff : signedStepRel (isPrime a) (s a) μ lam ↔ stepRel (isPrime a) μ lam := by
            rw [signedStepRel_iff (hs a), ite_eq_right hsign]
          split_ifs <;> [rfl; tauto; tauto; rfl]
        · rw [ite_eq_right hle, ite_eq_right hle]
    rw [hstep]
    let Target := {η : ℤ → YoungDiagram //
      η a = μ ∧ (∀ t : ℤ, t < a ∨ a + ((n + 1 : ℕ) : ℤ) ≤ t → η t = ⊥) ∧
      (∀ t : ℤ, a ≤ t → t < a + ((n + 1 : ℕ) : ℤ) →
        signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) ∧
      (∑ k ∈ Finset.range (n + 1), checkerFinsupp (c₀ (a + k)) (c₁ (a + k)) (η (a + k))) = d}
    have hsplit_sum (η : ℤ → YoungDiagram) (ha : η a = μ) :
        (∑ k ∈ Finset.range (n + 1), checkerFinsupp (c₀ (a + k)) (c₁ (a + k)) (η (a + k))) =
          wμ + ∑ k ∈ Finset.range n,
            checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k)) (η (a + 1 + k)) := by
      rw [Finset.sum_range_succ', Int.ofNat_zero, add_zero, ha, add_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show a + ((k + 1 : ℕ) : ℤ) = a + 1 + (k : ℤ) by omega]
    by_cases hle : wμ ≤ d
    · rw [ite_eq_left hle]
      let Sub (lam : YoungDiagram) := {ζ : ℤ → YoungDiagram //
        ζ (a + 1) = lam ∧ (∀ t : ℤ, t < a + 1 ∨ a + 1 + (n : ℤ) ≤ t → ζ t = ⊥) ∧
        (∀ t : ℤ, a + 1 ≤ t → t < a + 1 + (n : ℤ) →
          signedStepRel (isPrime t) (s t) (ζ t) (ζ (t + 1))) ∧
        (∑ k ∈ Finset.range n,
          checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k)) (ζ (a + 1 + k))) = d - wμ}
      have hSub_fin (lam : YoungDiagram) : Finite (Sub lam) := by
        let f : Sub lam → (Fin n → youngDiagramsLeCard (d - wμ).degree) := fun ⟨ζ, _, _, _, hs⟩ i ↦
          ⟨ζ (a + 1 + i.1), mem_youngDiagramsLeCard.mpr <| by
            rw [← degree_checkerFinsupp (c₀ (a + 1 + i.1)) (c₁ (a + 1 + i.1)), ← hs, map_sum]
            exact Finset.single_le_sum
              (f := fun k : ℕ ↦ (checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k))
                (ζ (a + 1 + k))).degree)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr i.2)⟩
        refine Finite.of_injective f fun ⟨ζ₁, _, ho₁, _, _⟩ ⟨ζ₂, _, ho₂, _, _⟩ heq ↦ ?_
        apply Subtype.ext; funext t; change ζ₁ t = ζ₂ t
        by_cases ht : a + 1 ≤ t ∧ t < a + 1 + (n : ℤ)
        · have hi : (t - (a + 1)).toNat < n := by omega
          have h := congrArg (fun g ↦ (g ⟨(t - (a + 1)).toNat, hi⟩).1) heq; dsimp only [f] at h
          rwa [show a + 1 + (((t - (a + 1)).toNat : ℕ) : ℤ) = t by omega] at h
        · rw [ho₁ t (by omega), ho₂ t (by omega)]
      let Sfin := (youngDiagramsLeCard (d - wμ).degree).filter (signedStepRel (isPrime a) (s a) μ)
      have hcard_eq : (∑ lam ∈ youngDiagramsLeCard (d - wμ).degree,
          if signedStepRel (isPrime a) (s a) μ lam then coeff (d - wμ) (Ψ lam) else 0) =
          ∑ lam ∈ Sfin, (Nat.card (Sub lam) : ℚ) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun lam _ ↦
          coeff_transferIter_X_eq_card isPrime s hs c₀ c₁ n (a + 1) lam (d - wμ)
      rw [hcard_eq, ← Nat.cast_sum]; congr 1
      let SubPlain := {ζ : ℤ → YoungDiagram //
        (∀ t : ℤ, t < a + 1 ∨ a + 1 + (n : ℤ) ≤ t → ζ t = ⊥) ∧
        (∀ t : ℤ, a + 1 ≤ t → t < a + 1 + (n : ℤ) →
          signedStepRel (isPrime t) (s t) (ζ t) (ζ (t + 1))) ∧
        (∑ k ∈ Finset.range n,
          checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k)) (ζ (a + 1 + k))) = d - wμ}
      let e : Target ≃ {p : Sfin × SubPlain // p.2.1 (a + 1) = p.1.1} :=
        { toFun := fun ⟨η, hηa, hout, hrel, hsum⟩ ↦ by
            have hsum' : (∑ k ∈ Finset.range n,
                checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k)) (η (a + 1 + k))) = d - wμ := by
              rw [hsplit_sum η hηa] at hsum; exact eq_tsub_of_add_eq ((add_comm _ wμ).trans hsum)
            have hlam_mem : η (a + 1) ∈ Sfin := by
              refine Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr ?_,
                hηa ▸ hrel a le_rfl (by omega)⟩
              cases n with
              | zero => rw [hout (a + 1) (Or.inr (by omega))]; simp [YoungDiagram.card]
              | succ m =>
                rw [← degree_checkerFinsupp (c₀ (a + 1)) (c₁ (a + 1)), ← hsum', map_sum]
                simpa using Finset.single_le_sum (f := fun k : ℕ ↦
                    (checkerFinsupp (c₀ (a + 1 + k)) (c₁ (a + 1 + k)) (η (a + 1 + k))).degree)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos m))
            refine ⟨(⟨η (a + 1), hlam_mem⟩, ⟨fun t ↦ if t = a then ⊥ else η t, ?_, ?_, ?_⟩),
              by dsimp only; rw [ite_eq_right (by omega)]⟩
            · intro t ht; dsimp only; split_ifs with hta
              · rfl
              · exact hout t (by omega)
            · intro t h1 h2; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hrel t (by omega) (by omega)
            · rw [← hsum']
              exact Finset.sum_congr rfl fun k _ ↦ by dsimp only; rw [ite_eq_right (by omega)]
          invFun := fun ⟨(⟨lam, hlam⟩, ⟨ζ, hout, hrel, hsum⟩), hζa⟩ ↦ by
            change ζ (a + 1) = lam at hζa
            let η : ℤ → YoungDiagram := fun t ↦ if t = a then μ else ζ t
            have hηa : η a = μ := ite_eq_left rfl
            refine ⟨η, hηa, ?_, ?_, ?_⟩
            · intro t ht; dsimp only [η]; rw [ite_eq_right (by omega)]; exact hout t (by omega)
            · intro t h1 h2; by_cases hta : t = a
              · subst hta; dsimp only [η]; rw [ite_eq_left rfl, ite_eq_right (by omega), hζa]
                exact (Finset.mem_filter.mp hlam).2
              · dsimp only [η]; rw [ite_eq_right hta, ite_eq_right (by omega)]
                exact hrel t (by omega) (by omega)
            · rw [hsplit_sum η hηa, show (∑ k ∈ Finset.range n, checkerFinsupp (c₀ (a + 1 + k))
                  (c₁ (a + 1 + k)) (η (a + 1 + k))) = d - wμ from by
                rw [← hsum]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  dsimp only [η]; rw [ite_eq_right (by omega)],
                add_tsub_cancel_of_le hle]
          left_inv := fun ⟨η, hηa, _, _, _⟩ ↦ Subtype.ext <| funext fun t ↦ by
            by_cases hta : t = a <;> simp [hta, hηa]
          right_inv := fun ⟨(⟨lam, _⟩, ⟨ζ, hout, _, _⟩), hζa⟩ ↦ by
            change ζ (a + 1) = lam at hζa
            refine Subtype.ext <| Prod.ext (Subtype.ext (by simp [hζa]))
              (Subtype.ext <| funext fun t ↦ ?_)
            by_cases hta : t = a
            · rw [hta]; simp [hout a (Or.inl (by omega))]
            · simp [hta] }
      let e2 : {p : Sfin × SubPlain // p.2.1 (a + 1) = p.1.1} ≃ Σ lam : Sfin, Sub lam.1 :=
        { toFun := fun ⟨(lam, ⟨ζ, ho, hr, hs⟩), hζ⟩ ↦ ⟨lam, ⟨ζ, hζ, ho, hr, hs⟩⟩
          invFun := fun ⟨lam, ⟨ζ, hζ, ho, hr, hs⟩⟩ ↦ ⟨(lam, ⟨ζ, ho, hr, hs⟩), hζ⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfin_all : ∀ x : Sfin, Finite (Sub x.1) := fun x ↦ hSub_fin x.1
      change (∑ lam ∈ Sfin, Nat.card (Sub lam)) = Nat.card Target
      rw [Nat.card_congr (e.trans e2), Nat.card_sigma,
        ← Finset.sum_coe_sort Sfin (fun lam ↦ Nat.card (Sub lam))]
    · rw [ite_eq_right hle]
      have hemp : IsEmpty Target := ⟨fun ⟨η, hηa, _, _, hsum⟩ ↦ hle <| by
        rw [hsplit_sum η hηa] at hsum; rw [← hsum]; exact le_self_add⟩
      change (0 : ℚ) = (Nat.card Target : ℚ)
      rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero]

private lemma chain_support_bound {isPrime : ℤ → Bool} {s : ℤ → ℤ} {T₀ : ℕ}
    (hs : ∀ t, s t = 1 ∨ s t = -1)
    (hL : ∀ t : ℤ, t < -(T₀ : ℤ) → s t = 1) (hR : ∀ t : ℤ, (T₀ : ℤ) < t → s t = -1)
    {η : ℤ → YoungDiagram}
    (hrel : ∀ t : ℤ, signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) {D : ℕ}
    (hsum : ∀ F : Finset ℤ, (∑ t ∈ F, (η t).card) ≤ D) :
    ∀ t : ℤ, t < -((T₀ + D : ℕ) : ℤ) ∨ ((T₀ + D : ℕ) : ℤ) < t → η t = ⊥ := by
  have hmonoL : ∀ t : ℤ, t < -(T₀ : ℤ) → η t ≤ η (t + 1) := fun t ht ↦ by
    have h := (signedStepRel_iff (hs t)).mp (hrel t)
    rw [hL t ht, ite_eq_left (by omega)] at h; exact stepRel_le h
  have hmonoR : ∀ t : ℤ, (T₀ : ℤ) < t → η (t + 1) ≤ η t := fun t ht ↦ by
    have h := (signedStepRel_iff (hs t)).mp (hrel t)
    rw [hR t ht, ite_eq_right (by omega)] at h; exact stepRel_le h
  have hleL : ∀ k : ℕ, ∀ t : ℤ, t + (k : ℤ) ≤ -(T₀ : ℤ) → η t ≤ η (t + k) := fun k ↦ by
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have h1 : η (t + k) ≤ η (t + ((k + 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_add, add_assoc] using hmonoL (t + k) (by omega)
      exact (ih t (by omega)).trans h1
  have hleR : ∀ k : ℕ, ∀ t : ℤ, (T₀ : ℤ) < t → η (t + k) ≤ η t := fun k ↦ by
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have h1 : η (t + ((k + 1 : ℕ) : ℤ)) ≤ η (t + k) := by
        simpa [Nat.cast_add, add_assoc] using hmonoR (t + k) (by omega)
      exact h1.trans (ih t ht)
  intro t ht; by_contra hne; rcases ht with hlt | hgt
  · have hpos : ∀ j ∈ Finset.range (D + 1), 1 ≤ (η (t + j)).card := fun j hj ↦ by
      have := Finset.mem_range.mp hj
      exact one_le_card_of_ne_bot fun h0 ↦ hne (le_bot_iff.mp (h0 ▸ hleL j t (by omega)))
    have hbd := hsum ((Finset.range (D + 1)).image fun j : ℕ ↦ t + (j : ℤ))
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)] at hbd
    have : D + 1 ≤ ∑ j ∈ Finset.range (D + 1), (η (t + j)).card := by
      simpa using Finset.sum_le_sum hpos
    omega
  · have hpos : ∀ j ∈ Finset.range (D + 1), 1 ≤ (η (t - j)).card := fun j hj ↦ by
      have := Finset.mem_range.mp hj
      have hsub : η t ≤ η (t - j) := by simpa [sub_add_cancel] using hleR j (t - j) (by omega)
      exact one_le_card_of_ne_bot fun h0 ↦ hne (le_bot_iff.mp (h0 ▸ hsub))
    have hbd := hsum ((Finset.range (D + 1)).image fun j : ℕ ↦ t - (j : ℤ))
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)] at hbd
    have : D + 1 ≤ ∑ j ∈ Finset.range (D + 1), (η (t - j)).card := by
      simpa using Finset.sum_le_sum hpos
    omega

/-- **Master combinatorial chain-counting theorem** for bi-infinite vertex-operator products. -/
theorem coeff_biInfTransferExpect_X_eq_card
    (isPrime : ℤ → Bool) (s : ℤ → ℤ) (T₀ : ℕ) (hs : ∀ t, s t = 1 ∨ s t = -1)
    (hL : ∀ t : ℤ, t < -(T₀ : ℤ) → s t = 1) (hR : ∀ t : ℤ, (T₀ : ℤ) < t → s t = -1)
    (c₀ c₁ : ℤ → G) (d : G →₀ ℕ) :
    coeff d (biInfTransferExpect
      (fun t ↦ transferStep (compCheckerWeightOp (MvPowerSeries.X (c₀ t))
        (MvPowerSeries.X (c₁ t))) (isPrime t) (s t)) T₀) =
      (Nat.card {η : ℤ → YoungDiagram //
        (∀ t : ℤ, signedStepRel (isPrime t) (s t) (η t) (η (t + 1))) ∧
        (∃ N : ℕ, ∀ t : ℤ, N ≤ t.natAbs → η t = ⊥) ∧
        (∑ᶠ t : ℤ, checkerFinsupp (c₀ t) (c₁ t) (η t)) = d} : ℚ) := by
  classical
  let M : ℕ := T₀ + d.degree + 1
  rw [coeff_biInfTransferExpect_eq_transferRangeProd
      (fun t ht ↦ isLoweringBlock_transferStep_checker (MvPowerSeries.constantCoeff_X _)
        (MvPowerSeries.constantCoeff_X _) (isPrime t) (by rw [hL t ht]; omega))
      (fun t ht ↦ isRaisingBlock_transferStep_checker (MvPowerSeries.constantCoeff_X _)
        (MvPowerSeries.constantCoeff_X _) (isPrime t) (by rw [hR t ht]; omega))
      (fun t ↦ transferStep_checker_preserves_eq_below (MvPowerSeries.constantCoeff_X _)
        (MvPowerSeries.constantCoeff_X _) (isPrime t) (s t))
      (fun t Ψ _ ↦ isWeightGradedKet_transferStep_checker (MvPowerSeries.constantCoeff_X _)
        (MvPowerSeries.constantCoeff_X _) (isPrime t) (s t) Ψ) d
      (M₁ := M) (M₂ := M) (by omega) (by omega),
    transferRangeProd, coeff_transferIter_X_eq_card isPrime s hs c₀ c₁]
  congr 1; set n : ℕ := ((M : ℤ) - (-(M : ℤ)) + 1).toNat
  have hn_eq : (n : ℤ) = 2 * (M : ℤ) + 1 := by omega
  have hsupp_finsum (η : ℤ → YoungDiagram) (hout : ∀ t : ℤ, t < -(M : ℤ) ∨ (M : ℤ) < t → η t = ⊥) :
      (∑ᶠ t : ℤ, checkerFinsupp (c₀ t) (c₁ t) (η t)) =
        ∑ k ∈ Finset.range n, checkerFinsupp (c₀ (-(M : ℤ) + k)) (c₁ (-(M : ℤ) + k))
          (η (-(M : ℤ) + k)) := by
    have hsub : Function.support (fun t : ℤ ↦ checkerFinsupp (c₀ t) (c₁ t) (η t)) ⊆
        (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ) := fun t ht ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
      rw [Function.mem_support, hout t (by omega), checkerFinsupp_bot] at ht; exact ht rfl
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_nbij' (fun t ↦ (t + (M : ℤ)).toNat) (fun k ↦ -(M : ℤ) + (k : ℤ))
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht
                     rw [show -(M : ℤ) + (((t + (M : ℤ)).toNat : ℕ) : ℤ) = t by omega])
  refine Nat.card_congr
    { toFun := fun ⟨η, hbot, hout, hrel, hsum⟩ ↦
        ⟨η, fun t ↦ ?_, ⟨M + 1, fun t ht ↦ hout t (by omega)⟩,
          by rw [hsupp_finsum η (fun t ht ↦ hout t (by omega)), hsum]⟩
      invFun := fun ⟨η, hrel, hev, hsum⟩ ↦ by
        have hsum_le : ∀ F : Finset ℤ, (∑ t ∈ F, (η t).card) ≤ d.degree := fun F ↦ by
          obtain ⟨N, hN⟩ := hev
          have hsub : Function.support (fun t : ℤ ↦ checkerFinsupp (c₀ t) (c₁ t) (η t)) ⊆
              (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun t ht ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
            rw [Function.mem_support, hN t (by omega), checkerFinsupp_bot] at ht; exact ht rfl
          have hdeg : (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (η t).card) = d.degree := by
            rw [← hsum, finsum_eq_sum_of_support_subset _ hsub, map_sum]
            exact Finset.sum_congr rfl fun t _ ↦ (degree_checkerFinsupp _ _ _).symm
          have hF := Finset.sum_le_sum_of_subset (f := fun t ↦ (η t).card)
            (Finset.subset_union_left (s₁ := F) (s₂ := Finset.Icc (-(N : ℤ)) (N : ℤ)))
          have hU : (∑ t ∈ F ∪ Finset.Icc (-(N : ℤ)) (N : ℤ), (η t).card) =
              ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (η t).card :=
            (Finset.sum_subset Finset.subset_union_right fun t _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; rw [hN t (by omega)]; simp [YoungDiagram.card]).symm
          omega
        have hout := chain_support_bound hs hL hR hrel hsum_le
        refine ⟨η, hout (-(M : ℤ)) (Or.inl (by omega)), fun t ht ↦ hout t (by omega),
          fun t _ _ ↦ hrel t, by rw [← hsupp_finsum η (fun t ht ↦ hout t (by omega)), hsum]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  by_cases ht : -(M : ℤ) ≤ t ∧ t < -(M : ℤ) + (n : ℤ)
  · exact hrel t ht.1 ht.2
  · have h1 : η t = ⊥ := hout t (by omega)
    have h2 : η (t + 1) = ⊥ := by
      by_cases heq : t + 1 = -(M : ℤ)
      · rw [heq]; exact hbot
      · exact hout (t + 1) (by omega)
    rw [h1, h2, signedStepRel_iff (hs t)]; split_ifs <;> exact stepRel_bot _

/-- Number of bricks of color `g` in a finite brick configuration `℘`: $|\bm{\wp}|_g$. -/
@[expose] def rpcColorCount (℘ : Finset Brick) (g : Z2Z2) : ℕ :=
  (℘.filter fun b ↦ brickColor b = g).card
theorem rpcColorCount_def (℘ : Finset Brick) (g : Z2Z2) :
    rpcColorCount ℘ g = (℘.filter fun b ↦ brickColor b = g).card := rfl
/-- Color multidegree `Z2Z2 →₀ ℕ` of a finite brick configuration `℘`. -/
@[expose] noncomputable def rpcColorFinsupp (℘ : Finset Brick) : Z2Z2 →₀ ℕ :=
  ∑ b ∈ ℘, Finsupp.single (brickColor b) 1
theorem rpcColorFinsupp_def (℘ : Finset Brick) :
    rpcColorFinsupp ℘ = ∑ b ∈ ℘, Finsupp.single (brickColor b) 1 := rfl
theorem rpcColorFinsupp_apply (℘ : Finset Brick) (g : Z2Z2) :
    rpcColorFinsupp ℘ g = rpcColorCount ℘ g := by
  classical
  rw [rpcColorFinsupp, rpcColorCount]
  induction ℘ using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.filter_insert]
    split_ifs with h <;> simp [h, ha, add_comm]
theorem degree_rpcColorFinsupp (℘ : Finset Brick) : (rpcColorFinsupp ℘).degree = ℘.card := by
  rw [rpcColorFinsupp, map_sum]; simp [Finsupp.degree_single]

private lemma card_rpcClass_eq_sum_slices {S : ℤ → Finset Brick} {η : ℤ → YoungDiagram}
    (℘ : Finset Brick) (idx : Brick → ℤ) (N : ℕ)
    (hS : ∀ k, S k = ℘.filter fun b ↦ idx b = k)
    (hcard : ∀ k, (S k).card = (η k).card) (hN : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) :
    ℘.card = ∑ᶠ k : ℤ, (η k).card := by
  classical
  have hsub : Function.support (fun k : ℤ ↦ (η k).card) ⊆
      (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
    rw [Function.mem_support, hN k (by omega)] at hk; exact hk (by simp [YoungDiagram.card])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hbi : ℘ = (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion S := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_Icc, hS, Finset.mem_filter]
    refine ⟨fun hb ↦ ⟨idx b, ?_, hb, rfl⟩, fun ⟨_, _, hb, _⟩ ↦ hb⟩
    by_contra hnot
    have hpos : 0 < (S (idx b)).card :=
      Finset.card_pos.mpr ⟨b, by rw [hS]; exact Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    rw [hcard, hN (idx b) (by omega)] at hpos; simp [YoungDiagram.card] at hpos
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) S := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun b h₁ h₂ ↦ hne <| by
      rw [hS, Finset.mem_filter] at h₁ h₂; exact h₁.2.symm.trans h₂.2
  conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ ↦ hcard k

private lemma finite_secondType_chains_card_le (ν : YoungDiagram) (D : ℕ) :
    {η : ℤ → YoungDiagram | IsInterlacingSecondType ν η ∧
      (∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) ∧ (∑ᶠ k : ℤ, (η k).card) ≤ D}.Finite := by
  let T₀ : ℕ := max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1
  let B : ℕ := T₀ + D
  let f : {η : ℤ → YoungDiagram // IsInterlacingSecondType ν η ∧
      (∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) ∧ (∑ᶠ k : ℤ, (η k).card) ≤ D} →
      (Fin (2 * B + 1) → youngDiagramsLeCard D) := fun ⟨η, _, hev, hsum⟩ i ↦
    ⟨η (-(B : ℤ) + i.1), mem_youngDiagramsLeCard.mpr <| by
      obtain ⟨N, hN⟩ := hev
      have hsub : Function.support (fun k : ℤ ↦ (η k).card) ⊆
          (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
        rw [Function.mem_support, hN k (by omega)] at hk; exact hk (by simp [YoungDiagram.card])
      rw [finsum_eq_sum_of_support_subset _ hsub] at hsum
      by_cases hmem : -(B : ℤ) + (i.1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans hsum
      · rw [Finset.mem_Icc] at hmem; rw [hN _ (by omega)]; simp [YoungDiagram.card]⟩
  have hfin : Finite {η : ℤ → YoungDiagram // IsInterlacingSecondType ν η ∧
      (∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) ∧ (∑ᶠ k : ℤ, (η k).card) ≤ D} := by
    refine Finite.of_injective f fun ⟨η₁, h2₁, hev₁, hsum₁⟩ ⟨η₂, h2₂, hev₂, hsum₂⟩ heq ↦ ?_
    have hbd (η : ℤ → YoungDiagram) (h2 : IsInterlacingSecondType ν η)
        (hev : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥)
        (hsum : (∑ᶠ k : ℤ, (η k).card) ≤ D) :
        ∀ t : ℤ, t < -(B : ℤ) ∨ (B : ℤ) < t → η (-t) = ⊥ := by
      have hrel : ∀ t : ℤ, signedStepRel (t % 2 = 0) (ν.transpose.edgeSeq t)
          (η (-t)) (η (-(t + 1))) := fun t ↦ by
        rcases Int.even_or_odd' t with ⟨r, rfl | rfl⟩
        · have hev0 : (2 * r) % 2 = 0 := by omega
          have hstep := (h2 (-r)).1
          rw [show -2 * (-r) = 2 * r by omega, show 2 * (-r) = -(2 * r) by omega,
            show -(2 * r) - 1 = -(2 * r + 1) by omega] at hstep
          simpa [signedStepRel, hev0] using hstep
        · have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
          have hstep := (h2 (-r - 1)).2
          rw [show -2 * (-r - 1) - 1 = 2 * r + 1 by omega,
            show 2 * (-r - 1) + 1 = -(2 * r + 1) by omega,
            show 2 * (-r - 1) = -(2 * r + 1 + 1) by omega] at hstep
          simpa [signedStepRel, hodd] using hstep
      refine chain_support_bound (T₀ := T₀) (fun t ↦ ν.transpose.edgeSeq_mem_pair t)
        (fun t ht ↦ ν.transpose.edgeSeq_eq_one_of_lt (by
          have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0); omega))
        (fun t ht ↦ ν.transpose.edgeSeq_eq_neg_one_of_ge (by
          have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0); omega)) hrel fun F ↦ ?_
      obtain ⟨N, hN⟩ := hev
      have hsub : Function.support (fun k : ℤ ↦ (η k).card) ⊆
          (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
        rw [Function.mem_support, hN k (by omega)] at hk; exact hk (by simp [YoungDiagram.card])
      rw [finsum_eq_sum_of_support_subset _ hsub] at hsum
      have hF : (∑ t ∈ F, (η (-t)).card) = ∑ k ∈ F.image Neg.neg, (η k).card :=
        (Finset.sum_image (f := fun k ↦ (η k).card) fun _ _ _ _ h ↦ neg_inj.mp h).symm
      rw [hF]
      calc ∑ k ∈ F.image Neg.neg, (η k).card
          ≤ ∑ k ∈ F.image Neg.neg ∪ Finset.Icc (-(N : ℤ)) (N : ℤ), (η k).card :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (η k).card :=
            (Finset.sum_subset Finset.subset_union_right fun k _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; rw [hN k (by omega)]; simp [YoungDiagram.card]).symm
        _ ≤ D := hsum
    apply Subtype.ext; funext k; change η₁ k = η₂ k
    by_cases hk : -(B : ℤ) ≤ k ∧ k ≤ (B : ℤ)
    · have hi : (k + (B : ℤ)).toNat < 2 * B + 1 := by omega
      have h := congrArg (fun g ↦ (g ⟨(k + (B : ℤ)).toNat, hi⟩).1) heq; dsimp only [f] at h
      rwa [show -(B : ℤ) + (((k + (B : ℤ)).toNat : ℕ) : ℤ) = k by omega] at h
    · have h1 := hbd η₁ h2₁ hev₁ hsum₁ (-k) (by omega)
      have h2 := hbd η₂ h2₂ hev₂ hsum₂ (-k) (by omega)
      simp only [neg_neg] at h1 h2; rw [h1, h2]
  exact Set.finite_coe_iff.mp hfin

/-- Guarded finiteness of fixed-multidegree slice in $\mathfrak{RP}_+(\nu, l)$. -/
theorem finite_rpcClassPlusL_colorFinsupp_eq (ν : YoungDiagram) (l : ℕ) (d : Z2Z2 →₀ ℕ) :
    {℘ : Finset Brick | ℘ ∈ rpcClassPlusL ν l ∧ rpcColorFinsupp ℘ = d}.Finite := by
  have hsub : {℘ : Finset Brick | ℘ ∈ rpcClassPlusL ν l ∧ rpcColorFinsupp ℘ = d} ⊆
      Subtype.val '' ((rpcClassPlusLEquiv ν l).symm ''
        {c : {η : ℤ → YoungDiagram // IsInterlacingSecondType ν η ∧
          ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} | (∑ᶠ k : ℤ, (c.1 k).card) ≤ d.degree}) := by
    intro ℘ ⟨hmem, hd⟩
    refine ⟨⟨℘, hmem⟩, ⟨rpcClassPlusLEquiv ν l ⟨℘, hmem⟩, ?_, Equiv.symm_apply_apply _ _⟩, rfl⟩
    rcases hmem with ⟨π, rfl⟩
    obtain ⟨N, hN⟩ := (rpcClassPlusLEquiv ν l ⟨antiDiagRPCL π ν l, ⟨π, rfl⟩⟩).2.2
    rw [rpcClassPlusLEquiv_apply_antiDiagRPCL] at hN
    rw [Set.mem_ofPred_eq, rpcClassPlusLEquiv_apply_antiDiagRPCL, ← card_rpcClass_eq_sum_slices
        (S := rpcAntiDiagSlice (antiDiagRPCL π ν l)) _ (fun b ↦ (brickPos b).1 + (brickPos b).2.1) N
        (fun _ ↦ rfl) (fun k ↦ by rw [rpcAntiDiagSlice_antiDiagRPCL_eq_map, Finset.card_map]) hN,
      ← degree_rpcColorFinsupp, hd]
  refine (Set.Finite.image Subtype.val <|
    Set.Finite.image (rpcClassPlusLEquiv ν l).symm ?_).subset hsub
  exact ((finite_secondType_chains_card_le ν d.degree).preimage Subtype.val_injective.injOn).subset
    fun c hc ↦ ⟨c.2.1, c.2.2, hc⟩

/-- Guarded finiteness of fixed-multidegree slice in $\mathfrak{RP}_-(\nu, l)$. -/
theorem finite_rpcClassMinusL_colorFinsupp_eq (ν : YoungDiagram) (l : ℕ) (d : Z2Z2 →₀ ℕ) :
    {℘ : Finset Brick | ℘ ∈ rpcClassMinusL ν l ∧ rpcColorFinsupp ℘ = d}.Finite := by
  have hsub : {℘ : Finset Brick | ℘ ∈ rpcClassMinusL ν l ∧ rpcColorFinsupp ℘ = d} ⊆
      Subtype.val '' ((rpcClassMinusLEquiv ν l).symm ''
        {c : {η : ℤ → YoungDiagram // IsInterlacingSecondType ν η ∧
          ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} | (∑ᶠ k : ℤ, (c.1 k).card) ≤ d.degree}) := by
    intro ℘ ⟨hmem, hd⟩
    refine ⟨⟨℘, hmem⟩, ⟨rpcClassMinusLEquiv ν l ⟨℘, hmem⟩, ?_, Equiv.symm_apply_apply _ _⟩, rfl⟩
    rcases hmem with ⟨π, rfl⟩
    obtain ⟨N, hN⟩ := (rpcClassMinusLEquiv ν l ⟨diagRPCL π ν l, ⟨π, rfl⟩⟩).2.2
    rw [rpcClassMinusLEquiv_apply_diagRPCL] at hN
    rw [Set.mem_ofPred_eq, rpcClassMinusLEquiv_apply_diagRPCL, ← card_rpcClass_eq_sum_slices
        (S := rpcDiagSlice (diagRPCL π ν l)) _ (fun b ↦ (brickPos b).1 - (brickPos b).2.1) N
        (fun _ ↦ rfl) (fun k ↦ by rw [rpcDiagSlice_diagRPCL_eq_map, Finset.card_map]) hN,
      ← degree_rpcColorFinsupp, hd]
  refine (Set.Finite.image Subtype.val <|
    Set.Finite.image (rpcClassMinusLEquiv ν l).symm ?_).subset hsub
  exact ((finite_secondType_chains_card_le ν d.degree).preimage Subtype.val_injective.injOn).subset
    fun c hc ↦ ⟨c.2.1, c.2.2, hc⟩

/-- Guarded finiteness of fixed-multidegree slice in $\mathfrak{P}$. -/
theorem finite_pyramidPartition_colorFinsupp_eq (d : Z2Z2 →₀ ℕ) :
    {π : PyramidPartition | rpcColorFinsupp π.bricks = d}.Finite :=
  ((finite_rpcClassPlusL_colorFinsupp_eq ⊥ 0 d).preimage (f := PyramidPartition.bricks)
    fun _ _ _ _ h ↦ PyramidPartition.ext h).subset fun π hπ ↦
      ⟨by change π.bricks ∈ rpcClassPlus ⊥; rw [rpcClassPlus_bot]; exact ⟨π, rfl⟩, hπ⟩
/-- Formal power series of $\mathfrak{RP}_+(\nu, l)$ in `MvPowerSeries Z2Z2 ℚ`. -/
noncomputable def rpcPlusPowerSeries (ν : YoungDiagram) (l : ℕ) : MvPowerSeries Z2Z2 ℚ :=
  fun d ↦ ((finite_rpcClassPlusL_colorFinsupp_eq ν l d).toFinset.card : ℚ)
/-- Formal power series of $\mathfrak{RP}_-(\nu, l)$ in `MvPowerSeries Z2Z2 ℚ`. -/
noncomputable def rpcMinusPowerSeries (ν : YoungDiagram) (l : ℕ) : MvPowerSeries Z2Z2 ℚ :=
  fun d ↦ ((finite_rpcClassMinusL_colorFinsupp_eq ν l d).toFinset.card : ℚ)
/-- Formal power series of all pyramid partitions $\mathfrak{P}$ in `MvPowerSeries Z2Z2 ℚ`. -/
noncomputable def pyramidPowerSeries : MvPowerSeries Z2Z2 ℚ :=
  fun d ↦ ((finite_pyramidPartition_colorFinsupp_eq d).toFinset.card : ℚ)
/-- Generating function $Z_{\mathfrak{RP}_+(\nu, l)}$ (Remark 4.5) in `FormalSeriesField Z2Z2`. -/
@[expose] noncomputable def rpcGenFunPlusL (ν : YoungDiagram) (l : ℕ) : FormalSeriesField Z2Z2 :=
  algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (rpcPlusPowerSeries ν l)
theorem rpcGenFunPlusL_def (ν : YoungDiagram) (l : ℕ) : rpcGenFunPlusL ν l =
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (rpcPlusPowerSeries ν l) := rfl
/-- Generating function $Z_{\mathfrak{RP}_-(\nu, l)}$ (Remark 4.5) in `FormalSeriesField Z2Z2`. -/
@[expose] noncomputable def rpcGenFunMinusL (ν : YoungDiagram) (l : ℕ) : FormalSeriesField Z2Z2 :=
  algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (rpcMinusPowerSeries ν l)
theorem rpcGenFunMinusL_def (ν : YoungDiagram) (l : ℕ) : rpcGenFunMinusL ν l =
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (rpcMinusPowerSeries ν l) := rfl
/-- **Definition 4.2**:
$Z_{\mathfrak{RP}_+(\nu)} = Z_{\mathfrak{RP}_+(\nu, 0)}$. -/
@[expose] noncomputable def rpcGenFunPlus (ν : YoungDiagram) : FormalSeriesField Z2Z2 :=
  rpcGenFunPlusL ν 0
theorem rpcGenFunPlus_def (ν : YoungDiagram) : rpcGenFunPlus ν = rpcGenFunPlusL ν 0 := rfl
/-- **Definition 4.2**:
$Z_{\mathfrak{RP}_-(\nu)} = Z_{\mathfrak{RP}_-(\nu, 0)}$. -/
@[expose] noncomputable def rpcGenFunMinus (ν : YoungDiagram) : FormalSeriesField Z2Z2 :=
  rpcGenFunMinusL ν 0
theorem rpcGenFunMinus_def (ν : YoungDiagram) : rpcGenFunMinus ν = rpcGenFunMinusL ν 0 := rfl
/-- Pyramid-partition generating function $Z_{\mathfrak{P}} = Z_{\mathrm{pyramid}}$. -/
@[expose] noncomputable def pyramidGenFun : FormalSeriesField Z2Z2 :=
  algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) pyramidPowerSeries
theorem pyramidGenFun_def : pyramidGenFun =
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) pyramidPowerSeries := rfl
private lemma finite_toFinset_card_eq_natCard {α : Type*} {p : α → Prop}
    (hs : {x : α | p x}.Finite) : hs.toFinset.card = Nat.card {x : α // p x} := by
  let _ : Fintype {x : α | p x} := hs.fintype
  have h1 : hs.toFinset.card = Nat.card {x : α | p x} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; exact congrArg Finset.card (by ext x; simp)
  exact h1.trans (Nat.card_congr (Equiv.refl _))
theorem coeff_rpcPlusPowerSeries (ν : YoungDiagram) (l : ℕ) (d : Z2Z2 →₀ ℕ) :
    coeff d (rpcPlusPowerSeries ν l) =
      (Nat.card {℘ : Finset Brick // ℘ ∈ rpcClassPlusL ν l ∧ rpcColorFinsupp ℘ = d} : ℚ) :=
  congrArg Nat.cast (finite_toFinset_card_eq_natCard _)
theorem coeff_rpcMinusPowerSeries (ν : YoungDiagram) (l : ℕ) (d : Z2Z2 →₀ ℕ) :
    coeff d (rpcMinusPowerSeries ν l) =
      (Nat.card {℘ : Finset Brick // ℘ ∈ rpcClassMinusL ν l ∧ rpcColorFinsupp ℘ = d} : ℚ) :=
  congrArg Nat.cast (finite_toFinset_card_eq_natCard _)
theorem coeff_pyramidPowerSeries (d : Z2Z2 →₀ ℕ) : coeff d pyramidPowerSeries =
    (Nat.card {π : PyramidPartition // rpcColorFinsupp π.bricks = d} : ℚ) :=
  congrArg Nat.cast (finite_toFinset_card_eq_natCard _)
/-- **Remark 4.3**: $Z_{\mathfrak{RP}_+(\emptyset)} = Z_{\mathfrak{P}}$ and
$Z_{\mathfrak{RP}_-(\emptyset)} = Z_{\mathfrak{P}}$. -/
theorem remark4_3_rpcGenFun_bot :
    rpcGenFunPlus ⊥ = pyramidGenFun ∧ rpcGenFunMinus ⊥ = pyramidGenFun := by
  have hbij (S : Set (Finset Brick)) (hS : S = Set.range PyramidPartition.bricks) (d : Z2Z2 →₀ ℕ) :
      Nat.card {℘ : Finset Brick // ℘ ∈ S ∧ rpcColorFinsupp ℘ = d} =
        Nat.card {π : PyramidPartition // rpcColorFinsupp π.bricks = d} :=
    Nat.card_congr
      { toFun := fun ⟨℘, hmem, hd⟩ ↦
          have hex : ∃ π : PyramidPartition, π.bricks = ℘ := by rwa [hS] at hmem
          ⟨hex.choose, by rw [hex.choose_spec, hd]⟩
        invFun := fun ⟨π, hd⟩ ↦ ⟨π.bricks, hS ▸ ⟨π, rfl⟩, hd⟩
        left_inv := fun ⟨℘, hmem, _⟩ ↦
          Subtype.ext ((by rwa [hS] at hmem : ∃ π : PyramidPartition, π.bricks = ℘).choose_spec)
        right_inv := fun ⟨π, _⟩ ↦ Subtype.ext <| PyramidPartition.ext
          ((⟨π, rfl⟩ : ∃ π' : PyramidPartition, π'.bricks = π.bricks).choose_spec) }
  refine ⟨(by
    rw [rpcGenFunPlus, rpcGenFunPlusL, pyramidGenFun]
    congr 1
    ext d
    rw [coeff_rpcPlusPowerSeries, coeff_pyramidPowerSeries, hbij _ rpcClassPlus_bot d]), (by
    rw [rpcGenFunMinus, rpcGenFunMinusL, pyramidGenFun]
    congr 1
    ext d
    rw [coeff_rpcMinusPowerSeries, coeff_pyramidPowerSeries, hbij _ rpcClassMinus_bot d])⟩
end ChainCountingAndGenFun
end Papers.arxiv_2512_24196
