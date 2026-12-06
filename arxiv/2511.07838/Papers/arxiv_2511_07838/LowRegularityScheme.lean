module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.NormalFormExpansion
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Regularity Normal-Form Schemes (`main_theorem` and Regularity-Adaptive Specialization)

This module formalizes Section 5 Theorem `main_theorem` (`\eqref{main_formula_theorem}` and
`\eqref{local_error_scheme}`–`\eqref{local_error}`) of `arXiv:2511.07838` under standard Lean
axioms, together with its regularity-adaptive specialization `adaptApproxTreeOsc`.

## Main declarations

- `psiValCoeffBound`, `norm_psiVal_false_le`: sharp monomial-degree bound on $\Psi_{m,0}(w)(t)$.
- `approxTreeOscExp`, `approxForestOscExp`, `approxTreeOsc`, `approxForestOsc`, `treeAmpBound`,
  `localErrConst`, `localErrConstForest`, `norm_treeOsc_sub_approxTreeOsc_le`,
  `norm_forestOsc_sub_approxForestOsc_le`: Theorem `main_theorem` (`\eqref{main_formula_theorem}`
  and `\eqref{local_error_scheme}`–`\eqref{local_error}`).
- `adaptApproxTreeOscExp`, `adaptApproxTreeOsc`, `adaptLocalErrConst`,
  `norm_treeOsc_sub_adaptApproxTreeOsc_le`: regularity-adaptive specialization.

## Source correspondence

- Theorem `main_theorem` (`arXiv:2511.07838`, Section 5, `\eqref{main_formula_theorem}`–
  `\eqref{local_error}`): `approxTreeOscExp`, `approxTreeOsc`, `localErrConst`,
  `norm_treeOsc_sub_approxTreeOsc_le`, `norm_treeOsc_sub_adaptApproxTreeOsc_le`.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Theorem `main_theorem` (`approxTreeOscExp`, `approxTreeOsc`, `localErrConst`) -/

/-- Time-independent bound on $\|\Psi_{m,0}(w)(t)\| / |t|^m$ derived from
`psiVal_eq_sum_validTrajs`. -/
noncomputable def psiValCoeffBound {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (w : Word ι) : ℝ := by
  classical
  exact if w = [] then 0
    else ((m.factorial : ℝ)⁻¹) *
      ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
        ‖trajProd domSplit lowSplit μ w pq.1 pq.2‖

theorem psiValCoeffBound_def {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (w : Word ι) :
    psiValCoeffBound domSplit lowSplit μ r m w = by
      classical
      exact if w = [] then 0
        else ((m.factorial : ℝ)⁻¹) *
          ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
            ‖trajProd domSplit lowSplit μ w pq.1 pq.2‖ := by rfl

theorem psiValCoeffBound_nonneg {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (w : Word ι) : 0 ≤ psiValCoeffBound domSplit lowSplit μ r m w := by
  classical
  rw [psiValCoeffBound_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Sharp monomial-degree bound $\|\Psi_{m,0}(w)(t)\| \le |t|^m \cdot
\mathrm{psiValCoeffBound}(r, m, w)$. -/
theorem norm_psiVal_false_le {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (w : Word ι) (t : ℝ) :
    ‖psiVal domSplit lowSplit μ r m false w t‖ ≤
      |t| ^ m * psiValCoeffBound domSplit lowSplit μ r m w := by
  classical
  by_cases hw : w = []
  · subst hw; simp [psiValCoeffBound_def]
  · rw [psiVal_eq_sum_validTrajs domSplit lowSplit μ r m false hw t, psiValCoeffBound_def,
      ite_eq_right hw, norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    have hsum :
        ‖∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
            trajProd domSplit lowSplit μ w pq.1 pq.2 *
              (Complex.exp (Complex.I * (t : ℂ) * (domSplit w (trajWeights pq.1 pq.2) : ℂ)) -
                if false ∧ m = 0 then 1 else 0)‖ ≤
          ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
            ‖trajProd domSplit lowSplit μ w pq.1 pq.2‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by simp [norm_exp_I_mul_real])
    calc
      |t| ^ m / (m.factorial : ℝ) *
          ‖∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m), _‖
        ≤ |t| ^ m / (m.factorial : ℝ) *
            ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
              ‖trajProd domSplit lowSplit μ w pq.1 pq.2‖ :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = |t| ^ m * (((m.factorial : ℝ)⁻¹) *
            ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
              ‖trajProd domSplit lowSplit μ w pq.1 pq.2‖) := by ring

private lemma multiset_mul_sum (a : ℝ) (s : Multiset ℝ) : a * s.sum = (s.map (a * ·)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [mul_add, ih]

section MainTheoremSection

variable {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
  (domSplit lowSplit : ℕ → Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)

/-- Recursive low-regularity exponential-polynomial approximation $\Pi^{n,r} T \in \mathcal{C}$
from Theorem `main_theorem` (`\eqref{main_formula_theorem}`), parameterized by an order-indexed
splitting family `(domSplit, lowSplit)`. -/
noncomputable def approxTreeOscExp (r : ℕ) (T : DecTree ι) : ExpPoly := by
  classical
  exact match T.rootLabel.1 with
  | .t1 =>
      expBasis 0 (ω T.rootLabel T.rootFreq) *
        (T.children.attach.map fun c ↦ approxTreeOscExp r c.1).prod
  | .t2 =>
      if hord : treeOrd T ≤ r then
        let rT := r - treeOrd T
        let u := forestWordToFinsupp
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))
        psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT 0 true (arbo (treeBasis T)) -
          psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT 0 false (arbo (treeBasis T)) +
        ∑ m ∈ Finset.range (r + 1),
          u.sum fun q c ↦
            if hsz : ∀ U ∈ q.1, U.size < T.size then
              c • (truncExpPoly (r - m)
                  ((q.1.attach.map fun U ↦ approxTreeOscExp (r - m) U.1).prod) *
                psiExpPoly (domSplit rT) (lowSplit rT) μ rT m false q.2)
            else 0
      else 0
termination_by T.size
decreasing_by
  · exact DecTree.size_lt_of_mem_children c.2
  · exact hsz U.1 U.2

/-- Multiplicative forest extension $\Pi^{n,r} F = \prod_{T \in F} \Pi^{n,r} T \in \mathcal{C}$. -/
noncomputable def approxForestOscExp (r : ℕ) (F : Forest ι) : ExpPoly :=
  (F.map (approxTreeOscExp ω domSplit lowSplit μ r)).prod

theorem approxForestOscExp_def (r : ℕ) (F : Forest ι) :
    approxForestOscExp ω domSplit lowSplit μ r F =
      (F.map (approxTreeOscExp ω domSplit lowSplit μ r)).prod := by rfl

@[simp] theorem approxForestOscExp_zero (r : ℕ) :
    approxForestOscExp ω domSplit lowSplit μ r (0 : Forest ι) = 1 := by
  simp [approxForestOscExp_def]

@[simp] theorem approxForestOscExp_singleton (r : ℕ) (T : DecTree ι) :
    approxForestOscExp ω domSplit lowSplit μ r ({T} : Forest ι) =
      approxTreeOscExp ω domSplit lowSplit μ r T := by simp [approxForestOscExp_def]

@[simp] theorem approxForestOscExp_add (r : ℕ) (F₁ F₂ : Forest ι) :
    approxForestOscExp ω domSplit lowSplit μ r (F₁ + F₂) =
      approxForestOscExp ω domSplit lowSplit μ r F₁ *
        approxForestOscExp ω domSplit lowSplit μ r F₂ := by simp [approxForestOscExp_def]

private lemma multiset_attach_map_eq {α β : Type*} (s : Multiset α) (f : α → β) :
    (s.attach.map fun x ↦ f x.1) = s.map f := by
  have h : (s.attach.map fun x ↦ f x.1) = (s.attach.map Subtype.val).map f := by
    rw [Multiset.map_map]; rfl
  rw [h, Multiset.attach_map_val]

theorem approxTreeOscExp_plantT1 (r : ℕ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    approxTreeOscExp ω domSplit lowSplit μ r (plantT1 p k F) =
      expBasis 0 (ω (.t1, p) k) * approxForestOscExp ω domSplit lowSplit μ r F := by
  conv_lhs => unfold approxTreeOscExp
  simp only [plantT1_def, DecTree.rootLabel_plant, DecTree.rootFreq_plant, DecTree.children_plant,
    multiset_attach_map_eq, approxForestOscExp_def]

theorem approxTreeOscExp_t2_of_lt {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hlt : r < treeOrd T) :
    approxTreeOscExp ω domSplit lowSplit μ r T = 0 := by
  conv_lhs => unfold approxTreeOscExp
  rw [ht2, dite_eq_right (by omega)]

/-- Clean recursive formula `\eqref{main_formula_theorem}` for `approxTreeOscExp` on any
$\mathfrak{t}_2$-rooted tree $T$ with $|T|_{\mathrm{ord}} \le r$. -/
theorem approxTreeOscExp_t2_eq {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hord : treeOrd T ≤ r) :
    let rT := r - treeOrd T
    approxTreeOscExp ω domSplit lowSplit μ r T =
      psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT 0 true (arbo (treeBasis T)) -
        psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT 0 false (arbo (treeBasis T)) +
      ∑ m ∈ Finset.range (r + 1),
        evalForestWordExpPoly
          (liftForestLin fun F ↦
            truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F))
          (psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT m false)
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T))) := by
  intro rT
  conv_lhs => unfold approxTreeOscExp
  rw [ht2, dite_eq_left hord]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [evalForestWordExpPoly_eq_sum]
  refine Finsupp.sum_congr fun q hq ↦ ?_
  rw [dite_eq_left (reducedDeltaBCK_t2_support_size_lt ht2 hq), multiset_attach_map_eq,
    ← approxForestOscExp_def, liftForestLin_forestBasis, psiExpPolyLin_wordBasis]

/-- Evaluated low-regularity approximation $(\Pi^{n,r} T)(t) \in \mathbb{C}$. -/
noncomputable def approxTreeOsc (r : ℕ) (T : DecTree ι) (t : ℝ) : ℂ :=
  evalExpPoly t (approxTreeOscExp ω domSplit lowSplit μ r T)

theorem approxTreeOsc_def (r : ℕ) (T : DecTree ι) (t : ℝ) :
    approxTreeOsc ω domSplit lowSplit μ r T t =
      evalExpPoly t (approxTreeOscExp ω domSplit lowSplit μ r T) := by rfl

/-- Evaluated multiplicative forest approximation $(\Pi^{n,r} F)(t) \in \mathbb{C}$. -/
noncomputable def approxForestOsc (r : ℕ) (F : Forest ι) (t : ℝ) : ℂ :=
  evalExpPoly t (approxForestOscExp ω domSplit lowSplit μ r F)

theorem approxForestOsc_def (r : ℕ) (F : Forest ι) (t : ℝ) :
    approxForestOsc ω domSplit lowSplit μ r F t =
      evalExpPoly t (approxForestOscExp ω domSplit lowSplit μ r F) := by rfl

@[simp] theorem approxForestOsc_zero (r : ℕ) (t : ℝ) :
    approxForestOsc ω domSplit lowSplit μ r (0 : Forest ι) t = 1 := by simp [approxForestOsc_def]

@[simp] theorem approxForestOsc_singleton (r : ℕ) (T : DecTree ι) (t : ℝ) :
    approxForestOsc ω domSplit lowSplit μ r ({T} : Forest ι) t =
      approxTreeOsc ω domSplit lowSplit μ r T t := by simp [approxForestOsc_def, approxTreeOsc_def]

@[simp] theorem approxForestOsc_add (r : ℕ) (F₁ F₂ : Forest ι) (t : ℝ) :
    approxForestOsc ω domSplit lowSplit μ r (F₁ + F₂) t =
      approxForestOsc ω domSplit lowSplit μ r F₁ t *
        approxForestOsc ω domSplit lowSplit μ r F₂ t := by simp [approxForestOsc_def]

theorem approxTreeOsc_plantT1 (r : ℕ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) (t : ℝ) :
    approxTreeOsc ω domSplit lowSplit μ r (plantT1 p k F) t =
      Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, p) k : ℂ)) *
        approxForestOsc ω domSplit lowSplit μ r F t := by
  rw [approxTreeOsc_def, approxTreeOscExp_plantT1, map_mul, evalExpPoly_expBasis, pow_zero,
    one_mul, approxForestOsc_def]

theorem approxTreeOsc_t2_of_lt {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hlt : r < treeOrd T) (t : ℝ) :
    approxTreeOsc ω domSplit lowSplit μ r T t = 0 := by
  rw [approxTreeOsc_def, approxTreeOscExp_t2_of_lt ω domSplit lowSplit μ ht2 hlt, map_zero]

/-- Evaluated recursive formula `\eqref{main_formula_theorem}` for `approxTreeOsc`. -/
theorem approxTreeOsc_t2_eq {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hord : treeOrd T ≤ r) (t : ℝ) :
    let rT := r - treeOrd T
    approxTreeOsc ω domSplit lowSplit μ r T t =
      psiValLin (domSplit rT) (lowSplit rT) μ rT 0 true t (arbo (treeBasis T)) -
        psiValLin (domSplit rT) (lowSplit rT) μ rT 0 false t (arbo (treeBasis T)) +
      ∑ m ∈ Finset.range (r + 1),
        evalForestWordPair
          (liftForestLin fun F ↦
            evalExpPoly t
              (truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)))
          (psiValLin (domSplit rT) (lowSplit rT) μ rT m false t)
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T))) := by
  intro rT
  have hev_psi : ∀ m a (x : WordAlg ι),
      evalExpPoly t (psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT m a x) =
        psiValLin (domSplit rT) (lowSplit rT) μ rT m a t x := fun m a x ↦ by
    induction x using wordAlg_induction_linear with
    | h0 => simp
    | hadd _ _ hx₁ hx₂ => simp [hx₁, hx₂]
    | hsmul w c => simp [psiVal_def]
  rw [approxTreeOsc_def, approxTreeOscExp_t2_eq ω domSplit lowSplit μ ht2 hord,
    map_add, map_sub, map_sum, hev_psi, hev_psi]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hf : (evalExpPoly t).toLinearMap ∘ₗ
      (liftForestLin fun F ↦
        truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)) =
      liftForestLin fun F ↦ evalExpPoly t
        (truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)) :=
    forestAlg_linearMap_ext fun F ↦ by simp
  have hg : (evalExpPoly t).toLinearMap ∘ₗ psiExpPolyLin (domSplit rT) (lowSplit rT) μ rT m false =
      psiValLin (domSplit rT) (lowSplit rT) μ rT m false t :=
    wordAlg_linearMap_ext fun w ↦ by simp [psiVal_def]
  rw [evalExpPoly_evalForestWordExpPoly, hf, hg]

/-- Uniform amplitude bound for both `treeOsc` and `approxTreeOsc` on $|t| \le T_{\max}$. -/
noncomputable def treeAmpBound (Tmax : ℝ) (r : ℕ) (T : DecTree ι) : ℝ :=
  max (Tmax ^ treeOrd T * treeDAlpha μ T)
    (expPolyBoundOn Tmax (approxTreeOscExp ω domSplit lowSplit μ r T))

theorem treeAmpBound_def (Tmax : ℝ) (r : ℕ) (T : DecTree ι) :
    treeAmpBound ω domSplit lowSplit μ Tmax r T =
      max (Tmax ^ treeOrd T * treeDAlpha μ T)
        (expPolyBoundOn Tmax (approxTreeOscExp ω domSplit lowSplit μ r T)) := by rfl

private lemma norm_prod_sub_prod_le {α : Type*} (F : Multiset α) (a b : α → ℂ) (e M : α → ℝ)
    (hM : ∀ x ∈ F, ‖a x‖ ≤ M x ∧ ‖b x‖ ≤ M x) (he : ∀ x ∈ F, ‖a x - b x‖ ≤ e x) :
    ‖(F.map a).prod - (F.map b).prod‖ ≤
      by classical exact (F.map fun x ↦ e x * ((F.erase x).map M).prod).sum := by
  classical
  have hprod_le : ∀ (G : Multiset α), (∀ x ∈ G, ‖b x‖ ≤ M x) →
      ‖(G.map b).prod‖ ≤ (G.map M).prod := fun G hG ↦ by
    induction G using Multiset.induction_on with
    | empty => simp
    | cons x G' ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (hG x (Multiset.mem_cons_self x G'))
        (ih fun y hy ↦ hG y (Multiset.mem_cons_of_mem hy))
        (norm_nonneg _) (le_trans (norm_nonneg _) (hG x (Multiset.mem_cons_self x G')))
  induction F using Multiset.induction_on with
  | empty => simp
  | cons x G ih =>
    have hxM := hM x (Multiset.mem_cons_self x G)
    have hGM : ∀ y ∈ G, ‖a y‖ ≤ M y ∧ ‖b y‖ ≤ M y := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
    have hGe : ∀ y ∈ G, ‖a y - b y‖ ≤ e y := fun y hy ↦ he y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      show (a x * (G.map a).prod) - (b x * (G.map b).prod) =
        (a x - b x) * (G.map b).prod + a x * ((G.map a).prod - (G.map b).prod) by ring]
    have h1 : ‖(a x - b x) * (G.map b).prod‖ ≤ e x * (G.map M).prod := by
      rw [norm_mul]
      exact mul_le_mul (he x (Multiset.mem_cons_self x G))
        (hprod_le G fun y hy ↦ (hGM y hy).2) (norm_nonneg _)
        (le_trans (norm_nonneg _) (he x (Multiset.mem_cons_self x G)))
    have h2 : ‖a x * ((G.map a).prod - (G.map b).prod)‖ ≤
        M x * (G.map fun y ↦ e y * ((G.erase y).map M).prod).sum := by
      rw [norm_mul]
      exact mul_le_mul hxM.1 (ih hGM hGe) (norm_nonneg _) (le_trans (norm_nonneg _) hxM.1)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    congr 1; rw [multiset_mul_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy ↦ ?_)
    have herase : (x ::ₘ G).erase y = x ::ₘ G.erase y := by
      rw [show x ::ₘ G = y ::ₘ (x ::ₘ G.erase y) by rw [Multiset.cons_swap, Multiset.cons_erase hy],
        Multiset.erase_cons_head]
    rw [Function.comp_apply, herase, Multiset.map_cons, Multiset.prod_cons]; ring

/-- Recursive local-error constant $E^{n,r}(T)$ from Theorem `main_theorem`
(`\eqref{local_error}`), valid on any interval $|t| \le T_{\max}$. -/
noncomputable def localErrConst (Tmax : ℝ) (r : ℕ) (T : DecTree ι) : ℝ := by
  classical
  exact match T.rootLabel.1 with
  | .t1 =>
      (T.children.attach.map fun c ↦
        localErrConst Tmax r c.1 *
          ((T.children.erase c.1).map (treeAmpBound ω domSplit lowSplit μ Tmax r)).prod).sum
  | .t2 =>
      if hord : treeOrd T ≤ r then
        let rT := r - treeOrd T
        let u := forestWordToFinsupp
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))
        (∑ p ∈ Finset.Ico 1 (treeOrd T + 1),
          taylorPhiStepRemBound (domSplit rT) (lowSplit rT) μ rT p T) +
        ∑ m ∈ Finset.range (r + 1),
          u.sum fun q c ↦
            if hsz : ∀ U ∈ q.1, U.size < T.size then
              ‖c‖ *
                ((q.1.attach.map fun U ↦
                    localErrConst Tmax (r - m) U.1 *
                      ((q.1.erase U.1).map
                        (treeAmpBound ω domSplit lowSplit μ Tmax (r - m))).prod).sum +
                  truncTailNormOn Tmax (r - m)
                    (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1)) *
                psiValCoeffBound (domSplit rT) (lowSplit rT) μ rT m q.2
            else 0
      else Tmax ^ (treeOrd T - (r + 1)) * treeDAlpha μ T
termination_by T.size
decreasing_by
  · exact DecTree.size_lt_of_mem_children c.2
  · exact hsz U.1 U.2

/-- Symmetric additive forest error constant $E_+^{n,r}(F)$ for Theorem `main_theorem`. -/
noncomputable def localErrConstForest (Tmax : ℝ) (r : ℕ) (F : Forest ι) : ℝ := by
  classical
  exact (F.map fun U ↦
    localErrConst ω domSplit lowSplit μ Tmax r U *
      ((F.erase U).map (treeAmpBound ω domSplit lowSplit μ Tmax r)).prod).sum

theorem localErrConstForest_def (Tmax : ℝ) (r : ℕ) (F : Forest ι) :
    localErrConstForest ω domSplit lowSplit μ Tmax r F = by
      classical
      exact (F.map fun U ↦
        localErrConst ω domSplit lowSplit μ Tmax r U *
          ((F.erase U).map (treeAmpBound ω domSplit lowSplit μ Tmax r)).prod).sum := by rfl

theorem localErrConst_plantT1 (Tmax : ℝ) (r : ℕ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    localErrConst ω domSplit lowSplit μ Tmax r (plantT1 p k F) =
      localErrConstForest ω domSplit lowSplit μ Tmax r F := by
  classical
  conv_lhs => unfold localErrConst
  simp only [plantT1_def, DecTree.rootLabel_plant, DecTree.children_plant, localErrConstForest_def]
  rw [multiset_attach_map_eq (f := fun U ↦
    localErrConst ω domSplit lowSplit μ Tmax r U *
      ((F.erase U).map (treeAmpBound ω domSplit lowSplit μ Tmax r)).prod)]
  simp only [plantT1_def, DecTree.children_plant]

theorem localErrConst_t2_of_lt (Tmax : ℝ) {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hlt : r < treeOrd T) :
    localErrConst ω domSplit lowSplit μ Tmax r T =
      Tmax ^ (treeOrd T - (r + 1)) * treeDAlpha μ T := by
  conv_lhs => unfold localErrConst
  rw [ht2, dite_eq_right (by omega)]

/-- Clean recursive formula `\eqref{local_error}` for `localErrConst` on any
$\mathfrak{t}_2$-rooted tree $T$ with $|T|_{\mathrm{ord}} \le r$. -/
theorem localErrConst_t2_eq (Tmax : ℝ) {r : ℕ} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hord : treeOrd T ≤ r) :
    let rT := r - treeOrd T
    localErrConst ω domSplit lowSplit μ Tmax r T =
      (∑ p ∈ Finset.Ico 1 (treeOrd T + 1),
        taylorPhiStepRemBound (domSplit rT) (lowSplit rT) μ rT p T) +
      ∑ m ∈ Finset.range (r + 1),
        (forestWordToFinsupp
          (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))).sum
          fun q c ↦
            ‖c‖ *
              (localErrConstForest ω domSplit lowSplit μ Tmax (r - m) q.1 +
                truncTailNormOn Tmax (r - m)
                  (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1)) *
              psiValCoeffBound (domSplit rT) (lowSplit rT) μ rT m q.2 := by
  classical
  intro rT
  conv_lhs => unfold localErrConst
  rw [ht2, dite_eq_left hord]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  refine Finsupp.sum_congr fun q hq ↦ ?_
  rw [dite_eq_left (reducedDeltaBCK_t2_support_size_lt ht2 hq),
    multiset_attach_map_eq (f := fun U ↦
      localErrConst ω domSplit lowSplit μ Tmax (r - m) U *
        ((q.1.erase U).map (treeAmpBound ω domSplit lowSplit μ Tmax (r - m))).prod),
    ← localErrConstForest_def]

theorem localErrConst_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (T : DecTree ι) :
    0 ≤ localErrConst ω domSplit lowSplit μ Tmax r T := by
  have hamp : ∀ r' U, 0 ≤ treeAmpBound ω domSplit lowSplit μ Tmax r' U := fun _ U ↦
    le_max_of_le_left (mul_nonneg (pow_nonneg hT _) (treeDAlpha_nonneg μ U))
  have aux : ∀ n (T : DecTree ι) (r : ℕ), T.size ≤ n →
      0 ≤ localErrConst ω domSplit lowSplit μ Tmax r T := fun n ↦ by
    induction n with
    | zero =>
      intro T _ hsz; have : 0 < T.size := by rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
      omega
    | succ n ih =>
      intro T r hsz
      have hF : ∀ (F : Forest ι) (r' : ℕ), (∀ U ∈ F, U.size < T.size) →
          0 ≤ localErrConstForest ω domSplit lowSplit μ Tmax r' F := by
        classical
        intro F r' hF; rw [localErrConstForest_def]
        refine Multiset.sum_nonneg fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨U, hU, rfl⟩
        refine mul_nonneg (ih U r' (by have := hF U hU; omega))
          (Multiset.prod_nonneg fun y hy ↦ ?_)
        rcases Multiset.mem_map.mp hy with ⟨V, _, rfl⟩; exact hamp r' V
      cases hty : T.rootLabel.1 with
      | t1 =>
        rw [eq_plantT1 hty, localErrConst_plantT1]
        exact hF T.children r fun _ hc ↦ DecTree.size_lt_of_mem_children hc
      | t2 =>
        by_cases hord : treeOrd T ≤ r
        · rw [localErrConst_t2_eq ω domSplit lowSplit μ Tmax hty hord]
          refine add_nonneg
            (Finset.sum_nonneg fun p _ ↦ taylorPhiStepRemBound_nonneg _ _ μ _ p T)
            (Finset.sum_nonneg fun m _ ↦ Finsupp.sum_nonneg fun q hq ↦
              mul_nonneg (mul_nonneg (norm_nonneg _)
                (add_nonneg (hF q.1 (r - m) (reducedDeltaBCK_t2_support_size_lt hty hq))
                  (truncTailNormOn_nonneg hT _ _)))
                (psiValCoeffBound_nonneg _ _ μ _ m q.2))
        · rw [localErrConst_t2_of_lt ω domSplit lowSplit μ Tmax hty (by omega)]
          exact mul_nonneg (pow_nonneg hT _) (treeDAlpha_nonneg μ T)
  exact aux T.size T r le_rfl

theorem localErrConstForest_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (F : Forest ι) :
    0 ≤ localErrConstForest ω domSplit lowSplit μ Tmax r F := by
  classical
  rw [localErrConstForest_def]
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨U, _, rfl⟩
  refine mul_nonneg (localErrConst_nonneg ω domSplit lowSplit μ hT r U)
    (Multiset.prod_nonneg fun y hy ↦ ?_)
  rcases Multiset.mem_map.mp hy with ⟨V, _, rfl⟩
  exact le_max_of_le_left (mul_nonneg (pow_nonneg hT _) (treeDAlpha_nonneg μ V))

private lemma forest_err_from_trees {Tmax : ℝ} (r : ℕ) (F : Forest ι) {t : ℝ} (ht : |t| ≤ Tmax)
    (hU : ∀ U ∈ F,
      ‖treeOsc ω μ U t - approxTreeOsc ω domSplit lowSplit μ r U t‖ ≤
        |t| ^ (r + 1) * localErrConst ω domSplit lowSplit μ Tmax r U) :
    ‖forestOsc ω μ F t - approxForestOsc ω domSplit lowSplit μ r F t‖ ≤
      |t| ^ (r + 1) * localErrConstForest ω domSplit lowSplit μ Tmax r F := by
  classical
  have hosc : forestOsc ω μ F t = (F.map fun U ↦ treeOsc ω μ U t).prod := by
    clear hU
    induction F using Multiset.induction_on with
    | empty => simp
    | cons U G ih =>
      rw [← Multiset.singleton_add, forestOsc_add, forestOsc_singleton, Multiset.map_add,
        Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton, ih]
  have happ : approxForestOsc ω domSplit lowSplit μ r F t =
      (F.map fun U ↦ approxTreeOsc ω domSplit lowSplit μ r U t).prod := by
    clear hU hosc
    induction F using Multiset.induction_on with
    | empty => simp
    | cons U G ih =>
      rw [← Multiset.singleton_add, approxForestOsc_add, approxForestOsc_singleton,
        Multiset.map_add, Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton, ih]
  rw [hosc, happ]
  have hstep := norm_prod_sub_prod_le F
    (fun U ↦ treeOsc ω μ U t) (fun U ↦ approxTreeOsc ω domSplit lowSplit μ r U t)
    (fun U ↦ |t| ^ (r + 1) * localErrConst ω domSplit lowSplit μ Tmax r U)
    (treeAmpBound ω domSplit lowSplit μ Tmax r)
    (fun U _ ↦
      ⟨(norm_treeOsc_le ω μ U t).trans (le_max_of_le_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht _)
            (treeDAlpha_nonneg μ U))),
        (norm_evalExpPoly_le_on _ ht).trans (le_max_right _ _)⟩)
    hU
  refine hstep.trans_eq ?_
  rw [localErrConstForest_def, multiset_mul_sum, Multiset.map_map]
  exact congrArg Multiset.sum
    (Multiset.map_congr rfl fun _ _ ↦ by simp only [Function.comp_apply]; ring)

/-- **Theorem `main_theorem`** (`arXiv:2511.07838`, Section 5, `\eqref{local_error_scheme}`):
for every alternating decorated tree $T$, every order $r \in \mathbb{N}$, and every
$t \in \mathbb{R}$ with $|t| \le T_{\max}$,
$$\|(\Pi T)(t) - (\Pi^{n,r} T)(t)\| \le |t|^{r+1} E^{n,r}(T).$$ -/
theorem norm_treeOsc_sub_approxTreeOsc_le
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' T w m ms,
      domSplit r' (T :: w) (m :: ms) + lowSplit r' (T :: w) (m :: ms) =
        evalTreePhase ω T + domSplit r' w ms)
    {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) {T : DecTree ι} (halt : IsAlternatingTree T)
    {t : ℝ} (ht : |t| ≤ Tmax) :
    ‖treeOsc ω μ T t - approxTreeOsc ω domSplit lowSplit μ r T t‖ ≤
      |t| ^ (r + 1) * localErrConst ω domSplit lowSplit μ Tmax r T := by
  have aux : ∀ n (T : DecTree ι) (r : ℕ), T.size ≤ n → IsAlternatingTree T →
      ‖treeOsc ω μ T t - approxTreeOsc ω domSplit lowSplit μ r T t‖ ≤
        |t| ^ (r + 1) * localErrConst ω domSplit lowSplit μ Tmax r T := fun n ↦ by
    induction n with
    | zero =>
      intro T _ hsz _; have : 0 < T.size := by rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
      omega
    | succ n ih =>
      intro T r hsz hTalt
      cases hty : T.rootLabel.1 with
      | t1 =>
        have hch_alt : ∀ c ∈ T.children, IsAlternatingTree c := by
          rw [eq_plantT1 hty, isAlternatingTree_plantT1] at hTalt
          intro c hc
          rcases hTalt with h0 | ⟨S, hS, _, hSalt⟩
          · simp [h0] at hc
          · rw [hS, Multiset.mem_singleton] at hc; subst hc; exact hSalt
        conv_lhs => rw [eq_plantT1 hty, treeOsc_plantT1, approxTreeOsc_plantT1]
        conv_rhs => rw [eq_plantT1 hty, localErrConst_plantT1]
        rw [← mul_sub, norm_mul, norm_exp_I_mul_real, one_mul]
        exact forest_err_from_trees ω domSplit lowSplit μ r T.children ht fun c hc ↦
          ih c r (by have := DecTree.size_lt_of_mem_children hc; omega) (hch_alt c hc)
      | t2 =>
        by_cases hord : treeOrd T ≤ r
        · set rT := r - treeOrd T
          have hr_eq : rT + treeOrd T = r := by omega
          have hmc := main_corollary ω (domSplit rT) (lowSplit rT) μ (hdomNil rT) (hsplit rT) rT
            hty hTalt t
          have happ := approxTreeOsc_t2_eq ω domSplit lowSplit μ hty hord t
          dsimp only at happ; rw [hr_eq] at hmc
          set u := LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T))
          have hdiff : treeOsc ω μ T t - approxTreeOsc ω domSplit lowSplit μ r T t =
              (∑ p ∈ Finset.Ico 1 (treeOrd T + 1),
                taylorPhiStepRem ω (domSplit rT) (lowSplit rT) μ rT p T t) +
              ∑ m ∈ Finset.range (r + 1),
                evalForestWordPair
                  (oscLin ω μ t - liftForestLin fun F ↦ evalExpPoly t
                    (truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)))
                  (psiValLin (domSplit rT) (lowSplit rT) μ rT m false t) u := by
            rw [hmc, happ]
            have hsub_sum :
                (∑ m ∈ Finset.range (r + 1), evalForestWordPair (oscLin ω μ t)
                    (psiValLin (domSplit rT) (lowSplit rT) μ rT m false t) u) -
                (∑ m ∈ Finset.range (r + 1),
                  evalForestWordPair
                    (liftForestLin fun F ↦ evalExpPoly t
                      (truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)))
                    (psiValLin (domSplit rT) (lowSplit rT) μ rT m false t) u) =
                ∑ m ∈ Finset.range (r + 1),
                  evalForestWordPair
                    (oscLin ω μ t - liftForestLin fun F ↦ evalExpPoly t
                      (truncExpPoly (r - m) (approxForestOscExp ω domSplit lowSplit μ (r - m) F)))
                    (psiValLin (domSplit rT) (lowSplit rT) μ rT m false t) u := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m _ ↦
                TensorProduct.inductionOn u (fun _ _ ↦ by simp [sub_mul])
                  (fun _ _ hx hy ↦ by simp only [map_add]; linear_combination hx + hy)
            linear_combination hsub_sum
          rw [hdiff, localErrConst_t2_eq ω domSplit lowSplit μ Tmax hty hord, mul_add]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            simpa only [hr_eq] using norm_taylorPhiStepRem_le ω (domSplit rT) (lowSplit rT) μ
              (hdomNil rT) (hsplit rT) rT p T t
          · rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
            have hmle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            refine (norm_evalForestWordPair_le _ _ u).trans ?_
            rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqsz := reducedDeltaBCK_t2_support_size_lt hty hq
            have hqalt := (reducedDeltaBCK_t2_support_alt hty hTalt hq).2
            rw [LinearMap.sub_apply, oscLin_forestBasis, liftForestLin_forestBasis,
              psiValLin_wordBasis]
            have hleft :
                ‖forestOsc ω μ q.1 t - evalExpPoly t (truncExpPoly (r - m)
                    (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1))‖ ≤
                  |t| ^ (r - m + 1) *
                    (localErrConstForest ω domSplit lowSplit μ Tmax (r - m) q.1 +
                      truncTailNormOn Tmax (r - m)
                        (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1)) := by
              rw [show forestOsc ω μ q.1 t - evalExpPoly t (truncExpPoly (r - m)
                    (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1)) =
                  (forestOsc ω μ q.1 t - approxForestOsc ω domSplit lowSplit μ (r - m) q.1 t) +
                  (evalExpPoly t (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1) -
                    evalExpPoly t (truncExpPoly (r - m)
                      (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1))) by
                rw [approxForestOsc_def]; ring, mul_add]
              exact (norm_add_le _ _).trans (add_le_add
                (forest_err_from_trees ω domSplit lowSplit μ (r - m) q.1 ht fun U hU ↦
                  ih U (r - m) (by have := hqsz U hU; omega) (hqalt U hU))
                (norm_evalExpPoly_sub_truncExpPoly_le_on (r - m) _ ht))
            calc
              ‖forestWordToFinsupp u q‖ *
                  ‖forestOsc ω μ q.1 t - evalExpPoly t (truncExpPoly (r - m)
                    (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1))‖ *
                  ‖psiVal (domSplit rT) (lowSplit rT) μ rT m false q.2 t‖
                ≤ ‖forestWordToFinsupp u q‖ *
                    (|t| ^ (r - m + 1) *
                      (localErrConstForest ω domSplit lowSplit μ Tmax (r - m) q.1 +
                        truncTailNormOn Tmax (r - m)
                          (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1))) *
                    (|t| ^ m * psiValCoeffBound (domSplit rT) (lowSplit rT) μ rT m q.2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hleft (norm_nonneg _))
                    (norm_psiVal_false_le (domSplit rT) (lowSplit rT) μ rT m q.2 t)
                    (norm_nonneg _)
                    (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
                      (add_nonneg (localErrConstForest_nonneg ω domSplit lowSplit μ hT _ _)
                        (truncTailNormOn_nonneg hT _ _))))
              _ = |t| ^ (r + 1) * (‖forestWordToFinsupp u q‖ *
                    (localErrConstForest ω domSplit lowSplit μ Tmax (r - m) q.1 +
                      truncTailNormOn Tmax (r - m)
                        (approxForestOscExp ω domSplit lowSplit μ (r - m) q.1)) *
                    psiValCoeffBound (domSplit rT) (lowSplit rT) μ rT m q.2) := by
                  rw [show r + 1 = (r - m + 1) + m by omega, pow_add]; ring
        · have hlt : r < treeOrd T := by omega
          rw [approxTreeOsc_t2_of_lt ω domSplit lowSplit μ hty hlt, sub_zero,
            localErrConst_t2_of_lt ω domSplit lowSplit μ Tmax hty hlt]
          refine (norm_treeOsc_le ω μ T t).trans ?_
          rw [show |t| ^ treeOrd T = |t| ^ (r + 1) * |t| ^ (treeOrd T - (r + 1)) by
            rw [← pow_add, show (r + 1) + (treeOrd T - (r + 1)) = treeOrd T by omega]]
          calc
            |t| ^ (r + 1) * |t| ^ (treeOrd T - (r + 1)) * treeDAlpha μ T
              = |t| ^ (r + 1) * (|t| ^ (treeOrd T - (r + 1)) * treeDAlpha μ T) := by ring
            _ ≤ |t| ^ (r + 1) * (Tmax ^ (treeOrd T - (r + 1)) * treeDAlpha μ T) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg t) ht _) (treeDAlpha_nonneg μ T)) (by positivity)
  exact aux T.size T r le_rfl halt

/-- Forest version of Theorem `main_theorem`: for every forest $F$ of alternating trees,
$\|(\Pi F)(t) - (\Pi^{n,r} F)(t)\| \le |t|^{r+1} E_+^{n,r}(F)$ for $|t| \le T_{\max}$. -/
theorem norm_forestOsc_sub_approxForestOsc_le
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' T w m ms,
      domSplit r' (T :: w) (m :: ms) + lowSplit r' (T :: w) (m :: ms) =
        evalTreePhase ω T + domSplit r' w ms)
    {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) {F : Forest ι} (halt : ∀ T ∈ F, IsAlternatingTree T)
    {t : ℝ} (ht : |t| ≤ Tmax) :
    ‖forestOsc ω μ F t - approxForestOsc ω domSplit lowSplit μ r F t‖ ≤
      |t| ^ (r + 1) * localErrConstForest ω domSplit lowSplit μ Tmax r F :=
  forest_err_from_trees ω domSplit lowSplit μ r F ht fun U hU ↦
    norm_treeOsc_sub_approxTreeOsc_le ω domSplit lowSplit μ hdomNil hsplit hT r (halt U hU) ht

end MainTheoremSection

/-! ### 2. Regularity-adaptive specialization of Theorem `main_theorem` -/

section AdaptiveSection

variable {ι : Type*} {d : ℕ} (n : ℕ) (αOrd : ℝ)
  (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
  (μ : EdgeParity → SymFreq ι → ℂ)

/-- Regularity-adaptive exponential-polynomial approximation $\Pi^{n,r} T \in \mathcal{C}$ using
`(adaptiveDomEval, adaptiveLowEval)` from Definition `adaptative_splitting`. -/
noncomputable def adaptApproxTreeOscExp (r : ℕ) (T : DecTree ι) : ExpPoly :=
  approxTreeOscExp (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
    (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
    (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ r T

theorem adaptApproxTreeOscExp_def (r : ℕ) (T : DecTree ι) :
    adaptApproxTreeOscExp n αOrd P κ μ r T =
      approxTreeOscExp (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
        (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
        (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ r T := by rfl

/-- Evaluated regularity-adaptive approximation $(\Pi^{n,r} T)(t) \in \mathbb{C}$. -/
noncomputable def adaptApproxTreeOsc (r : ℕ) (T : DecTree ι) (t : ℝ) : ℂ :=
  approxTreeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
    (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
    (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ r T t

theorem adaptApproxTreeOsc_def (r : ℕ) (T : DecTree ι) (t : ℝ) :
    adaptApproxTreeOsc n αOrd P κ μ r T t =
      approxTreeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
        (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
        (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ r T t := by rfl

/-- Regularity-adaptive local error constant $E^{n,r}(T)$ on $|t| \le T_{\max}$. -/
noncomputable def adaptLocalErrConst (Tmax : ℝ) (r : ℕ) (T : DecTree ι) : ℝ :=
  localErrConst (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
    (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
    (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ Tmax r T

theorem adaptLocalErrConst_def (Tmax : ℝ) (r : ℕ) (T : DecTree ι) :
    adaptLocalErrConst n αOrd P κ μ Tmax r T =
      localErrConst (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
        (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
        (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ) μ Tmax r T := by rfl

theorem adaptLocalErrConst_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (T : DecTree ι) :
    0 ≤ adaptLocalErrConst n αOrd P κ μ Tmax r T :=
  localErrConst_nonneg _ _ _ μ hT r T

/-- Regularity-adaptive specialization of Theorem `main_theorem`: for every alternating tree $T$
and every $|t| \le T_{\max}$,
$$\|(\Pi T)(t) - (\Pi^{n,r} T)(t)\| \le |t|^{r+1} E^{n,r}(T).$$ -/
theorem norm_treeOsc_sub_adaptApproxTreeOsc_le {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ)
    {T : DecTree ι} (halt : IsAlternatingTree T) {t : ℝ} (ht : |t| ≤ Tmax) :
    ‖treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) μ T t -
        adaptApproxTreeOsc n αOrd P κ μ r T t‖ ≤
      |t| ^ (r + 1) * adaptLocalErrConst n αOrd P κ μ Tmax r T :=
  norm_treeOsc_sub_approxTreeOsc_le
    (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
    (fun r' ↦ adaptiveDomEval n (r' : ℤ) αOrd P κ)
    (fun r' ↦ adaptiveLowEval n (r' : ℤ) αOrd P κ)
    μ
    (fun r' ↦ adaptiveDomEval_nil n (r' : ℤ) αOrd P κ [])
    (fun r' S w m ms ↦ by rw [adaptiveDomEval_add_adaptiveLowEval, evalFreqPoly_treePhase])
    hT r halt ht

end AdaptiveSection

end Papers.arxiv_2511_07838
