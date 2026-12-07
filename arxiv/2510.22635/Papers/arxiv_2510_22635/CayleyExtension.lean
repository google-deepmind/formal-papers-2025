module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22635.Enumeration
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The Cayley Transform and Extension of the Sieve to $\mathbb{Q}$

Formalization of Sections 7 and 8.2 of Paul Alexander Bilokon,
*A Sieve on Rational Imbalances and the First Appearance of Denominators*
(`arXiv:2510.22635v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), establishing:
1. Bijectivity of the Cayley transform $\mathcal{C}(x) = (1+x)/(1-x)$ from $(-1,1)$ onto
   $(0,\infty)$ over both $\mathbb{R}$ and $\mathbb{Q}$, together with the identity
   $\mathcal{C}(\delta(p,q)) = p/q$ for $q \ne 0$ and $p + q \ne 0$.
2. Bijective extension of any repetition-free enumeration $(x_n)_{n \ge 0}$ of
   $(-1,1) \cap \mathbb{Q} \setminus \{0\}$ (and of any symmetrized enumeration of
   $(0,1) \cap \mathbb{Q}$) to an enumeration $0, 1, -1, r_0^+, r_0^-, r_1^+, r_1^-, \dots$
   of all of $\mathbb{Q}$, instantiated explicitly on the coprime imbalance sieve `sieveRatEquiv`.
3. Refutation of injectivity when $0$ is not excluded from $(x_n)_{n \ge 0}$ in the extension
   to $\mathbb{Q}$.

## Main declarations

* `Papers.arxiv_2510_22635.cayleyTransform`, `Papers.arxiv_2510_22635.cayleyInverse`,
  `Papers.arxiv_2510_22635.cayleyRealEquiv`, `Papers.arxiv_2510_22635.cayleyRatEquiv`:
  Lemma (Cayley transform) over $\mathbb{R}$ and $\mathbb{Q}$ (`main__8_.tex:214-220`).
* `Papers.arxiv_2510_22635.cayleyTransform_imbalance`:
  Section 8.2 identity $\mathcal{C}(\delta(p,q)) = p/q$ (`main__8_.tex:247-254`).
* `Papers.arxiv_2510_22635.extendToRat`, `Papers.arxiv_2510_22635.extendToRat_bijective`:
  Theorem (Extension to $\mathbb{Q}$) (`main__8_.tex:222-233`).
* `Papers.arxiv_2510_22635.symmetrizeUnitEnum`, `Papers.arxiv_2510_22635.sieveRatEquiv`:
  explicit equivalence $\mathbb{N} \simeq \mathbb{Q}$ obtained from the coprime imbalance sieve.
* `Papers.arxiv_2510_22635.not_forall_extendToRat_bijective`,
  `Papers.arxiv_2510_22635.extendToRat_not_injective_of_surjOn`:
  refutations showing $0$ must be excluded from $(x_n)_{n \ge 0}$.

## Source correspondence

* Section 7, Lemma (Cayley transform), `main__8_.tex:214-220`.
* Section 7, Theorem (Extension to $\mathbb{Q}$), `main__8_.tex:222-233`.
* Section 8.2, Relation to classical enumerations ($\mathcal{C}(\delta(p,q)) = p/q$),
  `main__8_.tex:247-254`.

## Formalization notes

* Theorem (Extension to $\mathbb{Q}$) (`main__8_.tex:222-233`) states that if $(x_n)_{n \ge 0}$
  enumerates $(-1,1) \cap \mathbb{Q}$, then $0, \pm 1, r_0^+, r_0^-, r_1^+, r_1^-, \dots$
  enumerates $\mathbb{Q}$ without repetition. Because $r_n^{\pm} = \pm 1$ when $x_n = 0$ and
  the sieve on $p > q > 0$ enumerates $(0,1) \cap \mathbb{Q}$ prior to sign symmetrization,
  $(x_n)_{n \ge 0}$ must enumerate $(-1,1) \cap \mathbb{Q} \setminus \{0\}$ (obtained by
  alternating $y_k, -y_k$ for an enumeration $(y_k)_{k \ge 0}$ of $(0,1) \cap \mathbb{Q}$).
  We prove bijectivity onto all of $\mathbb{Q}$ under this exact hypothesis
  (`extendToRat_bijective`), and prove refutations `not_forall_extendToRat_bijective` and
  `extendToRat_not_injective_of_surjOn` when $0$ is included.
-/

public section

namespace Papers.arxiv_2510_22635

/-- The Cayley transform $\mathcal{C}(x) = \frac{1 + x}{1 - x}$ over $\mathbb{Q}$. -/
def cayleyTransform (x : ℚ) : ℚ :=
  (1 + x) / (1 - x)

/-- The inverse Cayley transform $\mathcal{C}^{-1}(r) = \frac{r - 1}{r + 1}$ over $\mathbb{Q}$. -/
def cayleyInverse (r : ℚ) : ℚ :=
  (r - 1) / (r + 1)

theorem cayleyTransform_def (x : ℚ) : cayleyTransform x = (1 + x) / (1 - x) := by
  unfold cayleyTransform; rfl

theorem cayleyInverse_def (r : ℚ) : cayleyInverse r = (r - 1) / (r + 1) := by
  unfold cayleyInverse; rfl

theorem cayleyInverse_cayleyTransform {x : ℚ} (hx : x ≠ 1) :
    cayleyInverse (cayleyTransform x) = x := by
  rw [cayleyInverse_def, cayleyTransform_def]
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [h1]
  ring

theorem cayleyTransform_cayleyInverse {r : ℚ} (hr : r ≠ -1) :
    cayleyTransform (cayleyInverse r) = r := by
  rw [cayleyTransform_def, cayleyInverse_def]
  have h1 : r + 1 ≠ 0 := by intro h0; apply hr; linarith
  field_simp [h1]
  ring

theorem cayleyTransform_pos {x : ℚ} (hx0 : -1 < x) (hx1 : x < 1) :
    0 < cayleyTransform x := by
  rw [cayleyTransform_def]
  exact div_pos (by linarith) (by linarith)

theorem cayleyTransform_ne_one {x : ℚ} (hx0 : x ≠ 0) (hx1 : x < 1) :
    cayleyTransform x ≠ 1 := by
  rw [cayleyTransform_def]
  intro h
  rw [div_eq_one_iff_eq (sub_ne_zero.mpr (ne_of_lt hx1).symm)] at h
  apply hx0
  linarith

theorem one_lt_cayleyTransform {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 < cayleyTransform x := by
  rw [cayleyTransform_def, one_lt_div (by linarith)]
  linarith

theorem cayleyInverse_mem_Ioo {r : ℚ} (hr : 0 < r) :
    -1 < cayleyInverse r ∧ cayleyInverse r < 1 := by
  rw [cayleyInverse_def]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

theorem cayleyInverse_ne_zero {r : ℚ} (hr1 : r ≠ 1) (hr0 : r ≠ -1) :
    cayleyInverse r ≠ 0 := by
  rw [cayleyInverse_def]
  exact div_ne_zero (sub_ne_zero.mpr hr1) (by intro h; apply hr0; linarith)

theorem cayleyInverse_mem_Ioo_zero_one {r : ℚ} (hr : 1 < r) :
    0 < cayleyInverse r ∧ cayleyInverse r < 1 := by
  rw [cayleyInverse_def]
  exact ⟨div_pos (by linarith) (by linarith), (cayleyInverse_mem_Ioo (by linarith)).2⟩

/-- **Section 8.2 identity**: Under the Cayley transform, $\mathcal{C}(\delta(p,q)) = p/q$ for
$q \ne 0$ and $p + q \ne 0$. -/
theorem cayleyTransform_imbalance {p q : ℤ} (hpq : (p : ℚ) + (q : ℚ) ≠ 0) (hq : (q : ℚ) ≠ 0) :
    cayleyTransform (imbalance p q) = (p : ℚ) / (q : ℚ) := by
  rw [cayleyTransform_def, imbalance_def]
  push_cast
  have h1 : 1 + ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ)) =
      (2 * (p : ℚ)) / ((p : ℚ) + (q : ℚ)) := by
    rw [one_add_div hpq]
    ring
  have h2 : 1 - ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ)) =
      (2 * (q : ℚ)) / ((p : ℚ) + (q : ℚ)) := by
    rw [one_sub_div hpq]
    ring
  have h2q : 2 * (q : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hq
  rw [h1, h2, div_div_div_cancel_right₀ hpq, div_eq_div_iff h2q hq]
  ring

/-- **Lemma (Cayley transform, over $\mathbb{Q}$)**:
$\mathcal{C} : (-1, 1) \cap \mathbb{Q} \simeq (0, \infty) \cap \mathbb{Q}$. -/
def cayleyRatEquiv : {x : ℚ // -1 < x ∧ x < 1} ≃ {r : ℚ // 0 < r} where
  toFun x := ⟨cayleyTransform x.1, cayleyTransform_pos x.2.1 x.2.2⟩
  invFun r := ⟨cayleyInverse r.1, cayleyInverse_mem_Ioo r.2⟩
  left_inv x := Subtype.ext (cayleyInverse_cayleyTransform (ne_of_lt x.2.2))
  right_inv r := Subtype.ext (cayleyTransform_cayleyInverse (by linarith [r.2]))

@[simp]
theorem cayleyRatEquiv_apply (x : {x : ℚ // -1 < x ∧ x < 1}) :
    (cayleyRatEquiv x : ℚ) = cayleyTransform x.1 := by
  unfold cayleyRatEquiv; rfl

@[simp]
theorem cayleyRatEquiv_symm_apply (r : {r : ℚ // 0 < r}) :
    (cayleyRatEquiv.symm r : ℚ) = cayleyInverse r.1 := by
  unfold cayleyRatEquiv; rfl

/-- Restriction of the Cayley transform to
$(0, 1) \cap \mathbb{Q} \simeq (1, \infty) \cap \mathbb{Q}$. -/
def cayleyRatUnitEquiv : {x : ℚ // 0 < x ∧ x < 1} ≃ {r : ℚ // 1 < r} where
  toFun x := ⟨cayleyTransform x.1, one_lt_cayleyTransform x.2.1 x.2.2⟩
  invFun r := ⟨cayleyInverse r.1, cayleyInverse_mem_Ioo_zero_one r.2⟩
  left_inv x := Subtype.ext (cayleyInverse_cayleyTransform (ne_of_lt x.2.2))
  right_inv r := Subtype.ext (cayleyTransform_cayleyInverse (by linarith [r.2]))

@[simp]
theorem cayleyRatUnitEquiv_apply (x : {x : ℚ // 0 < x ∧ x < 1}) :
    (cayleyRatUnitEquiv x : ℚ) = cayleyTransform x.1 := by
  unfold cayleyRatUnitEquiv; rfl

@[simp]
theorem cayleyRatUnitEquiv_symm_apply (r : {r : ℚ // 1 < r}) :
    (cayleyRatUnitEquiv.symm r : ℚ) = cayleyInverse r.1 := by
  unfold cayleyRatUnitEquiv; rfl

/-- The Cayley transform $\mathcal{C}(x) = \frac{1 + x}{1 - x}$ over $\mathbb{R}$. -/
noncomputable def cayleyTransformReal (x : ℝ) : ℝ :=
  (1 + x) / (1 - x)

/-- The inverse Cayley transform $\mathcal{C}^{-1}(r) = \frac{r - 1}{r + 1}$ over $\mathbb{R}$. -/
noncomputable def cayleyInverseReal (r : ℝ) : ℝ :=
  (r - 1) / (r + 1)

theorem cayleyTransformReal_def (x : ℝ) : cayleyTransformReal x = (1 + x) / (1 - x) := by
  unfold cayleyTransformReal; rfl

theorem cayleyInverseReal_def (r : ℝ) : cayleyInverseReal r = (r - 1) / (r + 1) := by
  unfold cayleyInverseReal; rfl

/-- **Lemma (Cayley transform, over $\mathbb{R}$)** (`main__8_.tex:214-220`):
$\mathcal{C} : (-1, 1) \to (0, \infty)$ is a bijection with inverse
$\mathcal{C}^{-1}(r) = (r - 1)/(r + 1)$. -/
noncomputable def cayleyRealEquiv : Set.Ioo (-1 : ℝ) 1 ≃ Set.Ioi (0 : ℝ) where
  toFun x := ⟨cayleyTransformReal x.1, by
    rw [cayleyTransformReal_def]
    exact div_pos (by linarith [x.2.1]) (by linarith [x.2.2])⟩
  invFun r := ⟨cayleyInverseReal r.1, by
    have hr : (0 : ℝ) < r.1 := r.2
    rw [cayleyInverseReal_def]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    rw [cayleyInverseReal_def, cayleyTransformReal_def]
    have h1 : 1 - x.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt x.2.2).symm
    field_simp; ring
  right_inv r := by
    apply Subtype.ext; dsimp only
    have hr : (0 : ℝ) < r.1 := r.2
    rw [cayleyTransformReal_def, cayleyInverseReal_def]
    have h1 : r.1 + 1 ≠ 0 := by linarith
    field_simp; ring

@[simp]
theorem cayleyRealEquiv_apply (x : Set.Ioo (-1 : ℝ) 1) :
    (cayleyRealEquiv x : ℝ) = cayleyTransformReal x.1 := by
  unfold cayleyRealEquiv; rfl

@[simp]
theorem cayleyRealEquiv_symm_apply (r : Set.Ioi (0 : ℝ)) :
    (cayleyRealEquiv.symm r : ℝ) = cayleyInverseReal r.1 := by
  unfold cayleyRealEquiv; rfl

/-- Extension of a sequence $(x_n)_{n \ge 0}$ in $(-1, 1) \cap \mathbb{Q}$ to
$0, 1, -1, r_0^+, r_0^-, r_1^+, r_1^-, \dots$, where $r_n^{\pm} = \pm \frac{1 + x_n}{1 - x_n}$. -/
def extendToRat (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | n + 3 =>
    if Even n then cayleyTransform (x (n / 2)) else -cayleyTransform (x (n / 2))

theorem extendToRat_zero (x : ℕ → ℚ) : extendToRat x 0 = 0 := by
  unfold extendToRat; rfl

theorem extendToRat_one (x : ℕ → ℚ) : extendToRat x 1 = 1 := by
  unfold extendToRat; rfl

theorem extendToRat_two (x : ℕ → ℚ) : extendToRat x 2 = -1 := by
  unfold extendToRat; rfl

theorem extendToRat_pos_branch (x : ℕ → ℚ) (n : ℕ) :
    extendToRat x (2 * n + 3) = cayleyTransform (x n) := by
  unfold extendToRat
  simp [show Even (2 * n) from ⟨n, by ring⟩, show (2 * n) / 2 = n by omega]

theorem extendToRat_neg_branch (x : ℕ → ℚ) (n : ℕ) :
    extendToRat x (2 * n + 4) = -cayleyTransform (x n) := by
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by ring]
  unfold extendToRat
  have hodd : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, by ring⟩
  simp [hodd, show (2 * n + 1) / 2 = n by omega]

/-- Counterexample showing $0$ must be excluded from $(x_n)_{n \ge 0}$ in the extension to
$\mathbb{Q}$: if $x_0 = 0$, then $r_0^+ = 1$ and $r_0^- = -1$ collide with entries $1$ and $2$. -/
theorem extendToRat_zero_collides {x : ℕ → ℚ} (hx0 : x 0 = 0) :
    extendToRat x 3 = extendToRat x 1 ∧ extendToRat x 4 = extendToRat x 2 := by
  have hpos := extendToRat_pos_branch x 0
  have hneg := extendToRat_neg_branch x 0
  simp only [Nat.mul_zero, Nat.zero_add, hx0, cayleyTransform_def] at hpos hneg
  rw [extendToRat_one, extendToRat_two, hpos, hneg]
  norm_num

private theorem extendToRat_cases (m : ℕ) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ ∃ n, m = 2 * n + 3 ∨ m = 2 * n + 4 := by
  rcases m with _ | _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
    · exact Or.inr (Or.inr (Or.inr ⟨n, Or.inl (by ring)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, Or.inr (by ring)⟩))

/-- **Theorem (Extension to $\mathbb{Q}$)** (`main__8_.tex:222-233`):
If $(x_n)_{n \ge 0}$ enumerates $(-1, 1) \cap \mathbb{Q} \setminus \{0\}$ without repetition, then
$0, 1, -1, r_0^+, r_0^-, r_1^+, r_1^-, \dots$ enumerates all of $\mathbb{Q}$ without repetition. -/
theorem extendToRat_bijective {x : ℕ → ℚ}
    (hx : Set.BijOn x Set.univ {q : ℚ | -1 < q ∧ q < 1 ∧ q ≠ 0}) :
    Function.Bijective (extendToRat x) := by
  have hx_mem : ∀ n, -1 < x n ∧ x n < 1 ∧ x n ≠ 0 := fun n ↦ hx.mapsTo (Set.mem_univ n)
  have hx_inj : Function.Injective x := fun a b h ↦ hx.injOn (Set.mem_univ a) (Set.mem_univ b) h
  constructor
  · intro m₁ m₂ heq
    rcases extendToRat_cases m₁ with rfl | rfl | rfl | ⟨n₁, rfl | rfl⟩ <;>
      rcases extendToRat_cases m₂ with rfl | rfl | rfl | ⟨n₂, rfl | rfl⟩ <;>
      simp only [extendToRat_zero, extendToRat_one, extendToRat_two,
        extendToRat_pos_branch, extendToRat_neg_branch] at heq <;>
      first
      | rfl
      | (norm_num at heq; done)
      | linarith [cayleyTransform_pos (hx_mem n₁).1 (hx_mem n₁).2.1]
      | linarith [cayleyTransform_pos (hx_mem n₂).1 (hx_mem n₂).2.1]
      | exact absurd heq (cayleyTransform_ne_one (hx_mem n₁).2.2 (hx_mem n₁).2.1)
      | exact absurd heq.symm (cayleyTransform_ne_one (hx_mem n₂).2.2 (hx_mem n₂).2.1)
      | exact absurd (by linarith : cayleyTransform (x n₁) = 1)
          (cayleyTransform_ne_one (hx_mem n₁).2.2 (hx_mem n₁).2.1)
      | exact absurd (by linarith : cayleyTransform (x n₂) = 1)
          (cayleyTransform_ne_one (hx_mem n₂).2.2 (hx_mem n₂).2.1)
      | linarith [cayleyTransform_pos (hx_mem n₁).1 (hx_mem n₁).2.1,
          cayleyTransform_pos (hx_mem n₂).1 (hx_mem n₂).2.1]
      | (have hsub : (⟨x n₁, (hx_mem n₁).1, (hx_mem n₁).2.1⟩ : {q : ℚ // -1 < q ∧ q < 1}) =
            ⟨x n₂, (hx_mem n₂).1, (hx_mem n₂).2.1⟩ :=
          cayleyRatEquiv.injective (Subtype.ext heq)
         have hxn := hx_inj (congrArg Subtype.val hsub)
         omega)
      | (have hsub : (⟨x n₁, (hx_mem n₁).1, (hx_mem n₁).2.1⟩ : {q : ℚ // -1 < q ∧ q < 1}) =
            ⟨x n₂, (hx_mem n₂).1, (hx_mem n₂).2.1⟩ :=
          cayleyRatEquiv.injective (Subtype.ext (neg_inj.mp heq))
         have hxn := hx_inj (congrArg Subtype.val hsub)
         omega)
  · intro q
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · rcases eq_or_ne q (-1) with rfl | hne_m1
      · exact ⟨2, extendToRat_two x⟩
      · have hmem := cayleyInverse_mem_Ioo (neg_pos.mpr hneg)
        have hne0 := cayleyInverse_ne_zero (r := -q) (fun h ↦ hne_m1 (by linarith)) (by linarith)
        rcases hx.surjOn ⟨hmem.1, hmem.2, hne0⟩ with ⟨n, _, hxn⟩
        refine ⟨2 * n + 4, ?_⟩
        rw [extendToRat_neg_branch, hxn, cayleyTransform_cayleyInverse (by linarith)]
        ring
    · exact ⟨0, extendToRat_zero x⟩
    · rcases eq_or_ne q 1 with rfl | hne_1
      · exact ⟨1, extendToRat_one x⟩
      · have hmem := cayleyInverse_mem_Ioo hpos
        have hne0 := cayleyInverse_ne_zero (r := q) hne_1 (by linarith)
        rcases hx.surjOn ⟨hmem.1, hmem.2, hne0⟩ with ⟨n, _, hxn⟩
        refine ⟨2 * n + 3, ?_⟩
        rw [extendToRat_pos_branch, hxn, cayleyTransform_cayleyInverse (by linarith)]

/-- Symmetric alternation $y_0, -y_0, y_1, -y_1, \dots$ converting a repetition-free enumeration
$(y_k)_{k \ge 0}$ of $(0, 1) \cap \mathbb{Q}$ into a repetition-free enumeration of
$(-1, 1) \cap \mathbb{Q} \setminus \{0\}$. -/
def symmetrizeUnitEnum (y : ℕ → ℚ) (n : ℕ) : ℚ :=
  if Even n then y (n / 2) else -y (n / 2)

theorem symmetrizeUnitEnum_def (y : ℕ → ℚ) (n : ℕ) :
    symmetrizeUnitEnum y n = if Even n then y (n / 2) else -y (n / 2) := by
  unfold symmetrizeUnitEnum; rfl

theorem symmetrizeUnitEnum_bijOn {y : ℕ → ℚ}
    (hy : Set.BijOn y Set.univ {q : ℚ | 0 < q ∧ q < 1}) :
    Set.BijOn (symmetrizeUnitEnum y) Set.univ {q : ℚ | -1 < q ∧ q < 1 ∧ q ≠ 0} := by
  have hy_mem : ∀ k, 0 < y k ∧ y k < 1 := fun k ↦ hy.mapsTo (Set.mem_univ k)
  have hy_inj : Function.Injective y := fun a b h ↦ hy.injOn (Set.mem_univ a) (Set.mem_univ b) h
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    unfold symmetrizeUnitEnum
    split_ifs <;> have hk := hy_mem (n / 2)
    · exact ⟨by linarith [hk.1], hk.2, ne_of_gt hk.1⟩
    · exact ⟨by linarith [hk.2], by linarith [hk.1], neg_ne_zero.mpr (ne_of_gt hk.1)⟩
  · intro n₁ _ n₂ _ heq
    unfold symmetrizeUnitEnum at heq
    split_ifs at heq with h₁ h₂ h₂
    · have := hy_inj heq; rcases h₁ with ⟨k₁, rfl⟩; rcases h₂ with ⟨k₂, rfl⟩; omega
    · linarith [(hy_mem (n₁ / 2)).1, (hy_mem (n₂ / 2)).1]
    · linarith [(hy_mem (n₁ / 2)).1, (hy_mem (n₂ / 2)).1]
    · have := hy_inj (neg_inj.mp heq)
      rcases Nat.not_even_iff_odd.mp h₁ with ⟨k₁, rfl⟩
      rcases Nat.not_even_iff_odd.mp h₂ with ⟨k₂, rfl⟩
      omega
  · rintro q ⟨hq0, hq1, hqne⟩
    rcases lt_or_gt_of_ne hqne with hneg | hpos
    · rcases hy.surjOn ⟨neg_pos.mpr hneg, neg_lt.mp hq0⟩ with ⟨k, _, hyk⟩
      refine ⟨2 * k + 1, Set.mem_univ _, ?_⟩
      unfold symmetrizeUnitEnum
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
      simp [hodd, show (2 * k + 1) / 2 = k by omega, hyk]
    · rcases hy.surjOn ⟨hpos, hq1⟩ with ⟨k, _, hyk⟩
      refine ⟨2 * k, Set.mem_univ _, ?_⟩
      unfold symmetrizeUnitEnum
      have hev : Even (2 * k) := ⟨k, by ring⟩
      simp [hev, show (2 * k) / 2 = k by omega, hyk]

/-- Explicit equivalence $\mathbb{N} \simeq \mathbb{Q}$ generated from the imbalance sieve via
sign symmetrization and the Cayley transform. -/
noncomputable def sieveRatEquiv : ℕ ≃ ℚ :=
  Equiv.ofBijective
    (extendToRat (symmetrizeUnitEnum sieveUnitRatEnum))
    (extendToRat_bijective (symmetrizeUnitEnum_bijOn sieveUnitRatEnum_bijOn))

@[simp]
theorem sieveRatEquiv_apply (n : ℕ) :
    sieveRatEquiv n = extendToRat (symmetrizeUnitEnum sieveUnitRatEnum) n := by
  unfold sieveRatEquiv; rfl

/-- Explicit universal-quantifier refutation of Theorem (Extension to $\mathbb{Q}$)
(`main__8_.tex:222-233`) when $(x_n)_{n \ge 0}$ enumerates all of $(-1, 1) \cap \mathbb{Q}$
including $0$: prepending $x_0 = 0$ to a symmetrized enumeration of $(0, 1) \cap \mathbb{Q}$
enumerates $(-1, 1) \cap \mathbb{Q}$ without repetition, yet entries $3$ and $4$ collide with
entries $1$ and $2$. -/
theorem not_forall_extendToRat_bijective :
    ¬ ∀ x : ℕ → ℚ,
      Set.BijOn x Set.univ {q : ℚ | -1 < q ∧ q < 1} →
      Function.Bijective (extendToRat x) := by
  intro hall
  let y := symmetrizeUnitEnum sieveUnitRatEnum
  have hy : Set.BijOn y Set.univ {q : ℚ | -1 < q ∧ q < 1 ∧ q ≠ 0} :=
    symmetrizeUnitEnum_bijOn sieveUnitRatEnum_bijOn
  have hy_mem : ∀ k, -1 < y k ∧ y k < 1 ∧ y k ≠ 0 := fun k ↦ hy.mapsTo (Set.mem_univ k)
  have hy_inj : Function.Injective y := fun a b h ↦ hy.injOn (Set.mem_univ a) (Set.mem_univ b) h
  let x₀ : ℕ → ℚ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => symmetrizeUnitEnum sieveUnitRatEnum k
  have hbij : Set.BijOn x₀ Set.univ {q : ℚ | -1 < q ∧ q < 1} := by
    refine ⟨?_, ?_, ?_⟩
    · intro n _
      rcases n with _ | k
      · change -1 < (0 : ℚ) ∧ (0 : ℚ) < 1; norm_num
      · exact ⟨(hy_mem k).1, (hy_mem k).2.1⟩
    · intro m _ n _ heq
      rcases m with _ | k₁ <;> rcases n with _ | k₂
      · rfl
      · exact absurd heq.symm (hy_mem k₂).2.2
      · exact absurd heq (hy_mem k₁).2.2
      · exact congrArg Nat.succ (hy_inj heq)
    · rintro q ⟨hq0, hq1⟩
      rcases eq_or_ne q 0 with rfl | hqne
      · exact ⟨0, Set.mem_univ _, rfl⟩
      · rcases hy.surjOn ⟨hq0, hq1, hqne⟩ with ⟨k, _, hyk⟩
        exact ⟨k + 1, Set.mem_univ _, hyk⟩
  have hbijective : Function.Bijective (extendToRat x₀) := hall x₀ hbij
  exact absurd (hbijective.injective (extendToRat_zero_collides (x := x₀) rfl).1) (by decide)

/-- Standing-hypothesis non-vacuity witness for Theorem (Extension to $\mathbb{Q}$):
$(-1, 1) \cap \mathbb{Q}$ admits an explicit bijection from $\mathbb{N}$, obtained by prepending
$0$ to `symmetrizeUnitEnum sieveUnitRatEnum`. -/
theorem exists_bijOn_Ioo_neg_one_one :
    ∃ x : ℕ → ℚ, Set.BijOn x Set.univ {q : ℚ | -1 < q ∧ q < 1} := by
  let y := symmetrizeUnitEnum sieveUnitRatEnum
  have hy : Set.BijOn y Set.univ {q : ℚ | -1 < q ∧ q < 1 ∧ q ≠ 0} :=
    symmetrizeUnitEnum_bijOn sieveUnitRatEnum_bijOn
  have hy_mem : ∀ k, -1 < y k ∧ y k < 1 ∧ y k ≠ 0 := fun k ↦ hy.mapsTo (Set.mem_univ k)
  have hy_inj : Function.Injective y := fun a b h ↦ hy.injOn (Set.mem_univ a) (Set.mem_univ b) h
  let x₀ : ℕ → ℚ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => y k
  refine ⟨x₀, ?_, ?_, ?_⟩
  · intro n _
    rcases n with _ | k
    · change -1 < (0 : ℚ) ∧ (0 : ℚ) < 1; norm_num
    · exact ⟨(hy_mem k).1, (hy_mem k).2.1⟩
  · intro m _ n _ heq
    rcases m with _ | k₁ <;> rcases n with _ | k₂
    · rfl
    · exact absurd heq.symm (hy_mem k₂).2.2
    · exact absurd heq (hy_mem k₁).2.2
    · exact congrArg Nat.succ (hy_inj heq)
  · rintro q ⟨hq0, hq1⟩
    rcases eq_or_ne q 0 with rfl | hqne
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · rcases hy.surjOn ⟨hq0, hq1, hqne⟩ with ⟨k, _, hyk⟩
      exact ⟨k + 1, Set.mem_univ _, hyk⟩

/-- Strong refutation of Theorem (Extension to $\mathbb{Q}$) (`main__8_.tex:222-233`): for any
sequence $(x_n)_{n \ge 0}$ surjecting onto $(-1, 1) \cap \mathbb{Q}$, some index $k$ satisfies
$x_k = 0$, whence `extendToRat x (2 * k + 3) = 1 = extendToRat x 1`, contradicting
injectivity. -/
theorem extendToRat_not_injective_of_surjOn {x : ℕ → ℚ}
    (hx : Set.SurjOn x Set.univ {q : ℚ | -1 < q ∧ q < 1}) :
    ¬ Function.Injective (extendToRat x) := by
  intro hinj
  rcases hx (by norm_num : (0 : ℚ) ∈ {q : ℚ | -1 < q ∧ q < 1}) with ⟨k, _, hxk⟩
  have heq : extendToRat x (2 * k + 3) = extendToRat x 1 := by
    rw [extendToRat_pos_branch, extendToRat_one, hxk, cayleyTransform_def]
    norm_num
  exact absurd (hinj heq) (by omega)

end Papers.arxiv_2510_22635
