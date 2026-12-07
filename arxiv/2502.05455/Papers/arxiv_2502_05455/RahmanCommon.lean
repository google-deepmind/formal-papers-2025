module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05455.SiteLattice
import Mathlib.Data.Nat.Choose.Sum

/-!
# Type (1) and Type (2) Rahman Markov Chains, Reversibility, and Sharp Connectivity

Formalizes the shared Section 4 Markov-chain framework for Type (1) and Type (2) Rahman
polynomials:
- Binomial distribution `binomialDist` and column-stochastic Markov kernels
  `rahmanKernel1`, `rahmanKernel2`,
- Exact characterization `rahmanKernel2_pos_iff` of Type (2) support, general counterexample
  `rahmanKernel2_not_strictly_pos_counterexample` to literal Type (2) strict positivity,
  concrete `n = 2, N = 3` witness, and two-step strict positivity repair `rahmanKernel2_sq_pos`,
- Stationary parameters `rahmanStationary1`, `rahmanStationary2` and reversibility for both
  kernels.

## Source correspondence

Formalizes Section 4 (`main.tex:567-637`, equations `(4.2)`–`(4.8)`, `(II.2.12)`, `(II.2.17)`, and
the Type (2) connectivity discrepancy at `main.tex:598-612, 687`) of `arXiv:2502.05455v2`.
-/

namespace Papers.arxiv_2502_05455

public section

noncomputable section

theorem rahman_prod_sum_piFinset {ι α R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (s : ι → Finset α) (f : ι → α → R) :
    (∏ i : ι, ∑ a ∈ s i, f i a) = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) := by
  have hcoe : ∀ i : ι, (∑ a ∈ s i, f i a) = ∑ a : ↥(s i), f i a.1 :=
    fun i ↦ (Finset.sum_coe_sort (s i) (f i)).symm
  simp_rw [hcoe]
  rw [Fintype.prod_sum]
  let e : ((i : ι) → ↥(s i)) ≃ ↥(Fintype.piFinset s) :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.2 fun i ↦ (g i).2⟩
      invFun := fun g i ↦ ⟨g.1 i, (Fintype.mem_piFinset.1 g.2) i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e (fun g ↦ ∏ i : ι, f i (g i).1)
    (fun g ↦ ∏ i : ι, f i (g.1 i)) (fun _ ↦ rfl)).trans
    (Finset.sum_attach (Fintype.piFinset s) (fun g ↦ ∏ i : ι, f i (g i)))

theorem rahman_sum_dite_bij {α γ M : Type*} [AddCommMonoid M]
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (f : (a : α) → P a → M) (t : Finset γ) (g : γ → M)
    (toFun : (b : γ) → b ∈ t → α)
    (hmem : ∀ b (hb : b ∈ t), toFun b hb ∈ s ∧ P (toFun b hb))
    (hinj : ∀ b₁ (hb₁ : b₁ ∈ t) b₂ (hb₂ : b₂ ∈ t), toFun b₁ hb₁ = toFun b₂ hb₂ → b₁ = b₂)
    (hsurj : ∀ a ∈ s, P a → ∃ b, ∃ hb : b ∈ t, toFun b hb = a)
    (heq : ∀ b (hb : b ∈ t), f (toFun b hb) (hmem b hb).2 = g b) :
    (∑ a ∈ s, if h : P a then f a h else 0) = ∑ b ∈ t, g b := by
  classical
  have hfilt : (∑ a ∈ s, if h : P a then f a h else 0) =
      ∑ a ∈ (s.filter P).attach, f a.1 (Finset.mem_filter.1 a.2).2 := by
    have hsub : (∑ a ∈ s, if h : P a then f a h else 0) =
        ∑ a ∈ s.filter P, if h : P a then f a h else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset P s) fun a ha hnot ↦ ?_).symm
      exact dite_eq_right fun hp ↦ hnot (Finset.mem_filter.2 ⟨ha, hp⟩)
    rw [hsub, ← Finset.sum_attach (s.filter P) (fun a ↦ if h : P a then f a h else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact dite_eq_left (Finset.mem_filter.1 a.2).2
  rw [hfilt]
  refine (Finset.sum_bij
    (fun b hb ↦ ⟨toFun b hb, Finset.mem_filter.2 (hmem b hb)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun b₁ hb₁ b₂ hb₂ h ↦ hinj b₁ hb₁ b₂ hb₂ (congrArg Subtype.val h))
    ?_
    (fun b hb ↦ (heq b hb).symm)).symm
  rintro ⟨a, ha⟩ _
  rcases Finset.mem_filter.1 ha with ⟨has, hpa⟩
  rcases hsurj a has hpa with ⟨b, hb, hba⟩
  exact ⟨b, hb, Subtype.ext hba⟩

theorem rahmanSiteSub_sum_le {n N : ℕ} (x z : Site n N) (h : ∀ i, z.val i ≤ x.val i) :
    ∑ i, (x.val i - z.val i) ≤ N - ∑ i, z.val i := by
  have hs : ∑ i, (x.val i - z.val i) = ∑ i, x.val i - ∑ i, z.val i :=
    Finset.sum_tsub_distrib _ fun i _ ↦ h i
  have hx := x.sum_le
  omega

/-! ### 1. Binomial Distribution -/

/-- Binomial probability weight `W₁(x, y, α) = \binom{y}{x} α^x (1 - α)^{y - x}`. -/
def binomialDist (x y : ℕ) (α : ℝ) : ℝ :=
  (y.choose x : ℝ) * α ^ x * (1 - α) ^ (y - x)

theorem binomialDist_def (x y : ℕ) (α : ℝ) :
    binomialDist x y α = (y.choose x : ℝ) * α ^ x * (1 - α) ^ (y - x) := (rfl)

theorem binomialDist_eq_zero_of_lt {x y : ℕ} (h : y < x) (α : ℝ) :
    binomialDist x y α = 0 := by
  simp [binomialDist_def, Nat.choose_eq_zero_of_lt h]

theorem binomialDist_nonneg {x y : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ binomialDist x y α := by
  rw [binomialDist_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.2 h1) _)

theorem binomialDist_pos {x y : ℕ} {α : ℝ} (hxy : x ≤ y) (h0 : 0 < α) (h1 : α < 1) :
    0 < binomialDist x y α := by
  rw [binomialDist_def]
  exact mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos hxy)) (pow_pos h0 _))
    (pow_pos (sub_pos.2 h1) _)

theorem sum_binomialDist_eq_one (y : ℕ) (α : ℝ) :
    ∑ x ∈ Finset.range (y + 1), binomialDist x y α = 1 := by
  have h := add_pow α (1 - α) y
  have h1 : α + (1 - α) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binomialDist_def]
  ring

private lemma sum_site_prod_binomialDist_eq_one {n N : ℕ} (α : Fin n → ℝ) (y : Site n N) :
    (∑ z : Site n N,
      if ∀ i, z.val i ≤ y.val i then ∏ i, binomialDist (z.val i) (y.val i) (α i) else 0) = 1 := by
  classical
  let s : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (y.val i + 1)
  have hsum :
      (∑ z : Site n N,
        if ∀ i, z.val i ≤ y.val i then ∏ i, binomialDist (z.val i) (y.val i) (α i) else 0) =
      ∑ g ∈ s, ∏ i, binomialDist (g i) (y.val i) (α i) := by
    have hsplit : ∀ z : Site n N,
        (if ∀ i, z.val i ≤ y.val i then ∏ i, binomialDist (z.val i) (y.val i) (α i) else 0) =
        (if _ : ∀ i, z.val i ≤ y.val i then
          ∏ i, binomialDist (z.val i) (y.val i) (α i) else 0) :=
      fun _ ↦ rfl
    simp_rw [hsplit]
    refine rahman_sum_dite_bij Finset.univ (fun z : Site n N ↦ ∀ i, z.val i ≤ y.val i)
      (fun z _ ↦ ∏ i, binomialDist (z.val i) (y.val i) (α i)) s
      (fun g ↦ ∏ i, binomialDist (g i) (y.val i) (α i))
      (fun g hg ↦ ⟨g, (Finset.sum_le_sum fun i _ ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hg) i))).trans y.sum_le⟩)
      (fun g hg ↦ ⟨Finset.mem_univ _, fun i ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hg) i))⟩)
      (fun _ _ _ _ h ↦ congrArg Site.val h)
      (fun z _ hz ↦ ⟨z.val, Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (hz i)), Site.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  dsimp only [s]
  rw [← rahman_prod_sum_piFinset (s := fun i ↦ Finset.range (y.val i + 1))
    (f := fun i k ↦ binomialDist k (y.val i) (α i))]
  exact Finset.prod_eq_one fun i _ ↦ sum_binomialDist_eq_one (y.val i) (α i)

/-! ### 2. Type (1) and Type (2) Markov Chain Kernels -/

/-- Type (1) Rahman Markov chain transition kernel `K^{(1)}(x, y)`. -/
def rahmanKernel1 {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) : ℝ :=
  ∑ z : Site n N,
    if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
      multinomialDist (N := N - ∑ i, z.val i) β
        ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
        ∏ i, binomialDist (z.val i) (y.val i) (α i)
    else 0

theorem rahmanKernel1_def {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) :
    rahmanKernel1 α β x y =
      ∑ z : Site n N,
        if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
          multinomialDist (N := N - ∑ i, z.val i) β
            ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0 := (rfl)

/-- Type (2) Rahman Markov chain transition kernel `K^{(2)}(x, y)`. -/
def rahmanKernel2 {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) : ℝ :=
  ∑ z : Site n N,
    if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
        ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
      multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
        ∏ i, binomialDist (z.val i) (y.val i) (α i)
    else 0

theorem rahmanKernel2_def {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) :
    rahmanKernel2 α β x y =
      ∑ z : Site n N,
        if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
          multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0 := (rfl)

private def siteShiftAdd {n N M : ℕ} (z : Site n N) (w : Site n M)
    (hM : M + ∑ i, z.val i ≤ N) : Site n N :=
  ⟨fun i ↦ w.val i + z.val i, by
    rw [Finset.sum_add_distrib]
    exact (Nat.add_le_add_right w.sum_le _).trans hM⟩

private lemma siteShiftAdd_sub {n N M : ℕ} (z : Site n N) (w : Site n M)
    (hM : M + ∑ i, z.val i ≤ N) :
    (⟨fun i ↦ (siteShiftAdd z w hM).val i - z.val i, by
      simpa [siteShiftAdd, Nat.add_sub_cancel] using w.sum_le⟩ : Site n M) = w := by
  ext i
  exact Nat.add_sub_cancel _ _

private lemma sum_site_dite_shift {R : Type*} [AddCommMonoid R] {n N M : ℕ}
    (z : Site n N) (hM : M + ∑ i, z.val i ≤ N)
    (f : (x : Site n N) → (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ M → R) :
    (∑ x : Site n N,
      if h : (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ M then f x h else 0) =
    ∑ w : Site n M, f (siteShiftAdd z w hM)
      ⟨fun i ↦ Nat.le_add_left _ _, by
        simpa [siteShiftAdd, Nat.add_sub_cancel] using w.sum_le⟩ := by
  classical
  refine rahman_sum_dite_bij Finset.univ
    (fun x : Site n N ↦ (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ M) f
    Finset.univ
    (fun w ↦ f (siteShiftAdd z w hM)
      ⟨fun i ↦ Nat.le_add_left _ _, by
        simpa [siteShiftAdd, Nat.add_sub_cancel] using w.sum_le⟩)
    (fun w _ ↦ siteShiftAdd z w hM)
    (fun w _ ↦ ⟨Finset.mem_univ _, fun i ↦ Nat.le_add_left _ _,
      by simpa [siteShiftAdd, Nat.add_sub_cancel] using w.sum_le⟩)
    (fun w₁ _ w₂ _ h ↦ by
      ext i
      have hi := congrFun (congrArg Site.val h) i
      dsimp [siteShiftAdd] at hi
      omega)
    (fun x _ hx ↦ ⟨⟨fun i ↦ x.val i - z.val i, hx.2⟩, Finset.mem_univ _, by
      ext i
      exact Nat.sub_add_cancel (hx.1 i)⟩)
    (fun _ _ ↦ rfl)

private lemma sum_rahman_shift1 {R : Type*} [AddCommMonoid R] {n N : ℕ} (y z : Site n N)
    (hy : ∀ i, z.val i ≤ y.val i) (f : Site n (N - ∑ i, z.val i) → Site n N → R) :
    (∑ x : Site n N,
      if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
        f ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ x
      else 0) =
    ∑ w : Site n (N - ∑ i, z.val i),
      f w (siteShiftAdd z w (by have := z.sum_le; omega)) := by
  classical
  have hM : (N - ∑ i, z.val i) + ∑ i, z.val i ≤ N := by have := z.sum_le; omega
  have hrew : ∀ x : Site n N,
      (if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
        f ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ x
      else 0) =
      if h : (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ N - ∑ i, z.val i then
        f ⟨fun i ↦ x.val i - z.val i, h.2⟩ x
      else 0 := by
    intro x
    by_cases hx : ∀ i, z.val i ≤ x.val i
    · have hb : ∑ i, (x.val i - z.val i) ≤ N - ∑ i, z.val i := rahmanSiteSub_sum_le x z hx
      rw [dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hb⟩]
    · rw [dite_eq_right fun h ↦ hx h.1, dite_eq_right fun h ↦ hx h.1]
  rw [Finset.sum_congr rfl fun x _ ↦ hrew x, sum_site_dite_shift z hM]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [siteShiftAdd_sub]

private lemma sum_rahman_shift2 {R : Type*} [AddCommMonoid R] {n N : ℕ} (y z : Site n N)
    (hy : ∀ i, z.val i ≤ y.val i) (f : Site n (N - ∑ i, y.val i) → Site n N → R) :
    (∑ x : Site n N,
      if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
          ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
        f ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ x
      else 0) =
    ∑ w : Site n (N - ∑ i, y.val i),
      f w (siteShiftAdd z w (by
        have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
        have hys := y.sum_le
        omega)) := by
  classical
  have hM : (N - ∑ i, y.val i) + ∑ i, z.val i ≤ N := by
    have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
    have hys := y.sum_le
    omega
  have hrew : ∀ x : Site n N,
      (if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
          ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
        f ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ x
      else 0) =
      if h : (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
        f ⟨fun i ↦ x.val i - z.val i, h.2⟩ x
      else 0 := by
    intro x
    by_cases hx : (∀ i, z.val i ≤ x.val i) ∧ ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i
    · rw [dite_eq_left ⟨hx.1, hy, hx.2⟩, dite_eq_left hx]
    · rw [dite_eq_right fun h ↦ hx ⟨h.1, h.2.2⟩, dite_eq_right hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hrew x, sum_site_dite_shift z hM]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [siteShiftAdd_sub]

theorem sum_rahmanKernel1_eq_one {n N : ℕ} (α β : Fin n → ℝ) (y : Site n N) :
    ∑ x : Site n N, rahmanKernel1 α β x y = 1 := by
  classical
  simp_rw [rahmanKernel1_def]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Site n N,
      (∑ x : Site n N,
        if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
          multinomialDist (N := N - ∑ i, z.val i) β
            ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0) =
      if ∀ i, z.val i ≤ y.val i then
        ∏ i, binomialDist (z.val i) (y.val i) (α i)
      else 0 := by
    intro z
    by_cases hy : ∀ i, z.val i ≤ y.val i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]
      rw [sum_rahman_shift1 y z hy
        (fun w _ ↦ multinomialDist β w * ∏ i, binomialDist (z.val i) (y.val i) (α i))]
      rw [← Finset.sum_mul, sum_multinomialDist_eq_one, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact Finset.sum_eq_zero fun x _ ↦ dite_eq_right fun h ↦ hy h.2
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  exact sum_site_prod_binomialDist_eq_one α y

theorem sum_rahmanKernel2_eq_one {n N : ℕ} (α β : Fin n → ℝ) (y : Site n N) :
    ∑ x : Site n N, rahmanKernel2 α β x y = 1 := by
  classical
  simp_rw [rahmanKernel2_def]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Site n N,
      (∑ x : Site n N,
        if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
          multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0) =
      if ∀ i, z.val i ≤ y.val i then
        ∏ i, binomialDist (z.val i) (y.val i) (α i)
      else 0 := by
    intro z
    by_cases hy : ∀ i, z.val i ≤ y.val i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]
      rw [sum_rahman_shift2 y z hy
        (fun w _ ↦ multinomialDist β w * ∏ i, binomialDist (z.val i) (y.val i) (α i))]
      rw [← Finset.sum_mul, sum_multinomialDist_eq_one, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact Finset.sum_eq_zero fun x _ ↦ dite_eq_right fun h ↦ hy h.2.1
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  exact sum_site_prod_binomialDist_eq_one α y

theorem rahmanKernel1_nonneg {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1) (hβ0 : ∀ i, 0 ≤ β i) (hβsum : ∑ i, β i ≤ 1)
    (x y : Site n N) : 0 ≤ rahmanKernel1 α β x y := by
  rw [rahmanKernel1_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (multinomialDist_nonneg hβ0 hβsum _)
      (Finset.prod_nonneg fun i _ ↦ binomialDist_nonneg (hα0 i) (hα1 i))
  · exact le_rfl

theorem rahmanKernel1_pos {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (x y : Site n N) : 0 < rahmanKernel1 α β x y := by
  rw [rahmanKernel1_def]
  have hnonneg : ∀ z ∈ (Finset.univ : Finset (Site n N)), 0 ≤
      if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
        multinomialDist (N := N - ∑ i, z.val i) β
          ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
          ∏ i, binomialDist (z.val i) (y.val i) (α i)
      else 0 := by
    intro z _
    split_ifs
    · exact mul_nonneg (multinomialDist_nonneg (fun i ↦ (hβ0 i).le) hβsum.le _)
        (Finset.prod_nonneg fun i _ ↦ binomialDist_nonneg (hα0 i).le (hα1 i).le)
    · exact le_rfl
  have hz0 : (∀ i, (0 : Site n N).val i ≤ x.val i) ∧ (∀ i, (0 : Site n N).val i ≤ y.val i) :=
    ⟨fun i ↦ Nat.zero_le _, fun i ↦ Nat.zero_le _⟩
  have hpos0 : 0 <
      if h : (∀ i, (0 : Site n N).val i ≤ x.val i) ∧ (∀ i, (0 : Site n N).val i ≤ y.val i) then
        multinomialDist (N := N - ∑ i, (0 : Site n N).val i) β
          ⟨fun i ↦ x.val i - (0 : Site n N).val i, rahmanSiteSub_sum_le x 0 h.1⟩ *
          ∏ i, binomialDist ((0 : Site n N).val i) (y.val i) (α i)
      else 0 := by
    rw [dite_eq_left hz0]
    exact mul_pos (multinomialDist_pos hβ0 hβsum _)
      (Finset.prod_pos fun i _ ↦ binomialDist_pos (Nat.zero_le _) (hα0 i) (hα1 i))
  exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg (Finset.mem_univ 0))

theorem rahmanKernel2_nonneg {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1) (hβ0 : ∀ i, 0 ≤ β i) (hβsum : ∑ i, β i ≤ 1)
    (x y : Site n N) : 0 ≤ rahmanKernel2 α β x y := by
  rw [rahmanKernel2_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (multinomialDist_nonneg hβ0 hβsum _)
      (Finset.prod_nonneg fun i _ ↦ binomialDist_nonneg (hα0 i) (hα1 i))
  · exact le_rfl

/-! ### 3. Sharp Connectivity Characterization and Counterexample for `rahmanKernel2` -/

private lemma sum_max_le_of_rahmanKernel2_cond {n N : ℕ} {x y z : Site n N}
    (h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
      ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i) :
    ∑ i, max (x.val i) (y.val i) ≤ N := by
  have hpt : ∀ i, max (x.val i) (y.val i) ≤ (x.val i - z.val i) + y.val i := by
    intro i
    have hzx := h.1 i
    have hzy := h.2.1 i
    omega
  have hsum : ∑ i, max (x.val i) (y.val i) ≤ ∑ i, (x.val i - z.val i) + ∑ i, y.val i := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum fun i _ ↦ hpt i
  have hys := y.sum_le
  have h22 := h.2.2
  omega

theorem rahmanKernel2_eq_zero_of_lt {n N : ℕ} (α β : Fin n → ℝ) {x y : Site n N}
    (hlt : N < ∑ i, max (x.val i) (y.val i)) :
    rahmanKernel2 α β x y = 0 := by
  rw [rahmanKernel2_def]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  exact dite_eq_right fun h ↦ absurd (sum_max_le_of_rahmanKernel2_cond h) (not_le_of_gt hlt)

theorem rahmanKernel2_pos_iff {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (x y : Site n N) :
    0 < rahmanKernel2 α β x y ↔ ∑ i, max (x.val i) (y.val i) ≤ N := by
  constructor
  · intro hpos
    by_contra hnot
    have hzero := rahmanKernel2_eq_zero_of_lt α β (lt_of_not_ge hnot)
    linarith
  · intro hle
    let z₀ : Site n N :=
      ⟨fun i ↦ min (x.val i) (y.val i),
        (Finset.sum_le_sum fun i _ ↦ min_le_left _ _).trans x.sum_le⟩
    have hz₀ : (∀ i, z₀.val i ≤ x.val i) ∧ (∀ i, z₀.val i ≤ y.val i) ∧
        ∑ i, (x.val i - z₀.val i) ≤ N - ∑ i, y.val i := by
      refine ⟨fun i ↦ min_le_left _ _, fun i ↦ min_le_right _ _, ?_⟩
      have hpt : ∀ i, (x.val i - z₀.val i) + y.val i = max (x.val i) (y.val i) := by
        intro i
        dsimp [z₀]
        omega
      have hsum : ∑ i, (x.val i - z₀.val i) + ∑ i, y.val i = ∑ i, max (x.val i) (y.val i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hpt i
      have hys := y.sum_le
      omega
    rw [rahmanKernel2_def]
    have hnonneg : ∀ z ∈ (Finset.univ : Finset (Site n N)), 0 ≤
        if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
          multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0 := by
      intro z _
      split_ifs
      · exact mul_nonneg (multinomialDist_nonneg (fun i ↦ (hβ0 i).le) hβsum.le _)
          (Finset.prod_nonneg fun i _ ↦ binomialDist_nonneg (hα0 i).le (hα1 i).le)
      · exact le_rfl
    have hpos0 : 0 <
        if h : (∀ i, z₀.val i ≤ x.val i) ∧ (∀ i, z₀.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z₀.val i) ≤ N - ∑ i, y.val i then
          multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z₀.val i, h.2.2⟩ *
            ∏ i, binomialDist (z₀.val i) (y.val i) (α i)
        else 0 := by
      rw [dite_eq_left hz₀]
      exact mul_pos (multinomialDist_pos hβ0 hβsum _)
        (Finset.prod_pos fun i _ ↦ binomialDist_pos (hz₀.2.1 i) (hα0 i) (hα1 i))
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg (Finset.mem_univ z₀))

theorem rahmanKernel2_not_strictly_pos_counterexample {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (α β : Fin n → ℝ) :
    ∃ x y : Site n N, rahmanKernel2 α β x y = 0 := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let x : Site n N := ⟨fun i ↦ if i = i₀ then N else 0, by simp⟩
  let y : Site n N := ⟨fun i ↦ if i = i₁ then N else 0, by simp⟩
  refine ⟨x, y, rahmanKernel2_eq_zero_of_lt α β ?_⟩
  have hsum : N + N ≤ ∑ i, max (x.val i) (y.val i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi₁]
    have hx0 : max (x.val i₀) (y.val i₀) = N := by simp [x, y, hne]
    have hy1 : max (x.val i₁) (y.val i₁) = N := by simp [x, y, hne.symm]
    rw [hx0, hy1]
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase i₁, max (x.val i) (y.val i) :=
      Nat.zero_le _
    omega
  omega

theorem rahmanKernel2_not_forall_pos {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (α β : Fin n → ℝ) :
    ¬ ∀ x y : Site n N, 0 < rahmanKernel2 α β x y := by
  intro hall
  rcases rahmanKernel2_not_strictly_pos_counterexample (N := N) hn hN α β with ⟨x, y, h0⟩
  have hpos := hall x y
  linarith

theorem rahmanKernel2_counterexample_witness_n2_N3 :
    ∃ (α β : Fin 2 → ℝ),
      (∀ i, 0 < α i ∧ α i < 1) ∧
      (∀ i, 0 < β i ∧ β i < 1) ∧
      ∑ i, β i < 1 ∧
      α 0 ≠ α 1 ∧
      β 0 ≠ β 1 ∧
      (∀ i j, α i ≠ β j) ∧
      (∃ x y : Site 2 3, rahmanKernel2 α β x y = 0) ∧
      ¬ (∀ x y : Site 2 3, 0 < rahmanKernel2 α β x y) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 1 / 2
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 5
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [α]
  · intro i
    fin_cases i <;> norm_num [β]
  · simp [Fin.sum_univ_two, β]; norm_num
  · norm_num [α]
  · norm_num [β]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [α, β]
  · exact rahmanKernel2_not_strictly_pos_counterexample (n := 2) (N := 3)
      (by decide) (by decide) α β
  · exact rahmanKernel2_not_forall_pos (n := 2) (N := 3) (by decide) (by decide) α β

theorem rahmanKernel2_sq_pos {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (x y : Site n N) :
    0 < ∑ z : Site n N, rahmanKernel2 α β x z * rahmanKernel2 α β z y := by
  have hnonneg : ∀ z ∈ (Finset.univ : Finset (Site n N)),
      0 ≤ rahmanKernel2 α β x z * rahmanKernel2 α β z y := fun z _ ↦
    mul_nonneg (rahmanKernel2_nonneg (fun i ↦ (hα0 i).le) (fun i ↦ (hα1 i).le)
      (fun i ↦ (hβ0 i).le) hβsum.le x z)
      (rahmanKernel2_nonneg (fun i ↦ (hα0 i).le) (fun i ↦ (hα1 i).le)
      (fun i ↦ (hβ0 i).le) hβsum.le z y)
  have hx0 : 0 < rahmanKernel2 α β x 0 := by
    rw [rahmanKernel2_pos_iff hα0 hα1 hβ0 hβsum]
    simpa using x.sum_le
  have h0y : 0 < rahmanKernel2 α β 0 y := by
    rw [rahmanKernel2_pos_iff hα0 hα1 hβ0 hβsum]
    simpa using y.sum_le
  exact lt_of_lt_of_le (mul_pos hx0 h0y) (Finset.single_le_sum hnonneg (Finset.mem_univ 0))

/-! ### 4. Stationary Distributions, Reversibility, Hamiltonian, and Generating Functions -/

/-- Normalization denominator `D₁ = 1 + ∑ k, αₖ βₖ / (1 - αₖ)` for Type (1). -/
def rahmanDenom1 {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  1 + ∑ k, α k * β k / (1 - α k)

theorem rahmanDenom1_def {n : ℕ} (α β : Fin n → ℝ) :
    rahmanDenom1 α β = 1 + ∑ k, α k * β k / (1 - α k) := (rfl)

theorem rahmanDenom1_pos {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) :
    0 < rahmanDenom1 α β := by
  rw [rahmanDenom1_def]
  have hsum : 0 ≤ ∑ k, α k * β k / (1 - α k) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hα0 k) (hβ0 k)) (sub_pos.2 (hα1 k)).le
  linarith

/-- Type (1) stationary probability parameter `ηᵢ = βᵢ / ((1 - αᵢ) D₁)`. -/
def rahmanStationary1 {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) : ℝ :=
  β i / (1 - α i) / rahmanDenom1 α β

theorem rahmanStationary1_def {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    rahmanStationary1 α β i = β i / (1 - α i) / rahmanDenom1 α β := (rfl)

theorem rahmanStationary1_nonneg {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) (i : Fin n) :
    0 ≤ rahmanStationary1 α β i := by
  rw [rahmanStationary1_def]
  exact div_nonneg (div_nonneg (hβ0 i) (sub_pos.2 (hα1 i)).le)
    (rahmanDenom1_pos hα0 hα1 hβ0).le

theorem rahmanStationary1_pos {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (i : Fin n) :
    0 < rahmanStationary1 α β i := by
  rw [rahmanStationary1_def]
  exact div_pos (div_pos (hβ0 i) (sub_pos.2 (hα1 i)))
    (rahmanDenom1_pos hα0 hα1 fun j ↦ (hβ0 j).le)

theorem one_sub_sum_rahmanStationary1 {n : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : rahmanDenom1 α β ≠ 0) :
    1 - ∑ i, rahmanStationary1 α β i = (1 - ∑ i, β i) / rahmanDenom1 α β := by
  simp_rw [rahmanStationary1_def]
  rw [← Finset.sum_div, one_sub_div hD, rahmanDenom1_def]
  congr 1
  have hsub :
      (1 + ∑ k, α k * β k / (1 - α k)) - ∑ i, β i / (1 - α i) =
        1 + ∑ i, (α i * β i / (1 - α i) - β i / (1 - α i)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hpt : ∀ i, α i * β i / (1 - α i) - β i / (1 - α i) = -β i := by
    intro i
    have hi : 1 - α i ≠ 0 := sub_ne_zero.2 (hα i).symm
    field_simp
    ring
  simp_rw [hpt, Finset.sum_neg_distrib]
  ring

theorem sum_rahmanStationary1_lt_one {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i)
    (hβsum : ∑ i, β i < 1) :
    ∑ i, rahmanStationary1 α β i < 1 := by
  rw [← sub_pos, one_sub_sum_rahmanStationary1 (fun i ↦ (hα1 i).ne)
    (rahmanDenom1_pos hα0 hα1 hβ0).ne']
  exact div_pos (sub_pos.2 hβsum) (rahmanDenom1_pos hα0 hα1 hβ0)

theorem sum_rahmanStationary1_le_one {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i)
    (hβsum : ∑ i, β i ≤ 1) :
    ∑ i, rahmanStationary1 α β i ≤ 1 := by
  rw [← sub_nonneg, one_sub_sum_rahmanStationary1 (fun i ↦ (hα1 i).ne)
    (rahmanDenom1_pos hα0 hα1 hβ0).ne']
  exact div_nonneg (sub_nonneg.2 hβsum) (rahmanDenom1_pos hα0 hα1 hβ0).le

/-- Normalization denominator `D₂ = 1 + ∑ k, βₖ / (1 - αₖ)` for Type (2). -/
def rahmanDenom2 {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  1 + ∑ k, β k / (1 - α k)

theorem rahmanDenom2_def {n : ℕ} (α β : Fin n → ℝ) :
    rahmanDenom2 α β = 1 + ∑ k, β k / (1 - α k) := (rfl)

theorem rahmanDenom2_pos {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) :
    0 < rahmanDenom2 α β := by
  rw [rahmanDenom2_def]
  have hsum : 0 ≤ ∑ k, β k / (1 - α k) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (hβ0 k) (sub_pos.2 (hα1 k)).le
  linarith

/-- Type (2) stationary probability parameter `ηᵢ = βᵢ / ((1 - αᵢ) D₂)`. -/
def rahmanStationary2 {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) : ℝ :=
  β i / (1 - α i) / rahmanDenom2 α β

theorem rahmanStationary2_def {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    rahmanStationary2 α β i = β i / (1 - α i) / rahmanDenom2 α β := (rfl)

theorem rahmanStationary2_nonneg {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) (i : Fin n) :
    0 ≤ rahmanStationary2 α β i := by
  rw [rahmanStationary2_def]
  exact div_nonneg (div_nonneg (hβ0 i) (sub_pos.2 (hα1 i)).le)
    (rahmanDenom2_pos hα1 hβ0).le

theorem rahmanStationary2_pos {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (i : Fin n) :
    0 < rahmanStationary2 α β i := by
  rw [rahmanStationary2_def]
  exact div_pos (div_pos (hβ0 i) (sub_pos.2 (hα1 i)))
    (rahmanDenom2_pos hα1 fun j ↦ (hβ0 j).le)

theorem one_sub_sum_rahmanStationary2 {n : ℕ} {α β : Fin n → ℝ}
    (hD : rahmanDenom2 α β ≠ 0) :
    1 - ∑ i, rahmanStationary2 α β i = 1 / rahmanDenom2 α β := by
  simp_rw [rahmanStationary2_def]
  rw [← Finset.sum_div, one_sub_div hD, rahmanDenom2_def]
  congr 1
  ring

theorem sum_rahmanStationary2_lt_one {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) :
    ∑ i, rahmanStationary2 α β i < 1 := by
  rw [← sub_pos, one_sub_sum_rahmanStationary2 (rahmanDenom2_pos hα1 hβ0).ne']
  exact one_div_pos.2 (rahmanDenom2_pos hα1 hβ0)

theorem sum_rahmanStationary2_le_one {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 ≤ β i) :
    ∑ i, rahmanStationary2 α β i ≤ 1 :=
  (sum_rahmanStationary2_lt_one hα1 hβ0).le

private lemma choose_cast_eq_div {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  have hch := Nat.choose_mul_factorial_mul_factorial h
  have hchR : (a.choose b : ℝ) * ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) =
      (a.factorial : ℝ) := by
    exact_mod_cast (by
      rw [← mul_assoc]
      exact hch : a.choose b * (b.factorial * (a - b).factorial) = a.factorial)
  have hd : (b.factorial : ℝ) * ((a - b).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  exact (eq_div_iff_mul_eq hd).2 hchR

private lemma stationary_mul_pow_eq {n N : ℕ} {α β η : Fin n → ℝ} {c D : ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : D ≠ 0)
    (hη : ∀ i, η i = β i / (1 - α i) / D) (hc : 1 - ∑ i, η i = c / D) (y : Site n N) :
    (1 - ∑ i, η i) ^ (N - ∑ i, y.val i) * (∏ i, η i ^ y.val i) =
      (D ^ N)⁻¹ * c ^ (N - ∑ i, y.val i) *
        (∏ i, β i ^ y.val i) * (∏ i, ((1 - α i) ^ y.val i)⁻¹) := by
  rw [hc]
  simp_rw [hη, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hDpow : D ^ (N - ∑ i, y.val i) * D ^ (∑ i, y.val i) = D ^ N := by
    rw [← pow_add, Nat.sub_add_cancel y.sum_le]
  have hD1 : D ^ (N - ∑ i, y.val i) ≠ 0 := pow_ne_zero _ hD
  have hD2 : D ^ (∑ i, y.val i) ≠ 0 := pow_ne_zero _ hD
  have h1a : (∏ i, (1 - α i) ^ y.val i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (sub_ne_zero.2 (hα i).symm)
  rw [Finset.prod_inv_distrib, ← hDpow]
  field_simp

private lemma rahmanKernel_term_symm_core {n N M : ℕ} {α β η : Fin n → ℝ} {c D : ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : D ≠ 0)
    (hη : ∀ i, η i = β i / (1 - α i) / D) (hc : 1 - ∑ i, η i = c / D)
    (x y z : Site n N) (w : Site n M) (hw : ∀ i, w.val i = x.val i - z.val i)
    (hx : ∀ i, z.val i ≤ x.val i) (hy : ∀ i, z.val i ≤ y.val i) :
    multinomialDist β w * (∏ i, binomialDist (z.val i) (y.val i) (α i)) *
        multinomialDist η y =
      ((M.factorial : ℝ) * (N.factorial : ℝ)) /
        ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((z.val i).factorial : ℝ)) *
          ((M - ∑ i, (x.val i - z.val i)).factorial : ℝ) *
          ((N - ∑ i, y.val i).factorial : ℝ)) *
        (D ^ N)⁻¹ *
        ((1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) * c ^ (N - ∑ i, y.val i)) *
        (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ *
          β i ^ (x.val i + y.val i - z.val i)) := by
  have hfac :
      (siteMultiChoose w : ℝ) * (∏ i, ((y.val i).choose (z.val i) : ℝ)) *
          (siteMultiChoose y : ℝ) =
        ((M.factorial : ℝ) * (N.factorial : ℝ)) /
          ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((z.val i).factorial : ℝ)) *
            ((M - ∑ i, (x.val i - z.val i)).factorial : ℝ) *
            ((N - ∑ i, y.val i).factorial : ℝ)) := by
    rw [siteMultiChoose_eq_div, siteMultiChoose_eq_div]
    simp_rw [hw]
    have hch : (∏ i, ((y.val i).choose (z.val i) : ℝ)) =
        (∏ i, ((y.val i).factorial : ℝ)) /
          ((∏ i, ((z.val i).factorial : ℝ)) * (∏ i, ((y.val i - z.val i).factorial : ℝ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ choose_cast_eq_div (hy i)
    rw [hch]
    have h1 : (∏ i, ((x.val i - z.val i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : (∏ i, ((y.val i - z.val i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (∏ i, ((z.val i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h4 : (∏ i, ((y.val i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h5 : ((M - ∑ i, (x.val i - z.val i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h6 : ((N - ∑ i, y.val i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  have hpow :
      (1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) *
          (∏ i, β i ^ (x.val i - z.val i)) *
          (∏ i, α i ^ z.val i * (1 - α i) ^ (y.val i - z.val i)) *
          ((1 - ∑ i, η i) ^ (N - ∑ i, y.val i) * (∏ i, η i ^ y.val i)) =
        (D ^ N)⁻¹ *
          ((1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) * c ^ (N - ∑ i, y.val i)) *
          (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ *
            β i ^ (x.val i + y.val i - z.val i)) := by
    rw [stationary_mul_pow_eq hα hD hη hc y]
    have hβ : (∏ i, β i ^ (x.val i - z.val i)) * (∏ i, β i ^ y.val i) =
        ∏ i, β i ^ (x.val i + y.val i - z.val i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add]
      have hzx := hx i
      congr 1
      omega
    have h1α : (∏ i, (1 - α i) ^ (y.val i - z.val i)) * (∏ i, ((1 - α i) ^ y.val i)⁻¹) =
        ∏ i, ((1 - α i) ^ z.val i)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (1 - α i) ≠ 0 := sub_ne_zero.2 (hα i).symm
      have hy_eq : y.val i = (y.val i - z.val i) + z.val i := (Nat.sub_add_cancel (hy i)).symm
      nth_rw 2 [hy_eq]
      rw [pow_add]
      field_simp
    calc
      (1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) * (∏ i, β i ^ (x.val i - z.val i)) *
          (∏ i, α i ^ z.val i * (1 - α i) ^ (y.val i - z.val i)) *
          ((D ^ N)⁻¹ * c ^ (N - ∑ i, y.val i) *
            (∏ i, β i ^ y.val i) * (∏ i, ((1 - α i) ^ y.val i)⁻¹))
        = (D ^ N)⁻¹ *
            ((1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) * c ^ (N - ∑ i, y.val i)) *
            ((∏ i, α i ^ z.val i) *
              ((∏ i, (1 - α i) ^ (y.val i - z.val i)) * (∏ i, ((1 - α i) ^ y.val i)⁻¹)) *
              ((∏ i, β i ^ (x.val i - z.val i)) * (∏ i, β i ^ y.val i))) := by
          simp only [Finset.prod_mul_distrib]
          ring
      _ = (D ^ N)⁻¹ *
            ((1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) * c ^ (N - ∑ i, y.val i)) *
            (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ *
              β i ^ (x.val i + y.val i - z.val i)) := by
          rw [h1α, hβ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [multinomialDist_def, binomialDist_def]
  simp_rw [hw]
  have hsplit_bin :
      (∏ i, ((y.val i).choose (z.val i) : ℝ) * α i ^ z.val i *
          (1 - α i) ^ (y.val i - z.val i)) =
        (∏ i, ((y.val i).choose (z.val i) : ℝ)) *
          (∏ i, α i ^ z.val i * (1 - α i) ^ (y.val i - z.val i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit_bin]
  calc
    (siteMultiChoose w : ℝ) * (1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) *
        (∏ i, β i ^ (x.val i - z.val i)) *
        ((∏ i, ((y.val i).choose (z.val i) : ℝ)) *
          (∏ i, α i ^ z.val i * (1 - α i) ^ (y.val i - z.val i))) *
        ((siteMultiChoose y : ℝ) * (1 - ∑ i, η i) ^ (N - ∑ i, y.val i) *
          (∏ i, η i ^ y.val i))
      = ((siteMultiChoose w : ℝ) *
            (∏ i, ((y.val i).choose (z.val i) : ℝ)) * (siteMultiChoose y : ℝ)) *
          ((1 - ∑ i, β i) ^ (M - ∑ i, (x.val i - z.val i)) *
            (∏ i, β i ^ (x.val i - z.val i)) *
            (∏ i, α i ^ z.val i * (1 - α i) ^ (y.val i - z.val i)) *
            ((1 - ∑ i, η i) ^ (N - ∑ i, y.val i) * (∏ i, η i ^ y.val i))) := by
        ring
    _ = _ := by
        rw [hfac, hpow]
        ring

private lemma rahmanKernel1_term_symm_eq {n N : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : rahmanDenom1 α β ≠ 0)
    (x y z : Site n N) (hx : ∀ i, z.val i ≤ x.val i) (hy : ∀ i, z.val i ≤ y.val i)
    (hxz : ∑ i, (x.val i - z.val i) ≤ N - ∑ i, z.val i) :
    multinomialDist (N := N - ∑ i, z.val i) β ⟨fun i ↦ x.val i - z.val i, hxz⟩ *
        (∏ i, binomialDist (z.val i) (y.val i) (α i)) *
        multinomialDist (rahmanStationary1 α β) y =
      (((N - ∑ i, z.val i).factorial : ℝ) * (N.factorial : ℝ)) /
        ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((z.val i).factorial : ℝ)) *
          ((N - ∑ i, x.val i).factorial : ℝ) *
          ((N - ∑ i, y.val i).factorial : ℝ)) *
        ((rahmanDenom1 α β) ^ N)⁻¹ *
        (1 - ∑ i, β i) ^ ((N - ∑ i, x.val i) + (N - ∑ i, y.val i)) *
        (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (x.val i + y.val i - z.val i)) := by
  have hsub_x : (N - ∑ i, z.val i) - ∑ i, (x.val i - z.val i) = N - ∑ i, x.val i := by
    have hs : ∑ i, (x.val i - z.val i) = ∑ i, x.val i - ∑ i, z.val i :=
      Finset.sum_tsub_distrib _ fun i _ ↦ hx i
    have hxs := x.sum_le
    have hzx : ∑ i, z.val i ≤ ∑ i, x.val i := Finset.sum_le_sum fun i _ ↦ hx i
    omega
  rw [rahmanKernel_term_symm_core hα hD (fun i ↦ rahmanStationary1_def α β i)
    (one_sub_sum_rahmanStationary1 hα hD) x y z
    ⟨fun i ↦ x.val i - z.val i, hxz⟩ (fun _ ↦ rfl) hx hy, hsub_x, ← pow_add]

theorem rahmanKernel1_reversible {n N : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : rahmanDenom1 α β ≠ 0) (x y : Site n N) :
    rahmanKernel1 α β x y * multinomialDist (rahmanStationary1 α β) y =
      rahmanKernel1 α β y x * multinomialDist (rahmanStationary1 α β) x := by
  simp_rw [rahmanKernel1_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i)
  · have h' : (∀ i, z.val i ≤ y.val i) ∧ (∀ i, z.val i ≤ x.val i) := ⟨h.2, h.1⟩
    rw [dite_eq_left h, dite_eq_left h']
    rw [rahmanKernel1_term_symm_eq hα hD x y z h.1 h.2]
    rw [rahmanKernel1_term_symm_eq hα hD y x z h.2 h.1]
    have hprod_fac :
        (∏ i, ((x.val i - z.val i).factorial : ℝ)) * (∏ i, ((y.val i - z.val i).factorial : ℝ)) =
          (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((x.val i - z.val i).factorial : ℝ)) := mul_comm _ _
    have hadd1 : (N - ∑ i, x.val i) + (N - ∑ i, y.val i) =
        (N - ∑ i, y.val i) + (N - ∑ i, x.val i) := add_comm _ _
    have hprod_β :
        (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (x.val i + y.val i - z.val i)) =
          ∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (y.val i + x.val i - z.val i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [add_comm (x.val i) (y.val i)]
    rw [hadd1, hprod_β, hprod_fac]
    ring_nf
  · have h' : ¬ ((∀ i, z.val i ≤ y.val i) ∧ (∀ i, z.val i ≤ x.val i)) := fun hc ↦ h ⟨hc.2, hc.1⟩
    rw [dite_eq_right h, dite_eq_right h', zero_mul, zero_mul]

private lemma rahmanKernel2_term_symm_eq {n N : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : rahmanDenom2 α β ≠ 0)
    (x y z : Site n N) (hx : ∀ i, z.val i ≤ x.val i) (hy : ∀ i, z.val i ≤ y.val i)
    (hxy : ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i) :
    multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, hxy⟩ *
        (∏ i, binomialDist (z.val i) (y.val i) (α i)) *
        multinomialDist (rahmanStationary2 α β) y =
      (N.factorial : ℝ) /
        ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
          (∏ i, ((z.val i).factorial : ℝ)) *
          ((N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i).factorial : ℝ)) *
        ((rahmanDenom2 α β) ^ N)⁻¹ *
        (1 - ∑ i, β i) ^ (N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i) *
        (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (x.val i + y.val i - z.val i)) := by
  have hsub_s : (N - ∑ i, y.val i) - ∑ i, (x.val i - z.val i) =
      N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i := by
    have hs : ∑ i, (x.val i - z.val i) = ∑ i, x.val i - ∑ i, z.val i :=
      Finset.sum_tsub_distrib _ fun i _ ↦ hx i
    have hzx : ∑ i, z.val i ≤ ∑ i, x.val i := Finset.sum_le_sum fun i _ ↦ hx i
    have hys := y.sum_le
    omega
  rw [rahmanKernel_term_symm_core hα hD (fun i ↦ rahmanStationary2_def α β i)
    (one_sub_sum_rahmanStationary2 hD) x y z
    ⟨fun i ↦ x.val i - z.val i, hxy⟩ (fun _ ↦ rfl) hx hy, hsub_s, one_pow, mul_one]
  have hny : ((N - ∑ i, y.val i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : (∏ i, ((x.val i - z.val i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (∏ i, ((y.val i - z.val i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (∏ i, ((z.val i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4 : ((N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hfac :
      (((N - ∑ i, y.val i).factorial : ℝ) * (N.factorial : ℝ)) /
          ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((z.val i).factorial : ℝ)) *
            ((N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i).factorial : ℝ) *
            ((N - ∑ i, y.val i).factorial : ℝ)) =
        (N.factorial : ℝ) /
          ((∏ i, ((x.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((z.val i).factorial : ℝ)) *
            ((N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i).factorial : ℝ)) := by
    field_simp
  rw [hfac]

theorem rahmanKernel2_reversible {n N : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ≠ 1) (hD : rahmanDenom2 α β ≠ 0) (x y : Site n N) :
    rahmanKernel2 α β x y * multinomialDist (rahmanStationary2 α β) y =
      rahmanKernel2 α β y x * multinomialDist (rahmanStationary2 α β) x := by
  simp_rw [rahmanKernel2_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
      ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i
  · have hsum_swap : ∑ i, (y.val i - z.val i) ≤ N - ∑ i, x.val i := by
      have hs1 : ∑ i, (x.val i - z.val i) = ∑ i, x.val i - ∑ i, z.val i :=
        Finset.sum_tsub_distrib _ fun i _ ↦ h.1 i
      have hs2 : ∑ i, (y.val i - z.val i) = ∑ i, y.val i - ∑ i, z.val i :=
        Finset.sum_tsub_distrib _ fun i _ ↦ h.2.1 i
      have hzx : ∑ i, z.val i ≤ ∑ i, x.val i := Finset.sum_le_sum fun i _ ↦ h.1 i
      have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ h.2.1 i
      have hxs := x.sum_le
      have hys := y.sum_le
      have h22 := h.2.2
      omega
    have h' : (∀ i, z.val i ≤ y.val i) ∧ (∀ i, z.val i ≤ x.val i) ∧
        ∑ i, (y.val i - z.val i) ≤ N - ∑ i, x.val i := ⟨h.2.1, h.1, hsum_swap⟩
    rw [dite_eq_left h, dite_eq_left h']
    rw [rahmanKernel2_term_symm_eq hα hD x y z h.1 h.2.1 h.2.2]
    rw [rahmanKernel2_term_symm_eq hα hD y x z h.2.1 h.1 hsum_swap]
    have hsub_eq : N + ∑ i, z.val i - ∑ i, x.val i - ∑ i, y.val i =
        N + ∑ i, z.val i - ∑ i, y.val i - ∑ i, x.val i := by omega
    have hprod_fac :
        (∏ i, ((x.val i - z.val i).factorial : ℝ)) * (∏ i, ((y.val i - z.val i).factorial : ℝ)) =
          (∏ i, ((y.val i - z.val i).factorial : ℝ)) *
            (∏ i, ((x.val i - z.val i).factorial : ℝ)) := mul_comm _ _
    have hprod_β :
        (∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (x.val i + y.val i - z.val i)) =
          ∏ i, α i ^ z.val i * ((1 - α i) ^ z.val i)⁻¹ * β i ^ (y.val i + x.val i - z.val i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [add_comm (x.val i) (y.val i)]
    rw [hsub_eq, hprod_β, hprod_fac]
  · have h' : ¬ ((∀ i, z.val i ≤ y.val i) ∧ (∀ i, z.val i ≤ x.val i) ∧
        ∑ i, (y.val i - z.val i) ≤ N - ∑ i, x.val i) := by
      rintro ⟨hy, hx, hsum⟩
      apply h
      refine ⟨hx, hy, ?_⟩
      have hs1 : ∑ i, (x.val i - z.val i) = ∑ i, x.val i - ∑ i, z.val i :=
        Finset.sum_tsub_distrib _ fun i _ ↦ hx i
      have hs2 : ∑ i, (y.val i - z.val i) = ∑ i, y.val i - ∑ i, z.val i :=
        Finset.sum_tsub_distrib _ fun i _ ↦ hy i
      have hzx : ∑ i, z.val i ≤ ∑ i, x.val i := Finset.sum_le_sum fun i _ ↦ hx i
      have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
      have hxs := x.sum_le
      have hys := y.sum_le
      omega
    rw [dite_eq_right h, dite_eq_right h', zero_mul, zero_mul]

end

end

end Papers.arxiv_2502_05455
