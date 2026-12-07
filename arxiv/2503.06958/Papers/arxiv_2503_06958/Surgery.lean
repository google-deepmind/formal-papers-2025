module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Oguri, Mao Shinoda, "On the
   stability of the penalty function for the $\mathbb{Z}^2$-hard square shift", arXiv:2503.06958
   (v3), https://arxiv.org/abs/2503.06958v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06958.Examples

/-!
# Path-Wise Surgery Construction and Birkhoff Sum Estimates (Section 3)

This module formalizes the two-dimensional path-wise surgery construction and Birkhoff sum
estimates from Section 3 of Chihiro Oguri and Mao Shinoda, *On the stability of the penalty
function for a nearest-neighbor $\mathbb{Z}^2$ subshift of finite type with the single-site
fillability* (`arXiv:2503.06958v3`):

* Bad-word sets on concentric shells $S^0$ and
  $S^i = \{\boldsymbol{u} \in \Lambda_i \setminus \Lambda_{i-1} \mid
  \sigma^{\boldsymbol{u}}\underline{x} \in I^c\} =
  S^{t(i)} \sqcup S^{b(i)} \sqcup S^{r(i)} \sqcup S^{l(i)}$ (`badWordSet`, `shellBadWords`,
  `topShellBadWords`, `bottomShellBadWords`, `rightShellBadWords`, `leftShellBadWords`).
* The four-region decomposition $\Lambda_N = R^{t(i)} \sqcup R^{b(i)} \sqcup R^{r(i)} \sqcup
  R^{l(i)}$ (`regionTop`, `regionBottom`, `regionRight`, `regionLeft`).
* The inductive surgery sequence $\underline{x}^{(-1)} = \underline{x}$, $\underline{x}^{(i)}$
  obtained by replacing bad words on $S^i$ via single-site fillability (`surgeryStep`,
  `surgeryConfig`), its convergence to $\tilde{\underline{x}} \in X_F$ (`surgeryLimit`,
  `tendsto_surgeryConfig_surgeryLimit`, `surgeryLimit_mem_ofForbidden`), and the consequence that
  every single-site fillable nearest-neighbor SFT is nonempty
  (`nonempty_ofForbidden_of_isSingleSiteFillableFor`).
* The telescoping identity (Equation (1), `birkhoffSum_sub_surgeryLimit_eq_sum_steps`), the tail
  bound $S_{\Lambda_N} g(\underline{x}^{(N)}) - S_{\Lambda_N} g(\tilde{\underline{x}}) \le
  2(8N + 1)$ (Equation (2), `birkhoffSum_surgeryConfig_sub_surgeryLimit_le`), the bad-word and
  unchanged-word Birkhoff sum estimates, and the normalized Følner average bound
  (`folnerAvg_sub_surgeryLimit_le`, Section 3, p. 11).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06958

open Filter Function MeasureTheory Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped ENNReal NNReal

/-! ### 1. Bad-Word Shell Decomposition -/

section ShellDecomposition

variable {A : Type*} [Inhabited A]

/-- The set of sites $\boldsymbol{u} \in T$ at which $\sigma^{\boldsymbol{u}}\underline{x} \in I^c$
(i.e. $f(\sigma^{\boldsymbol{u}}\underline{x}) = -1$, Section 3, p. 5). -/
def badWordSet (F : Finset (Pattern A (ℤ × ℤ))) (T : Finset (ℤ × ℤ))
    (x : ℤ × ℤ → A) : Finset (ℤ × ℤ) := by
  classical
  exact T.filter fun u => HasBadWordAtOrigin F (shift u x)

@[simp] theorem mem_badWordSet_iff {F : Finset (Pattern A (ℤ × ℤ))} {T : Finset (ℤ × ℤ)}
    {x : ℤ × ℤ → A} {u : ℤ × ℤ} :
    u ∈ badWordSet F T x ↔ u ∈ T ∧ HasBadWordAtOrigin F (shift u x) := by
  classical
  simp [badWordSet]

theorem mem_badWordSet_iff_penaltyFn_eq_neg_one {F : Finset (Pattern A (ℤ × ℤ))}
    {T : Finset (ℤ × ℤ)} {x : ℤ × ℤ → A} {u : ℤ × ℤ} :
    u ∈ badWordSet F T x ↔ u ∈ T ∧ penaltyFn F (shift u x) = -1 := by
  rw [mem_badWordSet_iff, penaltyFn_eq_neg_one_iff]

theorem mem_badWordSet_iff_mem_compl_goodSet {F : Finset (Pattern A (ℤ × ℤ))}
    {T : Finset (ℤ × ℤ)} {x : ℤ × ℤ → A} {u : ℤ × ℤ} :
    u ∈ badWordSet F T x ↔ u ∈ T ∧ shift u x ∈ (goodSet F)ᶜ := by
  rw [mem_badWordSet_iff_penaltyFn_eq_neg_one, mem_compl_goodSet_iff]

theorem badWordSet_subset (F : Finset (Pattern A (ℤ × ℤ))) (T : Finset (ℤ × ℤ))
    (x : ℤ × ℤ → A) :
    badWordSet F T x ⊆ T := fun _ hu => (mem_badWordSet_iff.mp hu).1

theorem birkhoffSum_penaltyFn_eq_neg_card_badWordSet (F : Finset (Pattern A (ℤ × ℤ)))
    (T : Finset (ℤ × ℤ)) (x : ℤ × ℤ → A) :
    birkhoffSum T (penaltyFn F) x = -((badWordSet F T x).card : ℝ) := by
  classical
  rw [birkhoffSum_apply, ← Finset.sum_filter_add_sum_filter_not T
    (fun u => HasBadWordAtOrigin F (shift u x))]
  have h1 : ∑ u ∈ T with HasBadWordAtOrigin F (shift u x), penaltyFn F (shift u x) =
      -((badWordSet F T x).card : ℝ) := by
    have heq : ∀ u ∈ T.filter (fun u => HasBadWordAtOrigin F (shift u x)),
        penaltyFn F (shift u x) = -1 := fun u hu =>
      penaltyFn_eq_neg_one_iff.mpr (Finset.mem_filter.mp hu).2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    change ((badWordSet F T x).card : ℝ) * (-1) = -((badWordSet F T x).card : ℝ)
    ring
  have h2 : ∑ u ∈ T with ¬HasBadWordAtOrigin F (shift u x), penaltyFn F (shift u x) = 0 :=
    Finset.sum_eq_zero fun u hu => penaltyFn_eq_zero_iff.mpr (Finset.mem_filter.mp hu).2
  rw [h1, h2, add_zero]

/-- The bad-word set $S^i = \{\boldsymbol{u} \in \mathrm{shell}(i) \mid
\sigma^{\boldsymbol{u}}\underline{x} \in I^c\}$ on the $i$-th concentric shell (Section 3, p. 5). -/
def shellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  badWordSet F (shell i) x

theorem shellBadWords_def (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    shellBadWords F x i = badWordSet F (shell i) x := by rfl

@[simp] theorem mem_shellBadWords_iff {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A}
    {i : ℕ} {u : ℤ × ℤ} :
    u ∈ shellBadWords F x i ↔ u ∈ shell i ∧ HasBadWordAtOrigin F (shift u x) :=
  mem_badWordSet_iff

theorem shellBadWords_subset_shell (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    shellBadWords F x i ⊆ shell i :=
  badWordSet_subset F (shell i) x

theorem disjoint_shellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (shellBadWords F x i) (shellBadWords F x j) :=
  (disjoint_shell hij).mono (shellBadWords_subset_shell F x i) (shellBadWords_subset_shell F x j)

theorem biUnion_shellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (N : ℕ) :
    (Finset.range (N + 1)).biUnion (shellBadWords F x) = badWordSet F (box N) x := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shellBadWords_iff, mem_badWordSet_iff,
    ← biUnion_shell N]
  aesop

/-- $\sum_{i=0}^N |S^i| = \#\{\boldsymbol{u} \in \Lambda_N \mid
\sigma^{\boldsymbol{u}}\underline{x} \in I^c\}$ (Section 3, p. 11, line 769). -/
theorem sum_card_shellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (shellBadWords F x i).card =
      (badWordSet F (box N) x).card := by
  rw [← biUnion_shellBadWords F x N, Finset.card_biUnion]
  exact fun _ _ _ _ hij => disjoint_shellBadWords F x hij

/-- Top side $S^{t(i)} = \{(u_1, u_2) \in S^i \mid u_2 = i\}$ of $S^i$ (Section 3, p. 5). -/
def topShellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  (shellBadWords F x i).filter fun u => u.2 = (i : ℤ)

/-- Bottom side $S^{b(i)} = \{(u_1, u_2) \in S^i \mid u_2 = -i\}$ of $S^i$ (Section 3, p. 5). -/
def bottomShellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  (shellBadWords F x i).filter fun u => u.2 = -(i : ℤ)

/-- Right side $S^{r(i)} = \{(u_1, u_2) \in S^i \mid u_1 = i,\ u_2 \notin \{i, -i\}\}$ of $S^i$
(Section 3, p. 5). -/
def rightShellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  (shellBadWords F x i).filter fun u => u.1 = (i : ℤ) ∧ u.2 ≠ (i : ℤ) ∧ u.2 ≠ -(i : ℤ)

/-- Left side $S^{l(i)} = \{(u_1, u_2) \in S^i \mid u_1 = -i,\ u_2 \notin \{i, -i\}\}$ of $S^i$
(Section 3, p. 5). -/
def leftShellBadWords (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  (shellBadWords F x i).filter fun u => u.1 = -(i : ℤ) ∧ u.2 ≠ (i : ℤ) ∧ u.2 ≠ -(i : ℤ)

/-- For $i \ge 1$, $S^i = S^{t(i)} \cup S^{b(i)} \cup S^{r(i)} \cup S^{l(i)}$
(Section 3, p. 5, line 392). -/
theorem shellBadWords_eq_union_sides (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A)
    {i : ℕ} (hi : 1 ≤ i) :
    shellBadWords F x i =
      topShellBadWords F x i ∪ bottomShellBadWords F x i ∪
        rightShellBadWords F x i ∪ leftShellBadWords F x i := by
  ext ⟨u₁, u₂⟩
  simp only [topShellBadWords, bottomShellBadWords, rightShellBadWords, leftShellBadWords,
    Finset.mem_union, Finset.mem_filter, mem_shellBadWords_iff, mem_shell_iff, infNorm_apply]
  constructor
  · rintro ⟨hmax, hbad⟩
    by_cases h2 : u₂ = (i : ℤ)
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hmax, hbad⟩, h2⟩))
    · by_cases h2n : u₂ = -(i : ℤ)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hmax, hbad⟩, h2n⟩))
      · have hu1 : u₁.natAbs = i := by omega
        by_cases h1 : u₁ = (i : ℤ)
        · exact Or.inl (Or.inr ⟨⟨hmax, hbad⟩, h1, h2, h2n⟩)
        · exact Or.inr ⟨⟨hmax, hbad⟩, by omega, h2, h2n⟩
  · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

/-- For $i \ge 1$, $|S^i| = |S^{t(i)}| + |S^{b(i)}| + |S^{r(i)}| + |S^{l(i)}|$
(Section 3, p. 11, line 761). -/
theorem card_shellBadWords_eq_sum_sides (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A)
    {i : ℕ} (hi : 1 ≤ i) :
    (shellBadWords F x i).card =
      (topShellBadWords F x i).card + (bottomShellBadWords F x i).card +
        (rightShellBadWords F x i).card + (leftShellBadWords F x i).card := by
  have hd1 : Disjoint (topShellBadWords F x i) (bottomShellBadWords F x i) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [topShellBadWords, bottomShellBadWords, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (topShellBadWords F x i ∪ bottomShellBadWords F x i)
      (rightShellBadWords F x i) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [topShellBadWords, bottomShellBadWords, rightShellBadWords, Finset.mem_union,
      Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hu⟩ | ⟨_, hu⟩
    · exact h2.2.2.1 hu
    · exact h2.2.2.2 hu
  have hd3 : Disjoint (topShellBadWords F x i ∪ bottomShellBadWords F x i ∪
      rightShellBadWords F x i) (leftShellBadWords F x i) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [topShellBadWords, bottomShellBadWords, rightShellBadWords, leftShellBadWords,
      Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (⟨_, hu⟩ | ⟨_, hu⟩) | ⟨_, hu, _, _⟩
    · exact h2.2.2.1 hu
    · exact h2.2.2.2 hu
    · omega
  conv_lhs => rw [shellBadWords_eq_union_sides F x hi]
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]

end ShellDecomposition

/-! ### 2. The Four-Region Partition of $\Lambda_N$ -/

/-- The top region $R^{t(i)} = [-N, N] \times [i, N] \cup \{(u_1, u_2) \mid u_1 \in [-i, i],\
|u_1| \le u_2 \le i - 1\}$ (Section 3, p. 7, line 520, and Figure 2). -/
def regionTop (N i : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter fun u => (i : ℤ) ≤ u.2 ∨ ((u.1.natAbs : ℤ) ≤ u.2 ∧ u.2 ≤ (i : ℤ) - 1)

/-- The bottom region $R^{b(i)} = [-N, N] \times [-N, -i] \cup \{(u_1, u_2) \mid u_1 \in [-i, i],\
-|u_1| \ge u_2 \ge -i + 1,\ (u_1, u_2) \neq \boldsymbol{0}\}$ (Section 3, p. 7, line 521). -/
def regionBottom (N i : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter fun u =>
    u.2 ≤ -(i : ℤ) ∨ (-(i : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ -(u.1.natAbs : ℤ) ∧ u ≠ origin)

/-- The right region $R^{r(i)} = [i, N] \times [-i+1, i-1] \cup \{(u_1, u_2) \mid
u_2 \in [-i+1, i-1],\ |u_2| < u_1 \le i - 1\}$ (Section 3, p. 7, line 522). -/
def regionRight (N i : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter fun u =>
    -(i : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ (i : ℤ) - 1 ∧ (u.2.natAbs : ℤ) < u.1

/-- The left region $R^{l(i)} = [-N, -i] \times [-i+1, i-1] \cup \{(u_1, u_2) \mid
u_2 \in [-i+1, i-1],\ -|u_2| > u_1 \ge -i + 1\}$ (Section 3, p. 7, line 523). -/
def regionLeft (N i : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter fun u =>
    -(i : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ (i : ℤ) - 1 ∧ u.1 < -(u.2.natAbs : ℤ)

/-- For $1 \le i \le N$, the four regions $R^{t(i)}, R^{b(i)}, R^{r(i)}, R^{l(i)}$ cover
$\Lambda_N$ (Section 3, p. 7, line 518). -/
theorem regionTop_union_bottom_right_left_eq_box (N i : ℕ) :
    regionTop N i ∪ regionBottom N i ∪ regionRight N i ∪ regionLeft N i = box N := by
  ext ⟨u₁, u₂⟩
  simp only [regionTop, regionBottom, regionRight, regionLeft, Finset.mem_union,
    Finset.mem_filter]
  rw [Ne, Prod.mk.injEq]
  constructor
  · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hbox
    by_cases h1 : (i : ℤ) ≤ u₂ ∨ ((u₁.natAbs : ℤ) ≤ u₂ ∧ u₂ ≤ (i : ℤ) - 1)
    · exact Or.inl (Or.inl (Or.inl ⟨hbox, h1⟩))
    · by_cases h2 : u₂ ≤ -(i : ℤ) ∨
          (-(i : ℤ) + 1 ≤ u₂ ∧ u₂ ≤ -(u₁.natAbs : ℤ) ∧ ¬(u₁ = 0 ∧ u₂ = 0))
      · exact Or.inl (Or.inl (Or.inr ⟨hbox, h2⟩))
      · by_cases h3 : -(i : ℤ) + 1 ≤ u₂ ∧ u₂ ≤ (i : ℤ) - 1 ∧ (u₂.natAbs : ℤ) < u₁
        · exact Or.inl (Or.inr ⟨hbox, h3⟩)
        · refine Or.inr ⟨hbox, ?_⟩
          omega

/-! ### 3. Inductive Surgery Sequence and Limit $\tilde{\underline{x}} \in X_F$ -/

section SurgerySequence

variable {A : Type*} [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))}

/-- Inductive surgery sequence where step $0$ is $\underline{x}^{(-1)} = \underline{x}$ and step
$i + 1$ is $\underline{x}^{(i)}$, obtained from $\underline{x}^{(i-1)}$ by replacing the bad-word
sites on the $i$-th shell via single-site fillability (Section 3, p. 6, lines 478–488). -/
def surgeryStep (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) : ℕ → (ℤ × ℤ → A)
  | 0 => x
  | i + 1 =>
    ssfReplaceFinset hSSF (shellBadWords F (surgeryStep hSSF x i) i) (surgeryStep hSSF x i)

@[simp] theorem surgeryStep_zero (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) :
    surgeryStep hSSF x 0 = x := by rfl

theorem surgeryStep_succ (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (i : ℕ) :
    surgeryStep hSSF x (i + 1) =
      ssfReplaceFinset hSSF (shellBadWords F (surgeryStep hSSF x i) i)
        (surgeryStep hSSF x i) := by rfl

/-- The configuration $\underline{x}^{(i)} = \mathrm{surgeryStep}\ hSSF\ \underline{x}\ (i + 1)$
after repairing shells $0, 1, \ldots, i$ (Section 3, p. 6, line 483). -/
def surgeryConfig (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (i : ℕ) : ℤ × ℤ → A :=
  surgeryStep hSSF x (i + 1)

theorem surgeryConfig_def (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (i : ℕ) :
    surgeryConfig hSSF x i = surgeryStep hSSF x (i + 1) := by rfl

/-- At step $i$, $\underline{x}^{(i)}_{\boldsymbol{u}} = \underline{x}^{(i-1)}_{\boldsymbol{u}}$
whenever $\boldsymbol{u} \notin S^i(\underline{x}^{(i-1)})$ (Section 3, p. 6, line 485). -/
theorem surgeryStep_succ_apply_of_notMem (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (i : ℕ) {u : ℤ × ℤ}
    (hu : u ∉ shellBadWords F (surgeryStep hSSF x i) i) :
    surgeryStep hSSF x (i + 1) u = surgeryStep hSSF x i u :=
  ssfReplaceFinset_apply_of_notMem hSSF (shellBadWords F (surgeryStep hSSF x i) i)
    (surgeryStep hSSF x i) hu

theorem surgeryStep_succ_apply_of_notMem_shell (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (i : ℕ) {u : ℤ × ℤ} (hu : u ∉ shell i) :
    surgeryStep hSSF x (i + 1) u = surgeryStep hSSF x i u :=
  surgeryStep_succ_apply_of_notMem hSSF x i fun hmem =>
    hu (shellBadWords_subset_shell F (surgeryStep hSSF x i) i hmem)

/-- No new bad words are introduced at any step $i$:
$f(\sigma^{\boldsymbol{u}}\underline{x}^{(i-1)}) \le f(\sigma^{\boldsymbol{u}}\underline{x}^{(i)})$
for all $\boldsymbol{u} \in \mathbb{Z}^2$ (Section 3, p. 8, line 566). -/
theorem penaltyFn_shift_surgeryStep_le_succ (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (i : ℕ) (u : ℤ × ℤ) :
    penaltyFn F (shift u (surgeryStep hSSF x i)) ≤
      penaltyFn F (shift u (surgeryStep hSSF x (i + 1))) :=
  penaltyFn_shift_le_penaltyFn_shift_ssfReplaceFinset hSSF
    (shellBadWords F (surgeryStep hSSF x i) i) (surgeryStep hSSF x i) u

theorem penaltyFn_shift_le_surgeryStep (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (k : ℕ) (u : ℤ × ℤ) :
    penaltyFn F (shift u x) ≤ penaltyFn F (shift u (surgeryStep hSSF x k)) := by
  induction k with
  | zero => rfl
  | succ i ih => exact ih.trans (penaltyFn_shift_surgeryStep_le_succ hSSF x i u)

/-- Every bad word on shell $i$ in $\underline{x}^{(i-1)}$ was already a bad word on shell $i$ in
the original configuration $\underline{x}$:
$S^i(\underline{x}^{(i-1)}) \subseteq S^i(\underline{x})$. -/
theorem shellBadWords_surgeryStep_subset (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (i : ℕ) :
    shellBadWords F (surgeryStep hSSF x i) i ⊆ shellBadWords F x i := by
  intro u hu
  rw [mem_shellBadWords_iff, ← penaltyFn_eq_neg_one_iff] at hu ⊢
  refine ⟨hu.1, ?_⟩
  have hle := penaltyFn_shift_le_surgeryStep hSSF x i u
  have hge := neg_one_le_penaltyFn F (shift u x)
  linarith

/-- At step $i$, $\underline{x}^{(i)}$ agrees with $\underline{x}^{(i-1)}$ outside
$S^i(\underline{x})$ (Section 3, p. 6, line 485). -/
theorem surgeryStep_succ_apply_of_notMem_shellBadWords (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (i : ℕ) {u : ℤ × ℤ} (hu : u ∉ shellBadWords F x i) :
    surgeryStep hSSF x (i + 1) u = surgeryStep hSSF x i u :=
  surgeryStep_succ_apply_of_notMem hSSF x i fun hmem =>
    hu (shellBadWords_surgeryStep_subset hSSF x i hmem)

/-- After step $i$, there are no bad words on the $i$-th shell:
$f(\sigma^{\boldsymbol{u}}\underline{x}^{(i)}) = 0$ for all $\boldsymbol{u} \in \mathrm{shell}(i)$
(Section 3, p. 6). -/
theorem penaltyFn_shift_surgeryStep_succ_eq_zero_of_mem_shell
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (i : ℕ) {u : ℤ × ℤ}
    (hu : u ∈ shell i) :
    penaltyFn F (shift u (surgeryStep hSSF x (i + 1))) = 0 := by
  by_cases hbad : u ∈ shellBadWords F (surgeryStep hSSF x i) i
  · exact penaltyFn_shift_ssfReplaceFinset_eq_zero_of_mem hSSF
      (shellBadWords F (surgeryStep hSSF x i) i) (surgeryStep hSSF x i) hbad
  · rw [mem_shellBadWords_iff, not_and] at hbad
    have h0 : penaltyFn F (shift u (surgeryStep hSSF x i)) = 0 :=
      penaltyFn_eq_zero_iff.mpr (hbad hu)
    exact penaltyFn_shift_ssfReplaceFinset_eq_zero_of_eq_zero hSSF
      (shellBadWords F (surgeryStep hSSF x i) i) (surgeryStep hSSF x i) h0

/-- There is no bad word in $\underline{x}^{(k)}|_{\Lambda_k}$: for every $\boldsymbol{u} \in
\Lambda_k$, $f(\sigma^{\boldsymbol{u}}\underline{x}^{(k)}) = 0$
(Section 3, p. 6, line 489). -/
theorem penaltyFn_shift_surgeryConfig_eq_zero_of_mem_box
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (k : ℕ) {u : ℤ × ℤ}
    (hu : u ∈ box k) :
    penaltyFn F (shift u (surgeryConfig hSSF x k)) = 0 := by
  induction k with
  | zero =>
    have hu0 : u ∈ shell 0 := by simpa using hu
    exact penaltyFn_shift_surgeryStep_succ_eq_zero_of_mem_shell hSSF x 0 hu0
  | succ i ih =>
    by_cases hshell : u ∈ shell (i + 1)
    · exact penaltyFn_shift_surgeryStep_succ_eq_zero_of_mem_shell hSSF x (i + 1) hshell
    · have hu_prev : u ∈ box i := by
        rw [mem_shell_iff] at hshell
        rw [mem_box_iff] at hu ⊢
        omega
      have h0 : penaltyFn F (shift u (surgeryStep hSSF x (i + 1))) = 0 := ih hu_prev
      exact penaltyFn_shift_ssfReplaceFinset_eq_zero_of_eq_zero hSSF
        (shellBadWords F (surgeryStep hSSF x (i + 1)) (i + 1))
        (surgeryStep hSSF x (i + 1)) h0

theorem birkhoffSum_penaltyFn_surgeryConfig_eq_zero
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) (N : ℕ) :
    birkhoffSum (box N) (penaltyFn F) (surgeryConfig hSSF x N) = 0 := by
  rw [birkhoffSum_apply]
  exact Finset.sum_eq_zero fun u hu =>
    penaltyFn_shift_surgeryConfig_eq_zero_of_mem_box hSSF x N hu

/-- For $m \ge k$, $\underline{x}^{(m)}$ and $\underline{x}^{(k)}$ agree on $\Lambda_k$. -/
theorem surgeryConfig_eq_on_box_of_le (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) {k m : ℕ} (hkm : k ≤ m) {u : ℤ × ℤ} (hu : u ∈ box k) :
    surgeryConfig hSSF x m u = surgeryConfig hSSF x k u := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hnot : u ∉ shell (n + 1) := by
      rw [mem_shell_iff]
      rw [mem_box_iff] at hu
      omega
    exact (surgeryStep_succ_apply_of_notMem_shell hSSF x (n + 1) hnot).trans ih

/-- The limit configuration $\tilde{\underline{x}} = \lim_{k \to \infty} \underline{x}^{(k)}$
defined at each site $\boldsymbol{u} \in \mathbb{Z}^2$ by stabilizing at shell $k =
\|\boldsymbol{u}\|_\infty$ (Section 3, p. 6, line 490). -/
def surgeryLimit (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) : ℤ × ℤ → A :=
  fun u => surgeryConfig hSSF x (infNorm u) u

theorem surgeryLimit_def (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) :
    surgeryLimit hSSF x = fun u => surgeryConfig hSSF x (infNorm u) u := by rfl

/-- On $\Lambda_k$, $\tilde{\underline{x}}$ coincides with $\underline{x}^{(k)}$. -/
theorem surgeryLimit_apply_of_mem_box (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) {k : ℕ} {u : ℤ × ℤ} (hu : u ∈ box k) :
    surgeryLimit hSSF x u = surgeryConfig hSSF x k u :=
  (surgeryConfig_eq_on_box_of_le hSSF x (mem_box_iff.mp hu)
    (mem_box_iff.mpr le_rfl)).symm

/-- Distance bound between $\underline{x}^{(k)}$ and $\tilde{\underline{x}}$:
$d(\underline{x}^{(k)}, \tilde{\underline{x}}) \le 2^{-(k+1)}$. -/
theorem shiftDist_surgeryConfig_surgeryLimit_le (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (k : ℕ) :
    shiftDist (surgeryConfig hSSF x k) (surgeryLimit hSSF x) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
  shiftDist_le_pow_of_eq_on_box fun _ hu =>
    (surgeryLimit_apply_of_mem_box hSSF x hu).symm

/-- The sequence $\{\underline{x}^{(k)}\}_{k=0}^\infty$ converges to $\tilde{\underline{x}}$ in
$\mathcal{A}^{\mathbb{Z}^2}$ (Section 3, p. 6, line 489). -/
theorem tendsto_surgeryConfig_surgeryLimit [TopologicalSpace A] [DiscreteTopology A]
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) :
    Tendsto (fun k => surgeryConfig hSSF x k) atTop (𝓝 (surgeryLimit hSSF x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, fun n hn => ?_⟩
  rw [dist_fullShift_eq_shiftDist]
  have h1 := shiftDist_surgeryConfig_surgeryLimit_le hSSF x n
  have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  exact (h1.trans h2).trans_lt hk

/-- The limit configuration $\tilde{\underline{x}}$ belongs to $X_F$
(Section 3, p. 6, line 490: "Denote by the limit $\tilde{x}$, and it is clear that
$\tilde{x} \in X$"). -/
theorem penaltyFn_shift_surgeryLimit_eq_zero (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (u : ℤ × ℤ) :
    penaltyFn F (shift u (surgeryLimit hSSF x)) = 0 := by
  let k := infNorm u + 1
  have heq : penaltyFn F (shift u (surgeryLimit hSSF x)) =
      penaltyFn F (shift u (surgeryConfig hSSF x k)) := by
    refine penaltyFn_eq_of_eq_on_box_one hSSF.isNearestNeighborForbiddenSet fun w hw => ?_
    simp only [shift_apply]
    apply surgeryLimit_apply_of_mem_box hSSF x
    rw [mem_box_iff] at hw ⊢
    have hadd := infNorm_add_le u w
    omega
  rw [heq]
  apply penaltyFn_shift_surgeryConfig_eq_zero_of_mem_box hSSF x k
  rw [mem_box_iff]
  omega

theorem surgeryLimit_mem_ofForbidden [TopologicalSpace A] [DiscreteTopology A]
    (hSSF : IsSingleSiteFillableFor F) (x : ℤ × ℤ → A) :
    surgeryLimit hSSF x ∈ Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) := by
  rw [mem_ofForbidden_iff_forall_penaltyFn_shift_eq_zero]
  exact penaltyFn_shift_surgeryLimit_eq_zero hSSF x

/-- Every single-site fillable nearest-neighbor SFT $X_F$ is nonempty. -/
theorem nonempty_ofForbidden_of_isSingleSiteFillableFor [TopologicalSpace A] [DiscreteTopology A]
    (hSSF : IsSingleSiteFillableFor F) :
    (Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A)).Nonempty :=
  ⟨surgeryLimit hSSF (fun _ => default), surgeryLimit_mem_ofForbidden hSSF (fun _ => default)⟩

end SurgerySequence

/-! ### 4. Telescoping Identity (1), Tail Bound (2), and Step-by-Step Birkhoff Estimates -/

section BirkhoffEstimates

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  {F : Finset (Pattern A (ℤ × ℤ))}

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
private lemma sum_birkhoffSum_surgeryStep_sub_eq (hSSF : IsSingleSiteFillableFor F)
    (g : (ℤ × ℤ → A) → ℝ) (x : ℤ × ℤ → A) (N M : ℕ) :
    ∑ i ∈ Finset.range (M + 1),
      (birkhoffSum (box N) g (surgeryStep hSSF x i) -
        birkhoffSum (box N) g (surgeryStep hSSF x (i + 1))) =
      birkhoffSum (box N) g x - birkhoffSum (box N) g (surgeryConfig hSSF x M) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one, surgeryStep_zero, surgeryConfig_def]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, surgeryConfig_def, surgeryConfig_def]
    ring

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
/-- **Equation (1)**: Telescoping decomposition of the Birkhoff sum
difference $S_{\Lambda_N} g(\underline{x}) - S_{\Lambda_N} g(\tilde{\underline{x}})$
(Section 3, p. 7, lines 501–505). -/
theorem birkhoffSum_sub_surgeryLimit_eq_sum_steps (hSSF : IsSingleSiteFillableFor F)
    (g : (ℤ × ℤ → A) → ℝ) (x : ℤ × ℤ → A) (N : ℕ) :
    birkhoffSum (box N) g x - birkhoffSum (box N) g (surgeryLimit hSSF x) =
      (∑ i ∈ Finset.range (N + 1),
        (birkhoffSum (box N) g (surgeryStep hSSF x i) -
          birkhoffSum (box N) g (surgeryStep hSSF x (i + 1)))) +
        birkhoffSum (box N) g (surgeryConfig hSSF x N) -
        birkhoffSum (box N) g (surgeryLimit hSSF x) := by
  rw [sum_birkhoffSum_surgeryStep_sub_eq hSSF g x N N]
  ring

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
/-- For $\boldsymbol{u} \in \mathrm{shell}(j)$ with $j \le N$, the shifted configurations
$\sigma^{\boldsymbol{u}}\underline{x}^{(N)}$ and $\sigma^{\boldsymbol{u}}\tilde{\underline{x}}$
agree on $\Lambda_{N - j}$, so
$d(\sigma^{\boldsymbol{u}}\underline{x}^{(N)}, \sigma^{\boldsymbol{u}}\tilde{\underline{x}}) \le
2^{-(N - j + 1)}$. -/
theorem shiftDist_shift_surgeryConfig_surgeryLimit_le (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) {N j : ℕ} (hj : j ≤ N) {u : ℤ × ℤ} (hu : u ∈ shell j) :
    shiftDist (shift u (surgeryConfig hSSF x N)) (shift u (surgeryLimit hSSF x)) ≤
      (1 / 2 : ℝ) ^ (N - j + 1) := by
  refine shiftDist_le_pow_of_eq_on_box fun w hw => ?_
  simp only [shift_apply]
  refine (surgeryLimit_apply_of_mem_box hSSF x ?_).symm
  rw [mem_box_iff] at hw ⊢
  rw [mem_shell_iff] at hu
  have hadd := infNorm_add_le u w
  omega

private lemma card_shell_le (N j : ℕ) (hj : j ≤ N) :
    ((shell j).card : ℝ) ≤ 8 * (N : ℝ) + 1 := by
  rcases j with _ | m
  · simp [shell_zero]
  · have hcard : ((shell (m + 1)).card : ℝ) = 8 * ((m : ℝ) + 1) := by
      exact_mod_cast card_shell_succ m
    have hm : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
    linarith

private lemma sum_half_pow_sub_le_one (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (N - j + 1) ≤ 1 := by
  have hident : ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (k + 1) =
        1 - (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hrefl : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (N - j + 1) =
      ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) :=
    Finset.sum_range_reflect (fun k => (1 / 2 : ℝ) ^ (k + 1)) (N + 1)
  rw [hrefl, hident N]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith

/-- **Equation (2)**: Tail bound for the Birkhoff sum difference between
$\underline{x}^{(N)}$ and $\tilde{\underline{x}}$ over $\Lambda_N$:
$S_{\Lambda_N} g(\underline{x}^{(N)}) - S_{\Lambda_N} g(\tilde{\underline{x}}) \le 2(8N + 1)$
(Section 3, p. 7, lines 509–512). -/
theorem birkhoffSum_surgeryConfig_sub_surgeryLimit_le (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g) (hε_le : ε ≤ 2)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (N : ℕ) :
    birkhoffSum (box N) g (surgeryConfig hSSF x N) -
      birkhoffSum (box N) g (surgeryLimit hSSF x) ≤ 2 * (8 * (N : ℝ) + 1) := by
  have hf := isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet
  have hε_pos : 0 < ε := (le_trans (abs_nonneg _) (abs_le_lipNorm (hf.sub hg) x)).trans_lt hfg
  rw [birkhoffSum_sub, ← biUnion_shell N,
    Finset.sum_biUnion fun i _ j _ hij => disjoint_shell hij]
  calc ∑ j ∈ Finset.range (N + 1),
        ∑ u ∈ shell j, (g (shift u (surgeryConfig hSSF x N)) - g (shift u (surgeryLimit hSSF x)))
      ≤ ∑ j ∈ Finset.range (N + 1), ∑ u ∈ shell j, (ε * (1 / 2 : ℝ) ^ (N - j + 1)) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun u hu => ?_
        have hj_le : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hlip := abs_sub_le_of_eq_on_of_lipNorm_sub_lt (J := goodSet F) (c := 0)
          hf hg (fun _ hy => mem_goodSet_iff.mp hy) hfg
          (mem_goodSet_iff.mpr (penaltyFn_shift_surgeryConfig_eq_zero_of_mem_box hSSF x N
            (mem_box_iff.mpr ((mem_shell_iff.mp hu).le.trans hj_le))))
          (mem_goodSet_iff.mpr (penaltyFn_shift_surgeryLimit_eq_zero hSSF x u))
        exact ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left
          (shiftDist_shift_surgeryConfig_surgeryLimit_le hSSF x hj_le hu) hε_pos.le)
    _ = ∑ j ∈ Finset.range (N + 1), ((shell j).card : ℝ) * (ε * (1 / 2 : ℝ) ^ (N - j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (N + 1), (8 * (N : ℝ) + 1) * (ε * (1 / 2 : ℝ) ^ (N - j + 1)) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
          (card_shell_le N j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)
    _ = (8 * (N : ℝ) + 1) * (ε * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (N - j + 1)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (8 * (N : ℝ) + 1) * (ε * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_half_pow_sub_le_one N) hε_pos.le) (by positivity)
    _ ≤ 2 * (8 * (N : ℝ) + 1) := by
        have hN : (0 : ℝ) ≤ 8 * (N : ℝ) + 1 := by positivity
        nlinarith

/-- **Estimate on bad words (Section 3, p. 7–8, lines 535–546)**: For any finite subset
$B \subseteq S^i(\underline{x}^{(i-1)})$ (such as a connected segment $B_k^\tau$),
$S_B g(\underline{x}^{(i-1)}) - S_B g(\underline{x}^{(i)}) \le |B|(-1 + 2\varepsilon)$. -/
theorem birkhoffSum_badSegment_sub_le (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (i : ℕ)
    {B : Finset (ℤ × ℤ)} (hB : B ⊆ shellBadWords F (surgeryStep hSSF x i) i) :
    birkhoffSum B g (surgeryStep hSSF x i) - birkhoffSum B g (surgeryStep hSSF x (i + 1)) ≤
      (B.card : ℝ) * (-1 + 2 * ε) := by
  have hf := isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet
  rw [birkhoffSum_sub]
  refine (Finset.sum_le_sum fun u hu => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  have huS := hB hu
  have hf1 : penaltyFn F (shift u (surgeryStep hSSF x i)) = -1 :=
    penaltyFn_eq_neg_one_iff.mpr (mem_shellBadWords_iff.mp huS).2
  have hf2 : penaltyFn F (shift u (surgeryStep hSSF x (i + 1))) = 0 :=
    penaltyFn_shift_ssfReplaceFinset_eq_zero_of_mem hSSF
      (shellBadWords F (surgeryStep hSSF x i) i) (surgeryStep hSSF x i) huS
  have hg1 := (abs_lt.mp (abs_sub_lt_of_lipNorm_sub_lt hf hg hfg
    (shift u (surgeryStep hSSF x i)))).1
  have hg2 := (abs_lt.mp (abs_sub_lt_of_lipNorm_sub_lt hf hg hfg
    (shift u (surgeryStep hSSF x (i + 1))))).2
  linarith

/-- **Estimate on unchanged words (Section 3, p. 8, line 568)**: For every site
$\boldsymbol{u} \in \mathbb{Z}^2$,
$g(\sigma^{\boldsymbol{u}}\underline{x}^{(i-1)}) - g(\sigma^{\boldsymbol{u}}\underline{x}^{(i)})
\le \varepsilon \, d(\sigma^{\boldsymbol{u}}\underline{x}^{(i-1)},
\sigma^{\boldsymbol{u}}\underline{x}^{(i)})$. -/
theorem sub_surgeryStep_le_mul_shiftDist (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (i : ℕ) (u : ℤ × ℤ) :
    g (shift u (surgeryStep hSSF x i)) - g (shift u (surgeryStep hSSF x (i + 1))) ≤
      ε * shiftDist (shift u (surgeryStep hSSF x i)) (shift u (surgeryStep hSSF x (i + 1))) :=
  sub_le_mul_dist_of_le_of_lipNorm_sub_lt
    (isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet) hg hfg
    (penaltyFn_shift_surgeryStep_le_succ hSSF x i u)

/-- Closed-form identity $\sum_{j=0}^M (\mathrm{shell}(j)).\mathrm{card} \cdot 2^{-j} +
(8M + 16) 2^{-M} = 17$, giving $\sum_{\boldsymbol{w} \in \Lambda_M} 2^{-\|\boldsymbol{w}\|_\infty}
\le 17$. -/
private lemma sum_box_half_pow_infNorm_le (M : ℕ) :
    ∑ w ∈ box M, (1 / 2 : ℝ) ^ infNorm w ≤ 17 := by
  rw [← biUnion_shell M, Finset.sum_biUnion fun i _ j _ hij => disjoint_shell hij]
  have hshell_sum : ∀ j : ℕ,
      ∑ w ∈ shell j, (1 / 2 : ℝ) ^ infNorm w = ((shell j).card : ℝ) * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [Finset.sum_congr rfl (fun w hw => by rw [mem_shell_iff.mp hw]),
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hshell_sum]
  have hident : ∀ K : ℕ,
      (∑ j ∈ Finset.range (K + 1), ((shell j).card : ℝ) * (1 / 2 : ℝ) ^ j) +
        (8 * (K : ℝ) + 16) * (1 / 2 : ℝ) ^ K = 17 := by
    intro K
    induction K with
    | zero => simp [shell_zero]; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hcard : ((shell (k + 1)).card : ℝ) = 8 * ((k : ℝ) + 1) := by
        exact_mod_cast card_shell_succ k
      rw [hcard, pow_succ]; push_cast; linarith [ih]
  have hpos : (0 : ℝ) ≤ (8 * (M : ℝ) + 16) * (1 / 2 : ℝ) ^ M := by positivity
  linarith [hident M]

private lemma sum_box_half_pow_infNorm_sub_le (N : ℕ) (v : ℤ × ℤ) :
    ∑ u ∈ box N, (1 / 2 : ℝ) ^ infNorm (u - v) ≤ 17 := by
  let M := N + infNorm v
  let emb : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨fun u => u - v, fun a b hab => sub_left_inj.mp hab⟩
  have hsub : (box N).map emb ⊆ box M := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    rw [mem_box_iff] at hu ⊢
    change infNorm (u + (-v)) ≤ N + infNorm v
    have h1 := infNorm_add_le u (-v)
    have h2 := infNorm_neg v
    omega
  have hmap : ∑ u ∈ box N, (1 / 2 : ℝ) ^ infNorm (u - v) =
      ∑ w ∈ (box N).map emb, (1 / 2 : ℝ) ^ infNorm w := by rw [Finset.sum_map]; rfl
  rw [hmap]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_box_half_pow_infNorm_le M)

omit [TopologicalSpace A] [DiscreteTopology A] [Finite A] in
/-- Sum of shifted distances over $\Lambda_N$ at step $i$:
$\sum_{\boldsymbol{u} \in \Lambda_N} d(\sigma^{\boldsymbol{u}}\underline{x}^{(i-1)},
\sigma^{\boldsymbol{u}}\underline{x}^{(i)}) \le 17 |S^i|$. -/
theorem sum_box_shiftDist_surgeryStep_le (hSSF : IsSingleSiteFillableFor F)
    (x : ℤ × ℤ → A) (N i : ℕ) :
    ∑ u ∈ box N,
      shiftDist (shift u (surgeryStep hSSF x i)) (shift u (surgeryStep hSSF x (i + 1))) ≤
      17 * ((shellBadWords F x i).card : ℝ) := by
  calc ∑ u ∈ box N,
        shiftDist (shift u (surgeryStep hSSF x i)) (shift u (surgeryStep hSSF x (i + 1)))
      ≤ ∑ u ∈ box N, ∑ v ∈ shellBadWords F x i, (1 / 2 : ℝ) ^ infNorm (u - v) :=
        Finset.sum_le_sum fun u _ => shiftDist_shift_le_sum_of_eq_outside
          (fun w hw => (surgeryStep_succ_apply_of_notMem_shellBadWords hSSF x i hw).symm) u
    _ = ∑ v ∈ shellBadWords F x i, ∑ u ∈ box N, (1 / 2 : ℝ) ^ infNorm (u - v) := Finset.sum_comm
    _ ≤ ∑ _v ∈ shellBadWords F x i, (17 : ℝ) :=
        Finset.sum_le_sum fun v _ => sum_box_half_pow_infNorm_sub_le N v
    _ = 17 * ((shellBadWords F x i).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Single-step Birkhoff sum difference bound comparing $g$ with $f$
(Section 3, p. 11, lines 760–761). -/
theorem birkhoffSum_surgeryStep_sub_le (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (N i : ℕ) :
    birkhoffSum (box N) g (surgeryStep hSSF x i) -
      birkhoffSum (box N) g (surgeryStep hSSF x (i + 1)) ≤
      (birkhoffSum (box N) (penaltyFn F) (surgeryStep hSSF x i) -
        birkhoffSum (box N) (penaltyFn F) (surgeryStep hSSF x (i + 1))) +
        17 * ε * ((shellBadWords F x i).card : ℝ) := by
  have hf := isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet
  have hε_pos : 0 < ε := (le_trans (abs_nonneg _) (abs_le_lipNorm (hf.sub hg) x)).trans_lt hfg
  rw [birkhoffSum_sub, birkhoffSum_sub]
  have hsum : ∑ u ∈ box N,
      (g (shift u (surgeryStep hSSF x i)) - g (shift u (surgeryStep hSSF x (i + 1)))) ≤
      (∑ u ∈ box N, (penaltyFn F (shift u (surgeryStep hSSF x i)) -
        penaltyFn F (shift u (surgeryStep hSSF x (i + 1))))) +
        ε * ∑ u ∈ box N, shiftDist (shift u (surgeryStep hSSF x i))
          (shift u (surgeryStep hSSF x (i + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => sub_le_sub_add_mul_dist_of_lipNorm_sub_lt hf hg hfg
      (shift u (surgeryStep hSSF x i)) (shift u (surgeryStep hSSF x (i + 1)))
  have hdist := mul_le_mul_of_nonneg_left (sum_box_shiftDist_surgeryStep_le hSSF x N i) hε_pos.le
  linarith

/-- Total Birkhoff sum bound across steps $i = 0, \ldots, N$ (Section 3, p. 11, lines 760–768):
$\sum_{i=0}^N (S_{\Lambda_N} g(\underline{x}^{(i-1)}) - S_{\Lambda_N} g(\underline{x}^{(i)})) \le
\sum_{i=0}^N (112\varepsilon + (-1 + 32\varepsilon)|S^i|)$. -/
theorem sum_birkhoffSum_surgeryStep_sub_le (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
      (birkhoffSum (box N) g (surgeryStep hSSF x i) -
        birkhoffSum (box N) g (surgeryStep hSSF x (i + 1))) ≤
      ∑ i ∈ Finset.range (N + 1),
        (112 * ε + (-1 + 32 * ε) * ((shellBadWords F x i).card : ℝ)) := by
  have hf := isLipschitz_penaltyFn hSSF.isNearestNeighborForbiddenSet
  have hε_pos : 0 < ε := (le_trans (abs_nonneg _) (abs_le_lipNorm (hf.sub hg) x)).trans_lt hfg
  have htel_f : ∑ i ∈ Finset.range (N + 1),
      (birkhoffSum (box N) (penaltyFn F) (surgeryStep hSSF x i) -
        birkhoffSum (box N) (penaltyFn F) (surgeryStep hSSF x (i + 1))) =
      -∑ i ∈ Finset.range (N + 1), ((shellBadWords F x i).card : ℝ) := by
    rw [sum_birkhoffSum_surgeryStep_sub_eq hSSF (penaltyFn F) x N N,
      birkhoffSum_penaltyFn_surgeryConfig_eq_zero, sub_zero,
      birkhoffSum_penaltyFn_eq_neg_card_badWordSet, ← sum_card_shellBadWords F x N, Nat.cast_sum]
  have hstep := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (N + 1)) =>
    birkhoffSum_surgeryStep_sub_le hSSF hg hfg x N i
  rw [Finset.sum_add_distrib, htel_f, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] at hstep
  refine hstep.trans (Finset.sum_le_sum fun i _ => ?_)
  have hcard : (0 : ℝ) ≤ ((shellBadWords F x i).card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Normalized Følner average bound (Section 3, p. 11, lines 766–770)**:
For $0 < \varepsilon \le 1/64$ and $\|f - g\|_{\mathrm{Lip}} < \varepsilon$,
$$\frac{1}{(2N+1)^2}(S_{\Lambda_N} g(\underline{x}) - S_{\Lambda_N} g(\tilde{\underline{x}}))
\le \frac{112\varepsilon(N+1) + 2(8N+1)}{(2N+1)^2} -
\frac{1}{2}\frac{1}{(2N+1)^2}\#\{\boldsymbol{u} \in \Lambda_N \mid
\sigma^{\boldsymbol{u}}\underline{x} \in I^c\}.$$ -/
theorem folnerAvg_sub_surgeryLimit_le (hSSF : IsSingleSiteFillableFor F)
    {g : (ℤ × ℤ → A) → ℝ} {ε : ℝ} (hg : IsLipschitz g) (hε : ε ≤ 1 / 64)
    (hfg : lipNorm (penaltyFn F - g) < ε) (x : ℤ × ℤ → A) (N : ℕ) :
    ((2 * (N : ℝ) + 1) ^ 2)⁻¹ *
      (birkhoffSum (box N) g x - birkhoffSum (box N) g (surgeryLimit hSSF x)) ≤
      (112 * ε * ((N : ℝ) + 1) + 2 * (8 * (N : ℝ) + 1)) / (2 * (N : ℝ) + 1) ^ 2 -
        (1 / 2 : ℝ) * ((2 * (N : ℝ) + 1) ^ 2)⁻¹ * ((badWordSet F (box N) x).card : ℝ) := by
  have h1 := birkhoffSum_sub_surgeryLimit_eq_sum_steps hSSF g x N
  have h2 := sum_birkhoffSum_surgeryStep_sub_le hSSF hg hfg x N
  have h3 := birkhoffSum_surgeryConfig_sub_surgeryLimit_le hSSF hg (by linarith) hfg x N
  have hsum_eval : ∑ i ∈ Finset.range (N + 1),
      (112 * ε + (-1 + 32 * ε) * ((shellBadWords F x i).card : ℝ)) =
      112 * ε * ((N : ℝ) + 1) + (-1 + 32 * ε) * ((badWordSet F (box N) x).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Nat.cast_sum, sum_card_shellBadWords F x N]
    push_cast; ring
  have hcard_nonneg : (0 : ℝ) ≤ ((badWordSet F (box N) x).card : ℝ) := Nat.cast_nonneg _
  have htot : birkhoffSum (box N) g x - birkhoffSum (box N) g (surgeryLimit hSSF x) ≤
      (112 * ε * ((N : ℝ) + 1) + 2 * (8 * (N : ℝ) + 1)) -
        (1 / 2 : ℝ) * ((badWordSet F (box N) x).card : ℝ) := by nlinarith
  exact (mul_le_mul_of_nonneg_left htot
    (by positivity : (0 : ℝ) ≤ ((2 * (N : ℝ) + 1) ^ 2)⁻¹)).trans_eq (by ring)

end BirkhoffEstimates

end Papers.arxiv_2503_06958
