module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.WellFoundedness

/-!
# The $n$-th Closure $\mathsf{Cl}_n$ and the Closure Extension Lemma

This module formalizes the third part of Section 4 Part 1 (`cantor_robinson.tex`,
lines 2083–2520) for Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"*
(`arXiv:2509.15191v1`):

1. **The $n$-th closure $\mathsf{Cl}_n(Y)$ and rank function $\mathsf{rk}$**:
   `dZeroElem`, `dZeroSet`, `clSet`, `clRank`, and monotonicity/membership lemmas.
2. **Closure Extension Lemma**:
   `nthClosureLemma` (together with `wSet_image_eq_of_isLTIsoOn`, `bPair_reflect_of_isLTIsoOn`,
   and `nthClosure_of_isLTIsoOn`), showing that a `Good` $L_{\mathbb{T}}^-$-embedding $F$ on
   $\mathcal{W}_{k+N}(X)$ satisfying backward `bPair`-child reflection (automatically true for
   every $L_{\mathbb{T}}$-isomorphism $\mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ with
   $F[X] = Y$) extends to a `Good` injective $L_{\mathbb{T}}^-$-homomorphism $L$ on
   $\mathsf{Cl}_{N-1}(\mathcal{W}_k(X, \mathsf{d}^0_0))$ (with injectivity on all of
   $\mathsf{Cl}_N$ and step-preservation from $\mathsf{Cl}_{N-1}$ to $\mathsf{Cl}_N$) that agrees
   with $F$ on $\mathcal{W}_k(X)$ and fixes $\{\mathsf{d}^m_0 \mid m \in \mathbb{Z}\}$.
3. **Counterexample to the unguarded statement**:
   `closureLemma_unguarded_counterexample`, demonstrating that without backward child reflection or
   surjectivity, a `Good` $L_{\mathbb{T}}$-embedding on $\mathcal{W}_{k+N}(X)$ need not admit any
   injective $L_{\mathbb{T}}^-$-homomorphism extension fixing $\{\mathsf{d}^m_0\}$.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

/-! ### The zero-row base element and $n$-th closure $\mathsf{Cl}_n(Y)$ -/

/-- The base zero-row element $\mathsf{d}^0_0 \in \mathbb{T}$. -/
noncomputable def dZeroElem : ↥TSet :=
  ⟨dConst 0 0, dConst_mem_TSet 0 0⟩

/-- The zero-th row $D_0^{\mathrm{row}} = \{\mathsf{d}^m_0 \mid m \in \mathbb{Z}\}$. -/
def dZeroSet : Set ↥TSet :=
  {w : ↥TSet | IsDZero w}

@[simp]
theorem mem_dZeroSet_iff {w : ↥TSet} : w ∈ dZeroSet ↔ IsDZero w := by rfl

@[simp]
theorem wSet_dZeroElem (k : ℕ) : wSet k ({dZeroElem} : Set ↥TSet) = dZeroSet := by
  ext w
  rw [dZeroElem, wSet_dConst_singleton, mem_dZeroSet_iff, isDZero_def]
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff]

theorem wSet_insert_dZeroElem (k : ℕ) (X : Set ↥TSet) :
    wSet k (insert dZeroElem X) = wSet k X ∪ dZeroSet := by
  rw [Set.insert_eq, wSet_union, wSet_dZeroElem, Set.union_comm]

/-- Recursive $n$-th closure $\mathsf{Cl}_n(Y)$ under pairing, $\mathcal{R}_m$, and
$\mathcal{A}_n$ ($n \ge 2$) (`cantor_robinson.tex`, lines 2086–2100). -/
def clSet : ℕ → Set ↥TSet → Set ↥TSet
  | 0, Y => Y
  | n + 1, Y =>
    clSet n Y ∪
      {z : ↥TSet | ∃ w ∈ clSet n Y, ∃ v ∈ clSet n Y, z.1 = bPair w.1 v.1} ∪
      {z : ↥TSet | ∃ (m : ℤ) (w : ↥TSet), w ∈ clSet n Y ∧ z.1 = rMap m w.1} ∪
      {z : ↥TSet | ∃ (m : ℕ), 2 ≤ m ∧ ∃ w ∈ clSet n Y, z.1 = aMap m w.1}

@[simp]
theorem clSet_zero (Y : Set ↥TSet) : clSet 0 Y = Y := by rfl

theorem mem_clSet_succ_iff {n : ℕ} {Y : Set ↥TSet} {z : ↥TSet} :
    z ∈ clSet (n + 1) Y ↔
      z ∈ clSet n Y ∨
      (∃ w ∈ clSet n Y, ∃ v ∈ clSet n Y, z.1 = bPair w.1 v.1) ∨
      (∃ (m : ℤ) (w : ↥TSet), w ∈ clSet n Y ∧ z.1 = rMap m w.1) ∨
      (∃ (m : ℕ), 2 ≤ m ∧ ∃ w ∈ clSet n Y, z.1 = aMap m w.1) := by
  simp only [clSet, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

theorem clSet_mono_left {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (Y : Set ↥TSet) :
    clSet n₁ Y ⊆ clSet n₂ Y := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (fun z hz ↦ mem_clSet_succ_iff.mpr (Or.inl hz))

theorem subset_clSet (n : ℕ) (Y : Set ↥TSet) : Y ⊆ clSet n Y := by
  simpa using clSet_mono_left (Nat.zero_le n) Y

theorem clSet_mono_right (n : ℕ) {Y₁ Y₂ : Set ↥TSet} (hsub : Y₁ ⊆ Y₂) :
    clSet n Y₁ ⊆ clSet n Y₂ := by
  induction n with
  | zero => exact hsub
  | succ n ih =>
    intro z hz
    rcases mem_clSet_succ_iff.mp hz with h0 | ⟨w, hw, v, hv, heq⟩ | ⟨m, w, hw, heq⟩ |
        ⟨m, hm, w, hw, heq⟩
    · exact mem_clSet_succ_iff.mpr (Or.inl (ih h0))
    · exact mem_clSet_succ_iff.mpr (Or.inr (Or.inl ⟨w, ih hw, v, ih hv, heq⟩))
    · exact mem_clSet_succ_iff.mpr (Or.inr (Or.inr (Or.inl ⟨m, w, ih hw, heq⟩)))
    · exact mem_clSet_succ_iff.mpr (Or.inr (Or.inr (Or.inr ⟨m, hm, w, ih hw, heq⟩)))

theorem bPair_mem_clSet {n : ℕ} {Y : Set ↥TSet} {w v : ↥TSet}
    (hw : w ∈ clSet n Y) (hv : v ∈ clSet n Y) :
    ⟨bPair w.1 v.1, bPair_mem_TSet w.2 v.2⟩ ∈ clSet (n + 1) Y :=
  mem_clSet_succ_iff.mpr (Or.inr (Or.inl ⟨w, hw, v, hv, rfl⟩))

theorem rMap_mem_clSet {n : ℕ} {Y : Set ↥TSet} (m : ℤ) {w : ↥TSet} (hw : w ∈ clSet n Y) :
    ⟨rMap m w.1, rMap_mem_TSet m w.2⟩ ∈ clSet (n + 1) Y :=
  mem_clSet_succ_iff.mpr (Or.inr (Or.inr (Or.inl ⟨m, w, hw, rfl⟩)))

theorem aMap_mem_clSet {n : ℕ} {Y : Set ↥TSet} {m : ℕ} (hm : 2 ≤ m) {w : ↥TSet}
    (hw : w ∈ clSet n Y) :
    ⟨aMap m w.1, aMap_mem_TSet m w.2⟩ ∈ clSet (n + 1) Y :=
  mem_clSet_succ_iff.mpr (Or.inr (Or.inr (Or.inr ⟨m, hm, w, hw, rfl⟩)))

/-- Stage rank $\mathsf{rk}(w) = \min \{ m \in \mathbb{N} : w \in \mathsf{Cl}_m(Y) \}$ when
$w \in \bigcup_m \mathsf{Cl}_m(Y)$, and `0` otherwise. -/
noncomputable def clRank (Y : Set ↥TSet) (w : ↥TSet) : ℕ :=
  @dite _ (∃ m : ℕ, w ∈ clSet m Y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) h)
    (fun _ ↦ 0)

theorem mem_clSet_clRank {Y : Set ↥TSet} {n : ℕ} {w : ↥TSet} (hw : w ∈ clSet n Y) :
    w ∈ clSet (clRank Y w) Y ∧ clRank Y w ≤ n := by
  have hex : ∃ m : ℕ, w ∈ clSet m Y := ⟨n, hw⟩
  simp only [clRank, hex, ↓reduceDIte]
  exact ⟨@Nat.find_spec (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) hex,
    @Nat.find_min' (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) hex n hw⟩

theorem clRank_le_of_mem_clSet {Y : Set ↥TSet} {n : ℕ} {w : ↥TSet} (hw : w ∈ clSet n Y) :
    clRank Y w ≤ n :=
  (mem_clSet_clRank hw).2

theorem clRank_eq_zero_iff {Y : Set ↥TSet} {n : ℕ} {w : ↥TSet} (hw : w ∈ clSet n Y) :
    clRank Y w = 0 ↔ w ∈ Y := by
  refine ⟨fun h0 ↦ ?_, fun hY ↦ Nat.eq_zero_of_le_zero (clRank_le_of_mem_clSet (n := 0) hY)⟩
  have hspec := (mem_clSet_clRank hw).1
  rwa [h0, clSet_zero] at hspec

private theorem clSet_pred_mem_of_pos {Y : Set ↥TSet} {w : ↥TSet}
    (hmem : w ∈ clSet (clRank Y w) Y) (hpos : 0 < clRank Y w) :
    w ∉ clSet (clRank Y w - 1) Y := by
  have hex : ∃ m : ℕ, w ∈ clSet m Y := ⟨clRank Y w, hmem⟩
  have hlt : clRank Y w - 1 < @Nat.find (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) hex := by
    have hval : clRank Y w = @Nat.find (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) hex := by
      simp only [clRank, hex, ↓reduceDIte]
    omega
  exact @Nat.find_min (fun m ↦ w ∈ clSet m Y) (Classical.decPred _) hex (clRank Y w - 1) hlt

/-! ### Recursive extension map `clLift` and its properties -/

private noncomputable def clLiftStep (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) (w : ↥TSet)
    (rec : ∀ z : ↥TSet,
      clRank (wSet k X ∪ dZeroSet) z < clRank (wSet k X ∪ dZeroSet) w → ↥TSet) :
    ↥TSet :=
  let Y := wSet k X ∪ dZeroSet
  @dite _ (IsDZero w) (Classical.propDecidable _) (fun _ ↦ w) fun _ ↦
    @dite _ (w ∈ wSet k X) (Classical.propDecidable _) (fun _ ↦ F w) fun _ ↦
      @dite _ (∃ (m : ℤ) (s : ↥TSet), clRank Y s < clRank Y w ∧ w.1 = rMap m s.1)
        (Classical.propDecidable _)
        (fun h ↦
          ⟨rMap h.choose (rec h.choose_spec.choose h.choose_spec.choose_spec.1).1,
            rMap_mem_TSet _ (rec h.choose_spec.choose h.choose_spec.choose_spec.1).2⟩)
        fun _ ↦
          @dite _
            (∃ (n : ℕ) (s : ↥TSet), 3 ≤ n ∧ clRank Y s < clRank Y w ∧ w.1 = aMap n s.1)
            (Classical.propDecidable _)
            (fun h ↦
              ⟨aMap h.choose (rec h.choose_spec.choose h.choose_spec.choose_spec.2.1).1,
                aMap_mem_TSet _ (rec h.choose_spec.choose h.choose_spec.choose_spec.2.1).2⟩)
            fun _ ↦
              @dite _
                (∃ (s t : ↥TSet),
                  clRank Y s < clRank Y w ∧ clRank Y t < clRank Y w ∧ w.1 = bPair s.1 t.1)
                (Classical.propDecidable _)
                (fun h ↦
                  ⟨bPair (rec h.choose h.choose_spec.choose_spec.1).1
                      (rec h.choose_spec.choose h.choose_spec.choose_spec.2.1).1,
                    bPair_mem_TSet (rec h.choose h.choose_spec.choose_spec.1).2
                      (rec h.choose_spec.choose h.choose_spec.choose_spec.2.1).2⟩)
                fun _ ↦ w

private noncomputable def clLift (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : ↥TSet → ↥TSet :=
  (measure (clRank (wSet k X ∪ dZeroSet))).wf.fix (clLiftStep k X F)

private theorem clLift_of_isDZero (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) {w : ↥TSet}
    (hd : IsDZero w) : clLift k X F w = w := by
  rw [clLift, WellFounded.fix_eq, clLiftStep]
  simp only [hd, ↓reduceDIte]

private theorem clLift_of_mem_wSet (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet)
    (hgood : ∀ w ∈ wSet k X, IsDZero w → F w = w) {w : ↥TSet} (hw : w ∈ wSet k X) :
    clLift k X F w = F w := by
  by_cases hd : IsDZero w
  · rw [clLift_of_isDZero k X F hd, hgood w hw hd]
  · rw [clLift, WellFounded.fix_eq, clLiftStep]
    simp only [hd, hw, ↓reduceDIte]

private theorem clLift_rMap_lt (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) {w s : ↥TSet}
    (hwY : w ∉ wSet k X ∪ dZeroSet) (m : ℤ)
    (hlt : clRank (wSet k X ∪ dZeroSet) s < clRank (wSet k X ∪ dZeroSet) w)
    (heq : w.1 = rMap m s.1) :
    clLift k X F w =
      ⟨rMap m (clLift k X F s).1, rMap_mem_TSet m (clLift k X F s).2⟩ := by
  have hd : ¬ IsDZero w := fun h ↦ hwY (Or.inr h)
  have hwX : w ∉ wSet k X := fun h ↦ hwY (Or.inl h)
  have hex : ∃ (m₀ : ℤ) (s₀ : ↥TSet),
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧ w.1 = rMap m₀ s₀.1 :=
    ⟨m, s, hlt, heq⟩
  rw [clLift, WellFounded.fix_eq, clLiftStep]
  simp only [hd, hwX, hex, ↓reduceDIte]
  have hspec := heq.symm.trans hex.choose_spec.choose_spec.2
  by_cases hm : m = hex.choose
  · subst hm
    rw [rMap_inj] at hspec
    have hs : hex.choose_spec.choose = s := Subtype.ext hspec.symm
    apply Subtype.ext
    dsimp only
    rw [hs]
  · exact absurd hspec (rMap_ne_rMap hm s.1 _)

private theorem clLift_aMap_lt (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) {w s : ↥TSet}
    (hwY : w ∉ wSet k X ∪ dZeroSet) {n : ℕ} (hn : 3 ≤ n)
    (hlt : clRank (wSet k X ∪ dZeroSet) s < clRank (wSet k X ∪ dZeroSet) w)
    (heq : w.1 = aMap n s.1) :
    clLift k X F w =
      ⟨aMap n (clLift k X F s).1, aMap_mem_TSet n (clLift k X F s).2⟩ := by
  have hd : ¬ IsDZero w := fun h ↦ hwY (Or.inr h)
  have hwX : w ∉ wSet k X := fun h ↦ hwY (Or.inl h)
  have hnotr : ¬ ∃ (m₀ : ℤ) (s₀ : ↥TSet),
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧ w.1 = rMap m₀ s₀.1 := by
    rintro ⟨m₀, s₀, _, hr⟩
    rw [heq] at hr
    exact aMap_ne_rMap (by omega) m₀ s.1 s₀.1 hr
  have hex : ∃ (n₀ : ℕ) (s₀ : ↥TSet), 3 ≤ n₀ ∧
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧ w.1 = aMap n₀ s₀.1 :=
    ⟨n, s, hn, hlt, heq⟩
  rw [clLift, WellFounded.fix_eq, clLiftStep]
  simp only [hd, hwX, hnotr, hex, ↓reduceDIte]
  have hn0 := hex.choose_spec.choose_spec.1
  have hspec := heq.symm.trans hex.choose_spec.choose_spec.2.2
  by_cases hneq : n = hex.choose
  · subst hneq
    rw [aMap_inj (by omega)] at hspec
    have hs : hex.choose_spec.choose = s := Subtype.ext hspec.symm
    apply Subtype.ext
    dsimp only
    rw [hs]
  · exact absurd hspec (aMap_ne_aMap (by omega) (by omega) hneq s.1 _)

private theorem clLift_bPair_lt (k : ℕ) (X : Set ↥TSet) (F : ↥TSet → ↥TSet) {w s t : ↥TSet}
    (hwY : w ∉ wSet k X ∪ dZeroSet)
    (hnotr : ¬ ∃ (m₀ : ℤ) (s₀ : ↥TSet),
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧ w.1 = rMap m₀ s₀.1)
    (hnota : ¬ ∃ (n₀ : ℕ) (s₀ : ↥TSet), 3 ≤ n₀ ∧
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧ w.1 = aMap n₀ s₀.1)
    (hlts : clRank (wSet k X ∪ dZeroSet) s < clRank (wSet k X ∪ dZeroSet) w)
    (hltt : clRank (wSet k X ∪ dZeroSet) t < clRank (wSet k X ∪ dZeroSet) w)
    (heq : w.1 = bPair s.1 t.1) :
    clLift k X F w =
      ⟨bPair (clLift k X F s).1 (clLift k X F t).1,
        bPair_mem_TSet (clLift k X F s).2 (clLift k X F t).2⟩ := by
  have hd : ¬ IsDZero w := fun h ↦ hwY (Or.inr h)
  have hwX : w ∉ wSet k X := fun h ↦ hwY (Or.inl h)
  have hex : ∃ (s₀ t₀ : ↥TSet),
      clRank (wSet k X ∪ dZeroSet) s₀ < clRank (wSet k X ∪ dZeroSet) w ∧
      clRank (wSet k X ∪ dZeroSet) t₀ < clRank (wSet k X ∪ dZeroSet) w ∧
      w.1 = bPair s₀.1 t₀.1 :=
    ⟨s, t, hlts, hltt, heq⟩
  rw [clLift, WellFounded.fix_eq, clLiftStep]
  simp only [hd, hwX, hnotr, hnota, hex, ↓reduceDIte]
  have hspec := heq.symm.trans hex.choose_spec.choose_spec.2.2
  rw [bPair_inj] at hspec
  have hs : hex.choose = s := Subtype.ext hspec.1.symm
  have ht : hex.choose_spec.choose = t := Subtype.ext hspec.2.symm
  apply Subtype.ext
  exact congrArg₂ (fun x y : ↥TSet ↦ bPair (clLift k X F x).1 (clLift k X F y).1) hs ht

private theorem mem_clSet_pred_of_rMap {Y : Set ↥TSet} {N : ℕ} {w s : ↥TSet}
    (hw : w ∈ clSet N Y) (hpos : 0 < clRank Y w) {m : ℤ} (heq : w.1 = rMap m s.1) :
    s ∈ clSet (clRank Y w - 1) Y := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, clRank Y w = r + 1 := ⟨clRank Y w - 1, by omega⟩
  have hmem := (mem_clSet_clRank hw).1
  have hnmem := clSet_pred_mem_of_pos hmem hpos
  rw [hr] at hmem hnmem ⊢
  rw [Nat.add_sub_cancel] at hnmem ⊢
  rcases mem_clSet_succ_iff.mp hmem with hprev | ⟨a, ha, b, hb, hab⟩ | ⟨m', a, ha, haeq⟩ |
      ⟨n, hn2, a, ha, haeq⟩
  · exact absurd hprev hnmem
  · rw [heq, rMap_eq_bPair, bPair_inj] at hab
    rwa [Subtype.ext hab.2]
  · rw [heq] at haeq
    by_cases hm : m = m'
    · subst hm; rw [rMap_inj] at haeq; rwa [Subtype.ext haeq]
    · exact absurd haeq (rMap_ne_rMap hm s.1 a.1)
  · rcases Nat.lt_or_eq_of_le hn2 with hn3 | rfl
    · exact absurd (heq.symm.trans haeq) (rMap_ne_aMap m (by omega) s.1 a.1)
    · rw [heq, rMap_eq_bPair, aMap_two, bPair_inj] at haeq
      rwa [Subtype.ext haeq.2]

private theorem mem_clSet_pred_of_aMap {Y : Set ↥TSet} {N : ℕ} {w s : ↥TSet}
    (hw : w ∈ clSet N Y) (hpos : 0 < clRank Y w) {n : ℕ} (hn : 2 ≤ n) (heq : w.1 = aMap n s.1) :
    s ∈ clSet (clRank Y w - 1) Y := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, clRank Y w = r + 1 := ⟨clRank Y w - 1, by omega⟩
  have hmem := (mem_clSet_clRank hw).1
  have hnmem := clSet_pred_mem_of_pos hmem hpos
  rw [hr] at hmem hnmem ⊢
  rw [Nat.add_sub_cancel] at hnmem ⊢
  rcases mem_clSet_succ_iff.mp hmem with hprev | ⟨a, ha, b, hb, hab⟩ | ⟨m', a, ha, haeq⟩ |
      ⟨n', hn2, a, ha, haeq⟩
  · exact absurd hprev hnmem
  · rw [heq, aMap_eq_bPair hn, bPair_inj] at hab
    rwa [Subtype.ext hab.2]
  · exact absurd (heq.symm.trans haeq) (aMap_ne_rMap hn m' s.1 a.1)
  · rw [heq] at haeq
    by_cases hneq : n = n'
    · subst hneq; rw [aMap_inj (by omega)] at haeq; rwa [Subtype.ext haeq]
    · exact absurd haeq (aMap_ne_aMap hn hn2 hneq s.1 a.1)

private inductive ClStepShape (Y : Set ↥TSet) (N : ℕ) (w : ↥TSet) : Prop
  | rmap (m : ℤ) (s : ↥TSet) (hs_mem : s ∈ clSet N Y) (hs : clRank Y s < clRank Y w)
      (heq : w.1 = rMap m s.1)
  | amap (n : ℕ) (hn : 3 ≤ n) (s : ↥TSet) (hs_mem : s ∈ clSet N Y)
      (hs : clRank Y s < clRank Y w) (heq : w.1 = aMap n s.1)
  | bpair (s t : ↥TSet) (hs_mem : s ∈ clSet N Y) (ht_mem : t ∈ clSet N Y)
      (hs : clRank Y s < clRank Y w) (ht : clRank Y t < clRank Y w)
      (hnotr : ¬ ∃ (m₀ : ℤ) (s₀ : ↥TSet), clRank Y s₀ < clRank Y w ∧ w.1 = rMap m₀ s₀.1)
      (hnota : ¬ ∃ (n₀ : ℕ) (s₀ : ↥TSet),
        3 ≤ n₀ ∧ clRank Y s₀ < clRank Y w ∧ w.1 = aMap n₀ s₀.1)
      (heq : w.1 = bPair s.1 t.1)

private theorem clStepShape_of_pos {Y : Set ↥TSet} {N : ℕ} {w : ↥TSet}
    (hw : w ∈ clSet N Y) (hpos : 0 < clRank Y w) : ClStepShape Y N w := by
  classical
  have hrk_le : clRank Y w ≤ N := clRank_le_of_mem_clSet hw
  by_cases hrm : ∃ (m : ℤ) (s : ↥TSet), clRank Y s < clRank Y w ∧ w.1 = rMap m s.1
  · rcases hrm with ⟨m, s, hs, heq⟩
    have hspred := mem_clSet_pred_of_rMap hw hpos heq
    exact ClStepShape.rmap m s (clSet_mono_left (by omega) Y hspred) hs heq
  · by_cases ham : ∃ (n : ℕ) (s : ↥TSet), 3 ≤ n ∧ clRank Y s < clRank Y w ∧ w.1 = aMap n s.1
    · rcases ham with ⟨n, s, hn, hs, heq⟩
      have hspred := mem_clSet_pred_of_aMap hw hpos (by omega) heq
      exact ClStepShape.amap n hn s (clSet_mono_left (by omega) Y hspred) hs heq
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, clRank Y w = r + 1 := ⟨clRank Y w - 1, by omega⟩
      have hmem := (mem_clSet_clRank hw).1
      have hnmem := clSet_pred_mem_of_pos hmem hpos
      rw [hr] at hmem hnmem
      rw [Nat.add_sub_cancel] at hnmem
      rcases mem_clSet_succ_iff.mp hmem with hprev | ⟨s, hs, t, ht, heq⟩ | ⟨m, s, hs, heq⟩ |
          ⟨n, hn2, s, hs, heq⟩
      · exact absurd hprev hnmem
      · have hs_le : r ≤ N := by omega
        exact ClStepShape.bpair s t (clSet_mono_left hs_le Y hs) (clSet_mono_left hs_le Y ht)
          (hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet hs))
          (hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet ht)) hrm ham heq
      · exact absurd ⟨m, s, hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet hs), heq⟩ hrm
      · rcases Nat.lt_or_eq_of_le hn2 with hn3 | rfl
        · exact absurd ⟨n, s, hn3, hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet hs), heq⟩ ham
        · have hs_le : r ≤ N := by omega
          exact ClStepShape.bpair s s (clSet_mono_left hs_le Y hs) (clSet_mono_left hs_le Y hs)
            (hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet hs))
            (hr ▸ Nat.lt_succ_of_le (clRank_le_of_mem_clSet hs)) hrm ham (heq.trans (aMap_two s.1))

private theorem clLift_eq_F_iff {k N : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X) :
    ∀ {v : ↥TSet}, v ∈ clSet N (wSet k X ∪ dZeroSet) →
      ∀ {w : ↥TSet}, w ∈ wSet (k + N - clRank (wSet k X ∪ dZeroSet) v) X →
        (clLift k X F v = F w ↔ v = w) := by
  let Y := wSet k X ∪ dZeroSet
  have hstrong : ∀ r : ℕ, ∀ v : ↥TSet, clRank Y v ≤ r → v ∈ clSet N Y →
      ∀ w ∈ wSet (k + N - clRank Y v) X, (clLift k X F v = F w ↔ v = w) := by
    intro r
    induction r with
    | zero =>
      intro v hrv hv w hw
      have hrv0 : clRank Y v = 0 := Nat.eq_zero_of_le_zero hrv
      have hvY : v ∈ Y := (clRank_eq_zero_iff hv).mp hrv0
      rw [hrv0, Nat.sub_zero] at hw
      rcases hvY with hvX | hvD
      · have hL : clLift k X F v = F v :=
          clLift_of_mem_wSet k X F (fun z hz hdz ↦ hgood.fixes_dZero
            (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hvX
        rw [hL]
        exact hF.injOn.eq_iff (wSet_mono_left (Nat.le_add_right k N) X hvX) hw
      · rw [mem_dZeroSet_iff] at hvD
        rw [clLift_of_isDZero k X F hvD]
        refine ⟨fun heq ↦ ?_, fun hvw ↦ ?_⟩
        · have hdFw : IsDZero (F w) := by rwa [← heq]
          have hFw : F w = w := hgood.eq_of_isDZero_image hw hdFw
          rw [hFw] at heq; exact heq
        · rw [← hvw] at hw ⊢
          exact (hgood.fixes_dZero hw hvD).symm
    | succ r ih =>
      intro v hrv hv w hw
      by_cases h0 : clRank Y v = 0
      · exact ih v (by omega) hv w hw
      have hpos : 0 < clRank Y v := Nat.pos_of_ne_zero h0
      have hvY : v ∉ Y := fun hmem ↦ h0 ((clRank_eq_zero_iff hv).mpr hmem)
      have hrk_le : clRank Y v ≤ N := clRank_le_of_mem_clSet hv
      have hlt_kN : k + N - clRank Y v < k + N := by omega
      have hw_top : w ∈ wSet (k + N) X :=
        wSet_mono_left (Nat.sub_le (k + N) (clRank Y v)) X hw
      rcases clStepShape_of_pos hv hpos with
        ⟨m, s, hs_mem, hs, heq⟩ | ⟨n, hn3, s, hs_mem, hs, heq⟩ |
        ⟨s, t, hs_mem, ht_mem, hs, ht, hnotr, hnota, heq⟩
      · have hs_le : clRank Y s ≤ r := by omega
        have hL := clLift_rMap_lt k X F hvY m hs heq
        have hs_sub : k + N - clRank Y v + 1 ≤ k + N - clRank Y s := by omega
        refine ⟨fun hLF ↦ ?_, fun hvw ↦ ?_⟩
        · have hpair : (F w).1 = bPair (rMap (m - 1) (clLift k X F s).1) (clLift k X F s).1 := by
            rw [← hLF, hL]
            exact rMap_eq_bPair m (clLift k X F s).1
          have href := hreflect (k + N - clRank Y v) hlt_kN w hw
            ⟨rMap (m - 1) (clLift k X F s).1, rMap_mem_TSet (m - 1) (clLift k X F s).2⟩
            (clLift k X F s) hpair
          rcases href.2 with ⟨u, hu, huF⟩
          have hu_s : u ∈ wSet (k + N - clRank Y s) X := wSet_mono_left hs_sub X hu
          have hsu : s = u := (ih s hs_le hs_mem u hu_s).mp huF.symm
          have hu_top : u ∈ wSet (k + N) X := wSet_mono_left (Nat.le_of_lt_succ (by omega)) X hu
          have hFu : (F w).1 = rMap m (F u).1 := by
            rw [← hLF, hL]; exact congrArg (fun z : ↥TSet ↦ rMap m z.1) huF.symm
          have hw_eq := (hF.rMap_iff m hu_top hw_top).mpr hFu
          exact Subtype.ext (heq.trans (hsu ▸ hw_eq.symm))
        · subst hvw
          have hv_succ : s ∈ wSet (k + N - clRank Y v + 1) X := rMap_mem_wSet_elim hw m heq
          have hs_w : s ∈ wSet (k + N - clRank Y s) X := wSet_mono_left hs_sub X hv_succ
          have hLs : clLift k X F s = F s := (ih s hs_le hs_mem s hs_w).mpr rfl
          have hs_top : s ∈ wSet (k + N) X := wSet_mono_left (Nat.sub_le _ _) X hs_w
          have hFw : (F v).1 = rMap m (F s).1 := (hF.rMap_iff m hs_top hw_top).mp heq
          apply Subtype.ext
          rw [hL, hFw, hLs]
      · have hs_le : clRank Y s ≤ r := by omega
        have hL := clLift_aMap_lt k X F hvY hn3 hs heq
        have hs_sub : k + N - clRank Y v + 1 ≤ k + N - clRank Y s := by omega
        refine ⟨fun hLF ↦ ?_, fun hvw ↦ ?_⟩
        · have hpair : (F w).1 = bPair (aMap (n - 1) (clLift k X F s).1) (clLift k X F s).1 := by
            rw [← hLF, hL]
            exact aMap_eq_bPair (by omega) (clLift k X F s).1
          have href := hreflect (k + N - clRank Y v) hlt_kN w hw
            ⟨aMap (n - 1) (clLift k X F s).1, aMap_mem_TSet (n - 1) (clLift k X F s).2⟩
            (clLift k X F s) hpair
          rcases href.2 with ⟨u, hu, huF⟩
          have hu_s : u ∈ wSet (k + N - clRank Y s) X := wSet_mono_left hs_sub X hu
          have hsu : s = u := (ih s hs_le hs_mem u hu_s).mp huF.symm
          have hu_top : u ∈ wSet (k + N) X := wSet_mono_left (Nat.le_of_lt_succ (by omega)) X hu
          have hFu : (F w).1 = aMap n (F u).1 := by
            rw [← hLF, hL]; exact congrArg (fun z : ↥TSet ↦ aMap n z.1) huF.symm
          have hw_eq := (hF.aMap_iff (by omega) hu_top hw_top).mpr hFu
          exact Subtype.ext (heq.trans (hsu ▸ hw_eq.symm))
        · subst hvw
          have hv_succ : s ∈ wSet (k + N - clRank Y v + 1) X :=
            aMap_mem_wSet_elim hw (by omega) heq
          have hs_w : s ∈ wSet (k + N - clRank Y s) X := wSet_mono_left hs_sub X hv_succ
          have hLs : clLift k X F s = F s := (ih s hs_le hs_mem s hs_w).mpr rfl
          have hs_top : s ∈ wSet (k + N) X := wSet_mono_left (Nat.sub_le _ _) X hs_w
          have hFw : (F v).1 = aMap n (F s).1 := (hF.aMap_iff (by omega) hs_top hw_top).mp heq
          apply Subtype.ext
          rw [hL, hFw, hLs]
      · have hs_le : clRank Y s ≤ r := by omega
        have ht_le : clRank Y t ≤ r := by omega
        have hL := clLift_bPair_lt k X F hvY hnotr hnota hs ht heq
        have hs_sub : k + N - clRank Y v + 1 ≤ k + N - clRank Y s := by omega
        have ht_sub : k + N - clRank Y v + 1 ≤ k + N - clRank Y t := by omega
        refine ⟨fun hLF ↦ ?_, fun hvw ↦ ?_⟩
        · have hpair : (F w).1 = bPair (clLift k X F s).1 (clLift k X F t).1 := by
            rw [← hLF, hL]
          have href := hreflect (k + N - clRank Y v) hlt_kN w hw
            (clLift k X F s) (clLift k X F t) hpair
          rcases href.1 with ⟨u₀, hu₀, hu₀F⟩
          rcases href.2 with ⟨u₁, hu₁, hu₁F⟩
          have hsu₀ : s = u₀ := (ih s hs_le hs_mem u₀ (wSet_mono_left hs_sub X hu₀)).mp hu₀F.symm
          have htu₁ : t = u₁ := (ih t ht_le ht_mem u₁ (wSet_mono_left ht_sub X hu₁)).mp hu₁F.symm
          have hu₀_top : u₀ ∈ wSet (k + N) X :=
            wSet_mono_left (Nat.le_of_lt_succ (by omega)) X hu₀
          have hu₁_top : u₁ ∈ wSet (k + N) X :=
            wSet_mono_left (Nat.le_of_lt_succ (by omega)) X hu₁
          have hFu : (F w).1 = bPair (F u₀).1 (F u₁).1 := by
            rw [← hLF, hL]
            exact congrArg₂ (fun x y : ↥TSet ↦ bPair x.1 y.1) hu₀F.symm hu₁F.symm
          have hw_eq := (hF.bPair_iff hu₀_top hu₁_top hw_top).mpr hFu
          exact Subtype.ext (heq.trans (hsu₀ ▸ htu₁ ▸ hw_eq.symm))
        · subst hvw
          have hch := bPair_mem_wSet_elim hw heq
          have hs_w : s ∈ wSet (k + N - clRank Y s) X := wSet_mono_left hs_sub X hch.1
          have ht_w : t ∈ wSet (k + N - clRank Y t) X := wSet_mono_left ht_sub X hch.2
          have hLs : clLift k X F s = F s := (ih s hs_le hs_mem s hs_w).mpr rfl
          have hLt : clLift k X F t = F t := (ih t ht_le ht_mem t ht_w).mpr rfl
          have hs_top : s ∈ wSet (k + N) X := wSet_mono_left (Nat.sub_le _ _) X hs_w
          have ht_top : t ∈ wSet (k + N) X := wSet_mono_left (Nat.sub_le _ _) X ht_w
          have hFw : (F v).1 = bPair (F s).1 (F t).1 :=
            (hF.bPair_iff hs_top ht_top hw_top).mp heq
          apply Subtype.ext
          rw [hL, hFw, hLs, hLt]
  exact fun {v} hv {w} hw ↦ hstrong (clRank Y v) v le_rfl hv w hw

@[simp]
theorem tChi_aMap (n : ℕ) (v : ↥TSet) :
    tChi ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ = tChi v := by
  cases n with
  | zero => exact congrArg tChi (Subtype.ext (aMap_zero v.1))
  | succ n =>
    cases n with
    | zero => exact congrArg tChi (Subtype.ext (aMap_one v.1))
    | succ k =>
      have heq : (⟨aMap (k + 2) v.1, aMap_mem_TSet (k + 2) v.2⟩ : ↥TSet) =
          ⟨bPair (aMap (k + 1) v.1) v.1,
            bPair_mem_TSet (aMap_mem_TSet (k + 1) v.2) v.2⟩ :=
        Subtype.ext (aMap_add_two k v.1)
      rw [heq]
      exact tChi_bPair ⟨aMap (k + 1) v.1, aMap_mem_TSet (k + 1) v.2⟩ v

private theorem clLift_eq_F_of_mem_wSet_succ {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {u : ↥TSet} (hu_cl : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hu_w : u ∈ wSet (k + 1) X) : clLift k X F u = F u := by
  have hu_top : u ∈ clSet N (wSet k X ∪ dZeroSet) := clSet_mono_left (by omega) _ hu_cl
  have hrk : clRank (wSet k X ∪ dZeroSet) u ≤ N - 1 := clRank_le_of_mem_clSet hu_cl
  have hsub : k + 1 ≤ k + N - clRank (wSet k X ∪ dZeroSet) u := by omega
  exact (clLift_eq_F_iff hgood hF hreflect hu_top (wSet_mono_left hsub X hu_w)).mpr rfl

private theorem clLift_eq_F_pair_of_mem_wSet {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {u w : ↥TSet} (hu : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hwX : w ∈ wSet k X) (hu_w1 : u ∈ wSet (k + 1) X) :
    clLift k X F w = F w ∧ clLift k X F u = F u ∧
      w ∈ wSet (k + N) X ∧ u ∈ wSet (k + N) X :=
  ⟨clLift_of_mem_wSet k X F
      (fun z hz hdz ↦ hgood.fixes_dZero (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hwX,
    clLift_eq_F_of_mem_wSet_succ hN hgood hF hreflect hu hu_w1,
    wSet_mono_left (Nat.le_add_right k N) X hwX,
    wSet_mono_left (by omega) X hu_w1⟩

private theorem clLift_lt_succ_rMap {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {u w : ↥TSet} (hu : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hw : w ∈ clSet N (wSet k X ∪ dZeroSet)) (m : ℤ) (heq : w.1 = rMap m u.1) :
    (clLift k X F w).1 = rMap m (clLift k X F u).1 := by
  let Y := wSet k X ∪ dZeroSet
  by_cases hwD : IsDZero w
  · rw [isDZero_def] at hwD
    rcases hwD with ⟨r, hr0⟩
    exact absurd (hr0.symm.trans heq) (dConst_ne_rMap 0 r m u.1)
  · by_cases hwX : w ∈ wSet k X
    · obtain ⟨hwL, huL, hw_top, hu_top⟩ :=
        clLift_eq_F_pair_of_mem_wSet hN hgood hF hreflect hu hwX (rMap_mem_wSet_elim hwX m heq)
      rw [hwL, huL]
      exact (hF.rMap_iff m hu_top hw_top).mp heq
    · have hwY : w ∉ Y := fun hmem ↦ hmem.elim hwX hwD
      have hpos : 0 < clRank Y w := Nat.pos_of_ne_zero fun h0 ↦
        hwY ((clRank_eq_zero_iff hw).mp h0)
      have hupred := mem_clSet_pred_of_rMap hw hpos heq
      have hlt : clRank Y u < clRank Y w :=
        lt_of_le_of_lt (clRank_le_of_mem_clSet hupred) (Nat.sub_lt hpos Nat.one_pos)
      exact congrArg Subtype.val (clLift_rMap_lt k X F hwY m hlt heq)

private theorem clLift_lt_succ_bPair_diag {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {u w : ↥TSet} (hu : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hw : w ∈ clSet N (wSet k X ∪ dZeroSet)) (heq : w.1 = bPair u.1 u.1) :
    (clLift k X F w).1 = bPair (clLift k X F u).1 (clLift k X F u).1 := by
  let Y := wSet k X ∪ dZeroSet
  by_cases hwD : IsDZero w
  · rw [isDZero_def] at hwD
    rcases hwD with ⟨r, hr0⟩
    exact absurd (hr0.symm.trans heq) (dConst_ne_bPair 0 r u.1 u.1)
  · by_cases hwX : w ∈ wSet k X
    · obtain ⟨hwL, huL, hw_top, hu_top⟩ :=
        clLift_eq_F_pair_of_mem_wSet hN hgood hF hreflect hu hwX (bPair_mem_wSet_elim hwX heq).1
      rw [hwL, huL]
      exact (hF.bPair_iff hu_top hu_top hw_top).mp heq
    · have hwY : w ∉ Y := fun hmem ↦ hmem.elim hwX hwD
      have hpos : 0 < clRank Y w := Nat.pos_of_ne_zero fun h0 ↦
        hwY ((clRank_eq_zero_iff hw).mp h0)
      rcases clStepShape_of_pos hw hpos with
        ⟨m, s, _, _, hr⟩ | ⟨n, hn3, s, _, _, ha⟩ | ⟨s, t, _, _, hs, ht, hnotr, hnota, hb⟩
      · have hpair := hr.symm.trans heq
        rw [rMap_eq_bPair, bPair_inj] at hpair
        have hself : u.1 = rMap (m - 1) u.1 := hpair.1.symm.trans (congrArg (rMap (m - 1)) hpair.2)
        rw [rMap_eq_bPair] at hself
        exact absurd hself.symm (bPair_ne_right _ u.1)
      · have hpair := ha.symm.trans heq
        rw [aMap_eq_bPair (by omega), bPair_inj] at hpair
        have hself : u.1 = aMap (n - 1) u.1 := hpair.1.symm.trans (congrArg (aMap (n - 1)) hpair.2)
        rw [aMap_eq_bPair (by omega)] at hself
        exact absurd hself.symm (bPair_ne_right _ u.1)
      · have hpair := hb.symm.trans heq
        rw [bPair_inj] at hpair
        have hs_eq : s = u := Subtype.ext hpair.1
        have ht_eq : t = u := Subtype.ext hpair.2
        subst hs_eq; subst ht_eq
        exact congrArg Subtype.val (clLift_bPair_lt k X F hwY hnotr hnota hs ht heq)

private theorem clLift_lt_succ_aMap {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {n : ℕ} (hn : 2 ≤ n) {u w : ↥TSet} (hu : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hw : w ∈ clSet N (wSet k X ∪ dZeroSet)) (heq : w.1 = aMap n u.1) :
    (clLift k X F w).1 = aMap n (clLift k X F u).1 := by
  obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
  · rw [aMap_two] at heq ⊢
    exact clLift_lt_succ_bPair_diag hN hgood hF hreflect hu hw heq
  · let Y := wSet k X ∪ dZeroSet
    by_cases hwD : IsDZero w
    · rw [isDZero_def] at hwD
      rcases hwD with ⟨r, hr0⟩
      exact absurd (hr0.symm.trans heq) (dConst_ne_aMap 0 r (by omega) u.1)
    · by_cases hwX : w ∈ wSet k X
      · obtain ⟨hwL, huL, hw_top, hu_top⟩ :=
          clLift_eq_F_pair_of_mem_wSet hN hgood hF hreflect hu hwX (aMap_mem_wSet_elim hwX hn heq)
        rw [hwL, huL]
        exact (hF.aMap_iff hn hu_top hw_top).mp heq
      · have hwY : w ∉ Y := fun hmem ↦ hmem.elim hwX hwD
        have hpos : 0 < clRank Y w := Nat.pos_of_ne_zero fun h0 ↦
          hwY ((clRank_eq_zero_iff hw).mp h0)
        have hupred := mem_clSet_pred_of_aMap hw hpos hn heq
        have hlt : clRank Y u < clRank Y w :=
          lt_of_le_of_lt (clRank_le_of_mem_clSet hupred) (Nat.sub_lt hpos Nat.one_pos)
        exact congrArg Subtype.val (clLift_aMap_lt k X F hwY hn3 hlt heq)

private theorem clLift_lt_succ_bPair {k N : ℕ} (hN : 1 ≤ N)
    {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {u v w : ↥TSet} (hu : u ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hv : v ∈ clSet (N - 1) (wSet k X ∪ dZeroSet))
    (hw : w ∈ clSet N (wSet k X ∪ dZeroSet)) (heq : w.1 = bPair u.1 v.1) :
    (clLift k X F w).1 = bPair (clLift k X F u).1 (clLift k X F v).1 := by
  let Y := wSet k X ∪ dZeroSet
  by_cases hwD : IsDZero w
  · rw [isDZero_def] at hwD
    rcases hwD with ⟨r, hr0⟩
    exact absurd (hr0.symm.trans heq) (dConst_ne_bPair 0 r u.1 v.1)
  · by_cases hwX : w ∈ wSet k X
    · have hch := bPair_mem_wSet_elim hwX heq
      obtain ⟨hwL, huL, hw_top, hu_top⟩ :=
        clLift_eq_F_pair_of_mem_wSet hN hgood hF hreflect hu hwX hch.1
      obtain ⟨_, hvL, _, hv_top⟩ :=
        clLift_eq_F_pair_of_mem_wSet hN hgood hF hreflect hv hwX hch.2
      rw [hwL, huL, hvL]
      exact (hF.bPair_iff hu_top hv_top hw_top).mp heq
    · have hwY : w ∉ Y := fun hmem ↦ hmem.elim hwX hwD
      have hpos : 0 < clRank Y w := Nat.pos_of_ne_zero fun h0 ↦
        hwY ((clRank_eq_zero_iff hw).mp h0)
      rcases clStepShape_of_pos hw hpos with
        ⟨m, s, _, hs, hr⟩ | ⟨n, hn3, s, _, hs, ha⟩ |
        ⟨s, t, _, _, hs, ht, hnotr, hnota, hb⟩
      · have hwL := clLift_rMap_lt k X F hwY m hs hr
        have hpair := hr.symm.trans heq
        rw [rMap_eq_bPair, bPair_inj] at hpair
        have hs_v : s = v := Subtype.ext hpair.2
        subst hs_v
        have hspred : s ∈ clSet (N - 1) Y :=
          clSet_mono_left (Nat.sub_le_sub_right (clRank_le_of_mem_clSet hw) 1) Y
            (mem_clSet_pred_of_rMap hw hpos hr)
        have hu_top : u ∈ clSet N Y := clSet_mono_left (Nat.sub_le N 1) Y hu
        have huL := clLift_lt_succ_rMap hN hgood hF hreflect hspred hu_top (m - 1) hpair.1.symm
        have hwval : (clLift k X F w).1 = rMap m (clLift k X F s).1 := congrArg Subtype.val hwL
        rw [hwval, rMap_eq_bPair, huL]
      · have hwL := clLift_aMap_lt k X F hwY hn3 hs ha
        have hpair := ha.symm.trans heq
        rw [aMap_eq_bPair (by omega), bPair_inj] at hpair
        have hs_v : s = v := Subtype.ext hpair.2
        subst hs_v
        have hspred : s ∈ clSet (N - 1) Y :=
          clSet_mono_left (Nat.sub_le_sub_right (clRank_le_of_mem_clSet hw) 1) Y
            (mem_clSet_pred_of_aMap hw hpos (by omega) ha)
        have hu_top : u ∈ clSet N Y := clSet_mono_left (Nat.sub_le N 1) Y hu
        have huL := clLift_lt_succ_aMap hN hgood hF hreflect (by omega) hspred hu_top hpair.1.symm
        have hwval : (clLift k X F w).1 = aMap n (clLift k X F s).1 := congrArg Subtype.val hwL
        rw [hwval, aMap_eq_bPair (by omega), huL]
      · have hpair := hb.symm.trans heq
        rw [bPair_inj] at hpair
        have hs_eq : s = u := Subtype.ext hpair.1
        have ht_eq : t = v := Subtype.ext hpair.2
        subst hs_eq; subst ht_eq
        exact congrArg Subtype.val (clLift_bPair_lt k X F hwY hnotr hnota hs ht heq)

private theorem not_isDZero_clLift_of_pos {k N : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    {w : ↥TSet} (hw : w ∈ clSet N (wSet k X ∪ dZeroSet))
    (hpos : 0 < clRank (wSet k X ∪ dZeroSet) w) :
    ¬ IsDZero (clLift k X F w) := by
  let Y := wSet k X ∪ dZeroSet
  have hwY : w ∉ Y := fun hmem ↦ (Nat.ne_of_gt hpos) ((clRank_eq_zero_iff hw).mpr hmem)
  rw [isDZero_def]
  rintro ⟨r, hr0⟩
  rcases clStepShape_of_pos hw hpos with
    ⟨m, s, _, hs, hr⟩ | ⟨n, hn3, s, _, hs, ha⟩ | ⟨s, t, _, _, hs, ht, hnotr, hnota, hb⟩
  · have hL := congrArg Subtype.val (clLift_rMap_lt k X F hwY m hs hr)
    exact dConst_ne_rMap 0 r m _ (hr0.symm.trans hL)
  · have hL := congrArg Subtype.val (clLift_aMap_lt k X F hwY hn3 hs ha)
    exact dConst_ne_aMap 0 r (by omega) _ (hr0.symm.trans hL)
  · have hL := congrArg Subtype.val (clLift_bPair_lt k X F hwY hnotr hnota hs ht hb)
    exact dConst_ne_bPair 0 r _ _ (hr0.symm.trans hL)

private theorem clLift_isGoodOn {k N : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) :
    IsGoodOn (clSet N (wSet k X ∪ dZeroSet)) (clLift k X F) := by
  let Y := wSet k X ∪ dZeroSet
  have hstrong : ∀ r : ℕ, ∀ w : ↥TSet, clRank Y w ≤ r → w ∈ clSet N Y →
      (clLift k X F w ≠ w → ¬ IsDZero w ∧ ¬ IsDZero (clLift k X F w)) ∧
      tChi (clLift k X F w) = tChi w := by
    intro r
    induction r with
    | zero =>
      intro w hrw hw
      have hwY : w ∈ Y := (clRank_eq_zero_iff hw).mp (Nat.eq_zero_of_le_zero hrw)
      rcases hwY with hwX | hwD
      · have hL : clLift k X F w = F w :=
          clLift_of_mem_wSet k X F
            (fun z hz hdz ↦ hgood.fixes_dZero (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hwX
        have hw_top : w ∈ wSet (k + N) X := wSet_mono_left (Nat.le_add_right k N) X hwX
        rw [hL]
        exact ⟨fun hne ↦ hgood.not_isDZero_of_ne hw_top hne, hgood.tChi_eq hw_top⟩
      · rw [mem_dZeroSet_iff] at hwD
        rw [clLift_of_isDZero k X F hwD]
        exact ⟨fun hne ↦ absurd rfl hne, rfl⟩
    | succ r ih =>
      intro w hrw hw
      by_cases h0 : clRank Y w = 0
      · exact ih w (by omega) hw
      have hpos : 0 < clRank Y w := Nat.pos_of_ne_zero h0
      have hwY : w ∉ Y := fun hmem ↦ h0 ((clRank_eq_zero_iff hw).mpr hmem)
      refine ⟨fun _ ↦ ⟨fun hD ↦ hwY (Or.inr hD), not_isDZero_clLift_of_pos hw hpos⟩, ?_⟩
      rcases clStepShape_of_pos hw hpos with
        ⟨m, s, hs_mem, hs, hr⟩ | ⟨n, hn3, s, hs_mem, hs, ha⟩ |
        ⟨s, t, hs_mem, ht_mem, hs, ht, hnotr, hnota, hb⟩
      · have hLs := (ih s (by omega) hs_mem).2
        have hLw := clLift_rMap_lt k X F hwY m hs hr
        have hw_eq : w = ⟨rMap m s.1, rMap_mem_TSet m s.2⟩ := Subtype.ext hr
        rw [hLw, hw_eq, tChi_rMap, tChi_rMap, hLs]
      · have hLs := (ih s (by omega) hs_mem).2
        have hLw := clLift_aMap_lt k X F hwY hn3 hs ha
        have hw_eq : w = ⟨aMap n s.1, aMap_mem_TSet n s.2⟩ := Subtype.ext ha
        rw [hLw, hw_eq, tChi_aMap, tChi_aMap, hLs]
      · have hLt := (ih t (by omega) ht_mem).2
        have hLw := clLift_bPair_lt k X F hwY hnotr hnota hs ht hb
        have hw_eq : w = ⟨bPair s.1 t.1, bPair_mem_TSet s.2 t.2⟩ := Subtype.ext hb
        rw [hLw, hw_eq, tChi_bPair, tChi_bPair, hLt]
  rw [isGoodOn_iff]
  refine ⟨fun w hw hne ↦ (hstrong (clRank Y w) w le_rfl hw).1 hne,
    fun w hw ↦ (hstrong (clRank Y w) w le_rfl hw).2⟩

private theorem clLift_inj_of_rank_zero {k N : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    {w v : ↥TSet} (hw : w ∈ clSet N (wSet k X ∪ dZeroSet)) (hv : v ∈ clSet N (wSet k X ∪ dZeroSet))
    (hw0 : clRank (wSet k X ∪ dZeroSet) w = 0) (heq : clLift k X F w = clLift k X F v) :
    w = v := by
  let Y := wSet k X ∪ dZeroSet
  have hwY : w ∈ Y := (clRank_eq_zero_iff hw).mp hw0
  rcases hwY with hwX | hwD
  · have hLw : clLift k X F w = F w :=
      clLift_of_mem_wSet k X F
        (fun z hz hdz ↦ hgood.fixes_dZero (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hwX
    have hrkv : clRank Y v ≤ N := clRank_le_of_mem_clSet hv
    have hw_sub : w ∈ wSet (k + N - clRank Y v) X := wSet_mono_left (by omega) X hwX
    exact ((clLift_eq_F_iff hgood hF hreflect hv hw_sub).mp (heq.symm.trans hLw)).symm
  · rw [mem_dZeroSet_iff] at hwD
    rw [clLift_of_isDZero k X F hwD] at heq
    by_cases hv0 : clRank Y v = 0
    · rcases (clRank_eq_zero_iff hv).mp hv0 with hvX | hvD
      · have hLv : clLift k X F v = F v :=
          clLift_of_mem_wSet k X F
            (fun z hz hdz ↦ hgood.fixes_dZero (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hvX
        rw [hLv] at heq
        have hv_top : v ∈ wSet (k + N) X := wSet_mono_left (Nat.le_add_right k N) X hvX
        have hdFv : IsDZero (F v) := by rwa [← heq]
        exact heq.trans (hgood.eq_of_isDZero_image hv_top hdFv)
      · rw [mem_dZeroSet_iff] at hvD
        rwa [clLift_of_isDZero k X F hvD] at heq
    · exact absurd (heq ▸ hwD) (not_isDZero_clLift_of_pos hv (Nat.pos_of_ne_zero hv0))

private theorem clLift_injOn {k N : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X) :
    Set.InjOn (clLift k X F) (clSet N (wSet k X ∪ dZeroSet)) := by
  let Y := wSet k X ∪ dZeroSet
  have hstrong : ∀ S : ℕ, ∀ w ∈ clSet N Y, ∀ v ∈ clSet N Y,
      clRank Y w + clRank Y v ≤ S → clLift k X F w = clLift k X F v → w = v := by
    intro S
    induction S with
    | zero =>
      intro w hw v hv hsum heq
      have hw0 : clRank Y w = 0 := by omega
      exact clLift_inj_of_rank_zero hgood hF hreflect hw hv hw0 heq
    | succ S ih =>
      intro w hw v hv hsum heq
      by_cases hw0 : clRank Y w = 0
      · exact clLift_inj_of_rank_zero hgood hF hreflect hw hv hw0 heq
      by_cases hv0 : clRank Y v = 0
      · exact (clLift_inj_of_rank_zero hgood hF hreflect hv hw hv0 heq.symm).symm
      have hwpos : 0 < clRank Y w := Nat.pos_of_ne_zero hw0
      have hvpos : 0 < clRank Y v := Nat.pos_of_ne_zero hv0
      have hwY : w ∉ Y := fun hmem ↦ hw0 ((clRank_eq_zero_iff hw).mpr hmem)
      have hvY : v ∉ Y := fun hmem ↦ hv0 ((clRank_eq_zero_iff hv).mpr hmem)
      have hN1 : 1 ≤ N := lt_of_lt_of_le hwpos (clRank_le_of_mem_clSet hw)
      have hrm_bp : ∀ {a b : ↥TSet} {m : ℤ} {g s t : ↥TSet},
          a ∈ clSet N Y → b ∈ clSet N Y → clRank Y a + clRank Y b ≤ S + 1 →
          0 < clRank Y a → a ∉ Y → b ∉ Y →
          g ∈ clSet N Y → s ∈ clSet N Y → t ∈ clSet N Y →
          clRank Y g < clRank Y a → clRank Y s < clRank Y b → clRank Y t < clRank Y b →
          (¬ ∃ (m₀ : ℤ) (s₀ : ↥TSet), clRank Y s₀ < clRank Y b ∧ b.1 = rMap m₀ s₀.1) →
          (¬ ∃ (n₀ : ℕ) (s₀ : ↥TSet), 3 ≤ n₀ ∧ clRank Y s₀ < clRank Y b ∧ b.1 = aMap n₀ s₀.1) →
          a.1 = rMap m g.1 → b.1 = bPair s.1 t.1 → clLift k X F a = clLift k X F b → a = b := by
        intro a b m g s t ha hb hab hapos haY hbY hg hs_m ht_m hga hsb htb hnr hna hra hbb hL
        have hLa := clLift_rMap_lt k X F haY m hga hra
        have hLb := clLift_bPair_lt k X F hbY hnr hna hsb htb hbb
        have hpair : rMap m (clLift k X F g).1 = bPair (clLift k X F s).1 (clLift k X F t).1 := by
          have := congrArg Subtype.val hL; rwa [hLa, hLb] at this
        rw [rMap_eq_bPair, bPair_inj] at hpair
        have hg_eq_t : g = t := ih g hg t ht_m (by omega) (Subtype.ext hpair.2)
        have hgpred : g ∈ clSet (clRank Y a - 1) Y := mem_clSet_pred_of_rMap ha hapos hra
        have hgN1 : g ∈ clSet (N - 1) Y :=
          clSet_mono_left (Nat.sub_le_sub_right (clRank_le_of_mem_clSet ha) 1) Y hgpred
        let g' : ↥TSet := ⟨rMap (m - 1) g.1, rMap_mem_TSet (m - 1) g.2⟩
        have hg'_mem_rk : g' ∈ clSet (clRank Y a) Y := by
          have := rMap_mem_clSet (m - 1) hgpred
          rwa [Nat.sub_add_cancel hapos] at this
        have hg'_mem : g' ∈ clSet N Y := clSet_mono_left (clRank_le_of_mem_clSet ha) Y hg'_mem_rk
        have hg'_rk : clRank Y g' ≤ clRank Y a := clRank_le_of_mem_clSet hg'_mem_rk
        have hLg' : (clLift k X F g').1 = rMap (m - 1) (clLift k X F g).1 :=
          clLift_lt_succ_rMap hN1 hgood hF hreflect hgN1 hg'_mem (m - 1) rfl
        have hg'_eq_s : g' = s := ih g' hg'_mem s hs_m (by omega) (Subtype.ext (hLg'.trans hpair.1))
        apply Subtype.ext
        rw [hra, rMap_eq_bPair, hbb, ← hg_eq_t, ← hg'_eq_s]
      have ham_bp : ∀ {a b : ↥TSet} {n : ℕ} {g s t : ↥TSet},
          a ∈ clSet N Y → b ∈ clSet N Y → clRank Y a + clRank Y b ≤ S + 1 →
          0 < clRank Y a → a ∉ Y → b ∉ Y → 3 ≤ n →
          g ∈ clSet N Y → s ∈ clSet N Y → t ∈ clSet N Y →
          clRank Y g < clRank Y a → clRank Y s < clRank Y b → clRank Y t < clRank Y b →
          (¬ ∃ (m₀ : ℤ) (s₀ : ↥TSet), clRank Y s₀ < clRank Y b ∧ b.1 = rMap m₀ s₀.1) →
          (¬ ∃ (n₀ : ℕ) (s₀ : ↥TSet), 3 ≤ n₀ ∧ clRank Y s₀ < clRank Y b ∧ b.1 = aMap n₀ s₀.1) →
          a.1 = aMap n g.1 → b.1 = bPair s.1 t.1 → clLift k X F a = clLift k X F b → a = b := by
        intro a b n g s t ha hb hab hapos haY hbY hn3 hg hs_m ht_m hga hsb htb hnr hna haa hbb hL
        have hLa := clLift_aMap_lt k X F haY hn3 hga haa
        have hLb := clLift_bPair_lt k X F hbY hnr hna hsb htb hbb
        have hpair : aMap n (clLift k X F g).1 = bPair (clLift k X F s).1 (clLift k X F t).1 := by
          have := congrArg Subtype.val hL; rwa [hLa, hLb] at this
        rw [aMap_eq_bPair (by omega), bPair_inj] at hpair
        have hg_eq_t : g = t := ih g hg t ht_m (by omega) (Subtype.ext hpair.2)
        have hgpred : g ∈ clSet (clRank Y a - 1) Y := mem_clSet_pred_of_aMap ha hapos (by omega) haa
        have hgN1 : g ∈ clSet (N - 1) Y :=
          clSet_mono_left (Nat.sub_le_sub_right (clRank_le_of_mem_clSet ha) 1) Y hgpred
        let g' : ↥TSet := ⟨aMap (n - 1) g.1, aMap_mem_TSet (n - 1) g.2⟩
        have hg'_mem_rk : g' ∈ clSet (clRank Y a) Y := by
          have := aMap_mem_clSet (by omega : 2 ≤ n - 1) hgpred
          rwa [Nat.sub_add_cancel hapos] at this
        have hg'_mem : g' ∈ clSet N Y := clSet_mono_left (clRank_le_of_mem_clSet ha) Y hg'_mem_rk
        have hg'_rk : clRank Y g' ≤ clRank Y a := clRank_le_of_mem_clSet hg'_mem_rk
        have hLg' : (clLift k X F g').1 = aMap (n - 1) (clLift k X F g).1 :=
          clLift_lt_succ_aMap hN1 hgood hF hreflect (by omega) hgN1 hg'_mem rfl
        have hg'_eq_s : g' = s := ih g' hg'_mem s hs_m (by omega) (Subtype.ext (hLg'.trans hpair.1))
        apply Subtype.ext
        rw [haa, aMap_eq_bPair (by omega), hbb, ← hg_eq_t, ← hg'_eq_s]
      rcases clStepShape_of_pos hw hwpos with
        ⟨m₁, s₁, hs₁m, hs₁, hr₁⟩ | ⟨n₁, hn₁, s₁, hs₁m, hs₁, ha₁⟩ |
        ⟨s₁, t₁, hs₁m, ht₁m, hs₁, ht₁, hnr₁, hna₁, hb₁⟩ <;>
      rcases clStepShape_of_pos hv hvpos with
        ⟨m₂, s₂, hs₂m, hs₂, hr₂⟩ | ⟨n₂, hn₂, s₂, hs₂m, hs₂, ha₂⟩ |
        ⟨s₂, t₂, hs₂m, ht₂m, hs₂, ht₂, hnr₂, hna₂, hb₂⟩
      · have hL := congrArg Subtype.val heq
        rw [clLift_rMap_lt k X F hwY m₁ hs₁ hr₁, clLift_rMap_lt k X F hvY m₂ hs₂ hr₂] at hL
        by_cases hm : m₁ = m₂
        · subst hm
          rw [rMap_inj] at hL
          have hs_eq := ih s₁ hs₁m s₂ hs₂m (by omega) (Subtype.ext hL)
          exact Subtype.ext (by rw [hr₁, hr₂, hs_eq])
        · exact absurd hL (rMap_ne_rMap hm _ _)
      · have hL := congrArg Subtype.val heq
        rw [clLift_rMap_lt k X F hwY m₁ hs₁ hr₁, clLift_aMap_lt k X F hvY hn₂ hs₂ ha₂] at hL
        exact absurd hL (rMap_ne_aMap m₁ (by omega) _ _)
      · exact hrm_bp hw hv hsum hwpos hwY hvY hs₁m hs₂m ht₂m hs₁ hs₂ ht₂ hnr₂ hna₂ hr₁ hb₂ heq
      · have hL := congrArg Subtype.val heq
        rw [clLift_aMap_lt k X F hwY hn₁ hs₁ ha₁, clLift_rMap_lt k X F hvY m₂ hs₂ hr₂] at hL
        exact absurd hL (aMap_ne_rMap (by omega) m₂ _ _)
      · have hL := congrArg Subtype.val heq
        rw [clLift_aMap_lt k X F hwY hn₁ hs₁ ha₁, clLift_aMap_lt k X F hvY hn₂ hs₂ ha₂] at hL
        by_cases hn : n₁ = n₂
        · subst hn
          rw [aMap_inj (by omega)] at hL
          have hs_eq := ih s₁ hs₁m s₂ hs₂m (by omega) (Subtype.ext hL)
          exact Subtype.ext (by rw [ha₁, ha₂, hs_eq])
        · exact absurd hL (aMap_ne_aMap (by omega) (by omega) hn _ _)
      · exact ham_bp hw hv hsum hwpos hwY hvY hn₁ hs₁m hs₂m ht₂m hs₁ hs₂ ht₂ hnr₂ hna₂ ha₁ hb₂ heq
      · exact (hrm_bp hv hw (by omega) hvpos hvY hwY hs₂m hs₁m ht₁m hs₂ hs₁ ht₁
          hnr₁ hna₁ hr₂ hb₁ heq.symm).symm
      · exact (ham_bp hv hw (by omega) hvpos hvY hwY hn₂ hs₂m hs₁m ht₁m hs₂ hs₁ ht₁
          hnr₁ hna₁ ha₂ hb₁ heq.symm).symm
      · have hL := congrArg Subtype.val heq
        rw [clLift_bPair_lt k X F hwY hnr₁ hna₁ hs₁ ht₁ hb₁,
          clLift_bPair_lt k X F hvY hnr₂ hna₂ hs₂ ht₂ hb₂, bPair_inj] at hL
        have hs_eq := ih s₁ hs₁m s₂ hs₂m (by omega) (Subtype.ext hL.1)
        have ht_eq := ih t₁ ht₁m t₂ ht₂m (by omega) (Subtype.ext hL.2)
        exact Subtype.ext (by rw [hb₁, hb₂, hs_eq, ht_eq])
  exact fun w hw v hv heq ↦ hstrong (clRank Y w + clRank Y v) w hw v hv le_rfl heq

/-! ### Closure Extension Lemma and `IsLTIsoOn` child reflection -/

/-- Closure Extension Lemma (Lemma 13, `cantor_robinson.tex`, lines 2121–2520) under backward
`bPair`-child reflection (automatically satisfied by every
$L_{\mathbb{T}}$-isomorphism $\mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ with $F[X] = Y$).
When $N \ge 1$, the constructed extension $L$ is a `Good`, injective map on
$\mathsf{Cl}_N(\mathcal{W}_k(X, \mathsf{d}^0_0))$ that agrees with $F$ on $\mathcal{W}_k(X)$,
fixes $\{\mathsf{d}^m_0 \mid m \in \mathbb{Z}\}$, is an $L_{\mathbb{T}}^-$-homomorphism on
$\mathsf{Cl}_{N-1}(\mathcal{W}_k(X, \mathsf{d}^0_0))$, and preserves every single closure step
from $\mathsf{Cl}_{N-1}$ into $\mathsf{Cl}_N$. -/
theorem nthClosureLemma {k N : ℕ} (hN : 1 ≤ N) {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F) (hF : IsLTMinusEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X) :
    ∃ L : ↥TSet → ↥TSet,
      IsGoodOn (clSet N (wSet k (insert dZeroElem X))) L ∧
      Set.InjOn L (clSet N (wSet k (insert dZeroElem X))) ∧
      IsLTMinusHomOn (clSet (N - 1) (wSet k (insert dZeroElem X))) L ∧
      (∀ u v w : ↥TSet,
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        v ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = bPair u.1 v.1 → (L w).1 = bPair (L u).1 (L v).1) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet,
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = aMap n u.1 → (L w).1 = aMap n (L u).1) ∧
      (∀ (m : ℤ) (u w : ↥TSet),
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = rMap m u.1 → (L w).1 = rMap m (L u).1) ∧
      (∀ w ∈ wSet k X, L w = F w) ∧
      (∀ w : ↥TSet, IsDZero w → L w = w) := by
  refine ⟨clLift k X F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wSet_insert_dZeroElem]
    exact clLift_isGoodOn hgood
  · rw [wSet_insert_dZeroElem]
    exact clLift_injOn hgood hF hreflect
  · rw [wSet_insert_dZeroElem, isLTMinusHomOn_iff]
    refine ⟨fun u v w hu hv hw heq ↦
        clLift_lt_succ_bPair hN hgood hF hreflect hu hv (clSet_mono_left (Nat.sub_le N 1) _ hw) heq,
      fun n hn u w hu hw heq ↦
        clLift_lt_succ_aMap hN hgood hF hreflect hn hu (clSet_mono_left (Nat.sub_le N 1) _ hw) heq,
      fun m u w hu hw heq ↦
        clLift_lt_succ_rMap hN hgood hF hreflect hu (clSet_mono_left (Nat.sub_le N 1) _ hw) m heq⟩
  · rw [wSet_insert_dZeroElem]
    exact fun u v w hu hv hw heq ↦ clLift_lt_succ_bPair hN hgood hF hreflect hu hv hw heq
  · rw [wSet_insert_dZeroElem]
    exact fun n hn u w hu hw heq ↦ clLift_lt_succ_aMap hN hgood hF hreflect hn hu hw heq
  · rw [wSet_insert_dZeroElem]
    exact fun m u w hu hw heq ↦ clLift_lt_succ_rMap hN hgood hF hreflect hu hw m heq
  · exact fun w hw ↦ clLift_of_mem_wSet k X F
      (fun z hz hdz ↦ hgood.fixes_dZero (wSet_mono_left (Nat.le_add_right k N) X hz) hdz) hw
  · exact fun w hw ↦ clLift_of_isDZero k X F hw

/-- An $L_{\mathbb{T}}$-isomorphism $F : \mathcal{W}_K(X) \cong \mathcal{W}_K(Y)$ sending $X$ onto
$Y$ maps every intermediate layer $\mathcal{W}_r(X)$ ($r \le K$) onto $\mathcal{W}_r(Y)$. -/
theorem wSet_image_eq_of_isLTIsoOn {K : ℕ} {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hiso : IsLTIsoOn (wSet K X) (wSet K Y) F) (hXY : F '' X = Y) :
    ∀ r ≤ K, F '' wSet r X = wSet r Y := by
  have hF : IsLTEmbeddingOn (wSet K X) F := hiso.isLTEmbeddingOn
  have hFsuccZ : ∀ (s : ℤ) {w : ↥TSet}, w ∈ wSet K X → F (tSuccZ s w) = tSuccZ s (F w) :=
    fun s {_} hw ↦ (IsLTHomOn.tSuccZ_of_closed (wSet_closed_tSucc K X) (wSet_closed_tPred K X)
      (fun z hz ↦ hF.tSucc_eq hz) s hw).2
  intro r
  induction r with
  | zero =>
    intro _
    ext z
    simp only [Set.mem_image, mem_wSet_iff, vSet_zero]
    constructor
    · rintro ⟨w, ⟨s, x, hx, rfl⟩, rfl⟩
      have hxK : x ∈ wSet K X := subset_wSet K X hx
      refine ⟨s, F x, hXY ▸ ⟨x, hx, rfl⟩, hFsuccZ s hxK⟩
    · rintro ⟨s, y, hy, rfl⟩
      have hy' : y ∈ F '' X := hXY.symm ▸ hy
      rcases hy' with ⟨x, hx, rfl⟩
      have hxK : x ∈ wSet K X := subset_wSet K X hx
      exact ⟨tSuccZ s x, ⟨s, x, hx, rfl⟩, hFsuccZ s hxK⟩
  | succ r ih =>
    intro hrK
    have ihr : F '' wSet r X = wSet r Y := ih (Nat.le_of_succ_le hrK)
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases mem_wSet_iff.mp hu with ⟨s, v, hv, rfl⟩
      have hvK : v ∈ wSet K X := wSet_mono_left hrK X (vSet_subset_wSet (r + 1) X hv)
      rw [hFsuccZ s hvK]
      apply tSuccZ_mem_wSet s
      classical
      rcases mem_vSet_succ_iff.mp hv with hv_prev | ⟨w, hw, hvw⟩
      · have hFw : F v ∈ wSet r Y := ihr ▸ ⟨v, vSet_subset_wSet r X hv_prev, rfl⟩
        exact wSet_mono_left (Nat.le_succ r) Y hFw
      · rw [mem_tChildren_iff] at hvw
        rcases hvw with ⟨v', hw_eq | hw_eq⟩
        · have hw_w : w ∈ wSet r X := vSet_subset_wSet r X hw
          have hwK : w ∈ wSet K X := wSet_mono_left (Nat.le_of_succ_le hrK) X hw_w
          have hch := bPair_mem_wSet_elim hw_w hw_eq
          have hv'K : v' ∈ wSet K X := wSet_mono_left hrK X hch.2
          have hFw_eq : (F w).1 = bPair (F v).1 (F v').1 :=
            (hF.isLTMinusEmbeddingOn.bPair_iff hvK hv'K hwK).mp hw_eq
          exact (bPair_mem_wSet_elim (ihr ▸ ⟨w, hw_w, rfl⟩) hFw_eq).1
        · have hw_w : w ∈ wSet r X := vSet_subset_wSet r X hw
          have hwK : w ∈ wSet K X := wSet_mono_left (Nat.le_of_succ_le hrK) X hw_w
          have hch := bPair_mem_wSet_elim hw_w hw_eq
          have hv'K : v' ∈ wSet K X := wSet_mono_left hrK X hch.1
          have hFw_eq : (F w).1 = bPair (F v').1 (F v).1 :=
            (hF.isLTMinusEmbeddingOn.bPair_iff hv'K hvK hwK).mp hw_eq
          exact (bPair_mem_wSet_elim (ihr ▸ ⟨w, hw_w, rfl⟩) hFw_eq).2
    · intro hz
      rcases mem_wSet_iff.mp hz with ⟨s, y, hy, rfl⟩
      classical
      rcases mem_vSet_succ_iff.mp hy with hy_prev | ⟨u, hu, hyu⟩
      · have hyw : y ∈ wSet r Y := vSet_subset_wSet r Y hy_prev
        have : y ∈ F '' wSet r X := ihr.symm ▸ hyw
        rcases this with ⟨x, hx, rfl⟩
        have hxK : x ∈ wSet K X := wSet_mono_left (Nat.le_of_succ_le hrK) X hx
        exact ⟨tSuccZ s x, tSuccZ_mem_wSet s (wSet_mono_left (Nat.le_succ r) X hx), hFsuccZ s hxK⟩
      · rw [mem_tChildren_iff] at hyu
        rcases hyu with ⟨y', hu_eq | hu_eq⟩
        · have hu_w : u ∈ wSet r Y := vSet_subset_wSet r Y hu
          rcases ihr.symm ▸ hu_w with ⟨w, hw, rfl⟩
          have hych := bPair_mem_wSet_elim hu_w hu_eq
          rcases hiso.image_eq.symm ▸ wSet_mono_left hrK Y hych.1 with ⟨w₀, hw₀K, rfl⟩
          rcases hiso.image_eq.symm ▸ wSet_mono_left hrK Y hych.2 with ⟨w₁, hw₁K, rfl⟩
          have hwK : w ∈ wSet K X := wSet_mono_left (Nat.le_of_succ_le hrK) X hw
          have hw_eq : w.1 = bPair w₀.1 w₁.1 :=
            (hF.isLTMinusEmbeddingOn.bPair_iff hw₀K hw₁K hwK).mpr hu_eq
          exact ⟨tSuccZ s w₀, tSuccZ_mem_wSet s (bPair_mem_wSet_elim hw hw_eq).1, hFsuccZ s hw₀K⟩
        · have hu_w : u ∈ wSet r Y := vSet_subset_wSet r Y hu
          rcases ihr.symm ▸ hu_w with ⟨w, hw, rfl⟩
          have hych := bPair_mem_wSet_elim hu_w hu_eq
          rcases hiso.image_eq.symm ▸ wSet_mono_left hrK Y hych.1 with ⟨w₀, hw₀K, rfl⟩
          rcases hiso.image_eq.symm ▸ wSet_mono_left hrK Y hych.2 with ⟨w₁, hw₁K, rfl⟩
          have hwK : w ∈ wSet K X := wSet_mono_left (Nat.le_of_succ_le hrK) X hw
          have hw_eq : w.1 = bPair w₀.1 w₁.1 :=
            (hF.isLTMinusEmbeddingOn.bPair_iff hw₀K hw₁K hwK).mpr hu_eq
          exact ⟨tSuccZ s w₁, tSuccZ_mem_wSet s (bPair_mem_wSet_elim hw hw_eq).2, hFsuccZ s hw₁K⟩

/-- Every $L_{\mathbb{T}}$-isomorphism $F : \mathcal{W}_K(X) \cong \mathcal{W}_K(Y)$ sending $X$
onto $Y$ satisfies backward `bPair`-child reflection at every level $r < K$. -/
theorem bPair_reflect_of_isLTIsoOn {K : ℕ} {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hiso : IsLTIsoOn (wSet K X) (wSet K Y) F) (hXY : F '' X = Y) :
    ∀ r < K, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X := by
  intro r hr w hw y₀ y₁ hpair
  have hFw : F w ∈ wSet r Y :=
    wSet_image_eq_of_isLTIsoOn hiso hXY r (Nat.le_of_lt hr) ▸ ⟨w, hw, rfl⟩
  have hch := bPair_mem_wSet_elim hFw hpair
  have him := wSet_image_eq_of_isLTIsoOn hiso hXY (r + 1) hr
  exact ⟨him.symm ▸ hch.1, him.symm ▸ hch.2⟩

/-- Specialization of `nthClosureLemma` to a `Good` $L_{\mathbb{T}}$-isomorphism
$F : \mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ with $F[X] = Y$. -/
theorem nthClosure_of_isLTIsoOn {k N : ℕ} (hN : 1 ≤ N) {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hgood : IsGoodOn (wSet (k + N) X) F)
    (hiso : IsLTIsoOn (wSet (k + N) X) (wSet (k + N) Y) F) (hXY : F '' X = Y) :
    ∃ L : ↥TSet → ↥TSet,
      IsGoodOn (clSet N (wSet k (insert dZeroElem X))) L ∧
      Set.InjOn L (clSet N (wSet k (insert dZeroElem X))) ∧
      IsLTMinusHomOn (clSet (N - 1) (wSet k (insert dZeroElem X))) L ∧
      (∀ u v w : ↥TSet,
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        v ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = bPair u.1 v.1 → (L w).1 = bPair (L u).1 (L v).1) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet,
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = aMap n u.1 → (L w).1 = aMap n (L u).1) ∧
      (∀ (m : ℤ) (u w : ↥TSet),
        u ∈ clSet (N - 1) (wSet k (insert dZeroElem X)) →
        w ∈ clSet N (wSet k (insert dZeroElem X)) →
        w.1 = rMap m u.1 → (L w).1 = rMap m (L u).1) ∧
      (∀ w ∈ wSet k X, L w = F w) ∧
      (∀ w : ↥TSet, IsDZero w → L w = w) :=
  nthClosureLemma hN hgood hiso.isLTEmbeddingOn.isLTMinusEmbeddingOn
    (bPair_reflect_of_isLTIsoOn hiso hXY)

/-! ### Counterexample to the unguarded Closure Extension Lemma -/

/-- Counterexample showing that the literal hypothesis of Lemma 13 (`cantor_robinson.tex`,
lines 2121–2128) — requiring only a `Good` $L_{\mathbb{T}}^-$-embedding
(even a `Good` $L_{\mathbb{T}}$-embedding) on $\mathcal{W}_{k+N}(X)$ without surjectivity onto
$\mathcal{W}_{k+N}(F[X])$ or backward child reflection — does not guarantee any injective
$L_{\mathbb{T}}^-$-homomorphism extension to $\mathsf{Cl}_N(\mathcal{W}_k(X, \mathsf{d}^0_0))$
agreeing with $F$ on $\mathcal{W}_k(X)$ and fixing $\{\mathsf{d}^m_0 \mid m \in \mathbb{Z}\}$.

Explicitly, take $X = \{\mathsf{d}^0_1\}$, $k = 0$, $N = 1$, and
$F(\mathsf{d}^m_1) = \langle \mathsf{d}^0_0, \mathsf{d}^m_0 \rangle^{\mathcal{B}}$. -/
theorem closureLemma_unguarded_counterexample :
    ∃ (X : Set ↥TSet) (k N : ℕ) (F : ↥TSet → ↥TSet),
      X.Finite ∧ 1 ≤ N ∧
      IsGoodOn (wSet (k + N) X) F ∧
      IsLTEmbeddingOn (wSet (k + N) X) F ∧
      ¬ ∃ L : ↥TSet → ↥TSet,
        Set.InjOn L (clSet N (wSet k (insert dZeroElem X))) ∧
        IsLTMinusHomOn (clSet N (wSet k (insert dZeroElem X))) L ∧
        (∀ w ∈ wSet k X, L w = F w) ∧
        (∀ w : ↥TSet, IsDZero w → L w = w) := by
  let d10 : ↥TSet := ⟨dConst 1 0, dConst_mem_TSet 1 0⟩
  let F : ↥TSet → ↥TSet := fun w ↦
    ⟨bPair (dConst 0 0) (dConst 0 (tChi w)),
      bPair_mem_TSet (dConst_mem_TSet 0 0) (dConst_mem_TSet 0 (tChi w))⟩
  have hwSet_eq : ∀ r : ℕ, wSet r ({d10} : Set ↥TSet) =
      {w : ↥TSet | ∃ m : ℤ, w.1 = dConst 1 m} := fun r ↦ by
    ext w
    rw [wSet_dConst_singleton r 1 0]
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  have hF_eval : ∀ (m : ℤ), F ⟨dConst 1 m, dConst_mem_TSet 1 m⟩ =
      ⟨bPair (dConst 0 0) (dConst 0 m),
        bPair_mem_TSet (dConst_mem_TSet 0 0) (dConst_mem_TSet 0 m)⟩ := fun m ↦ by
    apply Subtype.ext
    change bPair (dConst 0 0) (dConst 0 (tChi ⟨dConst 1 m, _⟩)) = bPair (dConst 0 0) (dConst 0 m)
    rw [tChi_dConst]
  refine ⟨{d10}, 0, 1, F, Set.finite_singleton d10, le_rfl, ?_, ?_, ?_⟩
  · rw [isGoodOn_iff]
    refine ⟨fun w hw _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hwSet_eq] at hw
      rcases hw with ⟨m, hm⟩
      refine ⟨?_, ?_⟩
      · rw [isDZero_def]; rintro ⟨r, hr⟩
        exact absurd (hr.symm.trans hm) (by intro h; have := dConst_inj.mp h; omega)
      · rw [isDZero_def]; rintro ⟨r, hr⟩
        exact dConst_ne_bPair 0 r _ _ hr.symm
    · exact (tChi_bPair dZeroElem ⟨dConst 0 (tChi w), dConst_mem_TSet 0 (tChi w)⟩).trans
        (tChi_dConst 0 (tChi w))
  · rw [isLTEmbeddingOn_iff, isLTMinusEmbeddingOn_iff]
    refine ⟨fun w _ ↦ ?_, fun u hu v hv huv ↦ ?_,
      fun u v w hu hv hw ↦ ?_, fun n hn u w hu hw ↦ ?_, fun m u w hu hw ↦ ?_⟩
    · have hpair := tSucc_bPair dZeroElem ⟨dConst 0 (tChi w), dConst_mem_TSet 0 (tChi w)⟩
      apply Subtype.ext
      change bPair (dConst 0 0) (dConst 0 (tChi (tSucc w))) =
        (tSucc ⟨bPair dZeroElem.1 (dConst 0 (tChi w)), _⟩).1
      rw [hpair, tChi_tSucc, tSucc_dConst]; rfl
    · rw [hwSet_eq] at hu hv
      rcases hu with ⟨m₁, hm₁⟩
      rcases hv with ⟨m₂, hm₂⟩
      have hu_eq : u = ⟨dConst 1 m₁, dConst_mem_TSet 1 m₁⟩ := Subtype.ext hm₁
      have hv_eq : v = ⟨dConst 1 m₂, dConst_mem_TSet 1 m₂⟩ := Subtype.ext hm₂
      subst hu_eq; subst hv_eq
      rw [hF_eval, hF_eval, Subtype.ext_iff] at huv
      dsimp only at huv
      rw [bPair_inj] at huv
      have hm : m₁ = m₂ := (dConst_inj.mp huv.2).2
      subst hm; rfl
    · rw [hwSet_eq] at hw
      rcases hw with ⟨m, hm⟩
      refine ⟨fun h ↦ absurd (hm.symm.trans h) (dConst_ne_bPair 1 m _ _), fun h ↦ ?_⟩
      rw [bPair_inj] at h
      exact absurd h.1 (dConst_ne_bPair 0 0 _ _)
    · rw [hwSet_eq] at hw
      rcases hw with ⟨r, hr⟩
      refine ⟨fun h ↦ absurd (hr.symm.trans h) (dConst_ne_aMap 1 r hn _), fun h ↦ ?_⟩
      rw [aMap_eq_bPair hn, bPair_inj] at h
      exact absurd h.2 (dConst_ne_bPair 0 (tChi w) _ _)
    · rw [hwSet_eq] at hw
      rcases hw with ⟨r, hr⟩
      refine ⟨fun h ↦ absurd (hr.symm.trans h) (dConst_ne_rMap 1 r m _), fun h ↦ ?_⟩
      rw [rMap_eq_bPair, bPair_inj] at h
      exact absurd h.2 (dConst_ne_bPair 0 (tChi w) _ _)
  · rintro ⟨L, hinj, hhom, hagree, hfix⟩
    let p : ↥TSet := ⟨bPair (dConst 0 0) (dConst 0 0),
      bPair_mem_TSet (dConst_mem_TSet 0 0) (dConst_mem_TSet 0 0)⟩
    have hd0_mem : dZeroElem ∈ clSet 0 (wSet 0 (insert dZeroElem ({d10} : Set ↥TSet))) := by
      rw [clSet_zero, wSet_insert_dZeroElem]
      exact Or.inr (by rw [mem_dZeroSet_iff, isDZero_def]; exact ⟨0, rfl⟩)
    have hd0_cl1 : dZeroElem ∈ clSet 1 (wSet 0 (insert dZeroElem ({d10} : Set ↥TSet))) :=
      clSet_mono_left (Nat.zero_le 1) _ hd0_mem
    have hp_cl1 : p ∈ clSet 1 (wSet 0 (insert dZeroElem ({d10} : Set ↥TSet))) :=
      bPair_mem_clSet hd0_mem hd0_mem
    have hd10_w0 : d10 ∈ wSet 0 ({d10} : Set ↥TSet) := subset_wSet 0 _ rfl
    have hd10_cl1 : d10 ∈ clSet 1 (wSet 0 (insert dZeroElem ({d10} : Set ↥TSet))) :=
      subset_clSet 1 _ (wSet_insert_dZeroElem 0 _ ▸ Or.inl hd10_w0)
    have hLd0 : L dZeroElem = dZeroElem := hfix dZeroElem (by rw [isDZero_def]; exact ⟨0, rfl⟩)
    have hLp : (L p).1 = bPair (dConst 0 0) (dConst 0 0) := by
      have := hhom.bPair hd0_cl1 hd0_cl1 hp_cl1 rfl
      rwa [hLd0] at this
    have hLd10 : (L d10).1 = bPair (dConst 0 0) (dConst 0 0) := by
      rw [hagree d10 hd10_w0, hF_eval 0]
    have hLeq : L d10 = L p := Subtype.ext (hLd10.trans hLp.symm)
    have hEq : d10 = p := hinj hd10_cl1 hp_cl1 hLeq
    exact dConst_ne_bPair 1 0 (dConst 0 0) (dConst 0 0) (congrArg Subtype.val hEq)

end Papers.arxiv_2509_15191
