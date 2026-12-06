module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs
public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Orbit Sets of Upper Semicontinuous Set-Valued Maps

This module formalizes the topological properties of orbit sets $\mathcal{O}_F(z)$ and finite
orbit truncations $\mathcal{O}_F(z)|_{[n]}$ for upper semicontinuous compact-valued maps on
compact metric spaces and continua, as developed in Section 3 of `arXiv:2507.12272`.

## Main declarations

- Closedness, compactness, and prefix extension: `isClosed_orbitSet`, `nonempty_orbitSet`,
  `isCompact_orbitSet`, `image_eval_orbitSet`, `iUnion_orbitSet_eq`, `isCompact_iUnion_orbitSet`.
- Non-upper-semicontinuous counterexamples on `[0, 1]`: `counterexampleF`, `counterexampleG`,
  `not_upperHemicontinuous_counterexampleF`, `not_upperHemicontinuous_counterexampleG`,
  `not_isClosed_orbitSet_counterexampleF_one`, `isClosed_orbitSet_counterexampleG`.
- Truncated orbit sets and continua: `orbitSetTrunc_succ_subset`, `orbitSetTrunc_antitone`,
  `iInter_orbitSetTrunc`, `isClosed_orbitSetTrunc`, `isCompact_orbitSetTrunc`,
  `isContinuum_orbitSetTrunc`, `isContinuum_orbitSet`.
- Cantor orbit sets: `perfect_orbitSet`, `isTotallyDisconnected_orbitSet`, `isCantorSet_orbitSet`,
  `totallyDisconnectedSpace_orbitSet`, `perfectSpace_orbitSet`,
  `nonempty_orbitSet_homeomorph_cantorSet`.
- Reflection correspondence and devil's staircase: `halfUnit`, `reflectCorrespondence`,
  `orbitSet_reflectCorrespondence_half`, `reflectOrbitHomeomorph`,
  `nonempty_orbitSet_reflectCorrespondence_homeomorph_cantorSet`, `cantorStaircaseUnit`,
  `cantorStaircaseCorrespondence`, `isVietorisContinuous_cantorStaircaseCorrespondence`,
  `cantorStaircaseCorrespondence_eq_singleton_iff`,
  `orbitSet_cantorStaircaseCorrespondence_of_mem_Icc`,
  `not_isCantorSet_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc`.

## Source correspondence

- `arXiv:2507.12272`, Section 3 (`\label{Orbits}`):
  - Theorem (`\label{theo87g5}`): `isClosed_orbitSet`, `isCompact_orbitSet`, `nonempty_orbitSet`.
  - Non-USC examples on `[0, 1]`: `counterexampleF`, `counterexampleG`,
    `not_upperHemicontinuous_counterexampleF`, `not_upperHemicontinuous_counterexampleG`,
    `not_isClosed_orbitSet_counterexampleF_one`, `isClosed_orbitSet_counterexampleG`.
  - Theorem (`\label{theogf76hy3m}`): `iUnion_orbitSet_eq`, `isCompact_iUnion_orbitSet`.
  - Remark (`\label{rem001}`): `orbitSetTrunc_succ_subset`, `orbitSetTrunc_antitone`,
    `iInter_orbitSetTrunc`, `isClosed_orbitSetTrunc`, `isCompact_orbitSetTrunc`.
  - Lemma (`\label{lemma0}`): `isContinuum_orbitSetTrunc`.
  - Theorem (`\label{theom}`): `isContinuum_orbitSet`.
  - Theorem (`\label{CantorOrb}`): `isCantorSet_orbitSet`, `totallyDisconnectedSpace_orbitSet`,
    `perfectSpace_orbitSet`, `nonempty_orbitSet_homeomorph_cantorSet`.
  - Remark on $F(t) = \{t, 1 - t\}$: `reflectCorrespondence`, `orbitSet_reflectCorrespondence_half`,
    `reflectOrbitHomeomorph`, `nonempty_orbitSet_reflectCorrespondence_homeomorph_cantorSet`.
  - Example (`Example 3.17`, devil's staircase): `cantorStaircaseUnit`,
    `cantorStaircaseCorrespondence`, `isVietorisContinuous_cantorStaircaseCorrespondence`,
    `cantorStaircaseCorrespondence_eq_singleton_iff`,
    `orbitSet_cantorStaircaseCorrespondence_of_mem_Icc`,
    `not_isCantorSet_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section ClosedAndCompactOrbits

private lemma isClosed_stepSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) (n : ℕ) :
    IsClosed {x : ℕ → X | x (n + 1) ∈ (F (x n) : Set X)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq] at hx
  have hpoint : ∀ y : X, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      (y ∈ (F (x n) : Set X) → y ∈ U) ∧ x (n + 1) ∈ V ∧ Disjoint U V := by
    intro y
    by_cases hy : y ∈ (F (x n) : Set X)
    · have hne : y ≠ x (n + 1) := fun h ↦ hx (h ▸ hy)
      obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation hne
      exact ⟨U, V, hU, hV, fun _ ↦ hyU, hxV, hUV⟩
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, fun h ↦ absurd h hy, trivial, empty_disjoint _⟩
  choose Uy Vy hUy_open hVy_open hyU hVy_mem hVy_disj using hpoint
  obtain ⟨t, ht_cov⟩ := (F (x n)).isCompact.elim_finite_subcover Uy
    hUy_open (fun y hy ↦ mem_iUnion.mpr ⟨y, hyU y hy⟩)
  let U : Set X := ⋃ y ∈ t, Uy y
  let V : Set X := ⋂ y ∈ t, Vy y
  have hU : IsOpen U := isOpen_biUnion fun y _ ↦ hUy_open y
  have hV : IsOpen V := t.finite_toSet.isOpen_biInter fun y _ ↦ hVy_open y
  have hx1V : x (n + 1) ∈ V := mem_iInter₂.mpr fun y _ ↦ hVy_mem y
  have hUV : Disjoint U V := by
    rw [disjoint_iUnion₂_left]
    exact fun y hy ↦ (hVy_disj y).mono_right (biInter_subset_of_mem hy)
  obtain ⟨O, hO_sub, hO_open, hxnO⟩ :=
    mem_nhds_iff.mp (hF.upperHemicontinuousAt (x n) U (hU.mem_nhdsSet.mpr ht_cov))
  let S : Set (ℕ → X) := {y : ℕ → X | y n ∈ O ∧ y (n + 1) ∈ V}
  have hS_open : IsOpen S := by
    change IsOpen ((fun p : ℕ → X ↦ p n) ⁻¹' O ∩ (fun p : ℕ → X ↦ p (n + 1)) ⁻¹' V)
    exact (hO_open.preimage (continuous_apply n)).inter (hV.preimage (continuous_apply (n + 1)))
  refine Filter.mem_of_superset (hS_open.mem_nhds ⟨hxnO, hx1V⟩) fun y hy hy_mem ↦ ?_
  exact Set.disjoint_left.mp hUV (subset_of_mem_nhdsSet (hO_sub hy.1) hy_mem) hy.2

private lemma isClosed_orbitSet_of_t2 {X : Type*} [TopologicalSpace X] [T2Space X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) (z : X) :
    IsClosed (orbitSet (fun x ↦ (F x : Set X)) z) := by
  have heq : orbitSet (fun x ↦ (F x : Set X)) z =
      {x : ℕ → X | x 0 = z} ∩ ⋂ n : ℕ, {x : ℕ → X | x (n + 1) ∈ (F (x n) : Set X)} := by
    ext x; simp
  rw [heq]
  exact (isClosed_singleton.preimage (continuous_apply 0)).inter
    (isClosed_iInter fun n ↦ isClosed_stepSet F hF n)

/-- For an upper semicontinuous compact-valued map `F` on a metric space `X`, the orbit set
$\mathcal{O}_F(z)$ is closed in `ℕ → X` for every `z : X`. -/
theorem isClosed_orbitSet {X : Type*} [MetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) (z : X) :
    IsClosed (orbitSet (fun x ↦ (F x : Set X)) z) :=
  isClosed_orbitSet_of_t2 F hF z

/-- Every compact-valued correspondence `F : X → NonemptyCompacts X` admits at least one orbit
starting at any point `z : X`. -/
theorem nonempty_orbitSet {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (z : X) :
    (orbitSet (fun x ↦ (F x : Set X)) z).Nonempty := by
  let x : ℕ → X := Nat.rec z (fun _ prev ↦ (F prev).nonempty.some)
  refine ⟨x, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩⟩
  change (F (x n)).nonempty.some ∈ (F (x n) : Set X)
  exact (F (x n)).nonempty.some_mem

/-- For an upper semicontinuous compact-valued map `F` on a compact metric space `X`, the orbit
set $\mathcal{O}_F(z)$ is compact for every `z : X`. -/
theorem isCompact_orbitSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) (z : X) :
    IsCompact (orbitSet (fun x ↦ (F x : Set X)) z) :=
  (isClosed_orbitSet F hF z).isCompact

private lemma exists_mem_orbitSet_of_prefix {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) {z : X} {n : ℕ} {y : ℕ → X}
    (hy0 : y 0 = z) (hy_step : ∀ i : ℕ, i < n → y (i + 1) ∈ (F (y i) : Set X)) :
    ∃ x ∈ orbitSet (fun u ↦ (F u : Set X)) z, ∀ i : ℕ, i ≤ n → x i = y i := by
  let x : ℕ → X := Nat.rec (y 0) fun i prev ↦
    if i < n then y (i + 1) else (F prev).nonempty.some
  have hx_le : ∀ i : ℕ, i ≤ n → x i = y i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => simp [x, Nat.lt_of_succ_le hi]
  refine ⟨x, mem_orbitSet_iff.mpr ⟨(hx_le 0 (Nat.zero_le n)).trans hy0, fun i ↦ ?_⟩, hx_le⟩
  by_cases hin : i < n
  · rw [hx_le i hin.le, hx_le (i + 1) hin]; exact hy_step i hin
  · change (if i < n then y (i + 1) else (F (x i)).nonempty.some) ∈ (F (x i) : Set X)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hin h)]
    exact (F (x i)).nonempty.some_mem

/-- The `k`-th coordinate projection of $\mathcal{O}_F(z)$ equals the `k`-th forward image
$F^k(z)$. -/
theorem image_eval_orbitSet {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (z : X) (k : ℕ) :
    (fun x : ℕ → X ↦ x k) '' orbitSet (fun y ↦ (F y : Set X)) z = setMapIter F k z := by
  induction k with
  | zero =>
    ext w
    simp only [mem_image, mem_orbitSet_iff, setMapIter_zero, mem_singleton_iff]
    refine ⟨fun ⟨x, ⟨hx0, _⟩, hx_eq⟩ ↦ hx_eq ▸ hx0, fun h ↦ ?_⟩
    obtain ⟨x, hx⟩ := nonempty_orbitSet F z
    rw [mem_orbitSet_iff] at hx
    exact ⟨x, hx, hx.1.trans h.symm⟩
  | succ k ih =>
    ext w
    rw [setMapIter_succ, mem_setImage_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_orbitSet_iff] at hx
      refine ⟨x k, ?_, hx.2 k⟩
      rw [← ih]
      exact ⟨x, mem_orbitSet_iff.mpr hx, rfl⟩
    · rintro ⟨u, hu, hwu⟩
      rw [← ih] at hu
      obtain ⟨x, hx, hxk⟩ := hu
      rw [mem_orbitSet_iff] at hx
      let y : ℕ → X := fun i ↦ if i = k + 1 then w else x i
      have hy0 : y 0 = z := by simp [y, hx.1]
      have hy_step : ∀ i : ℕ, i < k + 1 → y (i + 1) ∈ (F (y i) : Set X) := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
        · have hne1 : i + 1 ≠ k + 1 := Nat.succ_ne_succ_iff.mpr (Nat.ne_of_lt hik)
          have hne0 : i ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hik)
          have h1 : (if i + 1 = k + 1 then w else x (i + 1)) = x (i + 1) :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h)
          have h0 : (if i = k + 1 then w else x i) = x i :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hne0 h)
          dsimp [y]
          rw [h1, h0]
          exact hx.2 i
        · have hne0 : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
          have h1 : (if i + 1 = k + 1 then w else x (i + 1)) = w :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (congrArg (· + 1) hik))
          have h0 : (if i = k + 1 then w else x i) = x i :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hne0 (hik ▸ h))
          dsimp [y]
          dsimp only at hxk
          rw [h1, h0, hik, hxk]
          exact hwu
      obtain ⟨x', hx', hx'_eq⟩ := exists_mem_orbitSet_of_prefix F hy0 hy_step
      refine ⟨x', hx', ?_⟩
      change x' (k + 1) = w
      rw [hx'_eq (k + 1) le_rfl]
      simp [y]

/-- The union of all orbit sets $\bigcup_{x \in X} \mathcal{O}_F(x)$ consists of all sequences
$(z_n)_{n \in \mathbb{N}}$ satisfying $z_{n+1} \in F(z_n)$ for every $n \in \mathbb{N}$. -/
theorem iUnion_orbitSet_eq {X : Type*} (F : X → Set X) :
    (⋃ x : X, orbitSet F x) = {z : ℕ → X | ∀ n : ℕ, z (n + 1) ∈ F (z n)} := by
  ext z
  simp only [mem_iUnion, mem_orbitSet_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨z 0, rfl, h⟩⟩

/-- For an upper semicontinuous compact-valued map `F` on a compact metric space `X`, the union
$\bigcup_{x \in X} \mathcal{O}_F(x)$ is compact in `ℕ → X`. -/
theorem isCompact_iUnion_orbitSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) :
    IsCompact (⋃ x : X, orbitSet (fun y ↦ (F y : Set X)) x) := by
  rw [iUnion_orbitSet_eq]
  have heq : {z : ℕ → X | ∀ n : ℕ, z (n + 1) ∈ (F (z n) : Set X)} =
      ⋂ n : ℕ, {z : ℕ → X | z (n + 1) ∈ (F (z n) : Set X)} := by
    ext z; simp
  rw [heq]
  exact (isClosed_iInter fun n ↦ isClosed_stepSet F hF n).isCompact

end ClosedAndCompactOrbits

section NonUscCounterexamples

/-- First non-upper-semicontinuous correspondence $F \colon [0, 1] \to 2^{[0, 1]}$ mapping `0` to
`{0}` and every `t ≠ 0` to `Set.univ`. -/
@[expose] noncomputable def counterexampleF (t : unitInterval) : Set unitInterval :=
  if t = 0 then {0} else Set.univ

lemma counterexampleF_def (t : unitInterval) :
    counterexampleF t = if t = 0 then {0} else Set.univ := rfl

@[simp, grind =]
lemma counterexampleF_zero : counterexampleF 0 = {0} := by simp [counterexampleF]

@[simp, grind =]
lemma counterexampleF_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    counterexampleF t = Set.univ := by simp [counterexampleF, ht]

/-- Second non-upper-semicontinuous correspondence $G \colon [0, 1] \to 2^{[0, 1]}$ mapping `0` to
`{0}` and every `t ≠ 0` to `[t, 1]`. -/
@[expose] noncomputable def counterexampleG (t : unitInterval) : Set unitInterval :=
  if t = 0 then {0} else Set.Ici t

lemma counterexampleG_def (t : unitInterval) :
    counterexampleG t = if t = 0 then {0} else Set.Ici t := rfl

@[simp, grind =]
lemma counterexampleG_zero : counterexampleG 0 = {0} := by simp [counterexampleG]

@[simp, grind =]
lemma counterexampleG_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    counterexampleG t = Set.Ici t := by simp [counterexampleG, ht]

private noncomputable def halfUnitVal : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def invSuccUnit (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma invSuccUnit_ne_zero (n : ℕ) : invSuccUnit n ≠ 0 := by
  intro h
  have hval : (invSuccUnit n : ℝ) = 0 := congrArg Subtype.val h
  simp only [invSuccUnit, one_div, inv_eq_zero] at hval
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_invSuccUnit : Tendsto invSuccUnit atTop (nhds (0 : unitInterval)) := by
  rw [tendsto_subtype_rng]
  simpa [invSuccUnit] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- `counterexampleF` is not upper hemicontinuous at `0`. -/
theorem not_upperHemicontinuous_counterexampleF : ¬ UpperHemicontinuous counterexampleF := by
  intro hF
  let U : Set unitInterval := Set.Iio halfUnitVal
  have h0U : (0 : unitInterval) ∈ U := by change (0 : ℝ) < 1 / 2; norm_num
  have hU_nhds : U ∈ 𝓝ˢ (counterexampleF 0) := by
    rw [counterexampleF_zero]; exact isOpen_Iio.mem_nhdsSet.mpr (singleton_subset_iff.mpr h0U)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_invSuccUnit.eventually (hF.upperHemicontinuousAt 0 U hU_nhds))
  have hsub : counterexampleF (invSuccUnit N) ⊆ U := subset_of_mem_nhdsSet (hN N le_rfl)
  rw [counterexampleF_of_ne_zero (invSuccUnit_ne_zero N)] at hsub
  have h1U : (1 : unitInterval) ∈ U := hsub (mem_univ 1)
  change (1 : ℝ) < 1 / 2 at h1U; norm_num at h1U

/-- `counterexampleG` is not upper hemicontinuous at `0`. -/
theorem not_upperHemicontinuous_counterexampleG : ¬ UpperHemicontinuous counterexampleG := by
  intro hG
  let U : Set unitInterval := Set.Iio halfUnitVal
  have h0U : (0 : unitInterval) ∈ U := by change (0 : ℝ) < 1 / 2; norm_num
  have hU_nhds : U ∈ 𝓝ˢ (counterexampleG 0) := by
    rw [counterexampleG_zero]; exact isOpen_Iio.mem_nhdsSet.mpr (singleton_subset_iff.mpr h0U)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_invSuccUnit.eventually (hG.upperHemicontinuousAt 0 U hU_nhds))
  have hsub : counterexampleG (invSuccUnit N) ⊆ U := subset_of_mem_nhdsSet (hN N le_rfl)
  rw [counterexampleG_of_ne_zero (invSuccUnit_ne_zero N)] at hsub
  have h1U : (1 : unitInterval) ∈ U := hsub unitInterval.le_one'
  change (1 : ℝ) < 1 / 2 at h1U; norm_num at h1U

/-- The orbit set $\mathcal{O}_F(1)$ of `counterexampleF` is not closed, as witnessed by
$(1, 1/(n+1), 1, 0, 0, \ldots) \to (1, 0, 1, 0, 0, \ldots)$. -/
theorem not_isClosed_orbitSet_counterexampleF_one : ¬ IsClosed (orbitSet counterexampleF 1) := by
  intro hclosed
  let seqF : ℕ → ℕ → unitInterval := fun n i ↦ match i with
    | 0 => 1 | 1 => invSuccUnit n | 2 => 1 | _ + 3 => 0
  let limF : ℕ → unitInterval := fun i ↦ match i with
    | 0 => 1 | 1 => 0 | 2 => 1 | _ + 3 => 0
  have hmem : ∀ n : ℕ, seqF n ∈ orbitSet counterexampleF 1 := fun n ↦
    mem_orbitSet_iff.mpr
      ⟨rfl, fun i ↦ by rcases i with _ | _ | _ | k <;> simp [seqF, invSuccUnit_ne_zero n]⟩
  have htend : Tendsto seqF atTop (nhds limF) := by
    rw [tendsto_pi_nhds]
    intro i; rcases i with _ | _ | _ | k
    · exact tendsto_const_nhds
    · exact tendsto_invSuccUnit
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hstep : limF 2 ∈ counterexampleF (limF 1) :=
    (mem_orbitSet_iff.mp (hclosed.mem_of_tendsto htend (Eventually.of_forall hmem))).2 1
  simp only [limF, counterexampleF_zero, mem_singleton_iff] at hstep
  exact zero_ne_one hstep.symm

/-- At `t = 0`, the orbit set of `counterexampleG` is the singleton `{(0, 0, ...)}`. -/
theorem orbitSet_counterexampleG_zero :
    orbitSet counterexampleG 0 = {fun _ : ℕ ↦ 0} := by
  ext x
  simp only [mem_orbitSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ funext fun n ↦ ?_, fun h ↦ by simp [h]⟩
  induction n with
  | zero => exact hx0
  | succ n ih =>
    have hmem := hstep n
    rwa [ih, counterexampleG_zero, mem_singleton_iff] at hmem

/-- At `t ≠ 0`, the orbit set of `counterexampleG` consists of all nondecreasing sequences in
`[0, 1]` starting at `t`. -/
theorem orbitSet_counterexampleG_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    orbitSet counterexampleG t =
      {x : ℕ → unitInterval | x 0 = t ∧ ∀ i : ℕ, x i ≤ x (i + 1)} := by
  ext x
  simp only [mem_orbitSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ ⟨hx0, fun i ↦ ?_⟩, fun ⟨hx0, hmono⟩ ↦ ⟨hx0, fun i ↦ ?_⟩⟩
  · have hne : ∀ k : ℕ, x k ≠ 0 := by
      intro k; induction k with
      | zero => rwa [hx0]
      | succ k ih =>
        have hk := hstep k; rw [counterexampleG_of_ne_zero ih, mem_Ici] at hk
        intro hk0; rw [hk0] at hk; exact ih (le_antisymm hk unitInterval.nonneg')
    have hi := hstep i; rwa [counterexampleG_of_ne_zero (hne i), mem_Ici] at hi
  · have hle_t : ∀ k : ℕ, t ≤ x k := fun k ↦ by
      induction k with | zero => exact hx0.ge | succ k ih => exact ih.trans (hmono k)
    have hne : x i ≠ 0 := fun hi0 ↦ ht (le_antisymm (hi0 ▸ hle_t i) unitInterval.nonneg')
    rw [counterexampleG_of_ne_zero hne, mem_Ici]; exact hmono i

/-- Although `counterexampleG` is not upper hemicontinuous, $\mathcal{O}_G(t)$ is closed in
`[0, 1]^ℕ` for every `t : unitInterval`. -/
theorem isClosed_orbitSet_counterexampleG (t : unitInterval) :
    IsClosed (orbitSet counterexampleG t) := by
  by_cases ht : t = 0
  · rw [ht, orbitSet_counterexampleG_zero]; exact isClosed_singleton
  · rw [orbitSet_counterexampleG_of_ne_zero ht]
    have heq : {x : ℕ → unitInterval | x 0 = t ∧ ∀ i : ℕ, x i ≤ x (i + 1)} =
        {x : ℕ → unitInterval | x 0 = t} ∩
          ⋂ i : ℕ, {x : ℕ → unitInterval | x i ≤ x (i + 1)} := by ext x; simp
    rw [heq]
    exact (isClosed_singleton.preimage (continuous_apply 0)).inter
      (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) (continuous_apply (i + 1)))

end NonUscCounterexamples

section TruncatedOrbitsAndContinua

/-- Each truncated orbit set is contained in the previous one:
$\mathcal{O}_F(x)|_{[n+2]} \subseteq \mathcal{O}_F(x)|_{[n+1]}$. -/
theorem orbitSetTrunc_succ_subset {X : Type*} (F : X → Set X) (x : X) (n : ℕ) :
    orbitSetTrunc F x (n + 1) ⊆ orbitSetTrunc F x n :=
  fun _ hy ↦ mem_orbitSetTrunc_iff.mpr
    ⟨(mem_orbitSetTrunc_iff.mp hy).1, fun i hi ↦ (mem_orbitSetTrunc_iff.mp hy).2 i
      (Nat.lt_succ_of_lt hi)⟩

/-- The sequence of truncated orbit sets $n \mapsto \mathcal{O}_F(x)|_{[n+1]}$ is antitone. -/
theorem orbitSetTrunc_antitone {X : Type*} (F : X → Set X) (x : X) :
    Antitone (orbitSetTrunc F x) :=
  antitone_nat_of_succ_le fun n ↦ orbitSetTrunc_succ_subset F x n

/-- The orbit set equals the intersection of all finite orbit truncations:
$\mathcal{O}_F(x) = \bigcap_{n \in \mathbb{N}} \mathcal{O}_F(x)|_{[n+1]}$. -/
theorem iInter_orbitSetTrunc {X : Type*} (F : X → Set X) (x : X) :
    (⋂ n : ℕ, orbitSetTrunc F x n) = orbitSet F x := by
  ext y
  simp only [mem_iInter, mem_orbitSetTrunc_iff, mem_orbitSet_iff]
  refine ⟨fun h ↦ ⟨(h 0).1, fun i ↦ (h (i + 1)).2 i (Nat.lt_succ_self i)⟩,
    fun ⟨hy0, hstep⟩ n ↦ ⟨hy0, fun i _ ↦ hstep i⟩⟩

/-- Each finite orbit truncation $\mathcal{O}_F(x)|_{[n+1]}$ is closed in `ℕ → X` when `F` is
upper hemicontinuous on a metric space `X`. -/
theorem isClosed_orbitSetTrunc {X : Type*} [MetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X))) (x : X) (n : ℕ) :
    IsClosed (orbitSetTrunc (fun y ↦ (F y : Set X)) x n) := by
  have heq : orbitSetTrunc (fun y ↦ (F y : Set X)) x n =
      {y : ℕ → X | y 0 = x} ∩
        ⋂ i ∈ Finset.range n, {y : ℕ → X | y (i + 1) ∈ (F (y i) : Set X)} := by
    ext y; simp
  rw [heq]
  exact (isClosed_singleton.preimage (continuous_apply 0)).inter
    (isClosed_biInter fun i _ ↦ isClosed_stepSet F hF i)

/-- Each finite orbit truncation $\mathcal{O}_F(x)|_{[n+1]}$ is compact when `F` is upper
hemicontinuous on a compact metric space `X`. -/
theorem isCompact_orbitSetTrunc {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X))) (x : X) (n : ℕ) :
    IsCompact (orbitSetTrunc (fun y ↦ (F y : Set X)) x n) :=
  (isClosed_orbitSetTrunc F hF x n).isCompact

private def prependCoord {X : Type*} (x : X) (u : ℕ → X) : ℕ → X
  | 0 => x
  | i + 1 => u i

private lemma continuous_prependCoord {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (prependCoord x) :=
  continuous_pi fun | 0 => continuous_const | i + 1 => continuous_apply i

private lemma range_prependCoord_eq_orbitSetTrunc_zero {X : Type*} (F : X → Set X) (x : X) :
    Set.range (prependCoord x) = orbitSetTrunc F x 0 := by
  ext y
  simp only [mem_range, mem_orbitSetTrunc_iff]
  refine ⟨fun ⟨_, hy_eq⟩ ↦ ⟨hy_eq ▸ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, fun ⟨hy0, _⟩ ↦ ?_⟩
  exact ⟨fun i ↦ y (i + 1), funext fun | 0 => hy0.symm | i + 1 => rfl⟩

private lemma image_prependCoord_orbitSetTrunc {X : Type*} (F : X → Set X) (x z : X) (n : ℕ) :
    prependCoord x '' orbitSetTrunc F z n =
      {y : ℕ → X | y 0 = x ∧ y 1 = z ∧ ∀ i : ℕ, i < n → y (i + 2) ∈ F (y (i + 1))} := by
  ext y
  simp only [mem_image, mem_orbitSetTrunc_iff, mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨hu0, hustep⟩, hy_eq⟩ ↦ hy_eq ▸ ⟨rfl, hu0, fun i hi ↦ hustep i hi⟩,
    fun ⟨hy0, hy1, hystep⟩ ↦ ⟨fun i ↦ y (i + 1), ⟨hy1, fun i hi ↦ hystep i hi⟩,
      funext fun | 0 => hy0.symm | i + 1 => rfl⟩⟩

private lemma orbitSetTrunc_succ_eq_biUnion {X : Type*} (F : X → Set X) (x : X) (n : ℕ) :
    orbitSetTrunc F x (n + 1) =
      ⋃ z ∈ F x, {y : ℕ → X | y 0 = x ∧ y 1 = z ∧ ∀ i : ℕ, i < n → y (i + 2) ∈ F (y (i + 1))} := by
  ext y
  simp only [mem_orbitSetTrunc_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨hy0, hystep⟩
    refine ⟨y 1, ?_, hy0, rfl, fun i hi ↦ hystep (i + 1) (Nat.succ_lt_succ hi)⟩
    have h0 := hystep 0 (Nat.zero_lt_succ n); rwa [hy0] at h0
  · rintro ⟨z, hz, hy0, hy1, hystep⟩
    refine ⟨hy0, fun i hi ↦ ?_⟩
    cases i with
    | zero => rw [hy0, hy1]; exact hz
    | succ i => exact hystep i (Nat.lt_of_succ_lt_succ hi)

/-- If $X$ is a continuum and $F \colon X \to 2^X$ is upper semicontinuous with connected values,
then every finite orbit truncation $\mathcal{O}_F(x)|_{[n+1]}$ is a continuum. -/
theorem isContinuum_orbitSetTrunc {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_conn : ∀ y : X, IsConnected (F y : Set X)) (x : X) (n : ℕ) :
    TopologicalSpace.IsContinuum (orbitSetTrunc (fun y ↦ (F y : Set X)) x n) := by
  induction n generalizing x with
  | zero =>
    rw [← range_prependCoord_eq_orbitSetTrunc_zero, ← image_univ]
    exact TopologicalSpace.isContinuum_univ.image (continuous_prependCoord x).continuousOn
  | succ n ih =>
    let Fset : X → Set X := fun y ↦ (F y : Set X)
    let T : Set (ℕ → X) := orbitSetTrunc Fset x (n + 1)
    have hT_ne : T.Nonempty := by
      let ⟨w, hw⟩ := nonempty_orbitSet F x
      rw [mem_orbitSet_iff] at hw
      exact ⟨w, mem_orbitSetTrunc_iff.mpr ⟨hw.1, fun i _ ↦ hw.2 i⟩⟩
    have hT_comp : IsCompact T := isCompact_orbitSetTrunc F hF x (n + 1)
    have hT_closed : IsClosed T := isClosed_orbitSetTrunc F hF x (n + 1)
    let Y : X → Set (ℕ → X) := fun z ↦
      {y : ℕ → X | y 0 = x ∧ y 1 = z ∧ ∀ i : ℕ, i < n → y (i + 2) ∈ Fset (y (i + 1))}
    have hY_cont : ∀ z : X, TopologicalSpace.IsContinuum (Y z) := fun z ↦ by
      dsimp only [Y]
      rw [← image_prependCoord_orbitSetTrunc Fset x z n]
      exact (ih z).image (continuous_prependCoord x).continuousOn
    have hT_union : T = ⋃ z ∈ Fset x, Y z := orbitSetTrunc_succ_eq_biUnion Fset x n
    refine ⟨hT_ne, hT_comp, hT_ne, ?_⟩
    intro U V hU_open hV_open hT_sub hTU hTV
    by_contra hdisj_ne
    have hdisj_UV : T ∩ (U ∩ V) = ∅ := not_nonempty_iff_eq_empty.mp hdisj_ne
    let M : Set (ℕ → X) := T \ V
    let N : Set (ℕ → X) := T \ U
    have hM_closed : IsClosed M := hT_closed.sdiff hV_open
    have hN_closed : IsClosed N := hT_closed.sdiff hU_open
    have hMN_disj : Disjoint M N := Set.disjoint_left.mpr fun _ hyM hyN ↦
      hyN.2 ((hT_sub hyM.1).resolve_right hyM.2)
    have hY_sub : ∀ z ∈ Fset x, Y z ⊆ M ∨ Y z ⊆ N := by
      intro z hz
      have hYz_sub_T : Y z ⊆ T := hT_union ▸ subset_biUnion_of_mem hz
      have hYz_cov : Y z ⊆ U ∪ V := hYz_sub_T.trans hT_sub
      have hYz_disj : Y z ∩ (U ∩ V) = ∅ :=
        eq_empty_of_subset (inter_subset_inter_left (U ∩ V) hYz_sub_T) hdisj_UV
      rcases isPreconnected_iff_subset_of_disjoint.mp (hY_cont z).isPreconnected
          U V hU_open hV_open hYz_cov hYz_disj with hYzU | hYzV
      · exact Or.inl fun y hy ↦ ⟨hYz_sub_T hy, fun hyV ↦
          (Set.mem_empty_iff_false y).mp (hYz_disj ▸ ⟨hy, hYzU hy, hyV⟩)⟩
      · exact Or.inr fun y hy ↦ ⟨hYz_sub_T hy, fun hyU ↦
          (Set.mem_empty_iff_false y).mp (hYz_disj ▸ ⟨hy, hyU, hYzV hy⟩)⟩
    let LM : Set X := {z ∈ Fset x | Y z ⊆ M}
    let LN : Set X := {z ∈ Fset x | Y z ⊆ N}
    have hLM_closed : IsClosed LM := by
      refine isSeqClosed_iff_isClosed.mp fun z_seq z hz_seq hz_lim ↦ ?_
      have hz_Fx : z ∈ Fset x :=
        (F x).isCompact.isClosed.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ (hz_seq k).1)
      choose w_seq hw_seq using fun k : ℕ ↦ (hY_cont (z_seq k)).nonempty
      obtain ⟨w, hwT, φ, hφ_mono, hw_lim⟩ := hT_comp.tendsto_subseq fun k ↦
        hT_union ▸ mem_biUnion (hz_seq k).1 (hw_seq k)
      rw [mem_orbitSetTrunc_iff] at hwT
      have hw1 : w 1 = z := by
        have h1' : Tendsto (fun k ↦ w_seq (φ k) 1) atTop (nhds (w 1)) :=
          (continuous_apply 1).continuousAt.tendsto.comp hw_lim
        have h1 : Tendsto (fun k ↦ z_seq (φ k)) atTop (nhds (w 1)) := by
          simpa only [fun k ↦ (hw_seq (φ k)).2.1] using h1'
        exact tendsto_nhds_unique h1 (hz_lim.comp hφ_mono.tendsto_atTop)
      have hw_Yz : w ∈ Y z := ⟨hwT.1, hw1, fun i hi ↦ hwT.2 (i + 1) (Nat.succ_lt_succ hi)⟩
      have hw_M : w ∈ M := hM_closed.mem_of_tendsto hw_lim
        (Eventually.of_forall fun k ↦ (hz_seq (φ k)).2 (hw_seq (φ k)))
      exact ⟨hz_Fx, (hY_sub z hz_Fx).resolve_right fun hYzN ↦
        Set.disjoint_left.mp hMN_disj hw_M (hYzN hw_Yz)⟩
    have hLN_closed : IsClosed LN := by
      refine isSeqClosed_iff_isClosed.mp fun z_seq z hz_seq hz_lim ↦ ?_
      have hz_Fx : z ∈ Fset x :=
        (F x).isCompact.isClosed.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ (hz_seq k).1)
      choose w_seq hw_seq using fun k : ℕ ↦ (hY_cont (z_seq k)).nonempty
      obtain ⟨w, hwT, φ, hφ_mono, hw_lim⟩ := hT_comp.tendsto_subseq fun k ↦
        hT_union ▸ mem_biUnion (hz_seq k).1 (hw_seq k)
      rw [mem_orbitSetTrunc_iff] at hwT
      have hw1 : w 1 = z := by
        have h1' : Tendsto (fun k ↦ w_seq (φ k) 1) atTop (nhds (w 1)) :=
          (continuous_apply 1).continuousAt.tendsto.comp hw_lim
        have h1 : Tendsto (fun k ↦ z_seq (φ k)) atTop (nhds (w 1)) := by
          simpa only [fun k ↦ (hw_seq (φ k)).2.1] using h1'
        exact tendsto_nhds_unique h1 (hz_lim.comp hφ_mono.tendsto_atTop)
      have hw_Yz : w ∈ Y z := ⟨hwT.1, hw1, fun i hi ↦ hwT.2 (i + 1) (Nat.succ_lt_succ hi)⟩
      have hw_N : w ∈ N := hN_closed.mem_of_tendsto hw_lim
        (Eventually.of_forall fun k ↦ (hz_seq (φ k)).2 (hw_seq (φ k)))
      exact ⟨hz_Fx, (hY_sub z hz_Fx).resolve_left fun hYzM ↦
        Set.disjoint_left.mp hMN_disj (hYzM hw_Yz) hw_N⟩
    have hL_disj : Disjoint LM LN := Set.disjoint_left.mpr fun z hzM hzN ↦
      let ⟨w, hw⟩ := (hY_cont z).nonempty; Set.disjoint_left.mp hMN_disj (hzM.2 hw) (hzN.2 hw)
    have hL_cov : Fset x ⊆ LMᶜ ∪ LNᶜ := fun z _ ↦ by
      by_cases hzLM : z ∈ LM
      · exact Or.inr fun hzLN ↦ Set.disjoint_left.mp hL_disj hzLM hzLN
      · exact Or.inl hzLM
    have hL_ne_M : (Fset x ∩ LNᶜ).Nonempty := by
      obtain ⟨y, hyT, hyU⟩ := hTU
      have hyT' : y ∈ T := hyT
      obtain ⟨z, hzFx, hyYz⟩ := mem_iUnion₂.mp (hT_union ▸ hyT')
      exact ⟨z, hzFx, fun hzLN ↦ (hzLN.2 hyYz).2 hyU⟩
    have hL_ne_N : (Fset x ∩ LMᶜ).Nonempty := by
      obtain ⟨y, hyT, hyV⟩ := hTV
      have hyT' : y ∈ T := hyT
      obtain ⟨z, hzFx, hyYz⟩ := mem_iUnion₂.mp (hT_union ▸ hyT')
      exact ⟨z, hzFx, fun hzLM ↦ (hzLM.2 hyYz).2 hyV⟩
    obtain ⟨z₀, hz₀Fx, hz₀_not_LN, hz₀_not_LM⟩ :=
      (hF_conn x).isPreconnected LNᶜ LMᶜ hLN_closed.isOpen_compl hLM_closed.isOpen_compl
        (fun z hz ↦ (hL_cov hz).symm) hL_ne_M hL_ne_N
    rcases hY_sub z₀ hz₀Fx with hYz₀M | hYz₀N
    · exact hz₀_not_LM ⟨hz₀Fx, hYz₀M⟩
    · exact hz₀_not_LN ⟨hz₀Fx, hYz₀N⟩

/-- If $X$ is a continuum and $F \colon X \to 2^X$ is upper semicontinuous with connected values,
then the orbit set $\mathcal{O}_F(x)$ is a continuum for every $x \in X$. -/
theorem isContinuum_orbitSet {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_conn : ∀ y : X, IsConnected (F y : Set X)) (x : X) :
    TopologicalSpace.IsContinuum (orbitSet (fun y ↦ (F y : Set X)) x) := by
  rw [← iInter_orbitSetTrunc]
  exact TopologicalSpace.isContinuum_iInter_of_directed
    (fun n ↦ isContinuum_orbitSetTrunc F hF hF_conn x n)
    (orbitSetTrunc_antitone _ x).directed_ge

end TruncatedOrbitsAndContinua

section CantorOrbitSets

private lemma finite_setMapIter {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF_fin : ∀ x : X, (F x : Set X).Finite) (z : X) (k : ℕ) :
    (setMapIter F k z).Finite := by
  induction k with
  | zero => rw [setMapIter_zero]; exact Set.finite_singleton z
  | succ k ih =>
    rw [setMapIter_succ, setImage_def]
    exact ih.biUnion fun y _ ↦ hF_fin y

/-- When `F` is upper semicontinuous on a metric space `X` and `F x` is nondegenerate for
every `x : X`, the orbit set $\mathcal{O}_F(z)$ is perfect (has no isolated points). -/
theorem perfect_orbitSet {X : Type*} [MetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_nontriv : ∀ x : X, (F x : Set X).Nontrivial) (z : X) :
    Perfect (orbitSet (fun y ↦ (F y : Set X)) z) := by
  refine ⟨isClosed_orbitSet F hF z, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  rw [mem_orbitSet_iff] at hx
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hU
  let N : ℕ := hI_fin.toFinset.sup id
  obtain ⟨w, hw_mem, hw_ne⟩ := (hF_nontriv (x N)).exists_ne (x (N + 1))
  let y : ℕ → X := fun i ↦ if i = N + 1 then w else x i
  have hy0 : y 0 = z := by simp [y, hx.1]
  have hy_step : ∀ i : ℕ, i < N + 1 → y (i + 1) ∈ (F (y i) : Set X) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiN | hik
    · have hne1 : i + 1 ≠ N + 1 := Nat.succ_ne_succ_iff.mpr (Nat.ne_of_lt hiN)
      have hne0 : i ≠ N + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hiN)
      have h1 : (if i + 1 = N + 1 then w else x (i + 1)) = x (i + 1) :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h)
      have h0 : (if i = N + 1 then w else x i) = x i :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne0 h)
      dsimp [y]
      rw [h1, h0]
      exact hx.2 i
    · have hne0 : N ≠ N + 1 := Nat.ne_of_lt (Nat.lt_succ_self N)
      have h1 : (if i + 1 = N + 1 then w else x (i + 1)) = w :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (congrArg (· + 1) hik))
      have h0 : (if i = N + 1 then w else x i) = x i :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne0 (hik ▸ h))
      dsimp [y]
      rw [h1, h0, hik]
      exact hw_mem
  obtain ⟨x', hx', hx'_eq⟩ := exists_mem_orbitSet_of_prefix F hy0 hy_step
  refine ⟨x', ⟨?_, hx'⟩, fun hxx' ↦ ?_⟩
  · refine ht_sub fun i hiI ↦ ?_
    have hiN : i ≤ N := Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hiI)
    have hxi : x' i = x i := by
      rw [hx'_eq i (Nat.le_succ_of_le hiN)]
      simp [y, Nat.ne_of_lt (Nat.lt_succ_of_le hiN)]
    rw [hxi]; exact mem_of_mem_nhds (ht_nhds i)
  · have hN1 : x' (N + 1) = x (N + 1) := congrFun hxx' (N + 1)
    rw [hx'_eq (N + 1) le_rfl] at hN1
    dsimp [y] at hN1
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hN1
    exact hw_ne hN1

/-- When `F x` is finite for every `x : X` in a `T1Space`, the orbit set $\mathcal{O}_F(z)$ is
totally disconnected. -/
theorem isTotallyDisconnected_orbitSet {X : Type*} [TopologicalSpace X] [T1Space X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF_fin : ∀ x : X, (F x : Set X).Finite) (z : X) :
    IsTotallyDisconnected (orbitSet (fun y ↦ (F y : Set X)) z) := by
  let S : ℕ → Set X := fun k ↦ setMapIter F k z
  have hsub : orbitSet (fun y ↦ (F y : Set X)) z ⊆ Set.pi univ S := by
    intro x hx k _
    change x k ∈ setMapIter F k z
    rw [← image_eval_orbitSet F z k]
    exact ⟨x, hx, rfl⟩
  have : ∀ k : ℕ, Finite (S k) := fun k ↦ (finite_setMapIter F hF_fin z k).to_subtype
  let φ : ↥(Set.pi univ S) → ∀ k : ℕ, ↥(S k) := fun f k ↦ ⟨f.1 k, f.2 k trivial⟩
  have hφ_cont : Continuous φ :=
    continuous_pi fun k ↦ ((continuous_apply k).comp continuous_subtype_val).subtype_mk _
  have hφ_inj : Function.Injective φ := fun f g h ↦
    Subtype.ext <| funext fun k ↦ congrArg Subtype.val (congrFun h k)
  have hpi_td : IsTotallyDisconnected (Set.pi univ S) := by
    refine totallyDisconnectedSpace_subtype_iff.mp ⟨fun s _ hpre ↦ ?_⟩
    have hsub_im : (φ '' s).Subsingleton :=
      (hpre.image φ hφ_cont.continuousOn).subsingleton
    exact fun a ha b hb ↦ hφ_inj (hsub_im ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  exact fun t ht hconn ↦ hpi_td t (ht.trans hsub) hconn

/-- If `X` is a compact metric space and `F : X → NonemptyCompacts X` is upper semicontinuous with
finite nondegenerate values, then $\mathcal{O}_F(z)$ is a Cantor set in `ℕ → X` for every
`z : X`. -/
theorem isCantorSet_orbitSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_prop : ∀ x : X, (F x : Set X).Finite ∧ (F x : Set X).Nontrivial) (z : X) :
    Descriptive.IsCantorSet (orbitSet (fun y ↦ (F y : Set X)) z) :=
  ⟨nonempty_orbitSet F z, isCompact_orbitSet F hF z,
    perfect_orbitSet F hF (fun x ↦ (hF_prop x).2) z,
    isTotallyDisconnected_orbitSet F (fun x ↦ (hF_prop x).1) z⟩

/-- Under the hypotheses of Theorem 3.16, the subtype `↥(orbitSet ... z)` is totally
disconnected. -/
theorem totallyDisconnectedSpace_orbitSet {X : Type*} [MetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF_fin : ∀ x : X, (F x : Set X).Finite) (z : X) :
    TotallyDisconnectedSpace ↥(orbitSet (fun y ↦ (F y : Set X)) z) :=
  totallyDisconnectedSpace_subtype_iff.mpr (isTotallyDisconnected_orbitSet F hF_fin z)

/-- Under the hypotheses of Theorem 3.16, the subtype `↥(orbitSet ... z)` has no isolated
points (`PerfectSpace`). -/
theorem perfectSpace_orbitSet {X : Type*} [MetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_nontriv : ∀ x : X, (F x : Set X).Nontrivial) (z : X) :
    PerfectSpace ↥(orbitSet (fun y ↦ (F y : Set X)) z) := by
  have hP := (perfect_orbitSet F hF hF_nontriv z).acc
  rw [preperfect_iff_nhds] at hP
  refine perfectSpace_iff_forall_not_isolated.mpr fun ⟨x, hx⟩ ↦ neBot_iff.mpr fun hbot ↦ ?_
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
    ((isOpen_singleton_iff_punctured_nhds (⟨x, hx⟩ : ↥(orbitSet _ z))).mpr hbot)
  have hxU : x ∈ U := by
    have hmem : (⟨x, hx⟩ : ↥(orbitSet _ z)) ∈ ((↑) : _ → ℕ → X) ⁻¹' U :=
      hU_eq.symm ▸ (rfl : (⟨x, hx⟩ : ↥(orbitSet _ z)) = ⟨x, hx⟩)
    exact hmem
  obtain ⟨y, ⟨hyU, hy_orb⟩, hyx⟩ := hP x hx U (hU_open.mem_nhds hxU)
  have hmem : (⟨y, hy_orb⟩ : ↥(orbitSet _ z)) ∈ ({⟨x, hx⟩} : Set ↥(orbitSet _ z)) :=
    hU_eq ▸ hyU
  exact hyx (congrArg Subtype.val (mem_singleton_iff.mp hmem))

/-- If $X$ is a continuum and $F \colon X \to 2^X$ is upper semicontinuous with finite
nondegenerate values, then $\mathcal{O}_F(z)$ is homeomorphic to the Cantor set `cantorSet` for
every $z \in X$. -/
theorem nonempty_orbitSet_homeomorph_cantorSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun y ↦ (F y : Set X)))
    (hF_prop : ∀ x : X, (F x : Set X).Finite ∧ (F x : Set X).Nontrivial) (z : X) :
    Nonempty (↥(orbitSet (fun y ↦ (F y : Set X)) z) ≃ₜ cantorSet) := by
  obtain ⟨e⟩ := (isCantorSet_orbitSet F hF hF_prop z).nonempty_homeomorph_cantorSpace
  exact ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩

end CantorOrbitSets

section ReflectionAndDevilsStaircase

/-- The midpoint `1 / 2` in `unitInterval`. -/
@[expose] noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp, grind =]
lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := rfl

private lemma unitInterval_symm_eq_self_iff (t : unitInterval) :
    unitInterval.symm t = t ↔ t = halfUnit := by
  rw [Subtype.ext_iff, Subtype.ext_iff, unitInterval.coe_symm_eq, coe_halfUnit]
  constructor <;> intro h <;> linarith

/-- The reflection correspondence $F(t) = \{t, 1 - t\}$ on `[0, 1]`. -/
@[expose] def reflectCorrespondence (t : unitInterval) : Set unitInterval :=
  {t, unitInterval.symm t}

lemma reflectCorrespondence_def (t : unitInterval) :
    reflectCorrespondence t = {t, unitInterval.symm t} := rfl

@[simp, grind =]
lemma mem_reflectCorrespondence_iff {t s : unitInterval} :
    s ∈ reflectCorrespondence t ↔ s = t ∨ s = unitInterval.symm t := by
  simp [reflectCorrespondence]

/-- At `t = 1 / 2`, `reflectCorrespondence` takes the singleton value `{1 / 2}`. -/
theorem reflectCorrespondence_half :
    reflectCorrespondence halfUnit = {halfUnit} := by
  have hsymm : unitInterval.symm halfUnit = halfUnit :=
    (unitInterval_symm_eq_self_iff halfUnit).mpr rfl
  ext s; simp [hsymm]

/-- At `t = 1 / 2`, the orbit set of `reflectCorrespondence` is the singleton
`{(1/2, 1/2, ...)}`. -/
theorem orbitSet_reflectCorrespondence_half :
    orbitSet reflectCorrespondence halfUnit = {fun _ : ℕ ↦ halfUnit} := by
  ext x
  simp only [mem_orbitSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ funext fun n ↦ ?_, fun h ↦ by simp [h, reflectCorrespondence_half]⟩
  induction n with
  | zero => exact hx0
  | succ n ih =>
    have h := hstep n
    rwa [ih, reflectCorrespondence_half, mem_singleton_iff] at h

/-- At `t = 1 / 2`, $\mathcal{O}_F(1/2)$ is not a Cantor set. -/
theorem not_isCantorSet_orbitSet_reflectCorrespondence_half :
    ¬ Descriptive.IsCantorSet (orbitSet reflectCorrespondence halfUnit) := by
  rw [orbitSet_reflectCorrespondence_half]
  exact Descriptive.not_isCantorSet_singleton _

private def reflectToOrbit (t : unitInterval) (s : ℕ → Bool) : ℕ → unitInterval
  | 0 => t
  | n + 1 => if s n then unitInterval.symm (reflectToOrbit t s n) else reflectToOrbit t s n

private lemma reflectToOrbit_mem_orbitSet (t : unitInterval) (s : ℕ → Bool) :
    reflectToOrbit t s ∈ orbitSet reflectCorrespondence t := by
  refine mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩
  simp only [reflectToOrbit, mem_reflectCorrespondence_iff]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma continuous_reflectToOrbit_coord (t : unitInterval) (n : ℕ) :
    Continuous (fun s : ℕ → Bool ↦ reflectToOrbit t s n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [reflectToOrbit]
    have hpair : Continuous (fun p : Bool × unitInterval ↦
        if p.1 then unitInterval.symm p.2 else p.2) := by
      rw [continuous_prod_of_discrete_left]
      intro b; cases b
      · exact continuous_id
      · exact unitInterval.continuous_symm
    exact hpair.comp ((continuous_apply n).prodMk ih)

private lemma orbitSet_reflectCorrespondence_mem_pair {t : unitInterval}
    {x : ℕ → unitInterval} (hx : x ∈ orbitSet reflectCorrespondence t) (n : ℕ) :
    x n = t ∨ x n = unitInterval.symm t := by
  rw [mem_orbitSet_iff] at hx
  induction n with
  | zero => exact Or.inl hx.1
  | succ n ih =>
    have hstep := mem_reflectCorrespondence_iff.mp (hx.2 n)
    rcases ih with hn | hn
    · rwa [hn] at hstep
    · rw [hn, unitInterval.symm_symm, or_comm] at hstep; exact hstep

/-- Explicit homeomorphism between Cantor space `ℕ → Bool` and $\mathcal{O}_F(t)$ for
$t \in [0, 1] \setminus \{1/2\}$ under $F(t) = \{t, 1 - t\}$. -/
noncomputable def reflectOrbitHomeomorph {t : unitInterval} (ht : t ≠ halfUnit) :
    (ℕ → Bool) ≃ₜ ↥(orbitSet reflectCorrespondence t) := by
  have hsymm_ne : ∀ u : unitInterval, u = t ∨ u = unitInterval.symm t →
      unitInterval.symm u ≠ u := by
    intro u hu heq
    have hu_half := (unitInterval_symm_eq_self_iff u).mp heq
    rcases hu with rfl | rfl
    · exact ht hu_half
    · apply ht
      calc t = unitInterval.symm (unitInterval.symm t) := (unitInterval.symm_symm t).symm
        _ = unitInterval.symm halfUnit := congrArg unitInterval.symm hu_half
        _ = halfUnit := (unitInterval_symm_eq_self_iff halfUnit).mpr rfl
  let equiv : (ℕ → Bool) ≃ ↥(orbitSet reflectCorrespondence t) :=
    { toFun := fun s ↦ ⟨reflectToOrbit t s, reflectToOrbit_mem_orbitSet t s⟩
      invFun := fun x n ↦ decide (x.1 (n + 1) ≠ x.1 n)
      left_inv := fun s ↦ funext fun n ↦ by
        simp only [reflectToOrbit, ne_eq]
        have hmem := orbitSet_reflectCorrespondence_mem_pair (reflectToOrbit_mem_orbitSet t s) n
        by_cases hsn : s n = true
        · simp [hsn, hsymm_ne _ hmem]
        · simp [Bool.eq_false_iff.mpr hsn]
      right_inv := fun x ↦ Subtype.ext <| funext fun n ↦ by
        have hxprop := mem_orbitSet_iff.mp x.2
        induction n with
        | zero => exact hxprop.1.symm
        | succ n ih =>
          have hstep := mem_reflectCorrespondence_iff.mp (hxprop.2 n)
          have hprev : reflectToOrbit t (fun k ↦ decide (x.1 (k + 1) ≠ x.1 k)) n = x.1 n := ih
          dsimp only [reflectToOrbit]
          rw [hprev]
          by_cases heq : x.1 (n + 1) = x.1 n
          · simp [heq]
          · have hsymm : x.1 (n + 1) = unitInterval.symm (x.1 n) := hstep.resolve_left heq
            have hmem := orbitSet_reflectCorrespondence_mem_pair x.2 n
            simp [hsymm, hsymm_ne _ hmem] }
  refine Continuous.homeoOfEquivCompactToT2 (f := equiv) ?_
  refine Continuous.subtype_mk (continuous_pi fun n ↦ continuous_reflectToOrbit_coord t n) _

/-- For $t \in [0, 1] \setminus \{1/2\}$, $\mathcal{O}_F(t)$ under $F(t) = \{t, 1 - t\}$ is
homeomorphic to the Cantor set `cantorSet`. -/
theorem nonempty_orbitSet_reflectCorrespondence_homeomorph_cantorSet
    {t : unitInterval} (ht : t ≠ halfUnit) :
    Nonempty (↥(orbitSet reflectCorrespondence t) ≃ₜ cantorSet) :=
  ⟨(reflectOrbitHomeomorph ht).symm.trans cantorSetHomeomorphNatToBool.symm⟩

/-- For $t \in [0, 1] \setminus \{1/2\}$, $\mathcal{O}_F(t)$ under $F(t) = \{t, 1 - t\}$ is a
Cantor set. -/
theorem isCantorSet_orbitSet_reflectCorrespondence
    {t : unitInterval} (ht : t ≠ halfUnit) :
    Descriptive.IsCantorSet (orbitSet reflectCorrespondence t) :=
  Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨(reflectOrbitHomeomorph ht).symm⟩

/-- The devil's staircase (Cantor--Lebesgue function) restricted to `unitInterval`. -/
@[expose] noncomputable def cantorStaircaseUnit (t : unitInterval) : unitInterval :=
  ⟨TauCeti.cantorFunction t, TauCeti.cantorFunction_nonneg t,
    TauCeti.cantorFunction_le_one t⟩

lemma cantorStaircaseUnit_def (t : unitInterval) :
    cantorStaircaseUnit t =
      ⟨TauCeti.cantorFunction t, TauCeti.cantorFunction_nonneg t,
        TauCeti.cantorFunction_le_one t⟩ :=
  rfl

@[simp, grind =]
lemma coe_cantorStaircaseUnit (t : unitInterval) :
    (cantorStaircaseUnit t : ℝ) = TauCeti.cantorFunction t := rfl

private lemma continuous_cantorStaircaseUnit : Continuous cantorStaircaseUnit :=
  Continuous.subtype_mk (TauCeti.continuous_cantorFunction.comp continuous_subtype_val) _

/-- The set-valued correspondence $F(t) = \{t, f(t)\}$ induced by the devil's staircase `f`. -/
@[expose] noncomputable def cantorStaircaseCorrespondence (t : unitInterval) : Set unitInterval :=
  {t, cantorStaircaseUnit t}

lemma cantorStaircaseCorrespondence_def (t : unitInterval) :
    cantorStaircaseCorrespondence t = {t, cantorStaircaseUnit t} := rfl

@[simp, grind =]
lemma mem_cantorStaircaseCorrespondence_iff {t s : unitInterval} :
    s ∈ cantorStaircaseCorrespondence t ↔ s = t ∨ s = cantorStaircaseUnit t := by
  simp [cantorStaircaseCorrespondence]

/-- The devil's staircase correspondence $F(t) = \{t, f(t)\}$ is Vietoris continuous (both upper
and lower hemicontinuous). -/
theorem isVietorisContinuous_cantorStaircaseCorrespondence :
    IsVietorisContinuous cantorStaircaseCorrespondence := by
  rw [isVietorisContinuous_iff]
  refine ⟨?_, ?_⟩
  · intro t U hU
    obtain ⟨V, hV_open, hFV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
    have htV : t ∈ V := hFV (mem_insert t _)
    have hftV : cantorStaircaseUnit t ∈ V := hFV (mem_insert_of_mem t (mem_singleton _))
    have hW_open : IsOpen (V ∩ cantorStaircaseUnit ⁻¹' V) :=
      hV_open.inter (hV_open.preimage continuous_cantorStaircaseUnit)
    refine Filter.mem_of_superset (hW_open.mem_nhds ⟨htV, hftV⟩) fun s hs ↦ ?_
    refine Filter.mem_of_superset (hV_open.mem_nhdsSet.mpr ?_) hVU
    rintro y (rfl | rfl)
    · exact hs.1
    · exact hs.2
  · intro t U ⟨hU_open, x, hxF, hxU⟩
    rcases mem_cantorStaircaseCorrespondence_iff.mp hxF with rfl | rfl
    · refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun s hs ↦ ⟨hU_open, s, ?_, hs⟩
      exact mem_cantorStaircaseCorrespondence_iff.mpr (Or.inl rfl)
    · refine Filter.mem_of_superset ((hU_open.preimage continuous_cantorStaircaseUnit).mem_nhds hxU)
        fun s hs ↦ ⟨hU_open, cantorStaircaseUnit s, ?_, hs⟩
      exact mem_cantorStaircaseCorrespondence_iff.mpr (Or.inr rfl)

private lemma cantorFunction_one_third : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
  let s : ℕ → Bool := fun i ↦ decide (0 < i)
  have htern : (cantorSetEquivNatToBool.symm s : ℝ) = 1 / 3 := by
    change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = 1 / 3
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
    have htail : (fun i ↦ cond (s (i + 1)) (2 : Fin 3) 0) = fun _ ↦ Fin.last 2 := rfl
    rw [htail, Real.ofDigits_const_last_eq_one]
    simp [s, Real.ofDigitsTerm]
  have h := TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s
  rw [htern, Real.ofDigits_eq_sum_add_ofDigits _ 1] at h
  have htail2 : (fun i ↦ cond (s (i + 1)) (1 : Fin 2) 0) = fun _ ↦ Fin.last 1 := rfl
  rw [htail2, Real.ofDigits_const_last_eq_one] at h
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, s, lt_self_iff_false,
    decide_false, Bool.cond_false, Fin.val_zero, CharP.cast_eq_zero, pow_one,
    Nat.cast_ofNat, zero_add] at h
  linarith

private lemma cantorFunction_two_thirds : TauCeti.cantorFunction (2 / 3) = 1 / 2 := by
  let s : ℕ → Bool := fun i ↦ decide (i = 0)
  have htern : (cantorSetEquivNatToBool.symm s : ℝ) = 2 / 3 := by
    change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = 2 / 3
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
    have htail : (fun i ↦ cond (s (i + 1)) (2 : Fin 3) 0) = fun _ ↦ 0 := rfl
    rw [htail, Real.ofDigits_const_zero]
    simp [s, Real.ofDigitsTerm]
    norm_num
  have h := TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s
  rw [htern, Real.ofDigits_eq_sum_add_ofDigits _ 1] at h
  have htail2 : (fun i ↦ cond (s (i + 1)) (1 : Fin 2) 0) = fun _ ↦ 0 := rfl
  rw [htail2, Real.ofDigits_const_zero] at h
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, s, pow_one,
    Nat.cast_ofNat, mul_zero, add_zero] at h
  simpa using h

private lemma cantorFunction_eq_half_of_mem_Icc {x : ℝ}
    (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) : TauCeti.cantorFunction x = 1 / 2 :=
  le_antisymm
    (cantorFunction_two_thirds ▸ TauCeti.monotone_cantorFunction hx2)
    (cantorFunction_one_third ▸ TauCeti.monotone_cantorFunction hx1)

private lemma cantorSetEquiv_symm_not (s : ℕ → Bool) :
    (cantorSetEquivNatToBool.symm (fun i ↦ !(s i)) : ℝ) =
      1 - (cantorSetEquivNatToBool.symm s : ℝ) := by
  change Real.ofDigits (fun i ↦ cond (!(s i)) (2 : Fin 3) 0) =
    1 - Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0)
  rw [eq_sub_iff_add_eq, ← Real.ofDigits_const_last_eq_one (b := 2)]
  simp only [Real.ofDigits]
  rw [← (Real.summable_ofDigitsTerm (digits := fun i ↦ cond (!(s i)) (2 : Fin 3) 0)).tsum_add
    (Real.summable_ofDigitsTerm (digits := fun i ↦ cond (s i) (2 : Fin 3) 0))]
  congr 1; funext i; simp only [Real.ofDigitsTerm]; cases s i <;> simp

private lemma dyadic_not (s : ℕ → Bool) :
    Real.ofDigits (fun i ↦ cond (!(s i)) (1 : Fin 2) 0) =
      1 - Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) := by
  rw [eq_sub_iff_add_eq, ← Real.ofDigits_const_last_eq_one (b := 1)]
  simp only [Real.ofDigits]
  rw [← (Real.summable_ofDigitsTerm (digits := fun i ↦ cond (!(s i)) (1 : Fin 2) 0)).tsum_add
    (Real.summable_ofDigitsTerm (digits := fun i ↦ cond (s i) (1 : Fin 2) 0))]
  congr 1; funext i; simp only [Real.ofDigitsTerm]; cases s i <;> simp

private lemma cantorFunction_le_one_sub {x : ℝ} :
    TauCeti.cantorFunction x ≤ 1 - TauCeti.cantorFunction (1 - x) := by
  rw [TauCeti.cantorFunction_eq_sSup]
  refine Real.sSup_le ?_ (sub_nonneg.mpr (TauCeti.cantorFunction_le_one (1 - x)))
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  have hnot_s : Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) =
      1 - Real.ofDigits (fun i ↦ cond (!(s i)) (1 : Fin 2) 0) := by
    rw [dyadic_not]; ring
  rw [hnot_s, sub_le_sub_iff_left, TauCeti.cantorFunction_eq_sSup]
  refine Real.sSup_le ?_ (Real.ofDigits_nonneg _)
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [← TauCeti.cantorFunction_cantorSetEquivNatToBool_symm t,
    ← TauCeti.cantorFunction_cantorSetEquivNatToBool_symm (fun i ↦ !(s i))]
  refine TauCeti.monotone_cantorFunction ?_
  rw [cantorSetEquiv_symm_not]
  linarith [show (cantorSetEquivNatToBool.symm t : ℝ) ≤ 1 - x from ht,
    show (cantorSetEquivNatToBool.symm s : ℝ) ≤ x from hs]

private lemma cantorFunction_one_sub_of_mem_cantorSet {c : ℝ} (hc : c ∈ cantorSet) :
    TauCeti.cantorFunction (1 - c) = 1 - TauCeti.cantorFunction c := by
  let s := cantorSetEquivNatToBool ⟨c, hc⟩
  have hsc : (cantorSetEquivNatToBool.symm s : ℝ) = c :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨c, hc⟩)
  have h1c : (cantorSetEquivNatToBool.symm (fun i ↦ !(s i)) : ℝ) = 1 - c := by
    rw [cantorSetEquiv_symm_not, hsc]
  rw [← h1c, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm, dyadic_not,
    ← TauCeti.cantorFunction_cantorSetEquivNatToBool_symm, hsc]

private lemma ternary_zero_false_of_lt_half {a : ℝ} (haC : a ∈ cantorSet) (ha2 : a < 1 / 2) :
    cantorSetEquivNatToBool ⟨a, haC⟩ 0 = false := by
  by_contra h0
  have hs0 : cantorSetEquivNatToBool ⟨a, haC⟩ 0 = true := Bool.eq_true_of_not_eq_false h0
  have hs_tern : (cantorSetEquivNatToBool.symm (cantorSetEquivNatToBool ⟨a, haC⟩) : ℝ) = a :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨a, haC⟩)
  have h0_le := Real.sum_ofDigitsTerm_le_ofDigits
    (fun i ↦ cond (cantorSetEquivNatToBool ⟨a, haC⟩ i) (2 : Fin 3) 0) 1
  change _ ≤ (cantorSetEquivNatToBool.symm (cantorSetEquivNatToBool ⟨a, haC⟩) : ℝ) at h0_le
  rw [hs_tern] at h0_le
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, hs0,
    Bool.cond_true, Fin.val_two, Nat.cast_ofNat] at h0_le
  linarith

private lemma two_pow_add_three_lt_three_pow_add_two (j : ℕ) :
    (2 : ℝ) ^ (j + 3) < (3 : ℝ) ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc (2 : ℝ) ^ (j + 1 + 3) = 2 * (2 : ℝ) ^ (j + 3) := by ring
      _ < 3 * (3 : ℝ) ^ (j + 2) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j + 3)]
      _ = (3 : ℝ) ^ (j + 1 + 2) := by ring

private lemma lt_cantorFunction_of_mem_cantorSet_Ioo {x : ℝ}
    (hxC : x ∈ cantorSet) (hx0 : 0 < x) (hx2 : x < 1 / 2) :
    x < TauCeti.cantorFunction x := by
  let s := cantorSetEquivNatToBool ⟨x, hxC⟩
  have hs_tern : (cantorSetEquivNatToBool.symm s : ℝ) = x :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨x, hxC⟩)
  have hs0 : s 0 = false := ternary_zero_false_of_lt_half hxC hx2
  have hex_true : ∃ k : ℕ, s k = true := by
    by_contra hall
    push Not at hall
    have hall_false : ∀ k : ℕ, s k = false := fun k ↦ Bool.eq_false_iff.mpr (hall k)
    have hx_zero : x = 0 := by
      rw [← hs_tern]
      change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = 0
      simp [hall_false, Real.ofDigits_const_zero]
    linarith
  let k := Nat.find hex_true
  have hsk : s k = true := Nat.find_spec hex_true
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦ by rw [hk0, hs0] at hsk; cases hsk
  obtain ⟨m, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  have hx_eq : x = Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) := hs_tern.symm
  rw [TauCeti.cantorFunction_of_mem_cantorSet hxC]
  conv_lhs => rw [hx_eq]
  change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) <
    Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0)
  simp only [Real.ofDigits, Real.ofDigitsTerm]
  refine (Real.summable_ofDigitsTerm
    (digits := fun i ↦ cond (s i) (2 : Fin 3) 0)).tsum_lt_tsum (i := k)
    (fun i ↦ ?_) ?_
    (Real.summable_ofDigitsTerm (digits := fun i ↦ cond (s i) (1 : Fin 2) 0))
  · rcases i with _ | j
    · simp [hs0]
    · cases hsi : s (j + 1)
      · simp
      · simp only [Bool.cond_true, Fin.val_two, Nat.cast_ofNat, Fin.val_one, Nat.cast_one]
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow := (two_pow_add_three_lt_three_pow_add_two j).le
        linarith [show (2 : ℝ) ^ (j + 3) = 2 * (2 : ℝ) ^ (j + 1 + 1) by ring]
  · simp only [hk_eq, hk_eq ▸ hsk, Bool.cond_true, Fin.val_two, Nat.cast_ofNat,
      Fin.val_one, Nat.cast_one]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ) * (2 : ℝ) ^ (m.succ + 1) = (2 : ℝ) ^ (m + 3) := by
          rw [Nat.succ_eq_add_one]; ring
      _ < (3 : ℝ) ^ (m + 2) := two_pow_add_three_lt_three_pow_add_two m
      _ = 1 * (3 : ℝ) ^ (m.succ + 1) := by rw [Nat.succ_eq_add_one]; ring

private lemma exists_cantorSet_gt_cantorFunction_le {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hxC : x ∉ cantorSet) :
    ∃ b ∈ cantorSet, x < b ∧ TauCeti.cantorFunction b ≤ TauCeti.cantorFunction x := by
  let A : Set ℝ := cantorSet ∩ Set.Iic x
  have hA_ne : A.Nonempty := ⟨0, zero_mem_cantorSet, hx0.le⟩
  have hA_bdd : BddAbove A := ⟨x, fun _ hy ↦ hy.2⟩
  let a := sSup A
  have haA : a ∈ A := (isClosed_cantorSet.inter isClosed_Iic).csSup_mem hA_ne hA_bdd
  have haC : a ∈ cantorSet := haA.1
  have hax : a < x := lt_of_le_of_ne haA.2 fun h ↦ hxC (h ▸ haC)
  have hgap : ∀ y ∈ cantorSet, y ≤ x → y ≤ a := fun y hyC hyx ↦ le_csSup hA_bdd ⟨hyC, hyx⟩
  have hfunc_ax : TauCeti.cantorFunction x = TauCeti.cantorFunction a := by
    simp only [TauCeti.cantorFunction_eq_sSup]
    congr 2; ext s; simp only [mem_ofPred_eq]
    exact ⟨fun hs ↦ hgap _ (cantorSetEquivNatToBool.symm s).2 hs, fun hs ↦ hs.trans haA.2⟩
  let s := cantorSetEquivNatToBool ⟨a, haC⟩
  have hs_tern : (cantorSetEquivNatToBool.symm s : ℝ) = a :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨a, haC⟩)
  have hex_false : ∃ k : ℕ, s k = false := by
    by_contra hall
    push Not at hall
    have hall_true : ∀ k : ℕ, s k = true := fun k ↦ Bool.eq_true_of_not_eq_false (hall k)
    have ha_one : a = 1 := by
      rw [← hs_tern]
      change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = 1
      have hs1 : (fun i ↦ cond (s i) (2 : Fin 3) 0) = fun _ ↦ Fin.last 2 :=
        funext fun i ↦ by simp [hall_true i]
      rw [hs1, Real.ofDigits_const_last_eq_one]
    linarith
  have hev_true : ∃ M : ℕ, ∀ i : ℕ, M ≤ i → s i = true := by
    by_contra hnot
    push Not at hnot
    obtain ⟨M, hM_pow⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hax) (by norm_num : (1 / 3 : ℝ) < 1)
    obtain ⟨n, hnM, hsn_false⟩ := hnot M
    have hsn : s n = false := Bool.eq_false_iff.mpr hsn_false
    let s' : ℕ → Bool := Function.update s n true
    let y : ℝ := (cantorSetEquivNatToBool.symm s' : ℝ)
    have hay : a < y := by
      rw [← hs_tern]
      change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) <
        Real.ofDigits (fun i ↦ cond (s' i) (2 : Fin 3) 0)
      refine Real.ofDigits_lt_ofDigits_of_add_one_lt (n := n) (fun i hi ↦ ?_) ?_
      · dsimp [s']; rw [Function.update_of_ne (Nat.ne_of_lt hi)]
      · dsimp [s']; rw [Function.update_self, hsn]; decide
    have hyx : y ≤ x := by
      have hsum_eq : ∑ i ∈ Finset.range n,
          Real.ofDigitsTerm (fun i ↦ cond (s' i) (2 : Fin 3) 0) i =
          ∑ i ∈ Finset.range n,
          Real.ofDigitsTerm (fun i ↦ cond (s i) (2 : Fin 3) 0) i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hi)
        simp only [Real.ofDigitsTerm, s', Function.update_of_ne hin]
      have hy_ub := Real.ofDigits_le_sum_ofDigitsTerm_add
        (fun i ↦ cond (s' i) (2 : Fin 3) 0) n
      have ha_lb := Real.sum_ofDigitsTerm_le_ofDigits
        (fun i ↦ cond (s i) (2 : Fin 3) 0) n
      have hy_val : Real.ofDigits (fun i ↦ cond (s' i) (2 : Fin 3) 0) = y := rfl
      have ha_val : Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = a := hs_tern
      rw [hy_val, hsum_eq] at hy_ub; rw [ha_val] at ha_lb
      have hpow_le : ((3 : ℝ) ^ n)⁻¹ ≤ (1 / 3 : ℝ) ^ M := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnM)
      linarith
    linarith [hgap y (cantorSetEquivNatToBool.symm s').2 hyx]
  obtain ⟨M, hM⟩ := hev_true
  have hex_P : ∃ m : ℕ, s m = false ∧ ∀ i : ℕ, m < i → s i = true := by
    have hbdd_false : BddAbove {m : ℕ | s m = false} :=
      ⟨M, fun m hm ↦ le_of_not_gt fun hgt ↦ by have ht := hM m hgt.le; rw [hm] at ht; cases ht⟩
    let m := sSup {m : ℕ | s m = false}
    refine ⟨m, Nat.sSup_mem (show ({m : ℕ | s m = false}).Nonempty from hex_false) hbdd_false,
      fun i hi ↦ ?_⟩
    by_contra hnot_true
    exact not_le_of_gt hi (le_csSup hbdd_false (Bool.eq_false_iff.mpr hnot_true))
  obtain ⟨m, hsm_false, hsm_after⟩ := hex_P
  let t : ℕ → Bool := fun i ↦ if i < m then s i else decide (i = m)
  let b : ℝ := (cantorSetEquivNatToBool.symm t : ℝ)
  have hbC : b ∈ cantorSet := (cantorSetEquivNatToBool.symm t).2
  have hab : a < b := by
    rw [← hs_tern]
    change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) <
      Real.ofDigits (fun i ↦ cond (t i) (2 : Fin 3) 0)
    refine Real.ofDigits_lt_ofDigits_of_add_one_lt (n := m) (fun i hi ↦ ?_) ?_
    · dsimp [t]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]
    · dsimp [t]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl m h), hsm_false, decide_eq_true rfl]
      decide
  have hxb : x < b := by
    by_contra hbx; push Not at hbx; linarith [hgap b hbC hbx]
  have hfunc_ab : TauCeti.cantorFunction a = TauCeti.cantorFunction b := by
    rw [TauCeti.cantorFunction_of_mem_cantorSet haC, TauCeti.cantorFunction_of_mem_cantorSet hbC]
    have hsa : cantorSetEquivNatToBool ⟨a, haC⟩ = s := rfl
    have htb : cantorSetEquivNatToBool ⟨b, hbC⟩ = t :=
      Equiv.apply_symm_apply cantorSetEquivNatToBool t
    rw [hsa, htb]
    change Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) =
      Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0)
    rw [Real.ofDigits_eq_sum_add_ofDigits _ (m + 1),
      Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) (m + 1)]
    have hsum_m : ∑ i ∈ Finset.range m,
        Real.ofDigitsTerm (fun i ↦ cond (s i) (1 : Fin 2) 0) i =
        ∑ i ∈ Finset.range m,
        Real.ofDigitsTerm (fun i ↦ cond (t i) (1 : Fin 2) 0) i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      simp [Real.ofDigitsTerm, t, him]
    have htail_s : (fun i ↦ cond (s (i + (m + 1))) (1 : Fin 2) 0) = fun _ ↦ Fin.last 1 :=
      funext fun i ↦ by simp [hsm_after _ (show m < i + (m + 1) by omega)]
    have htail_t : (fun i ↦ cond (t (i + (m + 1))) (1 : Fin 2) 0) = fun _ ↦ 0 :=
      funext fun i ↦ by
        dsimp [t]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
        simp [show i + (m + 1) ≠ m by omega]
    have htm : t m = true := by
      dsimp [t]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl m h)]
      exact decide_eq_true rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_m, htail_s, htail_t,
      Real.ofDigits_const_last_eq_one, Real.ofDigits_const_zero]
    simp only [Real.ofDigitsTerm, hsm_false, htm, Bool.cond_false, Bool.cond_true,
      Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_one, mul_zero, add_zero]
    rw [pow_succ, mul_inv, mul_comm]; ring
  exact ⟨b, hbC, hxb, (hfunc_ax.trans hfunc_ab).ge⟩

private lemma cantorFunction_one_sub_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    TauCeti.cantorFunction (1 - x) = 1 - TauCeti.cantorFunction x := by
  refine le_antisymm (by simpa [sub_sub_cancel] using cantorFunction_le_one_sub (x := 1 - x)) ?_
  by_cases hxC : x ∈ cantorSet
  · exact (cantorFunction_one_sub_of_mem_cantorSet hxC).ge
  have hx0' : 0 < x := lt_of_le_of_ne hx0 fun h ↦ hxC (h ▸ zero_mem_cantorSet)
  have h1C : (1 : ℝ) ∈ cantorSet := by
    have hmem := (cantorSetEquivNatToBool.symm (fun _ : ℕ ↦ true)).2
    have hval : (cantorSetEquivNatToBool.symm (fun _ : ℕ ↦ true) : ℝ) = 1 := by
      have h0 : (cantorSetEquivNatToBool.symm (fun _ : ℕ ↦ false) : ℝ) = 0 :=
        Real.ofDigits_const_zero
      simpa [h0] using cantorSetEquiv_symm_not (fun _ : ℕ ↦ false)
    rwa [hval] at hmem
  have hx1' : x < 1 := lt_of_le_of_ne hx1 fun h ↦ hxC (h.symm ▸ h1C)
  obtain ⟨b, hbC, hxb, hfb⟩ := exists_cantorSet_gt_cantorFunction_le hx0' hx1' hxC
  calc 1 - TauCeti.cantorFunction x ≤ 1 - TauCeti.cantorFunction b := sub_le_sub_left hfb 1
    _ = TauCeti.cantorFunction (1 - b) := (cantorFunction_one_sub_of_mem_cantorSet hbC).symm
    _ ≤ TauCeti.cantorFunction (1 - x) := TauCeti.monotone_cantorFunction (by linarith)

private lemma lt_cantorFunction_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 1 / 2) :
    x < TauCeti.cantorFunction x := by
  by_cases hxC : x ∈ cantorSet
  · exact lt_cantorFunction_of_mem_cantorSet_Ioo hxC hx0 hx2
  obtain ⟨b, hbC, hxb, hfb⟩ := exists_cantorSet_gt_cantorFunction_le hx0 (by linarith) hxC
  by_cases hb2 : b < 1 / 2
  · exact (hxb.trans (lt_cantorFunction_of_mem_cantorSet_Ioo hbC (hx0.trans hxb) hb2)).trans_le hfb
  · push Not at hb2
    have hhalf : (1 / 2 : ℝ) ≤ TauCeti.cantorFunction b :=
      cantorFunction_one_third ▸ TauCeti.monotone_cantorFunction (by linarith)
    exact (hx2.trans_le hhalf).trans_le hfb

/-- On `[0, 1]`, the fixed points of the devil's staircase are precisely `0`, `1 / 2`, and `1`. -/
theorem cantorStaircaseUnit_eq_self_iff (t : unitInterval) :
    cantorStaircaseUnit t = t ↔ t ∈ ({0, halfUnit, 1} : Set unitInterval) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : TauCeti.cantorFunction t = (t : ℝ) := congrArg Subtype.val h
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
    · exact Or.inl (Subtype.ext (show (t : ℝ) = ((0 : unitInterval) : ℝ) by simpa using ht0.symm))
    rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
    · exact False.elim ((lt_cantorFunction_of_Ioo ht0 hlt).ne' hval)
    · exact Or.inr (Or.inl (Subtype.ext heq))
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with ht1 | ht1
    · exact Or.inr (Or.inr
        (Subtype.ext (show (t : ℝ) = ((1 : unitInterval) : ℝ) by simpa using ht1)))
    · have ht1' : (t : ℝ) < 1 := ht1
      have hsymm0 : (0 : ℝ) < (unitInterval.symm t : ℝ) := by
        rw [unitInterval.coe_symm_eq]; linarith
      have hsymm2 : (unitInterval.symm t : ℝ) < 1 / 2 := by
        rw [unitInterval.coe_symm_eq]; linarith
      have hlt' := lt_cantorFunction_of_Ioo hsymm0 hsymm2
      rw [unitInterval.coe_symm_eq,
        cantorFunction_one_sub_of_mem_Icc ht0.le ht1'.le] at hlt'; linarith
  · rcases h with rfl | rfl | rfl
    · exact Subtype.ext TauCeti.cantorFunction_zero
    · exact Subtype.ext (cantorFunction_eq_half_of_mem_Icc (by norm_num) (by norm_num))
    · exact Subtype.ext TauCeti.cantorFunction_one

/-- For the devil's staircase correspondence $F(t) = \{t, f(t)\}$, $F(t) = \{t\}$ if and only if
$t \in \{0, 1/2, 1\}$. -/
theorem cantorStaircaseCorrespondence_eq_singleton_iff (t : unitInterval) :
    cantorStaircaseCorrespondence t = {t} ↔ t ∈ ({0, halfUnit, 1} : Set unitInterval) := by
  rw [← cantorStaircaseUnit_eq_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : cantorStaircaseUnit t ∈ ({t} : Set unitInterval) :=
      h ▸ mem_cantorStaircaseCorrespondence_iff.mpr (Or.inr rfl)
    exact mem_singleton_iff.mp hmem
  · ext s; simp [h]

/-- For every $t \in [1/3, 2/3]$, the devil's staircase takes the constant value `1 / 2`. -/
theorem cantorStaircaseUnit_eq_half_of_mem_Icc {t : unitInterval}
    (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) :
    cantorStaircaseUnit t = halfUnit :=
  Subtype.ext (cantorFunction_eq_half_of_mem_Icc ht1 ht2)

/-- For $t \in [1/3, 2/3]$, the orbit set of the devil's staircase correspondence
$F(t) = \{t, f(t)\}$ consists of the sequences $(t, \ldots, t, 1/2, 1/2, \ldots)$ together with
the constant sequence $(t, t, \ldots)$. -/
theorem orbitSet_cantorStaircaseCorrespondence_of_mem_Icc {t : unitInterval}
    (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) :
    orbitSet cantorStaircaseCorrespondence t =
      (Set.range fun n : ℕ ↦ fun i : ℕ ↦ if i ≤ n then t else halfUnit) ∪
        {fun _ : ℕ ↦ t} := by
  have hft : cantorStaircaseUnit t = halfUnit := cantorStaircaseUnit_eq_half_of_mem_Icc ht1 ht2
  have hfhalf : cantorStaircaseUnit halfUnit = halfUnit :=
    cantorStaircaseUnit_eq_half_of_mem_Icc (by norm_num) (by norm_num)
  ext x
  simp only [mem_orbitSet_iff, mem_union, mem_range, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hall : ∀ i : ℕ, x i = t
    · exact Or.inr (funext hall)
    · push Not at hall
      let m := Nat.find hall
      have hxm_ne : x m ≠ t := Nat.find_spec hall
      have hm_ne_zero : m ≠ 0 := fun hm0 ↦ hxm_ne (hm0 ▸ hx0)
      obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
      have hxn_ne : x (n + 1) ≠ t := by
        change x n.succ ≠ t; rw [← hn_eq]; exact hxm_ne
      have hle_n : ∀ i : ℕ, i ≤ n → x i = t := by
        intro i hi
        have hlt_m : i < m := by rw [hn_eq]; exact Nat.lt_succ_of_le hi
        exact not_not.mp (Nat.find_min hall hlt_m)
      have hxn1 : x (n + 1) = halfUnit := by
        have hmem := mem_cantorStaircaseCorrespondence_iff.mp (hstep n)
        rw [hle_n n le_rfl, hft] at hmem
        exact hmem.resolve_left hxn_ne
      have hgt_n : ∀ j : ℕ, n + 1 ≤ j → x j = halfUnit := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => simpa using hxn1
        | succ d ih =>
          have hmem := mem_cantorStaircaseCorrespondence_iff.mp (hstep (n + 1 + d))
          rw [ih (Nat.le_add_right _ _), hfhalf, or_self] at hmem
          simpa [Nat.add_assoc] using hmem
      refine Or.inl ⟨n, funext fun i ↦ ?_⟩
      by_cases hin : i ≤ n
      · simp [hin, hle_n i hin]
      · simp [hin, hgt_n i (Nat.succ_le_of_lt (Nat.not_le.mp hin))]
  · rcases h with ⟨n, rfl⟩ | rfl
    · refine ⟨by simp, fun i ↦ ?_⟩
      rw [mem_cantorStaircaseCorrespondence_iff]
      by_cases hin : i ≤ n
      · by_cases hi1n : i + 1 ≤ n <;> simp [hin, hi1n, hft]
      · have hi1n : ¬ (i + 1 ≤ n) := fun h ↦ hin (Nat.le_of_succ_le h)
        simp [hin, hi1n, hfhalf]
    · refine ⟨rfl, fun _ ↦ mem_cantorStaircaseCorrespondence_iff.mpr (Or.inl rfl)⟩

/-- For every $t \in [1/3, 2/3]$, the orbit set of the devil's staircase correspondence is
countable. -/
theorem countable_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc {t : unitInterval}
    (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) :
    (orbitSet cantorStaircaseCorrespondence t).Countable := by
  rw [orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2]
  exact (Set.countable_range _).union (Set.countable_singleton _)

/-- For $t \in [1/3, 2/3] \setminus \{1/2\}$, the orbit set of the devil's staircase correspondence
is countably infinite. -/
theorem infinite_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc_ne_half {t : unitInterval}
    (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) (ht_half : t ≠ halfUnit) :
    (orbitSet cantorStaircaseCorrespondence t).Infinite := by
  rw [orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2]
  refine Set.Infinite.mono Set.subset_union_left (Set.infinite_range_of_injective fun m n hmn ↦ ?_)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hval := congrFun hmn (m + 1)
    simp only [Nat.not_le_of_gt (Nat.lt_succ_self m), ↓reduceIte,
      Nat.succ_le_of_lt hlt] at hval
    exact ht_half hval.symm
  · have hval := congrFun hmn (n + 1)
    simp only [Nat.succ_le_of_lt hgt, ↓reduceIte,
      Nat.not_le_of_gt (Nat.lt_succ_self n)] at hval
    exact ht_half hval

/-- For $t \in [1/3, 2/3] \setminus \{1/2\}$, the orbit set of the devil's staircase correspondence
has isolated points (for instance `(t, 1/2, 1/2, ...)`). -/
theorem not_perfectSpace_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc_ne_half
    {t : unitInterval} (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) (ht_half : t ≠ halfUnit) :
    ¬ PerfectSpace ↥(orbitSet cantorStaircaseCorrespondence t) := by
  intro hperf
  let x₀ : ℕ → unitInterval := fun i ↦ if i ≤ 0 then t else halfUnit
  have hx₀ : x₀ ∈ orbitSet cantorStaircaseCorrespondence t := by
    rw [orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2]
    exact Or.inl ⟨0, rfl⟩
  let U : Set (ℕ → unitInterval) := {y : ℕ → unitInterval | y 1 ≠ t}
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl.preimage (continuous_apply 1)
  have hx₀U : x₀ ∈ U := by simp [U, x₀, ht_half.symm]
  have hsing : ((↑) : ↥(orbitSet cantorStaircaseCorrespondence t) → ℕ → unitInterval) ⁻¹' U =
      {⟨x₀, hx₀⟩} := by
    ext ⟨y, hy⟩
    simp only [mem_preimage, U, mem_ofPred_eq, mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun hy1 ↦ ?_, fun hy_eq ↦ hy_eq ▸ hx₀U⟩
    rw [orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2] at hy
    rcases hy with ⟨n, rfl⟩ | rfl
    · cases n with | zero => rfl | succ n => simp at hy1
    · exact False.elim (hy1 rfl)
  have hopen_sing : IsOpen ({⟨x₀, hx₀⟩} : Set ↥(orbitSet cantorStaircaseCorrespondence t)) := by
    rw [← hsing]; exact hU_open.preimage continuous_subtype_val
  exact (perfectSpace_iff_forall_not_isolated.mp hperf ⟨x₀, hx₀⟩).ne
    ((isOpen_singleton_iff_punctured_nhds _).mp hopen_sing)

/-- For $t \in [1/3, 2/3]$, $\mathcal{O}_F(t)$ under the devil's staircase correspondence
$F(t) = \{t, f(t)\}$ is not a Cantor set. -/
theorem not_isCantorSet_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc
    {t : unitInterval} (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) :
    ¬ Descriptive.IsCantorSet (orbitSet cantorStaircaseCorrespondence t) :=
  fun hC ↦ hC.not_countable (countable_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2)

/-- For $t \in [1/3, 2/3]$, $\mathcal{O}_F(t)$ under the devil's staircase correspondence
is not homeomorphic to `cantorSet`. -/
theorem not_nonempty_orbitSet_cantorStaircaseCorrespondence_homeomorph_cantorSet
    {t : unitInterval} (ht1 : (1 / 3 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2 / 3) :
    ¬ Nonempty (↥(orbitSet cantorStaircaseCorrespondence t) ≃ₜ cantorSet) := by
  rintro ⟨e⟩
  exact not_isCantorSet_orbitSet_cantorStaircaseCorrespondence_of_mem_Icc ht1 ht2
    (Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨e.trans cantorSetHomeomorphNatToBool⟩)

end ReflectionAndDevilsStaircase

end Papers.arxiv_2507_12272
