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
public import Papers.arxiv_2507_12272.Semicontinuity
public import Papers.arxiv_2507_12272.HarmonicFan
public import PaperLib.Topology.Connected.Decomposability
public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.InfiniteDimensionalManifolds.KellerTheorem
import PaperLib.Topology.Connected.Composant
import PaperLib.Topology.Homeomorph.CompactOpen
import PaperLib.Topology.Homeomorph.Effros
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Orbit Sets of Jones' Set Function $\mathcal{T}$

This module formalizes the Jones set-function examples and remarks in Section 4
(`\label{MoreOrbits}`) of `arXiv:2507.12272` under standard Lean axioms plus the allowlisted
`PaperLib` megatheorem `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph` (via
`KellerTheorem` in Example 4.8):
- Aposyndetic continua (`\label{MoreOrbits}`): $\mathcal{T}(\{x\}) = \{x\}$ and singleton
  orbit sets $\mathcal{O}_T(x) = \{(x, x, \ldots)\}$.
- Remark 4.7: for an indecomposable Hausdorff continuum $X$, every proper subcontinuum has empty
  interior (`TopologicalSpace.IsIndecomposable.interior_eq_empty`), $\mathcal{T}(\{x\}) = X$,
  and $\mathcal{O}_T(x) \cong X^{\mathbb{N}}$.
- Example 4.8 (building on `HarmonicFan`): for the harmonic fan $X = \bigcup_{i=0}^\infty
  \overline{oa_i}$, identification of $\mathcal{O}_T(o)$ and homeomorphism
  $\mathcal{O}_T(o) \cong [0, 1]^{\mathbb{N}}$ via Keller's theorem
  (`TopologicalSpace.nonempty_homeomorph_hilbertCube_of_compact_convex`).
- Example 4.9 (`\label{Xhomogcont}`): Effros open-evaluation and Zorn proof that on any
  decomposable homogeneous metric continuum $X$, $z \in \mathcal{T}(\{x\})$ implies
  $\mathcal{T}(\{z\}) = \mathcal{T}(\{x\})$, $T^2(x) = T(x)$, and $\mathcal{O}_T(x)$
  decomposes as the continuum $\{x\} \times \prod_{n=1}^\infty \mathcal{T}(\{x\})$.

## Main declarations

- Aposyndetic & indecomposable cases: `jonesT_singleton_eq_of_isAposyndetic`,
  `orbitSet_jonesT_of_isAposyndetic`, `jonesT_singleton_eq_univ_of_isIndecomposable`,
  `nonempty_orbitSet_jonesT_homeomorph_of_isIndecomposable`.
- Harmonic fan orbits (Example 4.8): `orbitSet_jonesT_harmonicFanOrigin`,
  `nonempty_orbitSet_jonesT_harmonicFanOrigin_homeomorph`.
- Decomposable homogeneous continua (Example 4.9): `jonesT_image_homeomorph`,
  `jonesT_singleton_image_homeomorph`, `mem_interior_of_mem_jonesT_singleton`,
  `jonesT_singleton_trans`, `jonesT_singleton_eq_of_mem_jonesT`, `jonesT_singleton_symm`,
  `jonesT_singleton_eq_of_not_disjoint`, `setMapIter_jonesNonemptyCompact_two`,
  `orbitSet_jonesT_eq_prod`, `isContinuum_orbitSet_jonesT`.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`): aposyndetic remark, Remark 4.7,
  Example 4.8, and Example 4.9 (`\label{Xhomogcont}`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology
open scoped PiCountable

section AposyndeticAndIndecomposable

/-- On an aposyndetic continuum `X`, $\mathcal{T}(\{x\}) = \{x\}$ for every $x \in X$. -/
theorem jonesT_singleton_eq_of_isAposyndetic {X : Type*} [TopologicalSpace X]
    (hapo : IsAposyndetic X) (x : X) :
    jonesT ({x} : Set X) = {x} := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_singleton_iff]
    by_contra hyx
    obtain ⟨W, hW, hyW, hxW⟩ := (isAposyndetic_iff.mp hapo).2.2 y x (Ne.symm hyx)
    obtain ⟨z, hzW, hzx⟩ := mem_jonesT_iff.mp hy W hW hyW
    rw [mem_singleton_iff] at hzx
    exact hxW (hzx ▸ hzW)
  · intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact mem_jonesT_iff.mpr fun W _ hxW ↦ ⟨y, interior_subset hxW, mem_singleton y⟩

/-- For an aposyndetic continuum `X` and $T(x) = \mathcal{T}(\{x\})$, the orbit set
$\mathcal{O}_T(x)$ is the singleton $\{(x, x, \ldots)\}$ for every $x \in X$. -/
theorem orbitSet_jonesT_of_isAposyndetic {X : Type*} [TopologicalSpace X]
    (hapo : IsAposyndetic X) (x : X) :
    orbitSet (fun z : X ↦ jonesT ({z} : Set X)) x = {fun _ : ℕ ↦ x} := by
  ext y
  simp only [mem_orbitSet_iff, jonesT_singleton_eq_of_isAposyndetic hapo, mem_singleton_iff]
  refine ⟨fun ⟨hy0, hstep⟩ ↦ funext fun n ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ rfl⟩⟩
  induction n with
  | zero => exact hy0
  | succ n ih => exact (hstep n).trans ih

/-- Remark 4.7: On an indecomposable Hausdorff continuum `X`, $\mathcal{T}(\{x\}) = X$ for every
$x \in X$. -/
theorem jonesT_singleton_eq_univ_of_isIndecomposable {X : Type*} [TopologicalSpace X] [T2Space X]
    (hind : TopologicalSpace.IsIndecomposable X) (x : X) :
    jonesT ({x} : Set X) = Set.univ := by
  ext y
  simp only [mem_jonesT_iff, mem_univ, iff_true]
  intro W hW hyW
  have hW_univ : W = Set.univ := by
    by_contra hne
    have hempty := hind.interior_eq_empty hW hne
    rw [hempty] at hyW
    exact hyW
  rw [hW_univ]
  exact ⟨x, mem_univ x, mem_singleton x⟩

/-- Remark 4.7: For an indecomposable Hausdorff continuum `X` and $T(x) = \mathcal{T}(\{x\})$,
the orbit set $\mathcal{O}_T(x)$ is homeomorphic to $X^{\mathbb{N}}$ for every $x \in X$. -/
theorem nonempty_orbitSet_jonesT_homeomorph_of_isIndecomposable {X : Type*} [TopologicalSpace X]
    [T2Space X] (hind : TopologicalSpace.IsIndecomposable X) (x : X) :
    Nonempty (↥(orbitSet (fun z : X ↦ jonesT ({z} : Set X)) x) ≃ₜ (ℕ → X)) := by
  have horb : orbitSet (fun z : X ↦ jonesT ({z} : Set X)) x = {y : ℕ → X | y 0 = x} := by
    ext y
    simp [mem_orbitSet_iff, jonesT_singleton_eq_univ_of_isIndecomposable hind]
  rw [horb]
  let invO : (ℕ → X) → ↥{y : ℕ → X | y 0 = x} := fun s ↦ ⟨fun n ↦ Nat.casesOn n x s, rfl⟩
  refine ⟨{
    toFun := fun y n ↦ y.1 (n + 1)
    invFun := invO
    left_inv := fun y ↦ Subtype.ext <| funext fun | 0 => y.2.symm | _ + 1 => rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_pi fun n ↦
      (continuous_apply (n + 1)).comp continuous_subtype_val
    continuous_invFun := Continuous.subtype_mk
      (continuous_pi fun | 0 => continuous_const | n + 1 => continuous_apply n) _
  }⟩

end AposyndeticAndIndecomposable

section HarmonicFanOrbits

/-- Example 4.8: For the harmonic fan $X$ and $T(x) = \mathcal{T}(\{x\})$, the orbit set at the
apex $o = (0, 0)$ is $\mathcal{O}_T(o) = \{x \in X^{\mathbb{N}} : x_0 = o \text{ and }
x_{n+1} \in \overline{x_n a_0} \text{ for all } n \in \mathbb{N}\}$. -/
theorem orbitSet_jonesT_harmonicFanOrigin :
    orbitSet (fun z : ↥harmonicFan ↦ (jonesNonemptyCompact z : Set ↥harmonicFan))
        harmonicFanOrigin =
      {x : ℕ → ↥harmonicFan | x 0 = harmonicFanOrigin ∧
        ∀ n : ℕ, (x (n + 1)).1 ∈ segment ℝ (x n).1 (harmonicFanTip 0)} := by
  have hseg_snd : ∀ {u v : ℝ × ℝ}, u.2 = 0 → v ∈ segment ℝ u (harmonicFanTip 0) → v.2 = 0 := by
    rintro u v hu hv
    rw [harmonicFanTip_zero, segment_eq_image] at hv
    obtain ⟨t, -, rfl⟩ := hv
    simp [hu]
  ext x
  simp only [mem_orbitSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ ⟨hx0, fun n ↦ ?_⟩, fun ⟨hx0, hseg⟩ ↦ ⟨hx0, fun n ↦ ?_⟩⟩
  · have hxn2 : ∀ m : ℕ, (x m).1.2 = 0 := by
      intro m
      induction m with
      | zero => simp [hx0]
      | succ m ih =>
        have h := hstep m
        rw [coe_jonesNonemptyCompact, jonesT_singleton_harmonicFan,
          ite_eq_left_iff.mpr (fun hne ↦ absurd ih hne)] at h
        exact hseg_snd ih h
    have h := hstep n
    rwa [coe_jonesNonemptyCompact, jonesT_singleton_harmonicFan,
      ite_eq_left_iff.mpr (fun hne ↦ absurd (hxn2 n) hne)] at h
  · have hxn2 : ∀ m : ℕ, (x m).1.2 = 0 := by
      intro m
      induction m with
      | zero => simp [hx0]
      | succ m ih => exact hseg_snd ih (hseg m)
    rw [coe_jonesNonemptyCompact, jonesT_singleton_harmonicFan,
      ite_eq_left_iff.mpr (fun hne ↦ absurd (hxn2 n) hne)]
    exact hseg n

/-- Example 4.8: For the harmonic fan $X$, $\mathcal{O}_T(o)$ is homeomorphic to the Hilbert cube
$[0, 1]^{\mathbb{N}}$. -/
theorem nonempty_orbitSet_jonesT_harmonicFanOrigin_homeomorph :
    Nonempty (↥(orbitSet (fun z : ↥harmonicFan ↦ (jonesNonemptyCompact z : Set ↥harmonicFan))
      harmonicFanOrigin) ≃ₜ TopologicalSpace.HilbertCube) := by
  let K : Set (ℕ → ℝ) :=
    {t : ℕ → ℝ | t 0 = 0 ∧ (∀ n : ℕ, t n ≤ t (n + 1)) ∧ (∀ n : ℕ, t n ≤ 1)}
  have hK_nonneg : ∀ t ∈ K, ∀ n : ℕ, 0 ≤ t n := by
    intro t ht n
    induction n with
    | zero => exact ht.1.ge
    | succ n ih => exact ih.trans (ht.2.1 n)
  have hK_closed : IsClosed K := by
    have h2 : {t : ℕ → ℝ | ∀ n : ℕ, t n ≤ t (n + 1)} =
        ⋂ n : ℕ, {t : ℕ → ℝ | t n ≤ t (n + 1)} := by ext; simp
    have h3 : {t : ℕ → ℝ | ∀ n : ℕ, t n ≤ 1} = ⋂ n : ℕ, {t : ℕ → ℝ | t n ≤ 1} := by ext; simp
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((h2 ▸ isClosed_iInter fun n ↦
          isClosed_le (continuous_apply n) (continuous_apply (n + 1))).inter
       (h3 ▸ isClosed_iInter fun n ↦ isClosed_le (continuous_apply n) continuous_const))
  have hK_comp : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hK_closed
      fun t ht n _ ↦ ⟨hK_nonneg t ht n, ht.2.2 n⟩
  have hK_conv : Convex ℝ K := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    refine ⟨by simp [ht₁.1, ht₂.1], fun n ↦ ?_, fun n ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ht₁.2.1 n) ha)
        (mul_le_mul_of_nonneg_left (ht₂.2.1 n) hb)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * t₁ n + b * t₂ n ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (ht₁.2.2 n) ha)
              (mul_le_mul_of_nonneg_left (ht₂.2.2 n) hb)
        _ = 1 := by linarith
  have : TopologicalSpace.MetrizableSpace ↥K := by
    let : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
    exact inferInstance
  have hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K) := by
    intro hfin
    have h0 : (0 : ℕ → ℝ) ∈ K := ⟨rfl, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    let v : ℕ → ℕ → ℝ := fun k n ↦ if k + 1 ≤ n then 1 else 0
    have hv_mem : ∀ k : ℕ, v k ∈ K := fun k ↦ by
      refine ⟨by simp [v], fun n ↦ ?_, fun n ↦ ?_⟩
      · dsimp [v]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
      · dsimp [v]; split_ifs <;> first | exact le_rfl | exact zero_le_one
    let w : ℕ → vectorSpan ℝ K := fun k ↦
      ⟨v k, by simpa using vsub_mem_vectorSpan ℝ (hv_mem k) h0⟩
    have hli : LinearIndependent ℝ w := by
      refine LinearIndependent.of_comp (vectorSpan ℝ K).subtype ?_
      rw [linearIndependent_iff']
      intro s c hc i his
      by_contra hci
      let s' : Finset ℕ := s.filter fun j ↦ c j ≠ 0
      have hs'_ne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
      let k : ℕ := s'.min' hs'_ne
      have hk_mem : k ∈ s' := Finset.min'_mem s' hs'_ne
      have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
      have heval : (∑ j ∈ s, c j • v j) (k + 1) = 0 := congrFun hc (k + 1)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at heval
      · simp only [Pi.smul_apply, smul_eq_mul, v, le_rfl, ↓reduceIte, mul_one] at heval
        exact hck heval
      · intro j hjs hjk
        by_cases hcj : c j = 0
        · simp [hcj]
        · have hj_s' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hcj⟩
          have hk_lt_j : k < j := lt_of_le_of_ne (Finset.min'_le s' j hj_s') hjk.symm
          have hnot : ¬ (j ≤ k) := by omega
          simp [v, hnot]
      · intro hk_not; exact absurd (Finset.mem_filter.mp hk_mem).1 hk_not
    exact Infinite.not_finite hli.finite
  obtain ⟨eQ⟩ := TopologicalSpace.nonempty_homeomorph_hilbertCube_of_compact_convex
    hK_comp hK_conv hK_inf
  have h_snd_zero : ∀ x : ↥(orbitSet
      (fun z : ↥harmonicFan ↦ (jonesNonemptyCompact z : Set ↥harmonicFan))
      harmonicFanOrigin), ∀ m : ℕ, (x.1 m).1.2 = 0 := by
    intro x m
    have hx : x.1 ∈ {y : ℕ → ↥harmonicFan | y 0 = harmonicFanOrigin ∧
        ∀ n : ℕ, (y (n + 1)).1 ∈ segment ℝ (y n).1 (harmonicFanTip 0)} :=
      orbitSet_jonesT_harmonicFanOrigin ▸ x.2
    induction m with
    | zero => simp [hx.1]
    | succ m ih => exact ((mem_segment_tip0_iff ih).mp (hx.2 m)).1
  let eK : ↥(orbitSet (fun z : ↥harmonicFan ↦ (jonesNonemptyCompact z : Set ↥harmonicFan))
      harmonicFanOrigin) ≃ₜ ↥K :=
    { toFun := fun x ↦
        ⟨fun n ↦ (x.1 n).1.1, by
          have hx : x.1 ∈ {y : ℕ → ↥harmonicFan | y 0 = harmonicFanOrigin ∧
              ∀ n : ℕ, (y (n + 1)).1 ∈ segment ℝ (y n).1 (harmonicFanTip 0)} :=
            orbitSet_jonesT_harmonicFanOrigin ▸ x.2
          refine ⟨by simp [hx.1],
            fun n ↦ ((mem_segment_tip0_iff (h_snd_zero x n)).mp (hx.2 n)).2,
            fun n ↦ (mem_harmonicFan_iff.mp (x.1 n).2).1.2⟩⟩
      invFun := fun t ↦
        ⟨fun n ↦ ⟨(t.1 n, 0), mem_harmonicFan_iff.mpr
            ⟨⟨hK_nonneg t.1 t.2 n, t.2.2.2 n⟩, Or.inl rfl⟩⟩, by
          rw [orbitSet_jonesT_harmonicFanOrigin]
          exact ⟨Subtype.ext (Prod.ext (by simp [t.2.1]) (by simp)),
            fun n ↦ (mem_segment_tip0_iff rfl).mpr ⟨rfl, t.2.2.1 n⟩⟩⟩
      left_inv := fun x ↦
        Subtype.ext <| funext fun n ↦ Subtype.ext (Prod.ext rfl (h_snd_zero x n).symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun n ↦
          (continuous_fst.comp continuous_subtype_val).comp
            ((continuous_apply n).comp continuous_subtype_val)) fun _ ↦ _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun n ↦ Continuous.subtype_mk
          (((continuous_apply n).comp continuous_subtype_val).prodMk continuous_const) fun _ ↦ _)
        fun _ ↦ _ }
  exact ⟨eK.trans eQ⟩

end HarmonicFanOrbits

section DecomposableHomogeneous

/-- Every point $x$ belongs to $\mathcal{T}(\{x\})$. -/
private lemma mem_jonesT_singleton_self {X : Type*} [TopologicalSpace X] (x : X) :
    x ∈ jonesT ({x} : Set X) :=
  mem_jonesT_iff.mpr fun _ _ hxW ↦ ⟨x, interior_subset hxW, mem_singleton x⟩

/-- Jones' set function $\mathcal{T}$ commutes with homeomorphisms:
$\mathcal{T}(e(A)) = e(\mathcal{T}(A))$. -/
theorem jonesT_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) :
    jonesT (e '' A) = e '' jonesT A := by
  ext y
  rw [e.image_eq_preimage_symm (s := jonesT A), mem_preimage, mem_jonesT_iff, mem_jonesT_iff]
  refine ⟨fun hy W hW hyW ↦ ?_, fun hy W hW hyW ↦ ?_⟩
  · obtain ⟨u, huW, huA⟩ := hy (e '' W) (hW.image e.continuous.continuousOn)
      (e.image_interior W ▸ ⟨e.symm y, hyW, e.apply_symm_apply y⟩)
    obtain ⟨w, hwW, hwu⟩ := huW
    obtain ⟨a, haA, hau⟩ := huA
    exact ⟨w, hwW, (e.injective (hwu.trans hau.symm)).symm ▸ haA⟩
  · obtain ⟨a, haW, haA⟩ := hy (e.symm '' W) (hW.image e.symm.continuous.continuousOn)
      (e.symm.image_interior W ▸ ⟨y, hyW, rfl⟩)
    obtain ⟨w, hwW, hwa⟩ := haW
    exact ⟨w, hwW, a, haA, by rw [← hwa, e.apply_symm_apply]⟩

/-- For every homeomorphism $e : X \simeqₜ Y$ and $x \in X$,
$e(\mathcal{T}(\{x\})) = \mathcal{T}(\{e(x)\})$. -/
theorem jonesT_singleton_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    e '' jonesT ({x} : Set X) = jonesT ({e x} : Set Y) := by
  rw [← jonesT_image_homeomorph, image_singleton]

/-- On a compact, Hausdorff, second-countable, homogeneous space `X`, if $z \in \mathcal{T}(\{x\})$
and $z \in \mathrm{Int}(W)$ for a continuum $W \subseteq X$, then $x \in \mathrm{Int}(W)$. -/
theorem mem_interior_of_mem_jonesT_singleton {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [TopologicalSpace.IsTopologicallyHomogeneous X]
    {x z : X} {W : Set X} (hW : TopologicalSpace.IsContinuum W)
    (hz : z ∈ jonesT ({x} : Set X)) (hzW : z ∈ interior W) :
    x ∈ interior W := by
  by_contra hxW
  let N : Set (X ≃ₜ X) := {h : X ≃ₜ X | MapsTo h {z} (interior W)}
  have hN_open : IsOpen N := Homeomorph.isOpen_setOf_mapsTo isCompact_singleton isOpen_interior
  have hrefl : Homeomorph.refl X ∈ N := fun _ hu ↦ (mem_singleton_iff.mp hu) ▸ hzW
  let U : Set X := (fun h : X ≃ₜ X ↦ h x) '' N
  have hU_open : IsOpen U := Homeomorph.isOpenMap_eval_of_compact_t2_secondCountable x N hN_open
  have hxU : x ∈ U := ⟨Homeomorph.refl X, hrefl, rfl⟩
  have hnot_sub : ¬ (U ⊆ W) := fun hUW ↦ hxW (interior_maximal hUW hU_open hxU)
  obtain ⟨y', hy'U, hy'W⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨h, hhN, hfx⟩ := hy'U
  let W' : Set X := h.symm '' W
  have hW'_cont : TopologicalSpace.IsContinuum W' := hW.image h.symm.continuous.continuousOn
  have hzW' : z ∈ interior W' := by
    rw [show W' = h.symm '' W from rfl, ← h.symm.image_interior]
    exact ⟨h z, hhN (mem_singleton z), h.symm_apply_apply z⟩
  obtain ⟨u, huW', hux⟩ := mem_jonesT_iff.mp hz W' hW'_cont hzW'
  obtain ⟨w, hwW, hwx⟩ := mem_singleton_iff.mp hux ▸ huW'
  have hy'w : y' = w := by dsimp only at hfx; rw [← hfx, ← hwx, h.apply_symm_apply]
  exact hy'W (hy'w ▸ hwW)

/-- On a compact, Hausdorff, second-countable, homogeneous space `X`, the relation
$z \in \mathcal{T}(\{x\})$ is transitive. -/
theorem jonesT_singleton_trans {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TopologicalSpace.IsTopologicallyHomogeneous X] {x y z : X}
    (hzy : z ∈ jonesT ({y} : Set X)) (hyx : y ∈ jonesT ({x} : Set X)) :
    z ∈ jonesT ({x} : Set X) :=
  mem_jonesT_iff.mpr fun W hW hzW ↦
    mem_jonesT_iff.mp hyx W hW (mem_interior_of_mem_jonesT_singleton hW hzy hzW)

/-- Example 4.9 (`\label{Xhomogcont}`): On a decomposable homogeneous metric continuum `X`,
$z \in \mathcal{T}(\{x\}) \implies \mathcal{T}(\{z\}) = \mathcal{T}(\{x\})$. -/
theorem jonesT_singleton_eq_of_mem_jonesT {X : Type*} [MetricSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    {x z : X} (hz : z ∈ jonesT ({x} : Set X)) :
    jonesT ({z} : Set X) = jonesT ({x} : Set X) := by
  have : CompactSpace X := hdecomp.compactSpace
  have : ConnectedSpace X := hdecomp.connectedSpace
  have hsub : ∀ {a b : X}, b ∈ jonesT ({a} : Set X) →
      jonesT ({b} : Set X) ⊆ jonesT ({a} : Set X) :=
    fun hab _ hwb ↦ jonesT_singleton_trans hwb hab
  let F : Set (Set X) := {S : Set X | ∃ y : X, S = jonesT ({y} : Set X)}
  obtain ⟨M, hM_min⟩ := zorn_superset F fun c hcF hc_chain ↦ by
    by_cases hc_ne : c.Nonempty
    · have : Nonempty ↑c := hc_ne.to_subtype
      have hc_dir : DirectedOn (fun x1 x2 ↦ x1 ⊇ x2) c := fun a ha b hb ↦ by
        rcases hc_chain.total ha hb with hab | hba
        · exact ⟨a, ha, Subset.rfl, hab⟩
        · exact ⟨b, hb, hba, Subset.rfl⟩
      have hne_c : ∀ U ∈ c, U.Nonempty := fun U hU ↦ by
        obtain ⟨y, rfl⟩ := hcF hU; exact nonempty_jonesT_singleton y
      have hcl_c : ∀ U ∈ c, IsClosed U := fun U hU ↦ by
        obtain ⟨y, rfl⟩ := hcF hU; exact isClosed_jonesT_singleton y
      have hcp_c : ∀ U ∈ c, IsCompact U := fun U hU ↦ (hcl_c U hU).isCompact
      obtain ⟨w, hw⟩ :=
        IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hc_dir hne_c hcp_c hcl_c
      refine ⟨jonesT ({w} : Set X), ⟨w, rfl⟩, fun S hS ↦ ?_⟩
      obtain ⟨y, rfl⟩ := hcF hS
      exact hsub (hw (jonesT ({y} : Set X)) hS)
    · exact ⟨jonesT ({x} : Set X), ⟨x, rfl⟩, fun S hS ↦ absurd ⟨S, hS⟩ hc_ne⟩
  obtain ⟨y₀, rfl⟩ := hM_min.prop
  obtain ⟨h, hh⟩ := TopologicalSpace.IsTopologicallyHomogeneous.exists_homeomorph_apply_eq y₀ x
  have hsub_zx : jonesT ({z} : Set X) ⊆ jonesT ({x} : Set X) := hsub hz
  have hsub_M : jonesT ({h.symm z} : Set X) ⊆ jonesT ({y₀} : Set X) := by
    rw [← jonesT_singleton_image_homeomorph h.symm z,
      show jonesT ({y₀} : Set X) = jonesT ({h.symm x} : Set X) by rw [← hh, h.symm_apply_apply],
      ← jonesT_singleton_image_homeomorph h.symm x]
    exact image_mono hsub_zx
  have hM_le : jonesT ({y₀} : Set X) ⊆ jonesT ({h.symm z} : Set X) :=
    hM_min.le_of_le ⟨h.symm z, rfl⟩ hsub_M
  have hsub_xz : jonesT ({x} : Set X) ⊆ jonesT ({z} : Set X) := by
    rw [← hh, ← jonesT_singleton_image_homeomorph h y₀,
      show jonesT ({z} : Set X) = jonesT ({h (h.symm z)} : Set X) by rw [h.apply_symm_apply],
      ← jonesT_singleton_image_homeomorph h (h.symm z)]
    exact image_mono hM_le
  exact Subset.antisymm hsub_zx hsub_xz

/-- Example 4.9 (`\label{Xhomogcont}`): On a decomposable homogeneous metric continuum `X`,
$x \in \mathcal{T}(\{z\}) \iff z \in \mathcal{T}(\{x\})$. -/
theorem jonesT_singleton_symm {X : Type*} [MetricSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    {x z : X} :
    x ∈ jonesT ({z} : Set X) ↔ z ∈ jonesT ({x} : Set X) :=
  ⟨fun hxz ↦ (jonesT_singleton_eq_of_mem_jonesT hdecomp hxz) ▸ mem_jonesT_singleton_self z,
   fun hzx ↦ (jonesT_singleton_eq_of_mem_jonesT hdecomp hzx).symm ▸ mem_jonesT_singleton_self x⟩

/-- Example 4.9 (`\label{Xhomogcont}`): On a decomposable homogeneous metric continuum `X`, the
sets $\mathcal{T}(\{x\})$ form a partition (decomposition) of `X`. -/
theorem jonesT_singleton_eq_of_not_disjoint {X : Type*} [MetricSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    {x y : X} (hne : (jonesT ({x} : Set X) ∩ jonesT ({y} : Set X)).Nonempty) :
    jonesT ({x} : Set X) = jonesT ({y} : Set X) := by
  obtain ⟨w, hwx, hwy⟩ := hne
  exact (jonesT_singleton_eq_of_mem_jonesT hdecomp hwx).symm.trans
    (jonesT_singleton_eq_of_mem_jonesT hdecomp hwy)

/-- Example 4.9 (`\label{Xhomogcont}`): For $T(x) = \mathcal{T}(\{x\})$ on a decomposable
homogeneous metric continuum `X`, $T^2(x) = T(x)$ for every $x \in X$. -/
theorem setMapIter_jonesNonemptyCompact_two {X : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    (x : X) :
    setMapIter jonesNonemptyCompact 2 x = jonesT ({x} : Set X) := by
  rw [setMapIter_succ, setMapIter_one]
  ext y
  simp only [mem_setImage_iff, coe_jonesNonemptyCompact]
  refine ⟨?_, fun hy ↦ ⟨x, mem_jonesT_singleton_self x, hy⟩⟩
  rintro ⟨z, hz, hy⟩
  rwa [jonesT_singleton_eq_of_mem_jonesT hdecomp hz] at hy

/-- Example 4.9 (`\label{Xhomogcont}`): On a decomposable homogeneous metric continuum `X`, the
orbit set of $T(x) = \mathcal{T}(\{x\})$ starting at $x$ decomposes as the product
$\mathcal{O}_T(x) = \{x\} \times \prod_{n=1}^\infty \mathcal{T}(\{x\})$. -/
theorem orbitSet_jonesT_eq_prod {X : Type*} [MetricSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    (x : X) :
    orbitSet (fun z : X ↦ jonesT ({z} : Set X)) x =
      {y : ℕ → X | y 0 = x ∧ ∀ n : ℕ, 1 ≤ n → y n ∈ jonesT ({x} : Set X)} := by
  ext y
  simp only [mem_orbitSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hy0, hstep⟩ ↦ ⟨hy0, fun n _ ↦ ?_⟩, fun ⟨hy0, hprod⟩ ↦ ⟨hy0, fun n ↦ ?_⟩⟩
  · have hall : ∀ m : ℕ, y m ∈ jonesT ({x} : Set X) := fun m ↦
      Nat.rec (hy0 ▸ mem_jonesT_singleton_self x)
        (fun k ih ↦ by
          have h := hstep k
          rwa [jonesT_singleton_eq_of_mem_jonesT hdecomp ih] at h) m
    exact hall n
  · cases n with
    | zero => rw [hy0]; exact hprod 1 le_rfl
    | succ n =>
      rw [jonesT_singleton_eq_of_mem_jonesT hdecomp (hprod (n + 1) (Nat.succ_pos n))]
      exact hprod (n + 2) (by omega)

/-- Example 4.9 (`\label{Xhomogcont}`): For a decomposable homogeneous metric continuum `X` and
$T(x) = \mathcal{T}(\{x\})$, every orbit set $\mathcal{O}_T(x)$ is a continuum. -/
theorem isContinuum_orbitSet_jonesT {X : Type*} [MetricSpace X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (hdecomp : TopologicalSpace.IsDecomposable X)
    (x : X) :
    TopologicalSpace.IsContinuum
      (orbitSet (fun z : X ↦ jonesT ({z} : Set X)) x) := by
  have : CompactSpace X := hdecomp.compactSpace
  have : ConnectedSpace X := hdecomp.connectedSpace
  rw [orbitSet_jonesT_eq_prod hdecomp x]
  let S : ∀ n : ℕ, Set X := fun n ↦ if n = 0 then {x} else jonesT ({x} : Set X)
  have hpi : {y : ℕ → X | y 0 = x ∧ ∀ n : ℕ, 1 ≤ n → y n ∈ jonesT ({x} : Set X)} =
      Set.pi Set.univ S := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
    refine ⟨fun ⟨hy0, hprod⟩ n ↦ ?_, fun h ↦ ⟨?_, fun n hn ↦ ?_⟩⟩
    · dsimp [S]; split_ifs with hn
      · subst hn; exact hy0
      · exact hprod n (Nat.one_le_iff_ne_zero.mpr hn)
    · have h0 := h 0; dsimp [S] at h0; simpa using h0
    · have hn0 : n ≠ 0 := by omega
      have h' := h n; dsimp [S] at h'
      rwa [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn0)] at h'
  rw [hpi]
  have : ∀ n : ℕ, ConnectedSpace ↥(S n) := fun n ↦ isConnected_iff_connectedSpace.mp (by
    dsimp [S]; split_ifs
    · exact isConnected_singleton
    · exact (isContinuum_jonesT_singleton x).isConnected)
  have hrange : Set.range (fun f : ∀ n : ℕ, ↥(S n) ↦ fun n ↦ (f n).1) = Set.pi Set.univ S := by
    ext y
    simp only [mem_range, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun ⟨f, hf⟩ n ↦ hf ▸ (f n).2, fun hy ↦ ⟨fun n ↦ ⟨y n, hy n⟩, rfl⟩⟩
  refine ⟨⟨fun _ ↦ x, fun n _ ↦ ?_⟩, (isClosed_set_pi fun n _ ↦ ?_).isCompact, ?_⟩
  · dsimp [S]; split_ifs <;> first | exact mem_singleton x | exact mem_jonesT_singleton_self x
  · dsimp [S]; split_ifs <;> first | exact isClosed_singleton | exact isClosed_jonesT_singleton x
  · rw [← hrange]
    exact isConnected_range (continuous_pi fun n ↦ continuous_subtype_val.comp (continuous_apply n))

end DecomposableHomogeneous

end Papers.arxiv_2507_12272
