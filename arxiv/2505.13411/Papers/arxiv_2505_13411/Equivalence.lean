module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Emily Clader, "Musical
   Chords by the Numbers", arXiv:2505.13411 (v2), https://arxiv.org/abs/2505.13411v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2505_13411.Basic

/-!
# Chord Equivalences and Triad Equivalence Classes (`arXiv:2505.13411v2`)

Formalizes the cardinalities and quotient structure of the triad spaces `T` and `T_0`, the
invariance of symmetric harmonicity under translations (equivalence (a)), inversions
(equivalence (b), including F-major inversions), reflections and identical pairwise interval sets
(equivalence (c), including C-major vs. C-minor), and the classification of all 12 equivalence
classes of triads in `T_0` via consecutive step-interval sets (`7 × 6 + 4 × 3 + 1 × 1 = 55`).

## Main declarations

- `triadEquivThreeSubset`, `card_triad`, `card_normalizedTriad`, `Triad.normalize`,
  `sum_fiber_triad_normalize`: bijection between `T` and 3-element subsets of `ℤ_{12}`,
  `|T| = 220`, `|T_0| = 55`, and translation normalization `T → T_0`.
- `translateChord`, `chordSymmetricHarmonicity_translate`: translation invariance of symmetric
  harmonicity on `ℤ_N`.
- `invertTriad`, `invertTriad_iterate_three`, `triadSymmetricHarmonicity_invertTriad`,
  `fMajorRoot`, `fMajorFirstInversion`, `fMajorSecondInversion`: cyclic inversion on `T_0`,
  invariance of triad symmetric harmonicity, and the F-major inversion cycle `(4, 7) ↦ (3, 8) ↦
  (5, 9) ↦ (4, 7)`.
- `reflectChord`, `reflectTriad`, `chordSymmetricHarmonicity_reflect`,
  `triadSymmetricHarmonicity_reflectTriad`, `intervalDist`,
  `chordSymmetricHarmonicity_eq_of_intervalDistMultiset_eq`, `cMajorTriad`, `cMinorTriad`:
  reflection and pairwise interval distance invariance, with C-major `(4, 7)` and C-minor `(3, 7)`
  sharing the interval multiset `{3, 4, 5}`.
- `triadStepSet`, `TriadEquiv`, `dihedralOrbit`, `mem_dihedralOrbit_iff_triadEquiv`,
  `triadSymmetricHarmonicity_of_triadEquiv`, `canonicalTriadReps`,
  `existsUnique_canonicalTriadRep`, `card_image_triadStepSet`, `sum_triadClass_cards`:
  partition of `T_0` into 12 equivalence classes of sizes `7 × 6 + 4 × 3 + 1 × 1 = 55`.

## Source correspondence

- `chords.tex:289–294, 312`, Figure `inversions.png`: F-major inversions `(4, 7)`, `(3, 8)`,
  `(5, 9)` and inversion equivalence (b).
- `chords.tex:310–316, 438`: equivalence desiderata (a) translation, (b) inversion, (c) same set
  of pairwise intervals (C-major vs. C-minor), and invariance of symmetric harmonicity.
- `chords.tex:329–334`: cardinalities `|T| = 220` and `|T_0| = 55`, identification of `T` with
  3-element subsets `(ℤ_{12}^3 \ Δ) / S_3`, and translation normalization `T → T_0`.
- `chords.tex:366–380`, Figure `allequclasses.png`: consecutive step-interval set
  `{x_1, x_2 - x_1, -x_2}`, `D_3` action, and classification of all 12 equivalence classes
  (`7` classes of size `6`, `4` classes of size `3`, `1` class of size `1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_13411

public section

private lemma fin12_natCast_injective :
    Function.Injective (fun x : Fin 12 ↦ (x.val : ZMod 12)) := by
  intro x y hxy
  have hval : (x.val : ZMod 12).val = (y.val : ZMod 12).val := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at hval
  exact Fin.ext hval

private lemma zmod12_val_natCast (x : Fin 12) : ((x.val : ZMod 12)).val = x.val :=
  ZMod.val_natCast_of_lt x.isLt

private lemma zmod12_twelve : ((12 : ℕ) : ZMod 12) = 0 := by
  decide

/-! ### 1. Cardinalities and Quotient / Translation-Normalization Structure -/

/-- Pitch-class subset `{x_0, x_1, x_2} ⊆ ℤ_{12}` associated to an ordered triad `t ∈ T`. -/
def triadPitchSet (t : Triad) : Finset (ZMod 12) :=
  {(t.1.1.val : ZMod 12), (t.1.2.1.val : ZMod 12), (t.1.2.2.val : ZMod 12)}

theorem triadPitchSet_def (t : Triad) :
    triadPitchSet t =
      {(t.1.1.val : ZMod 12), (t.1.2.1.val : ZMod 12), (t.1.2.2.val : ZMod 12)} := by
  dsimp [triadPitchSet]

theorem triadPitchSet_card (t : Triad) : (triadPitchSet t).card = 3 := by
  rcases t with ⟨⟨x₀, x₁, x₂⟩, h01, h12⟩
  have h01' : (x₀.val : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective.ne h01.ne
  have h02' : (x₀.val : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective.ne h12.ne
  simp [triadPitchSet_def, h01', h02', h12']

theorem triadPitchSet_injective : Function.Injective triadPitchSet := by
  intro t₁ t₂ h
  rcases t₁ with ⟨⟨a₁, b₁, c₁⟩, ha₁, hb₁⟩
  rcases t₂ with ⟨⟨a₂, b₂, c₂⟩, ha₂, hb₂⟩
  have hset :
      ({a₁.val, b₁.val, c₁.val} : Finset ℕ) = {a₂.val, b₂.val, c₂.val} := by
    have hmap := congrArg (Finset.image ZMod.val) h
    simp only [triadPitchSet_def, Finset.image_insert, Finset.image_singleton,
      zmod12_val_natCast] at hmap
    exact hmap
  have h1_mem : ∀ x ∈ ({a₁.val, b₁.val, c₁.val} : Finset ℕ),
      x = a₂.val ∨ x = b₂.val ∨ x = c₂.val := by
    intro x hx
    rw [hset] at hx
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have h2_mem : ∀ x ∈ ({a₂.val, b₂.val, c₂.val} : Finset ℕ),
      x = a₁.val ∨ x = b₁.val ∨ x = c₁.val := by
    intro x hx
    rw [← hset] at hx
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have ha₁_val : a₁.val < b₁.val := ha₁
  have hb₁_val : b₁.val < c₁.val := hb₁
  have ha₂_val : a₂.val < b₂.val := ha₂
  have hb₂_val : b₂.val < c₂.val := hb₂
  have ha₁_c := h1_mem a₁.val (by simp)
  have hb₁_c := h1_mem b₁.val (by simp)
  have hc₁_c := h1_mem c₁.val (by simp)
  have ha₂_c := h2_mem a₂.val (by simp)
  have hc₂_c := h2_mem c₂.val (by simp)
  have ha_eq : a₁.val = a₂.val := by omega
  have hc_eq : c₁.val = c₂.val := by omega
  have hb_eq : b₁.val = b₂.val := by omega
  exact Subtype.ext (Prod.ext (Fin.ext ha_eq) (Prod.ext (Fin.ext hb_eq) (Fin.ext hc_eq)))

private lemma sort_three_distinct {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧
      ({a, b, c} : Finset ℕ) = {x, y, z} := by
  by_cases h1 : x < y
  · by_cases h2 : y < z
    · exact ⟨x, y, z, h1, h2, rfl⟩
    · by_cases h3 : x < z
      · refine ⟨x, z, y, h3, by omega, ?_⟩
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
      · refine ⟨z, x, y, by omega, h1, ?_⟩
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
  · by_cases h2 : x < z
    · refine ⟨y, x, z, by omega, h2, ?_⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    · by_cases h3 : y < z
      · refine ⟨y, z, x, h3, by omega, ?_⟩
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
      · refine ⟨z, y, x, by omega, by omega, ?_⟩
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind

theorem triadPitchSet_surjective (C : Finset (ZMod 12)) (hC : C.card = 3) :
    ∃ t : Triad, triadPitchSet t = C := by
  have hlen : C.toList.length = 3 := by rw [Finset.length_toList, hC]
  have hnd : C.toList.Nodup := C.nodup_toList
  match hl : C.toList, hlen, hnd with
  | [x, y, z], _, hnd' =>
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have hxz : x ≠ z := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have hyz : y ≠ z := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [h])
    have hCeq : C = {x, y, z} := by
      ext w
      rw [← Finset.mem_toList, hl]
      simp [Finset.mem_insert, Finset.mem_singleton]
    rcases sort_three_distinct (ZMod.val_injective 12 |>.ne hxy)
        (ZMod.val_injective 12 |>.ne hxz) (ZMod.val_injective 12 |>.ne hyz) with
      ⟨a, b, c, hab, hbc, hset⟩
    have hxlt : x.val < 12 := ZMod.val_lt x
    have hylt : y.val < 12 := ZMod.val_lt y
    have hzlt : z.val < 12 := ZMod.val_lt z
    have hc_mem : c ∈ ({x.val, y.val, z.val} : Finset ℕ) := by rw [← hset]; simp
    have hclt : c < 12 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      omega
    let t : Triad := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hclt⟩), hab, hbc⟩
    refine ⟨t, ?_⟩
    have hsub : triadPitchSet t ⊆ C := by
      intro w hw
      simp only [triadPitchSet_def, t, Finset.mem_insert, Finset.mem_singleton] at hw
      have hmem_nat : ∀ n ∈ ({a, b, c} : Finset ℕ), ((n : ℕ) : ZMod 12) ∈ C := by
        intro n hn
        rw [hset] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rw [hCeq]
        rcases hn with rfl | rfl | rfl <;> simp
      rcases hw with rfl | rfl | rfl
      · exact hmem_nat a (by simp)
      · exact hmem_nat b (by simp)
      · exact hmem_nat c (by simp)
    exact Finset.eq_of_subset_of_card_le hsub (by rw [triadPitchSet_card, hC])

/-- Bijection `T ≃ { C : Finset (ZMod 12) // C.card = 3 }`, identifying the ordered triad space
`T` with 3-element pitch-class subsets `(ℤ_{12}^3 \ Δ) / S_3`. -/
noncomputable def triadEquivThreeSubset : Triad ≃ { C : Finset (ZMod 12) // C.card = 3 } :=
  Equiv.ofBijective
    (fun t ↦ ⟨triadPitchSet t, triadPitchSet_card t⟩)
    ⟨fun _ _ h ↦ triadPitchSet_injective (congrArg Subtype.val h),
     fun ⟨C, hC⟩ ↦ by
       rcases triadPitchSet_surjective C hC with ⟨t, ht⟩
       exact ⟨t, Subtype.ext ht⟩⟩

/-- The triad space `T = {(x_0, x_1, x_2) | x_0 < x_1 < x_2} ⊆ ℤ_{12}^3` has cardinality
`\binom{12}{3} = 220`. -/
theorem card_triad : Fintype.card Triad = 220 := by
  let e : Triad ≃ Σ x₀ : Fin 12, { q : Fin 12 × Fin 12 // x₀ < q.1 ∧ q.1 < q.2 } :=
    { toFun := fun t ↦ ⟨t.1.1, ⟨(t.1.2.1, t.1.2.2), t.2.1, t.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1.1, s.2.1.2), s.2.2.1, s.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  decide

private def normTriadToTwoSubset (p : NormalizedTriad) : { S : Finset (Fin 11) // S.card = 2 } :=
  let ha : 0 < p.1.1.val := p.2.1
  let hab : p.1.1.val < p.1.2.val := p.2.2
  let hb : p.1.2.val < 12 := p.1.2.isLt
  let u : Fin 11 := ⟨p.1.1.val - 1, by omega⟩
  let v : Fin 11 := ⟨p.1.2.val - 1, by omega⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
  ⟨{u, v}, Finset.card_pair huv⟩

private lemma normTriadToTwoSubset_injective : Function.Injective normTriadToTwoSubset := by
  intro p₁ p₂ h
  rcases p₁ with ⟨⟨a₁, b₁⟩, ha₁, hab₁⟩
  rcases p₂ with ⟨⟨a₂, b₂⟩, ha₂, hab₂⟩
  have hset : ({a₁.val - 1, b₁.val - 1} : Finset ℕ) = {a₂.val - 1, b₂.val - 1} := by
    have hmap := congrArg (fun s : { S : Finset (Fin 11) // S.card = 2 } ↦ s.1.image Fin.val) h
    simpa [normTriadToTwoSubset, Finset.image_insert, Finset.image_singleton] using hmap
  have h1 : a₁.val - 1 = a₂.val - 1 ∨ a₁.val - 1 = b₂.val - 1 := by
    have hm : a₁.val - 1 ∈ ({a₂.val - 1, b₂.val - 1} : Finset ℕ) := by rw [← hset]; simp
    simpa using hm
  have h2 : b₁.val - 1 = a₂.val - 1 ∨ b₁.val - 1 = b₂.val - 1 := by
    have hm : b₁.val - 1 ∈ ({a₂.val - 1, b₂.val - 1} : Finset ℕ) := by rw [← hset]; simp
    simpa using hm
  have ha₁' : 0 < a₁.val := ha₁
  have hab₁' : a₁.val < b₁.val := hab₁
  have ha₂' : 0 < a₂.val := ha₂
  have hab₂' : a₂.val < b₂.val := hab₂
  have ha_eq : a₁.val = a₂.val := by omega
  have hb_eq : b₁.val = b₂.val := by omega
  exact Subtype.ext (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))

private lemma normTriadToTwoSubset_surjective : Function.Surjective normTriadToTwoSubset := by
  rintro ⟨S, hS⟩
  have hlen : S.toList.length = 2 := by rw [Finset.length_toList, hS]
  have hnd : S.toList.Nodup := S.nodup_toList
  match hl : S.toList, hlen, hnd with
  | [u, v], _, hnd' =>
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have hSeq : S = {u, v} := by
      ext w
      rw [← Finset.mem_toList, hl]
      simp
    have hu : u.val < 11 := u.isLt
    have hv : v.val < 11 := v.isLt
    have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
    by_cases hlt : u.val < v.val
    · let p : NormalizedTriad := ⟨(⟨u.val + 1, by omega⟩, ⟨v.val + 1, by omega⟩),
        ⟨Nat.succ_pos _, Nat.succ_lt_succ hlt⟩⟩
      refine ⟨p, Subtype.ext ?_⟩
      simp [normTriadToTwoSubset, p, hSeq]
    · let p : NormalizedTriad := ⟨(⟨v.val + 1, by omega⟩, ⟨u.val + 1, by omega⟩),
        ⟨Nat.succ_pos _, Nat.succ_lt_succ (by omega)⟩⟩
      refine ⟨p, Subtype.ext ?_⟩
      simp [normTriadToTwoSubset, p, hSeq, Finset.pair_comm]

/-- The translation-normalized triad space `T_0 = {(x_1, x_2) | 0 < x_1 < x_2} ⊆ ℤ_{12}^2` has
cardinality `\binom{11}{2} = 55`. -/
theorem card_normalizedTriad : Fintype.card NormalizedTriad = 55 := by
  rw [Fintype.card_congr
    (Equiv.ofBijective normTriadToTwoSubset
      ⟨normTriadToTwoSubset_injective, normTriadToTwoSubset_surjective⟩)]
  have hpow : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 11))).card = 55 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← hpow, Fintype.card_subtype]
  congr 1
  ext S
  simp

/-- Translation normalization `T → T_0` sending `(x_0, x_1, x_2)` to `(x_1 - x_0, x_2 - x_0)`. -/
def Triad.normalize (t : Triad) : NormalizedTriad :=
  let h01 : t.1.1.val < t.1.2.1.val := t.2.1
  let h12 : t.1.2.1.val < t.1.2.2.val := t.2.2
  let h1lt : t.1.2.1.val < 12 := t.1.2.1.isLt
  let h2lt : t.1.2.2.val < 12 := t.1.2.2.isLt
  let a : Fin 12 := ⟨t.1.2.1.val - t.1.1.val, by omega⟩
  let b : Fin 12 := ⟨t.1.2.2.val - t.1.1.val, by omega⟩
  ⟨(a, b), ⟨Nat.sub_pos_of_lt h01, Nat.sub_lt_sub_right (Nat.le_of_lt h01) h12⟩⟩

@[simp]
theorem Triad.normalize_fst_val (t : Triad) :
    t.normalize.1.1.val = t.1.2.1.val - t.1.1.val := by
  dsimp [Triad.normalize]

@[simp]
theorem Triad.normalize_snd_val (t : Triad) :
    t.normalize.1.2.val = t.1.2.2.val - t.1.1.val := by
  dsimp [Triad.normalize]

/-- Pitch-class subset `{0, x_1, x_2} ⊆ ℤ_{12}` associated to a normalized triad `(x_1, x_2) ∈ T_0`.
-/
def normalizedTriadPitchSet (p : NormalizedTriad) : Finset (ZMod 12) :=
  {0, (p.1.1.val : ZMod 12), (p.1.2.val : ZMod 12)}

theorem normalizedTriadPitchSet_def (p : NormalizedTriad) :
    normalizedTriadPitchSet p = {0, (p.1.1.val : ZMod 12), (p.1.2.val : ZMod 12)} := by
  dsimp [normalizedTriadPitchSet]

/-- Translate a pitch-class chord `C ⊆ ℤ_N` by `t` scale steps. -/
def translateChord {N : ℕ} (t : ZMod N) (C : Finset (ZMod N)) : Finset (ZMod N) :=
  C.image (· + t)

theorem translateChord_def {N : ℕ} (t : ZMod N) (C : Finset (ZMod N)) :
    translateChord t C = C.image (· + t) := by
  dsimp [translateChord]

@[simp]
theorem mem_translateChord {N : ℕ} (t : ZMod N) (C : Finset (ZMod N)) (x : ZMod N) :
    x ∈ translateChord t C ↔ ∃ y ∈ C, y + t = x := by
  simp [translateChord_def]

theorem normalizedTriadPitchSet_normalize (t : Triad) :
    normalizedTriadPitchSet t.normalize =
      translateChord (-(t.1.1.val : ZMod 12)) (triadPitchSet t) := by
  have h1 :
      (((t.1.2.1.val - t.1.1.val : ℕ) : ZMod 12)) =
        (t.1.2.1.val : ZMod 12) + -(t.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt t.2.1), sub_eq_add_neg]
  have h2 :
      (((t.1.2.2.val - t.1.1.val : ℕ) : ZMod 12)) =
        (t.1.2.2.val : ZMod 12) + -(t.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt (t.2.1.trans t.2.2)), sub_eq_add_neg]
  simp [normalizedTriadPitchSet_def, Triad.normalize_fst_val, Triad.normalize_snd_val,
    translateChord_def, triadPitchSet_def, Finset.image_insert, Finset.image_singleton, h1, h2]

/-- The fiber of `Triad.normalize` over `(a, b) ∈ T_0` consists of the `12 - b` ordered triads
`(x_0, x_0 + a, x_0 + b)` with `0 ≤ x_0 < 12 - b`, summing to `∑_{(a, b) ∈ T_0} (12 - b) = 220`.
-/
theorem sum_fiber_triad_normalize :
    (∑ p : NormalizedTriad, (12 - p.1.2.val)) = 220 := by
  decide

/-! ### 2. Invariance under Translation, Inversion, Reflection, and Pairwise Intervals -/

private lemma mem_sym2_filter_not_isDiag_iff {α : Type*} [DecidableEq α]
    (C : Finset α) (u v : α) :
    s(u, v) ∈ C.sym2.filter (fun w ↦ ¬ w.IsDiag) ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := by
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨hmem, huv⟩
    exact ⟨hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v), huv⟩
  · rintro ⟨hu, hv, huv⟩
    refine ⟨fun a ha ↦ ?_, huv⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact hu
    · exact hv

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro w₁ w₂ h
  induction w₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction w₂ using Sym2.ind with
    | _ u₂ v₂ =>
      change s(f u₁, f v₁) = s(f u₂, f v₂) at h
      simp only [Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hf h1, hf h2⟩
      · exact Or.inr ⟨hf h1, hf h2⟩

private lemma sym2_filter_image_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (C : Finset α) :
    (C.image f).sym2.filter (fun w ↦ ¬ w.IsDiag) =
      (C.sym2.filter (fun w ↦ ¬ w.IsDiag)).image (Sym2.map f) := by
  ext w
  induction w using Sym2.ind with
  | _ x y =>
    rw [mem_sym2_filter_not_isDiag_iff]
    simp only [Finset.mem_image, Sym2.exists, mem_sym2_filter_not_isDiag_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, huv⟩
      exact ⟨u, v, ⟨hu, hv, fun h ↦ huv (congrArg f h)⟩, rfl⟩
    · rintro ⟨u, v, ⟨hu, hv, huv⟩, heq⟩
      change s(f u, f v) = s(x, y) at heq
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hf.ne huv⟩
      · exact ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩, hf.ne huv.symm⟩

/-- Equivalence (a): translating a chord `C ⊆ ℤ_N` preserves its symmetric harmonicity in every
just scale `S`. -/
theorem chordSymmetricHarmonicity_translate {N : ℕ} (S : JustScale N) (t : ZMod N)
    (C : Finset (ZMod N)) :
    chordSymmetricHarmonicity S (translateChord t C) = chordSymmetricHarmonicity S C := by
  rw [chordSymmetricHarmonicity_def, chordSymmetricHarmonicity_def, translateChord_def,
    sym2_filter_image_of_injective (add_left_injective t),
    Finset.prod_image (fun _ _ _ _ h ↦ sym2_map_injective (add_left_injective t) h)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  induction w using Sym2.ind with
  | _ x y =>
    change symmPairHarmonicity S s(x + t, y + t) = symmPairHarmonicity S s(x, y)
    simp [symmPairHarmonicity_mk]

/-- Cyclic chord inversion on `T_0`, sending `(a, b)` to `(b - a, 12 - a)`. -/
def invertTriad (p : NormalizedTriad) : NormalizedTriad :=
  let ha : 0 < p.1.1.val := p.2.1
  let hab : p.1.1.val < p.1.2.val := p.2.2
  let hb : p.1.2.val < 12 := p.1.2.isLt
  let a' : Fin 12 := ⟨p.1.2.val - p.1.1.val, by omega⟩
  let b' : Fin 12 := ⟨12 - p.1.1.val, by omega⟩
  ⟨(a', b'), ⟨Nat.sub_pos_of_lt hab, Nat.sub_lt_sub_right (Nat.le_of_lt hab) hb⟩⟩

@[simp]
theorem invertTriad_fst_val (p : NormalizedTriad) :
    (invertTriad p).1.1.val = p.1.2.val - p.1.1.val := by
  dsimp [invertTriad]

@[simp]
theorem invertTriad_snd_val (p : NormalizedTriad) :
    (invertTriad p).1.2.val = 12 - p.1.1.val := by
  dsimp [invertTriad]

/-- Three cyclic inversions of a normalized triad return it to its original position. -/
theorem invertTriad_iterate_three (p : NormalizedTriad) :
    invertTriad (invertTriad (invertTriad p)) = p := by
  rcases p with ⟨⟨a, b⟩, ha, hab⟩
  have ha' : 0 < a.val := ha
  have hab' : a.val < b.val := hab
  have hb' : b.val < 12 := b.isLt
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

theorem normalizedTriadPitchSet_invertTriad (p : NormalizedTriad) :
    normalizedTriadPitchSet (invertTriad p) =
      translateChord (-(p.1.1.val : ZMod 12)) (normalizedTriadPitchSet p) := by
  have hba :
      (((p.1.2.val - p.1.1.val : ℕ) : ZMod 12)) =
        (p.1.2.val : ZMod 12) + -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.2.2), sub_eq_add_neg]
  have h12a :
      (((12 - p.1.1.val : ℕ) : ZMod 12)) = (0 : ZMod 12) + -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub, zero_add]
  have ha0 : (p.1.1.val : ZMod 12) + -(p.1.1.val : ZMod 12) = 0 := add_neg_cancel _
  simp only [normalizedTriadPitchSet_def, invertTriad_fst_val, invertTriad_snd_val,
    translateChord_def, Finset.image_insert, Finset.image_singleton, hba, h12a, ha0]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Equivalence (b): cyclic inversion on `T_0` preserves triad symmetric harmonicity in every
just scale `S`. -/
theorem triadSymmetricHarmonicity_invertTriad (S : JustScale 12) (p : NormalizedTriad) :
    triadSymmetricHarmonicity S (invertTriad p) = triadSymmetricHarmonicity S p := by
  have hba :
      (((p.1.2.val - p.1.1.val : ℕ) : ZMod 12)) =
        (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12) :=
    Nat.cast_sub (Nat.le_of_lt p.2.2)
  have h12a : (((12 - p.1.1.val : ℕ) : ZMod 12)) = -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub]
  have hdiff :
      (((12 - p.1.1.val : ℕ) : ZMod 12)) - (((p.1.2.val - p.1.1.val : ℕ) : ZMod 12)) =
        -(p.1.2.val : ZMod 12) := by
    rw [h12a, hba]
    grind
  rw [triadSymmetricHarmonicity_def S, triadSymmetricHarmonicity_def S,
    invertTriad_fst_val, invertTriad_snd_val, hdiff, h12a, hba,
    symmIntervalHarmonicity_neg, symmIntervalHarmonicity_neg]
  ac_rfl

/-- The ordered F-major triad `(0, 5, 9) ∈ T` representing `{5, 9, 0} ⊆ ℤ_{12}`. -/
def fMajorTriad : Triad :=
  ⟨(⟨0, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩), by decide⟩

/-- Root-position F-major normalized triad `(4, 7) ∈ T_0` (F-A-C). -/
def fMajorRoot : NormalizedTriad :=
  ⟨(⟨4, by decide⟩, ⟨7, by decide⟩), by decide⟩

/-- First-inversion F-major normalized triad `(3, 8) ∈ T_0` (A-C-F). -/
def fMajorFirstInversion : NormalizedTriad :=
  ⟨(⟨3, by decide⟩, ⟨8, by decide⟩), by decide⟩

/-- Second-inversion F-major normalized triad `(5, 9) ∈ T_0` (C-F-A). -/
def fMajorSecondInversion : NormalizedTriad :=
  ⟨(⟨5, by decide⟩, ⟨9, by decide⟩), by decide⟩

/-- The F-major pitch-class set `{5, 9, 0} ⊆ ℤ_{12}` has normalized representatives `(4, 7)`
(root position), `(3, 8)` (first inversion), and `(5, 9)` (second inversion), forming a 3-cycle
under `invertTriad` with identical symmetric harmonicity. -/
theorem fMajorTriad_normalize :
    triadPitchSet fMajorTriad = ({5, 9, 0} : Finset (ZMod 12)) ∧
      fMajorTriad.normalize = fMajorSecondInversion := by
  decide

theorem invertTriad_fMajorRoot : invertTriad fMajorRoot = fMajorFirstInversion := by
  decide

theorem invertTriad_fMajorFirstInversion :
    invertTriad fMajorFirstInversion = fMajorSecondInversion := by
  decide

theorem invertTriad_fMajorSecondInversion : invertTriad fMajorSecondInversion = fMajorRoot := by
  decide

theorem fMajor_pitchSet_translates :
    translateChord 5 (normalizedTriadPitchSet fMajorRoot) = ({5, 9, 0} : Finset (ZMod 12)) ∧
      translateChord 9 (normalizedTriadPitchSet fMajorFirstInversion) =
        ({5, 9, 0} : Finset (ZMod 12)) ∧
      normalizedTriadPitchSet fMajorSecondInversion = ({5, 9, 0} : Finset (ZMod 12)) := by
  decide

theorem fMajor_inversions_harmonicity (S : JustScale 12) :
    triadSymmetricHarmonicity S fMajorRoot = triadSymmetricHarmonicity S fMajorFirstInversion ∧
      triadSymmetricHarmonicity S fMajorFirstInversion =
        triadSymmetricHarmonicity S fMajorSecondInversion := by
  refine ⟨?_, ?_⟩
  · rw [← invertTriad_fMajorRoot, triadSymmetricHarmonicity_invertTriad]
  · rw [← invertTriad_fMajorFirstInversion, triadSymmetricHarmonicity_invertTriad]

/-- Reflection `C ↦ -C` of a pitch-class chord `C ⊆ ℤ_N`. -/
def reflectChord {N : ℕ} (C : Finset (ZMod N)) : Finset (ZMod N) :=
  C.image (- ·)

theorem reflectChord_def {N : ℕ} (C : Finset (ZMod N)) :
    reflectChord C = C.image (- ·) := by
  dsimp [reflectChord]

/-- Reflection on `T_0`, sending `(a, b)` to `(12 - b, 12 - a)` (interchanging major and minor
triad classes). -/
def reflectTriad (p : NormalizedTriad) : NormalizedTriad :=
  let ha : 0 < p.1.1.val := p.2.1
  let hab : p.1.1.val < p.1.2.val := p.2.2
  let hb : p.1.2.val < 12 := p.1.2.isLt
  let a' : Fin 12 := ⟨12 - p.1.2.val, by omega⟩
  let b' : Fin 12 := ⟨12 - p.1.1.val, by omega⟩
  ⟨(a', b'), ⟨Nat.sub_pos_of_lt hb, Nat.sub_lt_sub_left (Nat.lt_trans hab hb) hab⟩⟩

@[simp]
theorem reflectTriad_fst_val (p : NormalizedTriad) :
    (reflectTriad p).1.1.val = 12 - p.1.2.val := by
  dsimp [reflectTriad]

@[simp]
theorem reflectTriad_snd_val (p : NormalizedTriad) :
    (reflectTriad p).1.2.val = 12 - p.1.1.val := by
  dsimp [reflectTriad]

theorem reflectTriad_involutive (p : NormalizedTriad) :
    reflectTriad (reflectTriad p) = p := by
  rcases p with ⟨⟨a, b⟩, ha, hab⟩
  have ha' : 0 < a.val := ha
  have hab' : a.val < b.val := hab
  have hb' : b.val < 12 := b.isLt
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

theorem normalizedTriadPitchSet_reflectTriad (p : NormalizedTriad) :
    normalizedTriadPitchSet (reflectTriad p) = reflectChord (normalizedTriadPitchSet p) := by
  have h12a : (((12 - p.1.1.val : ℕ) : ZMod 12)) = -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub]
  have h12b : (((12 - p.1.2.val : ℕ) : ZMod 12)) = -(p.1.2.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.2.isLt), zmod12_twelve, zero_sub]
  simp only [normalizedTriadPitchSet_def, reflectTriad_fst_val, reflectTriad_snd_val,
    reflectChord_def, Finset.image_insert, Finset.image_singleton, neg_zero, h12a, h12b]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Reflecting a chord `C ⊆ ℤ_N` preserves its symmetric harmonicity in every just scale `S`. -/
theorem chordSymmetricHarmonicity_reflect {N : ℕ} (S : JustScale N) (C : Finset (ZMod N)) :
    chordSymmetricHarmonicity S (reflectChord C) = chordSymmetricHarmonicity S C := by
  rw [chordSymmetricHarmonicity_def, chordSymmetricHarmonicity_def, reflectChord_def,
    sym2_filter_image_of_injective neg_injective,
    Finset.prod_image (fun _ _ _ _ h ↦ sym2_map_injective neg_injective h)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  induction w using Sym2.ind with
  | _ x y =>
    change symmPairHarmonicity S s(-x, -y) = symmPairHarmonicity S s(x, y)
    simp only [symmPairHarmonicity_mk, neg_sub_neg]
    exact symmIntervalHarmonicity_sub_comm S y x

/-- Reflecting a normalized triad `(a, b) ↦ (12 - b, 12 - a)` preserves its symmetric harmonicity
in every just scale `S`. -/
theorem triadSymmetricHarmonicity_reflectTriad (S : JustScale 12) (p : NormalizedTriad) :
    triadSymmetricHarmonicity S (reflectTriad p) = triadSymmetricHarmonicity S p := by
  have h12a : (((12 - p.1.1.val : ℕ) : ZMod 12)) = -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub]
  have h12b : (((12 - p.1.2.val : ℕ) : ZMod 12)) = -(p.1.2.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.2.isLt), zmod12_twelve, zero_sub]
  have hdiff :
      (((12 - p.1.1.val : ℕ) : ZMod 12)) - (((12 - p.1.2.val : ℕ) : ZMod 12)) =
        (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12) := by
    rw [h12a, h12b, neg_sub_neg]
  rw [triadSymmetricHarmonicity_def S, triadSymmetricHarmonicity_def S,
    reflectTriad_fst_val, reflectTriad_snd_val, hdiff, h12a, h12b,
    symmIntervalHarmonicity_neg, symmIntervalHarmonicity_neg]
  ac_rfl

/-- Undirected scale-step distance `min((x - y).val, (y - x).val)` between two pitch classes in
`ℤ_N`. -/
def intervalDist {N : ℕ} (x y : ZMod N) : ℕ :=
  min (x - y).val (y - x).val

theorem intervalDist_def {N : ℕ} (x y : ZMod N) :
    intervalDist x y = min (x - y).val (y - x).val := by
  dsimp [intervalDist]

theorem intervalDist_comm {N : ℕ} (x y : ZMod N) :
    intervalDist x y = intervalDist y x := by
  simp [intervalDist_def, Nat.min_comm]

theorem symmIntervalHarmonicity_intervalDist {N : ℕ} [NeZero N] (S : JustScale N)
    (x y : ZMod N) :
    symmIntervalHarmonicity S ((intervalDist x y : ℕ) : ZMod N) =
      symmIntervalHarmonicity S (x - y) := by
  rw [intervalDist_def]
  rcases le_total (x - y).val (y - x).val with h | h
  · rw [Nat.min_eq_left h, ZMod.natCast_zmod_val]
  · rw [Nat.min_eq_right h, ZMod.natCast_zmod_val, ← neg_sub x y, symmIntervalHarmonicity_neg S]

/-- Undirected interval distance on unordered pitch-class pairs `Sym2 (ZMod N)`. -/
def pairIntervalDist {N : ℕ} : Sym2 (ZMod N) → ℕ :=
  Sym2.lift ⟨intervalDist, intervalDist_comm⟩

@[simp]
theorem pairIntervalDist_mk {N : ℕ} (x y : ZMod N) :
    pairIntervalDist s(x, y) = intervalDist x y := by
  dsimp [pairIntervalDist]

/-- Multiset of undirected pairwise interval distances of a chord `C ⊆ ℤ_N`. -/
def chordIntervalDistMultiset {N : ℕ} (C : Finset (ZMod N)) : Multiset ℕ :=
  (C.sym2.filter (fun z ↦ ¬ z.IsDiag)).val.map pairIntervalDist

theorem chordIntervalDistMultiset_def {N : ℕ} (C : Finset (ZMod N)) :
    chordIntervalDistMultiset C =
      (C.sym2.filter (fun z ↦ ¬ z.IsDiag)).val.map pairIntervalDist := by
  dsimp [chordIntervalDistMultiset]

/-- Equivalence (c): any two chords `C_1, C_2 ⊆ ℤ_N` with the same multiset of pairwise interval
distances have identical symmetric harmonicity in every just scale `S`. -/
theorem chordSymmetricHarmonicity_eq_of_intervalDistMultiset_eq {N : ℕ} [NeZero N]
    (S : JustScale N) {C₁ C₂ : Finset (ZMod N)}
    (h : chordIntervalDistMultiset C₁ = chordIntervalDistMultiset C₂) :
    chordSymmetricHarmonicity S C₁ = chordSymmetricHarmonicity S C₂ := by
  have hprod : ∀ C : Finset (ZMod N),
      chordSymmetricHarmonicity S C =
        ((chordIntervalDistMultiset C).map
          (fun d : ℕ ↦ symmIntervalHarmonicity S (d : ZMod N))).prod := by
    intro C
    rw [chordSymmetricHarmonicity_def, chordIntervalDistMultiset_def, Finset.prod_eq_multiset_prod,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    induction z using Sym2.ind with
    | _ x y =>
      simp [symmPairHarmonicity_mk, symmIntervalHarmonicity_intervalDist]
  rw [hprod C₁, hprod C₂, h]

/-- C-major normalized triad `(4, 7) ∈ T_0` (C-E-G). -/
def cMajorTriad : NormalizedTriad :=
  ⟨(⟨4, by decide⟩, ⟨7, by decide⟩), by decide⟩

/-- C-minor normalized triad `(3, 7) ∈ T_0` (C-E♭-G). -/
def cMinorTriad : NormalizedTriad :=
  ⟨(⟨3, by decide⟩, ⟨7, by decide⟩), by decide⟩

theorem invertTriad_reflectTriad_cMajorTriad :
    invertTriad (reflectTriad cMajorTriad) = cMinorTriad := by
  decide

/-- C-major `(4, 7)` and C-minor `(3, 7)` have the same pairwise interval distance multiset
`{3, 4, 5}` (minor third, major third, perfect fifth) and equal symmetric harmonicity in every
just scale `S`. -/
theorem cMajor_cMinor_intervalDistMultiset :
    chordIntervalDistMultiset (normalizedTriadPitchSet cMajorTriad) =
      chordIntervalDistMultiset (normalizedTriadPitchSet cMinorTriad) := by
  decide

theorem triadSymmetricHarmonicity_cMajor_eq_cMinor (S : JustScale 12) :
    triadSymmetricHarmonicity S cMajorTriad = triadSymmetricHarmonicity S cMinorTriad := by
  rw [← invertTriad_reflectTriad_cMajorTriad, triadSymmetricHarmonicity_invertTriad S,
    triadSymmetricHarmonicity_reflectTriad S]

/-! ### 3. Consecutive Step-Interval Set and All 12 Triad Equivalence Classes -/

/-- The set `{x_1, x_2 - x_1, -x_2} ⊆ ℤ_{12}` of consecutive step intervals of a normalized triad
`(x_1, x_2) ∈ T_0` with the bottom note doubled at the octave. -/
def triadStepSet (p : NormalizedTriad) : Finset (ZMod 12) :=
  {(p.1.1.val : ZMod 12), (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12), -(p.1.2.val : ZMod 12)}

theorem triadStepSet_def (p : NormalizedTriad) :
    triadStepSet p =
      {(p.1.1.val : ZMod 12), (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12),
       -(p.1.2.val : ZMod 12)} := by
  dsimp [triadStepSet]

/-- Cyclic inversion leaves the consecutive step-interval set `{x_1, x_2 - x_1, -x_2}` invariant. -/
theorem triadStepSet_invertTriad (p : NormalizedTriad) :
    triadStepSet (invertTriad p) = triadStepSet p := by
  have hba :
      (((p.1.2.val - p.1.1.val : ℕ) : ZMod 12)) =
        (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12) :=
    Nat.cast_sub (Nat.le_of_lt p.2.2)
  have h12a : (((12 - p.1.1.val : ℕ) : ZMod 12)) = -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub]
  have hdiff :
      (((12 - p.1.1.val : ℕ) : ZMod 12)) - (((p.1.2.val - p.1.1.val : ℕ) : ZMod 12)) =
        -(p.1.2.val : ZMod 12) := by
    rw [h12a, hba]
    grind
  have hneg : -(((12 - p.1.1.val : ℕ) : ZMod 12)) = (p.1.1.val : ZMod 12) := by
    rw [h12a, neg_neg]
  simp only [triadStepSet_def, invertTriad_fst_val, invertTriad_snd_val]
  rw [hdiff, hneg, hba]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Reflection leaves the consecutive step-interval set `{x_1, x_2 - x_1, -x_2}` invariant. -/
theorem triadStepSet_reflectTriad (p : NormalizedTriad) :
    triadStepSet (reflectTriad p) = triadStepSet p := by
  have h12a : (((12 - p.1.1.val : ℕ) : ZMod 12)) = -(p.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.1.isLt), zmod12_twelve, zero_sub]
  have h12b : (((12 - p.1.2.val : ℕ) : ZMod 12)) = -(p.1.2.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt p.1.2.isLt), zmod12_twelve, zero_sub]
  have hdiff :
      (((12 - p.1.1.val : ℕ) : ZMod 12)) - (((12 - p.1.2.val : ℕ) : ZMod 12)) =
        (p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12) := by
    rw [h12a, h12b, neg_sub_neg]
  have hneg : -(((12 - p.1.1.val : ℕ) : ZMod 12)) = (p.1.1.val : ZMod 12) := by
    rw [h12a, neg_neg]
  simp only [triadStepSet_def, reflectTriad_fst_val, reflectTriad_snd_val]
  rw [hdiff, hneg, h12b]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Equivalence relation on `T_0` identifying triads with the same set of consecutive step
intervals `{x_1, x_2 - x_1, -x_2}`. -/
def TriadEquiv (p q : NormalizedTriad) : Prop :=
  triadStepSet p = triadStepSet q

theorem TriadEquiv_def (p q : NormalizedTriad) :
    TriadEquiv p q ↔ triadStepSet p = triadStepSet q :=
  Iff.rfl

instance instDecidableRelTriadEquiv : DecidableRel TriadEquiv :=
  fun p q ↦ inferInstanceAs (Decidable (triadStepSet p = triadStepSet q))

theorem triadEquiv_equivalence : Equivalence TriadEquiv where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The dihedral `D_3` orbit of `p ∈ T_0` generated by `invertTriad` and `reflectTriad`. -/
def dihedralOrbit (p : NormalizedTriad) : Finset NormalizedTriad :=
  {p, invertTriad p, invertTriad (invertTriad p),
   reflectTriad p, invertTriad (reflectTriad p),
   invertTriad (invertTriad (reflectTriad p))}

theorem dihedralOrbit_def (p : NormalizedTriad) :
    dihedralOrbit p =
      {p, invertTriad p, invertTriad (invertTriad p),
       reflectTriad p, invertTriad (reflectTriad p),
       invertTriad (invertTriad (reflectTriad p))} := by
  dsimp [dihedralOrbit]

/-- Every element in the `D_3` orbit generated by inversion and reflection is `TriadEquiv` to `p`.
-/
theorem triadEquiv_of_mem_dihedralOrbit {p q : NormalizedTriad} (hq : q ∈ dihedralOrbit p) :
    TriadEquiv p q := by
  rw [TriadEquiv_def]
  simp only [dihedralOrbit_def, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (triadStepSet_invertTriad p).symm
  · rw [triadStepSet_invertTriad, triadStepSet_invertTriad]
  · exact (triadStepSet_reflectTriad p).symm
  · rw [triadStepSet_invertTriad, triadStepSet_reflectTriad]
  · rw [triadStepSet_invertTriad, triadStepSet_invertTriad, triadStepSet_reflectTriad]

/-- Two normalized triads in `T_0` have the same consecutive step-interval set if and only if they
lie in the same `D_3` orbit generated by inversion and reflection. -/
theorem mem_dihedralOrbit_iff_triadEquiv (p q : NormalizedTriad) :
    q ∈ dihedralOrbit p ↔ TriadEquiv p q := by
  revert p q
  decide

/-- Equivalent triads in `T_0` have identical symmetric harmonicity in every just scale `S`. -/
theorem triadSymmetricHarmonicity_of_triadEquiv {p q : NormalizedTriad} (h : TriadEquiv p q)
    (S : JustScale 12) :
    triadSymmetricHarmonicity S p = triadSymmetricHarmonicity S q := by
  have hq : q ∈ dihedralOrbit p := (mem_dihedralOrbit_iff_triadEquiv p q).mpr h
  simp only [dihedralOrbit_def, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (triadSymmetricHarmonicity_invertTriad S p).symm
  · rw [triadSymmetricHarmonicity_invertTriad, triadSymmetricHarmonicity_invertTriad]
  · exact (triadSymmetricHarmonicity_reflectTriad S p).symm
  · rw [triadSymmetricHarmonicity_invertTriad, triadSymmetricHarmonicity_reflectTriad]
  · rw [triadSymmetricHarmonicity_invertTriad, triadSymmetricHarmonicity_invertTriad,
      triadSymmetricHarmonicity_reflectTriad]

private def mkNormTriad (a b : Fin 12) (ha : 0 < a) (hab : a < b) : NormalizedTriad :=
  ⟨(a, b), ha, hab⟩

/-- The 12 canonical representatives `(x_1, x_2) ∈ T_0` of the triad equivalence classes, ordered
lexicographically. -/
def canonicalTriadReps : List NormalizedTriad :=
  [ mkNormTriad 1 2 (by decide) (by decide),
    mkNormTriad 1 3 (by decide) (by decide),
    mkNormTriad 1 4 (by decide) (by decide),
    mkNormTriad 1 5 (by decide) (by decide),
    mkNormTriad 1 6 (by decide) (by decide),
    mkNormTriad 2 4 (by decide) (by decide),
    mkNormTriad 2 5 (by decide) (by decide),
    mkNormTriad 2 6 (by decide) (by decide),
    mkNormTriad 2 7 (by decide) (by decide),
    mkNormTriad 3 6 (by decide) (by decide),
    mkNormTriad 3 7 (by decide) (by decide),
    mkNormTriad 4 8 (by decide) (by decide) ]

theorem canonicalTriadReps_length : canonicalTriadReps.length = 12 := by
  decide

theorem canonicalTriadReps_nodup : canonicalTriadReps.Nodup := by
  decide

theorem canonicalTriadReps_pairwise_not_triadEquiv :
    canonicalTriadReps.Pairwise (fun p q ↦ ¬ TriadEquiv p q) := by
  decide

/-- Every normalized triad in `T_0` is equivalent to a unique representative in
`canonicalTriadReps`. -/
theorem existsUnique_canonicalTriadRep (p : NormalizedTriad) :
    ∃ r ∈ canonicalTriadReps, TriadEquiv p r ∧
      ∀ r' ∈ canonicalTriadReps, TriadEquiv p r' → r' = r := by
  revert p
  decide

/-- There are exactly 12 distinct consecutive step-interval sets across `T_0`. -/
theorem card_image_triadStepSet :
    (Finset.univ.image triadStepSet).card = 12 := by
  decide

/-- Equivalence class in `T_0` of a normalized triad `r`. -/
def triadClass (r : NormalizedTriad) : Finset NormalizedTriad :=
  Finset.univ.filter (TriadEquiv r)

theorem triadClass_def (r : NormalizedTriad) :
    triadClass r = Finset.univ.filter (TriadEquiv r) := by
  dsimp [triadClass]

theorem triadClass_eq_dihedralOrbit (r : NormalizedTriad) :
    triadClass r = dihedralOrbit r := by
  ext q
  simp [triadClass_def, mem_dihedralOrbit_iff_triadEquiv]

/-- The 7 equivalence-class representatives whose consecutive step-interval set has 3 distinct
intervals (`6` representatives each in `T_0`). -/
def threeIntervalReps : List NormalizedTriad :=
  [ mkNormTriad 1 3 (by decide) (by decide),
    mkNormTriad 1 4 (by decide) (by decide),
    mkNormTriad 1 5 (by decide) (by decide),
    mkNormTriad 1 6 (by decide) (by decide),
    mkNormTriad 2 5 (by decide) (by decide),
    mkNormTriad 2 6 (by decide) (by decide),
    mkNormTriad 3 7 (by decide) (by decide) ]

theorem threeIntervalReps_length : threeIntervalReps.length = 7 := by
  decide

theorem threeIntervalReps_spec :
    ∀ r ∈ threeIntervalReps, (triadStepSet r).card = 3 ∧ (triadClass r).card = 6 := by
  decide

/-- The 4 equivalence-class representatives whose consecutive step-interval set has 2 distinct
intervals (`3` representatives each in `T_0`). -/
def twoIntervalReps : List NormalizedTriad :=
  [ mkNormTriad 1 2 (by decide) (by decide),
    mkNormTriad 2 4 (by decide) (by decide),
    mkNormTriad 2 7 (by decide) (by decide),
    mkNormTriad 3 6 (by decide) (by decide) ]

theorem twoIntervalReps_length : twoIntervalReps.length = 4 := by
  decide

theorem twoIntervalReps_spec :
    ∀ r ∈ twoIntervalReps, (triadStepSet r).card = 2 ∧ (triadClass r).card = 3 := by
  decide

/-- The unique equally spaced (augmented) triad equivalence class `(4, 8) ∈ T_0`, with `1`
step interval `{4}` and `1` representative in `T_0`. -/
def oneIntervalRep : NormalizedTriad :=
  mkNormTriad 4 8 (by decide) (by decide)

theorem oneIntervalRep_spec :
    (triadStepSet oneIntervalRep).card = 1 ∧ (triadClass oneIntervalRep).card = 1 := by
  decide

/-- The 12 equivalence classes partition `T_0` with sizes `7 · 6 + 4 · 3 + 1 · 1 = 55`. -/
theorem sum_triadClass_cards :
    (canonicalTriadReps.map (fun r ↦ (triadClass r).card)).sum = 55 := by
  decide

theorem biUnion_canonicalTriadReps_triadClass :
    canonicalTriadReps.toFinset.biUnion triadClass = Finset.univ := by
  decide

end

end Papers.arxiv_2505_13411
