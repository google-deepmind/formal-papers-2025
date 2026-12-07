module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.AppendixPolynomials

import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Kronecker Substitution and Polynomial `L^1` Uniqueness for Appendix Hyperpfaffian Identities

Provides the polynomial `L^1`-norm uniqueness bound, Kronecker evaluation at `y = 2^{320}`
(with `y^2 = 2^{640}`), alternating-sign gauge elimination on `⋀^4 (ℤ^{4M'})`, and combinatorial
subset-trace identities linking `appendixGammaFourVec` to the degree-`4` hyperpfaffian identities
in `Papers.arxiv-2509.05487.AppendixHyperpfaffian`.

## Main declarations

* `Papers.«arxiv-2509.05487».kroneckerY0`, `Papers.«arxiv-2509.05487».bladeMag`,
  `Papers.«arxiv-2509.05487».pf2Pair`, `Papers.«arxiv-2509.05487».pairToInt`,
  `Papers.«arxiv-2509.05487».walkSubsets`, `Papers.«arxiv-2509.05487».evalListsM5`,
  `Papers.«arxiv-2509.05487».evalListsM6`: pure kernel evaluators for `b_j(2^{320})`, blade
  magnitudes, `2`-block hyperpfaffian sums, and recursive subset partitions.
* `Papers.«arxiv-2509.05487».appendixGammaHyperpfaffianPoly`,
  `Papers.«arxiv-2509.05487».eval₂_appendixGammaHyperpfaffianPoly`,
  `Papers.«arxiv-2509.05487».gammaPosFourVec`,
  `Papers.«arxiv-2509.05487».eval_appendixGammaHyperpfaffianPoly_kroneckerY0`,
  `Papers.«arxiv-2509.05487».appendixPolyM4_kronecker_eq`,
  `Papers.«arxiv-2509.05487».appendixPolyM5_kronecker_eq`,
  `Papers.«arxiv-2509.05487».appendixPolyM6_kronecker_eq`: polynomial coordinate bridge, `L^1`
  uniqueness at `y_0 = 2^{320}`, and alternating-sign gauge elimination.
* `Papers.«arxiv-2509.05487».finsetToNatList`, `Papers.«arxiv-2509.05487».finsetToNatList_eq_ofFn`,
  `Papers.«arxiv-2509.05487».walkSubsets_eq_sum_powersetCard`,
  `Papers.«arxiv-2509.05487».sign_int_eq_par`,
  `Papers.«arxiv-2509.05487».hyperpfaffianCoeff_four_two_eq_pf2Pair`,
  `Papers.«arxiv-2509.05487».repr_map_funLeft_orderEmb`,
  `Papers.«arxiv-2509.05487».repr_gammaPosFourVec`: recursive bipartition evaluator and exact
  `4 \times 2` hyperpfaffian coordinate formulas.

## Source correspondence & errata

* Internal algebraic engine for Appendix Cases I–III (`pfaffianext2_revised.tex`, lines
  1437–1564) of `arXiv:2509.05487v2`. No source discrepancies.
-/

namespace Papers.arxiv_2509_05487

private def choosePure : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choosePure n k + choosePure n (k + 1)

private theorem choosePure_eq_choose : ∀ n k : ℕ, choosePure n k = n.choose k
  | _, 0 => by simp [choosePure]
  | 0, _ + 1 => by simp [choosePure]
  | n + 1, k + 1 => by
    rw [choosePure, Nat.choose_succ_succ, choosePure_eq_choose n k, choosePure_eq_choose n (k + 1)]

private def kroneckerY2 : ℕ := Nat.shiftLeft 1 640

private def hornerY2 (c0 : ℕ) : List ℕ → ℕ
  | [] => c0
  | c :: cs => Nat.add c0 (Nat.mul kroneckerY2 (hornerY2 c cs))

private def bMagAtY0 : ℕ → ℕ
  | 0 => hornerY2 12870 [411840, 1681680, 2018016, 900900, 160160, 10920, 240, 1]
  | 1 =>
    Nat.mul (Nat.shiftLeft 1 320)
      (hornerY2 102960 [960960, 2018016, 1441440, 400400, 43680, 1680, 16])
  | 2 => hornerY2 11440 [360360, 1441440, 1681680, 720720, 120120, 7280, 120]
  | 3 =>
    Nat.mul (Nat.shiftLeft 1 320) (hornerY2 80080 [720720, 1441440, 960960, 240240, 21840, 560])
  | 4 => hornerY2 8008 [240240, 900900, 960960, 360360, 48048, 1820]
  | 5 => Nat.mul (Nat.shiftLeft 1 320) (hornerY2 48048 [400400, 720720, 411840, 80080, 4368])
  | 6 => hornerY2 4368 [120120, 400400, 360360, 102960, 8008]
  | 7 => Nat.mul (Nat.shiftLeft 1 320) (hornerY2 21840 [160160, 240240, 102960, 11440])
  | 8 => hornerY2 1820 [43680, 120120, 80080, 12870]
  | 9 => Nat.mul (Nat.shiftLeft 1 320) (hornerY2 7280 [43680, 48048, 11440])
  | 10 => hornerY2 560 [10920, 21840, 8008]
  | 11 => Nat.mul (Nat.shiftLeft 1 320) (hornerY2 1680 [7280, 4368])
  | 12 => hornerY2 120 [1680, 1820]
  | 13 => Nat.mul (Nat.shiftLeft 1 320) (hornerY2 240 [560])
  | 14 => hornerY2 16 [120]
  | 15 => Nat.mul (Nat.shiftLeft 1 320) 16
  | 16 => 1
  | _ => 0

private def bMag16Pure (y0 ja : ℕ) : ℕ :=
  (List.range 17).foldr (fun ℓ acc ↦
    if and (Nat.ble ja ℓ) (Nat.beq (Nat.land (Nat.add ℓ ja) 1) 0) then
      Nat.add (Nat.mul (Nat.mul (choosePure 16 ℓ) (choosePure ℓ (Nat.div (Nat.add ℓ ja) 2)))
        (y0 ^ (16 - ℓ))) acc
    else acc) 0

private theorem bMagAtY0_all_eq :
    (List.range 17).all (fun ja ↦ bMagAtY0 ja == bMag16Pure (Nat.shiftLeft 1 320) ja) = true := by
  decide +kernel

private def add4Nat (a b c d : ℕ) : ℕ := Nat.add (Nat.add a b) (Nat.add c d)

private def pf2PairGen (B : ℕ → ℕ → ℕ → ℕ → ℕ) (s0 s1 s2 s3 s4 s5 s6 s7 : ℕ) : ℕ × ℕ :=
  let p (u1 u2 u3 v0 v1 v2 v3 : ℕ) : ℕ := Nat.mul (B s0 u1 u2 u3) (B v0 v1 v2 v3)
  let pos := Nat.add (add4Nat
    (add4Nat (p s1 s2 s3 s4 s5 s6 s7) (p s1 s2 s5 s3 s4 s6 s7)
      (p s1 s2 s7 s3 s4 s5 s6) (p s1 s3 s4 s2 s5 s6 s7))
    (add4Nat (p s1 s3 s6 s2 s4 s5 s7) (p s1 s4 s5 s2 s3 s6 s7)
      (p s1 s4 s7 s2 s3 s5 s6) (p s1 s5 s6 s2 s3 s4 s7))
    (add4Nat (p s1 s6 s7 s2 s3 s4 s5) (p s2 s3 s5 s1 s4 s6 s7)
      (p s2 s3 s7 s1 s4 s5 s6) (p s2 s4 s6 s1 s3 s5 s7))
    (add4Nat (p s2 s5 s7 s1 s3 s4 s6) (p s3 s4 s5 s1 s2 s6 s7)
      (p s3 s4 s7 s1 s2 s5 s6) (p s3 s5 s6 s1 s2 s4 s7)))
    (Nat.add (Nat.add (p s3 s6 s7 s1 s2 s4 s5) (p s4 s5 s7 s1 s2 s3 s6)) (p s5 s6 s7 s1 s2 s3 s4))
  let neg := add4Nat
    (add4Nat (p s1 s2 s4 s3 s5 s6 s7) (p s1 s2 s6 s3 s4 s5 s7)
      (p s1 s3 s5 s2 s4 s6 s7) (p s1 s3 s7 s2 s4 s5 s6))
    (add4Nat (p s1 s4 s6 s2 s3 s5 s7) (p s1 s5 s7 s2 s3 s4 s6)
      (p s2 s3 s4 s1 s5 s6 s7) (p s2 s3 s6 s1 s4 s5 s7))
    (add4Nat (p s2 s4 s5 s1 s3 s6 s7) (p s2 s4 s7 s1 s3 s5 s6)
      (p s2 s5 s6 s1 s3 s4 s7) (p s2 s6 s7 s1 s3 s4 s5))
    (add4Nat (p s3 s4 s6 s1 s2 s5 s7) (p s3 s5 s7 s1 s2 s4 s6)
      (p s4 s5 s6 s1 s2 s3 s7) (p s4 s6 s7 s1 s2 s3 s5))
  (pos, neg)

private def addPairNat : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | (p1, n1), (p2, n2) => (Nat.add p1 p2, Nat.add n1 n2)

private def bladeMagPure (center x0 x1 x2 x3 : ℕ) : ℕ :=
  let s := Nat.add (Nat.add x0 x1) (Nat.add x2 x3)
  let ja := if Nat.ble center s then Nat.sub s center else Nat.sub center s
  if Nat.ble ja 16 then
    Nat.mul (bMagAtY0 ja) (Nat.div (Nat.mul
      (Nat.mul (Nat.mul (Nat.sub x1 x0) (Nat.sub x2 x0)) (Nat.sub x3 x0))
      (Nat.mul (Nat.mul (Nat.sub x2 x1) (Nat.sub x3 x1)) (Nat.sub x3 x2))) 12)
  else 0

private def pf2PairPure (center : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  pf2PairGen (bladeMagPure center)

private def walkSubsetsPure :
    ℕ → ℕ → Bool → List ℕ → List ℕ → (List ℕ → List ℕ → Bool → ℕ × ℕ) → ℕ × ℕ
  | 0, 0, par, sTail, tTail, F => F (0 :: sTail) tTail par
  | 0, _ + 1, _, _, _, _ => (0, 0)
  | m + 1, 0, par, sTail, tTail, F => walkSubsetsPure m 0 par sTail ((m + 1) :: tTail) F
  | m + 1, k + 1, par, sTail, tTail, F =>
    if Nat.blt m k then (0, 0)
    else addPairNat
      (walkSubsetsPure m k (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F)
      (walkSubsetsPure m (k + 1) par sTail ((m + 1) :: tTail) F)

private def pairToIntPure (x : ℕ × ℕ) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)

private def evalListsM4Idx (B : ℕ → ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ) :
    List ℕ → List ℕ → Bool → ℕ × ℕ
  | [i0, i1, i2, i3], [j0, j1, j2, j3], par =>
    let v := Nat.mul (B (g i0) (g i1) (g i2) (g i3)) (B (g j0) (g j1) (g j2) (g j3))
    if par then (0, v) else (v, 0)
  | _, _, _ => (0, 0)

private def idx8 (g : Fin 8 → ℕ) (n : ℕ) : ℕ := if h : n < 8 then g ⟨n, h⟩ else 0

@[simp]
private theorem idx8_coe (g : Fin 8 → ℕ) (i : Fin 8) : idx8 g (i : ℕ) = g i := by
  simp [idx8, i.isLt]

private def traceSubsets : ℕ → ℕ → Bool → List ℕ → List ℕ →
    List (List ℕ × List ℕ × Bool)
  | 0, 0, par, sTail, tTail => [(0 :: sTail, tTail, par)]
  | 0, _ + 1, _, _, _ => []
  | m + 1, 0, par, sTail, tTail => traceSubsets m 0 par sTail ((m + 1) :: tTail)
  | m + 1, k + 1, par, sTail, tTail =>
    if Nat.blt m k then []
    else
      traceSubsets m k (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail ++
        traceSubsets m (k + 1) par sTail ((m + 1) :: tTail)

private def traceM4Expected : List (List ℕ × List ℕ × Bool) :=
  [([0, 1, 2, 3], [4, 5, 6, 7], false), ([0, 1, 2, 5], [3, 4, 6, 7], false),
   ([0, 1, 2, 7], [3, 4, 5, 6], false), ([0, 1, 3, 4], [2, 5, 6, 7], false),
   ([0, 1, 3, 6], [2, 4, 5, 7], false), ([0, 1, 4, 5], [2, 3, 6, 7], false),
   ([0, 1, 4, 7], [2, 3, 5, 6], false), ([0, 1, 5, 6], [2, 3, 4, 7], false),
   ([0, 1, 6, 7], [2, 3, 4, 5], false), ([0, 2, 3, 5], [1, 4, 6, 7], false),
   ([0, 2, 3, 7], [1, 4, 5, 6], false), ([0, 2, 4, 6], [1, 3, 5, 7], false),
   ([0, 2, 5, 7], [1, 3, 4, 6], false), ([0, 3, 4, 5], [1, 2, 6, 7], false),
   ([0, 3, 4, 7], [1, 2, 5, 6], false), ([0, 3, 5, 6], [1, 2, 4, 7], false),
   ([0, 3, 6, 7], [1, 2, 4, 5], false), ([0, 4, 5, 7], [1, 2, 3, 6], false),
   ([0, 5, 6, 7], [1, 2, 3, 4], false), ([0, 1, 2, 4], [3, 5, 6, 7], true),
   ([0, 1, 2, 6], [3, 4, 5, 7], true), ([0, 1, 3, 5], [2, 4, 6, 7], true),
   ([0, 1, 3, 7], [2, 4, 5, 6], true), ([0, 1, 4, 6], [2, 3, 5, 7], true),
   ([0, 1, 5, 7], [2, 3, 4, 6], true), ([0, 2, 3, 4], [1, 5, 6, 7], true),
   ([0, 2, 3, 6], [1, 4, 5, 7], true), ([0, 2, 4, 5], [1, 3, 6, 7], true),
   ([0, 2, 4, 7], [1, 3, 5, 6], true), ([0, 2, 5, 6], [1, 3, 4, 7], true),
   ([0, 2, 6, 7], [1, 3, 4, 5], true), ([0, 3, 4, 6], [1, 2, 5, 7], true),
   ([0, 3, 5, 7], [1, 2, 4, 6], true), ([0, 4, 5, 6], [1, 2, 3, 7], true),
   ([0, 4, 6, 7], [1, 2, 3, 5], true)]

private theorem traceSubsets_m4_perm :
    (traceSubsets 7 3 false [] []).Perm traceM4Expected := by
  decide +kernel

private theorem kroneckerY0_eq : (Nat.shiftLeft 1 320 : ℤ) = (2 : ℤ) ^ 320 := by decide +kernel
private theorem kroneckerY2_eq :
    (kroneckerY2 : ℤ) = (Nat.shiftLeft 1 320 : ℤ) ^ 2 := by decide +kernel

private def evalEvenPolyAtY0Pure : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + (kroneckerY2 : ℤ) * evalEvenPolyAtY0Pure cs

private def evalListsM5Pure : List ℕ → List ℕ → Bool → ℕ × ℕ
  | [s0, s1, s2, s3], [t0, t1, t2, t3, t4, t5, t6, t7], par =>
    let cs := bladeMagPure 22 s0 s1 s2 s3
    let (pt, nt) := pf2PairPure 22 t0 t1 t2 t3 t4 t5 t6 t7
    if par then (Nat.mul cs nt, Nat.mul cs pt) else (Nat.mul cs pt, Nat.mul cs nt)
  | _, _, _ => (0, 0)

private def evalListsM6Pure : List ℕ → List ℕ → Bool → ℕ × ℕ
  | [s0, s1, s2, s3, s4, s5, s6, s7], [t0, t1, t2, t3, t4, t5, t6, t7], par =>
    let (pa, na) := pf2PairPure 30 s0 s1 s2 s3 s4 s5 s6 s7
    let (pb, nb) := pf2PairPure 30 t0 t1 t2 t3 t4 t5 t6 t7
    let pos := Nat.add (Nat.mul pa pb) (Nat.mul na nb)
    let neg := Nat.add (Nat.mul pa nb) (Nat.mul na pb)
    if par then (neg, pos) else (pos, neg)
  | _, _, _ => (0, 0)

private def m4EvenListPure : List ℤ :=
  [4465830320120, -18426562452480, 35720422982400, -43095224972800, 36816650270400,
   -21738014538240, 12661736447360, -2292869779200, 2436174140400, 254763308800, 215207952960,
   23874264960, 5071284400, 268195200, 22994400, 320320, 12870]

private def m5EvenListPure : List ℤ :=
  [17725775603742191700, 1003927326173995766400, 4575147589326263320800, -5002967022288185396160,
   -10152703343080717178760, 17996708682478726200000, -5679307289719178715600,
   -8019052421829687295200, 9104214857906943776430, -3557317781523015544320, -116898029205563548800,
   742339143220330656000, -347152302588287196000, 72058305100576354560, 1140384068909616960,
   -4467019703704272000, 1380760795798827300, -150541961420822400, 8316664938822240,
   3582382328965440, -309243642107400, 47238601924800, 1017078519600, -26726150880, 9465511770]

private def m6EvenListPure : List ℤ :=
  [108656639093091455882121691800, -1088464869074174319545545728000,
   5318174506889516654964627302400, -16767860222869455568077756518400,
   39413141819233148796281980070400, -68665200143241567896813963980800,
   103281272904656629583781486105600, -125007449747844157477063579699200,
   124447163190041591180410092163200, -111345609884277417307472304691200,
   88617988648727371296927130867200, -59443896348939732246057042201600,
   34248319980119855364931166390400, -18187118515733318049926150323200,
   9037773641518524206215550496000, -3958521784145569339542873469440,
   1468477085601996344193043055760, -479337485462335081099964160000,
   149519236121248085045619494400, -45133280783262574039660723200, 12088358584235274923179678080,
   -2661618272154068193895019520, 489690642781322769058272000, -85719567550218211588492800,
   15868045721917816108624800, -2750986150525240158136320, 370237231600199029946880,
   -34769352212608261248000, 2570110185308835312000, -233037842068173542400,
   29234092041020655360, -2293887570057008640, 99561092450391000]

private theorem kronecker_m4_check :
    2 * pairToIntPure (pf2PairPure 14 0 1 2 3 4 5 6 7) = evalEvenPolyAtY0Pure m4EvenListPure := by
  decide +kernel

private theorem kronecker_m5_check :
    6 * pairToIntPure (walkSubsetsPure 11 3 false [] [] evalListsM5Pure) =
      evalEvenPolyAtY0Pure m5EvenListPure := by
  decide +kernel

private theorem kronecker_m6_check :
    8 * pairToIntPure (walkSubsetsPure 15 7 false [] [] evalListsM6Pure) =
      evalEvenPolyAtY0Pure m6EvenListPure := by
  decide +kernel

private theorem absSum_m4_check : (m4EvenListPure.map Int.natAbs).sum < 2 ^ 313 := by decide +kernel
private theorem absSum_m5_check : (m5EvenListPure.map Int.natAbs).sum < 2 ^ 313 := by decide +kernel
private theorem absSum_m6_check : (m6EvenListPure.map Int.natAbs).sum < 2 ^ 313 := by decide +kernel

public section

open Polynomial

/-- Base `y_0 = 2^{320}` used for Kronecker substitution of Appendix polynomials. -/
def kroneckerY0 : ℕ := Nat.shiftLeft 1 320

private theorem kroneckerY0_def : kroneckerY0 = Nat.shiftLeft 1 320 := by rfl

/-- Unsigned kernel magnitude of the `\gamma(2^{320})` coordinate on `{x_0 < x_1 < x_2 < x_3}`. -/
def bladeMag (center x0 x1 x2 x3 : ℕ) : ℕ := bladeMagPure center x0 x1 x2 x3

private theorem bladeMag_def (center x0 x1 x2 x3 : ℕ) :
    bladeMag center x0 x1 x2 x3 = bladeMagPure center x0 x1 x2 x3 := by rfl

/-- Two-block signed pair-sum `(pos, neg)` for a `4 \times 2` hyperpfaffian block. -/
def pf2Pair (center : ℕ) (s0 s1 s2 s3 s4 s5 s6 s7 : ℕ) : ℕ × ℕ :=
  pf2PairPure center s0 s1 s2 s3 s4 s5 s6 s7

private theorem pf2Pair_def (center : ℕ) :
    pf2Pair center = pf2PairGen (bladeMag center) := by
  funext s0 s1 s2 s3 s4 s5 s6 s7
  rfl

/-- Signed difference `(x.1 : ℤ) - (x.2 : ℤ)` of a `(pos, neg)` accumulator pair. -/
def pairToInt (x : ℕ × ℕ) : ℤ := pairToIntPure x

/-- Definitional expansion of `pairToInt`. -/
theorem pairToInt_def (x : ℕ × ℕ) : pairToInt x = (x.1 : ℤ) - (x.2 : ℤ) := by rfl

/-- Recursive Pascal-tree accumulator over `(k + 1)`-subsets of `Fin (m + 1)` containing `0`. -/
def walkSubsets (m k : ℕ) (par : Bool) (sTail tTail : List ℕ)
    (F : List ℕ → List ℕ → Bool → ℕ × ℕ) : ℕ × ℕ :=
  walkSubsetsPure m k par sTail tTail F

private theorem walkSubsets_def : walkSubsets = walkSubsetsPure := by rfl

private def evalEvenPolyAtY0 (cs : List ℤ) : ℤ := evalEvenPolyAtY0Pure cs

private theorem evalEvenPolyAtY0_nil : evalEvenPolyAtY0 [] = 0 := by rfl
private theorem evalEvenPolyAtY0_cons (c : ℤ) (cs : List ℤ) :
    evalEvenPolyAtY0 (c :: cs) = c + (kroneckerY2 : ℤ) * evalEvenPolyAtY0 cs := by rfl

private noncomputable def polyOfEvenList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X ^ 2 * polyOfEvenList cs

private theorem eval_polyOfEvenList_kroneckerY0 :
    ∀ cs : List ℤ, (polyOfEvenList cs).eval (kroneckerY0 : ℤ) = evalEvenPolyAtY0 cs
  | [] => by simp [polyOfEvenList, evalEvenPolyAtY0_nil]
  | c :: cs => by
    have hy2 : (kroneckerY2 : ℤ) = (kroneckerY0 : ℤ) ^ 2 := by
      rw [kroneckerY0_def, kroneckerY2_eq]
    rw [polyOfEvenList, evalEvenPolyAtY0_cons, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      ← hy2, eval_polyOfEvenList_kroneckerY0 cs]

/-- Combinatorial `M = 5` leaf evaluator combining a `4`-blade with a complementary `4 \times 2`
hyperpfaffian block. -/
def evalListsM5 : List ℕ → List ℕ → Bool → ℕ × ℕ := evalListsM5Pure

/-- Definitional unfolding of `evalListsM5` on `4`-element and `8`-element sorted index lists. -/
theorem evalListsM5_cons (s0 s1 s2 s3 t0 t1 t2 t3 t4 t5 t6 t7 : ℕ) (par : Bool) :
    evalListsM5 [s0, s1, s2, s3] [t0, t1, t2, t3, t4, t5, t6, t7] par =
      let cs := bladeMag 22 s0 s1 s2 s3
      let (pt, nt) := pf2Pair 22 t0 t1 t2 t3 t4 t5 t6 t7
      if par then (Nat.mul cs nt, Nat.mul cs pt) else (Nat.mul cs pt, Nat.mul cs nt) := by
  simp only [evalListsM5, evalListsM5Pure, bladeMag, pf2Pair]

/-- Combinatorial `M = 6` leaf evaluator pairing two complementary `4 \times 2` hyperpfaffian
blocks. -/
def evalListsM6 : List ℕ → List ℕ → Bool → ℕ × ℕ := evalListsM6Pure

/-- Definitional unfolding of `evalListsM6` on two `8`-element sorted index lists. -/
theorem evalListsM6_cons (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 : ℕ) (par : Bool) :
    evalListsM6 [s0, s1, s2, s3, s4, s5, s6, s7] [t0, t1, t2, t3, t4, t5, t6, t7] par =
      let (pa, na) := pf2Pair 30 s0 s1 s2 s3 s4 s5 s6 s7
      let (pb, nb) := pf2Pair 30 t0 t1 t2 t3 t4 t5 t6 t7
      let pos := Nat.add (Nat.mul pa pb) (Nat.mul na nb)
      let neg := Nat.add (Nat.mul pa nb) (Nat.mul na pb)
      if par then (neg, pos) else (pos, neg) := by
  simp only [evalListsM6, evalListsM6Pure, pf2Pair]

private def shiftDelta (M' : ℕ) (u : Set.powersetCard (Fin (4 * M')) 4) : ℤ :=
  (∑ k : Fin 4, (Set.powersetCard.ofFinEmbEquiv.symm u k : ℤ)) - 2 * (4 * (M' : ℤ) - 1)

private def wronskBladeInt {N : ℕ} (u : Set.powersetCard (Fin N) 4) : ℤ :=
  monomialWronskianCoeff (fun k : Fin 4 ↦ (Set.powersetCard.ofFinEmbEquiv.symm u k : ℕ))

private noncomputable def gammaCoordPoly (M' : ℕ)
    (u : Set.powersetCard (Fin (4 * M')) 4) : Polynomial ℤ :=
  pairLaurentCoeffPoly 16 (shiftDelta M' u) * C (wronskBladeInt u)

/-- Polynomial `(M')! \cdot \mathrm{PF}(\gamma(X)) \in \mathbb{Z}[X]` for `\beta = 16`. -/
noncomputable def appendixGammaHyperpfaffianPoly (M' : ℕ) : Polynomial ℤ :=
  (M'.factorial : Polynomial ℤ) * exteriorPower.hyperpfaffianCoeff 4 M' (gammaCoordPoly M')

private theorem appendixGammaHyperpfaffianPoly_def (M' : ℕ) :
    appendixGammaHyperpfaffianPoly M' =
      (M'.factorial : Polynomial ℤ) *
        exteriorPower.hyperpfaffianCoeff 4 M' (gammaCoordPoly M') := by rfl

private theorem basis_repr_sum_smul {R N ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Fintype ι] (B : Module.Basis ι R N) (f : ι → R) (s : ι) :
    B.repr (∑ t : ι, f t • B t) s = f s := by
  classical
  rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single s]
  · simp [Module.Basis.coord_apply]
  · intro t _ ht
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right ht, smul_zero]
  · simp

private theorem repr_circularShiftFourVec (R : Type*) [CommRing R] (M' : ℕ) (j : ℤ)
    (u : Set.powersetCard (Fin (4 * M')) 4) :
    ((Pi.basisFun R (Fin (4 * M'))).exteriorPower 4).repr (circularShiftFourVec R M' j) u =
      if shiftDelta M' u = j then (wronskBladeInt u : R) else 0 := by
  have hsum : circularShiftFourVec R M' j =
      ∑ t : Set.powersetCard (Fin (4 * M')) 4,
        (if shiftDelta M' t = j then (wronskBladeInt t : R) else 0) •
          (Pi.basisFun R (Fin (4 * M'))).exteriorPower 4 t := by
    rw [circularShiftFourVec_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (if shiftDelta M' t = j then (wronskBladeInt t : R) • _ else 0) = _
    split_ifs <;> simp
  rw [hsum]
  exact basis_repr_sum_smul _ _ u

private theorem repr_appendixGammaFourVec (R : Type*) [CommRing R] (M' : ℕ) (y : R)
    (u : Set.powersetCard (Fin (4 * M')) 4) :
    ((Pi.basisFun R (Fin (4 * M'))).exteriorPower 4).repr (appendixGammaFourVec R M' y) u =
      eval₂RingHom (Int.castRingHom R) y (gammaCoordPoly M' u) := by
  rw [← Module.Basis.coord_apply, appendixGammaFourVec_def, map_sum]
  simp_rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, repr_circularShiftFourVec]
  by_cases hmem : shiftDelta M' u ∈ Finset.Icc (-16 : ℤ) 16
  · rw [Finset.sum_eq_single (shiftDelta M' u)]
    · rw [gammaCoordPoly, coe_eval₂RingHom, eval₂_mul, eval₂_C]; simp
    · intro j _ hj; exact mul_eq_zero_of_right _ (ite_eq_right (Ne.symm hj))
    · intro hnot; exact absurd hmem hnot
  · have hlt : 16 < (shiftDelta M' u).natAbs := by rw [Finset.mem_Icc] at hmem; omega
    have hzero : ∑ j ∈ Finset.Icc (-16 : ℤ) 16,
        (pairLaurentCoeffPoly 16 j).eval₂ (Int.castRingHom R) y *
          (if shiftDelta M' u = j then (wronskBladeInt u : R) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : shiftDelta M' u ≠ j := fun h ↦ hmem (h ▸ hj)
        simp [hne]
    rw [hzero, gammaCoordPoly, pairLaurentCoeffPoly_eq_zero_of_lt hlt, zero_mul, map_zero]

/-- Evaluating `appendixGammaHyperpfaffianPoly M'` at any `y : R` equals
`(M')! * \mathrm{PF}(\gamma(y))` over any `[CommRing R]`. -/
theorem eval₂_appendixGammaHyperpfaffianPoly (R : Type*) [CommRing R] (M' : ℕ) (y : R) :
    (appendixGammaHyperpfaffianPoly M').eval₂ (Int.castRingHom R) y =
      (M'.factorial : R) * exteriorPower.hyperpfaffian 4 M'
        (Pi.basisFun R (Fin (4 * M'))) (appendixGammaFourVec R M' y) := by
  let φ : Polynomial ℤ →+* R := eval₂RingHom (Int.castRingHom R) y
  change φ (appendixGammaHyperpfaffianPoly M') = _
  rw [appendixGammaHyperpfaffianPoly_def, map_mul, map_natCast, RingHom.map_hyperpfaffianCoeff,
    exteriorPower.hyperpfaffian_def]
  congr 2; funext u; exact (repr_appendixGammaFourVec R M' y u).symm

private theorem eval_appendixGammaHyperpfaffianPoly_int (M' : ℕ) (y : ℤ) :
    (appendixGammaHyperpfaffianPoly M').eval y =
      (M'.factorial : ℤ) * exteriorPower.hyperpfaffian 4 M'
        (Pi.basisFun ℤ (Fin (4 * M'))) (appendixGammaFourVec ℤ M' y) := by
  have h := eval₂_appendixGammaHyperpfaffianPoly ℤ M' y
  rwa [Int.castRingHom_int, eval₂_id] at h

private noncomputable def polyL1 (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

private theorem polyL1_nonneg (p : Polynomial ℤ) : 0 ≤ polyL1 p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_coeff_le_polyL1 (p : Polynomial ℤ) (d : ℕ) : |p.coeff d| ≤ polyL1 p := by
  by_cases hd : d ∈ p.support
  · exact Finset.single_le_sum (f := fun i ↦ |p.coeff i|) (fun _ _ ↦ abs_nonneg _) hd
  · simp only [mem_support_iff, not_not] at hd; rw [hd, abs_zero]; exact polyL1_nonneg p

private theorem polyL1_monomial (n : ℕ) (a : ℤ) : polyL1 (monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [polyL1]
  · rw [polyL1, support_monomial n ha, Finset.sum_singleton, coeff_monomial_same]

private theorem polyL1_C (a : ℤ) : polyL1 (C a) = |a| := by
  rw [← monomial_zero_left, polyL1_monomial]

private theorem polyL1_add_le (p q : Polynomial ℤ) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  calc polyL1 (p + q)
      ≤ ∑ i ∈ p.support ∪ q.support, |(p + q).coeff i| :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ i ∈ p.support ∪ q.support, (|p.coeff i| + |q.coeff i|) :=
        Finset.sum_le_sum fun i _ ↦ by rw [coeff_add]; exact abs_add_le _ _
    _ = polyL1 p + polyL1 q := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            simp only [mem_support_iff, not_not] at hi; rw [hi, abs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
            simp only [mem_support_iff, not_not] at hi; rw [hi, abs_zero]]; rfl

private theorem polyL1_sub_le (p q : Polynomial ℤ) : polyL1 (p - q) ≤ polyL1 p + polyL1 q := by
  rw [sub_eq_add_neg]; refine (polyL1_add_le p (-q)).trans ?_; simp [polyL1, support_neg]

private theorem polyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := polyL1_add_le (f a) (∑ i ∈ s, f i); linarith

private theorem poly_eq_sum_support (p : Polynomial ℤ) :
    (∑ n ∈ p.support, monomial n (p.coeff n)) = p := by
  ext d; rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d (fun n _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hd h)]; simp
  · rw [Finset.sum_eq_zero fun n hn ↦ ite_eq_right (fun hnd : n = d ↦ hd (hnd ▸ hn))]
    simp only [mem_support_iff, not_not] at hd; exact hd.symm

private theorem polyL1_monomial_mul_le (n : ℕ) (a : ℤ) (q : Polynomial ℤ) :
    polyL1 (monomial n a * q) ≤ |a| * polyL1 q := by
  conv_lhs => rw [← poly_eq_sum_support q]
  rw [Finset.mul_sum]
  refine (polyL1_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ q.support,
      polyL1 (monomial n a * monomial m (q.coeff m)) = |a| * |q.coeff m| :=
    fun m _ ↦ by rw [monomial_mul_monomial, polyL1_monomial, abs_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; exact le_rfl

private theorem polyL1_mul_le (p q : Polynomial ℤ) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  conv_lhs => rw [← poly_eq_sum_support p]
  rw [Finset.sum_mul]
  refine (polyL1_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ ↦ polyL1_monomial_mul_le n (p.coeff n) q).trans ?_
  rw [← Finset.sum_mul]; exact le_rfl

private theorem polyL1_zsmul_le (z : ℤ) (p : Polynomial ℤ) : polyL1 (z • p) ≤ |z| * polyL1 p := by
  rw [show z • p = monomial 0 z * p by rw [monomial_zero_left, smul_eq_C_mul]]
  exact polyL1_monomial_mul_le 0 z p

private theorem eq_zero_of_eval_eq_zero_of_abs_coeff_lt {D : Polynomial ℤ} {B : ℤ}
    (hB : 2 ≤ B) (hcoeff : ∀ d : ℕ, |D.coeff d| < B) (heval : D.eval B = 0) : D = 0 := by
  by_contra hD
  let n := D.natDegree
  have hBpos : 0 < B := by omega
  have hlead : 1 ≤ |D.coeff n| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hD)
  have hsum := D.eval_eq_sum_range B
  rw [heval, Finset.sum_range_succ] at hsum
  have heq : D.coeff n * B ^ n = -(∑ d ∈ Finset.range n, D.coeff d * B ^ d) := by linarith
  have hgeom : ∀ k : ℕ, (∑ d ∈ Finset.range k, (B - 1) * B ^ d) = B ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hBn : 0 ≤ B ^ n := pow_nonneg hBpos.le n
  have hlt : B ^ n ≤ B ^ n - 1 := calc
    B ^ n = 1 * B ^ n := (one_mul _).symm
    _ ≤ |D.coeff n| * B ^ n := mul_le_mul_of_nonneg_right hlead hBn
    _ = |∑ d ∈ Finset.range n, D.coeff d * B ^ d| := by
        rw [← abs_of_nonneg hBn, ← abs_mul, heq, abs_neg]
    _ ≤ ∑ d ∈ Finset.range n, |D.coeff d * B ^ d| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.range n, |D.coeff d| * B ^ d :=
        Finset.sum_congr rfl fun d _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hBpos.le d)]
    _ ≤ ∑ d ∈ Finset.range n, (B - 1) * B ^ d := Finset.sum_le_sum fun d _ ↦
        mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt (hcoeff d)) (pow_nonneg hBpos.le d)
    _ = B ^ n - 1 := hgeom n
  omega

private theorem choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private theorem polyL1_gammaCoordPoly_le {M' : ℕ} (hM' : M' ≤ 4)
    (u : Set.powersetCard (Fin (4 * M')) 4) : polyL1 (gammaCoordPoly M' u) ≤ 2 ^ 61 := by
  have hb : polyL1 (pairLaurentCoeffPoly 16 (shiftDelta M' u)) ≤ 2 ^ 37 := by
    rw [pairLaurentCoeffPoly_def]
    refine (polyL1_sum_le _ _).trans ?_
    have hterm : ∀ ℓ ∈ Finset.Icc (shiftDelta M' u).natAbs 16,
        polyL1 (if Even (ℓ + (shiftDelta M' u).natAbs) then
            monomial (16 - ℓ) ((Nat.choose 16 ℓ : ℤ) *
              (ℓ.choose ((ℓ + (shiftDelta M' u).natAbs) / 2) : ℤ) * (-1) ^ (16 - ℓ))
          else 0) ≤ 2 ^ 32 := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      split_ifs
      · rw [polyL1_monomial, abs_mul, abs_mul, abs_neg_one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : (Nat.choose 16 ℓ : ℤ) ≤ 2 ^ 16 := by exact_mod_cast choose_le_two_pow 16 ℓ
        have h2 : (ℓ.choose ((ℓ + (shiftDelta M' u).natAbs) / 2) : ℤ) ≤ 2 ^ 16 := by
          exact_mod_cast (choose_le_two_pow ℓ _).trans (Nat.pow_le_pow_right (by decide) hℓ.2)
        calc (Nat.choose 16 ℓ : ℤ) * (ℓ.choose ((ℓ + (shiftDelta M' u).natAbs) / 2) : ℤ)
            ≤ (2 ^ 16 : ℤ) * 2 ^ 16 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = 2 ^ 32 := by norm_num
      · simp [polyL1]
    have hsub : Finset.Icc (shiftDelta M' u).natAbs 16 ⊆ Finset.range 17 := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
    calc ∑ ℓ ∈ Finset.Icc (shiftDelta M' u).natAbs 16, _
        ≤ ∑ _ℓ ∈ Finset.Icc (shiftDelta M' u).natAbs 16, (2 ^ 32 : ℤ) := Finset.sum_le_sum hterm
      _ ≤ ∑ _ℓ ∈ Finset.range 17, (2 ^ 32 : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 ^ 37 := by norm_num
  have hw : |wronskBladeInt u| ≤ 2 ^ 24 := by
    let t : Fin 4 → ℕ := fun k ↦ (Set.powersetCard.ofFinEmbEquiv.symm u k : ℕ)
    have ht : StrictMono t := (Set.powersetCard.ofFinEmbEquiv.symm u).strictMono
    have hpos : 0 < wronskBladeInt u := monomialWronskianCoeff_pos_of_strictMono ht
    rw [abs_of_pos hpos]
    have hfac : (1 : ℤ) ≤ ∏ l : Fin 4, (l.1.factorial : ℤ) := by
      have : (∏ l : Fin 4, (l.1.factorial : ℤ)) = 12 := by decide
      omega
    have hdiff (a b : Fin 4) (hab : a < b) : 0 ≤ (t b : ℤ) - t a ∧ (t b : ℤ) - t a ≤ 16 := by
      have hlt : t a < t b := ht hab
      have htb : t b < 4 * M' := Fin.isLt (Set.powersetCard.ofFinEmbEquiv.symm u b)
      omega
    have hb01 := hdiff 0 1 (by decide); have hb02 := hdiff 0 2 (by decide)
    have hb03 := hdiff 0 3 (by decide); have hb12 := hdiff 1 2 (by decide)
    have hb13 := hdiff 1 3 (by decide); have hb23 := hdiff 2 3 (by decide)
    have hp12 : ((t 1 : ℤ) - t 0) * ((t 2 : ℤ) - t 0) ≤ 16 * 16 :=
      mul_le_mul hb01.2 hb02.2 hb02.1 (by positivity)
    have hp123 : (((t 1 : ℤ) - t 0) * ((t 2 : ℤ) - t 0)) * ((t 3 : ℤ) - t 0) ≤ (16 * 16) * 16 :=
      mul_le_mul hp12 hb03.2 hb03.1 (by positivity)
    have hp45 : ((t 2 : ℤ) - t 1) * ((t 3 : ℤ) - t 1) ≤ 16 * 16 :=
      mul_le_mul hb12.2 hb13.2 hb13.1 (by positivity)
    have hp456 : (((t 2 : ℤ) - t 1) * ((t 3 : ℤ) - t 1)) * ((t 3 : ℤ) - t 2) ≤ (16 * 16) * 16 :=
      mul_le_mul hp45 hb23.2 hb23.1 (by positivity)
    have hout : (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ))) ≤ 2 ^ 24 := by
      rw [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
        show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
        show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide]
      simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton, Finset.prod_empty, mul_one]
      calc (((t 1 : ℤ) - t 0) * (((t 2 : ℤ) - t 0) * ((t 3 : ℤ) - t 0))) *
            (((t 2 : ℤ) - t 1) * ((t 3 : ℤ) - t 1)) * ((t 3 : ℤ) - t 2)
          = ((((t 1 : ℤ) - t 0) * ((t 2 : ℤ) - t 0)) * ((t 3 : ℤ) - t 0)) *
              ((((t 2 : ℤ) - t 1) * ((t 3 : ℤ) - t 1)) * ((t 3 : ℤ) - t 2)) := by ring
        _ ≤ ((16 * 16 : ℤ) * 16) * ((16 * 16) * 16) :=
            mul_le_mul hp123 hp456 (mul_nonneg (mul_nonneg hb12.1 hb13.1) hb23.1) (by positivity)
        _ = 2 ^ 24 := by norm_num
    have hm1 : wronskBladeInt u ≤ (∏ l : Fin 4, (l.1.factorial : ℤ)) * wronskBladeInt u :=
      le_mul_of_one_le_left hpos.le hfac
    calc wronskBladeInt u ≤ _ := hm1
      _ = ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ)) :=
          prod_factorial_mul_monomialWronskianCoeff t
      _ ≤ 2 ^ 24 := hout
  calc polyL1 (gammaCoordPoly M' u)
      ≤ polyL1 (pairLaurentCoeffPoly 16 (shiftDelta M' u)) * polyL1 (C (wronskBladeInt u)) :=
        polyL1_mul_le _ _
    _ = polyL1 (pairLaurentCoeffPoly 16 (shiftDelta M' u)) * |wronskBladeInt u| := by rw [polyL1_C]
    _ ≤ (2 ^ 37 : ℤ) * 2 ^ 24 := mul_le_mul hb hw (abs_nonneg _) (by positivity)
    _ = 2 ^ 61 := by norm_num

private theorem polyL1_hyperpfaffianCoeff_le :
    ∀ {m : ℕ} (_hm : m ≤ 4) (c : Set.powersetCard (Fin (4 * m)) 4 → Polynomial ℤ)
      (_hc : ∀ s, polyL1 (c s) ≤ 2 ^ 61),
      polyL1 (exteriorPower.hyperpfaffianCoeff 4 m c) ≤ (2 ^ 77 : ℤ) ^ m
  | 0, _, _, _ => by
    rw [exteriorPower.hyperpfaffianCoeff_zero, pow_zero,
      show (1 : Polynomial ℤ) = monomial 0 1 by simp, polyL1_monomial]; norm_num
  | m + 1, hm, c, hc => by
    rw [exteriorPower.hyperpfaffianCoeff_succ_of_pos (by decide : 0 < 4)]
    refine (polyL1_sum_le _ _).trans ?_
    have hcard : Fintype.card (Set.powersetCard (Fin (4 * (m + 1))) 4) ≤ 2 ^ 16 := by
      refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
      rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hterm : ∀ s ∈ (Finset.univ : Finset (Set.powersetCard (Fin (4 * (m + 1))) 4)),
        polyL1 (if (⟨0, by omega⟩ : Fin (4 * (m + 1))) ∈ s.val then
            (Set.powersetCard.sign s : ℤ) •
              (c s * exteriorPower.hyperpfaffianCoeff 4 m
                (fun u ↦ c (exteriorPower.mapOrderEmb (exteriorPower.complOrderEmb 4 m s) u)))
          else 0) ≤ (2 ^ 61 : ℤ) * (2 ^ 77 : ℤ) ^ m := fun s _ ↦ by
      split_ifs
      · have hsign : |(Set.powersetCard.sign s : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Set.powersetCard.sign s) with h | h <;> simp [h]
        refine (polyL1_zsmul_le _ _).trans ?_; rw [hsign, one_mul]
        exact (polyL1_mul_le _ _).trans
          (mul_le_mul (hc s) (polyL1_hyperpfaffianCoeff_le (by omega) _ fun u ↦ hc _)
            (polyL1_nonneg _) (by positivity))
      · simp [polyL1]
    calc ∑ s : Set.powersetCard (Fin (4 * (m + 1))) 4, _
        ≤ ∑ _s : Set.powersetCard (Fin (4 * (m + 1))) 4, ((2 ^ 61 : ℤ) * (2 ^ 77 : ℤ) ^ m) :=
          Finset.sum_le_sum hterm
      _ = (Fintype.card (Set.powersetCard (Fin (4 * (m + 1))) 4) : ℤ) *
            ((2 ^ 61 : ℤ) * (2 ^ 77 : ℤ) ^ m) := by simp
      _ ≤ (2 ^ 16 : ℤ) * ((2 ^ 61 : ℤ) * (2 ^ 77 : ℤ) ^ m) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (2 ^ 77 : ℤ) ^ (m + 1) := by ring

private theorem polyL1_appendixGammaHyperpfaffianPoly_le {M' : ℕ} (hM' : M' ≤ 4) :
    polyL1 (appendixGammaHyperpfaffianPoly M') ≤ (2 : ℤ) ^ 313 := by
  have hfac : (M'.factorial : ℤ) ≤ 2 ^ 5 := by
    have : M'.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hM'
    have h4 : (4 : ℕ).factorial = 24 := by decide
    omega
  have hlhs : appendixGammaHyperpfaffianPoly M' =
      (M'.factorial : ℤ) • exteriorPower.hyperpfaffianCoeff 4 M' (gammaCoordPoly M') := by
    rw [appendixGammaHyperpfaffianPoly_def, zsmul_eq_mul, Int.cast_natCast]
  rw [hlhs]
  calc polyL1 ((M'.factorial : ℤ) • exteriorPower.hyperpfaffianCoeff 4 M' (gammaCoordPoly M'))
      ≤ |(M'.factorial : ℤ)| * polyL1 (exteriorPower.hyperpfaffianCoeff 4 M' (gammaCoordPoly M')) :=
        polyL1_zsmul_le _ _
    _ ≤ (2 : ℤ) ^ 5 * (2 ^ 77 : ℤ) ^ M' := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hfac (polyL1_hyperpfaffianCoeff_le hM' _ (polyL1_gammaCoordPoly_le hM'))
          (polyL1_nonneg _) (by positivity)
    _ ≤ (2 : ℤ) ^ 5 * ((2 : ℤ) ^ 77) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hM') (by positivity)
    _ = (2 : ℤ) ^ 313 := by rw [← pow_mul, ← pow_add]

private theorem polyL1_polyOfEvenList_le :
    ∀ cs : List ℤ, polyL1 (polyOfEvenList cs) ≤ ((cs.map Int.natAbs).sum : ℤ)
  | [] => by simp [polyOfEvenList, polyL1]
  | c :: cs => by
    rw [polyOfEvenList, show X ^ 2 * polyOfEvenList cs = monomial 2 1 * polyOfEvenList cs
      by rw [monomial_one_right_eq_X_pow]]
    calc polyL1 (C c + monomial 2 1 * polyOfEvenList cs)
        ≤ polyL1 (C c) + polyL1 (monomial 2 1 * polyOfEvenList cs) := polyL1_add_le _ _
      _ ≤ |c| + 1 * polyL1 (polyOfEvenList cs) := by
          rw [polyL1_C]; exact add_le_add_right (polyL1_monomial_mul_le 2 1 _) _
      _ ≤ (((c :: cs).map Int.natAbs).sum : ℤ) := by
          rw [one_mul, Int.abs_eq_natAbs]; simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          exact add_le_add_right (polyL1_polyOfEvenList_le cs) _

private theorem neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have hmul : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  rcases Nat.even_or_odd b with hb | hb <;> rw [hb.neg_one_pow] at hmul ⊢ <;> linarith

private theorem foldr_add_acc (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), l.foldr (fun ℓ a ↦ f ℓ + a) acc = (l.map f).sum + acc
  | [], acc => by simp
  | x :: xs, acc => by rw [List.foldr_cons, foldr_add_acc f xs acc]; simp [Nat.add_assoc]

private theorem range_map_sum (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ ℓ ∈ Finset.range m, f ℓ
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, range_map_sum f m]

private theorem eval_pairLaurentCoeffPoly_16_kroneckerY0 (j : ℤ) :
    (pairLaurentCoeffPoly 16 j).eval (kroneckerY0 : ℤ) =
      (-1 : ℤ) ^ j.natAbs * (bMagAtY0 j.natAbs : ℤ) := by
  by_cases hja : j.natAbs ≤ 16
  · have hb : bMagAtY0 j.natAbs = bMag16Pure kroneckerY0 j.natAbs := by
      simpa [kroneckerY0_def] using
        beq_iff_eq.mp (List.all_eq_true.mp bMagAtY0_all_eq j.natAbs (List.mem_range.mpr (by omega)))
    have hland : ∀ m < 33, (Nat.beq (Nat.land m 1) 0 = true) ↔ Even m := by decide
    let g : ℕ → ℕ := fun ℓ ↦
      if j.natAbs ≤ ℓ ∧ Even (ℓ + j.natAbs) then
        Nat.choose 16 ℓ * ℓ.choose ((ℓ + j.natAbs) / 2) * kroneckerY0 ^ (16 - ℓ)
      else 0
    have hbp : bMag16Pure kroneckerY0 j.natAbs = ∑ ℓ ∈ Finset.range 17, g ℓ := by
      rw [bMag16Pure, ← range_map_sum g 17, ← Nat.add_zero ((List.range 17).map g).sum,
        ← foldr_add_acc g (List.range 17) 0]
      have hcongr : ∀ (l : List ℕ) (_hl : ∀ ℓ ∈ l, ℓ < 17),
          l.foldr (fun ℓ acc ↦
            if (Nat.ble j.natAbs ℓ && Nat.beq (Nat.land (Nat.add ℓ j.natAbs) 1) 0) = true then
              Nat.add (Nat.mul (Nat.mul (choosePure 16 ℓ)
                (choosePure ℓ (Nat.div (Nat.add ℓ j.natAbs) 2)))
                (kroneckerY0 ^ (16 - ℓ))) acc
            else acc) 0 = l.foldr (fun ℓ acc ↦ g ℓ + acc) 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
          have ha : a < 17 := hl a List.mem_cons_self
          rw [List.foldr_cons, List.foldr_cons, ih (fun ℓ hℓ ↦ hl ℓ (List.mem_cons_of_mem a hℓ))]
          have hev_eq :
              (Nat.beq (Nat.land (Nat.add a j.natAbs) 1) 0 = true) ↔ Even (a + j.natAbs) :=
            hland (a + j.natAbs) (by omega)
          dsimp only [g]
          simp only [Nat.add_eq]
          by_cases h1 : (Nat.ble j.natAbs a && Nat.beq (Nat.land (a + j.natAbs) 1) 0) = true
          · have h2 : j.natAbs ≤ a ∧ Even (a + j.natAbs) := by
              obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp h1
              exact ⟨Nat.ble_eq.mp hb1, hev_eq.mp (by simpa [Nat.add_eq] using hb2)⟩
            simp only [h1, h2, and_self, ↓reduceIte, choosePure_eq_choose, Nat.mul_eq]; rfl
          · have h2 : ¬ (j.natAbs ≤ a ∧ Even (a + j.natAbs)) := fun hc ↦
              h1 (Bool.and_eq_true_iff.mpr
                ⟨Nat.ble_eq.mpr hc.1, by simpa [Nat.add_eq] using hev_eq.mpr hc.2⟩)
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact hcongr (List.range 17) fun ℓ hℓ ↦ List.mem_range.mp hℓ
    rw [hb, hbp, Nat.cast_sum, Finset.mul_sum, pairLaurentCoeffPoly_def, ← coe_evalRingHom, map_sum]
    have hsub : Finset.Icc j.natAbs 16 ⊆ Finset.range 17 := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      by_cases hev : Even (ℓ + j.natAbs)
      · have hpar : (-1 : ℤ) ^ (16 - ℓ) = (-1 : ℤ) ^ j.natAbs := by
          refine neg_one_pow_eq_of_even_add ?_
          obtain ⟨r, hr⟩ := hev; exact ⟨8 + j.natAbs - r, by omega⟩
        simp only [hev, hℓ.1, and_self, ↓reduceIte, coe_evalRingHom, eval_monomial, hpar, g]
        push_cast; ring
      · simp [hev, g]
    · intro ℓ hℓr hnot
      rw [Finset.mem_Icc] at hnot
      have hle' : ¬ (j.natAbs ≤ ℓ ∧ Even (ℓ + j.natAbs)) := fun h ↦
        hnot ⟨h.1, by have := Finset.mem_range.mp hℓr; omega⟩
      simp [g, hle']
  · have hlt : 16 < j.natAbs := by omega
    obtain ⟨k, hk⟩ : ∃ k, j.natAbs = k + 17 := ⟨j.natAbs - 17, by omega⟩
    rw [pairLaurentCoeffPoly_eq_zero_of_lt hlt, eval_zero, hk]
    change (0 : ℤ) = _ * ((0 : ℕ) : ℤ); simp

/-- Unsigned `4`-vector over `\mathbb{Z}^{4M'}` obtained after removing the alternating diagonal
sign gauge `i \mapsto (-1)^i` from `\gamma(2^{320})`. -/
noncomputable def gammaPosFourVec (M' : ℕ) : ⋀[ℤ]^4 (Fin (4 * M') → ℤ) :=
  ∑ u : Set.powersetCard (Fin (4 * M')) 4,
    (let e := Set.powersetCard.ofFinEmbEquiv.symm u
     (bladeMag (2 * (4 * M' - 1)) (e 0) (e 1) (e 2) (e 3) : ℤ)) •
      (Pi.basisFun ℤ (Fin (4 * M'))).exteriorPower 4 u

/-- Definitional expansion of `gammaPosFourVec`. -/
theorem gammaPosFourVec_def (M' : ℕ) :
    gammaPosFourVec M' =
      ∑ u : Set.powersetCard (Fin (4 * M')) 4,
        (let e := Set.powersetCard.ofFinEmbEquiv.symm u
         (bladeMag (2 * (4 * M' - 1)) (e 0) (e 1) (e 2) (e 3) : ℤ)) •
          (Pi.basisFun ℤ (Fin (4 * M'))).exteriorPower 4 u := by rfl

private theorem eval_gammaCoordPoly_kroneckerY0 {M' : ℕ} (_hM' : 1 ≤ M')
    (u : Set.powersetCard (Fin (4 * M')) 4) :
    (gammaCoordPoly M' u).eval (kroneckerY0 : ℤ) =
      (∏ i ∈ u.val, (-1 : ℤ) ^ (i : ℕ)) *
        (let e := Set.powersetCard.ofFinEmbEquiv.symm u
         (bladeMag (2 * (4 * M' - 1)) (e 0) (e 1) (e 2) (e 3) : ℤ)) := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm u
  rw [gammaCoordPoly, eval_mul, eval_C, eval_pairLaurentCoeffPoly_16_kroneckerY0]
  have hsum_u : ∑ k : Fin 4, (e k : ℕ) = ∑ i ∈ u.val, (i : ℕ) :=
    Set.powersetCard.sum_comp_ofFinEmbEquiv_symm u (fun i : Fin (4 * M') ↦ (i : ℕ))
  have hsum_z : (∑ k : Fin 4, (e k : ℤ)) = ((∑ i ∈ u.val, (i : ℕ) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact_mod_cast hsum_u
  have hpar : (-1 : ℤ) ^ (shiftDelta M' u).natAbs = ∏ i ∈ u.val, (-1 : ℤ) ^ (i : ℕ) := by
    rw [Finset.prod_pow_eq_pow_sum]
    refine neg_one_pow_eq_of_even_add ?_
    have hsd : shiftDelta M' u = ((∑ i ∈ u.val, (i : ℕ) : ℕ) : ℤ) - 2 * (4 * (M' : ℤ) - 1) := by
      dsimp only [shiftDelta]
      rw [show (∑ k : Fin 4, ((Set.powersetCard.ofFinEmbEquiv.symm u k : Fin (4 * M')) : ℤ)) =
        ∑ k : Fin 4, (e k : ℤ) from rfl, hsum_z]
    rcases Int.natAbs_eq (shiftDelta M' u) with hna | hna <;>
      exact ⟨((shiftDelta M' u).natAbs + ∑ i ∈ u.val, (i : ℕ)) / 2, by omega⟩
  rw [hpar, mul_assoc]; congr 1
  let P : ℕ := (((e 1 : ℕ) - (e 0 : ℕ)) * ((e 2 : ℕ) - (e 0 : ℕ)) * ((e 3 : ℕ) - (e 0 : ℕ))) *
    (((e 2 : ℕ) - (e 1 : ℕ)) * ((e 3 : ℕ) - (e 1 : ℕ)) * ((e 3 : ℕ) - (e 2 : ℕ)))
  have he01 : (e 0 : ℕ) < (e 1 : ℕ) := e.strictMono (by decide : (0 : Fin 4) < 1)
  have he12 : (e 1 : ℕ) < (e 2 : ℕ) := e.strictMono (by decide : (1 : Fin 4) < 2)
  have he23 : (e 2 : ℕ) < (e 3 : ℕ) := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hw_eq : 12 * wronskBladeInt u = (P : ℤ) := by
    have h12 : (∏ l : Fin 4, (l.1.factorial : ℤ)) = 12 := by decide
    have hpf := prod_factorial_mul_monomialWronskianCoeff (fun k : Fin 4 ↦ (e k : ℕ))
    rw [h12] at hpf
    rw [show wronskBladeInt u = monomialWronskianCoeff (fun k : Fin 4 ↦ (e k : ℕ)) from rfl, hpf,
      Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
      show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide]
    simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton, Finset.prod_empty, mul_one, P]
    push_cast [Nat.cast_sub he01.le, Nat.cast_sub (he01.trans he12).le,
      Nat.cast_sub ((he01.trans he12).trans he23).le, Nat.cast_sub he12.le,
      Nat.cast_sub (he12.trans he23).le, Nat.cast_sub he23.le]
    ring
  have hdiv : ((P / 12 : ℕ) : ℤ) = wronskBladeInt u := by omega
  let s : ℕ := ((e 0 : ℕ) + (e 1 : ℕ)) + ((e 2 : ℕ) + (e 3 : ℕ))
  let c : ℕ := 2 * (4 * M' - 1)
  have hja : (if Nat.ble c s then s - c else c - s) = (shiftDelta M' u).natAbs := by
    have hsd : shiftDelta M' u = (s : ℤ) - (c : ℤ) := by
      dsimp only [shiftDelta, e, s, c]; rw [Fin.sum_univ_four]; omega
    rcases Int.natAbs_eq (shiftDelta M' u) with hna | hna <;>
    · cases hble : Nat.ble c s
      · rw [← Bool.not_eq_true, Nat.ble_eq] at hble
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [Nat.ble_eq] at hble; simp only [↓reduceIte]; omega
  dsimp only
  rw [bladeMag_def, bladeMagPure]
  change (bMagAtY0 (shiftDelta M' u).natAbs : ℤ) * wronskBladeInt u =
    ((if Nat.ble (if Nat.ble c s then s - c else c - s) 16 then
        bMagAtY0 (if Nat.ble c s then s - c else c - s) * (P / 12)
      else 0 : ℕ) : ℤ)
  rw [hja]
  cases hble16 : Nat.ble (shiftDelta M' u).natAbs 16
  · rw [← Bool.not_eq_true, Nat.ble_eq] at hble16
    have hgt : 16 < (shiftDelta M' u).natAbs := by omega
    obtain ⟨k, hk⟩ : ∃ k, (shiftDelta M' u).natAbs = k + 17 :=
      ⟨(shiftDelta M' u).natAbs - 17, by omega⟩
    rw [hk]; change ((0 : ℕ) : ℤ) * _ = _; simp
  · simp [Nat.cast_mul, hdiv]

/-- Evaluates `appendixGammaHyperpfaffianPoly M'` at `kroneckerY0` via the unsigned `4`-vector
`gammaPosFourVec M'` after removing the unit-determinant alternating sign gauge. -/
theorem eval_appendixGammaHyperpfaffianPoly_kroneckerY0 {M' : ℕ} (hM' : 1 ≤ M') :
    (appendixGammaHyperpfaffianPoly M').eval (kroneckerY0 : ℤ) =
      (M'.factorial : ℤ) * exteriorPower.hyperpfaffian 4 M'
        (Pi.basisFun ℤ (Fin (4 * M'))) (gammaPosFourVec M') := by
  rw [eval_appendixGammaHyperpfaffianPoly_int]
  congr 1
  let b := Pi.basisFun ℤ (Fin (4 * M'))
  let d : Fin (4 * M') → ℤ := fun i ↦ (-1 : ℤ) ^ (i : ℕ)
  let f : (Fin (4 * M') → ℤ) →ₗ[ℤ] (Fin (4 * M') → ℤ) :=
    LinearMap.pi fun i ↦ d i • LinearMap.proj i
  have hf : ∀ i : Fin (4 * M'), f (b i) = d i • b i := fun i ↦ by
    ext j; simp only [f, b, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h <;> simp [h]
  have hdet : LinearMap.det f = 1 := by
    rw [← LinearMap.det_toMatrix b f]
    have hmat : LinearMap.toMatrix b b f = Matrix.diagonal d := by
      ext i j; rw [LinearMap.toMatrix_apply, hf j]
      simp only [b, Pi.basisFun_repr, Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul,
        Matrix.diagonal_apply, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Ne.symm hij]
    rw [hmat, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (4 * M'), Finset.sum_range_id]
    have hev : Even (4 * M' * (4 * M' - 1) / 2) := by
      refine ⟨M' * (4 * M' - 1), ?_⟩
      have : 4 * M' * (4 * M' - 1) = 2 * (2 * (M' * (4 * M' - 1))) := by ring
      omega
    exact hev.neg_one_pow
  have hmap : exteriorPower.map 4 f (gammaPosFourVec M') =
      appendixGammaFourVec ℤ M' (kroneckerY0 : ℤ) := by
    apply (b.exteriorPower 4).ext_elem; intro u
    rw [repr_appendixGammaFourVec, coe_eval₂RingHom, Int.castRingHom_int, eval₂_id,
      eval_gammaCoordPoly_kroneckerY0 hM' u]
    have hsum : exteriorPower.map 4 f (gammaPosFourVec M') =
        ∑ t : Set.powersetCard (Fin (4 * M')) 4,
          ((∏ i ∈ t.val, d i) *
            (let e := Set.powersetCard.ofFinEmbEquiv.symm t
             (bladeMag (2 * (4 * M' - 1)) (e 0) (e 1) (e 2) (e 3) : ℤ))) •
            (b.exteriorPower 4) t := by
      rw [gammaPosFourVec_def, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, show Pi.basisFun ℤ (Fin (4 * M')) = b from rfl,
        b.map_exteriorPower_of_apply f d hf 4 t, smul_smul, mul_comm (∏ i ∈ t.val, d i)]
    rw [hsum]
    exact basis_repr_sum_smul (b.exteriorPower 4) _ u
  rw [← hmap, exteriorPower.hyperpfaffian_map (by decide : Even 4) b f (gammaPosFourVec M'),
    hdet, one_mul]

/-- Uniqueness criterion at `kroneckerY0 = 2^{320}`: any even-degree polynomial with `L^1` norm
`< 2^{313}` agreeing with `appendixGammaHyperpfaffianPoly M'` at `2^{320}` is identically equal
in `Polynomial ℤ`. -/
private theorem appendixGammaHyperpfaffianPoly_eq_of_eval_and_absSum {M' : ℕ} (hM' : M' ≤ 4)
    {P : Polynomial ℤ} {cs : List ℤ} (hP : P = polyOfEvenList cs)
    (hcs : (cs.map Int.natAbs).sum < 2 ^ 313)
    (heval : (appendixGammaHyperpfaffianPoly M').eval (kroneckerY0 : ℤ) =
      P.eval (kroneckerY0 : ℤ)) :
    appendixGammaHyperpfaffianPoly M' = P := by
  have hy0 : (kroneckerY0 : ℤ) = (2 : ℤ) ^ 320 := by rw [kroneckerY0_def, kroneckerY0_eq]
  refine sub_eq_zero.mp (eq_zero_of_eval_eq_zero_of_abs_coeff_lt (B := (kroneckerY0 : ℤ)) ?_ ?_ ?_)
  · rw [hy0]
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ 320 := pow_le_pow_right₀ (by norm_num) (by decide)
  · intro d
    have hcs_z : ((cs.map Int.natAbs).sum : ℤ) < (2 : ℤ) ^ 313 := by exact_mod_cast hcs
    have hP_le : polyL1 P < (2 : ℤ) ^ 313 := by
      rw [hP]; exact (polyL1_polyOfEvenList_le cs).trans_lt hcs_z
    calc |(appendixGammaHyperpfaffianPoly M' - P).coeff d|
        ≤ polyL1 (appendixGammaHyperpfaffianPoly M' - P) := abs_coeff_le_polyL1 _ d
      _ ≤ polyL1 (appendixGammaHyperpfaffianPoly M') + polyL1 P := polyL1_sub_le _ _
      _ < (2 : ℤ) ^ 313 + (2 : ℤ) ^ 313 :=
          add_lt_add_of_le_of_lt (polyL1_appendixGammaHyperpfaffianPoly_le hM') hP_le
      _ = (2 : ℤ) ^ 314 := by rw [← two_mul, ← pow_succ']
      _ ≤ (kroneckerY0 : ℤ) := by
          rw [hy0]; exact pow_le_pow_right₀ (by norm_num) (by decide)
  · rw [eval_sub, heval, sub_self]

/-- `appendixPolyM4` agrees with the `M = 4` kernel accumulator at `kroneckerY0` and satisfies the
`L^1` uniqueness bound. -/
theorem appendixPolyM4_kronecker_eq
    (h4 : (appendixGammaHyperpfaffianPoly 2).eval (kroneckerY0 : ℤ) =
      2 * pairToInt (pf2Pair 14 0 1 2 3 4 5 6 7)) :
    appendixGammaHyperpfaffianPoly 2 = appendixPolyM4 := by
  have happ : appendixPolyM4 = polyOfEvenList m4EvenListPure := by
    simp only [appendixPolyM4_def, m4EvenListPure, polyOfEvenList, map_neg, map_ofNat]; ring
  have hev : appendixPolyM4.eval (kroneckerY0 : ℤ) =
      2 * pairToInt (pf2Pair 14 0 1 2 3 4 5 6 7) := by
    rw [happ, eval_polyOfEvenList_kroneckerY0]; exact kronecker_m4_check.symm
  exact appendixGammaHyperpfaffianPoly_eq_of_eval_and_absSum (by decide) happ absSum_m4_check
    (h4.trans hev.symm)

/-- `appendixPolyM5` agrees with the `M = 5` kernel accumulator at `kroneckerY0` and satisfies the
`L^1` uniqueness bound. -/
theorem appendixPolyM5_kronecker_eq
    (h5 : (appendixGammaHyperpfaffianPoly 3).eval (kroneckerY0 : ℤ) =
      6 * pairToInt (walkSubsets 11 3 false [] [] evalListsM5)) :
    appendixGammaHyperpfaffianPoly 3 = appendixPolyM5 := by
  have happ : appendixPolyM5 = polyOfEvenList m5EvenListPure := by
    simp only [appendixPolyM5_def, m5EvenListPure, polyOfEvenList, map_neg, map_ofNat]; ring
  have hev : appendixPolyM5.eval (kroneckerY0 : ℤ) =
      6 * pairToInt (walkSubsets 11 3 false [] [] evalListsM5) := by
    rw [happ, eval_polyOfEvenList_kroneckerY0]; exact kronecker_m5_check.symm
  exact appendixGammaHyperpfaffianPoly_eq_of_eval_and_absSum (by decide) happ absSum_m5_check
    (h5.trans hev.symm)

/-- `appendixPolyM6` agrees with the `M = 6` kernel accumulator at `kroneckerY0` and satisfies the
`L^1` uniqueness bound. -/
theorem appendixPolyM6_kronecker_eq
    (h6 : (appendixGammaHyperpfaffianPoly 4).eval (kroneckerY0 : ℤ) =
      8 * pairToInt (walkSubsets 15 7 false [] [] evalListsM6)) :
    appendixGammaHyperpfaffianPoly 4 = appendixPolyM6 := by
  have happ : appendixPolyM6 = polyOfEvenList m6EvenListPure := by
    simp only [appendixPolyM6_def, m6EvenListPure, polyOfEvenList, map_neg, map_ofNat]; ring
  have hev : appendixPolyM6.eval (kroneckerY0 : ℤ) =
      8 * pairToInt (walkSubsets 15 7 false [] [] evalListsM6) := by
    rw [happ, eval_polyOfEvenList_kroneckerY0]; exact kronecker_m6_check.symm
  exact appendixGammaHyperpfaffianPoly_eq_of_eval_and_absSum (by decide) happ absSum_m6_check
    (h6.trans hev.symm)

private theorem powersetCard_sign_eq_neg_one_pow_sum {n k : ℕ} (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard.sign s = (-1 : ℤˣ) ^ (∑ i ∈ s.val, (i : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
  have hkn : k ≤ n := by simpa [s.prop] using Finset.card_le_univ s.val
  let l := n - k
  have hkl : k + l = n := by omega
  have hlk : l + k = Fintype.card (Fin n) := by simp [l]; omega
  let t : Set.powersetCard (Fin n) l := Set.powersetCard.compl hlk s
  have hst : Disjoint s.val t.val :=
    (Set.powersetCard.disjoint_iff_eq_compl (m := k) (by simp [l]; omega)).2
      ((Set.powersetCard.compl hlk).symm_apply_apply s).symm
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp [l]; omega) s t hst]
  let e : Fin k ⊕ Fin l ≃ Fin n :=
    finSumFinEquiv.trans ((Set.powersetCard.permOfDisjoint hst).trans (finCongr hkl))
  have hdu : (Set.powersetCard.disjUnion hst).val = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [(Set.powersetCard.disjUnion hst).prop, Fintype.card_fin, hkl])
  have huniq : (Fin.castOrderIso hkl).toOrderEmbedding =
      (Set.powersetCard.disjUnion hst).val.orderEmbOfFin (Set.powersetCard.disjUnion hst).prop :=
    Finset.orderEmbOfFin_unique' (Set.powersetCard.disjUnion hst).prop
      fun _ ↦ by rw [hdu]; exact Finset.mem_univ _
  have he : ∀ x, e x = Sum.elim (s.val.orderEmbOfFin s.prop) (t.val.orderEmbOfFin t.prop) x :=
    fun x ↦ by
      have h := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hst (finSumFinEquiv x)
      have hcongr : (Set.powersetCard.disjUnion hst).val.orderEmbOfFin
          (Set.powersetCard.disjUnion hst).prop
          (Set.powersetCard.permOfDisjoint hst (finSumFinEquiv x)) =
          finCongr hkl (Set.powersetCard.permOfDisjoint hst (finSumFinEquiv x)) :=
        (congrFun (congrArg DFunLike.coe huniq) _).symm
      rwa [hcongr, finSumFinEquiv.symm_apply_apply] at h
  have hl : StrictMono (e ∘ Sum.inl) := by
    convert (s.val.orderEmbOfFin s.prop).strictMono using 1; exact funext fun a ↦ he (.inl a)
  have hr : StrictMono (e ∘ Sum.inr) := by
    convert (t.val.orderEmbOfFin t.prop).strictMono using 1; exact funext fun b ↦ he (.inr b)
  have hshuf := TauCeti.sign_shuffle hkl e hl hr
  have hperm : ((finSumFinEquiv.trans (finCongr hkl)).symm.trans e) =
      (finCongr hkl).permCongr (Set.powersetCard.permOfDisjoint hst) := by
    ext y; simp [e, Equiv.permCongr_apply]
  rw [hperm, Equiv.Perm.sign_permCongr] at hshuf
  rw [hshuf]; congr 1
  have h1 : (fun a : Fin k ↦ (e (.inl a) : ℕ)) =
      fun a ↦ (Set.powersetCard.ofFinEmbEquiv.symm s a : ℕ) := funext fun a ↦ by
    rw [he (.inl a), Sum.elim_inl, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [h1, Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s (fun i : Fin n ↦ (i : ℕ))]

/-- Sorted list of underlying natural-number indices in a finite subset `A : Finset (Fin n)`. -/
def finsetToNatList {n : ℕ} (A : Finset (Fin n)) : List ℕ :=
  (List.finRange n).filterMap fun i ↦ if i ∈ A then some (i : ℕ) else none

private theorem finRange_snoc (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  ext; simp only [List.getElem_finRange, Fin.val_cast]
  by_cases hi : i < n
  · simp [List.getElem_append_left, hi]
  · have : i = n := by simp at h1; omega
    subst this; simp [List.getElem_append_right]

private theorem sorted_nat_list_eq :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => False.elim ((List.not_mem_nil) ((h b).mpr List.mem_cons_self))
  | a :: _, [], _, _, h => False.elim ((List.not_mem_nil) ((h a).mp List.mem_cons_self))
  | a :: l₁, b :: l₂, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha₂
      · rfl
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | hb₁
        · rfl
        · exact absurd (hp₁.1 b hb₁) (not_lt_of_gt (hp₂.1 a ha₂))
    subst hab; congr 1
    refine sorted_nat_list_eq hp₁.2 hp₂.2 fun x ↦ ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx₁)) with rfl | hx₂
      · exact absurd (hp₁.1 x hx₁) (lt_irrefl _)
      · exact hx₂
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx₂)) with rfl | hx₁
      · exact absurd (hp₂.1 x hx₂) (lt_irrefl _)
      · exact hx₁

/-- Sorted index list of `s : Set.powersetCard (Fin n) d` equals the `List.ofFn` enumeration of
`Set.powersetCard.ofFinEmbEquiv.symm s`. -/
theorem finsetToNatList_eq_ofFn {n d : ℕ} (s : Set.powersetCard (Fin n) d) :
    finsetToNatList s.val =
      List.ofFn (fun r : Fin d ↦ (Set.powersetCard.ofFinEmbEquiv.symm s r : ℕ)) := by
  have hp_filter : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      (l.filterMap fun i ↦ if i ∈ s.val then some (i : ℕ) else none).Pairwise (· < ·) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.pairwise_cons] at hl; simp only [List.filterMap_cons]; split_ifs
      · simp only [List.pairwise_cons, List.mem_filterMap]
        refine ⟨fun x ⟨j, hj, hjx⟩ ↦ ?_, ih hl.2⟩
        split_ifs at hjx; injection hjx with hjx'; rw [← hjx']; exact hl.1 j hj
      · exact ih hl.2
  refine sorted_nat_list_eq (hp_filter (List.finRange n) (List.pairwise_lt_finRange n))
    (List.pairwise_ofFn.mpr fun i j hij ↦ (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hij)
    fun x ↦ ?_
  simp only [finsetToNatList, List.mem_filterMap, List.mem_finRange, true_and, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩; split_ifs at hi with his; injection hi with hix
    obtain ⟨r, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    exact ⟨r, hix⟩
  · rintro ⟨r, rfl⟩
    refine ⟨Set.powersetCard.ofFinEmbEquiv.symm s r, ?_⟩
    have hm : Set.powersetCard.ofFinEmbEquiv.symm s r ∈ s.val :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩
    rw [ite_eq_left hm]

private theorem walkSubsets_eq_sum :
    ∀ (m k : ℕ) (par : Bool) (sTail tTail : List ℕ) (F : List ℕ → List ℕ → Bool → ℕ × ℕ),
      pairToInt (walkSubsets m k par sTail tTail F) =
        ∑ A ∈ Finset.univ.filter
            (fun A : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ A ∧ A.card = k + 1),
          pairToInt (F (finsetToNatList A ++ sTail) (finsetToNatList Aᶜ ++ tTail)
            (bne par (Nat.beq ((∑ i ∈ A, (i : ℕ)) % 2) 1)))
  | 0, 0, par, sTail, tTail, F => by
    have huniq : Finset.univ.filter (fun A : Finset (Fin 1) ↦ (0 : Fin 1) ∈ A ∧ A.card = 1) =
        {Finset.univ} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h0, _⟩ ↦ by ext x; rw [Fin.eq_zero x]; simpa using h0, fun h ↦ by subst h; simp⟩
    rw [huniq, Finset.sum_singleton, walkSubsets_def, walkSubsetsPure]
    have hl1 : finsetToNatList (Finset.univ : Finset (Fin 1)) = [0] := by decide
    have hl2 : finsetToNatList (Finset.univ : Finset (Fin 1))ᶜ = [] := by decide
    have hsum0 : Nat.beq ((∑ i ∈ (Finset.univ : Finset (Fin 1)), (i : ℕ)) % 2) 1 = false := by
      decide
    rw [hl1, hl2, hsum0, Bool.bne_false, List.singleton_append, List.nil_append]
  | 0, k' + 1, _, _, _, _ => by
    have hemp : Finset.univ.filter
        (fun A : Finset (Fin 1) ↦ (0 : Fin 1) ∈ A ∧ A.card = k' + 2) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hc⟩; have := Finset.card_le_univ A; simp only [Fintype.card_fin] at this; omega
    rw [hemp, Finset.sum_empty, walkSubsets_def, walkSubsetsPure]; rfl
  | m + 1, k, par, sTail, tTail, F => by
    have hbne_add : ∀ a b : ℕ,
        bne (bne par (Nat.beq (a % 2) 1)) (Nat.beq (b % 2) 1) =
          bne par (Nat.beq ((a + b) % 2) 1) := fun a b ↦ by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hm : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        cases par <;> simp only [hm, ha, hb] <;> decide
    let S := Finset.univ.filter
      (fun A : Finset (Fin (m + 2)) ↦ (0 : Fin (m + 2)) ∈ A ∧ A.card = k + 1)
    let term : Finset (Fin (m + 2)) → ℤ := fun A ↦
      pairToInt (F (finsetToNatList A ++ sTail) (finsetToNatList Aᶜ ++ tTail)
        (bne par (Nat.beq ((∑ i ∈ A, (i : ℕ)) % 2) 1)))
    have hsplit : ∑ A ∈ S, term A =
        (∑ A ∈ S.filter (fun A ↦ Fin.last (m + 1) ∈ A), term A) +
          ∑ A ∈ S.filter (fun A ↦ Fin.last (m + 1) ∉ A), term A :=
      (Finset.sum_filter_add_sum_filter_not S (fun A ↦ Fin.last (m + 1) ∈ A) term).symm
    have hlist_step : ∀ A : Finset (Fin (m + 2)),
        let A' := A.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective _))
        finsetToNatList A =
          finsetToNatList A' ++ (if Fin.last (m + 1) ∈ A then [m + 1] else []) ∧
        finsetToNatList Aᶜ =
          finsetToNatList A'ᶜ ++ (if Fin.last (m + 1) ∈ A then [] else [m + 1]) := fun A ↦ by
      dsimp only
      simp only [finsetToNatList, finRange_snoc (m + 1), List.filterMap_append,
        List.filterMap_map, List.filterMap_cons, List.filterMap_nil, Fin.val_last]
      have h1 : (fun i : Fin (m + 1) ↦ if i.castSucc ∈ A then some (i.castSucc : ℕ) else none) =
          fun i ↦ if i ∈ A.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective _))
            then some (i : ℕ) else none := funext fun i ↦ by simp
      have h2 : (fun i : Fin (m + 1) ↦ if i.castSucc ∈ Aᶜ then some (i.castSucc : ℕ) else none) =
          fun i ↦ if i ∈ (A.preimage Fin.castSucc
              (Set.injOn_of_injective (Fin.castSucc_injective _)))ᶜ
            then some (i : ℕ) else none := funext fun i ↦ by simp
      rw [show ((fun i ↦ if i ∈ A then some (i : ℕ) else none) ∘ Fin.castSucc) = _ from h1,
        show ((fun i ↦ if i ∈ Aᶜ then some (i : ℕ) else none) ∘ Fin.castSucc) = _ from h2]
      by_cases hlast : Fin.last (m + 1) ∈ A <;> simp [hlast]
    have hsum_out : ∑ A ∈ S.filter (fun A ↦ Fin.last (m + 1) ∉ A), term A =
        pairToInt (walkSubsets m k par sTail ((m + 1) :: tTail) F) := by
      rw [walkSubsets_eq_sum m k par sTail ((m + 1) :: tTail) F]
      refine Finset.sum_bij'
        (fun A _ ↦ A.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective _)))
        (fun A' _ ↦ A'.map Fin.castSuccEmb)
        (fun A hA ↦ by
          obtain ⟨hAS, hnot⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, h0, hc⟩ := Finset.mem_filter.mp hAS
          have hmap : (A.preimage Fin.castSucc
              (Set.injOn_of_injective (Fin.castSucc_injective _))).map Fin.castSuccEmb = A := by
            ext x; cases x using Fin.lastCases with | last => simp [hnot] | cast i => simp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0, ?_⟩
          rw [← Finset.card_map Fin.castSuccEmb, hmap, hc])
        (fun A' hA' ↦ by
          obtain ⟨_, h0, hc⟩ := Finset.mem_filter.mp hA'
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · exact Finset.mem_map.mpr ⟨0, h0, rfl⟩
          · rw [Finset.card_map, hc])
        (fun A hA ↦ by
          obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hA
          ext x; cases x using Fin.lastCases with | last => simp [hnot] | cast i => simp)
        (fun A' _ ↦ by ext i; simp)
        (fun A hA ↦ by
          obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hA
          obtain ⟨hl₁, hl₂⟩ := hlist_step A
          simp only [hnot, ↓reduceIte, List.append_nil] at hl₁ hl₂
          have hmap : (A.preimage Fin.castSucc
              (Set.injOn_of_injective (Fin.castSucc_injective _))).map Fin.castSuccEmb = A := by
            ext x; cases x using Fin.lastCases with | last => simp [hnot] | cast i => simp
          have hsumA : ∑ i ∈ A, (i : ℕ) =
              ∑ j ∈ A.preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective _)), (j : ℕ) := by
            conv_lhs => rw [← hmap, Finset.sum_map]
            rfl
          simp only [term, hl₁, hl₂, List.append_assoc, List.singleton_append, hsumA])
    rw [hsplit, hsum_out]
    cases k with
    | zero =>
      have hin0 : S.filter (fun A ↦ Fin.last (m + 1) ∈ A) = ∅ := by
        ext A; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨h0, hc⟩, hlast⟩
        have hsub : ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))) ⊆ A := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · exact Finset.mem_singleton.mp hx' ▸ hlast
        have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        have hcard2 := Finset.card_pair hne
        have := Finset.card_le_card hsub; omega
      rw [hin0, Finset.sum_empty, zero_add, walkSubsets_def, walkSubsetsPure]
    | succ k' =>
      have hsum_in : ∑ A ∈ S.filter (fun A ↦ Fin.last (m + 1) ∈ A), term A =
          pairToInt (walkSubsets m k'
            (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F) := by
        rw [walkSubsets_eq_sum m k' (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F]
        refine Finset.sum_bij'
          (fun A _ ↦ A.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective _)))
          (fun A' _ ↦ insert (Fin.last (m + 1)) (A'.map Fin.castSuccEmb))
          (fun A hA ↦ by
            obtain ⟨hAS, hin⟩ := Finset.mem_filter.mp hA
            obtain ⟨_, h0, hc⟩ := Finset.mem_filter.mp hAS
            have hins : insert (Fin.last (m + 1)) ((A.preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective _))).map Fin.castSuccEmb) = A := by
              ext x; cases x using Fin.lastCases with
              | last => simp [hin]
              | cast i => simp [Fin.castSucc_ne_last]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0, ?_⟩
            have hnot_mem : Fin.last (m + 1) ∉
                (A.preimage Fin.castSucc
                  (Set.injOn_of_injective (Fin.castSucc_injective _))).map Fin.castSuccEmb := by
              simp
            have hc' := congrArg Finset.card hins
            rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, hc] at hc'; omega)
          (fun A' hA' ↦ by
            obtain ⟨_, h0, hc⟩ := Finset.mem_filter.mp hA'
            have hnot_mem : Fin.last (m + 1) ∉ A'.map Fin.castSuccEmb := by simp
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              Finset.mem_insert_self _ _⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨0, h0, rfl⟩)
            · rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, hc])
          (fun A hA ↦ by
            obtain ⟨_, hin⟩ := Finset.mem_filter.mp hA
            ext x; cases x using Fin.lastCases with
            | last => simp [hin]
            | cast i => simp [Fin.castSucc_ne_last])
          (fun A' _ ↦ by ext i; simp [Fin.castSucc_ne_last])
          (fun A hA ↦ by
            obtain ⟨_, hin⟩ := Finset.mem_filter.mp hA
            obtain ⟨hl₁, hl₂⟩ := hlist_step A
            simp only [hin, ↓reduceIte, List.append_nil] at hl₁ hl₂
            let A' := A.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective _))
            have hins : insert (Fin.last (m + 1)) (A'.map Fin.castSuccEmb) = A := by
              ext x; cases x using Fin.lastCases with
              | last => simp [hin]
              | cast i => simp [A', Fin.castSucc_ne_last]
            have hnot_mem : Fin.last (m + 1) ∉ A'.map Fin.castSuccEmb := by simp
            have hsumA : ∑ i ∈ A, (i : ℕ) = (m + 1) + ∑ j ∈ A', (j : ℕ) := by
              conv_lhs => rw [← hins, Finset.sum_insert hnot_mem, Finset.sum_map]
              rfl
            simp only [term, hl₁, hl₂, List.append_assoc, List.singleton_append, hsumA, hbne_add]
            rfl)
      rw [hsum_in, walkSubsets_def, walkSubsetsPure]
      by_cases hlt : m < k'
      · have hblt : Nat.blt m k' = true := Nat.blt_eq.mpr hlt
        simp only [hblt, ↓reduceIte]
        have he₁ : pairToInt (walkSubsets m k'
            (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F) = 0 := by
          rw [walkSubsets_eq_sum]
          refine Finset.sum_eq_zero fun B hB ↦ ?_
          have hc := (Finset.mem_filter.mp hB).2.2
          have := Finset.card_le_univ B; simp only [Fintype.card_fin] at this; omega
        have he₂ : pairToInt (walkSubsets m (k' + 1) par sTail ((m + 1) :: tTail) F) = 0 := by
          rw [walkSubsets_eq_sum]
          refine Finset.sum_eq_zero fun B hB ↦ ?_
          have hc := (Finset.mem_filter.mp hB).2.2
          have := Finset.card_le_univ B; simp only [Fintype.card_fin] at this; omega
        rw [walkSubsets_def] at he₁ he₂
        rw [he₁, he₂, add_zero, pairToInt_def]; simp
      · have hblt : Nat.blt m k' = false := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp hlt)
        simp only [hblt, Bool.false_eq_true, ↓reduceIte]
        rcases walkSubsetsPure m k' (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F
          with ⟨p₁, n₁⟩
        rcases walkSubsetsPure m (k' + 1) par sTail ((m + 1) :: tTail) F with ⟨p₂, n₂⟩
        simp only [pairToInt_def, addPairNat, Nat.add_eq, Nat.cast_add]; ring

/-- Rewrites `pairToInt (walkSubsets m k false [] [] F)` as the sum over `(k + 1)`-subsets of
`Fin (m + 1)` containing `0`. -/
theorem walkSubsets_eq_sum_powersetCard (m k : ℕ) (F : List ℕ → List ℕ → Bool → ℕ × ℕ) :
    pairToInt (walkSubsets m k false [] [] F) =
      ∑ s ∈ Finset.univ.filter
          (fun s : Set.powersetCard (Fin (m + 1)) (k + 1) ↦ (0 : Fin (m + 1)) ∈ s.val),
        pairToInt (F (finsetToNatList s.val) (finsetToNatList s.valᶜ)
          (Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1)) := by
  rw [walkSubsets_eq_sum]
  refine Finset.sum_bij'
    (fun A hA ↦ ⟨A, (Finset.mem_filter.mp hA).2.2⟩)
    (fun s _ ↦ s.val)
    (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2, s.prop⟩)
    (fun A _ ↦ rfl)
    (fun s _ ↦ Subtype.ext rfl)
    (fun A _ ↦ by simp only [List.append_nil, Bool.false_bne])

private theorem pairToInt_walkSubsets_eq_sum_trace (F : List ℕ → List ℕ → Bool → ℕ × ℕ) :
    ∀ (m k : ℕ) (par : Bool) (sTail tTail : List ℕ),
      pairToInt (walkSubsets m k par sTail tTail F) =
        ((traceSubsets m k par sTail tTail).map fun t ↦ pairToInt (F t.1 t.2.1 t.2.2)).sum
  | 0, 0, par, sTail, tTail => by simp [walkSubsets_def, walkSubsetsPure, traceSubsets]
  | 0, _ + 1, _, _, _ => by simp [walkSubsets_def, walkSubsetsPure, traceSubsets, pairToInt_def]
  | m + 1, 0, par, sTail, tTail => by
    simpa [walkSubsets_def, walkSubsetsPure, traceSubsets] using
      pairToInt_walkSubsets_eq_sum_trace F m 0 par sTail ((m + 1) :: tTail)
  | m + 1, k + 1, par, sTail, tTail => by
    rw [walkSubsets_def, walkSubsetsPure, traceSubsets]
    split_ifs
    · simp [pairToInt_def]
    · have h1 := pairToInt_walkSubsets_eq_sum_trace F m k
          (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail
      have h2 := pairToInt_walkSubsets_eq_sum_trace F m (k + 1) par sTail ((m + 1) :: tTail)
      rw [walkSubsets_def] at h1 h2
      rw [List.map_append, List.sum_append, ← h1, ← h2]
      rcases walkSubsetsPure m k (bne par (Nat.beq ((m + 1) % 2) 1)) ((m + 1) :: sTail) tTail F
        with ⟨p₁, n₁⟩
      rcases walkSubsetsPure m (k + 1) par sTail ((m + 1) :: tTail) F with ⟨p₂, n₂⟩
      simp [pairToInt_def, addPairNat, Nat.add_eq]; ring

private theorem walkSubsets_m4_eq_pf2PairGen (B : ℕ → ℕ → ℕ → ℕ → ℕ) (g : Fin 8 → ℕ) :
    pairToInt (walkSubsets 7 3 false [] [] (evalListsM4Idx B (idx8 g))) =
      pairToInt (pf2PairGen B (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)) := by
  have h0 : idx8 g 0 = g 0 := rfl
  have h1 : idx8 g 1 = g 1 := rfl
  have h2 : idx8 g 2 = g 2 := rfl
  have h3 : idx8 g 3 = g 3 := rfl
  have h4 : idx8 g 4 = g 4 := rfl
  have h5 : idx8 g 5 = g 5 := rfl
  have h6 : idx8 g 6 = g 6 := rfl
  have h7 : idx8 g 7 = g 7 := rfl
  rw [pairToInt_walkSubsets_eq_sum_trace, traceSubsets_m4_perm.map _ |>.sum_eq]
  simp only [traceM4Expected, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    evalListsM4Idx, h0, h1, h2, h3, h4, h5, h6, h7, Nat.mul_eq, Bool.false_eq_true, ↓reduceIte,
    pairToInt_def, pf2PairGen, add4Nat, Nat.add_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_zero, sub_zero, zero_sub]
  ring

/-- Evaluates the shuffle sign `(Set.powersetCard.sign s : ℤ)` by the parity of the subset sum. -/
theorem sign_int_eq_par {n d : ℕ} (hd : Even (∑ a : Fin d, (a : ℕ)))
    (s : Set.powersetCard (Fin n) d) :
    (Set.powersetCard.sign s : ℤ) =
      if Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 then -1 else 1 := by
  rw [powersetCard_sign_eq_neg_one_pow_sum s, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, pow_add, hd.neg_one_pow, mul_one]
  rcases Nat.even_or_odd (∑ i ∈ s.val, (i : ℕ)) with hs | hs
  · have hev : (-1 : ℤ) ^ (∑ i ∈ s.val, (i : ℕ)) = 1 := hs.neg_one_pow
    obtain ⟨r, hr⟩ := hs
    have h0 : Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.beq_eq.mp h; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hev]
  · have hodd : (-1 : ℤ) ^ (∑ i ∈ s.val, (i : ℕ)) = -1 := hs.neg_one_pow
    obtain ⟨r, hr⟩ := hs
    have h1 : Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 = true := Nat.beq_eq.mpr (by omega)
    simp only [h1, ↓reduceIte, hodd]

/-- Exact evaluation of a `4 \times 2` hyperpfaffian coefficient restricted along an order
embedding `g : Fin 8 ↪o Fin N` via `pf2Pair`. -/
theorem hyperpfaffianCoeff_four_two_eq_pf2Pair {N : ℕ} (center : ℕ)
    (g : Fin 8 ↪o Fin N) :
    exteriorPower.hyperpfaffianCoeff 4 2
        (fun u : Set.powersetCard (Fin (4 * 2)) 4 ↦
          let e := (Set.powersetCard.ofFinEmbEquiv.symm u).trans g
          (bladeMag center (e 0) (e 1) (e 2) (e 3) : ℤ)) =
      pairToInt (pf2Pair center (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)) := by
  let gNat : Fin 8 → ℕ := fun i ↦ (g i : ℕ)
  have hm1 : ∀ f : Set.powersetCard (Fin (4 * 1)) 4 → ℤ,
      exteriorPower.hyperpfaffianCoeff 4 1 f = f ⟨Finset.univ, by simp⟩ := fun f ↦ by
    rw [exteriorPower.hyperpfaffianCoeff_succ_of_pos (by decide : 0 < 4)]
    let u₀ : Set.powersetCard (Fin 4) 4 := ⟨Finset.univ, by simp⟩
    have huniq : ∀ t : Set.powersetCard (Fin 4) 4, t = u₀ := fun t ↦
      Subtype.ext (Finset.eq_univ_of_card t.val t.prop)
    rw [Finset.sum_eq_single u₀ (fun t _ ht ↦ absurd (huniq t) ht) (by simp)]
    have h0 : (⟨0, by decide⟩ : Fin (4 * 1)) ∈ u₀.val := Finset.mem_univ _
    have hsign : Set.powersetCard.sign u₀ = 1 :=
      exteriorPower.sign_of_mem_iff_lt (l := 0) (by decide) u₀ fun i ↦ by simp [u₀, i.isLt]
    rw [ite_eq_left h0, exteriorPower.hyperpfaffianCoeff_zero, mul_one, hsign, Units.val_one,
      one_zsmul]
  rw [pf2Pair_def, ← walkSubsets_m4_eq_pf2PairGen (bladeMag center) gNat,
    walkSubsets_eq_sum_powersetCard,
    exteriorPower.hyperpfaffianCoeff_succ_of_pos (by decide : 0 < 4), ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hm1]
  let sc : Set.powersetCard (Fin 8) 4 := Set.powersetCard.compl (by decide) s
  have hmap_u0 : exteriorPower.mapOrderEmb (exteriorPower.complOrderEmb 4 1 s)
      ⟨Finset.univ, by simp⟩ = sc := by
    apply Subtype.ext; ext x
    rw [exteriorPower.coe_mapOrderEmb, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      exteriorPower.complOrderEmb_def]
    exact ⟨fun ⟨k, hk⟩ ↦
        hk ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sc _).mp ⟨k, rfl⟩,
      fun hx ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sc x).mpr hx⟩
  rw [hmap_u0, sign_int_eq_par (by decide : Even (∑ a : Fin 4, (a : ℕ))) s, zsmul_eq_mul]
  have hs_list : finsetToNatList s.val =
      [(Set.powersetCard.ofFinEmbEquiv.symm s 0 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 1 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 2 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 3 : ℕ)] := by
    rw [finsetToNatList_eq_ofFn s]; rfl
  have hsc_list : finsetToNatList s.valᶜ =
      [(Set.powersetCard.ofFinEmbEquiv.symm sc 0 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm sc 1 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm sc 2 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm sc 3 : ℕ)] := by
    change finsetToNatList sc.val = _; rw [finsetToNatList_eq_ofFn sc]; rfl
  rw [hs_list, hsc_list]
  simp only [evalListsM4Idx, idx8_coe, Nat.mul_eq, RelEmbedding.coe_trans, Function.comp_apply,
    gNat]
  cases Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 <;> simp [pairToInt_def]

/-- Basis coordinate extraction under `LinearMap.funLeft ℤ ℤ e` pulls back along
`exteriorPower.mapOrderEmb e`. -/
theorem repr_map_funLeft_orderEmb {K N : ℕ} (e : Fin K ↪o Fin N)
    (ω : ⋀[ℤ]^4 (Fin N → ℤ)) (u : Set.powersetCard (Fin K) 4) :
    ((Pi.basisFun ℤ (Fin K)).exteriorPower 4).repr
        (exteriorPower.map 4 (LinearMap.funLeft ℤ ℤ e) ω) u =
      ((Pi.basisFun ℤ (Fin N)).exteriorPower 4).repr ω (exteriorPower.mapOrderEmb e u) := by
  let bN := Pi.basisFun ℤ (Fin N)
  let bK := Pi.basisFun ℤ (Fin K)
  let proj := LinearMap.funLeft ℤ ℤ e
  have hproj₁ : ∀ j : Fin K, proj (bN (e j)) = bK j := fun j ↦ funext fun q ↦ by
    simp only [proj, LinearMap.funLeft_apply, bN, bK, Pi.basisFun_apply]
    by_cases hqj : q = j
    · subst hqj; simp
    · rw [Pi.single_eq_of_ne hqj, Pi.single_eq_of_ne (fun h ↦ hqj (e.injective h))]
  conv_lhs => rw [← (bN.exteriorPower 4).sum_repr ω]
  rw [← Module.Basis.coord_apply, map_sum, map_sum,
    Finset.sum_eq_single (exteriorPower.mapOrderEmb e u)]
  · have hmap_u : exteriorPower.map 4 proj (bN.exteriorPower 4 (exteriorPower.mapOrderEmb e u)) =
        bK.exteriorPower 4 u := by
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
        exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
      congr 1; funext j; exact hproj₁ _
    rw [map_smul, map_smul, hmap_u, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro t _ ht
    by_cases hsub : ∀ x ∈ t.val, x ∈ Set.range e
    · let S' : Finset (Fin K) :=
        t.val.preimage e.toEmbedding (Set.injOn_of_injective e.injective)
      have hmap' : S'.map e.toEmbedding = t.val := by
        ext x; simp only [S', Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hx ↦ by
          obtain ⟨j, rfl⟩ := hsub x hx; exact ⟨j, hx, rfl⟩⟩
      let u' : Set.powersetCard (Fin K) 4 :=
        ⟨S', by rw [Set.powersetCard.mem_iff, ← Finset.card_map e.toEmbedding, hmap', t.prop]⟩
      have htu' : exteriorPower.mapOrderEmb e u' = t := by
        apply Subtype.ext; rw [exteriorPower.coe_mapOrderEmb]; exact hmap'
      rw [← htu'] at ht ⊢
      have hu' : u' ≠ u := fun h ↦ ht (congrArg _ h)
      have hmap_u' :
          exteriorPower.map 4 proj (bN.exteriorPower 4 (exteriorPower.mapOrderEmb e u')) =
          bK.exteriorPower 4 u' := by
        rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
          exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
          exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
        congr 1; funext j; exact hproj₁ _
      rw [map_smul, map_smul, hmap_u', Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right hu', smul_zero]
    · push Not at hsub
      obtain ⟨x, hxt, hxnot⟩ := hsub
      obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hxt
      have hkill : exteriorPower.map 4 proj (bN.exteriorPower 4 t) = 0 := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
        refine (exteriorPower.ιMulti ℤ 4).map_coord_zero j ?_
        simp only [Function.comp_apply, hj]
        ext q; simp only [proj, LinearMap.funLeft_apply, bN, Pi.basisFun_apply, Pi.zero_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hxnot ⟨q, h⟩) 1
      rw [map_smul, hkill, smul_zero, map_zero]
  · simp

/-- Coordinate extraction for `gammaPosFourVec M'` along the exterior power basis. -/
theorem repr_gammaPosFourVec (M' : ℕ) (u : Set.powersetCard (Fin (4 * M')) 4) :
    ((Pi.basisFun ℤ (Fin (4 * M'))).exteriorPower 4).repr (gammaPosFourVec M') u =
      (let e := Set.powersetCard.ofFinEmbEquiv.symm u
       (bladeMag (2 * (4 * M' - 1)) (e 0) (e 1) (e 2) (e 3) : ℤ)) := by
  rw [gammaPosFourVec_def]
  exact basis_repr_sum_smul ((Pi.basisFun ℤ (Fin (4 * M'))).exteriorPower 4) _ u

end

end Papers.arxiv_2509_05487
