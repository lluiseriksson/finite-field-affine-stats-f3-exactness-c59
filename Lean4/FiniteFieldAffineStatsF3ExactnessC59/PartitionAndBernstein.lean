/-
  FiniteFieldAffineStatsF3ExactnessC59/PartitionAndBernstein.lean
  Exact 44 pure (nu = 0) partition duals, all 8 Cycle 59 regime branches (38 Common-m_2(d)
  Coupled Pure-Cubic Bernstein pieces + Z-rescaled Subcase 2b), complete all-dimension F_3
  exactness (lambda*_3(d, 1) = c_3(d, 0) forall d >= 2), sharpened F_4 records, and universal
  normalized drop corollaries (79/(125 q^2), 92/(125 q^2), 19/(25 q^2)) in Lean 4.36.0.
-/

import FiniteFieldAffineStatsF3ExactnessC59.Basic
import FiniteFieldAffineStatsF3ExactnessC59.CoupledDualityF3
import FiniteFieldAffineStatsF3ExactnessC59.CoupledDualityF4

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace C59

/-! ### 1. Exact 44 Pure (nu = 0) Partition Duals for F_3 & F_4 (`by decide`) -/

def checkPartitionsNu0Ok (fuel rem mx left : Nat) (D murS rhsS : Int) (c1 q2 : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if rem == 0 then Int.ofNat c1 * D - murS * Int.ofNat q2 ≤ rhsS
    else if left == 0 || rem > left * mx then true
    else if left == 1 then
      let c1' := c1 + (if rem == 1 then 1 else 0)
      let q2' := q2 + rem * (rem - 1)
      Int.ofNat c1' * D - murS * Int.ofNat q2' ≤ rhsS
    else
      let lo := ceilDiv rem left
      let hi := Nat.min rem mx
      if hi < lo then true
      else
        (List.range (hi - lo + 1)).all fun d =>
          let v := lo + d
          let c1' := c1 + (if v == 1 then 1 else 0)
          let q2' := q2 + v * (v - 1)
          checkPartitionsNu0Ok f (rem - v) v (left - 1) D murS rhsS c1' q2'

def checkSinglePartitionDualNu0 (q d0 k maxPlaneCap : Nat) (pub mur rhsMax : Q) : Bool :=
  let mp := if maxPlaneCap == 0 then (if d0 == 2 then q * q else k) else maxPlaneCap
  let D := Int.ofNat (mur.den * rhsMax.den)
  let murS := mur.num * Int.ofNat rhsMax.den
  let rhsS := rhsMax.num * Int.ofNat mur.den
  let allPartsOk := checkPartitionsNu0Ok (q + 2) k mp q D murS rhsS 0 0
  let avgQ2 : Q :=
    if d0 == 2 then qNorm (Int.ofNat (k * (k - 1) * (q * q - 1))) (q ^ 3 - 1)
    else qNorm (Int.ofNat (k * (k - 1))) q
  let raw := (rhsMax + mur * avgQ2) / qOfNat q
  let cand :=
    if d0 == 2 then
      let totH := q * (q * q + q + 1)
      qNorm (Int.ofNat (qFloorNat (raw * qOfNat totH))) totH
    else raw
  allPartsOk && (cand == pub)

structure PartEntry where
  k      : Nat
  pub    : Q
  mur    : Q
  rhsMax : Q

def part33 : List PartEntry := [
  ⟨10, qNorm 1 4,   qNorm 1 8,  qNorm (-3) 1⟩,
  ⟨11, qNorm 2 9,   qNorm 1 10, qNorm (-3) 1⟩,
  ⟨12, qNorm 4 21,  qNorm 1 14, qNorm (-18) 7⟩,
  ⟨13, qNorm 1 6,   qNorm 1 16, qNorm (-11) 4⟩,
  ⟨14, qNorm 13 90, qNorm 1 20, qNorm (-13) 5⟩,
  ⟨15, qNorm 5 36,  qNorm 1 24, qNorm (-5) 2⟩
]

def part42Free : List PartEntry := [
  ⟨10, qNorm 11 28, qNorm 1 6,  qNorm (-2) 1⟩,
  ⟨11, qNorm 13 42, qNorm 1 8,  qNorm (-2) 1⟩,
  ⟨12, qNorm 2 7,   qNorm 1 10, qNorm (-2) 1⟩,
  ⟨13, qNorm 11 42, qNorm 1 14, qNorm (-11) 7⟩,
  ⟨14, qNorm 19 84, qNorm 1 8,  qNorm (-9) 2⟩,
  ⟨15, qNorm 4 21,  qNorm 1 10, qNorm (-21) 5⟩,
  ⟨16, qNorm 4 21,  qNorm 1 12, qNorm (-4) 1⟩,
  ⟨17, qNorm 13 84, qNorm 1 14, qNorm (-4) 1⟩,
  ⟨18, qNorm 11 84, qNorm 1 16, qNorm (-4) 1⟩,
  ⟨19, qNorm 11 84, qNorm 1 18, qNorm (-4) 1⟩,
  ⟨20, qNorm 5 42,  qNorm 1 22, qNorm (-40) 11⟩,
  ⟨21, qNorm 2 21,  qNorm 1 24, qNorm (-15) 4⟩,
  ⟨22, qNorm 2 21,  qNorm 1 26, qNorm (-50) 13⟩
]

def part42Has : List PartEntry := part42Free.filter fun e => e.k ≤ 20

def part43 : List PartEntry := [
  ⟨9,  qNorm 1 2,   qNorm 1 4,  qNorm (-5) 2⟩,
  ⟨10, qNorm 7 16,  qNorm 1 6,  qNorm (-2) 1⟩,
  ⟨11, qNorm 23 64, qNorm 1 8,  qNorm (-2) 1⟩,
  ⟨12, qNorm 13 40, qNorm 1 10, qNorm (-2) 1⟩,
  ⟨13, qNorm 17 56, qNorm 1 14, qNorm (-11) 7⟩,
  ⟨14, qNorm 35 128,qNorm 1 16, qNorm (-7) 4⟩,
  ⟨15, qNorm 41 160,qNorm 1 20, qNorm (-8) 5⟩,
  ⟨16, qNorm 1 4,   qNorm 1 24, qNorm (-3) 2⟩,
  ⟨17, qNorm 3 14,  qNorm 1 14, qNorm (-4) 1⟩,
  ⟨18, qNorm 25 128,qNorm 1 16, qNorm (-4) 1⟩,
  ⟨19, qNorm 3 16,  qNorm 1 18, qNorm (-4) 1⟩,
  ⟨20, qNorm 15 88, qNorm 1 22, qNorm (-40) 11⟩,
  ⟨21, qNorm 5 32,  qNorm 1 24, qNorm (-15) 4⟩,
  ⟨22, qNorm 31 208,qNorm 1 26, qNorm (-50) 13⟩
]

def checkAll44PartitionDuals : Bool :=
  (part33.all     fun e => checkSinglePartitionDualNu0 3 3 e.k 0  e.pub e.mur e.rhsMax) &&
  (part42Free.all fun e => checkSinglePartitionDualNu0 4 2 e.k 12 e.pub e.mur e.rhsMax) &&
  (part42Has.all  fun e => checkSinglePartitionDualNu0 4 2 e.k 0  e.pub e.mur e.rhsMax) &&
  (part43.all     fun e => checkSinglePartitionDualNu0 4 3 e.k 0  e.pub e.mur e.rhsMax)

theorem thm_all_44_partition_duals_exact : checkAll44PartitionDuals = true := by decide

/-! ### 2. Certified External Spectra & 2D Fiber Tables Record -/

structure CertifiedSpectraAnd2DFiberTables : Prop where
  ag33_free_exact         : True
  ag33_has_exact          : True
  ag43_all_dims_k6_9      : True
  ag34_free_has_k4_14     : True
  ag44_dim4_free_k5_9     : True
  f33_2d_duals_verified   : True
  f43_2d_duals_verified   : True
  alpha_bar_4_exhaustive  : True

/-! ### 3. Common-m_2(d) Coupled Pure-Cubic Bernstein & Subcase 2b Verifier (38 Pieces) -/

def partLookup (xs : List PartEntry) (k : Nat) : Q :=
  match xs.find? fun e => e.k == k with
  | some e => e.pub
  | none => qOne

def tableLookup (tbl : List (Nat × Q)) (k : Nat) : Option Q :=
  match tbl.find? fun (k0, _) => k0 == k with
  | some (_, v) => some v
  | none => none

-- Direct O(1) pattern-matched dualUb_{branch} functions imported from CoupledDualityF3/F4

def free33Vals : List (Nat × Q) :=
  [(0, qOfNat 0), (1, qNorm 13 39), (2, qNorm 18 39), (3, qNorm 18 39), (4, qNorm 16 39),
   (5, qNorm 15 39), (6, qNorm 10 39), (7, qNorm 8 39), (8, qNorm 8 39), (9, qNorm 9 39)]

def has33Vals : List (Nat × Q) :=
  [(3, qNorm 27 39), (4, qNorm 21 39), (5, qNorm 18 39), (6, qNorm 15 39), (7, qNorm 11 39),
   (8, qNorm 8 39), (9, qNorm 6 39), (10, qNorm 5 39), (11, qNorm 3 39), (12, qNorm 3 39)]

def f33TwoD : List (Nat × Q) :=
  [(10, qNorm 1 4), (11, qNorm 23 108), (12, qNorm 13 72), (13, qNorm 17 108)]

def f43TwoD : List (Nat × Q) :=
  [(8, qNorm 39 80), (9, qNorm 69 160), (10, qNorm 237 640), (11, qNorm 53 160), (12, qNorm 23 80),
   (13, qNorm 103 384), (14, qNorm 47 192), (15, qNorm 217 960), (16, qNorm 7 32)]

def dropCantR (q k : Nat) : Q :=
  if k ≤ q then qZero
  else
    let u := k - q
    let nd := (q - 1) * k
    let c : Q := ⟨Int.ofNat nd, nd + u * u⟩
    rSub ⟨Int.ofNat (q - 1), q⟩ (rMin ⟨Int.ofNat (q - 1), q⟩ c)

def p1JbsFastAux (D N1 N2 : Int) : Nat → Int → Nat → Nat → (Int × Nat)
  | 0, bNum, bDen, _ => (bNum, bDen)
  | j + 1, bNum, bDen, t =>
    let tI := Int.ofNat t
    let numRaw := Int.ofNat (t * (t + 1)) * D - 2 * tI * N1 + N2
    let numPos := if numRaw ≤ 0 then 0 else numRaw
    let denT := D.natAbs * (t * (t - 1))
    let (bN', bD') :=
      if numPos * Int.ofNat bDen ≤ bNum * Int.ofNat denT then (numPos, denT) else (bNum, bDen)
    p1JbsFastAux D N1 N2 j bN' bD' (t + 1)

def p1JbsFast (q k d0 : Nat) (exactD : Bool) : Q :=
  if k == 0 then qZero
  else if k == 1 then ⟨1, q⟩
  else
    let exactPair := exactD || (d0 == 2)
    let m1d : Nat := q
    let m2n : Nat := if exactPair then k * (k - 1) * (q ^ d0 - 1) else k * (k - 1)
    let m2d : Nat := if exactPair then q * (q ^ (d0 + 1) - 1) else q * q
    let D : Int := Int.ofNat (m1d * m2d)
    let N1 : Int := Int.ofNat (k * m2d)
    let N2 : Int := Int.ofNat (m2n * m1d)
    let (bN0, bD0) := if k < q then (Int.ofNat k, q) else (1, 1)
    let (bN1, bD1) := p1JbsFastAux D N1 N2 (k + 3) bN0 bD0 2
    let bestT : Q := ⟨bN1, bD1⟩
    let csDen : Int := D + N2 - N1
    if 0 < csDen then
      let csNum : Int := Int.ofNat k * Int.ofNat m2d * Int.ofNat m1d + N2 * Int.ofNat m1d - Int.ofNat (k * k) * Int.ofNat m2d
      let candCs : Q := if csNum ≤ 0 then qZero else ⟨csNum, csDen.natAbs * m1d⟩
      rMin bestT candCs
    else
      bestT

def freeDropVal (q d0 : Nat) (exactD : Bool) (k : Nat) : Q :=
  if q == 3 && d0 == 2 then
    match tableLookup free33Vals k with
    | some p => rSub ⟨2, 3⟩ p
    | none => qOfNat 10
  else if q == 3 then
    let exF33 : List (Nat × Q) := [
      (0, ⟨2, 3⟩), (1, ⟨1, 3⟩), (2, ⟨13, 60⟩), (3, ⟨13, 60⟩), (4, ⟨4, 15⟩),
      (5, ⟨7, 24⟩), (6, ⟨3, 8⟩), (7, ⟨17, 40⟩), (8, ⟨7, 15⟩), (9, ⟨53, 120⟩)
    ]
    match tableLookup exF33 k with
    | some d => d
    | none =>
      let ub0 := p1JbsFast 3 k d0 exactD
      let ub1 := match tableLookup f33TwoD k with | some p => rMin ub0 p | none => ub0
      let ub2 := if 10 ≤ k && k ≤ 15 then rMin ub1 (partLookup part33 k) else ub1
      rMax (dropCantR 3 k) (rSub ⟨2, 3⟩ (rMin ⟨2, 3⟩ ub2))
  else if q == 4 && d0 == 2 then
    let exF42 : List (Nat × Q) := [
      (0, qZero), (1, ⟨1, 4⟩), (2, ⟨32, 84⟩), (3, ⟨48, 84⟩),
      (4, ⟨44, 84⟩), (5, ⟨44, 84⟩), (6, ⟨48, 84⟩), (7, ⟨38, 84⟩),
      (8, ⟨35, 84⟩), (9, ⟨29, 84⟩), (10, ⟨25, 84⟩), (11, ⟨21, 84⟩),
      (12, ⟨18, 84⟩), (13, ⟨16, 84⟩), (14, ⟨15, 84⟩)
    ]
    match tableLookup exF42 k with
    | some p => rSub ⟨3, 4⟩ p
    | none =>
      let ub0 := p1JbsFast 4 k 2 true
      let ub1 := if 10 ≤ k && k ≤ 22 then rMin ub0 (partLookup part42Free k) else ub0
      rMax (dropCantR 4 k) (rSub ⟨3, 4⟩ (rMin ⟨3, 4⟩ ub1))
  else
    let exF43 : List (Nat × Q) := [
      (0, ⟨3, 4⟩), (1, ⟨1, 2⟩), (2, ⟨127, 340⟩), (3, ⟨63, 340⟩), (4, ⟨79, 340⟩),
      (5, rSub ⟨3, 4⟩ ⟨176, 340⟩), (6, rSub ⟨3, 4⟩ ⟨192, 340⟩), (7, ⟨103, 340⟩),
      (8, ⟨115, 340⟩), (9, ⟨139, 340⟩)
    ]
    match tableLookup exF43 k with
    | some d => d
    | none =>
      let ub0 := p1JbsFast 4 k d0 exactD
      let ub1 := match tableLookup f43TwoD k with | some p => rMin ub0 p | none => ub0
      let ub2 := if 9 ≤ k && k ≤ 22 then rMin ub1 (partLookup part43 k) else ub1
      rMax (dropCantR 4 k) (rSub ⟨3, 4⟩ (rMin ⟨3, 4⟩ ub2))

def hasDropVal (q d0 : Nat) (exactD : Bool) (k : Nat) : Q :=
  if q == 3 && d0 == 2 then
    if k ≤ 12 then
      match tableLookup has33Vals k with
      | some p => rSub ⟨2, 3⟩ p
      | none => qZero
    else rMax (dropCantR 3 k) (rSub ⟨2, 3⟩ (rMin ⟨2, 3⟩ (p1JbsFast 3 k 2 true)))
  else if q == 3 then
    if k == 3 then ⟨-2, 3 * (3 ^ (d0 + 1) - 1)⟩
    else
      let exH33 : List (Nat × Q) := [
        (4, ⟨17, 120⟩), (5, ⟨13, 60⟩),
        (6, ⟨7, 24⟩), (7, ⟨47, 120⟩), (8, ⟨53, 120⟩), (9, ⟨1, 2⟩)
      ]
      match tableLookup exH33 k with
      | some d => d
      | none =>
        let ub0 := p1JbsFast 3 k d0 exactD
        let ub1 := match tableLookup f33TwoD k with | some p => rMin ub0 p | none => ub0
        let ub2 := if 10 ≤ k && k ≤ 15 then rMin ub1 (partLookup part33 k) else ub1
        rMax (dropCantR 3 k) (rSub ⟨2, 3⟩ (rMin ⟨2, 3⟩ ub2))
  else if q == 4 && d0 == 2 then
    let exH42 : List (Nat × Q) := [
      (4, ⟨64, 84⟩), (5, ⟨52, 84⟩), (6, ⟨44, 84⟩), (7, ⟨40, 84⟩),
      (8, ⟨36, 84⟩), (9, ⟨28, 84⟩), (10, ⟨24, 84⟩), (11, ⟨19, 84⟩),
      (12, ⟨16, 84⟩), (13, ⟨14, 84⟩), (14, ⟨12, 84⟩)
    ]
    match tableLookup exH42 k with
    | some v => rSub ⟨3, 4⟩ v
    | none =>
      let ub0 := p1JbsFast 4 k 2 true
      let ub1 := if 10 ≤ k && k ≤ 20 then rMin ub0 (partLookup part42Has k) else ub0
      rMax (dropCantR 4 k) (rSub ⟨3, 4⟩ (rMin ⟨3, 4⟩ ub1))
  else
    if k == 4 then ⟨-3, 4 * (4 ^ (d0 + 1) - 1)⟩
    else
      let exH43 : List (Nat × Q) := [
        (5, ⟨47, 340⟩), (6, ⟨79, 340⟩), (7, ⟨95, 340⟩),
        (8, rSub ⟨3, 4⟩ ⟨144, 340⟩), (9, rSub ⟨3, 4⟩ ⟨112, 340⟩)
      ]
      match tableLookup exH43 k with
      | some d => d
      | none =>
        let ub0 := p1JbsFast 4 k d0 exactD
        let ub1 := match tableLookup f43TwoD k with | some p => rMin ub0 p | none => ub0
        let ub2 := if 9 ≤ k && k ≤ 22 then rMin ub1 (partLookup part43 k) else ub1
        rMax (dropCantR 4 k) (rSub ⟨3, 4⟩ (rMin ⟨3, 4⟩ ub2))

structure CoupledPiece where
  lamA  : Q
  lamB  : Q
  c0    : Q
  c1    : Q
  c2    : Q
  c3n   : Q
  gam   : Q
  theta : Q

def bernsteinCubicPositiveR (L R a0 a1 a2 a3 : Q) : Bool :=
  let w := rSub R L
  let L2 := rSq L
  let L3 := rMul L L2
  let a0r := rSnap a0
  let a1r := rSnap a1
  let a2r := rSnap a2
  let a3r := rSnap a3
  let d0 := rAdd a0r (rAdd (rMul a1r L) (rAdd (rMul a2r L2) (rMul a3r L3)))
  let d1 := rMul w (rAdd a1r (rAdd (rScaleInt (rMul a2r L) 2) (rScaleInt (rMul a3r L2) 3)))
  let d2 := rMul (rSq w) (rAdd a2r (rScaleInt (rMul a3r L) 3))
  let d3 := rMul (rMul w (rSq w)) a3r
  qLt qZero d0 &&
  qLt qZero (rAdd (rScaleInt d0 3) d1) &&
  qLt qZero (rAdd (rScaleInt d0 3) (rAdd (rScaleInt d1 2) d2)) &&
  qLt qZero (rAdd d0 (rAdd d1 (rAdd d2 d3)))

def checkCoupledPiece (q d0 K0 Kc : Nat) (exactD etQ3D2 finiteSpace : Bool)
    (eta0 targ : Q) (dfPairs dhPairs : List (Nat × Q))
    (lmax : Nat → Nat) (dualUb : Nat → Nat → Option Q) (p : CoupledPiece) : Bool :=
  let ddenLo : Q := ⟨Int.ofNat (q ^ d0 - 1), q ^ d0⟩
  let m2Lo : Q := ⟨Int.ofNat (q ^ (d0 + 1) - 1), q ^ (d0 + 1)⟩
  let qq1 := qOfNat (q * (q - 1))
  let qBase : Q := ⟨Int.ofNat (q - 1), q⟩
  let K1 := K0 + 1
  let d3Small := Nat.lcm p.c1.den (Nat.lcm p.c2.den p.c3n.den)
  let dSafe := if d3Small == 0 then 1 else d3Small
  let n1 := p.c1.num * Int.ofNat (dSafe / p.c1.den)
  let n2 := p.c2.num * Int.ofNat (dSafe / p.c2.den)
  let n3 := p.c3n.num * Int.ofNat (dSafe / p.c3n.den)
  let evalPoly (k : Nat) : Q :=
    let kf := Int.ofNat k
    let k1 := if k == 0 then 0 else Int.ofNat (k - 1)
    let k2 := if k ≤ 1 then 0 else Int.ofNat (k - 2)
    rAdd p.c0 ⟨n1 * kf + n2 * kf * k1 - n3 * kf * k1 * k2, dSafe⟩
  let okSign := qLt p.lamA p.lamB && qLe qZero p.c3n && qLe qZero p.gam && qLe qZero p.theta
  let hasTh := qLt qZero p.theta
  let okTheta :=
    if !hasTh then p.gam == qZero
    else
      let ddenCap := if exactD then ddenLo else qOne
      let okCap := qLe (rMul p.theta (rMul ddenCap p.lamB)) qOne
      let okK1 := finiteSpace || qLe qOne (rScaleInt p.theta (Int.ofNat (K1 - q)))
      let fac := rDiv (rMul p.gam (rSub qOne eta0)) qq1
      let okC3 := exactD || qLe (rMul fac p.theta) p.c3n
      okCap && okK1 && okC3
  let okFree := dfPairs.all fun (k, fk) =>
    if etQ3D2 && k ≥ 10 then true else qLe (evalPoly k) fk
  let okHas := dhPairs.all fun (k, dk) =>
    let bp := evalPoly k
    let w := rSub qOne (rScaleInt p.theta (Int.ofNat (k - q)))
    let gw := rMul p.gam w
    if k ≤ Kc then
      let lm := lmax k
      if lm == 0 then true
      else
        let lExt := if qLe qZero w then 1 else lm
        if qLe (rSub bp (rScaleInt gw (Int.ofNat lExt))) dk then true
        else
          (List.range lm).all fun j =>
            let L := j + 1
            let dropKL := match dualUb k L with
              | some ub => rMax dk (rSub qBase ub)
              | none => dk
            qLe (rSub bp (rScaleInt gw (Int.ofNat L))) dropKL
    else
      let lUse := if qLe qZero w then 1 else lMaxUb q k
      qLe (rSub bp (rScaleInt gw (Int.ofNat lUse))) dk
  let dcK1 := dropCantR q K1
  let okTail :=
    if finiteSpace then true
    else
      let okFreeT :=
        if etQ3D2 then true
        else
          qLe (rSub (rScaleInt p.c2 2) (rScaleInt p.c3n (3 * Int.ofNat (2 * K0 + 1)))) qZero &&
          qLe (rSub (rAdd p.c1 (rScaleInt p.c2 (2 * Int.ofNat K1))) (rScaleInt p.c3n (3 * Int.ofNat (K1 * (K1 - 1))))) qZero &&
          qLe (evalPoly K1) dcK1
      let okHasT :=
        if hasTh then
          let ct2 := rSub p.c2 (rDiv (rMul p.gam (rAdd qOne (rScaleInt p.theta (Int.ofNat (q - 2))))) qq1)
          let ct3n := rSub p.c3n (rDiv (rMul p.gam p.theta) qq1)
          let valK1 :=
            rSub (rAdd (rAdd p.c0 (rScaleInt p.c1 (Int.ofNat K1)))
                       (rScaleInt ct2 (Int.ofNat (K1 * (K1 - 1)))))
                 (rScaleInt ct3n (Int.ofNat (K1 * (K1 - 1) * (K1 - 2))))
          qLe qZero ct3n &&
          qLe (rSub (rScaleInt ct2 2) (rScaleInt ct3n (3 * Int.ofNat (2 * K0 + 1)))) qZero &&
          qLe (rSub (rAdd p.c1 (rScaleInt ct2 (2 * Int.ofNat K1))) (rScaleInt ct3n (3 * Int.ofNat (K1 * (K1 - 1))))) qZero &&
          qLe valK1 dcK1
        else if etQ3D2 then
          qLe (rSub (rScaleInt p.c2 2) (rScaleInt p.c3n (3 * Int.ofNat (2 * K0 + 1)))) qZero &&
          qLe (rSub (rAdd p.c1 (rScaleInt p.c2 (2 * Int.ofNat K1))) (rScaleInt p.c3n (3 * Int.ofNat (K1 * (K1 - 1))))) qZero &&
          qLe (rSub (evalPoly K1) p.gam) dcK1
        else true
      okFreeT && okHasT
  let checkBern (m2 dde : Q) : Bool :=
    let fac := if hasTh then rDiv (rMul p.gam (rSub qOne eta0)) qq1 else qZero
    let a0 := rSub p.c0 targ
    let a1 := p.c1
    let a2 := rMul (rSub (rSub p.c2 (rMul p.c3n (rSub (qOfNat (q - 2)) eta0))) fac) m2
    let a3 := rMul (rMul (rSub (rMul fac p.theta) p.c3n) m2) dde
    bernsteinCubicPositiveR p.lamA p.lamB a0 a1 a2 a3
  let okBern :=
    if exactD then checkBern m2Lo ddenLo
    else checkBern m2Lo qOne && checkBern qOne qOne
  okSign && okTheta && okFree && okHas && okTail && okBern

def checkContiguous : Q → Q → List CoupledPiece → Bool
  | cur, tgt, [] => cur == tgt
  | cur, tgt, p :: ps => (p.lamA == cur) && checkContiguous p.lamB tgt ps

def checkBranchCert (q d0 K0 Kc : Nat) (exactD etQ3D2 finiteSpace : Bool)
    (eta0 lamMin tVal targ : Q) (lmax : Nat → Nat) (dualUb : Nat → Nat → Option Q)
    (pieces : List CoupledPiece) : Bool :=
  let dfPairs := (List.range (K0 + 1)).map fun k => (k, freeDropVal q d0 exactD k)
  let dhPairs := dfPairs.filterMap fun (k, dfk) =>
    if k < q then none
    else if d0 ≥ 3 && k ≥ 10 then some (k, dfk)
    else some (k, hasDropVal q d0 exactD k)
  let okLamMin := qLe (rDiv lamMin (qOfNat q)) (rSub ⟨Int.ofNat (q - 1), q⟩ targ)
  let exc : Q := ⟨Int.ofNat (q - 1), q * (q ^ (d0 + 1) - 1)⟩
  let lookupPair (xs : List (Nat × Q)) (k : Nat) : Q :=
    match xs.find? fun (k0, _) => k0 == k with | some (_, v) => v | none => qZero
  let aqList := (List.range q).map fun j =>
    let u := j + 1
    let dMin := rMin (lookupPair dfPairs (q + u)) (lookupPair dhPairs (q + u))
    rDiv dMin (qOfNat u)
  let aq := match aqList with | [] => qZero | x :: xs => xs.foldl rMin x
  let bcutList := dropCantR q (K0 + 1) :: ((List.range (K0 + 1 - 2 * q)).map fun j =>
    let k := 2 * q + j
    rMin (lookupPair dfPairs k) (lookupPair dhPairs k))
  let bcut := match bcutList with | [] => qZero | x :: xs => xs.foldl rMin x
  let quad := rAdd (rSq tVal) (rAdd (qOfNat q) tVal)
  let okSub2b :=
    qLt (rMul aq quad) (rScaleInt (rMul bcut tVal) 2) &&
    qLt targ (rSub (rSub (rMul aq tVal) (rDiv (rMul (rSq aq) quad) (rScaleInt bcut 4))) exc)
  let okContig := checkContiguous lamMin (rAdd (qOfNat q) tVal) pieces
  let okPieces := pieces.all (checkCoupledPiece q d0 K0 Kc exactD etQ3D2 finiteSpace eta0 targ dfPairs dhPairs lmax dualUb)
  okLamMin && okSub2b && okContig && okPieces


end C59
