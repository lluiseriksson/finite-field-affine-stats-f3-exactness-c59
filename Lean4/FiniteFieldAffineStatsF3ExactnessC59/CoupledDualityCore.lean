/-
  FiniteFieldAffineStatsF3ExactnessC59/CoupledDualityCore.lean
  Ultra-fast zero-GCD, zero-List-allocation pure-Int kernel verifiers for
  Coupled (a, L_in, L_tr) Line-Partition Duality (Farkas infeasibility & Dual upper bounds)
  specialized for q = 3 and q = 4 in Lean 4.36.0.
-/

import FiniteFieldAffineStatsF3ExactnessC59.Basic

namespace C59

structure FarkasCert where
  k    : Nat
  L    : Nat
  muN  : Int
  nuN  : Int
  rMax : Int
  empty : Bool

structure DualCert where
  k     : Nat
  L     : Nat
  D     : Int
  muN   : Int
  nuN   : Int
  rMax  : Int
  ubN   : Int
  ubD   : Nat

@[inline] def checkPointFarkas (_k L q2 linSum tmax : Nat) (allOne : Bool) (muN nuN rMax : Int) (mustEmpty : Bool) : Bool :=
  let lo := if L > tmax then L - tmax else 0
  let linMax := if allOne then L else linSum
  let hi := if L ≤ linMax then L else linMax
  if lo > hi then true
  else if mustEmpty then false
  else
    let base := -muN * Int.ofNat q2
    (base - nuN * Int.ofNat lo ≤ rMax) && (base - nuN * Int.ofNat hi ≤ rMax)

@[inline] def checkPointDual (_k L c1 q2 linSum tmax : Nat) (allOne : Bool) (D muN nuN rMax : Int) : Bool :=
  let lo := if L > tmax then L - tmax else 0
  let linMax := if allOne then L else linSum
  let hi := if L ≤ linMax then L else linMax
  if lo > hi then true
  else
    let base := D * Int.ofNat c1 - muN * Int.ofNat q2
    (base - nuN * Int.ofNat lo ≤ rMax) && (base - nuN * Int.ofNat hi ≤ rMax)

-- Unrolled tail-recursive partition loops for q = 3 (a1 >= a2 >= a3, a1 + a2 + a3 = k, a1 <= mp)
def loopQ3A2 (k L a1 rem1 : Nat) (lmax : Nat → Nat) (isDual : Bool) (D muN nuN rMax : Int) (mustEmpty : Bool)
    (a2 hi2 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if a2 > hi2 then true
    else
      let a3 := rem1 - a2
      let q2 := a1 * (a1 - 1) + a2 * (a2 - 1) + a3 * (a3 - 1)
      let linSum := lmax a1 + lmax a2 + lmax a3
      let allOne := a1 == k
      let tmax := a2 * a3
      let ok :=
        if isDual then
          let c1 := (if a1 == 1 then 1 else 0) + (if a2 == 1 then 1 else 0) + (if a3 == 1 then 1 else 0)
          checkPointDual k L c1 q2 linSum tmax allOne D muN nuN rMax
        else
          checkPointFarkas k L q2 linSum tmax allOne muN nuN rMax mustEmpty
      ok && loopQ3A2 k L a1 rem1 lmax isDual D muN nuN rMax mustEmpty (a2 + 1) hi2 fuel

def loopQ3A1 (k L : Nat) (lmax : Nat → Nat) (isDual : Bool) (D muN nuN rMax : Int) (mustEmpty : Bool)
    (a1 hi1 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if a1 > hi1 then true
    else
      let rem1 := k - a1
      let lo2 := (rem1 + 1) / 2
      let hi2 := if rem1 ≤ a1 then rem1 else a1
      let ok :=
        if hi2 < lo2 then true
        else loopQ3A2 k L a1 rem1 lmax isDual D muN nuN rMax mustEmpty lo2 hi2 (hi2 - lo2 + 1)
      ok && loopQ3A1 k L lmax isDual D muN nuN rMax mustEmpty (a1 + 1) hi1 fuel

-- Unrolled tail-recursive partition loops for q = 4 (a1 >= a2 >= a3 >= a4, sum = k, a1 <= mp)
def loopQ4A3 (k L a1 a2 rem2 : Nat) (lmax : Nat → Nat) (isDual : Bool) (D muN nuN rMax : Int) (mustEmpty : Bool)
    (a3 hi3 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if a3 > hi3 then true
    else
      let a4 := rem2 - a3
      let q2 := a1 * (a1 - 1) + a2 * (a2 - 1) + a3 * (a3 - 1) + a4 * (a4 - 1)
      let linSum := lmax a1 + lmax a2 + lmax a3 + lmax a4
      let allOne := a1 == k
      let tmax := a3 * a4
      let ok :=
        if isDual then
          let c1 := (if a1 == 1 then 1 else 0) + (if a2 == 1 then 1 else 0) + (if a3 == 1 then 1 else 0) + (if a4 == 1 then 1 else 0)
          checkPointDual k L c1 q2 linSum tmax allOne D muN nuN rMax
        else
          checkPointFarkas k L q2 linSum tmax allOne muN nuN rMax mustEmpty
      ok && loopQ4A3 k L a1 a2 rem2 lmax isDual D muN nuN rMax mustEmpty (a3 + 1) hi3 fuel

def loopQ4A2 (k L a1 rem1 : Nat) (lmax : Nat → Nat) (isDual : Bool) (D muN nuN rMax : Int) (mustEmpty : Bool)
    (a2 hi2 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if a2 > hi2 then true
    else
      let rem2 := rem1 - a2
      let lo3 := (rem2 + 1) / 2
      let hi3 := if rem2 ≤ a2 then rem2 else a2
      let ok :=
        if hi3 < lo3 then true
        else loopQ4A3 k L a1 a2 rem2 lmax isDual D muN nuN rMax mustEmpty lo3 hi3 (hi3 - lo3 + 1)
      ok && loopQ4A2 k L a1 rem1 lmax isDual D muN nuN rMax mustEmpty (a2 + 1) hi2 fuel

def loopQ4A1 (k L : Nat) (lmax : Nat → Nat) (isDual : Bool) (D muN nuN rMax : Int) (mustEmpty : Bool)
    (a1 hi1 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if a1 > hi1 then true
    else
      let rem1 := k - a1
      let lo2 := (rem1 + 2) / 3
      let hi2 := if rem1 ≤ a1 then rem1 else a1
      let ok :=
        if hi2 < lo2 then true
        else loopQ4A2 k L a1 rem1 lmax isDual D muN nuN rMax mustEmpty lo2 hi2 (hi2 - lo2 + 1)
      ok && loopQ4A1 k L lmax isDual D muN nuN rMax mustEmpty (a1 + 1) hi1 fuel

def checkFarkasFast (q d0 : Nat) (exactD : Bool) (lmax : Nat → Nat) (c : FarkasCert) : Bool :=
  let k := c.k; let L := c.L
  let mp := if d0 == 2 && exactD then Nat.min k (q * q) else k
  let fLoN := Int.ofNat (q ^ d0 - 1)
  let fLoD := Int.ofNat (q ^ (d0 + 1) - 1)
  let fHiN := if exactD then fLoN else 1
  let fHiD := if exactD then fLoD else Int.ofNat q
  let slope := c.muN * Int.ofNat (k * (k - 1)) + c.nuN * Int.ofNat L
  let okEnd := c.empty || ((c.rMax * fLoD + slope * fLoN < 0) && (c.rMax * fHiD + slope * fHiN < 0))
  if !okEnd then false
  else if q == 3 then
    let lo1 := (k + 2) / 3
    let hi1 := Nat.min k mp
    if hi1 < lo1 then true else loopQ3A1 k L lmax false 1 c.muN c.nuN c.rMax c.empty lo1 hi1 (hi1 - lo1 + 1)
  else
    let lo1 := (k + 3) / 4
    let hi1 := Nat.min k mp
    if hi1 < lo1 then true else loopQ4A1 k L lmax false 1 c.muN c.nuN c.rMax c.empty lo1 hi1 (hi1 - lo1 + 1)

def checkDualFast (q d0 : Nat) (exactD : Bool) (lmax : Nat → Nat) (c : DualCert) : Bool :=
  let k := c.k; let L := c.L
  let mp := if d0 == 2 && exactD then Nat.min k (q * q) else k
  let fLoN := Int.ofNat (q ^ d0 - 1)
  let fLoD := Int.ofNat (q ^ (d0 + 1) - 1)
  let fHiN := if exactD then fLoN else 1
  let fHiD := if exactD then fLoD else Int.ofNat q
  let slope := c.muN * Int.ofNat (k * (k - 1)) + c.nuN * Int.ofNat L
  let okEnd :=
    (0 ≤ c.ubN) &&
    ((c.rMax * fLoD + slope * fLoN) * Int.ofNat c.ubD ≤ c.ubN * Int.ofNat q * c.D * fLoD) &&
    ((c.rMax * fHiD + slope * fHiN) * Int.ofNat c.ubD ≤ c.ubN * Int.ofNat q * c.D * fHiD)
  if !okEnd then false
  else if q == 3 then
    let lo1 := (k + 2) / 3
    let hi1 := Nat.min k mp
    if hi1 < lo1 then true else loopQ3A1 k L lmax true c.D c.muN c.nuN c.rMax false lo1 hi1 (hi1 - lo1 + 1)
  else
    let lo1 := (k + 3) / 4
    let hi1 := Nat.min k mp
    if hi1 < lo1 then true else loopQ4A1 k L lmax true c.D c.muN c.nuN c.rMax false lo1 hi1 (hi1 - lo1 + 1)

def checkFarkasCover (q d0 Kc : Nat) (exactD : Bool) (lmax : Nat → Nat) (fcerts : List FarkasCert) : Bool :=
  let zeroOk := (List.range q).all fun k => lmax k == 0
  let coverOk := (List.range (Kc + 1 - q)).all fun idx =>
    let k := q + idx
    let lm := lmax k
    let lub := lMaxUb q k
    (List.range (lub - lm)).all fun j =>
      let L := lm + 1 + j
      match fcerts.find? fun c => c.k == k && c.L == L with
      | none => false
      | some c => checkFarkasFast q d0 exactD (fun x => if x < k then lmax x else 0) c
  zeroOk && coverOk

def checkDualList (q d0 : Nat) (exactD : Bool) (lmax : Nat → Nat) (dcerts : List DualCert) : Bool :=
  dcerts.all fun c => checkDualFast q d0 exactD (fun x => if x < c.k then lmax x else 0) c

end C59
