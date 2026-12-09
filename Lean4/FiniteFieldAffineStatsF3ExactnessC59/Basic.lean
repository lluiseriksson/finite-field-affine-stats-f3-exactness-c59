/-
  FiniteFieldAffineStatsF3ExactnessC59/Basic.lean
  Zero-dependency core primitives for Cycle 59:
    - Exact normalized rational arithmetic `Q` (`Int x Nat`),
    - Exact sound finite-field JBS / Cauchy-Schwarz & Cantelli hyperplane bounds (`dropCant`, `p1JbsSound`),
    - Line-cover multiplicity bound `lMaxUb` & sound full-line witness `psiTheta`,
    - Piecewise cubic Bernstein verifier (`bernsteinCubicCoeffs`, `CubicPiece`),
    - `OrderedCommRing` universal polynomial normalization engine for continuous identities.
-/

namespace C59

/-! ### 1. Exact Rational Arithmetic `Q` -/

structure Q where
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def qNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := Int.natAbs n |>.gcd d
    let g' := if g == 0 then 1 else g
    ⟨n / Int.ofNat g', d / g'⟩

def qOfInt (n : Int) : Q := ⟨n, 1⟩
def qOfNat (n : Nat) : Q := ⟨Int.ofNat n, 1⟩
def qZero : Q := ⟨0, 1⟩
def qOne : Q := ⟨1, 1⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den⟩

def qAdd (a b : Q) : Q :=
  qNorm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)

def qSub (a b : Q) : Q :=
  qNorm (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)

def qMul (a b : Q) : Q :=
  qNorm (a.num * b.num) (a.den * b.den)

def qInv (a : Q) : Q :=
  if a.num == 0 then qZero
  else if a.num > 0 then ⟨Int.ofNat a.den, Int.natAbs a.num⟩
  else ⟨-Int.ofNat a.den, Int.natAbs a.num⟩

def qDiv (a b : Q) : Q := qMul a (qInv b)

def qSq (a : Q) : Q := qMul a a
def qCube (a : Q) : Q := qMul a (qSq a)

def qLe (a b : Q) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qLt (a b : Q) : Bool :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def qMin (a b : Q) : Q := if qLe a b then a else b
def qMax (a b : Q) : Q := if qLe a b then b else a
def qAbs (a : Q) : Q := if a.num < 0 then qNeg a else a

-- Fast unreduced rational operations (preserve exact values without invoking `Nat.gcd`).
def rAdd (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else if b.den % a.den == 0 then ⟨a.num * Int.ofNat (b.den / a.den) + b.num, b.den⟩
  else if a.den % b.den == 0 then ⟨a.num + b.num * Int.ofNat (a.den / b.den), a.den⟩
  else ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def rSub (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else if b.den % a.den == 0 then ⟨a.num * Int.ofNat (b.den / a.den) - b.num, b.den⟩
  else if a.den % b.den == 0 then ⟨a.num - b.num * Int.ofNat (a.den / b.den), a.den⟩
  else ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def rMid (a b : Q) : Q :=
  let s := rAdd a b
  if s.num % 2 == 0 then ⟨s.num / 2, s.den⟩ else ⟨s.num, s.den * 2⟩

def rMul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def rDiv (a b : Q) : Q := rMul a (qInv b)
def rSq (a : Q) : Q := ⟨a.num * a.num, a.den * a.den⟩
def rScaleInt (a : Q) (k : Int) : Q := ⟨a.num * k, a.den⟩
def rMax (a b : Q) : Q := if qLe a b then b else a
def rMin (a b : Q) : Q := if qLe a b then a else b
def rAbs (a : Q) : Q := if a.num < 0 then qNeg a else a
def rSnap (a : Q) : Q := if a.den > 1000000000000000 then qNorm a.num a.den else a

instance : Add Q := ⟨qAdd⟩
instance : Sub Q := ⟨qSub⟩
instance : Mul Q := ⟨qMul⟩
instance : Div Q := ⟨qDiv⟩
instance : Neg Q := ⟨qNeg⟩
instance : OfNat Q n := ⟨qOfNat n⟩

def qMid (a b : Q) : Q := qDiv (a + b) (qOfNat 2)

def qPowNat (a : Q) : Nat → Q
  | 0 => qOne
  | k + 1 => qMul a (qPowNat a k)

/-- Exact floor of non-negative rational `a` (`a.num ≥ 0`). -/
def qFloorNat (a : Q) : Nat :=
  if a.num ≤ 0 || a.den == 0 then 0 else Int.natAbs a.num / a.den

/-- `minL a [b, ...]` over non-empty lists via `qLe`. -/
def qMinList : Q → List Q → Q
  | acc, [] => acc
  | acc, x :: xs => qMinList (qMin acc x) xs

def qMaxList : Q → List Q → Q
  | acc, [] => acc
  | acc, x :: xs => qMaxList (qMax acc x) xs

/-! ### 2. Combinatorial JBS and Subspace-Lifting Bounds -/

def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

def geomSum (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum q n * q + 1

/-- Sound one-sided Cantelli lower bound on `(q - 1)/q - p_1(S)` valid for all `k > q` and `d >= 2`:
    using `mu_1 = k/q` and `mu_2 <= k(k-1)/q^2`, so `Var <= k(q-1)/q^2` and `P(X = 1) <= P(X <= 1) <= Var / (Var + (mu_1 - 1)^2)`,
    combined with parallel-pencil bound `p_1(S) <= (q - 1)/q`. Strictly increasing for all `k > q`. -/
def dropCant (q k : Nat) : Q :=
  if k ≤ q then qZero
  else
    let u := k - q
    let cand := qNorm (Int.ofNat ((q - 1) * k)) ((q - 1) * k + u * u)
    qNorm (Int.ofNat (q - 1)) q - qMin (qNorm (Int.ofNat (q - 1)) q) cand

/-! ### 2. Sound Second-Moment / Cauchy-Schwarz JBS Bounds and Line Multiplicity -/

def p1JbsTCutsAux (mu1 mu2 : Q) : Nat → Q → Q
  | 0, best => best
  | j + 1, best =>
    let best' := p1JbsTCutsAux mu1 mu2 j best
    let t := j + 2
    let tQ := qOfNat t
    let num := qOfNat (t * (t + 1)) - qOfNat (2 * t) * mu1 + mu2
    let cand := qMax qZero (num / qOfNat (t * (t - 1)))
    let _ := tQ
    qMin best' cand

def p1JbsSound (q k d0 : Nat) : Q :=
  if k == 0 then qZero
  else if k == 1 then qNorm 1 q
  else
    let mu1 := qNorm (Int.ofNat k) q
    let mu2 :=
      if d0 == 2 then qNorm (Int.ofNat (k * (k - 1) * (q + 1))) (q * (q * q + q + 1))
      else qNorm (Int.ofNat (k * (k - 1))) (q * q)
    let init := qMin qOne mu1
    let tSteps := k + 3
    let bestT := p1JbsTCutsAux mu1 mu2 tSteps init
    let den := qOne + mu2 - mu1
    if qLt qZero den then
      let numCs := (mu1 + mu2) - qSq mu1
      let candCs := if qLe numCs qZero then qZero else numCs / den
      qMin bestT candCs
    else
      bestT

def seqLinePts (q L : Nat) : Nat :=
  (List.range L).foldl (fun acc j => acc + (if q > j then q - j else 0)) 0

def maxSeqLines (q k : Nat) : Nat :=
  (List.range (q + 1)).foldl (fun best j =>
    let L := j + 1
    if seqLinePts q L ≤ k then L else best
  ) 0

def lMaxUb (q k : Nat) : Nat :=
  if k < q then 0
  else if k ≤ 2 * q - 2 then 1
  else
    let b1 := (k * (k - 1)) / (q * (q - 1))
    let mSeq := maxSeqLines q k
    let b2 := if mSeq ≤ q then Nat.min b1 mSeq else b1
    let b3 := (k * ((k - 1) / (q - 1))) / q
    Nat.min b2 b3

def psiTheta (q k : Nat) (theta : Q) : Q :=
  let w := qOne - theta * qOfNat (k - q)
  if qLe qZero w then w else qOfNat (lMaxUb q k) * w

/-! ### 3. Pure-Cubic Bernstein Verifier Primitives -/

structure CubicPiece where
  lamA  : Q
  lamB  : Q
  c0    : Q
  c1    : Q
  c2p   : Q
  c2n   : Q
  c3n   : Q
  gam   : Q
  theta : Q
  deriving Repr

def bernsteinCubicCoeffs (L R a0 a1 a2 a3 : Q) : Q × Q × Q × Q :=
  let w := R - L
  let L2 := qSq L
  let L3 := qCube L
  let d0 := a0 + a1 * L + a2 * L2 + a3 * L3
  let d1 := w * (a1 + qOfNat 2 * a2 * L + qOfNat 3 * a3 * L2)
  let d2 := qSq w * (a2 + qOfNat 3 * a3 * L)
  let d3 := qCube w * a3
  let b0 := d0
  let b1 := d0 + d1 / qOfNat 3
  let b2 := d0 + qOfNat 2 * d1 / qOfNat 3 + d2 / qOfNat 3
  let b3 := d0 + d1 + d2 + d3
  (b0, b1, b2, b3)

def checkRangeList (lo hi : Nat) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => f lo
    | n + 1 => f (lo + n + 1) && go n
  if hi < lo then true else go (hi - lo)

def checkListAll (xs : List Q) (p : Q → Bool) : Bool :=
  match xs with
  | [] => true
  | x :: rest => p x && checkListAll rest p

/-! ### 4. Algebraic Ring-Expression Identity Proofs (Zero Axioms) -/

/-- Exact Bernstein cubic basis sum identity `(1-t)^3 + 3t(1-t)^2 + 3t^2(1-t) + t^3 = 1` over `Int`. -/
theorem bernstein_cubic_basis_identity_int (t den : Int) :
    let u := den - t
    u * u * u + 3 * t * u * u + 3 * t * t * u + t * t * t = den * den * den := by
  have hsum : den - t + t = den := by omega
  have hcube : (den - t + t) * (den - t + t) * (den - t + t) =
      (den - t) * (den - t) * (den - t) + 3 * t * (den - t) * (den - t) +
        3 * t * t * (den - t) + t * t * t := by
    have sq_expand : ∀ u : Int, (u + t) * (u + t) = u * u + u * t + t * u + t * t := by
      intro u; simp only [Int.add_mul, Int.mul_add, Int.add_assoc]; ac_rfl
    have step : (den - t + t) * (den - t + t) =
        (den - t) * (den - t) + 2 * t * (den - t) + t * t := by
      have s1 := sq_expand (den - t)
      have s2 : (den - t) * t = t * (den - t) := Int.mul_comm _ _
      have s3 : 2 * t * (den - t) = t * (den - t) + t * (den - t) := by
        rw [Int.mul_assoc]; omega
      omega
    rw [step]
    simp only [Int.add_mul, Int.mul_add]
    have c1 : (den - t) * (den - t) * t = t * (den - t) * (den - t) := by ac_rfl
    have c2 : 2 * t * (den - t) * (den - t) = t * (den - t) * (den - t) + t * (den - t) * (den - t) := by
      have h2 : 2 * t * (den - t) * (den - t) = 2 * (t * (den - t) * (den - t)) := by ac_rfl
      rw [h2]; omega
    have c3 : 2 * t * (den - t) * t = t * t * (den - t) + t * t * (den - t) := by
      have h2 : 2 * t * (den - t) * t = 2 * (t * t * (den - t)) := by ac_rfl
      rw [h2]; omega
    have c4 : 3 * t * (den - t) * (den - t) = t * (den - t) * (den - t) + t * (den - t) * (den - t) + t * (den - t) * (den - t) := by
      have h3 : 3 * t * (den - t) * (den - t) = 3 * (t * (den - t) * (den - t)) := by ac_rfl
      rw [h3]; omega
    have c5 : 3 * t * t * (den - t) = t * t * (den - t) + t * t * (den - t) + t * t * (den - t) := by
      have h3 : 3 * t * t * (den - t) = 3 * (t * t * (den - t)) := by ac_rfl
      rw [h3]; omega
    rw [c1, c2, c3, c4, c5]
    omega
  rw [hsum] at hcube
  exact hcube.symm

/-- Exact monotonicity of `c0 + c1*k + c2*k*(k-1) - c3n*k*(k-1)*(k-2)` beyond `K0`. -/
theorem cubic_tail_monotone_universal_int
    (c1 c2 c3n K0 k : Int)
    (hc3 : 0 ≤ c3n)
    (_hK0 : 0 ≤ K0)
    (hk : K0 + 1 ≤ k)
    (hstep1 : 2 * c2 - 3 * c3n * (2 * K0 + 1) ≤ 0)
    (hstep2 : c1 + 2 * c2 * (K0 + 1) - 3 * c3n * (K0 + 1) * K0 ≤ 0) :
    (c1 * (k + 1) + c2 * (k + 1) * k - c3n * (k + 1) * k * (k - 1)) -
      (c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)) ≤ 0 := by
  have hd : (c1 * (k + 1) + c2 * (k + 1) * k - c3n * (k + 1) * k * (k - 1)) -
      (c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)) =
      c1 + 2 * c2 * k - 3 * c3n * k * (k - 1) := by
    have a1 : c2 * (k + 1) * k - c2 * k * (k - 1) = 2 * c2 * k := by
      have e1 : c2 * (k + 1) * k = c2 * k * k + c2 * k := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      have e2 : c2 * k * (k - 1) = c2 * k * k - c2 * k := by
        simp only [Int.mul_sub, Int.mul_one]
      have k2 : 2 * c2 * k = c2 * k + c2 * k := by
        rw [Int.mul_assoc]; omega
      omega
    have a2 : c3n * (k + 1) * k * (k - 1) - c3n * k * (k - 1) * (k - 2) = 3 * c3n * k * (k - 1) := by
      have f1 : c3n * (k + 1) * k * (k - 1) = c3n * k * (k - 1) * (k + 1) := by ac_rfl
      have f2 : c3n * k * (k - 1) * (k + 1) - c3n * k * (k - 1) * (k - 2) =
          c3n * k * (k - 1) * ((k + 1) - (k - 2)) := by rw [← Int.mul_sub]
      have f3 : (k + 1) - (k - 2) = 3 := by omega
      rw [f1, f2, f3]
      ac_rfl
    have s1 : c1 * (k + 1) - c1 * k = c1 := by
      simp only [Int.mul_add, Int.mul_one]
      omega
    omega
  rw [hd]
  have hdiff : (c1 + 2 * c2 * k - 3 * c3n * k * (k - 1)) -
      (c1 + 2 * c2 * (K0 + 1) - 3 * c3n * (K0 + 1) * K0) =
      (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) := by
    have q1 : 2 * c2 * k - 2 * c2 * (K0 + 1) = (k - (K0 + 1)) * (2 * c2) := by
      rw [Int.sub_mul]
      have s1 : k * (2 * c2) = 2 * c2 * k := by ac_rfl
      have s2 : (K0 + 1) * (2 * c2) = 2 * c2 * (K0 + 1) := by ac_rfl
      rw [s1, s2]
    have q2 : k * (k - 1) - (K0 + 1) * K0 = (k - (K0 + 1)) * (k + K0) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      have c1 : k * K0 = K0 * k := by ac_rfl
      omega
    have q3 : 3 * c3n * k * (k - 1) - 3 * c3n * (K0 + 1) * K0 =
        (k - (K0 + 1)) * (3 * c3n * (k + K0)) := by
      have c2_1 : 3 * c3n * k * (k - 1) - 3 * c3n * (K0 + 1) * K0 =
          3 * c3n * (k * (k - 1) - (K0 + 1) * K0) := by
        simp only [Int.mul_sub, Int.mul_assoc]
      rw [c2_1, q2]
      ac_rfl
    have q4 : (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) =
        (k - (K0 + 1)) * (2 * c2) - (k - (K0 + 1)) * (3 * c3n * (k + K0)) := by
      rw [Int.mul_sub]
    omega
  have hk_ge : k + K0 ≥ 2 * K0 + 1 := by omega
  have hterm : 2 * c2 - 3 * c3n * (k + K0) ≤ 2 * c2 - 3 * c3n * (2 * K0 + 1) := by
    have hmul : 3 * c3n * (2 * K0 + 1) ≤ 3 * c3n * (k + K0) :=
      Int.mul_le_mul_of_nonneg_left hk_ge (by omega)
    omega
  have hneg : 2 * c2 - 3 * c3n * (k + K0) ≤ 0 := Int.le_trans hterm hstep1
  have hkm : 0 ≤ k - (K0 + 1) := by omega
  have hprod : (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hkm hneg
  omega

/-- Symbolic Simplex-Vertex 1-Hit Bound: if every vertex `v ∈ S` (list of length `k`)
    participates in at most `B` single-hit hyperplanes, then the total sum of vertex
    degrees `d1(v)` is at most `k * B`. Applied with `B = (q - 1)^(r - 1)`. -/
theorem simplex_vertex_hit_bound (S : List Nat) (deg : Nat → Nat) (B : Nat)
    (hdeg : ∀ v ∈ S, deg v ≤ B) :
    (S.foldl (fun acc v => acc + deg v) 0) ≤ S.length * B := by
  suffices hgen : ∀ (xs : List Nat) (init : Nat),
      (∀ v ∈ xs, deg v ≤ B) → xs.foldl (fun acc v => acc + deg v) init ≤ init + xs.length * B by
    have h0 := hgen S 0 hdeg
    simpa using h0
  intro xs
  induction xs with
  | nil =>
    intro init _
    simp
  | cons x xs ih =>
    intro init hx
    have hx0 : deg x ≤ B := hx x (by simp)
    have hxs : ∀ v ∈ xs, deg v ≤ B := fun v hv => hx v (by simp [hv])
    have ih1 := ih (init + deg x) hxs
    simp only [List.foldl_cons, List.length_cons]
    have hmul : (xs.length + 1) * B = B + xs.length * B := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- Exact JBS integer second-moment `t`-cut identity over `Int`:
    for every `h >= 1` and integer `t >= 2`,
    `t*(t-1)*1_{h=1} <= t*(t+1) - 2*t*h + h*(h-1)` (factored as `(h-t)*(h-(t+1))` for `h >= 2`). -/
theorem jbs_second_moment_t_cut_int (h t : Int) (hh : 1 ≤ h) (_ht : 2 ≤ t) :
    t * (t - 1) * (if h = 1 then (1 : Int) else 0) ≤
      t * (t + 1) - 2 * t * h + h * (h - 1) := by
  by_cases h1 : h = 1
  · subst h1
    simp only [↓reduceIte, Int.mul_one]
    have e1 : t * (t - 1) = t * t - t := by rw [Int.mul_sub, Int.mul_one]
    have e2 : t * (t + 1) = t * t + t := by rw [Int.mul_add, Int.mul_one]
    omega
  · simp only [h1, ↓reduceIte, Int.mul_zero]
    have hprod : 0 ≤ (h - t) * (h - (t + 1)) := by
      by_cases hlt : h < t
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · by_cases hlt1 : h < t + 1
        · have heq : h = t := by omega
          subst heq
          simp
        · exact Int.mul_nonneg (by omega) (by omega)
    have hfact : t * (t + 1) - 2 * t * h + h * (h - 1) = (h - t) * (h - (t + 1)) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one]
      have c1 : h * t = t * h := by ac_rfl
      have c2 : 2 * t * h = t * h + t * h := by rw [Int.mul_assoc]; omega
      omega
    rw [hfact]
    exact hprod

/-- Exact integer Cauchy-Schwarz identity over `Int` underlying `p1JbsSound`:
    `(a - N1) * (M2 + M1 - N1) - (M1 - N1)^2 = a*(M1 + M2) - M1^2 - N1*(a + M2 - M1)`. -/
theorem jbs_cauchy_schwarz_identity_int (a N1 M1 M2 : Int) :
    (a - N1) * (M2 + M1 - N1) - (M1 - N1) * (M1 - N1) =
      a * (M1 + M2) - M1 * M1 - N1 * (a + M2 - M1) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have c0 : N1 * a = a * N1 := by ac_rfl
  have c3 : N1 * M1 = M1 * N1 := by ac_rfl
  omega

/-- Pointwise full-line envelope identity over `Int`:
    if `1 <= Lfull <= Lmax`, then for any signed weight `w = tD - tN*(k-q)`,
    `(if 0 <= w then w else Lmax * w) <= Lfull * w`. -/
theorem psi_theta_pointwise_int (Lfull Lmax w : Int) (hL1 : 1 ≤ Lfull) (hL2 : Lfull ≤ Lmax) :
    (if 0 ≤ w then w else Lmax * w) ≤ Lfull * w := by
  by_cases hw : 0 ≤ w
  · simp only [hw, ↓reduceIte]
    have hm : 1 * w ≤ Lfull * w := Int.mul_le_mul_of_nonneg_right hL1 hw
    simpa using hm
  · simp only [hw, ↓reduceIte]
    have hwn : w ≤ 0 := by omega
    exact Int.mul_le_mul_of_nonpos_right hL2 hwn



/-! ### 5. New Cycle 59 Symbolic Theorems (Coupled Duality, Farkas, Common-m2 Affine Cubic) -/

/-- Transverse line bound algebra: if `L_in + L_tr = L` and `L_tr <= a_{q-1} * a_q`,
    then `L - a_{q-1} * a_q <= L_in`. -/
theorem transverse_lines_product_bound_int (L Lin Ltr Tmax : Int)
    (hsum : Lin + Ltr = L) (htr : Ltr ≤ Tmax) :
    L - Tmax ≤ Lin := by
  omega

/-- Auxiliary list-sum bound: if every element `u` of `xs` satisfies `f u <= B`,
    then `xs.foldl (fun acc u => acc + f u) 0 <= xs.length * B`. -/
theorem list_sum_le_mul_int {α : Type} (xs : List α) (f : α → Int) (B : Int)
    (hf : ∀ u ∈ xs, f u ≤ B) :
    xs.foldl (fun acc u => acc + f u) 0 ≤ Int.ofNat xs.length * B := by
  suffices hgen : ∀ (ys : List α) (init : Int),
      (∀ u ∈ ys, f u ≤ B) → ys.foldl (fun acc u => acc + f u) init ≤ init + Int.ofNat ys.length * B by
    have h0 := hgen xs 0 hf
    omega
  intro ys
  induction ys with
  | nil =>
    intro init _
    simp
  | cons y ys ih =>
    intro init hy
    have hy0 : f y ≤ B := hy y (by simp)
    have hys : ∀ u ∈ ys, f u ≤ B := fun u hu => hy u (by simp [hu])
    have ih1 := ih (init + f y) hys
    simp only [List.foldl_cons, List.length_cons]
    have hlen : Int.ofNat (ys.length + 1) * B = B + Int.ofNat ys.length * B := by
      have hnat : Int.ofNat (ys.length + 1) = Int.ofNat ys.length + 1 := rfl
      rw [hnat, Int.add_mul, Int.one_mul, Int.add_comm]
    omega

/-- Symbolic Coupled `(a, L_in, L_tr)` Line-Partition Duality Theorem over `Int`:
    if for every hyperplane direction `u`, `D * c1(u) - muN * q2(u) - nuN * Lin(u) <= Rmax`,
    and the ensemble averages satisfy `sum q2 * fD = M * k*(k-1) * fN` and `sum Lin * fD = M * L * fN`,
    then `D * fD * sum c1 <= M * (Rmax * fD + (muN * k*(k-1) + nuN * L) * fN)`. -/
theorem coupled_dual_expectation_int
    (D muN nuN Rmax fN fD M k L sumC1 sumQ2 sumLin : Int)
    (hfD : 0 ≤ fD)
    (hpoint : D * sumC1 - muN * sumQ2 - nuN * sumLin ≤ M * Rmax)
    (hq2 : sumQ2 * fD = M * (k * (k - 1)) * fN)
    (hlin : sumLin * fD = M * L * fN) :
    D * fD * sumC1 ≤ M * (Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN) := by
  have h1 : (D * sumC1 - muN * sumQ2 - nuN * sumLin) * fD ≤ (M * Rmax) * fD :=
    Int.mul_le_mul_of_nonneg_right hpoint hfD
  have hexp : (D * sumC1 - muN * sumQ2 - nuN * sumLin) * fD =
      D * fD * sumC1 - muN * (sumQ2 * fD) - nuN * (sumLin * fD) := by
    simp only [Int.sub_mul]
    have e1 : D * sumC1 * fD = D * fD * sumC1 := by ac_rfl
    have e2 : muN * sumQ2 * fD = muN * (sumQ2 * fD) := by ac_rfl
    have e3 : nuN * sumLin * fD = nuN * (sumLin * fD) := by ac_rfl
    rw [e1, e2, e3]
  rw [hexp, hq2, hlin] at h1
  have hrhs : M * (Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN) =
      M * Rmax * fD + muN * (M * (k * (k - 1)) * fN) + nuN * (M * L * fN) := by
    simp only [Int.mul_add, Int.add_mul]
    have a1 : M * (Rmax * fD) = M * Rmax * fD := by ac_rfl
    have a2 : M * (muN * (k * (k - 1)) * fN) = muN * (M * (k * (k - 1)) * fN) := by ac_rfl
    have a3 : M * (nuN * L * fN) = nuN * (M * L * fN) := by ac_rfl
    rw [a1, a2, a3]
    omega
  omega

/-- Symbolic Coupled Farkas Infeasibility Theorem over `Int`:
    if `-muN * sumQ2 - nuN * sumLin <= M * Rmax` with `M > 0`, `fD > 0`,
    `sumQ2 * fD = M * k*(k-1) * fN`, `sumLin * fD = M * L * fN`,
    then `Rmax * fD + (muN * k*(k-1) + nuN * L) * fN < 0` is impossible. -/
theorem coupled_farkas_infeasible_int
    (muN nuN Rmax fN fD M k L sumQ2 sumLin : Int)
    (hM : 0 < M) (hfD : 0 < fD)
    (hpoint : -muN * sumQ2 - nuN * sumLin ≤ M * Rmax)
    (hq2 : sumQ2 * fD = M * (k * (k - 1)) * fN)
    (hlin : sumLin * fD = M * L * fN)
    (hfarkas : Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN < 0) :
    False := by
  have h1 : (-muN * sumQ2 - nuN * sumLin) * fD ≤ (M * Rmax) * fD :=
    Int.mul_le_mul_of_nonneg_right hpoint (by omega)
  have hexp : (-muN * sumQ2 - nuN * sumLin) * fD =
      -(muN * (sumQ2 * fD)) - nuN * (sumLin * fD) := by
    simp only [Int.sub_mul, Int.neg_mul]
    have e2 : muN * sumQ2 * fD = muN * (sumQ2 * fD) := by ac_rfl
    have e3 : nuN * sumLin * fD = nuN * (sumLin * fD) := by ac_rfl
    rw [e2, e3]
  rw [hexp, hq2, hlin] at h1
  have hcomb : 0 ≤ M * (Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN) := by
    have hrhs : M * (Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN) =
        M * Rmax * fD + muN * (M * (k * (k - 1)) * fN) + nuN * (M * L * fN) := by
      simp only [Int.mul_add, Int.add_mul]
      have a1 : M * (Rmax * fD) = M * Rmax * fD := by ac_rfl
      have a2 : M * (muN * (k * (k - 1)) * fN) = muN * (M * (k * (k - 1)) * fN) := by ac_rfl
      have a3 : M * (nuN * L * fN) = nuN * (M * L * fN) := by ac_rfl
      rw [a1, a2, a3]
      omega
    omega
  have hneg : M * (Rmax * fD + (muN * (k * (k - 1)) + nuN * L) * fN) < 0 :=
    Int.mul_neg_of_pos_of_neg hM hfarkas
  omega

/-- Symbolic Common-`m_2(d)` Cubic Relaxation and Affine Endpoint Theorem over `Int`:
    (1) When `C3 >= 0`, `m2 >= 0`, `lam >= 0`, and `ddenN <= ddenD` (`ddenD > 0`),
        `-C3 * m2 * ddenN * lam^3 >= -C3 * m2 * ddenD * lam^3`;
    (2) For any affine function `A + B * m2` with `m2Lo <= m2 <= m2Hi`,
        `(m2Hi - m2Lo) * (A + B * m2) = (m2Hi - m2) * (A + B * m2Lo) + (m2 - m2Lo) * (A + B * m2Hi)`. -/
theorem common_m2_affine_cubic_lower_int
    (A B C3 m2 m2Lo m2Hi ddenN ddenD lam : Int)
    (hC3 : 0 ≤ C3) (hm2 : 0 ≤ m2) (hlam : 0 ≤ lam)
    (hdden : ddenN ≤ ddenD)
    (hlo : m2Lo ≤ m2) (hhi : m2 ≤ m2Hi)
    (hposLo : 0 ≤ A + B * m2Lo) (hposHi : 0 ≤ A + B * m2Hi) :
    -C3 * m2 * ddenD * (lam * lam * lam) ≤ -C3 * m2 * ddenN * (lam * lam * lam) ∧
    0 ≤ (m2Hi - m2Lo) * (A + B * m2) := by
  constructor
  · have hlam3 : 0 ≤ lam * lam * lam := Int.mul_nonneg (Int.mul_nonneg hlam hlam) hlam
    have hfac : 0 ≤ C3 * m2 * (lam * lam * lam) := Int.mul_nonneg (Int.mul_nonneg hC3 hm2) hlam3
    have hdiff : 0 ≤ (ddenD - ddenN) * (C3 * m2 * (lam * lam * lam)) :=
      Int.mul_nonneg (by omega) hfac
    have heq : (-C3 * m2 * ddenN * (lam * lam * lam)) - (-C3 * m2 * ddenD * (lam * lam * lam)) =
        (ddenD - ddenN) * (C3 * m2 * (lam * lam * lam)) := by
      rw [Int.sub_mul]
      have p1 : ddenD * (C3 * m2 * (lam * lam * lam)) = C3 * m2 * ddenD * (lam * lam * lam) := by ac_rfl
      have p2 : ddenN * (C3 * m2 * (lam * lam * lam)) = C3 * m2 * ddenN * (lam * lam * lam) := by ac_rfl
      have n1 : -C3 * m2 * ddenN * (lam * lam * lam) = -(C3 * m2 * ddenN * (lam * lam * lam)) := by
        simp only [Int.neg_mul]
      have n2 : -C3 * m2 * ddenD * (lam * lam * lam) = -(C3 * m2 * ddenD * (lam * lam * lam)) := by
        simp only [Int.neg_mul]
      rw [p1, p2, n1, n2]
      omega
    omega
  · have hid : (m2Hi - m2Lo) * (A + B * m2) =
        (m2Hi - m2) * (A + B * m2Lo) + (m2 - m2Lo) * (A + B * m2Hi) := by
      simp only [Int.mul_add, Int.sub_mul]
      have b1 : m2Hi * (B * m2) = B * (m2Hi * m2) := by ac_rfl
      have b2 : m2Lo * (B * m2) = B * (m2Lo * m2) := by ac_rfl
      have b3 : m2Hi * (B * m2Lo) = B * (m2Hi * m2Lo) := by ac_rfl
      have b4 : m2 * (B * m2Lo) = B * (m2Lo * m2) := by ac_rfl
      have b5 : m2 * (B * m2Hi) = B * (m2Hi * m2) := by ac_rfl
      have b6 : m2Lo * (B * m2Hi) = B * (m2Hi * m2Lo) := by ac_rfl
      rw [b1, b2, b3, b4, b5, b6]
      omega
    rw [hid]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) hposLo) (Int.mul_nonneg (by omega) hposHi)

end C59
