import Lean.Data.Json

/-!
# Binary64 helpers for case files

Trusted driver code outside the proofs. This module converts exact decimals to binary64 with round to nearest, ties to
even, and prints binary64 words. It depends only on Lean core.
-/
namespace CaseFile

/-- The unsigned 64-bit word of a binary64 value, as a decimal string. -/
def word (x : Float) : String := toString x.toBits.toNat

/-- `floor (num * 2^-k / den)` and the remainder, for `num, den > 0`. -/
private def scaledQuotient (num den : Nat) (k : Int) : Nat × Nat × Nat :=
  let (n, d) := if k ≥ 0 then (num, den * 2 ^ k.toNat) else (num * 2 ^ (-k).toNat, den)
  (n / d, n % d, d)

/-- The binary64 value nearest to `num / den` (ties to even), for `num ≥ 0` and `den > 0`. Overflow gives `+inf` and
values below half the smallest subnormal give `+0`. -/
def ofRatio (num den : Nat) : Float :=
  if num = 0 ∨ den = 0 then 0 else
  -- With `2^a ≤ num < 2^(a+1)` and `2^b ≤ den < 2^(b+1)`, the quotient for `k = a - b - 52` lies in `[2^51, 2^53)`.
  let k0 : Int := max ((num.log2 : Int) - den.log2 - 52) (-1074)
  let (q0, r0, d0) := scaledQuotient num den k0
  let (k, q, r, d) :=
    if q0 < 2 ^ 52 ∧ k0 > -1074 then
      let (q1, r1, d1) := scaledQuotient num den (k0 - 1)
      (k0 - 1, q1, r1, d1)
    else (k0, q0, r0, d0)
  let up := 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1)
  let q := if up then q + 1 else q
  let (k, q) := if q = 2 ^ 53 then (k + 1, 2 ^ 52) else (k, q)
  if k + 1075 ≥ 2047 then Float.ofBits 0x7FF0000000000000
  else if q < 2 ^ 52 then Float.ofBits (UInt64.ofNat q)
  else Float.ofBits (UInt64.ofNat (((k + 1075).toNat <<< 52) + (q - 2 ^ 52)))

/-- The binary64 value nearest to `m * 10^e` (ties to even). -/
def ofDecimal (m : Nat) (e : Int) : Float :=
  if m = 0 then 0 else
  let magnitude : Int := (toString m).length + e
  -- `m * 10^e < 10^magnitude`; values at or above `10^310` overflow and values below `10^-330` round to zero.
  if magnitude > 310 then Float.ofBits 0x7FF0000000000000
  else if magnitude < -330 then 0
  else if e ≥ 0 then ofRatio (m * 10 ^ e.toNat) 1
  else ofRatio m (10 ^ (-e).toNat)

/-- The binary64 value nearest to a JSON number (ties to even). -/
def ofJsonNumber (n : Lean.JsonNumber) : Float :=
  let x := ofDecimal n.mantissa.natAbs (-(n.exponent : Int))
  if n.mantissa < 0 then -x else x

/-- The exact integer value of a JSON number, if it has one. -/
def jsonNumberInt? (n : Lean.JsonNumber) : Option Int :=
  if n.mantissa == 0 then some 0 else
  -- A nonzero multiple of `10^e` has more than `e` digits; this also avoids computing a huge power.
  if n.exponent ≥ (toString n.mantissa.natAbs).length then none else
  let d := (10 : Int) ^ n.exponent
  if n.mantissa % d = 0 then some (n.mantissa / d) else none

private def digitValue (ds : List Char) : Nat := ds.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0

/-- Parse an unsigned command-line number `d`, `d.`, `d.f` or `.f`, optionally followed by `e` or `E`, an optional
sign and exponent digits. The value is correctly rounded (round to nearest, ties to even). -/
def parseUnsigned? (s : String) : Option Float := do
  let cs := s.toList
  let (mant, ex) := match cs.findIdx? (fun c => c == 'e' || c == 'E') with
    | some i => (cs.take i, some (cs.drop (i + 1)))
    | none => (cs, none)
  let (ip, fp) ← match mant.findIdx? (· == '.') with
    | some i => some (mant.take i, mant.drop (i + 1))
    | none => some (mant, [])
  guard (!(ip.isEmpty && fp.isEmpty) && ip.all Char.isDigit && fp.all Char.isDigit)
  let e : Int ← match ex with
    | none => some 0
    | some ('-' :: ds) => if !ds.isEmpty && ds.all Char.isDigit then some (-(digitValue ds : Int)) else none
    | some ('+' :: ds) | some ds => if !ds.isEmpty && ds.all Char.isDigit then some (digitValue ds) else none
  -- Exponents beyond these bounds only move the value further into overflow or underflow.
  return ofDecimal (digitValue (ip ++ fp)) (max (min e 100000) (-100000) - fp.length)

end CaseFile
