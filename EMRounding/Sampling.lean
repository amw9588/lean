/-
Standard normal samples for the simulation.

No computer draws `N(0,1)` exactly. We draw in Lean's native `Float` (IEEE binary64) by
Box–Muller from a seeded generator, and read each sample as the exact rational it is. Those
rationals play the role of the ideal Gaussian `Zₙ` of the theorem: their distance from a true
Gaussian (about 1e-16 relative) is far below a binary16 ulp (about 1e-3). Rounding them into the
working format is part of the local error `eₙ`.
-/
namespace EMRounding.Sampling

/-- The exact rational value of a finite binary64 `Float` (NaN and infinities give 0). -/
def floatToRat (x : Float) : Rat :=
  let bits := x.toBits.toNat
  let sign : Rat := if bits >>> 63 == 1 then -1 else 1
  let e : Nat := (bits >>> 52) % 2048
  let m : Nat := bits % 2 ^ 52
  if e == 2047 then 0
  else if e == 0 then sign * (m : Rat) / (2 : Rat) ^ 1074
  else
    let mant : Rat := ((m + 2 ^ 52 : Nat) : Rat)
    if e ≥ 1075 then sign * mant * (2 : Rat) ^ (e - 1075)
    else sign * mant / (2 : Rat) ^ (1075 - e)

/-- A rational as a `Float`, for printing statistics. -/
def ratToFloat (q : Rat) : Float :=
  Float.ofInt q.num / Float.ofNat q.den

/-- A uniform draw in `(0, 1]` with 53 random bits. -/
def uniform (g : StdGen) : Float × StdGen :=
  let (k, g) := randNat g 1 (2 ^ 53)
  (Float.ofNat k / Float.ofNat (2 ^ 53), g)

/-- Two independent standard normals by Box–Muller. -/
def boxMuller (g : StdGen) : (Float × Float) × StdGen :=
  let (u1, g) := uniform g
  let (u2, g) := uniform g
  let r := Float.sqrt (-2 * Float.log u1)
  let θ := 2 * 3.141592653589793 * u2
  ((r * Float.cos θ, r * Float.sin θ), g)

/-- `n` standard normals, as exact rationals, and the advanced generator. -/
def gaussians (n : Nat) (g : StdGen) : Array Rat × StdGen := Id.run do
  let mut out : Array Rat := Array.mkEmpty n
  let mut g := g
  while out.size < n do
    let ((a, b), g') := boxMuller g
    g := g'
    out := out.push (floatToRat a)
    if out.size < n then out := out.push (floatToRat b)
  return (out, g)

end EMRounding.Sampling
