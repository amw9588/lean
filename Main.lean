/-
Monte Carlo check of the write-up's §2.3 numbers, run entirely in Lean with FloatLib arithmetic.

`lake exe emdemo [paths] [seed]`. For each path it draws `Z₁, …, Z_N`, runs EM in binary16
and binary32, and compares `X̃_N` with exact EM `X̂_N` computed in ℚ, so the
printed differences are exactly `Σ eₙ`.
-/
import EMRounding.Computed
import EMRounding.Sampling

open FloatLib.Floats EMRounding EMRounding.Sampling

/-! Parameters of §2.3: all dyadic, so exact in every format. -/
def x0Q : Rat := 3 / 2
def μQ : Rat := 1 / 8
def σQ : Rat := 1 / 8
def ΔtQ : Rat := 1 / 1024
def sqrtΔtQ : Rat := 1 / 32
def nSteps : Nat := 1024

/-- Exact EM endpoint in ℚ: `x₀ + μT + σ √Δt Σ Zⱼ`. -/
def exactFinal (zs : Array Rat) : Rat :=
  x0Q + μQ * (nSteps * ΔtQ) + σQ * sqrtΔtQ * zs.foldl (· + ·) 0

/-- Mean and standard deviation. -/
def meanSd (xs : Array Float) : Float × Float :=
  let n := xs.size.toFloat
  let m := xs.foldl (· + ·) 0 / n
  let v := xs.foldl (fun acc x => acc + (x - m) * (x - m)) 0 / (n - 1)
  (m, v.sqrt)

def errHalf (zs : Array Rat) : Float :=
  let c (q : Rat) : Binary16 := ExecFloat.Binary.ofRat q
  let sq : Binary16 := ExecFloat.sqrt (c ΔtQ)
  let xN := emFinal (c x0Q) (c μQ) (c σQ) (c ΔtQ) sq (zs.toList.map c)
  ratToFloat ((ExecFloat.Binary.toRat? xN).getD 0 - exactFinal zs)

def errSingle (zs : Array Rat) : Float :=
  let c (q : Rat) : Binary32 := ExecFloat.Binary.ofRat q
  let sq : Binary32 := ExecFloat.sqrt (c ΔtQ)
  let xN := emFinal (c x0Q) (c μQ) (c σQ) (c ΔtQ) sq (zs.toList.map c)
  ratToFloat ((ExecFloat.Binary.toRat? xN).getD 0 - exactFinal zs)

def report (name : String) (xs : Array Float) : IO Unit := do
  let (m, s) := meanSd xs
  IO.println s!"{name}: mean {m}, sd {s}"

def main (args : List String) : IO Unit := do
  let paths := (args.head? >>= String.toNat?).getD 200
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 5615
  IO.println s!"x0 = 1.5, mu = sigma = 2^-3, dt = 2^-10, N = {nSteps}, paths = {paths}, seed = {seed}"
  let mut g := mkStdGen seed
  let mut h16 : Array Float := #[]
  let mut s32 : Array Float := #[]
  for _ in [0:paths] do
    let (zs, g') := gaussians nSteps g
    g := g'
    h16 := h16.push (errHalf zs)
    s32 := s32.push (errSingle zs)
  IO.println "X~_N - X^_N = sum of e_n:"
  report "binary16" h16
  report "binary32" s32
  IO.println "Predicted (write-up §2.3): mean 0, sd 0.0090."
