/- this file contains the floating-point implementation of the actual computed EM algorithm.
  1.
Euler–Maruyama run in a FloatLib floating-point format, and what FloatLib's rounding theorems
say about one step.

The scheme takes the noise `Z₁, …, Z_N` as data, already in the working format. Where the
Gaussian numbers come from is `EMRounding.Sampling`; the exact-in-law theorem is about ideal
Gaussian `Z`, and converting them to the working format is one more rounding inside `eₙ`.
-/
import FloatLib.Floats.Formats.BinaryInterchange.Configured
import EMRounding.Basic

namespace EMRounding

open FloatLib.Floats

section Generic

variable {F : Type} [Add F] [Mul F]

/-- one computed EM step (flops) -/
def emStep (μ σ Δt sqrtΔt : F) (x z : F) : F :=
  let dW := sqrtΔt * z
  x + (μ * Δt + σ * dW)

/-- computed `tildeX0,...,tildeXN` for noise `tildeZ1,...tildeZN` -/
def emPath (x0 μ σ Δt sqrtΔt : F) (zs : List F) : List F :=
  zs.scanl (emStep μ σ Δt sqrtΔt) x0

/-- endpoint `tildeXN` -/
def emFinal (x0 μ σ Δt sqrtΔt : F) (zs : List F) : F :=
  zs.foldl (emStep μ σ Δt sqrtΔt) x0

end Generic

/-! ## Binary16 -/

namespace Half

open ExecFloat.Binary Formats.BinaryInterchange

noncomputable abbrev R (x : Binary16) : ℝ := ExecFloat.Binary.toReal x

abbrev fmt : FloatFormat :=
  ExecFloat.Binary.descriptor 5 10 .ieee (FloatFormat.Encoding.ieee.defaultBias 5)
    (by decide) (by decide) (by decide) (by decide)

/-- assuming no overflow, `tildeXn` can only accumulate rounding error from the last addition operation: `tildeXn = round(tildeX(n-1) + incr)` -/
theorem step_eq_roundAt (μ σ Δt sqrtΔt x z : Binary16)
    (hfin : isFinite (emStep μ σ Δt sqrtΔt x z) = true) :
    R (emStep μ σ Δt sqrtΔt x z) =
      Model.roundAt fmt (R x + R (μ * Δt + σ * (sqrtΔt * z))) :=
  toReal_add_eq_roundAt hfin

/-- error in last addition operation is bounded by 1/2 ulp(sum), so the contribution to local error from rounding `tildeXn` is bounded by `1/2 ulp(tildeX(n-1) + incr)`-/
theorem step_add_err_le (μ σ Δt sqrtΔt x z : Binary16)
    (hfin : isFinite (emStep μ σ Δt sqrtΔt x z) = true) :
    |R (emStep μ σ Δt sqrtΔt x z) - (R x + R (μ * Δt + σ * (sqrtΔt * z)))| ≤
      Model.halfUlpAt fmt (R x + R (μ * Δt + σ * (sqrtΔt * z))) :=
  abs_toReal_add_sub_le hfin

/--
The corollary for the binary16 path: with `Zr` the real noise the exact scheme uses, the real
values of the computed iterates are exact EM plus the sum of local errors. Each `eⱼ` then splits
into the final addition's rounding (bounded above) and the error of the computed increment.
-/
theorem path_eq_emExact_add_sum (x0 μ σ Δt sqrtΔt : Binary16) (zs : List Binary16)
    (x0' μ' σ' Δt' : ℝ) (Zr : ℕ → ℝ) (h0 : R x0 = x0') (n : ℕ) :
    let X : ℕ → ℝ := fun k => R ((emPath x0 μ σ Δt sqrtΔt zs).getD k x0)
    X n = emExact x0' μ' σ' Δt' Zr n + ∑ j ∈ Finset.Icc 1 n, localErr μ' σ' Δt' Zr X j := by
  intro X
  refine eq_emExact_add_sum_localErr x0' μ' σ' Δt' Zr X ?_ n
  simp only [X, emPath]
  cases zs <;> simpa using h0

end Half

end EMRounding
