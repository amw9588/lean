# Euler–Maruyama in floating point, in Lean

Lean 4.36.0, Mathlib v4.36.0, FloatLib (pinned in `lakefile.lean`).

## Files

- `EMRounding/Basic.lean`: exact-arithmetic EM over ℝ (`emExact`), the map `phi` (Φ), and two
  theorems, both proved with no `sorry`:
  - `emExact_eq_phi`: `X̂ₙ = x₀ + μ tₙ + σ Σ_{j=1}^n √Δt Zⱼ`.
  - `eq_emExact_add_sum_localErr`: for any sequence `X̃` with `X̃₀ = x₀`, we have
    `X̃ₙ = X̂ₙ + Σ_{j=1}^n eⱼ`, where `eⱼ = X̃ⱼ - (X̃ⱼ₋₁ + μΔt + σ√Δt Zⱼ)`. This is the pathwise
    half of the corollary.
- `EMRounding/Law.lean`: **Theorem 1.1**, `em_exact_in_law`. If `B` is a Brownian motion on
  `(Ω, P)` (Mathlib's `IsPreBrownianReal`) and `Z₁, …, Z_N` are independent `N(0,1)` on `(Ω', Q)`,
  then the push-forward of `Q` under `ω ↦ (X̂₁, …, X̂_N)` equals the push-forward of `P` under
  `ω ↦ (X(t₁), …, X(t_N))`, where `X(t) = x₀ + μt + σB(t)`. It is proved with no `sorry` and uses
  only the standard axioms.
- `EMRounding/Computed.lean`: EM in any FloatLib format, with the update bracketed
  `X + (μΔt + σΔW)` as in Algorithm 1 (`emStep`, `emPath`, `emFinal`). For binary16 it also proves:
  - `step_eq_roundAt`: the last addition of a step is one nearest-even rounding.
  - `step_add_err_le`: that addition is within half an ulp of the exact sum.
  - `path_eq_emExact_add_sum`: the corollary applied to the binary16 path.
- `EMRounding/Sampling.lean`: Box–Muller normals in native `Float` (binary64), each read as its
  exact rational.
- `Main.lean`: a Monte Carlo run of the write-up's §6 setup. It compares the computed `X̃_N` with
  exact `X̂_N` computed in ℚ, so it prints the exact `Σ eₙ`.

## Running

```bash
lake update && lake exe cache get    # Mathlib cache; first time only
lake build EMRounding                # builds the needed part of FloatLib (a few minutes)
lake env lean --run Main.lean 300    # 300 paths, about a minute
```

`lake exe emdemo 300` also works, but compiling FloatLib to native code first takes much longer.

Output with 300 paths, seed 5615:

```
binary16: mean 0.000047, sd 0.009032
binary32: mean 0.000000, sd 0.000001
Predicted (write-up §6): mean 0, sd 0.0090.
```
