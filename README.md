# Euler–Maruyama in floating point, in Lean

Lean formalization for the write-up *Euler–Maruyama for arithmetic Brownian motion in
floating point*. It covers `dX = μ dt + σ dW` run in binary16, and the effect of dithering.

Lean 4.36.0, Mathlib v4.36.0, FloatLib (pinned in `lakefile.lean` and `lake-manifest.json`).
Every theorem below is proved with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Files

- `EMRounding/Basic.lean`: exact-arithmetic EM over ℝ (`emExact`), the map `phi` (Φ), and the
  local error `localErr`.
  - `emExact_eq_phi`: `X̂ₙ = x₀ + μ tₙ + σ Σ_{j=1}^n √Δt Zⱼ`.
  - `eq_emExact_add_sum_localErr` (**Theorem 2.2**, pathwise): for any sequence `X̃` with
    `X̃₀ = x₀`, `X̃ₙ = X̂ₙ + Σ_{j=1}^n eⱼ`, where `eⱼ = X̃ⱼ - (X̃ⱼ₋₁ + μΔt + σ√Δt Zⱼ)`.
- `EMRounding/Law.lean`: **Theorem 2.1**, `em_exact_in_law`. Let `B` be a Brownian motion on
  `(Ω, P)` (Mathlib's `IsPreBrownianReal`), and let `Z₁, …, Z_N` be independent `N(0,1)` on
  `(Ω', Q)`. Then `(X̂₁, …, X̂_N)` and `(X(t₁), …, X(t_N))` have the same law, where
  `X(t) = x₀ + μt + σB(t)`.
- `EMRounding/Computed.lean`: EM in any FloatLib format, with the update bracketed
  `X + (μΔt + σΔW)` as in Algorithm 1 (`emStep`, `emPath`, `emFinal`). For binary16:
  - `step_eq_roundAt`: the last addition of a step is one nearest-even rounding.
  - `step_add_err_le`: that addition is within half an ulp of the exact sum.
  - `path_eq_emExact_add_sum`: Theorem 2.2 applied to the binary16 path.
- `EMRounding/Dither.lean`: the dither bounds of **§2.3**. Rounding to nearest on the grid `Dℤ`
  is `roundGrid D y = D · round (y / D)`, and the error is the sawtooth
  `ditherErr D y = roundGrid D y - y`.
  - `mean_ditherErr_uniform`, `meanSq_ditherErr_uniform` (exact dither): suppose the noise `U`
    is uniform on `[a, a + kD]`, a whole number `k ≥ 1` of cells. Then for every offset `c`,
    `E[e] = 0` and `E[e²] = D²/12` exactly.
  - `abs_mean_ditherErr_gaussian`, `abs_meanSq_ditherErr_gaussian_sub` (Gaussian dither):
    suppose `G ~ N(0, s²)` and let `q = exp(-2π² s² / D²)`. Then `|E e| ≤ (D/π) q/(1-q)` and
    `|E e² - D²/12| ≤ (D²/π²) q/(1-q)`. The proof is the one in the write-up. Poisson summation
    for the Gaussian (`Complex.tsum_exp_neg_quadratic`) gives
    `E f(c+G) = Σ_m e^{-2π² v m²} e^{2πimc} f̂(m)` for periodic `f`
    (`integral_periodic_gaussian`), and the sawtooth has `|f̂(m)| = 1/(2π|m|)`.
  - `em_step_dither`: both bounds for one step `x + μΔt + σ√Δt Z`, where `Z ~ N(0,1)` and
    `q = exp(-2π² σ²Δt / D²)`.
- `EMRounding/Sampling.lean`: Box–Muller normals in native `Float` (binary64), each read as its
  exact rational.
- `Main.lean`: a Monte Carlo run of the write-up's §2.3 setup (`x₀ = 1.5`, `μ = σ = 2⁻³`,
  `Δt = 2⁻¹⁰`, `N = 1024`). It compares the computed `X̃_N` with the exact `X̂_N`, computed in ℚ,
  so it prints the exact `E_N = Σ eₙ`.

## Not formalized

These are proved on paper or checked by simulation only:

- the per-operation bounds of §2.1, apart from the final-addition term above;
- `E[e_{Z_n}] = 0`, and the case `e₀ ≠ 0`;
- the expectation step of Theorem 2.3;
- the bias `E[E_N] = -μT` of §2.2 (the undithered bracketing was run in Julia only).

For the dither bounds, three modelling steps are not formalized:

- the grid is the uniform grid of one binade, not the full binary16 grid;
- the increment `μΔt + σ√Δt Zₙ` is taken exact;
- the passage from "for every fixed `X̃ₙ₋₁ = x`" to `E[· | X̃ₙ₋₁]` is not proved. That step
  uses the independence of `Zₙ` and `X̃ₙ₋₁`.

## Building and running

```bash
lake exe cache get                   # Mathlib cache; first time only
lake build EMRounding                # also builds the needed part of FloatLib (a few minutes)
lake env lean --run Main.lean 300    # 300 paths, about a minute
```

Don't run `lake update`: it would move the pinned dependencies off the versions in
`lake-manifest.json`. `lake exe emdemo 300` also works, but compiling FloatLib to native code
first takes much longer.

Output with 300 paths, seed 5615:

```
binary16: mean 0.000047, sd 0.009032
binary32: mean 0.000000, sd 0.000001
Predicted (write-up §2.3): mean 0, sd 0.0090.
```
