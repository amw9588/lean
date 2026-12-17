/-
Dithering (write-up §2.3): rounding a noisy value to a grid of spacing `D`.

We model rounding to nearest on the uniform grid `D ℤ` (one binade of a binary format):
`roundGrid D y = D · round (y / D)`, with rounding error `ditherErr D y = roundGrid D y - y`,
the sawtooth of the write-up.

* Part 1 (exact dither): if the noise is uniform over a whole number of grid cells, the rounding
  error has mean exactly `0` and mean square exactly `D² / 12`, whatever the offset `c`
  (`mean_ditherErr_uniform`, `meanSq_ditherErr_uniform`).
* Part 2 (Gaussian dither, the bounds of §2.3): if the noise is `N(0, s²)`, then with
  `q = exp(-2π² s² / D²)`,
  `|E e| ≤ (D/π) q/(1-q)` and `|E e² - D²/12| ≤ (D²/π²) q/(1-q)`
  (`abs_mean_ditherErr_gaussian`, `abs_meanSq_ditherErr_gaussian_sub`, and `em_step_dither` for
  one EM step). The proof is the one in the write-up: Poisson summation for the Gaussian
  (Mathlib's `Complex.tsum_exp_neg_quadratic`) turns `E f(c + G)` into
  `Σ_m e^{-2π² v m²} e^{2πimc} f̂(m)`, and the sawtooth has `|f̂(m)| = 1/(2π|m|)`.
-/
import Mathlib

namespace EMRounding.Dither

open MeasureTheory ProbabilityTheory Set intervalIntegral

/-- Round to nearest on the grid `D ℤ`. -/
noncomputable def roundGrid (D y : ℝ) : ℝ := D * round (y / D)

/-- The rounding error `fl(y) - y` (the sawtooth). -/
noncomputable def ditherErr (D y : ℝ) : ℝ := roundGrid D y - y

lemma ditherErr_periodic {D : ℝ} (hD : D ≠ 0) : Function.Periodic (ditherErr D) D := by
  intro y
  simp only [ditherErr, roundGrid, add_div, div_self hD, round_add_one]
  push_cast
  field_simp
  ring

/-- On the centred cell `[-D/2, D/2)` the error is `-y`. -/
lemma ditherErr_of_mem {D y : ℝ} (hD : 0 < D) (hy : y ∈ Ico (-(D / 2)) (D / 2)) :
    ditherErr D y = -y := by
  have : round (y / D) = 0 := by
    rw [round_eq_zero_iff]
    obtain ⟨h1, h2⟩ := hy
    constructor
    · rw [le_div_iff₀ hD]; linarith
    · rw [div_lt_iff₀ hD]; linarith
  simp [ditherErr, roundGrid, this]

lemma abs_ditherErr_le {D : ℝ} (hD : 0 < D) (y : ℝ) : |ditherErr D y| ≤ D / 2 := by
  have h := abs_sub_round (y / D)
  have : ditherErr D y = D * (round (y / D) - y / D) := by
    simp only [ditherErr, roundGrid]; field_simp
  rw [this, abs_mul, abs_of_pos hD, abs_sub_comm]
  nlinarith

lemma measurable_ditherErr (D : ℝ) : Measurable (ditherErr D) := by
  unfold ditherErr roundGrid
  have hr : Measurable fun y : ℝ => ((round (y / D) : ℤ) : ℝ) := by
    have : Measurable fun x : ℝ => ((round x : ℤ) : ℝ) :=
      (Monotone.measurable fun a b h => by
        simp only [round_eq]; exact_mod_cast Int.floor_le_floor (by linarith))
    exact this.comp (measurable_id.div_const D)
  exact (measurable_const.mul hr).sub measurable_id

lemma intervalIntegrable_ditherErr_pow {D : ℝ} (hD : 0 < D) (c : ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => ditherErr D (c + u) ^ k) volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := (D / 2) ^ k) (by simp)
    (((measurable_ditherErr D).comp (measurable_const_add c)).pow_const k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_ditherErr_le hD _) k

/-- Integral of `ditherErr (c + u) ^ k` over one centred cell. -/
lemma integral_cell {D : ℝ} (hD : 0 < D) (c : ℝ) (k : ℕ) :
    ∫ u in (-c - D / 2)..(-c - D / 2) + D, ditherErr D (c + u) ^ k =
      ∫ v in (-(D / 2))..(D / 2), (-v) ^ k := by
  rw [intervalIntegral.integral_comp_add_left (fun v => ditherErr D v ^ k) c]
  have e1 : c + (-c - D / 2) = -(D / 2) := by ring
  have e2 : c + (-c - D / 2 + D) = D / 2 := by ring
  rw [e1, e2]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ D / 2 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with v hv hmem
  rw [uIoc_of_le (by linarith)] at hmem
  rw [ditherErr_of_mem hD ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hv⟩]

/-- Over `k ≥ 0` whole cells, the integral of `ditherErr (c + u) ^ m` is `k` times one cell. -/
lemma integral_cells {D : ℝ} (hD : 0 < D) (c a : ℝ) (k : ℕ) (m : ℕ) :
    ∫ u in a..a + k * D, ditherErr D (c + u) ^ m = k * ∫ v in (-(D / 2))..(D / 2), (-v) ^ m := by
  have hper : Function.Periodic (fun u => ditherErr D (c + u) ^ m) D := by
    intro u; simp only [← add_assoc, ditherErr_periodic hD.ne' (c + u)]
  have := hper.intervalIntegral_add_zsmul_eq (k : ℤ) a
    (fun t₁ t₂ => intervalIntegrable_ditherErr_pow hD c m t₁ t₂)
  simp only [zsmul_eq_mul, Int.cast_natCast] at this
  rw [this, hper.intervalIntegral_add_eq a (-c - D / 2), integral_cell hD c m]

/-- **Exact dither, integral form (mean).** -/
theorem integral_ditherErr_cells {D : ℝ} (hD : 0 < D) (c a : ℝ) (k : ℕ) :
    ∫ u in a..a + k * D, ditherErr D (c + u) = 0 := by
  have := integral_cells hD c a k 1
  simp only [pow_one] at this
  rw [this, intervalIntegral.integral_neg, integral_id]
  ring

/-- **Exact dither, integral form (mean square).** -/
theorem integral_ditherErr_sq_cells {D : ℝ} (hD : 0 < D) (c a : ℝ) (k : ℕ) :
    ∫ u in a..a + k * D, ditherErr D (c + u) ^ 2 = k * D * (D ^ 2 / 12) := by
  rw [integral_cells hD c a k 2]
  simp only [neg_sq, integral_pow]
  ring

/-- Expectation of `g U` for `U` uniform on `[a, a + L]`, `L > 0`, as an interval integral. -/
lemma integral_comp_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U : Ω → ℝ} {a L : ℝ} (hL : 0 < L) (hU : pdf.IsUniform U (Icc a (a + L)) P)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (U ω) ∂P = L⁻¹ * ∫ u in a..a + L, g u := by
  rw [← integral_map hU.aemeasurable hg.aestronglyMeasurable, hU.map_eq, ProbabilityTheory.cond,
    MeasureTheory.integral_smul_measure, Real.volume_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]
  simp only [add_sub_cancel_left, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hL.le]

/--
**Exact dither (mean).** If `U` is uniform on `[a, a + kD]` (a whole number `k ≥ 1` of grid
cells), then rounding `c + U` to the grid `D ℤ` has mean error exactly `0`, for every offset `c`.
-/
theorem mean_ditherErr_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {D : ℝ} (hD : 0 < D) (c a : ℝ) {k : ℕ} (hk : 0 < k) {U : Ω → ℝ}
    (hU : pdf.IsUniform U (Icc a (a + k * D)) P) :
    ∫ ω, ditherErr D (c + U ω) ∂P = 0 := by
  have hL : 0 < (k : ℝ) * D := mul_pos (by exact_mod_cast hk) hD
  rw [integral_comp_uniform (g := fun u => ditherErr D (c + u)) hL hU
      ((measurable_ditherErr D).comp (measurable_const_add c)),
    integral_ditherErr_cells hD c a k, mul_zero]

/--
**Exact dither (mean square).** Under the same hypotheses, `E[e²] = D² / 12` exactly: the error
has the second moment of a uniform variable on `[-D/2, D/2]`.
-/
theorem meanSq_ditherErr_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {D : ℝ} (hD : 0 < D) (c a : ℝ) {k : ℕ} (hk : 0 < k) {U : Ω → ℝ}
    (hU : pdf.IsUniform U (Icc a (a + k * D)) P) :
    ∫ ω, ditherErr D (c + U ω) ^ 2 ∂P = D ^ 2 / 12 := by
  have hL : 0 < (k : ℝ) * D := mul_pos (by exact_mod_cast hk) hD
  rw [integral_comp_uniform (g := fun u => ditherErr D (c + u) ^ 2) hL hU
      (((measurable_ditherErr D).comp (measurable_const_add c)).pow_const 2),
    integral_ditherErr_sq_cells hD c a k]
  field_simp

/-! ## Part 2: Gaussian dither -/

section Gaussian

open Complex Real
open scoped NNReal

/-- Poisson summation for the Gaussian, in the form we need. -/
lemma tsum_gaussian_shift {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (((∑' n : ℤ, (√(2 * π * v))⁻¹ * rexp (-(n + t) ^ 2 / (2 * v)) : ℝ)) : ℂ) =
      ∑' m : ℤ, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (-2 * π * I * m * t) := by
  have ha : 0 < ((2 * π * v : ℝ) : ℂ).re := by simp; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (-I * t)
  have hL : ∀ m : ℤ, cexp (-π * ((2 * π * v : ℝ) : ℂ) * m ^ 2 + 2 * π * (-I * t) * m) =
      ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (-2 * π * I * m * t) := by
    intro m
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : ∀ n : ℤ, cexp (-π / ((2 * π * v : ℝ) : ℂ) * (n + I * (-I * t)) ^ 2) =
      ((rexp (-(n + t) ^ 2 / (2 * v)) : ℝ) : ℂ) := by
    intro n
    rw [ofReal_exp]
    congr 1
    have hI : I * (-I * t) = t := by rw [← mul_assoc, mul_neg, I_mul_I]; ring
    rw [hI]
    have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have hc : (1 : ℂ) / ((2 * π * v : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((√(2 * π * v))⁻¹ : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    push_cast
    ring
  simp_rw [hL, hR, hc] at h
  rw [h, ofReal_tsum, ← tsum_mul_left]
  push_cast
  rfl



/-- The integer Gaussian weights are dominated by a geometric sequence. -/
lemma gaussWeight_le {v : ℝ} (hv : 0 ≤ v) (m : ℤ) :
    rexp (-2 * π ^ 2 * v * m ^ 2) ≤ rexp (-2 * π ^ 2 * v) ^ m.natAbs := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h1 : ((m.natAbs : ℤ) : ℝ) ≤ ((m ^ 2 : ℤ) : ℝ) := by exact_mod_cast Int.natAbs_le_self_sq m
  push_cast at h1
  have h2 : 0 ≤ 2 * π ^ 2 * v := by positivity
  rw [Nat.cast_natAbs]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma summable_geom_int {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ => q ^ m.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using summable_geometric_of_lt_one hq0 hq1

lemma summable_gaussWeight {v : ℝ} (hv : 0 < v) :
    Summable fun m : ℤ => rexp (-2 * π ^ 2 * v * m ^ 2) := by
  refine (summable_geom_int (Real.exp_pos _).le ?_).of_nonneg_of_le
    (fun m => (Real.exp_pos _).le) (gaussWeight_le hv.le)
  calc rexp (-2 * π ^ 2 * v) < rexp 0 := Real.exp_lt_exp.2 (by
        have := Real.pi_pos; nlinarith [sq_pos_of_pos this, mul_pos (sq_pos_of_pos this) hv])
    _ = 1 := Real.exp_zero

/--
**Gaussian smoothing of a periodic function (Poisson summation).** For a bounded measurable
`1`-periodic `f` and `G ~ N(0, v)`,
`E f(c + G) = Σ_m e^{-2π² v m²} e^{2π i m c} f̂(m)`, where `f̂(m) = ∫₀¹ f(y) e^{-2π i m y} dy`.
-/
theorem integral_periodic_gaussian {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hfm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (c : ℝ) :
    ((∫ x, f (c + x) ∂gaussianReal 0 v : ℝ) : ℂ) =
      ∑' m : ℤ, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (2 * π * I * m * c) *
        ∫ y in (0 : ℝ)..1, (f y : ℂ) * cexp (-2 * π * I * m * y) := by
  have hv' : (0 : ℝ) < v := by positivity
  set φ : ℝ → ℝ := fun x => gaussianPDFReal 0 v x with hφ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- (1) move the shift onto the density
  have h1 : ∫ x, f (c + x) ∂gaussianReal 0 v = ∫ y, φ (y - c) * f y := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]
    rw [← integral_add_left_eq_self (fun y => φ (y - c) * f y) c]
    simp [φ]
  have hφint : Integrable (fun y => φ (y - c)) := (integrable_gaussianPDFReal 0 v).comp_sub_right c
  have hint : Integrable (fun y => φ (y - c) * f y) :=
    hφint.mul_bdd hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hM y)
  -- (2) unfold ℝ into unit cells
  have h2 : ∫ y, φ (y - c) * f y = ∑' n : ℤ, ∫ y in (0 : ℝ)..1, φ (y + n - c) * f y := by
    rw [← hint.hasSum_intervalIntegral_comp_add_int.tsum_eq]
    congr 1; funext n; congr 1; funext y
    have := (hf.int_mul n) y
    simp only [mul_one] at this
    rw [this]
  -- (3) swap the cell sum and the integral
  have hφnn : ∀ x, 0 ≤ φ x := fun x => gaussianPDFReal_nonneg 0 v x
  have hcell : Summable fun n : ℤ => ∫ y in (0 : ℝ)..1, φ (y + n - c) := by
    have := hφint.hasSum_intervalIntegral_comp_add_int.summable
    simpa only [add_sub_right_comm] using this
  have hmeasφ : Measurable φ := measurable_gaussianPDFReal 0 v
  have h3 : ∑' n : ℤ, ∫ y in (0 : ℝ)..1, φ (y + n - c) * f y =
      ∫ y in (0 : ℝ)..1, (∑' n : ℤ, φ (y + n - c)) * f y := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_right]
    refine integral_tsum_of_summable_integral_norm (fun n => ?_) ?_
    · refine Measure.integrableOn_of_bounded (M := (√(2 * π * v))⁻¹ * M) (by simp)
        ((hmeasφ.comp ((measurable_id.add_const _).sub_const _)).mul hfm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφnn _)]
      refine mul_le_mul ?_ (hM y) (abs_nonneg _) (by positivity)
      simp only [φ, gaussianPDFReal]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity)))
    · refine (hcell.mul_left M).of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_)
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (Filter.Eventually.of_forall fun y => ?_)
      · exact ((hφint.comp_add_right (n : ℝ)).const_mul M).integrableOn
      · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hφnn _)]
        rw [mul_comm (φ _)]
        exact mul_le_mul_of_nonneg_right (hM y) (hφnn _)
  -- (4) Poisson summation inside the cell integral
  have h4 : ∀ y : ℝ, (((∑' n : ℤ, φ (y + n - c)) : ℝ) : ℂ) =
      ∑' m : ℤ, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (-2 * π * I * m * (y - c)) := by
    intro y
    rw [show (y : ℂ) - c = ((y - c : ℝ) : ℂ) by push_cast; rfl, ← tsum_gaussian_shift hv' (y - c)]
    congr 2; funext n
    simp only [φ, gaussianPDFReal, sub_zero]
    congr 3; ring
  -- (5) swap the Fourier sum and the integral
  have hq := summable_gaussWeight hv'
  have h5 : ∫ y in (0 : ℝ)..1, (∑' m : ℤ, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) *
      cexp (-2 * π * I * m * (y - c))) * (f y : ℂ) =
      ∑' m : ℤ, ∫ y in (0 : ℝ)..1, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) *
        cexp (-2 * π * I * m * (y - c)) * (f y : ℂ) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_right]
    refine (integral_tsum_of_summable_integral_norm (fun m => ?_) ?_).symm
    · refine Measure.integrableOn_of_bounded (M := rexp (-2 * π ^ 2 * v * m ^ 2) * M) (by simp)
        (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖cexp (-2 * π * I * m * (y - c))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
      exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_pos _).le
    · refine (hq.mul_right M).of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
        (fun m => ?_)
      have hb : ∀ y : ℝ, ‖((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) *
          cexp (-2 * π * I * m * (y - c)) * (f y : ℂ)‖ ≤ rexp (-2 * π ^ 2 * v * m ^ 2) * M := by
        intro y
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have : ‖cexp (-2 * π * I * m * (y - c))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [this, mul_one]
        exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_pos _).le
      calc ∫ y : ℝ in Set.Ioc (0 : ℝ) 1, ‖((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) *
            cexp (-2 * π * I * m * (y - c)) * (f y : ℂ)‖
          ≤ ∫ _y : ℝ in Set.Ioc (0 : ℝ) 1, rexp (-2 * π ^ 2 * v * m ^ 2) * M :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hb)
        _ = rexp (-2 * π ^ 2 * v * m ^ 2) * M := by simp
  -- assemble
  have h6 : (fun y : ℝ => ((((∑' n : ℤ, φ (y + n - c)) * f y : ℝ)) : ℂ)) = fun y : ℝ =>
      (∑' m : ℤ, ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) *
        cexp (-2 * π * I * m * (y - c))) * (f y : ℂ) := by
    funext y; rw [Complex.ofReal_mul, h4]
  rw [h1, h2, h3, ← intervalIntegral.integral_ofReal, h6, h5]
  refine tsum_congr fun m => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [show -2 * π * I * m * (y - c) = 2 * π * I * m * c + -2 * π * I * m * y by ring,
    Complex.exp_add]
  ring

/-- Tail estimate for a two-sided series dominated by a geometric sequence. -/
lemma norm_tsum_sub_zero_le {T : ℤ → ℂ} {K q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT : ∀ m : ℤ, m ≠ 0 → ‖T m‖ ≤ K * q ^ m.natAbs) :
    ‖∑' m, T m - T 0‖ ≤ 2 * K * (q / (1 - q)) := by
  have hg : HasSum (fun n : ℕ => K * q ^ (n + 1)) (K * (q / (1 - q))) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (K * q)
    convert this using 1
    · funext n; ring
    · rw [div_eq_mul_inv]; ring
  have h1 : ∀ n : ℕ, ‖T ((n : ℤ) + 1)‖ ≤ K * q ^ (n + 1) := fun n => by
    have := hT ((n : ℤ) + 1) (by omega)
    rwa [show ((n : ℤ) + 1).natAbs = n + 1 by omega] at this
  have h2 : ∀ n : ℕ, ‖T (-((n : ℤ) + 1))‖ ≤ K * q ^ (n + 1) := fun n => by
    have := hT (-((n : ℤ) + 1)) (by omega)
    rwa [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega] at this
  have hs1 : Summable fun n : ℕ => T ((n : ℤ) + 1) := Summable.of_norm_bounded hg.summable h1
  have hs2 : Summable fun n : ℕ => T (-((n : ℤ) + 1)) := Summable.of_norm_bounded hg.summable h2
  rw [tsum_of_add_one_of_neg_add_one hs1 hs2,
    show ∀ a b c : ℂ, a + c + b - c = a + b from fun a b c => by ring]
  calc ‖(∑' n : ℕ, T ((n : ℤ) + 1)) + ∑' n : ℕ, T (-((n : ℤ) + 1))‖
      ≤ ‖∑' n : ℕ, T ((n : ℤ) + 1)‖ + ‖∑' n : ℕ, T (-((n : ℤ) + 1))‖ := norm_add_le _ _
    _ ≤ K * (q / (1 - q)) + K * (q / (1 - q)) :=
        add_le_add (tsum_of_norm_bounded hg h1) (tsum_of_norm_bounded hg h2)
    _ = 2 * K * (q / (1 - q)) := by ring

section Antiderivatives

variable {α : ℂ}

lemma hasDerivAt_F1 (hα : α ≠ 0) (y : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (α * y) * ((y : ℂ) / α - 1 / α ^ 2))
      ((y : ℂ) * cexp (α * y)) y := by
  have h : HasDerivAt (fun z : ℂ => cexp (α * z) * (z / α - 1 / α ^ 2))
      ((y : ℂ) * cexp (α * y)) (y : ℂ) := by
    have h1 := ((hasDerivAt_id' (y : ℂ)).const_mul α).cexp
    have h2 := ((hasDerivAt_id' (y : ℂ)).div_const α).sub_const (1 / α ^ 2)
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  exact h.comp_ofReal

lemma hasDerivAt_F2 (hα : α ≠ 0) (y : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (α * y) * ((y : ℂ) ^ 2 / α - 2 * y / α ^ 2 + 2 / α ^ 3))
      ((y : ℂ) ^ 2 * cexp (α * y)) y := by
  have h : HasDerivAt (fun z : ℂ => cexp (α * z) * (z ^ 2 / α - 2 * z / α ^ 2 + 2 / α ^ 3))
      ((y : ℂ) ^ 2 * cexp (α * y)) (y : ℂ) := by
    have h1 := ((hasDerivAt_id' (y : ℂ)).const_mul α).cexp
    have h2 := (((hasDerivAt_pow 2 (y : ℂ)).div_const α).sub
      (((hasDerivAt_id' (y : ℂ)).const_mul 2).div_const (α ^ 2))).add_const (2 / α ^ 3)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.sub_apply]
    norm_num
    field_simp
    ring
  exact h.comp_ofReal

/-- `∫_{-1/2}^{1/2} y e^{α y} dy = w / α` when `e^{α} = 1`, with `w = e^{α/2}`. -/
lemma integral_y_exp (hα : α ≠ 0) (h1 : cexp α = 1) :
    ∫ y in (-(1 / 2) : ℝ)..(1 / 2), (y : ℂ) * cexp (α * y) = cexp (α / 2) / α := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_F1 hα y)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hw : cexp (α * ((-(1 / 2) : ℝ) : ℂ)) = cexp (α / 2) := by
    rw [show α * ((-(1 / 2) : ℝ) : ℂ) = α / 2 - α by push_cast; ring, Complex.exp_sub, h1, div_one]
  rw [hw, show α * ((1 / 2 : ℝ) : ℂ) = α / 2 by push_cast; ring]
  push_cast
  field_simp
  ring

/-- `∫_{-1/2}^{1/2} y² e^{α y} dy = -2 w / α²` when `e^{α} = 1`, with `w = e^{α/2}`. -/
lemma integral_y2_exp (hα : α ≠ 0) (h1 : cexp α = 1) :
    ∫ y in (-(1 / 2) : ℝ)..(1 / 2), (y : ℂ) ^ 2 * cexp (α * y) = -2 * cexp (α / 2) / α ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_F2 hα y)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hw : cexp (α * ((-(1 / 2) : ℝ) : ℂ)) = cexp (α / 2) := by
    rw [show α * ((-(1 / 2) : ℝ) : ℂ) = α / 2 - α by push_cast; ring, Complex.exp_sub, h1, div_one]
  rw [hw, show α * ((1 / 2 : ℝ) : ℂ) = α / 2 by push_cast; ring]
  push_cast
  field_simp
  ring

end Antiderivatives

/-! ### Fourier coefficients of the sawtooth -/

/-- The coefficient integral over `[0,1]` equals the one over the centred cell, where
`ditherErr 1 y = -y`. -/
lemma sawCoeff_eq (k : ℕ) (m : ℤ) :
    ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) ^ k * cexp (-2 * π * I * m * y) =
      ∫ y in (-(1 / 2) : ℝ)..(1 / 2), ((-y : ℝ) : ℂ) ^ k * cexp (-2 * π * I * m * y) := by
  have hper : Function.Periodic
      (fun y : ℝ => ((ditherErr 1 y : ℝ) : ℂ) ^ k * cexp (-2 * π * I * m * y)) 1 := by
    intro y
    simp only
    rw [ditherErr_periodic one_ne_zero y]
    congr 1
    rw [show -2 * π * I * m * ((y + 1 : ℝ) : ℂ) = -2 * π * I * m * y + ((-m : ℤ) : ℂ) * (2 * π * I)
      by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have := hper.intervalIntegral_add_eq 0 (-(1 / 2))
  rw [zero_add, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
  rw [this]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 1 / 2 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with y hy hmem
  rw [Set.uIoc_of_le (by norm_num)] at hmem
  rw [ditherErr_of_mem one_pos ⟨by linarith [hmem.1], lt_of_le_of_ne hmem.2 hy⟩]

lemma sawCoeff1_zero :
    ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) * cexp (-2 * π * I * ((0 : ℤ) : ℂ) * y) = 0 := by
  have := sawCoeff_eq 1 0
  simp only [pow_one] at this
  rw [this]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_neg, integral_id]
  norm_num

lemma sawCoeff2_zero :
    ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) ^ 2 * cexp (-2 * π * I * ((0 : ℤ) : ℂ) * y) =
      1 / 12 := by
  rw [sawCoeff_eq 2 0]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  simp_rw [← Complex.ofReal_pow, neg_sq]
  rw [intervalIntegral.integral_ofReal, integral_pow]
  norm_num

/-- The frequency `α = -2π i m` and the facts about it that the antiderivatives use. -/
lemma alpha_facts {m : ℤ} (hm : m ≠ 0) :
    (-2 * π * I * m ≠ 0) ∧ cexp (-2 * π * I * m) = 1 ∧ ‖cexp (-2 * π * I * m / 2)‖ = 1 ∧
      2 * π ≤ ‖-2 * π * I * (m : ℂ)‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Real.pi_ne_zero, I_ne_zero, hm]
  · rw [show -2 * π * I * (m : ℂ) = ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  · rw [Complex.norm_exp]; simp
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    nlinarith [Real.pi_pos]

lemma norm_sawCoeff1_le {m : ℤ} (hm : m ≠ 0) :
    ‖∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) * cexp (-2 * π * I * m * y)‖ ≤ 1 / (2 * π) := by
  obtain ⟨hα, h1, hw, hn⟩ := alpha_facts hm
  have := sawCoeff_eq 1 m
  simp only [pow_one] at this
  rw [this]
  have e : (fun y : ℝ => ((-y : ℝ) : ℂ) * cexp (-2 * π * I * m * y)) =
      fun y : ℝ => -((y : ℂ) * cexp ((-2 * π * I * m) * y)) := by
    funext y; push_cast; ring
  rw [e, intervalIntegral.integral_neg, integral_y_exp hα h1, norm_neg, norm_div, hw]
  exact one_div_le_one_div_of_le (by positivity) hn

lemma norm_sawCoeff2_le {m : ℤ} (hm : m ≠ 0) :
    ‖∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) ^ 2 * cexp (-2 * π * I * m * y)‖ ≤
      1 / (2 * π ^ 2) := by
  obtain ⟨hα, h1, hw, hn⟩ := alpha_facts hm
  rw [sawCoeff_eq 2 m]
  have e : (fun y : ℝ => ((-y : ℝ) : ℂ) ^ 2 * cexp (-2 * π * I * m * y)) =
      fun y : ℝ => (y : ℂ) ^ 2 * cexp ((-2 * π * I * m) * y) := by
    funext y; push_cast; ring
  rw [e, integral_y2_exp hα h1, norm_div, norm_mul, hw, norm_pow]
  simp only [norm_neg, Complex.norm_ofNat, mul_one]
  have : (2 * π) ^ 2 ≤ ‖-2 * π * I * (m : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-! ### The dither bounds -/

lemma q_facts (w : ℝ) (hw : 0 < w) :
    0 ≤ rexp (-2 * π ^ 2 * w) ∧ rexp (-2 * π ^ 2 * w) < 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  calc rexp (-2 * π ^ 2 * w) < rexp 0 := Real.exp_lt_exp.2 (by
        have := Real.pi_pos; nlinarith [sq_pos_of_pos this, mul_pos (sq_pos_of_pos this) hw])
    _ = 1 := Real.exp_zero

lemma norm_coeff_term_le {v : ℝ} (hv : 0 ≤ v) (m : ℤ) (c : ℝ) (z : ℂ) {K : ℝ} (hz : ‖z‖ ≤ K) :
    ‖((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (2 * π * I * m * c) * z‖ ≤
      K * rexp (-2 * π ^ 2 * v) ^ m.natAbs := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : ‖cexp (2 * π * I * m * c)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, mul_one, mul_comm K]
  exact mul_le_mul (gaussWeight_le hv m) hz (norm_nonneg _) (by positivity)

/-- Unit grid, mean. -/
theorem abs_mean_ditherErr_gaussian_unit {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    |∫ x, ditherErr 1 (c + x) ∂gaussianReal 0 v| ≤
      1 / π * (rexp (-2 * π ^ 2 * v) / (1 - rexp (-2 * π ^ 2 * v))) := by
  have hv' : (0 : ℝ) < v := by positivity
  obtain ⟨hq0, hq1⟩ := q_facts v hv'
  have hE := integral_periodic_gaussian hv (ditherErr_periodic one_ne_zero)
    (measurable_ditherErr 1) (M := 1 / 2) (fun x => by simpa using abs_ditherErr_le one_pos x) c
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hE]
  have hb := norm_tsum_sub_zero_le (K := 1 / (2 * π)) hq0 hq1
    (T := fun m : ℤ => ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (2 * π * I * m * c) *
      ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) * cexp (-2 * π * I * m * y))
    (fun m hm => norm_coeff_term_le hv'.le m c _ (norm_sawCoeff1_le hm))
  beta_reduce at hb
  rw [sawCoeff1_zero, mul_zero, sub_zero] at hb
  refine hb.trans (le_of_eq ?_)
  ring

/-- Unit grid, mean square. -/
theorem abs_meanSq_ditherErr_gaussian_unit_sub {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    |∫ x, ditherErr 1 (c + x) ^ 2 ∂gaussianReal 0 v - 1 / 12| ≤
      1 / π ^ 2 * (rexp (-2 * π ^ 2 * v) / (1 - rexp (-2 * π ^ 2 * v))) := by
  have hv' : (0 : ℝ) < v := by positivity
  obtain ⟨hq0, hq1⟩ := q_facts v hv'
  have hper : Function.Periodic (fun y => ditherErr 1 y ^ 2) 1 := fun y => by
    simp only [ditherErr_periodic one_ne_zero y]
  have hE := integral_periodic_gaussian hv hper ((measurable_ditherErr 1).pow_const 2)
    (M := 1 / 4) (fun x => by
      have h := abs_ditherErr_le one_pos x
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (ditherErr 1 x)]) c
  simp only [Complex.ofReal_pow] at hE
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hE]
  have hb := norm_tsum_sub_zero_le (K := 1 / (2 * π ^ 2)) hq0 hq1
    (T := fun m : ℤ => ((rexp (-2 * π ^ 2 * v * m ^ 2) : ℝ) : ℂ) * cexp (2 * π * I * m * c) *
      ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) ^ 2 * cexp (-2 * π * I * m * y))
    (fun m hm => norm_coeff_term_le hv'.le m c _ (norm_sawCoeff2_le hm))
  have hT0 : ((rexp (-2 * π ^ 2 * v * ((0 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
      cexp (2 * π * I * ((0 : ℤ) : ℂ) * c) * ∫ y in (0 : ℝ)..1, ((ditherErr 1 y : ℝ) : ℂ) ^ 2 *
        cexp (-2 * π * I * ((0 : ℤ) : ℂ) * y) = ((1 / 12 : ℝ) : ℂ) := by
    rw [sawCoeff2_zero]; simp
  beta_reduce at hb
  rw [hT0] at hb
  refine hb.trans (le_of_eq ?_)
  ring

/-- Rescaling: the error on the grid `D ℤ` is `D` times the error on `ℤ` at `y / D`. -/
lemma ditherErr_scale {D : ℝ} (hD : D ≠ 0) (y : ℝ) : ditherErr D y = D * ditherErr 1 (y / D) := by
  simp only [ditherErr, roundGrid, div_one, one_mul]
  field_simp

/-- The variance of `G / D` when `G` has variance `v`. -/
noncomputable def scaledVar (D : ℝ) (v : ℝ≥0) : ℝ≥0 := (D⁻¹ ^ 2).toNNReal * v

lemma coe_scaledVar {D : ℝ} (hD : D ≠ 0) (v : ℝ≥0) : (scaledVar D v : ℝ) = v / D ^ 2 := by
  simp only [scaledVar, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  field_simp

lemma scaledVar_ne_zero {D : ℝ} (hD : D ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) : scaledVar D v ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_eq_zero, coe_scaledVar hD]
  have : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  positivity

/-- `E g((c + G)/D)` for `G ~ N(0, v)` is `E g(c/D + G')` for `G' ~ N(0, v/D²)`. -/
lemma integral_gaussian_scale {D : ℝ} (hD : D ≠ 0) (v : ℝ≥0) (c : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x, g ((c + x) / D) ∂gaussianReal 0 v = ∫ x, g (c / D + x) ∂gaussianReal 0 (scaledVar D v) := by
  have hmap : (gaussianReal 0 v).map (D⁻¹ * ·) = gaussianReal 0 (scaledVar D v) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [scaledVar, sq_nonneg]
  rw [← hmap, integral_map (f := fun y => g (c / D + y)) (by fun_prop)
    (hg.comp (measurable_const_add _)).aestronglyMeasurable]
  congr 1; funext x
  congr 1; field_simp

lemma q_scaled {D : ℝ} (hD : D ≠ 0) (v : ℝ≥0) :
    rexp (-2 * π ^ 2 * (scaledVar D v : ℝ)) = rexp (-2 * π ^ 2 * v / D ^ 2) := by
  rw [coe_scaledVar hD]; ring_nf

/--
**Dither bound, mean (write-up §2.3).** Rounding `c + G`, `G ~ N(0, v)`, to the grid `D ℤ`:
`|E[fl(c + G) - (c + G)]| ≤ (D/π) · q/(1-q)` with `q = exp(-2π² v / D²)`, for every offset `c`.
-/
theorem abs_mean_ditherErr_gaussian {D : ℝ} (hD : 0 < D) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    |∫ x, ditherErr D (c + x) ∂gaussianReal 0 v| ≤
      D / π * (rexp (-2 * π ^ 2 * v / D ^ 2) / (1 - rexp (-2 * π ^ 2 * v / D ^ 2))) := by
  simp_rw [ditherErr_scale hD.ne']
  rw [MeasureTheory.integral_const_mul,
    integral_gaussian_scale hD.ne' v c (measurable_ditherErr 1), abs_mul, abs_of_pos hD]
  have h := abs_mean_ditherErr_gaussian_unit (scaledVar_ne_zero hD.ne' hv) (c / D)
  rw [q_scaled hD.ne'] at h
  calc _ ≤ D * (1 / π * (rexp (-2 * π ^ 2 * v / D ^ 2) / (1 - rexp (-2 * π ^ 2 * v / D ^ 2)))) :=
        mul_le_mul_of_nonneg_left h hD.le
    _ = _ := by ring

/--
**Dither bound, mean square (write-up §2.3).** Under the same hypotheses,
`|E[e²] - D²/12| ≤ (D²/π²) · q/(1-q)`: the `O(D² q)` of the write-up, with its constant.
-/
theorem abs_meanSq_ditherErr_gaussian_sub {D : ℝ} (hD : 0 < D) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    |∫ x, ditherErr D (c + x) ^ 2 ∂gaussianReal 0 v - D ^ 2 / 12| ≤
      D ^ 2 / π ^ 2 * (rexp (-2 * π ^ 2 * v / D ^ 2) / (1 - rexp (-2 * π ^ 2 * v / D ^ 2))) := by
  simp_rw [ditherErr_scale hD.ne', mul_pow]
  rw [MeasureTheory.integral_const_mul, integral_gaussian_scale hD.ne' v c
    (g := fun y => ditherErr 1 y ^ 2) ((measurable_ditherErr 1).pow_const 2)]
  have h := abs_meanSq_ditherErr_gaussian_unit_sub (scaledVar_ne_zero hD.ne' hv) (c / D)
  rw [q_scaled hD.ne'] at h
  rw [show ∀ I : ℝ, D ^ 2 * I - D ^ 2 / 12 = D ^ 2 * (I - 1 / 12) from fun I => by ring,
    abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ D ^ 2 * (1 / π ^ 2 * (rexp (-2 * π ^ 2 * v / D ^ 2) /
          (1 - rexp (-2 * π ^ 2 * v / D ^ 2)))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/--
**One EM step (write-up §2.3).** Fix the previous iterate `x = X̃ₙ₋₁` and let `Z ~ N(0,1)`. The
dithered step rounds `x + μΔt + σ√Δt Z` to the grid `D ℤ`; its error satisfies
`|E eₙ| ≤ (D/π) q/(1-q)` and `|E eₙ² - D²/12| ≤ (D²/π²) q/(1-q)`, `q = exp(-2π² σ²Δt / D²)`.
Because `Zₙ` is independent of `X̃ₙ₋₁`, these are the bounds on `E[eₙ | X̃ₙ₋₁]` and
`E[eₙ² | X̃ₙ₋₁]` (the step from "for each fixed `x`" to the conditional expectation is not
formalized). As in the write-up, the increment `μΔt + σ√Δt Z` is taken exact and the grid is
the uniform grid of the binade.
-/
theorem em_step_dither {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {D : ℝ} (hD : 0 < D) {σ Δt : ℝ} (hσ : σ ≠ 0)
    (hΔt : 0 < Δt) (x μ : ℝ) :
    |∫ ω, ditherErr D (x + μ * Δt + σ * √Δt * Z ω) ∂P| ≤
        D / π * (rexp (-2 * π ^ 2 * (σ ^ 2 * Δt) / D ^ 2) /
          (1 - rexp (-2 * π ^ 2 * (σ ^ 2 * Δt) / D ^ 2))) ∧
      |∫ ω, ditherErr D (x + μ * Δt + σ * √Δt * Z ω) ^ 2 ∂P - D ^ 2 / 12| ≤
        D ^ 2 / π ^ 2 * (rexp (-2 * π ^ 2 * (σ ^ 2 * Δt) / D ^ 2) /
          (1 - rexp (-2 * π ^ 2 * (σ ^ 2 * Δt) / D ^ 2))) := by
  set a : ℝ := σ * √Δt
  set v : ℝ≥0 := ⟨a ^ 2, sq_nonneg _⟩
  have ha : a ≠ 0 := mul_ne_zero hσ (Real.sqrt_ne_zero'.2 hΔt)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact pow_ne_zero 2 ha h'
  have hvv : (v : ℝ) = σ ^ 2 * Δt := by
    show a ^ 2 = σ ^ 2 * Δt
    rw [mul_pow, Real.sq_sqrt hΔt.le]
  have hlaw : (gaussianReal 0 1).map (a * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  have hint : ∀ g : ℝ → ℝ, Measurable g →
      ∫ ω, g (x + μ * Δt + a * Z ω) ∂P = ∫ y, g (x + μ * Δt + y) ∂gaussianReal 0 v := by
    intro g hg
    rw [← hlaw, integral_map (f := fun y => g (x + μ * Δt + y)) (by fun_prop)
      (hg.comp (measurable_const_add _)).aestronglyMeasurable, ← hZ.map_eq,
      integral_map (f := fun z => g (x + μ * Δt + a * z)) hZ.aemeasurable
        ((hg.comp (measurable_const_add _)).comp (measurable_const_mul a)).aestronglyMeasurable]
  rw [hint _ (measurable_ditherErr D), hint (fun y => ditherErr D y ^ 2)
    ((measurable_ditherErr D).pow_const 2), ← hvv]
  exact ⟨abs_mean_ditherErr_gaussian hD hv _, abs_meanSq_ditherErr_gaussian_sub hD hv _⟩

end Gaussian

end EMRounding.Dither
