/-
Theorem 1.1 of the write-up: Euler–Maruyama is exact in law for `dX = μ dt + σ dW`.

For every step `Δt` and every `N`, the EM iterates `(X̂₁, …, X̂_N)` driven by iid standard normals
have the same joint law as the solution `(X(t₁), …, X(t_N))`, `tₙ = n Δt`, where
`X(t) = x₀ + μ t + σ B(t)` and `B` is a Brownian motion (Mathlib's `IsPreBrownianReal`).

The two sides live on different probability spaces: `Z` on `(Ω', Q)`, `B` on `(Ω, P)`. Equality
in law is equality of the push-forward measures on `Fin N → ℝ`.

Index convention: `n : Fin N` stands for time `t_{n+1}`, and `Z ⟨k, _⟩` is the write-up's
`Z_{k+1}`.
-/
import Mathlib
import EMRounding.Basic

namespace EMRounding.Law

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {N : ℕ}

/-- A vector `v : Fin N → ℝ` read as a sequence `ℕ → ℝ`, zero past `N`. -/
def ext (v : Fin N → ℝ) (k : ℕ) : ℝ := if h : k < N then v ⟨k, h⟩ else 0

/-- The affine map `Φ(v)ₙ = x₀ + μ t_{n+1} + σ Σ_{k ≤ n} v_k`. -/
def Φ (x0 μ σ Δt : ℝ) (v : Fin N → ℝ) (n : Fin N) : ℝ :=
  x0 + μ * (((n : ℕ) + 1 : ℕ) * Δt) + σ * ∑ k ∈ range ((n : ℕ) + 1), ext v k

lemma measurable_ext (k : ℕ) : Measurable (fun v : Fin N → ℝ => ext v k) := by
  unfold ext
  by_cases h : k < N
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

lemma measurable_Φ (x0 μ σ Δt : ℝ) : Measurable (Φ (N := N) x0 μ σ Δt) := by
  have h : ∀ n : Fin N, Measurable fun v : Fin N → ℝ =>
      x0 + μ * (((n : ℕ) + 1 : ℕ) * Δt) + σ * ∑ k ∈ range ((n : ℕ) + 1), ext v k :=
    fun n => measurable_const.add
      (measurable_const.mul (Finset.measurable_sum (range ((n : ℕ) + 1))
        (f := fun k (v : Fin N → ℝ) => ext v k) fun k _ => measurable_ext k))
  exact measurable_pi_iff.mpr h

/-- A vector of independent coordinates, each with law `ν`, has law `ν^{⊗N}`. -/
lemma map_eq_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → Ω → ℝ} {ν : Measure ℝ} (hind : iIndepFun f P) (hlaw : ∀ i, HasLaw (f i) ν P) :
    P.map (fun ω i => f i ω) = Measure.pi (fun _ => ν) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hlaw i).aemeasurable)).1 hind]
  simp [(hlaw _).map_eq]

/-- Exact EM, with the noise `Z₁, …, Z_N` stored as `Z : Fin N → Ω' → ℝ`. -/
noncomputable def emOut (x0 μ σ Δt : ℝ) {Ω' : Type*} (Z : Fin N → Ω' → ℝ) (ω : Ω')
    (n : Fin N) : ℝ :=
  emExact x0 μ σ Δt (fun j => ext (fun i => Z i ω) (j - 1)) ((n : ℕ) + 1)

/-- Unrolled EM: `X̂_m = x₀ + μ mΔt + σ Σ_{k<m} √Δt Z_{k+1}`. -/
lemma emExact_ext (x0 μ σ Δt : ℝ) (v : Fin N → ℝ) (m : ℕ) :
    emExact x0 μ σ Δt (fun j => ext v (j - 1)) m =
      x0 + μ * (m * Δt) + σ * ∑ k ∈ range m, Real.sqrt Δt * ext v k := by
  induction m with
  | zero => simp [emExact]
  | succ m ih =>
    rw [emExact, ih, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    ring

lemma emOut_eq_Φ (x0 μ σ Δt : ℝ) {Ω' : Type*} (Z : Fin N → Ω' → ℝ) (ω : Ω') :
    emOut x0 μ σ Δt Z ω = Φ x0 μ σ Δt (fun i => Real.sqrt Δt * Z i ω) := by
  funext n
  rw [emOut, emExact_ext, Φ]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  unfold ext; split_ifs <;> simp

/-- The solution `X(t) = x₀ + μ t + σ B(t)` sampled at `t_{n+1} = (n+1) Δt`. -/
noncomputable def solOut (x0 μ σ : ℝ) (Δt : ℝ≥0) {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (n : Fin N) : ℝ :=
  x0 + μ * (((n : ℕ) + 1 : ℕ) * (Δt : ℝ)) + σ * B ((((n : ℕ) + 1 : ℕ) : ℝ≥0) * Δt) ω

/--
**Theorem 1.1 (EM is exact in law).** Let `B` be a Brownian motion on `(Ω, P)` and let
`Z₁, …, Z_N` be iid `N(0,1)` on `(Ω', Q)`. Then for every `Δt ≥ 0`,
`(X̂₁, …, X̂_N) =ᵈ (X(t₁), …, X(t_N))`.
-/
theorem em_exact_in_law (x0 μ σ : ℝ) (Δt : ℝ≥0)
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {Z : Fin N → Ω' → ℝ} (hZind : iIndepFun Z Q) (hZlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) Q) :
    Q.map (emOut x0 μ σ Δt Z) = P.map (solOut (N := N) x0 μ σ Δt B) := by
  -- Times `t_k = k Δt` and the Brownian increments `w_k = B(t_{k+1}) - B(t_k)`.
  set t : Fin (N + 1) → ℝ≥0 := fun k => ((k : ℕ) : ℝ≥0) * Δt with ht
  have tmono : Monotone t := fun a b hab => by
    simp only [ht]; gcongr; exact_mod_cast hab
  set w : Fin N → Ω → ℝ := fun i ω => B (t i.succ) ω - B (t i.castSucc) ω with hw
  -- (1) the increments are independent and `N(0, Δt)`.
  have hwind : iIndepFun w P := hB.hasIndepIncrements N t tmono
  have hwlaw : ∀ i, HasLaw (w i) (gaussianReal 0 Δt) P := by
    intro i
    have h := hB.hasLaw_sub (t i.succ) (t i.castSucc)
    convert h using 2
    ext
    simp only [ht, Fin.val_succ, Fin.val_castSucc, coe_nndist, Real.dist_eq]
    show (Δt : ℝ) = |(((((i : ℕ) + 1 : ℕ) : ℝ≥0) * Δt : ℝ≥0) : ℝ) - ((((i : ℕ) : ℝ≥0) * Δt : ℝ≥0) : ℝ)|
    push_cast
    have e : ((i : ℕ) + 1 : ℝ) * Δt - (i : ℕ) * Δt = Δt := by ring
    rw [e]
    exact (abs_of_nonneg Δt.2).symm
  -- (2) the scaled normals `√Δt Zᵢ` are independent and `N(0, Δt)`.
  set z : Fin N → Ω' → ℝ := fun i ω => Real.sqrt Δt * Z i ω with hz
  have hzind : iIndepFun z Q :=
    hZind.comp (fun _ x => Real.sqrt Δt * x) (fun _ => measurable_const_mul _)
  have hzlaw : ∀ i, HasLaw (z i) (gaussianReal 0 Δt) Q := by
    intro i
    have hc : HasLaw (fun x : ℝ => Real.sqrt Δt * x) (gaussianReal 0 Δt) (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    exact hc.comp (hZlaw i)
  -- (3) both vectors have law `N(0, Δt)^{⊗N}`.
  have hwpi := map_eq_pi hwind hwlaw
  have hzpi := map_eq_pi hzind hzlaw
  -- (4) EM is `Φ ∘ z`; the solution is `Φ ∘ w` almost surely (`B 0 = 0` a.s.).
  have hEM : emOut x0 μ σ Δt Z = Φ x0 μ σ Δt ∘ (fun ω i => z i ω) := by
    funext ω; exact emOut_eq_Φ x0 μ σ Δt Z ω
  have hSol : solOut (N := N) x0 μ σ Δt B =ᵐ[P] Φ x0 μ σ Δt ∘ (fun ω i => w i ω) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    funext n
    simp only [solOut, Function.comp_apply, Φ]
    congr 2
    have hsum : ∀ m, m ≤ N → ∑ k ∈ range m, ext (fun i => w i ω) k =
        B ((m : ℝ≥0) * Δt) ω := by
      intro m
      induction m with
      | zero => intro _; simp [h0]
      | succ m ih =>
        intro hm
        rw [sum_range_succ, ih (by omega)]
        simp only [ext, show m < N by omega, dite_true, hw, ht, Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
    rw [hsum _ n.2]
  -- (5) push both product measures through the same measurable `Φ`.
  have hwm : AEMeasurable (fun ω i => w i ω) P := .of_eval fun i => (hwlaw i).aemeasurable
  have hzm : AEMeasurable (fun ω i => z i ω) Q := .of_eval fun i => (hzlaw i).aemeasurable
  rw [Measure.map_congr hSol, hEM,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_Φ _ _ _ _).aemeasurable hzm,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_Φ _ _ _ _).aemeasurable hwm,
    hzpi, hwpi]

end EMRounding.Law
