/-
This file deals with exact (noncomputable) Euler–Maruyama for ABM:
  1. The definition of the algorithm as an abstract object
  2. Lemma for Theroem 2.1
    1. definition of helper function Φ
    2. proof that Φ(√Δt Z)n = hatXn
  3. Local and global error analysis (corresponding to sec 2.1)
    1. definition of local error en
    2. proof that global pathwise error at step N is simply sum of en, n≤N
-/
import Mathlib

namespace EMRounding

open Finset

variable (x0 μ σ Δt : ℝ) (Z : ℕ → ℝ)

/-- exact ABM E-M: `hatXn = hatX(n-1) + μ Δt + σ √Δt Zn`. -/
noncomputable def emExact : ℕ → ℝ
  | 0 => x0
  | n + 1 => emExact n + μ * Δt + σ * (Real.sqrt Δt * Z (n + 1))

/-- The affine map phi (used in thm 2.1, see pdf) `Phi(v)n = x0 + μ n Δt + σ sum_{j=1}^n vj` -/
def phi (υ : ℕ → ℝ) (n : ℕ) : ℝ :=
  x0 + μ * (n * Δt) + σ * ∑ j ∈ Icc 1 n, υ j

/-- lemma: `hatXn = Φ(√Δt Z)` (used without name, thm 2.1) -/
theorem emExact_eq_phi (n : ℕ) :
    emExact x0 μ σ Δt Z n = phi x0 μ σ Δt (fun j => Real.sqrt Δt * Z j) n := by
  induction n with
  | zero => simp [emExact, phi]
  | succ n ih =>
    rw [emExact, ih]
    simp only [phi, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.cast_succ]
    ring

/-- defining local error (section 2.1) `en = tildeXn - ???` -/
noncomputable def localErr (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  X n - (X (n - 1) + μ * Δt + σ * (Real.sqrt Δt * Z n))

/-- corollary: global error is sum of local errors en (thm ???) -/
theorem eq_emExact_add_sum_localErr (X : ℕ → ℝ) (h0 : X 0 = x0) (n : ℕ) :
    X n = emExact x0 μ σ Δt Z n + ∑ j ∈ Icc 1 n, localErr μ σ Δt Z X j := by
  induction n with
  | zero => simp [emExact, h0]
  | succ n ih =>
    rw [emExact, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    simp only [localErr, Nat.add_sub_cancel] at ih ⊢
    linarith

end EMRounding
