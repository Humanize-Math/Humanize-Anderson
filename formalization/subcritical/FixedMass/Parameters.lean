import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar parameters and exponential budgets from §1.2 of the manuscript. -/

open Filter Set
open scoped Topology

noncomputable section
namespace FixedMass

def lambdaCritical : ℝ := Real.sqrt 2 * Real.pi
def lambdaSpectral : ℝ := 2 * Real.pi / Real.sqrt 3
def sobolevSq : ℝ := 32 * Real.pi ^ 2 / 3
def discriminant (strength : ℝ) : ℝ := 1 - strength ^ 2 / lambdaCritical ^ 2
def beta (strength : ℝ) : ℝ := Real.sqrt (Real.sqrt (discriminant strength))
def varianceFlow (strength t : ℝ) : ℝ := strength ^ 2 / (1 - (strength ^ 2 / lambdaCritical ^ 2) * t)

def ldBudget (strength ν t : ℝ) : ℝ :=
  (1 - ν) * (sobolevSq / (2 * varianceFlow strength t))

def logCutoff (ε : ℝ) : ℝ := Real.log (1 / ε)
def coupling (strength ε : ℝ) : ℝ := strength / Real.sqrt (logCutoff ε)

theorem lambdaCritical_sq : lambdaCritical ^ 2 = 2 * Real.pi ^ 2 := by
  rw [lambdaCritical, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem lambdaSpectral_sq : lambdaSpectral ^ 2 = 4 * Real.pi ^ 2 / 3 := by
  rw [lambdaSpectral, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem discriminant_pos {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    0 < discriminant strength := by
  unfold discriminant
  have hp := Real.pi_pos
  have hs : strength ^ 2 < lambdaCritical ^ 2 := by nlinarith
  have hc : 0 < lambdaCritical ^ 2 := (sq_nonneg strength).trans_lt hs
  exact sub_pos.mpr ((div_lt_one hc).2 hs)

theorem beta_properties {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    0 < beta strength ∧ beta strength ≤ 1 ∧ beta strength ^ 4 = discriminant strength := by
  have hpos := discriminant_pos hstrength hcrit
  have hle : discriminant strength ≤ 1 := by
    unfold discriminant
    exact sub_le_self _ (by positivity)
  have hsq : beta strength ^ 2 = Real.sqrt (discriminant strength) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hf : beta strength ^ 4 = discriminant strength := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq, Real.sq_sqrt hpos.le]
  refine ⟨Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos), ?_, hf⟩
  apply Real.sqrt_le_iff.2
  have hs : Real.sqrt (discriminant strength) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using hle⟩
  exact ⟨by norm_num, by simpa using hs⟩

theorem varianceFlow_terminal {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    varianceFlow strength 1 / strength ^ 2 = (beta strength)⁻¹ ^ 4 := by
  have hd := discriminant_pos hstrength hcrit
  have hb := (beta_properties hstrength hcrit).2.2
  have hstrength' := ne_of_gt hstrength
  rw [varianceFlow, mul_one, ← discriminant, inv_pow, hb]
  field_simp
  ring

theorem energy_rate {strength t : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (ht : t ≤ 1) :
    sobolevSq / (2 * varianceFlow strength t) =
      16 * Real.pi ^ 2 / (3 * strength ^ 2) - 8 * t / 3 := by
  have hp := Real.pi_pos
  have hden : 0 < 1 - strength ^ 2 / lambdaCritical ^ 2 * t := by
    have h := discriminant_pos hstrength hcrit
    unfold discriminant at h
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ strength ^ 2 / lambdaCritical ^ 2 by positivity)]
  have hstrength' := ne_of_gt hstrength
  have hp' := ne_of_gt hp
  rw [varianceFlow, sobolevSq, lambdaCritical_sq] at *
  field_simp
  ring

theorem exists_comparison_budget {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    ∃ ν ∈ Ioo (0 : ℝ) 1, ∃ γ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      2 * (1 - t) + γ ≤ ldBudget strength ν t := by
  have hq : 0 < 16 * Real.pi ^ 2 / (3 * strength ^ 2) := by positivity
  let q := 16 * Real.pi ^ 2 / (3 * strength ^ 2)
  have hq' : 8 / 3 < q := by
    have hs : strength ^ 2 < lambdaCritical ^ 2 := by nlinarith
    rw [lambdaCritical_sq] at hs
    change (8 : ℝ) / 3 < 16 * Real.pi ^ 2 / (3 * strength ^ 2)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  let ν := (q - 8 / 3) / (2 * q)
  let γ := (q - 8 / 3) / 2
  have hν : 0 < ν := div_pos (sub_pos.mpr hq') (by positivity)
  have hνq : ν * q = γ := by dsimp [ν, γ]; field_simp; ring
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγq : q - 8 / 3 = 2 * γ := by dsimp [γ]; ring
  refine ⟨ν, ⟨hν, ?_⟩, γ, hγ, ?_⟩
  · dsimp [ν]; rw [div_lt_one (by positivity)]; linarith
  · intro t ht
    rw [ldBudget, energy_rate hstrength hcrit ht.2]
    change 2 * (1 - t) + γ ≤ (1 - ν) * (q - 8 * t / 3)
    nlinarith only [hγq, hνq, mul_nonneg hν.le ht.1, ht.2]

theorem exists_spectral_budget {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hspec : strength < lambdaSpectral) :
    ∃ ν ∈ Ioo (0 : ℝ) 1, ∃ γ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      4 * (1 - t) + γ < ldBudget strength ν t := by
  let q := 16 * Real.pi ^ 2 / (3 * strength ^ 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : 4 < q := by
    have hs : strength ^ 2 < lambdaSpectral ^ 2 := by nlinarith
    rw [lambdaSpectral_sq] at hs
    dsimp [q]; rw [lt_div_iff₀ (by positivity)]
    nlinarith
  let ν := (q - 4) / (2 * q)
  let γ := (q - 4) / 4
  have hν : 0 < ν := div_pos (sub_pos.mpr hq') (by positivity)
  have hνq : ν * q = 2 * γ := by dsimp [ν, γ]; field_simp; ring
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγq : q - 4 = 4 * γ := by dsimp [γ]; ring
  refine ⟨ν, ⟨hν, ?_⟩, γ, hγ, ?_⟩
  · dsimp [ν]; rw [div_lt_one (by positivity)]; linarith
  · intro t ht
    rw [ldBudget, energy_rate hstrength hcrit ht.2]
    change 4 * (1 - t) + γ < (1 - ν) * (q - 8 * t / 3)
    nlinarith only [hγq, hνq, hγ, mul_nonneg hν.le ht.1, ht.1]

theorem polynomial_exponential_budget {γ : ℝ} (hγ : 0 < γ) (p B : ℝ) :
    Tendsto (fun L : ℝ ↦ B * (L ^ p * Real.exp (-(γ * L)))) atTop (𝓝 0) := by
  have h : Tendsto (fun _ : ℝ ↦ B) atTop (𝓝 B) := tendsto_const_nhds
  have h' := h.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p γ hγ)
  simpa only [mul_zero, neg_mul] using h'

/-- In the low-coupling interval the same choice of parameters can meet
both budgets. -/
theorem exists_common_budget {strength : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) :
    ∃ ν ∈ Ioo (0 : ℝ) 1, ∃ γ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
      (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t) := by
  by_cases hs : strength < lambdaSpectral
  · obtain ⟨ν, hν, γ, hγ, hBudget⟩ := exists_spectral_budget hstrength hcrit hs
    exact ⟨ν, hν, γ, hγ, fun t ht ↦
      ⟨(show 2 * (1 - t) + γ ≤ 4 * (1 - t) + γ by linarith [ht.2]).trans
        (hBudget t ht).le, fun _ ↦ hBudget t ht⟩⟩
  · obtain ⟨ν, hν, γ, hγ, hBudget⟩ := exists_comparison_budget hstrength hcrit
    exact ⟨ν, hν, γ, hγ, fun t ht ↦ ⟨hBudget t ht, fun h ↦ False.elim (hs h)⟩⟩

end FixedMass
