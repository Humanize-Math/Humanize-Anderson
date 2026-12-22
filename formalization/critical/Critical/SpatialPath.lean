import Critical.ShortLocalPair

/-! A spatial consequence of the envelope argument in (T:path).
The exceptional increments may occur at different indices at different
points. The small nonlocal error is chosen after their total charge. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

def RMS (u : UnitTorusL2) (s A : ℝ) :=
  ∀ x : UnitTorus, (∫ y in Metric.ball x s, ‖u y‖^2 ∂ν) ≤ s^4*A

def Estimate (μ : Measure Z) (u : Z → UnitTorusL2) (τ β M : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ μ.real E ≤ Real.exp (-8*M) ∧
    ∀ z ∉ E, ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 8*Real.sqrt τ ∧
      RMS (u z) s₀ (Real.exp (β*M/200))

structure Path (U : ℕ → UnitTorus → ℝ) (m : ℕ) (A d H ε : ℝ) where
  penalty : ℕ → UnitTorus → ℝ
  positive : ∀ j < m, ∀ x, 0 ≤ penalty j x
  budget : ∀ x, ∑ j ∈ Finset.range m, penalty j x ≤ H
  top : ∀ x, U 0 x ≤ A
  step : ∀ j < m, ∀ T ≥ 0, (∀ x, U j x ≤ T) →
    ∀ x, U (j+1) x ≤ Real.exp (d + penalty j x) * U j x + ε*T

namespace Path
variable {U : ℕ → UnitTorus → ℝ} (p : Path U m A d H ε)

def charge (j : ℕ) (x : UnitTorus) := ∑ i ∈ Finset.range j, p.penalty i x

theorem charge_le {j : ℕ} (hj : j ≤ m) (x : UnitTorus) :
    p.charge j x ≤ H := by
  apply le_trans _ (p.budget x)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun i hi _ => p.positive i (Finset.mem_range.mp hi) x)

theorem charge_nonneg {j : ℕ} (hj : j ≤ m) (x : UnitTorus) : 0 ≤ p.charge j x :=
  Finset.sum_nonneg fun i hi => p.positive i ((Finset.mem_range.mp hi).trans_le hj) x

theorem grow (hd : 0 ≤ d) (hA : 0 ≤ A) (he : ε*Real.exp H ≤ Real.exp (2*d)-Real.exp d) :
    ∀ j ≤ m, ∀ x, U j x ≤ A * Real.exp (2*d*j + p.charge j x) := by
  intro j hj
  induction j with
  | zero => simpa [charge] using p.top
  | succ j ih =>
    have h₀ := ih (Nat.le_of_succ_le hj)
    have h₁ (x) : U j x ≤ A*Real.exp (2*d*j+H) :=
      (h₀ x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add_left (p.charge_le (Nat.le_of_succ_le hj) x) _)) hA)
    intro x
    have hh := p.step j hj (A*Real.exp (2*d*j+H)) (by positivity) h₁ x
    have hp := p.charge_nonneg hj x
    have hs : p.charge (j+1) x = p.charge j x + p.penalty j x :=
      Finset.sum_range_succ _ _
    have hl := he.trans (le_mul_of_one_le_right
      (show 0 ≤ Real.exp (2*d)-Real.exp d from sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by linarith only [hd]))) (Real.one_le_exp_iff.mpr hp))
    refine hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (h₀ x)
      (Real.exp_pos _).le) _).trans ?_)
    have hx := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A*Real.exp (2*d*j))
    rw [hs,Nat.cast_succ,show 2*d*((j:ℝ)+1) = 2*d*j + 2*d by ring]
    simp only [Real.exp_add]
    rw [hs,Real.exp_add] at hx
    linarith only [hx]

include p in
theorem final_bound (hd : 0 ≤ d) (hA : 0 ≤ A) (he : ε*Real.exp H ≤ Real.exp (2*d)-Real.exp d)
    (x : UnitTorus) : U m x ≤ A*Real.exp (2*d*m+H) :=
  (p.grow hd hA he _ le_rfl _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add_left (p.charge_le le_rfl _) _)) hA)

end Path

end Critical.Shield.Spatial
