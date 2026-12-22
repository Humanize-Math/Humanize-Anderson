import Critical.AnnulusPowerDamp

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


theorem convex16_mix (x y : ℂ) : ‖x+y‖^16 ≤ 2*‖x‖^16+33^16*‖y‖^16 := by
  rcases le_total (32*‖y‖) ‖x‖ with h | h
  · have hh : ‖x+y‖ ≤ (33/32)*‖x‖ := by linarith only [norm_add_le x y,h]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 16
    rw [mul_pow] at hp
    linarith only [hp,show 0 ≤ ‖x‖^16 by positivity,show 0 ≤ ‖y‖^16 by positivity]
  have hh : ‖x+y‖ ≤ 33*‖y‖ := by linarith only [norm_add_le x y,h]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 16).trans ?_
  rw [mul_pow]
  exact le_add_of_nonneg_left (by positivity)

variable (μ f g)

theorem mass16_mix : mass16 (f+g) ≤ 2*mass16 f+33^16*mass16 g := by
  unfold mass16
  have h₁ : Integrable (fun x => ‖f x‖^16) ν := ci (by fun_prop)
  have h₂ : Integrable (fun x => ‖g x‖^16) ν := ci (by fun_prop)
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  exact integral_mono (ci (by fun_prop)) ((h₁.const_mul _).add (h₂.const_mul _))
    (fun x => convex16_mix _ _)

local notation "μ₀" => (μ : Measure UnitTorus)

theorem osc16_integrable :
    Integrable (fun z => mass16 (translate z f - average μ f)) μ₀ := by
  have he : Integrable (fun p : UnitTorus × UnitTorus =>
      ‖f (p.2-p.1) - average μ f p.2‖^16) ((μ₀).prod ν) := ci (by fun_prop)
  exact he.integral_prod_left

theorem osc16_mix : osc16 μ (f+g) ≤ 2*osc16 μ f+33^16*osc16 μ g := by
  unfold osc16
  have h₁ := osc16_integrable μ f
  have h₂ := osc16_integrable μ g
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono (osc16_integrable _ _) ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  intro z
  have ht : translate z (f+g) = translate z f + translate z g := rfl
  change mass16 (translate z (f+g) - average μ (f+g)) ≤ _
  rw [ht,avg_add,add_sub_add_comm]
  exact mass16_mix _ _

end Critical.Shield.Spatial.Quartic
