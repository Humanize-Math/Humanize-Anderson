import Critical.SpatialRestartFourthDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

theorem power_mix (x y : ℝ) : (x+y)^2 ≤ 5/4*x^2+5*y^2 := by
  linarith only [sq_nonneg (x/2-2*y)]

theorem convex_mix (x y : ℂ) : ‖x+y‖^4 ≤ 2*‖x‖^4+128*‖y‖^4 := by
  have hc := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (power_mix _ _)
  have he := (pow_le_pow_left₀ (sq_nonneg _) hc 2).trans (power_mix _ _)
  linarith only [he,show 0 ≤ ‖x‖^4 by positivity,show 0 ≤ ‖y‖^4 by positivity]

variable (μ f g)

theorem mass_mix : mass (f+g) ≤ 2*mass f+128*mass g := by
  unfold mass
  have h₁ : Integrable (fun x => ‖f x‖^4) ν := ci (by fun_prop)
  have h₂ : Integrable (fun x => ‖g x‖^4) ν := ci (by fun_prop)
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  exact integral_mono (ci (by fun_prop)) ((h₁.const_mul _).add (h₂.const_mul _))
    (fun x => convex_mix _ _)

local notation "μ₀" => (μ : Measure UnitTorus)

theorem osc_integrable :
    Integrable (fun z => mass (translate z f - average μ f)) μ₀ := by
  have he : Integrable (fun p : UnitTorus × UnitTorus =>
      ‖f (p.2-p.1) - average μ f p.2‖^4) ((μ₀).prod ν) := ci (by fun_prop)
  exact he.integral_prod_left

theorem osc_mix : osc μ (f+g) ≤ 2*osc μ f+128*osc μ g := by
  unfold osc
  have h₁ := osc_integrable μ f
  have h₂ := osc_integrable μ g
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono (osc_integrable _ _) ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  intro z
  have ht : translate z (f+g) = translate z f + translate z g := rfl
  change mass (translate z (f+g) - average μ (f+g)) ≤ _
  rw [ht,avg_add,add_sub_add_comm]
  exact mass_mix _ _

end Critical.Shield.Spatial.Quartic
