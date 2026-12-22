import Critical.TransitArcPinAnnulus
import Critical.TransitArcPinProduct

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinCovInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable (d : MotionData g U)

namespace Annuli
variable {d} {a : d.Annuli} {v : (ℕ → Ω) → Operator}


variable {X Y : (ℕ → Ω) → ℝ} {D₁ D₂ : (ℕ → Ω) → Operator →L[ℝ] ℝ}

theorem Evolves.product_rule (e : a.Evolves v M) (x : Sensor v X D₁)
    (y : Sensor v Y D₂) (hx : ∀ z, ‖D₁ z‖ ≤ K) (hy : ∀ z, ‖D₂ z‖ ≤ L) :
    cov ν₀ X (fun z => D₂ z (U z)) + cov ν₀ Y (fun z => D₁ z (U z)) = 0 := by
  obtain ⟨R,hR⟩ := x.bound
  obtain ⟨S,hS⟩ := y.bound
  have hscale (r : ℝ) (T : Operator →L[ℝ] ℝ) : ‖r • T‖ ≤ ‖r‖*‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (r • T) (by positivity) ?_
    intro Y
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  have hd (z) : ‖X z • D₂ z + Y z • D₁ z‖ ≤ |R| * L + |S| * K := by
    refine (norm_add_le (X z • D₂ z) (Y z • D₁ z)).trans (add_le_add ?_ ?_)
    · refine (hscale (X z) (D₂ z)).trans ?_
      exact mul_le_mul ((hR z).trans (le_abs_self _)) (hy z) (D₂ z).opNorm_nonneg (abs_nonneg _)
    refine (hscale (Y z) (D₁ z)).trans ?_
    exact mul_le_mul ((hS z).trans (le_abs_self _)) (hx z) (D₁ z).opNorm_nonneg (abs_nonneg _)
  have he := (e.cancel (x.times y) hd).2
  obtain ⟨hi,h₁⟩ := e.cancel x hx
  obtain ⟨hj,h₂⟩ := e.cancel y hy
  have h₃ : Integrable (fun z => X z * D₂ z (U z)) ν₀ :=
    hj.bdd_mul (x.measurable e.measured).aestronglyMeasurable ⟨R,hR⟩
  have h₄ : Integrable (fun z => Y z * D₁ z (U z)) ν₀ :=
    hi.bdd_mul (y.measurable e.measured).aestronglyMeasurable ⟨S,hS⟩
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at he
  rw [cov,cov,h₁,h₂,mul_zero,mul_zero,sub_zero,sub_zero,← integral_add h₃ h₄]
  exact he

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
