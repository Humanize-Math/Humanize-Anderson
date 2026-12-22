import Critical.AnnulusFreeGradientJump
import Critical.TangentDuoHeatLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel Shot
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2

variable (h : s.Room w)

theorem jump_heatLine (a : Contact (ℕ → Ω) β) (k : ℕ) (z : ℕ → Ω)
    (u : D₁) (p : UnitTorus × UnitTorus) :
    ‖Reading.jump a z (h.jointRate (π₁) k z u) p‖ =
      a.S^3 * ‖h.heatLine a k z (normalPulse a) p u‖ := by
  let T := h.jointRate (π₁) k z u
  change _ = _ * ‖⟪a.G z (normalPulse a p.1), T (a.G z (normalPulse a p.2))⟫_ℂ‖
  have hh (x : UnitTorus) : normalPulse a x = ((a.base⁻¹:ℝ):ℂ) • Reading.pulse a x := rfl
  rw [hh,hh,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Reading.jump,norm_mul,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (by have := a.positive; positivity),
    Real.norm_of_nonneg (by have := a.base_pos; positivity)]
  unfold T
  ring

theorem heatLine_of_jump (a : Contact (ℕ → Ω) β) (k : ℕ) (z : ℕ → Ω)
    (hb : ∀ (u : D₁) (p : UnitTorus × UnitTorus),
      ‖Reading.jump a z (h.jointRate (π₁) k z u) p‖ ≤ A^3 * ‖u‖) (p : UnitTorus × UnitTorus) :
    ‖h.heatLine a k z (normalPulse a) p‖ ≤ A^3/a.S^3 := by
  have ha := a.positive
  have hA := s.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (a.S^3),← h.jump_heatLine]
  exact hb u p

end Room
end Gauge
end Critical.Shield.Method.Vary
