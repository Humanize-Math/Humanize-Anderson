import Critical.PivotParameter

/-! A quadratic modulus in operator norm for the full input of
a fixed stage. The constant may depend on the cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem input_square (s : Gauge W φ m B A) (hj : j ≤ s.grid.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, s.Room w → s.Room u →
    Integrable (fun z => ‖s.potentialAt j w z - s.potentialAt j u z‖^2) ν₀ ∧
    (∫ z, ‖s.potentialAt j w z - s.potentialAt j u z‖^2 ∂ν₀) ≤ C*dist w u ^ 2 := by
  obtain ⟨K,hK,hs⟩ := s.start_square
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  refine ⟨C^2*K,mul_nonneg (sq_nonneg _) hK,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  have he (z) : ‖s.potentialAt j w z - s.potentialAt j u z‖^2 ≤ C^2*D z^2 := by
    rw [h.potential,g.potential,← mul_pow]
    have h₀ := dist_nonneg.trans (hv z).1
    have h₁ (i k) := (h.matrix_dist g i k).trans (hv z).1
    have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ C*D z :=
      hc (restore W z) h.cube g.cube h.source g.source rfl rfl
        (h.stages hj _) (g.stages hj _) h₀ h₁ (hv z).2
    exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have hI : Integrable (fun z => ‖s.potentialAt j w z - s.potentialAt j u z‖^2) ν₀ := by
    refine (hi.const_mul (C^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((((s.potential_meas j w).sub (s.potential_meas j u)).norm.measurable).pow_const
        2).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z
  refine ⟨hI,(integral_mono hI (hi.const_mul (C^2)) he).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

end Gauge
end Critical.Shield.Method.Vary
