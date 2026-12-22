import Critical.PivotSquare
import Critical.PivotLimit

/-! The derivative of the perturbed potential has a finite second
moment on the event used for the endpoint tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotFiniteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Gauge.Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)

theorem jet_square (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) (v : Input) :
    IntegrableOn (fun z => ‖h.jet v s.surface j z‖^2) (h.safe j) ν₀ := by
  obtain ⟨C,_,hf⟩ := s.input_square hj
  have he : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  exact he.integral (C := C) (hw.mono fun _ hu => hf hu h) v

theorem finite_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) (v : Input) :
    IntegrableOn (fun z => h.tangentJet j z v) (h.safe j) ν₀ := by
  refine Integrable.congr (f := h.jet v s.surface j) ?_ ((h.tangentJet_eq hw hj v).mono fun _ hz => hz.symm)
  have hh := h.jet_square hw hj v
  unfold IntegrableOn at hh
  refine (hh.add (integrable_const 1)).mono' (h.jet_meas hw hj v) (.of_forall fun z => ?_)
  change ‖h.jet v s.surface j z‖ ≤ ‖h.jet v s.surface j z‖^2 + 1
  nlinarith only [sq_nonneg (‖h.jet v s.surface j z‖-1)]

end Gauge.Room
end Critical.Shield.Method.Vary
