import Critical.TransitArcGreenQuiet
import Critical.TangentStartTape
import Critical.CollarAnnulus
import Critical.TransitHeatSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenHiddenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
open Metric
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain
variable {x : UnitTorus} {R r ρ : ℝ} {f : UV}


def coverRadius (s : Gauge W φ m B A) (ρ : ℝ) (i : ℕ) :=
  ρ + s.buffer + A^2/2*Real.sqrt (s.grid.t (i+1))

theorem bare_buffer (hw : A ≤ -w.1) :
    h.data.i.ε * φ.radius ≤ s.buffer := by
  rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hw)) φ.radius_nonneg).trans
    (le_max_left _ _)

theorem hidden_cover (hw : A ≤ -w.1)
    (hd : 8*m.dependency ≤ A) (hφ : 8*m.d.φ.radius ≤ A)
    (hj : j < s.grid.k) (ρ : ℝ) :
    h.hiddenRadius j ρ < coverRadius s ρ j := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have h₀ := s.pos
  have hb : 0 ≤ s.buffer := (mul_nonneg (Real.exp_pos _).le φ.radius_nonneg).trans
    (le_max_left _ _)
  let r := Real.sqrt (s.grid.t (j+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : m.padding φ h.data.i s.grid j ≤ s.buffer+r*m.d.φ.radius :=
    max_le ((h.bare_buffer hw).trans (le_add_of_nonneg_right
      (mul_nonneg hr.le m.d.φ.radius_nonneg))) (le_add_of_nonneg_left hb)
  have hc : m.cost s.grid (⌊A⌋₊:ℝ) (j+1) ≤ m.dependency*A*r :=
    (m.cost_bound s.grid s.rolling_good.2.1.1 j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le h₀.le) m.dependency_pos.le) hr.le)
  have ht : m.d.φ.radius + m.dependency*A < A^2/2 := by
    nlinarith only [hφ,mul_le_mul_of_nonneg_right hd h₀.le,
      mul_le_mul_of_nonneg_right ha h₀.le,h₀]
  change ρ + m.padding φ h.data.i s.grid j + m.cost s.grid (⌊A⌋₊:ℝ) (j+1) <
    ρ + s.buffer + A^2/2*r
  linarith only [hc,he,mul_lt_mul_of_pos_right ht hr]

theorem bare_inside (hw : A ≤ -w.1) :
    m.padding φ h.data.i s.grid 0 ≤ s.buffer :=
  max_le (h.bare_buffer hw) (le_max_right _ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
