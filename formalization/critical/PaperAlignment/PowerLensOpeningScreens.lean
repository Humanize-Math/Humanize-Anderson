import PaperAlignment.PowerLensImmediateGenerate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulOpeningScreensulLensImmediateGenerate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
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
open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}
namespace Board
open Alarm.OffBall Alarm.Selection FlatBoard Tangent.Match

theorem SensorSetup.opening_screens {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {x : State} {s : Gauge W φ m B A} (d : Board s (-A,x,0) N θ M),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      d.SafeCost ∧ ∀ {i} (hi : i ≤ Tangent.Radii.count N A θ), d.Calibrated hi := by
  have hc' : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    motion_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hcal hs
  filter_upwards [hcal,ht.eventually hs] with J hcal hs
  filter_upwards [hcal,hs] with A hcal hs N θ M x s d hs₀' hrun
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hs₀'
  let h := d.room.self_of_nhds
  have hA := s.pos
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  specialize hs h hs₀' hrun
  have hu (j : ℕ) (h : j ≤ Tangent.Radii.count N A θ) :
      Real.log (Tangent.Radii.radius N A θ j) < -β*A := (d.radius_upper h).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hβ hA.le,hA])
  have hs₁ : d.SafeCost := by
    intro j h
    apply hs
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    have ht₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
    exact s.grid.first_le ((hu j h).le.trans (s.grid.first_spec ht₀ he.ge).2.2)
  refine ⟨hs₁,?_⟩
  intro i hi
  exact hcal h d.room hw hq' hrun (s.scheduled d.fit d.small hi) (hu i hi)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
