import Critical.TransitSparseStages
import Critical.TransitSparseMarked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseIndexedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Spatial RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {i j : ℕ} {u r t : ℝ}


theorem indexed_channel {y : ℝ} (p : s.Shot y) (hs : Spatial.Small (2*Real.exp y)) :
    Channel h.indexed W (s.grid.firstFace y) (Real.exp y) A h.cube := by
  obtain ⟨hl,hu,_⟩ := Spatial.face_times (a:=h.indexed) (t:=y) (j:=s.grid.firstFace y) ⟨p.bound,p.arc⟩
  refine ⟨h.indexed_plan,s.step,p.bound,rfl,?_,hu,hs,Real.exp_pos _,
    h.indexed_base,(fun z => h.indexed_ready z p.bound (Real.exp_pos _)),?_⟩
  · exact (s.grid.first _ p.bound).trans hl
  · intro r t
    exact h.indexed_freeze p.bound hu

end Gauge.Room
end Critical.Shield.Method.Vary
