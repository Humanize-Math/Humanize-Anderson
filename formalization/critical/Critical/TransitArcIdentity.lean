import Critical.TransitArcStripReading
import Critical.SpatialTop
import Critical.FastCharged

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Shield LinearFlow
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

theorem identity_screen :
    Meter.screen a.S 0 = Screen.iso.L a.s := by
  rw [Meter.screen_eq a.positive (by norm_num),← a.corr_eq,Spatial.iso_eq]
  have he : Body.G (0,0,0) = 1 := by ext i j; simp [Body.G]
  congr 2

theorem fixed_reaction (h : Screen.Near a.a δ) (hd : δ ≤ 1) (z : Z) :
    Meter.reaction a.b a.S 0 z = a.fixedG z := by
  have hr := (a.fixed_spec h hd z).1
  have hv : IsDomainInverse (Meter.addBounded (a.b.A z) (Meter.screen a.S 0)) (a.fixedG z) := by
    rw [a.identity_screen]
    exact hr
  have he : ∃ T, IsDomainInverse (Meter.addBounded (a.b.A z) (Meter.screen a.S 0)) T := ⟨_,hv⟩
  rw [Meter.reaction,resolved,dif_pos he,he.choose_spec.unique hv]

end Critical.Trajectory.FirstContact.Contact
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance stripIdentityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open LinearFlow
namespace Shot
variable (p : s.Shot y)
local notation "θ₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum θ₀ 0
local notation "e" => torusOperatorMode 1


theorem harmonic_ordinary (h : s.Room w) (k : Grid 4) :
    p.harmonic k w = Meter.ordinary (h.contact p.bound p.arc).b θ₀ 0 k := by
  funext z
  rw [p.harmonic_eq k h,Meter.ordinary]
  exact congrArg (Meter.diagonal (e k) (α₀ k))
    ((h.contact p.bound p.arc).fixed_reaction h.near q.short z).symm

theorem strip_ordinary (h : s.Room w) (N : ℝ) :
    p.rawStrip N w = Meter.reading ν₀ N θ₀ (h.contact p.bound p.arc).b 0 := by
  unfold rawStrip Meter.reading
  rw [funext (p.harmonic_ordinary h)]

end Shot

/-- This is the post-insertion face. The first face meeting the same
time can still be separated from this one by a jump. -/
def Room.closing {x : State} (h : s.Room (-A,x,0)) :=
  h.contact (show s.grid.k ≤ s.grid.k from le_rfl) (s.grid.arc_left s.grid.k)

theorem Room.closing_time {x : State} (h : s.Room (-A,x,0)) :
    h.closing.S = s.acquisition := by
  change RealAxis.HeatSymbol.time (-s.grid.logPoint s.grid.k) = _
  rw [s.grid.logPoint_time,min_self]
  rfl

theorem Room.closing_reading {x : State} (h : s.Room (-A,x,0)) (N : ℝ) :
    Meter.reading ν₀ N h.closing.S h.closing.b 0 = s.readings N x 0 := by
  rw [h.closing_time,readings,h.finalPhase_eq]
  rfl

end Gauge
end Critical.Shield.Method.Vary
