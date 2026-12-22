import Critical.TransitArcHarmonics
import Critical.TransitArcLipschitz
import Critical.TransitArcCoordinate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance stripVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip Ray)
def rawStrip (N : ℝ) (w : Input) :=
  Meter.raw ν₀ N 0 (fun k => p.harmonic k w)

def stripReading (N : ℝ) (w : Input) := Meter.scaleReading N (p.rawStrip N w)

theorem rawStrip_lip (N : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (p.rawStrip N) {w | s.Room w} := by
  refine Meter.raw_harmonic (μ:=ν₀) (F:=fun w k => p.harmonic k w) N ?_
  intro k
  obtain ⟨C,hC,h₁⟩ := p.harmonic_bound k
  obtain ⟨K,hK,h₂⟩ := p.harmonic_square k
  exact ⟨C,hC,K,hK,fun w _ => ⟨p.harmonic_meas k w,h₁ w⟩,fun _ h _ g => h₂ h g⟩

theorem rawStrip_near (N : ℝ) (h : ∀ᶠ u in 𝓝 w, s.Room u) :
    NearLip (p.rawStrip N) w := by
  obtain ⟨K,hK⟩ := p.rawStrip_lip N
  refine ⟨K+1,by positivity,{u | s.Room u},h,fun u hu v hv => ?_⟩
  exact (hK.dist_le_mul u hu v hv).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

theorem strip_near {C D : ℝ} (h : ∀ᶠ u in 𝓝 w, s.Room u) (hn : 0 < N)
    (hc : Meter.Control D C) (hi : p.rawStrip N w ∈ interior (Meter.box D)) :
    NearLip (p.stripReading N) w :=
  hc.reading_near hn (p.rawStrip_near N h) hi

end Shot
end Gauge
end Critical.Shield.Method.Vary
