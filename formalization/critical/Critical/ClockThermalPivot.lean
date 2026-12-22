import Critical.ClockThermalCenter
import Critical.MeterBlock

/-! The center test at the actual observation scale, including the last
partial block after the schedule is stopped. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}


namespace Pivot

theorem thermal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N →
      ∀ {n : ℕ} {A c : ℝ} {w : Input} {s : Gauge W φ m B A} (z : Pivot C N) (ρ : State),
        z.hit ρ → ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → c ≤ 1/100 →
        (∀ (p : s.Shot (-N/100)) (h : s.Room w),
          ∃ U i u, p.thermalMotion h U ∧ p.Points h (direction (z.move ρ)) U (u*(z.series ρ).D i) ∧
            z.Read A (-N/100) i u) →
        s.CenterVelocity w (z.move ρ) N c := by
  filter_upwards [Gauge.center_velocity W φ m B (4*(1+C)),
    Gauge.center_safe W φ m J R hb hc,eventually_ge_atTop C] with N hv hs hC
  intro hh n A c w s z ρ he ha hn hA hw hc' hp
  have hN := (le_max_left N (n:ℝ)).trans hA.ge
  refine hv hN hc' hw (z.speed_bound ρ he hC hN) ?_
  intro p h
  obtain ⟨U,i,u,hm,hq,hr⟩ := hp p h
  exact ⟨hs hh ha hn hA hw p h,U,_,hm,hq,z.read_bound ρ he hr⟩

end Pivot
end Critical.Shield.Method.Vary
