import PaperAlignment.PowerPeakResponse
import PaperAlignment.PowerPeakProbe
noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

variable {Y : ℕ → Contact (Space Ω) β} {X : ℕ → UnitTorus} {ξ : Coordinates 4}
  {ρ : ℕ → ℝ}
open MovingSlots (slotCorrection)
variable (a : MovingSlots v ρ Y τ)
include a

theorem cold_solution (ht : TalentiSharpSobolev4) (h : FlatLimit r)
    (s : TestingScale (windows v z)) (hr : ∀ n, (v n).p.Origin Wn φ L B)
    (p : Point.High.Probe (angle τ) ξ)
    (ha : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P)
    (hb : ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K) :
    Tendsto (fun n => response (Y n) (z n) (v n).time (X n) -
      ((r.track n).u 0 p.P : UnitTorusL2)) atTop (𝓝 0) := by
  have hx := a.inverse s hr r p.P
  rw [h.heat ht (angle_pos a.positive) p] at hx
  have hh := hx.sub (a.correct s.period hb)
  rw [sub_self] at hh
  unfold ApproxLift at ha hh
  simp only [map_zero,sub_zero] at hh
  have hc := (ha.norm.add hh.norm).const_mul β⁻¹
  rw [norm_zero,add_zero,mul_zero] at hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hc)
  exact response_bound (a.frozen n) (a.upper n) (r.track n) (X n) p.P

theorem cold_load (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (p : Point.High.Probe (angle τ) ξ)
    (ha : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P)
    (hb : ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K) :
    ApproxLift (windows v z) (fun n => loadVector (Y n) (v n).time (X n))
      (p.P + slotCorrection a.positive p.K) := by
  simpa only [adapted,sub_add_cancel] using ha.add (a.correct hp hb)


end Critical.Shield.Spatial.PulsePeak
end
