import Critical.ClockTimeDirection
import Critical.ClockTimeTerms
import Critical.ClockPhysicalMatrix

/-! Any face carrying the observation, including either side of an
insertion, lies inside the retained prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeInsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 65000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical
variable {scope : Course (Space Ω) m → Prop} {v : Visit (supply P) scope} {j : ℕ}

theorem inside_arc (r : v.Retained) (hj : j < v.p.r.k)
    (ht : t ∈ v.p.r.arc j) (hu : t ≤ r.logRadius (r.k+1)) :
    j ≤ r.k ∧ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := by
  rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left hj.le,min_eq_left hj] at ht
  rw [r.log_last] at hu
  have hh : j ≤ r.k := by
    by_contra! h
    have hc := r.next.trans_le (v.p.r.increasing h hj.le)
    exact (not_lt_of_ge (ht.1.trans hu))
      (Real.log_lt_log (Real.sqrt_pos.mpr v.positive) (Real.sqrt_lt_sqrt v.positive.le hc))
  refine ⟨hh,?_⟩
  rw [Visit.Retained.logRadius,if_pos hh,Visit.Retained.logRadius]
  refine ⟨ht.1,?_⟩
  split
  · exact ht.2
  · exact hu

theorem observed_on_arc (r : v.Retained) (he : v.p = s.sample x)
    (hv : ObservedRecord W φ q m 2 B J rates v.p v.j)
    (hj : j < (s.sample x).r.k) (ht : t ∈ (s.sample x).r.arc j)
    (hu : t ≤ r.logRadius (r.k+1)) :
    j ≤ r.k ∧ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) ∧
      s.observedMean x j t = fun k => TwoLoop.Physical.M r j k t := by
  rw [← he] at hj ht
  obtain ⟨hk,ha⟩ := inside_arc r hj ht hu
  refine ⟨hk,ha,?_⟩
  funext k
  rw [observedMean,← he,retained_field hv.1.origin r hk ha]
  rfl

end Gauge
end Critical.Shield.Method.Vary
