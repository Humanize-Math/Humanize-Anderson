import PaperAlignment.PowerMicroFresh

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
open private tube_ratio turn_begin from PaperAlignment.PowerSigmaTurnHead
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [HeatRatio]
variable {rates : Contact.Rates} {e : TailRange}

theorem total_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {R : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R (rates.height φ β J) →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 →
      ∀ p : UnitTorus × UnitTorus,
      Bound ν₀ (2*orderAt A) (fun z => physicalHeatSmoothedKernel (ratioCold (h.contact hj ht))
        ((h.contact hj ht).field z) p)
        (Arc.weight (Real.exp t) p.1 p.2*(C*Arc.Scale.price A (2*orderAt A)/(Real.exp t)^6)) := by
  obtain ⟨C,hC,hh⟩ := fresh_entries hc hz hmv hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with A hA hn s x h R hx hi hf j hj t ht hu hs p
  have hg : j ≤ (s.sample x).r.k ∧ t ∈ (s.sample x).r.arc j := by
    rw [← h.pulse_sample]
    exact ⟨hj,ht⟩
  have he : (s.sample x).r.logPoint (s.sample x).r.k = -β*A := final_radius (s.sample x)
  have hp := hA (s.at_length x) (s.valid hx) hi hf he hg.1 hg.2 hu (turn_begin s x hs)
    (fun i hi' ht' => actual_real (s:=s) (x:=x) hx ⟨hi',ht'⟩)
  rw [← h.pulse_sample] at hp
  let l := 2*orderAt A
  have hl : 0 < l := Nat.mul_pos (by decide : 0 < 2) (orderAt_pos s.pos)
  refine tube_ratio (a:=h.contact hj ht) (S:=radiusTime t) (p:=p) (l:=l)
    (by have := Alarm.Mass.pos t; have := heatRatio_pos; positivity)
    (h.true_arc_time hj ht) ?_
  exact pulse_bound (h.pulse_actual hj ht hp) hl (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn l).le) (h.contact hj ht).field_meas p.1 p.2
end Critical.Shield.Method.Vary.Gauge.Room
end
