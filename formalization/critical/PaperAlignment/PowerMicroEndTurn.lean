import PaperAlignment.PowerMicroPulse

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

theorem terminal_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {R : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R (rates.height φ β J) →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 →
      ∀ l : ℕ, 0 < l → ∀ p : UnitTorus × UnitTorus,
      Bound ν₀ l (fun z => physicalHeatSmoothedKernel (ratioCold (h.contact hj.le ht))
        ((h.contact hj.le ht).field z) p)
        (Arc.weight (Real.exp t) p.1 p.2*(C*Arc.Scale.price A l/(Real.exp t)^6)) := by
  obtain ⟨C,hC,hh⟩ := entries_ratio hc hz hmv hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with A hA hn s x h R hx hi hf j hj t ht hs l hl p
  have ho := observed_basis (s:=s) (x:=x) (j:=j) hx hi hf hj
  have hr : PointCut.BeforeRecord W φ m B J rates (s.sample x) j :=
    ⟨ho.1,ho.2.1,fun i h => ho.2.2 i (h.trans (Nat.lt_succ_self _))⟩
  have hg : j < (s.sample x).r.k ∧ t ∈ (s.sample x).r.arc j := by
    rw [← h.pulse_sample]
    exact ⟨hj,ht⟩
  have hp := hA (s.at_length x) hg.1 hr hg.2 (turn_begin s x hs) l hl
  rw [← h.pulse_sample] at hp
  refine tube_ratio (a:=h.contact hj.le ht) (S:=radiusTime t) (p:=p) (l:=l)
    (by have := Alarm.Mass.pos t; have := heatRatio_pos; positivity)
    (h.true_arc_time hj.le ht) ?_
  exact pulse_bound (h.pulse_actual hj.le ht hp) hl (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn l).le) (h.contact hj.le ht).field_meas p.1 p.2
end Critical.Shield.Method.Vary.Gauge.Room
end
