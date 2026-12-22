import PaperAlignment.PowerMicroClosure
import PaperAlignment.PowerMicroEndTurn
import Critical.TangentFlowPulsePrice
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
variable [HeatRatio]
variable {rates : Contact.Rates} {e : TailRange}

theorem fresh_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = A → ∀ {R : ℝ},
      AdmissibleRecord W φ q m 2 B J a → Inward a P R (rates.height φ β J) →
      Through a P (-β*A) R → a.r.logPoint a.r.k = -β*A →
      ∀ {j : ℕ} (hj : j ≤ a.r.k) {t : ℝ}, t ∈ a.r.arc j → t ≤ -β*A →
      a.r.logPoint 0 ≤ t-Real.log thermalSpan/2 →
      (∀ i, i ≤ a.r.k → t ∈ a.r.arc i → ∀ z f, unitTorusL2Conjugation (courseField a i t z f) =
        courseField a i t z (unitTorusL2Conjugation f)) →
      Arc.Entries (supply P) (2*orderAt A)
        (show 0 < radiusTime t*heatRatio by have := Alarm.Mass.pos t; have := heatRatio_pos; positivity)
        (Real.exp t) (courseField a j t) (C*Arc.Scale.price A (2*orderAt A)) := by
  obtain ⟨C,hC,hh⟩ := entries_ratio hc hz hmv hm
  obtain ⟨D,hD,hd⟩ := PointCut.pulse_lower heatRatio_pos W φ m (2+1) B hm
  refine ⟨4*(C+D),by positivity,?_⟩
  filter_upwards [hh,hd,pressure_cap,eventually_ge_atTop (1:ℝ)] with A hA hl hs hn a ha R hx hi hf he j hj t ht hu hw hr
  have hh : Face a (-β*A) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← he]
    exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
  have hu' := (hf.near (by linarith only [hi.large]) hi.gap hh).1
  have hpre := hi.reliable.2 _ hh.bound hu'
  have hn' := Nat.mul_pos (by decide : 0 < 2) (orderAt_pos (zero_lt_one.trans_le hn))
  refine closed_entries hx hmv hj ht (hu.trans_eq he.symm) hw hr hn' hn hs hC.le hD ?_ _ rfl ?_
  · intro i hi'
    exact hl hx.origin ha i hi' (fun l h => hpre l (h.trans_le hi')) 8
  intro i hi' hti
  have ho : PointCut.BeforeRecord W φ m B J rates a i :=
    ⟨hx,fun l h => hpre l (h.trans hi'),fun l h => hu' l (h.trans hi')⟩
  exact hA ha hi' ho hti hw _ hn'
end Critical.Shield.Method.Vary.Gauge.Room
end
