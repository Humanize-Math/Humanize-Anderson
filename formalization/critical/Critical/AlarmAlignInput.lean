import Critical.AlarmAlignLaid
import Critical.AlarmAlignGrid

/-! Initial data for continuation on the compact curve of displaced
records. It suffices to have reached the shooting midpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignInputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}


variable {p : Batch W φ m B r k} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

def Started (v : Chart) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B u J R : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ j, k ≤ j → j < i.last →
    let x := state j (v.record i (v.plan i).base j)
    Trajectory.Body.Safe β J (scale j) x ∧
      ∃ s : Gauge W φ m B (scale j), s.Standard ∧ s.AtBase R x

open Shooting MeanPath

theorem Reached.started (hh : p.Reached u J A f) (hgrid : p.Standard) (v : Chart)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k) :
    Started (p.mount f A v) W φ m B u J b.B k := by
  filter_upwards [(hh.mounted v hf hA hb ht hr).base_data,hh.starts hf hA hb ht hr,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)] with i hi hs hl
  intro j hj hj' x
  have hv := hj.trans_lt hj'
  obtain ⟨he,hx⟩ := hi hl hv j hj hj'
  refine ⟨hx,p.centerGauge i hl hv j hj hj',hgrid i hl hv j hj hj',?_⟩
  have he' : x = p.centerBody f A i hl hv j := he
  rw [he']
  exact hs hl hv j hj hj'

theorem Reached.laid (hh : p.Reached u J A f) (hgrid : p.Standard) (v : Chart)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k) :
    let a := p.mount f A (p.laid v)
    ContinuousData a u k ∧ Started a W φ m B u J b.B k :=
  ⟨(hh.mounted (p.laid v) hf hA hb ht hr).laid_continuous,
    hh.started hgrid (p.laid v) hf hA hb ht hr⟩

end Batch
end Critical.Shield.Method.Vary

