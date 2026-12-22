import PaperAlignment.WaveCapped
import PaperAlignment.FiniteComplete
import Critical.ClockTimeActual

/-! Measured finite clock at the wave radius R=d² of the physical scheme. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance waveMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (Rules)
variable {rates : Contact.Rates} {tail : TailRange}

def AtWave (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ 0 < C ∧
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) {x : State},
      Trajectory.Body.Safe β J N x → Through (s.sample x) P (-β*N) R →
        ∃ j < (s.sample x).r.k, -2*β*N ∈ (s.sample x).r.arc j ∧
        1 ≤ s.observedClock x j (-2*β*N) ∧
        |couplingClock (s.observedClock x j (-2*β*N)) - 2*β*N -
          (couplingClock (Trajectory.Body.clock x) - N +
            Trajectory.paperCoefficient φ (Trajectory.Chart.entries (G x)))| ≤ C * N^(-δ)

theorem WaveClocks.measured (h : WaveClocks W φ m B J R) :
    AtWave W φ m B J R := by
  obtain ⟨r,K,δ,C,hδ,hd,hc⟩ := h
  refine ⟨δ,|C|+1,hδ,hd,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with N hu hn
  intro s x hx ht
  obtain ⟨⟨p,hp,he⟩,hr⟩ := hu s hx ht
  obtain ⟨i,hi,hi',hv⟩ := p.actual hx
  obtain ⟨hl,hp'⟩ := hr p hp
  rw [hv,he] at hl
  rw [Gauge.TreeData.clockDifference,hv,he,one_div,Real.log_inv,Real.log_exp,
    show -(-2*β*N) = 2*β*N by ring] at hp'
  rw [he] at hi'
  exact ⟨i,hi,hi',hl,hp'.trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self C]) (Real.rpow_nonneg hn.le (-δ)))⟩

theorem wave_family [StandardBorelSpace Ω] [Nonempty Ω]
    (g : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, AtWave W φ m B J R := by
  have h : Trajectory.Chart.ClockFamily W φ m B :=
    Trajectory.Chart.clock_family g hh hb hδ hu
  filter_upwards [h] with R hR
  filter_upwards [hR,eventually_ge_atTop (0:ℝ)] with J hJ hj
  obtain ⟨_,r,e,hp,hg⟩ := hJ
  exact (wave_clocks hp hb g hj hu hg).measured

end Critical.Shield.Method.Vary
