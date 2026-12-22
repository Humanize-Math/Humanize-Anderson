import Critical.ClockTimePair
import Critical.ClockSingleTensor

/-! A single pair of tensor bounds supplies both the timed tests
and the interior tree estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical




structure TensorEnvelope (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N C ω : ℝ)
    (rates : Contact.Rates) : Prop where
  bound : ∀ {L M : ℝ} (s : Gauge W φ m B L) (x : State),
    N ≤ L → L ≤ 2*N → M ≤ N → N ≤ 2*M → Trajectory.Body.Safe β J L x →
    ∀ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)) (r : v.Retained),
      v.p = s.sample x → ObservedRecord W φ q m 2 B J rates v.p v.j →
      -M/200 ≤ r.logRadius (r.k+1) →
      ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < -M/200 →
        TensorTerms r (Trajectory.Body.G x) j t
          (pairPrice N C ω (leftTime N L) (-M/200) t)
          (thirdPrice N C ω (leftTime N L) (-M/200) t)


def TensorControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∃ C ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ 256 ≤ C ∧ capAmount rates φ β J ≤ C/2*ω ∧
    2*(|rates.L| *(2*Real.pi)^2) ≤ C ∧
    ∀ᶠ N in atTop, TensorEnvelope W φ m B J N C ω rates


theorem TensorControl.trees (h : TensorControl W φ m B J rates)
    (hp : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    TreeControl W φ m B J rates := by
  obtain ⟨C,ω,hω,hω',hc,hcap,hk,h⟩ := h
  refine ⟨C,ω,hω,hω',hc,hcap,hk,?_⟩
  filter_upwards [h,hp.single_tensor (scope:=fun _ => True) hb d,
    eventually_ge_atTop (1024:ℝ)] with N hm ht hn
  constructor
  intro L M s x hl hu hM hM' hx v r he hv hv' j hj t h₁ h₂
  have hh : v.p.i.length = L := by rw [he,s.at_length]
  have hG : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl]))))
  exact ht v (hl.trans_eq hh.symm) hv hω (by linarith only [hc]) (Trajectory.Body.symm x) hG
    (Trajectory.Body.cube x hx.matrix) j hj t h₁ (hm.bound s x hl hu hM hM' hx v r he hv hv' j hj t h₁ h₂)

end Gauge
end Critical.Shield.Method.Vary
