import Critical.ClockObservedOperator
import Critical.ClockObservedAt
import Critical.ClockMeasuredRestrict

/-! The two entrance strips have different reference lengths. A
single observed endpoint can be charged at any smaller scale up to
a factor of two, retaining its exact physical time and finite part. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Trajectory (Rules)
end Gauge

open Trajectory (Rules)

def TimedTrees (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ {L Q M : ℝ} (s : Gauge W φ m B L) {x : State},
    N ≤ L → L ≤ 2*N → L ≤ Q → Q ≤ 2*L →
    Trajectory.Body.Safe β J L x → Through (s.sample x) P (-β*Q) R →
    M ≤ N → N ≤ 2*M →
    ∃ a : s.TreeData x r.K N r.δ, a.Aligned (-β*Q) rates J ∧ a.finish = -M/100

def SingleReading (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (C : ℝ) : Prop :=
  ∀ {L Q M : ℝ} (s : Gauge W φ m B L) {x : State},
    N ≤ L → L ≤ 2*N → L ≤ Q → Q ≤ 2*L →
    Trajectory.Body.Safe β J L x → Through (s.sample x) P (-β*Q) R →
    M ≤ N → N ≤ 2*M →
    ObservedAt x L M r.K r.δ C (-M/100)

variable {rates : Contact.Rates} {tail : TailRange}

theorem timed_reading (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (hβ : β ≤ 1) (R : ℝ) :
    ∃ K₀ C : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 →
      (∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) →
      (∀ᶠ N in atTop, TimedTrees W φ m B J R N r rates) →
      ∀ᶠ N in atTop, SingleReading W φ m B J R N r C := by
  obtain ⟨K₁,h₁⟩ := Trajectory.original_estimate φ (Seed.copy W 0)
  obtain ⟨C,K₂,h₂⟩ := Trajectory.finite_readings φ
  refine ⟨max 2 (max K₁ K₂),C,?_⟩
  intro r hk hd hg hm
  obtain ⟨hk₀,hk₁,hk₂⟩ := (show 2 ≤ r.K ∧ K₁ ≤ r.K ∧ K₂ ≤ r.K by
    simpa only [max_le_iff] using hk)
  have ht := (tendsto_rpow_neg_atTop r.power).const_mul r.K
  rw [mul_zero] at ht
  filter_upwards [hg,hm,Gauge.TreeData.operator h hb d hj r hd,h₁,h₂,
    ht.eventually (ge_mem_nhds zero_lt_one),Trajectory.operator_readings φ (Seed.copy W 0) J,
    eventually_ge_atTop (4:ℝ)] with N hG hM hO hf hc htime hv hn
  intro L Q M s x hl hu hq hq' hx ha hmn hnm
  obtain ⟨p,hp,ht⟩ := hM s hl hu hq hq' hx ha hmn hnm
  have hy := mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.beta)
    (by linarith only [hn,hl,hq] : 0 < Q)
  obtain ⟨e,he,ho,te⟩ := hO hl hu hx (hG.inward s hl hx) ha hy p hp
  have hlw := hf r.K hk₁ r.δ ⟨r.power,hd⟩ htime hl hβ hx he
    (hv hl hβ hx he r.basic.1 ⟨r.power,hd⟩ ho)
  have hm' := hc r.K hk₂ r.δ ⟨r.power,hd⟩ hl hβ hx he hlw
  have hn' : 1 ≤ N := by linarith only [hn]
  have hM' : 2 ≤ M := by linarith only [hn,hnm]
  have hM₀ : 0 < M := by linarith only [hM']
  have hs := (Trajectory.microscopic_time hn' (hl.trans_eq he.length.symm) hd hlw.times).2
  have ht' := Real.log_le_log (zero_lt_one.trans_le hn')
    (hnm.trans (by nlinarith only [hM'] : 2*M ≤ M^2))
  rw [Real.log_pow,Nat.cast_ofNat] at ht'
  refine ⟨e.adjust C,⟨he.length,he.clock,he.variance⟩,?_,rfl,te.trans ht⟩
  exact hm'.restrict (zero_le_one.trans r.basic.1) le_rfl hM₀ hmn r.power
    ((hs.trans ht').trans (mul_le_mul_of_nonneg_right hk₀
      (Real.log_nonneg (by linarith only [hM']))))

end Critical.Shield.Method.Vary
