import Critical.ClockTimeFace
import Critical.ClockObservedMeasure

/-! Choose the visit in the actual mesh and retain the interval
through −M/200. Safety of all earlier alarms follows from the same
bound that controls the stopped observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeVisitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem log_first_le (s : Gauge W φ m B L) (x : State) (hb : 0 < B) :
    (s.sample x).r.logPoint 0 ≤ -L := by
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(s.sample x).r.start]
  have hτ : (s.sample x).τ ≤ (record s.pos x).i.ε^2 :=
    micro_sq_le (L:=2+1) (by norm_num) hb _
  have ht : 0 < (s.sample x).τ := (s.sample x).r.start ▸ (s.sample x).r.pos 0
  have he := Real.log_le_log (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hτ)
  rwa [record_scale,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he

theorem timed_visit {Q : ℝ} (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hn : 1024 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N) (hq : L ≤ Q) (hQ : Q ≤ 2*L)
    (hm : M ≤ N) (hM : N ≤ 2*M) (hlog : 20*Real.log L ≤ M/400)
    (hx : Trajectory.Body.Safe β J L x) (hi : Inward (s.sample x) P R A)
    (ht : Through (s.sample x) P (-β*Q) R) :
    ∃ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)) (r : v.Retained),
      v.p = s.sample x ∧ v.p.r.logPoint (v.j+1) ≤ -β*Q ∧
      r.logRadius 0 ≤ -L ∧ -M/200 ≤ r.logRadius (r.k+1) ∧
      (r.k:ℝ) ≤ q.setup.loss.K*L := by
  let a := s.sample x
  have h₀ := s.log_first_le x hb
  obtain ⟨j,hj,hj₁,hj₂⟩ := a.r.timed_face hβ hn hl hu hq hQ hm hM h₀ (s.terminal x)
  have hprior : priorSafe a P j := by
    refine hi.reliable.2 j hj.le ?_
    intro k hk t ht'
    have hh := ht k (hk.le.trans hj.le) t ht'
      (ht'.2.trans ((a.r.logPoint_mono (Nat.succ_le_succ hk.le)).trans hj₂))
    exact hh.trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [hi.gap,hi.large] : 5*R < A) a.i.variance_pos)
  let v : Visit (supply P) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun k hk => (hprior k hk).safe⟩
  have hc : -M/200 ≤ Real.log (Real.sqrt v.cut) := by
    have hh := cut_length v
    unfold cutPoint at hh
    change a.r.logPoint (j+1) - Real.log (Real.sqrt v.cut) = 20*Real.log (s.sample x).i.length at hh
    rw [s.at_length] at hh
    linarith only [hj₁,hh,hlog]
  have hv : Real.log (Real.sqrt a.τ) ≤ -L := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(s.sample x).r.start] at h₀
    exact h₀
  have he : a.τ ≤ v.cut := by
    apply le_of_not_gt
    intro h
    have hh := Real.log_lt_log (Real.sqrt_pos.mpr v.positive)
      (Real.sqrt_lt_sqrt v.positive.le h)
    linarith only [hh,hv,hc,hm,hl,hn]
  obtain ⟨r⟩ := v.retain (s.valid hx).origin.regular he
  refine ⟨v,r,rfl,hj₂,by rw [r.log_first]; exact hv,by rw [r.log_last]; exact hc,?_⟩
  exact (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans v.p.r.count

end Gauge
end Critical.Shield.Method.Vary
