import Critical.ClockTimeBudget
import Critical.ClockTimeVisit

/-! Place the coupling observation at twice the logarithmic cap distance.
The left boundary layer is inside the logarithmic initial window,
and the right boundary is before the actual retained cutoff. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}



variable {L M : ℝ}

theorem TrimBudget.at_doubled_cap (h : TrimBudget i C D N K δ)
    (hj : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hω : 0 < ω) (hd : δ ≤ ω/512)
    {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1/100000000) (hlog' : 20*Real.log N ≤ b*N/2)
    (h₀ : r.logRadius 0 ≤ -N) (hy : -(3/2)*b*N ≤ r.logRadius (r.k+1))
    (hn : (r.k:ℝ)+1 ≤ D*N) :
    ∃ p : Trim r G i C D N K δ, p.l = leftTime N N ∧ p.u = -(3/2)*b*N ∧ p.ω = ω ∧
      Real.log N/200 ≤ p.time 0 + N ∧ p.time 0 + N ≤ Real.log N/32 ∧
      2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧ p.time p.n = -2*b*N := by
  have hN := h.unit.trans h.large
  have hl₀ := Real.log_nonneg hN
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hN)
  have he := mul_le_mul_of_nonneg_right hd hl₀
  have ha : r.logRadius 0 ≤ firstTime N N := by
    unfold firstTime
    linarith only [h₀,hl₀]
  have hb : δ*Real.log N ≤ ω*(firstTime N N-leftTime N N) := by
    unfold firstTime leftTime
    linarith only [he,mul_nonneg hω.le hl₀]
  have hf : δ*Real.log N ≤ ω*(-(3/2)*b*N- -2*b*N) := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (by linarith only [hN,hlog',hl₀] : Real.log N/512 ≤ -(3/2)*b*N- -2*b*N) hω.le]
  have hl' : firstTime N N ≤ -2*b*N := by
    unfold firstTime
    linarith only [hlog,hN,mul_le_mul_of_nonneg_right hb₁ (by linarith : 0 ≤ N)]
  have ht : -2*b*N - firstTime N N ≤ 4*N := by
    unfold firstTime
    linarith only [hN,hl₀,mul_nonneg hb₀.le (by linarith : 0 ≤ N)]
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := h.cut hj hG hω hb hf ha hl'
    (by linarith only [hy,hN,mul_nonneg hb₀.le (by linarith : 0 ≤ N)]) ht hn
  refine ⟨p,h₁,h₂,h₃,?_,?_,?_,h₅⟩
  · rw [h₄,firstTime]
    linarith only [hl₀]
  · rw [h₄,firstTime]
    linarith only [hl₀]
  rw [h₁,h₃,leftTime]
  linarith only [he,mul_le_mul_of_nonneg_left h₀ hω.le,mul_nonneg hω.le hl₀]

end Critical.TwoLoop.Physical
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance deepClockVisitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem cap_visit {s : Gauge W φ m B N} (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hn : 1024 ≤ N) (hlog : 20*Real.log N ≤ β*N/2)
    (hx : Trajectory.Body.Safe β J N x) (hi : Inward (s.sample x) P R A)
    (ht : Through (s.sample x) P (-β*N) R) :
    ∃ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)) (r : v.Retained),
      v.p = s.sample x ∧ v.p.r.logPoint (v.j+1) ≤ -β*N ∧
      r.logRadius 0 ≤ -N ∧ -(3/2)*β*N ≤ r.logRadius (r.k+1) ∧
      (r.k:ℝ) ≤ q.setup.loss.K*N := by
  let a := s.sample x
  have h₀ := s.log_first_le x hb
  have hu : 0 < N := by linarith
  have hn' : 0 < a.r.k := by
    by_contra! h
    have hh := s.terminal x
    change a.r.logPoint a.r.k = _ at hh
    rw [show a.r.k = 0 by omega] at hh
    change a.r.logPoint 0 ≤ -N at h₀
    linarith only [hh,h₀,mul_le_mul_of_nonneg_right hβ hu.le,hu]
  let j := a.r.k-1
  have hj : j < a.r.k := Nat.sub_lt hn' (by decide)
  have hj₁ : a.r.logPoint (j+1) = -β*N := by
    rw [show j+1=a.r.k by unfold j;omega]
    exact s.terminal x
  have hj₂ := hj₁.le
  have hprior : priorSafe a P j := by
    refine hi.reliable.2 j hj.le ?_
    intro k hk t ht'
    have hh := ht k (hk.le.trans hj.le) t ht'
      (ht'.2.trans ((a.r.logPoint_mono (Nat.succ_le_succ hk.le)).trans hj₂))
    exact hh.trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [hi.gap,hi.large] : 5*R < A) a.i.variance_pos)
  let v : Visit (supply P) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun k hk => (hprior k hk).safe⟩
  have hc : -(3/2)*β*N ≤ Real.log (Real.sqrt v.cut) := by
    have hh := cut_length v
    unfold cutPoint at hh
    change a.r.logPoint (j+1) - Real.log (Real.sqrt v.cut) = 20*Real.log (s.sample x).i.length at hh
    rw [s.at_length] at hh
    linarith only [hj₁,hh,hlog]
  have hv : Real.log (Real.sqrt a.τ) ≤ -N := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(s.sample x).r.start] at h₀
    exact h₀
  have he : a.τ ≤ v.cut := by
    apply le_of_not_gt
    intro h
    have hh := Real.log_lt_log (Real.sqrt_pos.mpr v.positive)
      (Real.sqrt_lt_sqrt v.positive.le h)
    linarith only [hh,hv,hc,mul_le_mul_of_nonneg_right hβ hu.le,hn]
  obtain ⟨r⟩ := v.retain (s.valid hx).origin.regular he
  refine ⟨v,r,rfl,hj₂,by rw [r.log_first]; exact hv,by rw [r.log_last]; exact hc,?_⟩
  exact (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans v.p.r.count

end Gauge
end Critical.Shield.Method.Vary
