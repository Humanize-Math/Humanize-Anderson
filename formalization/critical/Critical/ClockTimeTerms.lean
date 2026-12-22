import Critical.ClockTimeVisit
import Critical.ClockTimeBudget

/-! Local connected estimates on the actual retained records.
All partition data, time choices and detector costs are constructed
separately. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeTermsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open TwoLoop.Quadrature

structure TreeEnvelope (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N C ω : ℝ)
    (rates : Contact.Rates) : Prop where
  bound : ∀ {L M : ℝ} (s : Gauge W φ m B L) (x : State),
    N ≤ L → L ≤ 2*N → M ≤ N → N ≤ 2*M → Trajectory.Body.Safe β J L x →
    ∀ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)) (r : v.Retained),
      v.p = s.sample x → ObservedRecord W φ q m 2 B J rates v.p v.j →
      -M/200 ≤ r.logRadius (r.k+1) →
      ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < -M/200 →
        TreeTerms r (Trajectory.Body.G x) j t
          (pairPrice N C ω (leftTime N L) (-M/200) t)
          (thirdPrice N C ω (leftTime N L) (-M/200) t)

variable {C D ω : ℝ}

theorem time_record (hx : Trajectory.Body.Safe β J L x)
    (hi : Inward (s.sample x) P R (rates.height φ β J))
    (ht : Through (s.sample x) P y R)
    {v : Visit (supply P) (fun _ : Course (Space Ω) m => True)}
    (he : v.p = s.sample x) (hy : v.p.r.logPoint (v.j+1) ≤ y) :
    ObservedRecord W φ q m 2 B J rates v.p v.j := by
  have ha : AdmissibleRecord W φ q m 2 B J v.p := by rw [he]; exact s.valid hx
  rw [← he] at hi ht
  have h₀ : withinCap v.p P (rates.height φ β J*v.p.i.variance) (v.j+1) := by
    intro k h₁ t h₂
    have hh := ht k (h₁.le.trans v.inside) t h₂
      (h₂.2.trans ((v.p.r.logPoint_mono h₁).trans hy))
    exact hh.trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [hi.gap,hi.large] : 5*R < rates.height φ β J) v.p.i.variance_pos)
  exact ⟨ha,hi.reliable.2 _ v.inside.le (fun k h₁ => h₀ k (Nat.lt_succ_of_lt h₁)),h₀⟩

theorem TreeEnvelope.timed (h : TreeEnvelope W φ m B J N C ω rates)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (hn : 1024 ≤ N)
    (hlog : ∀ {L M : ℝ}, N ≤ L → L ≤ 2*N → N ≤ 2*M → 20*Real.log L ≤ M/400)
    (hω : 0 < ω) (hω' : ω ≤ 1)
    (hc : 256 ≤ C) (hcap : capAmount rates φ β J ≤ C/2*ω)
    (hk : 2*(|rates.L| *(2*Real.pi)^2) ≤ C)
    (hD : 2*q.setup.loss.K+1 ≤ D)
    (a : Trajectory.Rules) (hd : a.δ ≤ ω/512)
    (hf : TrimBudget κ C D N a.K a.δ)
    (hg : Gain W φ m B J R (rates.height φ β J) N a) :
    TimedTrees W φ m B J R N a rates := by
  intro L Q M s x hl hu hq hQ hx ht hm hM
  have hi := hg.inward s hl hx
  obtain ⟨v,r,he,hy,h₀,h₁,hk'⟩ := timed_visit hb hβ (by linarith only [hn]) hl hu hq hQ
    hm hM (hlog hl hu hM) hx hi ht
  have hv := time_record hx hi ht he hy
  have hm' := h.bound s x hl hu hm hM hx v r he hv h₁
  have hG : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl]))))
  have hj : 0 < Real.sqrt (Trajectory.Body.G x).det := by
    linarith only [abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)]
  have hn' : (r.k:ℝ)+1 ≤ D*N := by
    linarith only [hk',mul_le_mul_of_nonneg_right hD (by linarith only [hn] : 0 ≤ N),
      mul_le_mul_of_nonneg_left hu q.setup.loss.pos.le,hn]
  obtain ⟨p,hp₀,hp₁,hp₂,hstart,hstop,hgap,hend⟩ := hf.timed hj
    (Trajectory.Body.cube x hx.matrix) hω hd hl hu hm hM h₀ h₁ hn'
  have hs : TreeSources p := by
    refine ⟨hp₁.le.trans h₁,hgap,?_⟩
    rw [hp₀,hp₁,hp₂]
    exact hm'
  exact ⟨⟨v,he,r,C,D,p,hs,hp₂.le.trans hω',hstart,hstop⟩,
    ⟨hy,by change _ ≤ C/2*p.ω; rwa [hp₂],hc,hk⟩,hend⟩

end Gauge
end Critical.Shield.Method.Vary
