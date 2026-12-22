import PaperAlignment.VaryEndpointShadow
import Critical.AlarmHalfRepeat
import Critical.AlarmHalfDomain
import Critical.ContactAlarms
import Critical.SamplingRecord

/-! A selected record satisfies the short-test conditions, with
the same matrix and the same coarse law on the whole dyadic interval.
The bound at the primary mesh is transferred to every other mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointDyadicMarksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}



def Allowed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ)
    (N : ℝ) (p : Record.Point N 2) : Prop :=
  matrixCube p.G ((10*q.δ)/256) ∧ |p.i.y*Real.sqrt p.G.det/N-1| ≤ 2*β/1000 ∧
  Trajectory.Chart.RunsIn W φ (Half.Domain W φ m 2 B J A) (2+1) B N p.i p.c
    (p.i.y*Real.sqrt p.G.det/N-1) (matrixCube_of_upper p.symm p.cube)

theorem sample_allowed (m : Method q.setup) (r : Rules) (W : WhiteNoiseLaw
    (volume : Measure UnitTorus) (P : Measure Ω)) (φ : UnitTorusMollifier)
    (B J H : ℝ) :
    ∀ᶠ N in atTop, ∀ {A ξ R : ℝ} (g : Gauge W φ m B N) {x : State},
      5*R ≤ A → |ξ| ≤ H → β ≤ 1 →
      Balanced ξ r.accumulated r.δ N N x → Trajectory.Body.Safe β J N x →
      (∀ j ≤ (g.sample x).r.k, ∀ t ∈ (g.sample x).r.arc j,
        |heightAt (g.sample x) P j t| < 5*R*(g.sample x).i.variance) →
      Allowed W φ m B J A N (record g.pos x) := by
  have hc := relative_clock (show 0 < β/1000 by have := q.beta; positivity)
    (clockCost r.accumulated r.δ + H)
  filter_upwards [hc,((tendsto_const_nhds (x := 4*r.accumulated)).div_atTop
    (tendsto_id : Tendsto (fun n : ℝ => n) atTop atTop)).eventually
      (ge_mem_nhds (show (0:ℝ) < 10*q.δ/256 from by have := q.pos; positivity))]
    with N hN hsmall
  intro A ξ R g x hA hξ hb hbal hx hcap
  have hn := g.large
  have hr := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn] : 1 ≤ N)
    (neg_nonpos.mpr r.power.le)
  have hc := hbal.tuned.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le hr)
  have hd := abs_sub_le (deviation N x) ξ 0
  rw [sub_zero,sub_zero] at hd
  have ht := hN _ (hx.clock_lower hb (by linarith only [hn])) (hd.trans (add_le_add hc hξ))
  obtain ⟨hc,hg,hG⟩ := values g.pos x hx.toInside
  have hc' : |(record g.pos x).i.y * Real.sqrt (record g.pos x).G.det/N-1| ≤ β/1000 := by
    rw [hG,clock_eq _ _ hx.toInside]
    exact ht
  refine ⟨?_,by linarith only [hc',q.beta],?_⟩
  · rw [hG]
    exact cube x (hbal.matrix.trans hsmall)
  intro hi w
  refine ⟨?_,N,N,record g.pos x,w,g.start x,g.fits_at x,principal g.pos x hx hn,?_,?_,?_,?_⟩
  · exact Half.all_before (r₁ := g.mesh x) (fun j hj t hm =>
      (hcap j hj t hm).trans_le (mul_le_mul_of_nonneg_right hA (record g.pos x).i.variance_pos.le))
  · rw [hc,hg,record_scale]
    exact hx.bound
  · rw [record_length]
    linarith only [hc']
  · rw [record_length,hG]
    exact cube x hx.small
  · rw [record_length]

theorem selected_marks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (r : Rules) (B J H : ℝ) :
    ∀ᶠ j in atTop, ∀ {A T : ℝ} {k : ℕ} {f : VaryEndpoint.Frame} {b : MassBox φ}
      (p : Walk W m B f b k), p.Control J A H r → 5*b.B ≤ T → k ≤ j → j < f.i.last →
      ∀ z, (p.plan A).Safe z →
      ∃ w : Record.Box, coarse φ W j w = lawHomeo.symm (p.vertex z j) ∧
        Allowed W φ m B J T (scale j) (w.point j 2 (by norm_num)) := by
  filter_upwards [scale_tendsto.eventually (sample_allowed m r W φ B J H)] with j hallowed
  intro A T k f b p hp hT hj hl z hz
  let n := f.i.last-j
  have hn : n < f.i.last+1-k := by unfold n; omega
  have he : f.i.stopLength (n+1) = scale j := Batch.dyadic_index hl
  have hs := hp.stem (Nat.le_of_lt hn) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.le_of_lt hn)))
  obtain ⟨hb,hx,_⟩ := hp.land hn hs
  obtain ⟨ha,hr⟩ := hp.retained hn hs
  have hbound := (MeanPath.retained ha b.pos.1 (by linarith only [hp.wide,b.pos.1])
    hr (hz.2 (n+1) hn)).bound
  rw [p.at_step hn] at hbound
  let g := p.run.gauge n hn
  have hd : Allowed W φ m B J T (f.i.stopLength (n+1)) (record g.pos (p.state (n+1) z)) := by
    rw [← he] at hallowed
    exact hallowed g hT hp.clock (by linarith only [hp.beta]) hb hx hbound
  have hf : Allowed W φ m B J T (scale j) (record (scale_pos j) (p.state (n+1) z)) := by
    generalize hp' : p.state (n+1) z = y at hd ⊢
    exact (show ∀ {N : ℝ} (hN : 0 < N), N = scale j → Allowed W φ m B J T N (record hN y) →
        Allowed W φ m B J T (scale j) (record (scale_pos j) y) from
      by intro N hN hE hh; subst N; exact hh) g.pos he hd
  obtain ⟨w,hw,_⟩ := Record.Box.represent (j := j) (by norm_num : (0:ℝ) ≤ 2)
    (record (scale_pos j) (p.state (n+1) z)) 0 (by norm_num : |(0:ℝ)| ≤ 0)
  refine ⟨w,?_,hw.symm ▸ hf⟩
  rw [Walk.vertex,if_pos hl,Batch.dyadic_index hl,stateLaw,dif_pos (scale_pos j),
    copied_law,coarse,hw]

end Critical.Shield.Method.Vary.MatrixStart
