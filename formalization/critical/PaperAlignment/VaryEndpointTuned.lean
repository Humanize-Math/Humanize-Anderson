import PaperAlignment.VaryEndpointVerified

/-! Read the determinant-normalized reciprocal and the full kinetic
matrix on the very same record as the approximation to the original law. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointDyadicTunedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def Tuned (r : Rules) (ξ N : ℝ) (p : Record.Point N 2) : Prop :=
  matrixCube p.G (4*r.accumulated/N) ∧
  |couplingClock (p.i.y*Real.sqrt p.G.det) - N - ξ| ≤
    clockCost r.accumulated r.δ * N^(-r.δ)

theorem record_tuned {ξ : ℝ} {x : State} (hN : 0 < N)
    (hb : Balanced ξ r.accumulated r.δ N N x) (hx : Inside N x) :
    Tuned r ξ N (record hN x) := by
  obtain ⟨_,_,hG⟩ := values hN x hx
  rw [Tuned,hG,clock_eq _ _ hx]
  exact ⟨cube x hb.matrix,hb.tuned⟩

theorem selected_tuned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (r : Rules) (B J H : ℝ) :
    ∀ᶠ j in atTop, ∀ {A T : ℝ} {k : ℕ} {f : VaryEndpoint.Frame} {b : MassBox φ}
      (p : Walk W m B f b k), p.Control J A H r → 5*b.B ≤ T → k ≤ j → j < f.i.last →
      ∀ z, (p.plan A).Safe z →
      ∃ w : Record.Box, coarse φ W j w = lawHomeo.symm (p.vertex z j) ∧
        Allowed W φ m B J T (scale j) (w.point j 2 (by norm_num)) ∧
        Tuned r (atOrigin f) (scale j) (w.point j 2 (by norm_num)) := by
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
  rw [he] at hb hx
  have ht := record_tuned (scale_pos j) hb hx.toInside
  refine ⟨w,?_,hw.symm ▸ hf,hw.symm ▸ ht⟩
  rw [Walk.vertex,if_pos hl,Batch.dyadic_index hl,stateLaw,dif_pos (scale_pos j),
    copied_law,coarse,hw]

end Critical.Shield.Method.Vary.MatrixStart
