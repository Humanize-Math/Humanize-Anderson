import Critical.TransitGateLink
import Critical.TransitGateBarrier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateTipInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {w : Gauge W φ m B N} {ζ V : ℝ}

/-- The information at the original state needed for both choices
of final time on the first strip. -/
structure GateTip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L : ℝ) (x : State) (ζ : ℝ) : Prop where
  safe : Trajectory.Body.Safe (β/2) J L x
  price : ∀ g : Gauge W φ m.half B L, |g.meter L x (-β*N)-ζ| ≤ 1/8
  small : ∀ g : Gauge W φ m.half B L, ∀ i ≤ (g.sample x).r.k,
    ∀ t ∈ (g.sample x).r.arc i, t ≤ -β*N →
    |heightAt (g.sample x) P i t| ≤ (29/20*R)*(g.sample x).i.variance

theorem GateTip.link (u : GateTip W φ m B J R N L x ζ) (h : GateLinks W φ m B L)
    (g : Gauge W φ m.half B L) (hc : GateMate a (g.sample x))
    (ho : a.Origin W φ (2+1) B) (ht : a.r.logPoint a.r.k = -β*N)
    (hs : priorSafe a P a.r.k) :
    |ζ - m.terminalRead P a| ≤ 1/4 := by
  have hh := u.price g
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (h.compare g u.safe hc ho ht hs)).trans
    (by norm_num))

theorem GateWindow.tip (h : GateWindow W φ m B J R N) (hn : GateLinks W φ m B N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r)
    (hf : r.Follows p) (hL : N ≤ L) (hl : L < 2*N)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, GateState W φ m B J R L (-t) (p.piece x j t))
    (hw : w.Works J R) (hd : w.Ridge J R A) (hx : Trajectory.Body.Safe β J N (p.node x p.n))
    (hu : |w.stopped R A (p.node x p.n)| ≤ 21/50*R) :
    GateTip W φ m B J R N L x (w.mark (p.node x p.n)) := by
  have hleft := (hs 0 hf.1 _ (left_mem_Icc.mpr (p.le _))).safe
  rw [p.left,p.start,neg_neg,p.initial] at hleft
  have hright := (hs (p.n-1) (by have := hf.1; omega) _ (right_mem_Icc.mpr (p.le _))).safe
  rw [p.right,Nat.sub_add_cancel hf.1,p.stop,neg_neg] at hright
  obtain ⟨ht,hp,hm⟩ := Gauge.target_of_small hw hd hx hu
  have he : GateAt W φ m.half B R (-β*N) (w.mark (p.node x p.n)) (1/16) N (p.node x p.n) := by
    intro g
    refine ⟨?_,hn.reading w g hx hright hp⟩
    intro j hj t hmem hle
    exact (w.half_margin g le_rfl hm j hj t hmem hle).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.radius]) (g.sample (p.node x p.n)).i.variance_pos.le)
  have hc : (p.n:ℝ)*(V*(N+1))+1/16 ≤ 1/8 :=
    by linarith only [hb.2.2 _ (hf.2.1 x).count]
  have hh := (h.rules ht hl hr hb).backward hf hs he (hc.trans (by norm_num))
  exact ⟨hleft,fun g => (hh g).2.trans hc,fun g =>
    h.small ht hL hl.le hleft g (hh g).1 ((hh g).2.trans (hc.trans (by norm_num)))⟩

end Critical.Shield.Method.Vary

