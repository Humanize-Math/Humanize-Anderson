import Critical.TransitGateInput
import Critical.TransitGateOutput
import Critical.TransitGateWave

/-! The terminal monitoring rule can also be started at the original
field. No displacement bound or mass derivative enters this direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateFlightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {D' ζ V E : ℝ}


open Trajectory.Chart

theorem GateWindow.flight {D : ℝ} (h : GateWindow W φ m B J R N) (hn : GateLinks W φ m B N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r)
    (hf : r.Follows p) (hL : N ≤ L) (hl : L < 2*N)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (w : Gauge W φ m B N) (hw : w.Works J R) (ha : 6*R ≤ A)
    (hx : Trajectory.Body.Safe β J N (p.node x p.n))
    (hu : ActivePoint φ W q.half.half m.half.half B D rates (record (h.positive.trans_le hL) x))
    (hH : rates.height φ (β/2/2) D ≤ R/10) :
    |reading (w.sample (p.node x p.n)) P R A| ≤ R := by
  have hleft := hs 0 hf.1 _ (left_mem_Icc.mpr (p.le _))
  rw [p.left,p.start,neg_neg,p.initial] at hleft
  have hright := hs (p.n-1) (by have := hf.1; omega) _ (right_mem_Icc.mpr (p.le _))
  rw [p.right,Nat.sub_add_cancel hf.1,p.stop,neg_neg] at hright
  have hv := (w.sample (p.node x p.n)).i.variance_pos
  have hc := hw.clock _ hx
  obtain ⟨z,hi,ht⟩ := h.input hL hl hleft hv hc hu hH
  have ht' : GateTarget β N R z := ⟨_,hv,hc,ht⟩
  have he : (p.n:ℝ)*(V*(N+1))+0 ≤ 1/8 :=
    by linarith only [hb.2.2 _ (hf.2.1 x).count]
  have ho := (h.rules ht' hl hr hb).forward hf hs hi (he.trans (by norm_num))
  exact h.output hn w hw ha hx hright ht ho he

end Critical.Shield.Method.Vary
