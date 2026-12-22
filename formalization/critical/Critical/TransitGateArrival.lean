import Critical.TransitGateScan

/-! The return scan fixes the ordinary reading at the lower end
within an exponentially small error. Both physical endpoints are
compared with the same transported pre-insertion reading. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateArrivalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {ρ : ℝ}

theorem GateWindow.arrival {D : ℝ} (h : GateWindow W φ m B J R N) (hn : GateLinks W φ m B N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hcost : ∀ n : ℕ, (n:ℝ) ≤ r.K*N^5 → (n:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32)
    (hf : r.Follows p) (hL : N ≤ L) (hl : L ≤ 2*N)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (w : Gauge W φ m B N) (hw : w.Works J R) (ha : 6*R ≤ A)
    (hx : Trajectory.Body.Safe β J N (p.node x p.n))
    (hu : ActivePoint φ W q.half.half m.half.half B D rates (record (h.positive.trans_le hL) x))
    (hH : rates.height φ (β/2/2) D ≤ R/10) :
    let z := p.node x p.n
    |reading (w.sample z) P R A| ≤ R ∧
      GateTip W φ m B J R N L x (w.mark z) ∧
      ∀ g : Gauge W φ m.half B L, |g.meter L x (-β*N)-w.mark z| ≤ Real.exp (-ρ*N)/8 := by
  intro u
  have hleft := hs 0 hf.1 _ (left_mem_Icc.mpr (p.le _))
  rw [p.left,p.start,neg_neg,p.initial] at hleft
  have hright := hs (p.n-1) (by have := hf.1; omega) _ (right_mem_Icc.mpr (p.le _))
  rw [p.right,Nat.sub_add_cancel hf.1,p.stop,neg_neg] at hright
  have hv := (w.sample (p.node x p.n)).i.variance_pos
  have hc := hw.clock _ hx
  obtain ⟨z,hi,ht⟩ := h.closed_input hL hl hleft hv hc hu hH
  have ht' : GateTarget β N R z := ⟨_,hv,hc,ht⟩
  have he : (p.n:ℝ)*(V*(N+1))+0 ≤ Real.exp (-ρ*N)/32 :=
    by rw [add_zero]; exact hcost _ (hf.2.1 x).count
  have he' : Real.exp (-ρ*N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) h.positive.le)
  have he'' := he.trans (show Real.exp (-ρ*N)/32 ≤ 1/8 by linarith only [he'])
  have ho := (h.rules_closed ht' hl hr hb).forward hf hs hi (he''.trans (by norm_num))
  let v := (h.have_gauges _ le_rfl).some
  have hv' := ho v
  have hb' := (w.mate v u).bounds (w.terminal u).le
    (h.small ht' le_rfl (by linarith only [h.positive]) hright v hv'.1
      (hv'.2.trans (he''.trans (by norm_num))))
  obtain ⟨S,hS⟩ := hw.inward _ hx
  have hp := (open_to_through hS (Half.steps (w.valid hx).origin) hb').1
  have hd := hn.reading_decay w v hx hright hp
  have hg (g : Gauge W φ m.half B L) :
      |g.meter L x (-β*N)-w.mark u| ≤ Real.exp (-ρ*N)/8 := by
    have hz : g.meter L x (-β*N) = z := sub_eq_zero.mp
      (abs_nonpos_iff.mp (hi g).2)
    rw [hz,abs_sub_comm]
    rw [abs_sub_comm] at hd
    exact (abs_sub_le _ _ _).trans ((add_le_add hd (hv'.2.trans he)).trans
      (by linarith only [gate_decay_le q.beta hβ h.positive le_rfl,Real.exp_pos (-ρ*N)]))
  exact ⟨h.output hn w hw ha hx hright ht ho he'',
    ⟨hleft,fun g => (hg g).trans (by linarith only [he']),
      fun g => h.small ht' hL hl hleft g (hi g).1 ((hi g).2.trans zero_le_one)⟩,hg⟩

end Critical.Shield.Method.Vary
