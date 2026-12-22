import Critical.TransitGateRoute
import Critical.TransitGateFollow

/-! The two propagation estimates for a composite segment, with the
terminal insertion charged only at the two physical ends. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateRoutePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A c y t : ℝ}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


open Trajectory.Chart



variable {ρ : ℝ}

namespace GateRoute

variable {w : Gauge W φ m B N} {u : State} {n : ℕ}
    (a : GateRoute W φ m B J R N L V L N x u n)
    (h : GateWindow W φ m B J R N) (hn : GateLinks W φ m B N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hcost : (n:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32)
    (hL : N ≤ L) (hl : L ≤ 2*N)
    (hleft : Trajectory.Body.Safe (β/2) J L x) (hright : Trajectory.Body.Safe (β/2) J N u)
    (hw : w.Works J R) (hx : Trajectory.Body.Safe β J N u)
include a h hn hr hb hρ hβ hcost hL hl hleft hright hw hx

theorem upper (ht' : GateTarget β N R ζ)
    (hi : GateAt W φ m.half B R (-β*N) ζ 0 L x) :
    Descent.HeldAt W φ m B J R N L x (w.mark u) ρ := by
  have he : (n:ℝ)*(V*(N+1))+0 ≤ Real.exp (-ρ*N)/32 := by rwa [add_zero]
  have he' : Real.exp (-ρ*N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) h.positive.le)
  have he'' := he.trans (show Real.exp (-ρ*N)/32 ≤ 1/8 by linarith only [he'])
  have ho := a.up (h.rules_closed ht' hl hr hb) hi (he''.trans (by norm_num))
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
    have hz : g.meter L x (-β*N) = ζ := sub_eq_zero.mp
      (abs_nonpos_iff.mp (hi g).2)
    rw [hz,abs_sub_comm]
    rw [abs_sub_comm] at hd
    exact (abs_sub_le _ _ _).trans ((add_le_add hd (hv'.2.trans he)).trans
      (by linarith only [gate_decay_le q.beta hβ h.positive le_rfl,Real.exp_pos (-ρ*N)]))
  exact ⟨⟨hleft,fun g => (hg g).trans (by linarith only [he']),
      fun g => h.small ht' hL hl hleft g (hi g).1 ((hi g).2.trans zero_le_one)⟩,hg⟩

theorem lower (hd : w.Ridge J R A) (hu : |w.stopped R A u| ≤ 21/50*R) :
    Descent.HeldAt W φ m B J R N L x (w.mark u) ρ := by
  obtain ⟨ht,hp,hm⟩ := Gauge.target_of_small hw hd hx hu
  have he : GateAt W φ m.half B R (-β*N) (w.mark u) (Real.exp (-(β*N)/60)/16) N u := by
    intro g
    refine ⟨?_,hn.reading_decay w g hx hright hp⟩
    intro j hj t hmem hle
    exact (w.half_margin g le_rfl hm j hj t hmem hle).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.radius]) (g.sample u).i.variance_pos.le)
  have he' : Real.exp (-ρ*N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) h.positive.le)
  have hc : (n:ℝ)*(V*(N+1))+Real.exp (-(β*N)/60)/16 ≤ Real.exp (-ρ*N)/8 := by
    linarith only [hcost,gate_decay_le q.beta hβ h.positive le_rfl,Real.exp_pos (-ρ*N)]
  have he'' := hc.trans (show Real.exp (-ρ*N)/8 ≤ 1/8 by linarith only [he'])
  have hh := a.down (h.rules_closed ht hl hr hb) he (he''.trans (by norm_num))
  exact ⟨⟨hleft,fun g => (hh g).2.trans he'',fun g =>
    h.small ht hL hl hleft g (hh g).1 ((hh g).2.trans (he''.trans (by norm_num)))⟩,
    fun g => (hh g).2.trans hc⟩

end GateRoute
end Critical.Shield.Method.Vary
