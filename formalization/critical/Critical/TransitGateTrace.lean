import Critical.TransitGateTip
import Critical.TransitGateWave

/-! A common error bound for the transported mean and the
pre-insertion comparison at either end of a full dyadic strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateTraceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {ρ : ℝ}

theorem gate_decay_le (hp : 0 < β) (hρ : ρ < β/120) (hN : 0 < N) (hl : N ≤ L) :
    Real.exp (-(β*L)/60) ≤ Real.exp (-ρ*N) := by
  rw [Real.exp_le_exp]
  linarith only [mul_lt_mul_of_pos_right hρ hN,mul_le_mul_of_nonneg_left hl hp.le,mul_pos hp hN]

theorem GateWindow.trace (h : GateWindow W φ m B J R N) (hn : GateLinks W φ m B N)
    (hr : GateRays W φ m B J R N r) (hb : GateBudget β N V r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hcost : ∀ n : ℕ, (n:ℝ) ≤ r.K*N^5 → (n:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32)
    (hf : r.Follows p) (hL : N ≤ L) (hl : L ≤ 2*N)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, GateState W φ m B J R L (-t) (p.piece x j t))
    (hw : w.Works J R) (hd : w.Ridge J R A) (hx : Trajectory.Body.Safe β J N (p.node x p.n))
    (hu : |w.stopped R A (p.node x p.n)| ≤ 21/50*R) :
    let ζ := w.mark (p.node x p.n)
    GateTip W φ m B J R N L x ζ ∧
      ∀ g : Gauge W φ m.half B L, |g.meter L x (-β*N)-ζ| ≤ Real.exp (-ρ*N)/8 := by
  intro ζ
  have hleft := (hs 0 hf.1 _ (left_mem_Icc.mpr (p.le _))).safe
  rw [p.left,p.start,neg_neg,p.initial] at hleft
  have hright := (hs (p.n-1) (by have := hf.1; omega) _ (right_mem_Icc.mpr (p.le _))).safe
  rw [p.right,Nat.sub_add_cancel hf.1,p.stop,neg_neg] at hright
  obtain ⟨ht,hp,hm⟩ := Gauge.target_of_small hw hd hx hu
  have he : GateAt W φ m.half B R (-β*N) (w.mark (p.node x p.n)) (Real.exp (-(β*N)/60)/16) N (p.node x p.n) := by
    intro g
    refine ⟨?_,hn.reading_decay w g hx hright hp⟩
    intro j hj t hmem hle
    exact (w.half_margin g le_rfl hm j hj t hmem hle).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.radius]) (g.sample (p.node x p.n)).i.variance_pos.le)
  have he' : Real.exp (-ρ*N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) h.positive.le)
  have hc : (p.n:ℝ)*(V*(N+1))+Real.exp (-(β*N)/60)/16 ≤ Real.exp (-ρ*N)/8 := by
    linarith only [hcost _ (hf.2.1 x).count,gate_decay_le q.beta hβ h.positive le_rfl,Real.exp_pos (-ρ*N)]
  have he'' := hc.trans (show Real.exp (-ρ*N)/8 ≤ 1/8 by linarith only [he'])
  have hh := (h.rules_closed ht hl hr hb).backward hf hs he (he''.trans (by norm_num))
  exact ⟨⟨hleft,fun g => (hh g).2.trans he'',fun g =>
    h.small ht hL hl hleft g (hh g).1 ((hh g).2.trans (he''.trans (by norm_num)))⟩,
    fun g => (hh g).2.trans hc⟩

theorem GateTip.link_decay (u : GateTip W φ m B J R N L x ζ)
    (hβ : ρ < β/120) (hN : 0 < N) (hl : N ≤ L)
    (h : GateLinks W φ m B L) (g : Gauge W φ m.half B L)
    (hp : |g.meter L x (-β*N)-ζ| ≤ Real.exp (-ρ*N)/8)
    (hc : GateMate a (g.sample x)) (ho : a.Origin W φ (2+1) B)
    (ht : a.r.logPoint a.r.k = -β*N) (hs : priorSafe a P a.r.k) :
    |ζ - m.terminalRead P a| ≤ Real.exp (-ρ*N)/4 := by
  rw [abs_sub_comm] at hp
  exact (abs_sub_le _ _ _).trans ((add_le_add hp (h.compare_decay g u.safe hc ho ht hs)).trans
    (by linarith only [gate_decay_le q.beta hβ hN hl,Real.exp_pos (-ρ*N)]))

end Critical.Shield.Method.Vary
