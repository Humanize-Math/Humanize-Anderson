import Critical.TransitGatePhase
import Critical.TransitGateMate
import Critical.TransitGateEdge
import Critical.TransitGateActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateLinkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



structure GateLinks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop where
  step : β ≤ 10*q.δ
  small : 1/Real.sqrt N ≤ β/2/256
  charge : ∀ {a : Course (Space Ω) m}, a.i.length = N →
    a.Origin W φ (2+1) B → Screen.Near a.a (10*q.setup.δ) → priorSafe a P a.r.k →
    ∀ {j : ℕ}, Face a (a.r.logPoint a.r.k) j →
    |faceRead (supply P) (a.pre j) a.finalTime - m.terminalRead P a| ≤ Real.exp (-(β*N)/60)/16

theorem gate_links (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : β ≤ 10*q.δ) :
    ∀ᶠ N in atTop, GateLinks W φ m B N := by
  have ht := tendsto_inv_atTop_zero.comp (show Tendsto Real.sqrt atTop atTop by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [eventually_ge_atTop (r^2)] with t h
    exact Real.le_sqrt_of_sq_le h)
  filter_upwards [gate_edges W φ m (2+1) B, ht.eventually
    (ge_mem_nhds (show 0 < β/2/256 by have := q.beta; positivity))] with N h h'
  exact ⟨hd,by rwa [one_div],h⟩

private theorem close_symbol (g : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hs : 1/Real.sqrt M ≤ β/256) :
    Screen.Near (g.sample x).a β := by
  rw [← (g.rolling_sync g x le_rfl rfl).symbol]
  exact Reset.rolling_near g le_rfl hx hs

private theorem symbol_mono {d : RealAxis.HeatSymbol} (h : Screen.Near d (β/2))
    (hd : β ≤ 10*q.δ) (hp : 0 < β) :
    Screen.Near d (10*q.setup.δ) := by
  intro k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (massiveFrequency_pos zero_lt_one k).le)
    (h k)
  change 1 - 10*q.δ/64 ≤ 1 - β/2/64
  linarith only [hd,hp]

namespace GateLinks
variable (h : GateLinks W φ m B M)
include h

theorem compare_decay (g : Gauge W φ m.half B M) (hx : Trajectory.Body.Safe (β/2) J M x)
    (hc : GateMate a (g.sample x)) (ho : a.Origin W φ (2+1) B)
    (ht : a.r.logPoint a.r.k = t) (hs : priorSafe a P a.r.k) :
    |g.meter M x t - m.terminalRead P a| ≤ Real.exp (-(β*M)/60)/16 := by
  subst t
  obtain ⟨hj,hf,hg⟩ := hc.first (Half.steps ho)
  have hn := close_symbol g hx h.small
  rw [g.meter_face hx hg hn,← (hc.shared _ hj).2.2.2,final_square]
  exact h.charge (hc.cutoff ▸ g.at_length x) ho
    (by rw [hc.symbol];exact symbol_mono hn h.step q.beta) hs hf

theorem compare (g : Gauge W φ m.half B M) (hx : Trajectory.Body.Safe (β/2) J M x)
    (hc : GateMate a (g.sample x)) (ho : a.Origin W φ (2+1) B)
    (ht : a.r.logPoint a.r.k = t) (hs : priorSafe a P a.r.k) :
    |g.meter M x t - m.terminalRead P a| ≤ 1/16 := by
  have he : Real.exp (-(β*M)/60) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [mul_pos q.beta g.pos])
  exact (h.compare_decay g hx hc ho ht hs).trans (by linarith only [he])

theorem reading_decay (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hx : Trajectory.Body.Safe β J M x) (hh : Trajectory.Body.Safe (β/2) J M x)
    (hs : priorSafe (v.sample x) P (v.sample x).r.k) :
    |g.meter M x (-β*M) - v.mark x| ≤ Real.exp (-(β*M)/60)/16 := by
  rw [v.mark_terminal hx (close_symbol v hx (by linarith only [q.beta,h.small]))]
  exact h.compare_decay g hh (v.mate g x) (v.valid hx).origin (v.terminal x) hs

theorem reading (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hx : Trajectory.Body.Safe β J M x) (hh : Trajectory.Body.Safe (β/2) J M x)
    (hs : priorSafe (v.sample x) P (v.sample x).r.k) :
    |g.meter M x (-β*M) - v.mark x| ≤ 1/16 := by
  rw [v.mark_terminal hx (close_symbol v hx (by linarith only [q.beta,h.small]))]
  exact h.compare g hh (v.mate g x) (v.valid hx).origin (v.terminal x) hs

end GateLinks
end Critical.Shield.Method.Vary

