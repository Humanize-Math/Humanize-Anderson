import Critical.TransitGateInput
import Critical.RollingMargin

/-! Use a scan with the very same terminal exponent strictly before its final time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gateSameScanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Gauge.scan_at_equal_rate {D : ℝ} (g : Gauge W φ m B L)
    (hy : y < -β*L)
    (h : ActivePoint φ W q m B D rates (record g.pos x))
    (hR : rates.height φ β D ≤ R/10) :
    Through (g.sample x) P y (R/50) := by
  obtain ⟨v,hn,h,_⟩ := h
  have ha : y < (g.sample x).r.logPoint (g.sample x).r.k := by rw [g.terminal];exact hy
  have hb : y ≤ (g.old x v).r.logPoint (g.old x v).r.k := by rw [g.old_terminal];exact hy.le
  refine Sync.through_inclusive (g.sync x v) ha hb ?_
  intro j hj t ht _
  have he : rates.height φ β D ≤ 5*(R/50) := by linarith only [hR]
  exact (h _ (Nat.lt_succ_of_le hj) t ht).le.trans
    (mul_le_mul_of_nonneg_right he (g.old x v).i.variance_pos.le)

namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem same_input {D w : ℝ} (hL : N ≤ L) (hl : L < 2*N)
    (hx : Trajectory.Body.Safe (β/2) J L x)
    (hw : 0 < w) (hc : |2*Real.pi^2/w-N| ≤ N/8)
    (hs : ActivePoint φ W q.half m.half B D rates (record (h.positive.trans_le hL) x))
    (hH : rates.height φ (β/2) D ≤ R/10) :
    ∃ ζ, GateAt W φ m.half B R (-β*N) ζ 0 L x ∧
      |Real.exp (-β*N)^2 * ζ| ≤ (9/20*R)*w := by
  let g := (h.have_gauges _ hL).some
  have hface (v : Gauge W φ m.half B L) : ∃ i, Face (v.sample x) (-β*N) i := by
    obtain ⟨i,hi⟩ := v.face hx (by linarith only [h.short]) hl.le
      (by linarith only [hL])
    rw [show -(β/2)*(2*N) = -β*N by ring] at hi
    exact ⟨i,hi⟩
  have hs' (v : Gauge W φ m.half B L) : Through (v.sample x) P (-β*N) (R/50) :=
    v.scan_at_equal_rate (by linarith only [mul_lt_mul_of_pos_left hl q.beta]) hs hH
  have hd (v : Gauge W φ m.half B L) : Through (v.sample x) P (-β*N) R := by
    intro i hi t ht ht'
    exact (hs' v i hi t ht ht').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,h.radius]) (v.sample x).i.variance_pos.le)
  refine ⟨g.meter L x (-β*N),fun v => ⟨hd v,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := hface v
    rw [v.agree g hi hx le_rfl rfl,sub_self,abs_zero]
  obtain ⟨i,hi⟩ := hface g
  obtain ⟨hf,he⟩ := g.meter_read g hx hi le_rfl rfl
  have hv := (g.sample x).i.variance_pos
  have hu := gate_variance hw hv (by linarith only [hL,h.positive] : N ≤ 2*L) g.pos.le hc
    (h.clock hL hx g)
  have hz := hs' g _ hf.bound _ hf.inside le_rfl
  have hb := h.scalm hL hx g (hd g) hf
  rw [← he,abs_sub_comm] at hb
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
  linarith only [hh,hz,mul_le_mul_of_nonneg_left hu (by linarith only [h.radius] : 0 ≤ R),
    mul_pos (by linarith only [h.radius] : 0 < R) hw]

end GateWindow
end Critical.Shield.Method.Vary
