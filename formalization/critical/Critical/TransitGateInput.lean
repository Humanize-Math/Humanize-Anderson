import Critical.TransitScanInitial
import Critical.TransitGateTip

/-! Initial data for the forward estimate come from the quarter-speed
test. The first face and its physical reading are independent of the mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateInputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Gauge.scanned_before {D : ℝ} (g : Gauge W φ m.half B L)
    (h : ActivePoint φ W q.half.half m.half.half B D rates (record g.pos x)) :
    ∀ j < (g.sample x).r.k, ∀ t ∈ (g.sample x).r.arc j,
      |heightAt (g.sample x) P j t| < rates.height φ (β/2/2) D * (g.sample x).i.variance := by
  obtain ⟨v,hn,h,_⟩ := h
  let d := record g.pos x
  let a := physical W φ m.half.half (2+1) B L d.i d.c
    (d.i.y*Real.sqrt d.G.det/d.i.length-1) (matrixCube_of_upper d.symm d.cube) hn v
  have hc : GateMate (g.sample x) a :=
    gate_mate W φ m.half _ _ _ hn (g.mesh x) v (by linarith only [g.pos])
  intro j hj' t ht
  rw [hc.shared_height hj',hc.cutoff]
  exact h _ (Nat.lt_succ_of_le (hc.shared _ hj').1) _ ((hc.shared _ hj').2.1 ht)

theorem Gauge.scanned_at {D : ℝ} (g : Gauge W φ m.half B L)
    (hL : L < 2*N)
    (h : ActivePoint φ W q.half.half m.half.half B D rates (record g.pos x)) :
    ∀ j ≤ (g.sample x).r.k, ∀ t ∈ (g.sample x).r.arc j, t ≤ -β*N →
      |heightAt (g.sample x) P j t| < rates.height φ (β/2/2) D * (g.sample x).i.variance := by
  intro j hj t ht ht'
  have hj' : j < (g.sample x).r.k := by
    refine lt_of_le_of_ne hj ?_
    rintro rfl
    have hu := ht.1.trans ht'
    rw [g.terminal] at hu
    linarith only [hu,mul_lt_mul_of_pos_left hL q.beta]
  exact g.scanned_before h j hj' t ht

namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem input {D w : ℝ} (hL : N ≤ L) (hl : L < 2*N)
    (hx : Trajectory.Body.Safe (β/2) J L x)
    (hw : 0 < w) (hc : |2*Real.pi^2/w-N| ≤ N/8)
    (hs : ActivePoint φ W q.half.half m.half.half B D rates (record (h.positive.trans_le hL) x))
    (hH : rates.height φ (β/2/2) D ≤ R/10) :
    ∃ ζ, GateAt W φ m.half B R (-β*N) ζ 0 L x ∧
      |Real.exp (-β*N)^2 * ζ| ≤ (9/20*R)*w := by
  let g := (h.have_gauges _ hL).some
  have hface (v : Gauge W φ m.half B L) : ∃ i, Face (v.sample x) (-β*N) i := by
    obtain ⟨i,hi⟩ := v.face hx (by linarith only [h.short]) hl.le
      (by linarith only [hL])
    rw [show -(β/2)*(2*N) = -β*N by ring] at hi
    exact ⟨i,hi⟩
  have hd (v : Gauge W φ m.half B L) : Through (v.sample x) P (-β*N) R := by
    intro i hi t ht ht'
    exact (v.scanned_at hl hs i hi t ht ht').le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,h.radius]) (v.sample x).i.variance_pos.le)
  refine ⟨g.meter L x (-β*N),fun v => ⟨hd v,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := hface v
    rw [v.agree g hi hx le_rfl rfl,sub_self,abs_zero]
  obtain ⟨i,hi⟩ := hface g
  obtain ⟨hf,he⟩ := g.meter_read g hx hi le_rfl rfl
  have hv := (g.sample x).i.variance_pos
  have hu := gate_variance hw hv (by linarith only [hL,h.positive] : N ≤ 2*L) g.pos.le hc
    (h.clock hL hx g)
  have hz := (g.scanned_at hl hs _ hf.bound _ hf.inside le_rfl).le.trans
    (mul_le_mul_of_nonneg_right hH hv.le)
  have hb := h.scalm hL hx g (hd g) hf
  rw [← he,abs_sub_comm] at hb
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
  linarith only [hh,hz,mul_le_mul_of_nonneg_left hu (by linarith only [h.radius] : 0 ≤ R),
    mul_pos (by linarith only [h.radius] : 0 < R) hw]

end GateWindow
end Critical.Shield.Method.Vary
