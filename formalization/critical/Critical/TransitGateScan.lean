import Critical.TransitGateInput
import Critical.TransitGateOutput
import Critical.TransitGateTrace

/-! At the exact dyadic ratio the desired time may be a repeated
terminal face. Read the common first face and bound all later ones
by the jump inequality. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateScanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem closed_input {D w : ℝ} (hL : N ≤ L) (hl : L ≤ 2*N)
    (hx : Trajectory.Body.Safe (β/2) J L x)
    (hw : 0 < w) (hc : |2*Real.pi^2/w-N| ≤ N/8)
    (hs : ActivePoint φ W q.half.half m.half.half B D rates (record (h.positive.trans_le hL) x))
    (hH : rates.height φ (β/2/2) D ≤ R/10) :
    ∃ ζ, GateAt W φ m.half B R (-β*N) ζ 0 L x ∧
      |Real.exp (-β*N)^2 * ζ| ≤ (9/20*R)*w := by
  let g := (h.have_gauges _ hL).some
  have hface (v : Gauge W φ m.half B L) : ∃ i, Face (v.sample x) (-β*N) i := by
    obtain ⟨i,hi⟩ := v.face hx (by linarith only [h.short]) hl
      (by linarith only [hL])
    rw [show -(β/2)*(2*N) = -β*N by ring] at hi
    exact ⟨i,hi⟩
  have hb (v : Gauge W φ m.half B L) :
      ∀ j < (v.sample x).r.k, ∀ t ∈ (v.sample x).r.arc j,
        |heightAt (v.sample x) P j t| ≤ (R/10)*(v.sample x).i.variance :=
    fun j hj t ht => (v.scanned_before hs j hj t ht).le.trans
      (mul_le_mul_of_nonneg_right hH (v.sample x).i.variance_pos.le)
  have hd (v : Gauge W φ m.half B L) : Through (v.sample x) P (-β*N) R := by
    obtain ⟨S,hi⟩ := h.inward hL hx v
    have hu := open_to_through hi (Half.steps (v.valid hx).origin) (fun j hj t ht =>
      (hb v j hj t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [h.radius])
        (v.sample x).i.variance_pos.le))
    exact fun j hj t ht _ => hu.2 j hj t ht (ht.2.trans ((v.sample x).r.log_terminal _))
  refine ⟨g.meter L x (-β*N),fun v => ⟨hd v,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := hface v
    rw [v.agree g hi hx le_rfl rfl,sub_self,abs_zero]
  obtain ⟨i,hi⟩ := hface g
  obtain ⟨hf,he⟩ := g.meter_read g hx hi le_rfl rfl
  have hv := (g.sample x).i.variance_pos
  have hu := gate_variance hw hv (by linarith only [hL,h.positive] : N ≤ 2*L) g.pos.le hc
    (h.clock hL hx g)
  have hj : (g.sample x).r.firstFace (-β*N) < (g.sample x).r.k := by
    have hk := Half.steps (g.valid hx).origin
    have he := hf.inside.2.trans ((g.sample x).r.log_terminal _)
    have h₀ : (g.sample x).r.k-1+1 = (g.sample x).r.k := Nat.sub_add_cancel hk
    exact lt_of_le_of_lt ((g.sample x).r.first_le (j := (g.sample x).r.k-1)
      (by rw [h₀];exact he)) (Nat.sub_lt hk Nat.one_pos)
  have hz := hb g _ hj _ hf.inside
  have hb := h.scalm hL hx g (hd g) hf
  rw [← he,abs_sub_comm] at hb
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
  linarith only [hh,hz,mul_le_mul_of_nonneg_left hu (by linarith only [h.radius] : 0 ≤ R),
    mul_pos (by linarith only [h.radius] : 0 < R) hw]

end GateWindow
end Critical.Shield.Method.Vary
