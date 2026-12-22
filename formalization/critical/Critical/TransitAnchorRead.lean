import Critical.TransitNeighbors
import Critical.TransitMark

/-! Identification at a complete dyadic edge. Both endpoints are
fixed by the physical state, including the determinant correction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitAnchorReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


open Trajectory.Chart

theorem interior_reading (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hs : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j)) :
    let v := p.installed f A z J
    let y := p.vertexState i x j
    v.matrixAt i x j = G y ∧
    ∀ e : TwoLoop.Endpoint, AtPoint e (scale j) y → v.Anchored i x j e := by
  intro v y
  have he : v.point j (v.record i x j) = Trajectory.Body.record (scale_pos j) y :=
    p.vertex_record f A z hi hj hl hs
  have hm : v.matrixAt i x j = G y := by
    rw [matrixAt,if_pos hl]
    change (v.point j (v.record i x j)).G = _
    rw [he]
    exact (values _ _ hs.toInside).2.2
  have hv : v.varianceAt i x j = y.2.1^2 := by
    rw [varianceAt,cutoffAt,if_pos hl]
    change (v.point j (v.record i x j)).g^2 = _
    rw [he,(values _ _ hs.toInside).2.1]
  have hc : v.clockAt i x j = clock y := by
    rw [clockAt,if_pos hl]
    change (v.point j (v.record i x j)).i.y *
      Real.sqrt (v.point j (v.record i x j)).G.det = _
    rw [he,clock_eq _ _ hs.toInside,(values _ _ hs.toInside).2.2]
    rfl
  refine ⟨hm,?_⟩
  intro e h
  refine ⟨by rw [h.length,lengthAt_eq,lengthAt,if_pos hl],?_,h.variance.trans hv.symm⟩
  have hy := h.clock.trans (hc.symm.trans (v.clockAt_eq i x j).symm)
  rw [hv,← h.variance,one_div,one_div,inv_inj] at hy
  exact mul_right_cancel₀ e.hq.ne' hy

theorem neighbors_adjacent (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 < i.last)
    (hs : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j))
    (ht : Trajectory.Body.Safe d.s.β J (scale (j+1)) (p.vertexState i x (j+1)))
    (h : Neighbors r (scale (j+1)) (scale j) (p.vertexState i x (j+1)) (p.vertexState i x j)) :
    (p.installed f A z J).Adjacent i x j r.K r.δ r.c := by
  obtain ⟨e,g,t,he,hg,me,mg,htime,hpart,hread⟩ := h
  obtain ⟨h₁,h₂⟩ := p.interior_reading f A z hi hj (Nat.lt_of_succ_lt hl) hs
  obtain ⟨h₃,h₄⟩ := p.interior_reading f A z hi (Nat.le_succ_of_le hj) hl ht
  exact ⟨e,g,t,h₂ e he,h₄ g hg,me,mg,htime,by rwa [h₁,h₃],by rwa [h₁,h₃]⟩


end Batch
end Critical.Shield.Method.Vary
