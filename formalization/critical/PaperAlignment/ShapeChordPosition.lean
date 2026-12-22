import PaperAlignment.ShapeChordPaired
import Critical.TangentStartMatterReady
import PaperAlignment.ShapeSegment

/-! The 128th moment on the actual first face, uniform in the grid
and the physical point, for any fixed anchor and pair of endpoint
mollifiers. No trial estimate is postulated. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

theorem signed_first_face (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ ρ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W ρ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) →
    Start.Test (ν₁) (h.safe j) (h.contact r.bound r.arc)
      (fun z => -shapeSource φ ψ (Seed.copy W 0) h.data.i h.data.g z)
      (C*(h.data.g*N^(-1/50:ℝ))) := by
  obtain ⟨d⟩ := jet_split ρ
  obtain ⟨L,R,hL,hR,hr⟩ := flight_ready W ρ m B J hu d
  obtain ⟨U,hU,hs⟩ := shape_test φ ψ (Seed.copy W 0) R
  have hR' := zero_lt_one.trans_le (hL.trans hR)
  have hU' := hR'.trans_le hU
  have hh := shiftPrice_nn hR'.le
  refine ⟨pairPrice R U,by unfold pairPrice; positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(max φ.radius ψ.radius+3))] with N hf hN hφ
  intro A θ s w h p hp r σ j ha
  obtain ⟨a,hs₀⟩ := hf h p hp ha
  obtain ⟨_,_,hg⟩ := h.plate_strength hp p
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have hL₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have hL₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  let μ := TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  have hL₃ := Charge.point_clear μ ((hφ.trans p.low).trans hp.1) h.data
  obtain ⟨hL₀,hL'⟩ := Plate.limits hp s.pos.le
  let ℓ := stretch N A θ (-w.1)
  have hσ : (h.data.i.ε*ℓ)^2 = (h.contact r.bound r.arc).S := by
    rw [a.time,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  obtain ⟨h₈,h₉⟩ := stretch_ratios h.data.i.positive hs₀ (p.stretch_range hL₀ hL').1 hσ
  have he := hs hL₁ hL₂ hL₃ (hg.trans (by norm_num)) h₈
    (zero_lt_one.trans_le hs₀.unit) h₉ a.cost a.trial
  rw [div_eq_mul_inv,Tangent.Origin.square (zero_lt_one.trans p.positive)] at he
  exact he

end Critical.Shield.Method.Vary.Gauge.Shot
end