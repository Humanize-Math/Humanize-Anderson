import PaperAlignment.ShapeChordZones
import PaperAlignment.ShapeChordUniform

/-! Initial data of a shape perturbation at the first face. The
constants are fixed before the shape parameter and the grid. -/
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

open TwoLoop.Return.FinitePart

structure ShapeFlight {A y : ℝ} {w : Input} {s : Gauge W φ m B A}
    (p : s.Shot y) (h : s.Room w) (ψ ρ : UnitTorusMollifier) (C R σ t : ℝ) : Prop where
  zones : p.Zones h C σ
  trial : Start.Trial (ν₁) (h.safe (s.grid.firstFace y)) (h.contact p.bound p.arc)
    (h.fresh φ) (h.earlier (s.grid.firstFace y)) R h.data.g (t^4)
  slope : Start.Source (ν₁) (h.safe (s.grid.firstFace y)) (h.contact p.bound p.arc)
    (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g) R h.data.g (t^4) (h.data.g/t^2)
  time : (h.contact p.bound p.arc).S = σ^2
  cutoff : Real.exp (-(A+2)) < h.data.i.ε
  payment : R*t^4 ≤ allowance β A
  cost : h.data.g^2*(t^4)^3 ≤ h.data.g/t^2
  unit : 1 ≤ t
  rate : 1/A ≤ h.data.g/t^2
  length : 1 ≤ A

theorem shape_flight_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C R : ℝ, 1 ≤ C ∧ C ≤ R ∧ ∀ᶠ N in atTop, ∀ {u : ℝ} (hu' : u ∈ Icc (0:ℝ) 1)
    {A θ : ℝ} {s : Gauge W (segment φ ψ u hu') m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → r.ShapeFlight h φ ψ C R σ (root N) ∧
      Small (root N) h.data.g (stretch N A θ (-w.1)) := by
  obtain ⟨C,hC,hc⟩ := shape_zone_uniform W m B hu
  obtain ⟨R,hR,hr⟩ := segment_uniform φ ψ (Seed.copy W 0) C
  obtain ⟨U,hU⟩ := eventually_atTop.mp (allowance_poly q.beta R 1)
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [hc,eventually_ge_atTop U,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop
    (Real.exp 1)),small_radii φ] with N h₁ hn hN hφ hJ h₅ h₆ h₇
  intro u hu' A θ s w h p hp r σ j ha
  have hz := h₁ h p ha
  obtain ⟨hg,hg',hg''⟩ := h.plate_strength hp p
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have hL₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have hL₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  have hL₃ := Charge.point_clear (segment φ ψ u hu') ((hφ.trans p.low).trans hp.1) h.data
  obtain ⟨hL₀,hL'⟩ := Plate.limits hp s.pos.le
  let v := h.contact r.bound r.arc
  let t := root N
  let ℓ := stretch N A θ (-w.1)
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [hL']
  have hσ : (h.data.i.ε*ℓ)^2 = v.S := by
    rw [ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hs₀ : Small t h.data.g ℓ :=
    Tangent.Origin.small p hL₀ hL' h₅ h₆ h.data.g_positive
      ((mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ s.pos).mp hg'))
  refine ⟨?_,hs₀⟩
  have he : v.S ≤ 1 := ht.le.trans (pow_le_one₀ hs.le (h₇ p).1)
  obtain ⟨h₈,h₉⟩ := stretch_ratios h.data.i.positive hs₀ (p.stretch_range hL₀ hL').1 hσ
  obtain ⟨hg₁,hg₂,hg₃⟩ := stretch_rates hs₀ s.pos hg
  obtain ⟨hh,hj⟩ := hr (E := h.safe j) hL₁ hL₂ hL₃ hs₀.positive
    (hg''.trans (by norm_num)) he h₈ hz.regular (zero_lt_one.trans_le hs₀.unit) h₉
  have hf := hC.trans hR
  have h₀ : 1/A ≤ h.data.g := hg₃.trans
    (div_le_self h.data.g_positive.le (one_le_pow₀ hs₀.unit))
  refine ⟨hz,⟨hz.regular.relax hR,he,hs₀.positive,one_le_pow₀ hs₀.unit,hg₁,hh hu',
    fun x => ((hz.before x).1.less h₀),fun x => ((hz.before x).2.less h₀),
    r.initial_bound h (r.stretch_center h hs₀ hf h₈ hJ hp)⟩,hj,ht,hi,
    stretch_weight p (zero_le_one.trans hf) ?_,hg₂,hs₀.unit,hg₃,p.positive.le.trans p.low⟩
  simpa only [pow_one] using hU A (hn.trans p.low)

end Critical.Shield.Method.Vary.Gauge.Shot
end