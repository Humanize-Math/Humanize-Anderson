import PaperAlignment.ShapeChordPolySigns
import PaperAlignment.ShapeChordPolyPlate
import PaperAlignment.ShapeReadTouch

/-! The two noise directions are priced uniformly on the whole
shape interval, independently of the selected initial gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyItemsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (allowance)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


open Tangent.Origin


open Outer Outer.Residual.Touch
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property

theorem start_fee (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ η : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (h : (F.pinned r₀).Room w) (f : Fit N A τ),
    w ∈ Plate β J A →
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let v := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) →
    SourceFee (segment φ ψ r₀.val r₀.property) η (Seed.copy W 0) h.data.i v h.data.g h.data.c
      (root N) (h.data.g*(stretch N A τ (-w.1))^2) := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (Room.segment_touch_costs W φ ψ η m hprof B (2*|J|) q.beta (by positivity) zero_lt_one)
  filter_upwards [eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B))] with N hn hx hx' hj hf
  intro A τ F r₀ w h f hp r σ j v ha
  have ht := kinetic_start h r (f.pos (Nat.zero_le _))
  let s := F.pinned r₀
  let α := h.data.g*(stretch N A τ (-w.1))^2
  have hL : -w.1 ≤ 2*A := by linarith only [(Plate.limits hp s.pos.le).2,f.positive,f.low]
  have hi : j < s.grid.k := Shot.initial_index f hu s
  obtain ⟨hg,hg',-⟩ := h.plate_strength hp f
  obtain ⟨hl,hh',-⟩ := h.plate_physical hp f hx hx' hj hf ht
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hα : amplitudeSq h.data.i (h.contact hi.le r.arc).S h.data.g = α^2 := by
    change amplitudeSq h.data.i v.S h.data.g = _
    rw [amplitudeSq,ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold α stretch
    field_simp
    ring
  have hα' : 0 ≤ α := mul_nonneg h.data.g_positive.le (sq_nonneg _)
  have hh := h₀ A (hn.trans f.low) r₀.property h hp.1 hL hg hg' hi r.arc ha hm hl hh' f.positive.le f.high
  simpa only [SourceFee,hα,Real.sqrt_sq hα',div_one] using hh

end ShapeGauges
end Critical.Shield.Method.Vary
end