import PaperAlignment.ShapeAlarmCubicMatch
import PaperAlignment.ShapeChordSensor
import Critical.TangentThirdUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicFinal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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

open Cubic (System)
open scoped ComplexConjugate
open Outer Outer.Start Outer.Modulation Outer.Residual Outer.Residual.ThirdLocal
open Tangent.Cubic (triple_swap triple_tail FiniteSlot Price)
open TwoLoop.Physical
open Gauge.Shot (adjust shortAt sandwich remove_green channel_apply)
local notation "ν₁" => Seed.product P
variable {σ t C : ℝ}


open Tangent.Origin Gauge.Room Gauge.Shot Tangent.Match Tangent.Radii
open Tangent.Match.ShapeSolve (translate)

theorem first_cubic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) {K : ℝ} (hc : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A θ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A →
    let σ := Tangent.Radii.radius N A θ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let d := shapeSensor hw p hu U
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ a b Y, |a| ≤ root N^(-79:ℤ) → |b| ≤ K*(g^2)^2 → ‖Y‖ ≤ K/200*g^2 →
    ∀ x : Bloc, Price (σ^2) (N^(1/2000:ℝ)*g^3*Readings.size (g*N^(-1/50:ℝ)) x)
      (Cubic.third (ν₀) (d.slots 0 (translate Y (Tangent.Match.trial a b g x)))) := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)
  filter_upwards [shape_third_physical W φ ψ m hprof B J hu,
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*K+2)),
    ht.eventually (eventually_ge_atTop (41+96*shapeCost φ ψ)),
    ht.eventually (eventually_ge_atTop (20:ℝ)),
    short_exp (by norm_num : (0:ℝ) < 1/2)] with N h₀ hx hx' hC hα hα' he
  intro A θ F r₀ w hw p U hp σ j h g d ha hE a b Y h₁ h₂ hY x
  let s := F.pinned r₀
  let r := s.scheduled p hu (Nat.zero_le _)
  have hG : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := hG ▸ h.data.g_positive
  have hq : g^2*N ≤ 64 := by
    rw [← hG]
    exact (mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans
      ((le_div_iff₀ s.pos).mp (h.plate_strength hp p).2.1)
  have he' := ((he p.low).sq.widen (by decide : (-200:ℤ)+ -200 ≤ -240)).le
  rw [sq,← Real.exp_add,show -(1/2:ℝ)*A + -(1/2)*A = -A by ring] at he'
  have hs := Tangent.Origin.small p (Plate.limits hp s.pos.le).1
    (Plate.limits hp s.pos.le).2 (by linarith only [hx]) hx' hg hq
  have hr := (h₀ hw p hp ha hE).initial hw (by linarith only [hx]) he' hs
    (inverse_strength hp p hg) hc hC h₁ h₂ hY hα hα' x
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hy : (h.contact r.bound r.arc).S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hσ]
  rw [← Tangent.Origin.square (zero_lt_one.trans p.positive),← hy]
  simp only [d,shapeSensor,shapeTable,Nat.zero_min]
  exact hr

end ShapeGauges
end Critical.Shield.Method.Vary
end
