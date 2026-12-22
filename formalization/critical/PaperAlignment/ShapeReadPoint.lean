import PaperAlignment.ShapeReadSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segPairedPoint : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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

open Tangent Gauge.Shot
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


open Tangent.Origin Tangent.Match Tangent.Match.ShapeSolve Tangent.Radii
open Outer.Start Outer.Modulation
variable {σ g t K C R a b M : ℝ} {Y : MatrixData}

open TwoLoop.Physical
open scoped ENNReal
theorem paired_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ C in atTop, ∀ K ≥ (0:ℝ), ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), (∀ X, U 0 X = 0) → w ∈ Plate β J A →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let d := shapeSensor hw f hu U
    h.Activation j (Real.exp (-β*A)) →
    ∀ (p : Tangent.Budget), p.C = C → p.g = g →
    ∀ a b Y, |a| ≤ root N^(-79:ℤ) → |b| ≤ K*(g^2)^2 → ‖Y‖ ≤ K/200*g^2 →
    ∀ x t, eLpNorm (d.sample 0 (ShapeSolve.test p a b Y x) t) 128 (d.law 0) ≤
      ENNReal.ofReal (p.C * Readings.size (g*N^(-1/50:ℝ)) x) := by
  obtain ⟨C₀,R,_,_,hr⟩ := shape_flight_ready W φ ψ m B J hu
  filter_upwards [eventually_ge_atTop (16*initialRate R)] with C hC K hk
  filter_upwards [hr,chord_zone W m B hu,grows.eventually (eventually_ge_atTop K)]
    with N hf hz ht
  intro A τ F r₀ w hw f U hU hp σ j h g d ha p hc hg a b Y h₁ h₂ h₃ x u
  obtain ⟨k,hs⟩ := hf r₀.property h f hp ha
  have he : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  rw [he] at hs
  have hσ : 0 < σ := f.pos (Nat.zero_le _)
  have hn := zero_lt_one.trans f.positive
  obtain ⟨ha',hb',hy'⟩ := small_compensation hs.positive (by linarith only [hs.big]) hk ht
    (inverse_strength hp f hs.positive) hs.rate h₁ h₂ h₃
  let X := ShapeSolve.test p a b Y x
  let v := directionAt σ g X
  have hcost := start_size p x hg hσ hs.positive (div_nonneg hs.positive.le (sq_nonneg _))
    ha' hb' hy' hC
  have hh := k.response_bound (hz h f ha) v X.1
  rw [k.time,he] at hh
  have hpaid := ((hh.less hcost) u.1 u.2).close
  rw [hc,← Tangent.Origin.square hn,← div_eq_mul_inv]
  let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
  let c := h.contact r.bound r.arc
  have hh' : d.sample 0 X u = Outer.Start.entry c (r.shapeResponse h φ ψ v X.1) u.1 u.2 := by
    funext z
    unfold d
    simp only [shapeSensor,shiftedMotion,hU,Pi.zero_apply,add_zero,min_eq_left (Nat.zero_le _)]
    rfl
  change eLpNorm (d.sample 0 X u) _ _ ≤ _
  have hd : d.law 0 = (ν₀).restrict (h.safe j) := by
    simp only [d,shapeSensor,min_eq_left (Nat.zero_le _)]
    rfl
  rw [hh',hd]
  exact hpaid

end ShapeGauges
end Critical.Shield.Method.Vary
end
