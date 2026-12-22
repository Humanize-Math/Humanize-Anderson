import PaperAlignment.ShapeFourthBound
import PaperAlignment.ShapeChordSignedSensor
import PaperAlignment.ShapeAlarmFourthFinal
import PaperAlignment.ShapeAlarmFourthProject

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segFourthSum : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return.Difference
theorem first_mean_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) {K : ℝ} (hc : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let d := shapeSensor hw f hu U
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ∀ a b Y, |a| ≤ root N^(-79:ℤ) → |b| ≤ K*(g^2)^2 → ‖Y‖ ≤ K/200*g^2 →
    d.rows.z 0 (1,a,b,Y) = 0 → ∀ x : Bloc,
    let v := translate Y (Tangent.Match.trial a b g x)
    ‖Tangent.Match.project (d.symbol 0 v) - x.2.2.2‖ + d.rows.F 0 v ≤
      N^(1/2000:ℝ)*g*(|x.1| * (g*N^(-1/50:ℝ))) + 1/20*expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
  obtain ⟨D,_,hd⟩ := sensor_signed W φ ψ m B J hu
  obtain ⟨C,R,_,_,hr⟩ := shape_flight_ready W φ ψ m B J hu
  filter_upwards [hd,hr,first_fourth W φ ψ m B J hu,first_project W φ ψ m B J hu,
    grows.eventually (eventually_ge_atTop (50:ℝ)), grows.eventually (eventually_ge_atTop K),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).eventually
      (eventually_ge_atTop (D+3))] with N h₀ hf h₁ h₂ ht hk hD
  intro A τ F r₀ w hw f U hp hq σ j h g d ha hv a b Y h₃ h₄ h₅ hz x v
  obtain ⟨_,hs⟩ := hf r₀.property h f hp ha
  have he : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  rw [he] at hs
  have hσ : 0 < σ := f.pos (Nat.zero_le _)
  have hn := zero_lt_one.trans f.positive
  obtain ⟨hm,hg,hy⟩ := h₁ hw f U hp ha hv
  have hF := fourth_combined hσ hs.positive ht hc hk (inverse_strength hp f hs.positive)
    hs.rate h₃ h₄ h₅ hD (h₀ hw f U hp ha hv) hm hg hy x
  have hP := h₂ hw f U hp hq ha hv a b Y hz x
  have hE : d.rows.F 0 v = firstFourth (d.symbol 0) σ v := by
    change Fourth.Thermal.limit (Fourth.Thermal.cut 0 (σ^2)) (σ^2) (d.symbol 0 v) = _
    simp only [Fourth.Thermal.cut,if_true,Fourth.Thermal.limit_zero,firstFourth]
  rw [hE,← Tangent.Origin.square hn,← div_eq_mul_inv]
  refine (add_le_add hP hF).trans ?_
  linarith only [expense_nonneg x.2.1 x.2.2.1 ‖x.2.2.2‖]
end ShapeGauges
end Critical.Shield.Method.Vary
end
