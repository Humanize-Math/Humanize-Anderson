import PaperAlignment.ShapeChordFirstResidual
import PaperAlignment.ShapeChordFirstMode

/-! Uniform O(g²) pure shape kinetic direction at the first radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstKineticOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000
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

theorem first_kinetic_error {g x : ℝ} (hx : 1 ≤ x) (hg : 1 ≤ (2*g)*x^50) :
    x^(-104:ℤ) ≤ 4*g^2 := by
  have hp := zero_lt_one.trans_le hx
  have he : 1 ≤ 4*g^2*x^100 := (one_le_pow₀ (n:=2) hg).trans_eq (by ring)
  rw [show (-104:ℤ) = -((104:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,
    ← one_div,div_le_iff₀ (by positivity)]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity))

theorem first_kinetic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ‖T.z 0 (1,0,0,0)‖ ≤ C*w.2.1.2.1^2 := by
  obtain ⟨C,hC,hc⟩ := first_mode φ ψ
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [hc,first_residual W φ ψ m B J hu,
    grows.eventually (eventually_ge_atTop (1:ℝ))] with N he hr hx
  intro A τ F r₀ w hw f U hp hq σ j h T ha hv
  let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
  have hg : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hs : 0 < w.2.1.2.1 := hg ▸ h.data.g_positive
  have hn := zero_lt_one.trans f.positive
  obtain ⟨h₀,h₀'⟩ := Plate.limits hp (hn.le.trans f.low)
  have hQ : matrixCube h.data.G (2/Real.sqrt N) := by
    have hG : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
    rw [hG]
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (f.low.trans h₀))).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hb := he r₀.property f h₀ h₀' hs hq hQ
  rw [← record_scale h.pos w.2.1] at hb
  have he' := (hr hw f hp ha hv).trans (first_kinetic_error hx (inverse_strength hp f hs))
  rw [hg] at he'
  let X := kineticRow r h hw σ (1,0,0,0)
  let Y := Match.project (signedMode φ ψ r₀.val h.data.i.ε (σ^2) h.data.G)
  have hX : ‖X‖ ≤ (C+4)*w.2.1.2.1^2 := by
    have hh := norm_sub_norm_le X (w.2.1.2.1^2 • Y)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
    change ‖X-w.2.1.2.1^2 • Y‖ ≤ _ at he'
    change ‖Y‖ ≤ C at hb
    linarith only [hh,he',mul_le_mul_of_nonneg_left hb (sq_nonneg w.2.1.2.1)]
  change ‖Match.project (paired ((F.pinned r₀).scheduled f hu
    (min_le_right 0 (Tangent.Radii.count N A τ))) h hw σ (1,0,0,0))‖ ≤ _
  simp only [min_eq_left (Nat.zero_le _)]
  rw [paired_apply,Fourth.even_project]
  exact hX

end ShapeGauges
end Critical.Shield.Method.Vary
end