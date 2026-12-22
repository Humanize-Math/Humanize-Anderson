import PaperAlignment.ShapeChordTightMode
import Critical.OriginPointReal

/-! The signed lattice sum at the actual initial microscopic radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstModeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000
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

theorem first_mode (φ ψ : UnitTorusMollifier) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ {A θ L g : ℝ} {Q : KineticMatrix} {u : ℝ},
    u ∈ Icc (0:ℝ) 1 → Fit N A θ → A ≤ L → L ≤ A+1 → 0 < g → g^2*N ≤ 64 →
    matrixCube Q (2/Real.sqrt N) →
    ‖Match.project (signedMode φ ψ u (Real.exp (-L)) (Tangent.Radii.radius N A θ 0 ^ 2) Q)‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := signedMode_bound φ ψ
  obtain ⟨D,hD⟩ := eventually_atTop.1 h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (100*D),grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1))] with N h₀ h₁ h₂
  intro A θ L g Q u hu p hl hh hg hq hQ
  let σ := Tangent.Radii.radius N A θ 0
  let ℓ := stretch N A θ L
  have hn := zero_lt_one.trans p.positive
  have hs : Small (root N) g ℓ := Tangent.Origin.small p hl hh h₁ h₂ hg hq
  have he : N/100 ≤ N := by linarith only [hn]
  have hi : Real.exp (-L) ≤ σ := (one_le_div (Real.exp_pos _)).mp hs.lower
  have hσ : σ ≤ Real.exp (-(N/100)) := by
    have hh := Real.exp_le_exp.mpr (Gauge.first_early p)
    rw [Real.exp_log (p.pos (Nat.zero_le _))] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by linarith only [p.low]))
  have hℓ : ℓ^8 ≤ Real.sqrt (N/100) := by
    rw [Real.sqrt_div hn.le,← fifty hn,show Real.sqrt 100 = 10 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
      le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    have ht := (pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 8).trans_eq
      (pow_mul (root N) 2 8).symm
    refine (mul_le_mul ht (by linarith only [h₁] : (10:ℝ) ≤ root N)
      (by norm_num) (pow_nonneg (zero_le_one.trans hs.unit) _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hs.unit (by decide)
  have hc : matrixCube Q (2/Real.sqrt (N/100)) := fun i j =>
    (hQ i j).trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt he))
  exact hD (N/100) (by linarith only [h₀]) hu (he.trans (p.low.trans hl)) hi hσ hℓ hc

end ShapeGauges
end Critical.Shield.Method.Vary
end