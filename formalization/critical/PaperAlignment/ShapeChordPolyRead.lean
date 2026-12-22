import PaperAlignment.ShapeChordPolyRaw
import Critical.OriginObserved
import PaperAlignment.ShapeChordSymbol

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyReadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Physical (obs)
open Outer Outer.Residual.Touch
open Gauge.Shot (scalarMove waveAt)
open scoped ComplexConjugate
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property
local notation "F₀" => shapeFull φ ψ (𝒘) h.data.i (c₀) h.data.g


variable (σ a : ℝ)
local notation "dₐ" => ((1,a,0,0):Bloc)
local notation "Hₐ" => (fun z => obs 0 (physicalMap p h σ z (dₐ)))
local notation "Uₐ" => maskedDirection p h σ a
local notation "Xₐ" => p.centeredMode h

include hw in
theorem read_direction_ae : (Uₐ) =ᵐ[ν₀] (E₀).indicator (Hₐ) := by
  have hh : readDirection p h σ a =ᵐ[(ν₀).restrict (E₀)] (Hₐ) := by
    filter_upwards [flat_map p h hw σ (0,1,0,0) rfl,
      p.response_ae h hw (forward σ w.2.1.2.1 (0,1,0,0)) 0] with z hz h₀
    rw [p.factorAt_zero,one_mul,Gauge.Shot.scalar_forward] at h₀
    have hu : (dₐ) = (1,0,0,0) + a • ((0,1,0,0):Bloc) := by
      simp [Prod.smul_mk]
    rw [readDirection,signedRead,p.factorAt_zero,one_mul,hu,
      map_add,map_smul,hz,map_add,map_smul,smul_eq_mul,← h₀,← Gauge.Shot.scalar_forward σ w.2.1.2.1]
    rfl
  filter_upwards [(ae_restrict_iff' (h.safe_meas p.bound)).mp hh] with z hz
  by_cases he : z ∈ (E₀)
  · rw [maskedDirection,indicator_of_mem he,indicator_of_mem he,hz he]
  · simp [maskedDirection,he]

theorem read_moments (hm : massRow p h hw σ (dₐ) = 0) :
    Integrable (Uₐ) ν₀ ∧ Integrable (fun z => (Xₐ) z * (Uₐ) z) ν₀ ∧
    (∫ z, (Uₐ) z ∂ν₀) = 0 ∧
    varianceRow p h hw σ (dₐ) = 2 * ∫ z, (Xₐ) z * (Uₐ) z ∂ν₀ := by
  have he : MeasurableSet (E₀) := h.safe_meas p.bound
  have hi : Integrable (Hₐ) ((ν₀).restrict (E₀)) :=
    (obs 0).integrable_comp (finite_physical p h hw σ (dₐ))
  have hr := read_direction_ae p h hw σ a
  have he' : (fun z => (Xₐ) z * (Uₐ) z) =ᵐ[ν₀]
      (E₀).indicator (fun z => (Xₐ) z * (Hₐ) z) := by
    filter_upwards [hr] with z hz
    rw [hz]
    by_cases h₀ : z ∈ (E₀) <;> simp [h₀]
  refine ⟨((integrable_indicator_iff he).mpr hi).congr hr.symm,?_,?_,?_⟩
  · apply Integrable.congr _ he'.symm
    apply (integrable_indicator_iff he).mpr
    have hu := Tangent.Match.mixed (T := physicalMap p h σ) (μ := (ν₀).restrict (E₀))
      (c₀) (div_nonneg q.setup.bound (F.pinned r₀).startTime_pos.le)
      (fun z => h.bounded p.bound (restore W z)) (finite_physical p h hw σ) (dₐ)
    simp only [Gauge.Shot.centeredMode,sub_mul]
    exact hu.sub (hi.const_mul _)
  · rw [integral_congr_ae hr,integral_indicator he]
    change (c₀).S * (∫ z in (E₀), (Hₐ) z ∂ν₀) = 0 at hm
    exact (mul_eq_zero.mp hm).resolve_left (c₀).positive.ne'
  · rw [integral_congr_ae he',integral_indicator he,varianceRow_eq]
    rfl
end ShapeGauges
end Critical.Shield.Method.Vary
end