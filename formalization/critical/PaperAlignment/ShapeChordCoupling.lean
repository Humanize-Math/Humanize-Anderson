import PaperAlignment.ShapeChordChannels

/-! Exact identification with the mean and differentiated second cumulant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordCouplingOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
open Gauge.Shot (adjust_zero adjust_diagonal)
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

open TwoLoop.Physical

private theorem re_compose {X : (ℕ → Ω) → ℂ} (hX : Integrable X ν₀) :
    (∫ z, X z ∂ν₀).re = ∫ z, (X z).re ∂ν₀ := (integral_re hX).symm

include hw

/-- Both frequency factors used by the measured spectrum are included
in the slot convention, not only the two constant frequencies. -/
theorem marginal_spectrum (σ : ℝ) (X : Bloc) (k : I) :
    (Cubic.avg (ν₀) ((channels p h σ).change k k X)).re =
      spectrum p h hw σ X k := by
  have hh := (channels_good p h hw σ).responses k k X
  rw [Cubic.avg,re_compose hh]
  have he (z) :
      ((channels p h σ).change k k X z).re =
      (E₀).indicator (fun z => p.factorAt h k * obs k (physicalMap p h σ z X)) z := by
    by_cases hz : z ∈ E₀
    · rw [change_apply,Set.indicator_of_mem hz,Set.indicator_of_mem hz,
        adjust_diagonal,Complex.real_smul,Complex.re_ofReal_mul]
      rfl
    simp [change_apply,hz]
  simp_rw [he]
  rw [integral_indicator (show MeasurableSet (E₀) from h.safe_meas p.bound),integral_const_mul,
    spectrum,LinearMap.pi_apply]
  rfl

theorem marginal_variance (σ : ℝ) (X : Bloc) :
    (Cubic.variance (ν₀) ((channels p h σ).channels X)).re =
      varianceRow p h hw σ X := by
  let V := (channels p h σ).sample 0 0
  let T := (channels p h σ).change 0 0 X
  have hh := channels_good p h hw σ
  have hi : Integrable T (ν₀) := hh.responses 0 0 X
  have hm : Integrable (fun z => V z*T z) (ν₀) := by
    change Integrable (V*T) (ν₀)
    rw [mul_comm]
    exact (hh.values 0 0).right hi
  have he : Cubic.pair (ν₀) V T =
      ∫ z, (V z-Cubic.avg (ν₀) V)*T z ∂ν₀ := by
    simp only [sub_mul]
    rw [integral_sub hm (hi.const_mul (Cubic.avg (ν₀) V)),integral_const_mul]
    rfl
  change (Cubic.pair (ν₀) T V+Cubic.pair (ν₀) V T).re = _
  rw [Cubic.pair_swap,Complex.add_re,← two_mul,he,varianceRow_eq p h hw]
  have hI : Integrable (fun z => (V z-Cubic.avg (ν₀) V)*T z) (ν₀) := by
    simp only [sub_mul]
    exact hm.sub (hi.const_mul _)
  rw [re_compose hI,← integral_indicator (show MeasurableSet (E₀) from h.safe_meas p.bound)]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hv : Cubic.avg (ν₀) V =
      ((∫ u, Match.constantMode (c₀) u ∂ν₀ : ℝ):ℂ) := by
    simp only [Cubic.avg,V,sample_zero p h σ,integral_complex_ofReal]
  by_cases hz : z ∈ E₀
  · dsimp only
    rw [hv,show V z = _ from sample_zero p h σ z,
      show T z = _ from change_apply p h σ 0 0 X z,Set.indicator_of_mem hz,
      Set.indicator_of_mem hz,adjust_zero,one_smul,← Complex.ofReal_sub,Complex.re_ofReal_mul]
    rfl
  simp [T,change_apply,hz]

end ShapeGauges
end Critical.Shield.Method.Vary
end