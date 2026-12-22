import Critical.TangentThirdSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicReadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

private theorem re_compose {X : (ℕ → Ω) → ℂ} (hX : Integrable X ν₀) :
    (∫ z, X z ∂ν₀).re = ∫ z, (X z).re ∂ν₀ := (integral_re hX).symm

variable (p h) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
include hw

/-- Both frequency factors used by the measured spectrum are included
in the slot convention, not only the two constant frequencies. -/
theorem marginal_spectrum (σ : ℝ) (X : Bloc) (k : I) :
    (Cubic.avg (ν₀) ((p.channels h σ).change k k X)).re =
      p.spectrum h hw σ X k := by
  have hh := (p.channels_good h σ hw).responses k k X
  rw [Cubic.avg,re_compose hh]
  have he (z) :
      ((p.channels h σ).change k k X z).re =
      (E₀).indicator (fun z => p.factorAt h k * obs k (p.forwardMap h σ z X)) z := by
    by_cases hz : z ∈ E₀
    · rw [change_apply,Set.indicator_of_mem hz,Set.indicator_of_mem hz,
        adjust_diagonal,Complex.real_smul,Complex.re_ofReal_mul]
      rfl
    simp [change_apply,hz]
  simp_rw [he]
  rw [integral_indicator (h.safe_meas p.bound),integral_const_mul,
    spectrum,LinearMap.pi_apply]
  rfl

theorem marginal_variance (σ : ℝ) (X : Bloc) :
    (Cubic.variance (ν₀) ((p.channels h σ).channels X)).re =
      p.varianceRow h hw σ X := by
  let V := (p.channels h σ).sample 0 0
  let T := (p.channels h σ).change 0 0 X
  have hh := p.channels_good h σ hw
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
  rw [Cubic.pair_swap,Complex.add_re,← two_mul,he,p.varianceRow_eq h hw]
  have hI : Integrable (fun z => (V z-Cubic.avg (ν₀) V)*T z) (ν₀) := by
    simp only [sub_mul]
    exact hm.sub (hi.const_mul _)
  rw [re_compose hI,← integral_indicator (h.safe_meas p.bound)]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hv : Cubic.avg (ν₀) V =
      ((∫ u, Match.constantMode (c₀) u ∂ν₀ : ℝ):ℂ) := by
    simp only [Cubic.avg,V,p.sample_zero h σ,integral_complex_ofReal]
  by_cases hz : z ∈ E₀
  · dsimp only
    rw [hv,show V z = _ from p.sample_zero h σ z,
      show T z = _ from p.change_apply h σ 0 0 X z,Set.indicator_of_mem hz,
      Set.indicator_of_mem hz,adjust_zero,one_smul,← Complex.ofReal_sub,Complex.re_ofReal_mul]
    rfl
  simp [T,change_apply,hz]
end Shot
end Gauge
end Critical.Shield.Method.Vary
