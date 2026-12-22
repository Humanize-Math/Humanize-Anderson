import Critical.TangentWindTests
import Critical.ContactScalarVariance
import Critical.TangentThirdLinear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicSampleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def channel (i j : I) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ (e i)).comp (ContinuousLinearMap.apply ℂ H (e j))).restrictScalars ℝ

theorem channel_apply (i j : I) (M : Op) :
    channel i j M = ⟪e i,M (e j)⟫_ℂ := rfl

theorem channel_norm (i j : I) (M : Op) : ‖channel i j M‖ ≤ ‖M‖ := by
  rw [channel_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  exact (M.le_opNorm _).trans_eq (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])

variable (p h)

def adjust (i j : I) : ℝ :=
  (c₀).base^2/(shortAt (c₀) i*shortAt (c₀) j)

def channels (σ : ℝ) : System (ℕ → Ω) Bloc where
  sample i j z := channel i j ((c₀).field z)
  change i j := LinearMap.pi fun z => by
    classical
    exact if z ∈ E₀ then ((p.adjust h i j) • (channel i j).toLinearMap).comp
      (p.forwardMap h σ z) else 0

theorem change_apply (σ : ℝ) (i j : I) (X : Bloc) (z : ℕ → Ω) :
    (p.channels h σ).change i j X z =
      (E₀).indicator (fun z => p.adjust h i j • channel i j (p.forwardMap h σ z X)) z := by
  classical
  by_cases hz : z ∈ E₀ <;>
    simp [channels,hz]

theorem adjust_zero : p.adjust h 0 0 = 1 := by
  rw [adjust,← sq]
  exact p.factorAt_zero h

theorem adjust_diagonal (i : I) : p.adjust h i i = p.factorAt h i := by
  rw [adjust,← sq]
  rfl

theorem sample_zero (σ : ℝ) (z : ℕ → Ω) :
    (p.channels h σ).sample 0 0 z = (Match.constantMode (c₀) z:ℂ) := by
  have hh : conj ⟪e 0,(c₀).field z (e 0)⟫_ℂ = ⟪e 0,(c₀).field z (e 0)⟫_ℂ := by
    rw [inner_conj_symm,Contact.field_symmetric]
  have hi := congrArg Complex.im hh
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact show (⟪e 0,(c₀).field z (e 0)⟫_ℂ).im = 0 by linarith

theorem channels_good (σ : ℝ) (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    (p.channels h σ).Good (ν₀) := by
  constructor
  · intro i j
    have hh := q.setup.bound
    have he := s.startTime_pos
    let D := q.setup.potential/s.startTime
    refine ⟨((innerSL ℂ (e i)).measurable.comp ((c₀).field_meas (e j))).aestronglyMeasurable,
      D+D*((c₀).S/β)*D,fun z => ?_⟩
    refine (norm_inner_le_norm (e i) ((c₀).field z (e j))).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact ((c₀).field_bound (div_nonneg hh he.le)
      (fun z => h.bounded p.bound (restore W z)) (e j) z).trans_eq
        (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])
  · intro i j X
    have hi := (channel i j).integrable_comp (p.finite_forward h hw σ X)
    rw [show (p.channels h σ).change i j X = _ from funext (p.change_apply h σ i j X)]
    exact (integrable_indicator_iff (h.safe_meas p.bound)).mpr (hi.smul _)
end Shot
end Gauge
end Critical.Shield.Method.Vary
