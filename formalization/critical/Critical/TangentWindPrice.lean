import Critical.TangentWindEdge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthWindPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthWindPriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

theorem principal_any (u : MatrixData) (k : I) :
    |bowl (tensor u) k| ≤ 4*‖u‖*frequency k := by
  let v : State := (0,0,u)
  have hh := matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k
  rw [principal_eq,abs_neg] at hh
  exact hh

theorem estimate_quadratic (u : MatrixData) : Estimate (bowl (tensor u)) 0 := by
  refine ⟨le_rfl,fun k => ?_⟩
  rw [Fourth.remainder,exact_quadratic,bowl_zero,sub_zero,sub_self,abs_zero,zero_mul]

theorem estimate_pointwise {F : I → ℝ} (ha : 0 ≤ a)
    (hf : ∀ k, |F k| ≤ a*(frequency k)^2) :
    Estimate F (131073*a) := by
  have hz : F 0 = 0 := by
    have hh := hf 0
    simpa [frequency,squareSum,periodicFrequency,gridPoint] using hh
  have hu : ‖Match.project F‖ ≤ 32768*a := by
    refine project_small fun d hd => ?_
    have he (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
        |F k| ≤ 16384*a := (hf k).trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (squareSum_nonneg _) hk 2) ha).trans_eq (by ring))
    rw [hz,mul_zero,zero_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [he d hd,he (-d) (negative_small d hd)]
  refine ⟨by positivity,fun k => ?_⟩
  have hh := principal_any (Match.project F) k
  rw [Fourth.remainder,hz,sub_zero]
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  refine (abs_sub _ _).trans ((add_le_add (hf k) hh).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hu hn,ha,mul_nonneg ha hn,
    mul_nonneg ha (sq_nonneg (frequency k))]

def waveRead (p : s.Shot y) (h : s.Room w) (k : I) :=
  ∫ z in h.safe (s.grid.firstFace y), Outer.Block.entry
    (liftOp (h.contact p.bound p.arc) z) 1 k ∂ν₀

def edgeRead (p : s.Shot y) (h : s.Room w) (u : MatrixData) (k : I) :=
  bowl (tensor u) k * ((ν₀).real (h.safe (s.grid.firstFace y)) + 2*p.waveRead h k)

theorem edge_estimate (hs : 0 < σ) (hr : p.liftRows h σ t) (u : MatrixData) :
    Estimate (even (p.edgeRead h u))
      (131073*(256*t^(-45:ℤ)*σ^2*‖u‖)) := by
  unfold liftRows at hr
  let b := (ν₀).real (h.safe (k₀)) + 2*p.waveRead h 0
  let f := fun k => bowl (tensor u) k *
    (p.waveRead h k + p.waveRead h (-k) - 2*p.waveRead h 0)
  have ht := hr.pos
  have hf : Estimate f (131073*(256*t^(-45:ℤ)*σ^2*‖u‖)) := by
    refine estimate_pointwise (by positivity) ?_
    intro k
    unfold f
    rw [abs_mul]
    have he := hr.edge hs.le (Outer.Residual.lift_meas (c₀)) (E₀) k
    exact (mul_le_mul (principal_any u k) he (abs_nonneg _)
      ((abs_nonneg _).trans (principal_any u k))).trans_eq (by ring)
  have he : even (p.edgeRead h u) = b • bowl (tensor u) + f := by
    funext k
    rw [Fourth.even_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold edgeRead b f
    rw [bowl_even]
    ring
  rw [he]
  simpa only [mul_zero,zero_add] using ((estimate_quadratic u).scale b).add hf
end Shot
end Gauge
end Critical.Shield.Method.Vary
