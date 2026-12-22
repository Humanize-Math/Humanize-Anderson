import Critical.TangentWindPrice
import Critical.TangentWindRoom
import Critical.TangentWindApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthWindRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthWindRawTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open TwoLoop.Return.Difference.Fourth.Wind (windPrice)

def matrixDiff (p : s.Shot y) (h : s.Room w) (u : MatrixData) (k : I) (z : ℕ → Ω) :=
  p.responseAt h (kineticMove u) k z - (bowl (tensor u) k +
    (2*bowl (tensor u) k)*Outer.Block.entry (liftOp (h.contact p.bound p.arc) z) 1 k)

theorem matrixDiff_eq (p : s.Shot y) (h : s.Room w) (u : MatrixData)
    (k : I) (z : ℕ → Ω) :
    p.matrixDiff h u k z = (-1)*(matrixQuad (h.contact p.bound p.arc) (kineticMove u).2.1 k z).re -
      (p.insertionAt h (kineticMove u) k z).re := by
  have hh := p.matrix_test h u k z
  simp only [matrixError,Complex.sub_re,edgeAt,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Complex.mul_im,zero_add,
    principalAt] at hh
  simp only [matrixDiff,Outer.Block.entry,ContinuousLinearMap.one_apply]
  unfold kineticMove at hh ⊢
  linarith only [hh]

theorem matrixDiff_int (hr : p.liftRows h σ t) (hs : 0 < σ)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (u : MatrixData) (k : I) :
    IntegrableOn (p.matrixDiff h u k) (E₀) ν₀ ∧
      (∫ z in E₀, p.matrixDiff h u k z ∂ν₀) =
        (p.spectrum h hw σ (0,0,0,u) - p.edgeRead h u) k := by
  unfold liftRows at hr
  have he := (hr.entry_int (E:=E₀) hs.le (Outer.Residual.lift_meas (c₀)) k).const_mul
    (2*bowl (tensor u) k)
  have hi : IntegrableOn (fun z => bowl (tensor u) k +
      (2*bowl (tensor u) k)*Outer.Block.entry (liftOp (c₀) z) 1 k) (E₀) ν₀ :=
    (integrable_const (bowl (tensor u) k)).add he
  have hh := p.response_int h hw (kineticMove u) k
  refine ⟨hh.sub hi,?_⟩
  unfold matrixDiff edgeRead waveRead
  rw [Pi.sub_apply,p.spectrum_expansion,matrix_forward,integral_sub hh hi,integral_add
    (integrable_const _) he,setIntegral_const,integral_const_mul,smul_eq_mul]
  ring

def quadExpense (σ t F u : ℝ) :=
  16*(2^4*(windPrice*u)*(2^4*(F/σ^2)*(1+t^(-45:ℤ))))*t^(-45:ℤ)

theorem Flight.matrix_symbol (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) (hj : s.grid.firstFace y < s.grid.k) (u : MatrixData) :
    Estimate (p.pairedSymbol h hw σ (0,0,0,u))
      (20480*((quadExpense σ t (prefactor s (c₀).S) ‖u‖+t^(-127:ℤ)/σ^2*‖u‖)*σ^4)
        +131073*(256*t^(-45:ℤ)*σ^2*‖u‖)) := by
  have hs := f.room
  let v := kineticMove u
  let U := fun z k => (h.safe (k₀)).indicator (p.matrixDiff h u k) z
  unfold liftRows at hr
  have hg := quad_brackets (c₀) v.2.1 h.cube rfl hs r.time
    (field_four (p:=p) (h:=h) hj hs r.time hr) hr
  have hh := (((hg.scale (-1)).shut (E₀)).sub (r.insert_matrix hw f u)).transfer
    (V := U) (by
      refine .of_forall fun z => ?_
      funext k
      by_cases hz : z ∈ E₀ <;>
        simp [U,inserted_apply,hz,matrixDiff_eq,v])
  have hi (k : I) : Integrable (fun z => U z k) ν₀ :=
    (integrable_indicator_iff (h.safe_meas p.bound)).mpr (matrixDiff_int hr hs hw u k).1
  have hu (k : I) : (∫ z, U z k ∂ν₀) = (p.spectrum h hw σ (0,0,0,u)-p.edgeRead h u) k := by
    unfold U
    rw [integral_indicator (h.safe_meas p.bound)]
    exact (matrixDiff_int hr hs hw u k).2
  have hf := Fourth.lifted hh hi hu
  rw [map_sub] at hf
  have he := hf.add (edge_estimate (p:=p) (h:=h) hs hr u)
  rw [sub_add_cancel,abs_neg,abs_one,one_mul] at he
  rw [r.time] at he ⊢
  exact he
end Shot
end Gauge
end Critical.Shield.Method.Vary
