import Critical.TangentFlowGuardColumn
import Critical.TangentFlowJumpEstimate
import Critical.TransitPointJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalGuardPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalGuardPhysicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Shot

theorem plane_cost {Z : Type} [MeasurableSpace Z] {δ Q : ℝ} (a : Contact Z δ)
    (hu : a.S ≤ 1) (hq : 2/δ ≤ Q) (z : Z) (k : I) :
    ‖(waveAt a z k : H)‖ ≤ Q*Cubic.planeFee a.S k := by
  have hp := a.a.pos k
  have ht := a.positive
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : a.S / shortAt a k ≤ 2*Cubic.planeFee a.S k := by
    have hre : 1 / shortAt a k = a.a.ω k + correctionSymbol a.S (a.a.ω k) := by
      rw [div_eq_iff (short_pos a k).ne',mul_comm,shortAt,cutoffGreenSymbol_mul_regularized ht hp]
    rw [div_eq_mul_inv,← one_div (shortAt a k),hre,Cubic.planeFee]
    refine (mul_le_mul_of_nonneg_left (add_le_add (a.a.upper k)
      (correctionSymbol_le_inv_time ht hp)) ht.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ ht.ne']
    linarith only [hu]
  have he := (a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 (e k)
  rw [green_plane,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (short_pos a k),
    (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at he
  have hd := a.pos
  refine le_trans ((le_div_iff₀' (short_pos a k)).mpr he) ?_
  rw [div_right_comm]
  exact ((div_le_div_of_nonneg_right hx hd.le).trans_eq
    (mul_div_right_comm _ _ _)).trans (mul_le_mul_of_nonneg_right hq
      (Cubic.planeFee_pos ht.le k).le)
end Shot

namespace Room

theorem column_control (h : s.Room w) (ha : s.Account (Real.exp (2*A)))
    (hL : 20 ≤ Real.exp A) (hV : q.setup.potential ≤ Real.exp A) (hβ : 2/β ≤ Real.exp A)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    Cubic.ColumnBounds (Readout.reference h.data) y (h.fixedField j) (Real.exp A) := by
  have hs : s.startTime ≤ radiusTime y := by
    refine (s.grid.first j hj).trans ?_
    simpa only [Mesh.onArc,RealAxis.HeatSymbol.time,neg_neg,radiusTime] using
      (s.grid.onArc hj hy).before
  have hu : (h.contact hj hy).S ≤ 1 :=
    (s.grid.onArc hj hy).short.trans (Real.exp_le_one_iff.mpr
      (by linarith only [mul_pos q.beta s.pos] : -2*β*A ≤ 0))
  have he : 1/s.startTime ≤ Real.exp A^6 := by
    exact ha.start.trans_eq (by rw [← Real.exp_nat_mul,← Real.exp_nat_mul];push_cast;ring_nf)
  refine ⟨hL,?_,?_,?_⟩
  · rw [← one_div]
    exact (one_div_le_one_div_of_le s.startTime_pos hs).trans he
  · intro z
    refine (h.bounded hj (restore W z)).trans ?_
    rw [← mul_one_div]
    exact (mul_le_mul hV he (one_div_nonneg.mpr s.startTime_pos.le)
      (Real.exp_pos _).le).trans_eq (by ring)
  intro z k
  rw [h.wave_column hj hy]
  have hh := Shot.plane_cost (h.contact hj hy) hu hβ z k
  change _ ≤ _ * Cubic.planeFee (Real.exp (- -y)^2) k at hh
  rwa [neg_neg] at hh

theorem column_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      ∀ {j : ℕ}, j ≤ s.grid.k → ∀ {y : ℝ}, y ∈ s.grid.arc j →
        Cubic.ColumnBounds (Readout.reference h.data) y (h.fixedField j) (Real.exp A) := by
  filter_upwards [Gauge.account W φ m B,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 20),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop q.setup.potential),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2/β))] with A ha hL hV hβ
  exact fun {s} {_} h {_} hj {_} hy => h.column_control (ha s) hL hV hβ hj hy
end Room
end Gauge
end Critical.Shield.Method.Vary
