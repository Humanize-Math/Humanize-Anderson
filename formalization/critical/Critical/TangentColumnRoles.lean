import Critical.TangentColumnTapes
import Critical.TangentFlowRecords

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextColumnRolesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextColumnRolesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Room
open Shot

variable (h : s.Room w)

open Cubic.Warm Tangent.Even

private theorem commutes_short {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a : Contact Y δ)
    (u : H) (z : UnitTorus) :
    torusTranslationIsometry z (a.a.shortGreen a.s u) =
      a.a.shortGreen a.s (torusTranslationIsometry z u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [Stay.repr_shift,RealAxis.HeatSymbol.shortGreen,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,Stay.repr_shift]
  ring

theorem point_column (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (k : I)
    (hc : Capped ν₀ 2 (fun z => wash y (ordinaryColumn (h.contact hj hy) z k)) C)
    (p : UnitTorus) :
    Capped ν₀ 2 (fun z => ⟪waveTest y p,ordinaryColumn (h.contact hj hy) z k⟫_ℂ) C := by
  let a := h.contact hj hy
  let r := angularAction h j
  let u := h.readTape hj hy
  have he (z : UnitTorus) (t : Shield.Method.Tape j) (f : H) :
      u.field (r.shift z t) (torusTranslationIsometry z f) =
        torusTranslationIsometry z (u.field t f) := by
    have hS : u.S = (Real.exp (-u.s))^2 := rfl
    refine Medium.shift (p:=u.medium h.cube t rfl hS)
      (q:=u.medium h.cube (r.shift z t) rfl hS) (transport_matrix h.cube z) ?_ f
    exact (hm.replay s.grid h.symbol s.rolling_good.2.1.1 j h.data.i B h.data.c
      h.data.kinetic z t (transport_matrix h.cube z) j).1
  let F (t : Shield.Method.Tape j) := (((a.base^2)⁻¹:ℝ):ℂ) •
    ((shortAt a k:ℂ) • (a.a.shortGreen a.s (u.field t (e k))))
  have hF : Measurable F := measurable_const.smul (measurable_const.smul
    ((a.a.shortGreen a.s).measurable.comp (u.field_meas (e k))))
  refine column_moment k r F hF ?_ ?_ (C:=(a.base^2)⁻¹*(a.S/β+a.S)) ?_ hc p
  · intro z
    have hr : a.field z (e k) = u.field (r.read z) (e k) :=
      ext_inner_left ℂ fun g => h.read_exact hj hy g (e k) z
    change ordinaryColumn a z k = _
    rw [error_as_jet,error_as_field,hr]
  · intro z t
    unfold F
    rw [map_smul,map_smul,commutes_short,← he z t,column_character,map_smul,map_smul,
      smul_comm (conj _),smul_comm (conj _)]
  · intro z
    change ‖ordinaryColumn a z k‖ ≤ _
    rw [ordinaryColumn,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (inv_nonneg.mpr (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    refine ((a.G z-a.a.shortGreen a.s).le_opNorm _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact (norm_sub_le _ _).trans (add_le_add (a.solve z).choose_spec.2
      (torusFourierMultiplier_norm_le _ _ _))

end Room
end Gauge
end Critical.Shield.Method.Vary
