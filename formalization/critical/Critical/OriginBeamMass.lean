import Critical.OriginBeamPilot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamMassTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ} {r : Rules}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

def massMode (z : ℕ → Ω) :=
  -(1/(c₀).S)*(waveSquare (c₀) 0 z).re

theorem unit_wave (z : ℕ → Ω) :
    (waveAt (c₀) z 0 : H) = Outer.Residual.state (c₀) z unitVector := by
  rw [wave_formula,Outer.Residual.state,liftOp,Contact.bare,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply,map_neg,sub_eq_add_neg]

theorem unit_norm : ‖unitVector‖ = 1 :=
  (torusOperatorMode_orthonormal 1).norm_eq_one _

theorem mass_mode_eq (z : ℕ → Ω) :
    let a := (c₀)
    let X := liftOp a
    p.massMode h z = -(1/a.S) +
      (-(2*shortAt a 0/a.S))*Tangent.Match.constantMode a z - (Room.account a.S X X z).re := by
  intro a X
  have hh : (correctionAt a z 0 : H) = X z unitVector := by
    refine add_left_cancel (a := unitVector) ?_
    exact wave_formula a z 0
  have ht := cross_mode a z 0
  change (⟪(correctionAt a z 0 : H),unitVector⟫_ℂ).re =
    shortAt a 0*Tangent.Match.constantMode a z at ht
  rw [hh] at ht
  change -(1/a.S)*(⟪(waveAt a z 0 : H),(waveAt a z 0 : H)⟫_ℂ).re = _
  rw [wave_formula]
  change -(1/a.S)*(⟪unitVector + X z unitVector,unitVector + X z unitVector⟫_ℂ).re = _
  rw [inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,Complex.add_re,
    inner_self_eq_norm_sq_to_K,unit_norm,RCLike.ofReal_one,one_pow,Complex.one_re,
    ← inner_conj_symm unitVector (X z unitVector),Complex.conj_re,ht,Room.account,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  ring

theorem mass_mode_bound (d : Fit N A θ)
    (ht : (c₀).S = Tangent.Radii.radius N A θ 0 ^ 2)
    (hs : h.data.i.ε^2 ≤ (c₀).S) (z : ℕ → Ω) :
    |p.massMode h z| ≤ (1/h.data.i.ε^2)*(fixedPrice q B*A)^2 := by
  have hi := h.data.i.positive
  have hy := (c₀).positive
  rw [massMode,waveSquare,p.unit_wave,abs_mul,abs_neg,abs_of_pos (by positivity),
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  change 1/(c₀).S * |‖Outer.Residual.state (c₀) z unitVector‖^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hs)
    (pow_le_pow_left₀ (norm_nonneg _) (h.unit_state d p.bound p.arc ht z) 2)
    (sq_nonneg _) (by positivity)

theorem mass_cost (hx : SquareBound (ν₀) (p.centeredMode h) (2*g))
    (hf : Charged (Seed.product P) (Room.account (c₀).S (liftOp (c₀)) (liftOp (c₀))) M) :
    modeCost (Seed.product P) (p.massMode h) (4*g+M) := by
  let a := (c₀)
  have hc : modeCost (Seed.product P) (Tangent.Match.constantMode a) (2*g) :=
    ⟨p.pilot_mode_finite h,hx⟩
  have hh := ((modeCost.const (Seed.product P) (-(1/a.S))).add
    (hc.mul (-(2*shortAt a 0/a.S)))).sub (modeCost.complex hf)
  rw [show p.massMode h = _ from funext (p.mass_mode_eq h)]
  refine hh.relax ?_
  have h₀ : shortAt a 0 ≤ a.S := cutoffGreenSymbol_le_time (a.a.pos 0)
  rw [abs_neg,abs_of_pos (div_pos (mul_pos (by norm_num) (short_pos a _)) a.positive),zero_add]
  have hu : 2*shortAt a 0/a.S ≤ 2 := (div_le_iff₀ a.positive).mpr
    (by linarith only [h₀])
  linarith only [mul_le_mul_of_nonneg_right hu hx.pos]

end Shot
end Gauge
end Critical.Shield.Method.Vary

