import Critical.TransitArcOriginPoint

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchValueShotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (hu : a.S ≤ 1)

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

theorem ordinary_read (p : Ends) (z : Z) :
    (adjustedProbe a hu E M U v c (Cubic.Warm.sample p)).value z =
      ⟪markedSource a p.1,(a.G z - a.a.shortGreen a.s) (markedSource a p.2)⟫_ℂ := by
  change Cubic.Warm.sample p
    (Cubic.Warm.smoothing (show 0 < a.S/32 by have := a.positive; positivity) (a.field z)) = _
  rw [← adapted_value a hu z]
  change physicalHeatSmoothedKernel (show 0 < a.S/2/32 by have := a.positive; positivity)
    (adapted a.a a.positive hu a.base
      (recoil a (a.G z - a.a.shortGreen a.s))) p = _
  simp only [physicalHeatSmoothedKernel,adapted,recoil,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    hat_source,map_smul,inner_smul_left,Complex.conj_ofReal]
  have h₀ := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr a.positive.ne'
  push_cast
  field_simp
  ring

theorem ordinary_recoil (b : Contact Z δ) (z : Z)
    (ha : b.a = a.a) (hs : b.s = a.s) (f g : H)
    {A γ : ℝ} (hb : ‖b.G z‖ ≤ Real.exp A) (hf : ‖f‖ ≤ Real.exp A^13)
    (h₁ : ‖(b.b.V z-a.b.V z) (a.G z g)‖ ≤ 2*Real.exp A^14*Real.exp (-(γ*A^2))) :
    ‖⟪f,(b.G z - b.a.shortGreen b.s) g⟫_ℂ -
      ⟪f,(a.G z - a.a.shortGreen a.s) g⟫_ℂ‖ ≤
      Real.exp A^13 * (Real.exp A * (2*Real.exp A^14*Real.exp (-(γ*A^2)))) := by
  have hv : b.G z g = a.G z g - b.G z ((b.b.V z-a.b.V z) (a.G z g)) :=
    congrArg Subtype.val (marked_lift a b z ha hs g)
  rw [ha,hs,←inner_sub_right,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    sub_sub_sub_cancel_right,hv,sub_right_comm,sub_self,zero_sub,inner_neg_right,norm_neg]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul hf
    (((b.G z).le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left h₁
      (Real.exp_pos _).le)) (norm_nonneg _) (by positivity))

end Critical.Shield.Method.Vary.Gauge.Shot

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchValueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcSwitchValueTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


open Tangent.Even
variable {U V : (ℕ → Ω) → Op} {c γ : ℝ}

variable {hj : j < s.grid.k}
local notation "p₀" => h.contact hj.le (s.grid.arc_right j)
local notation "p₁" => h.contact hj (s.grid.arc_left (j+1))

theorem ordinary_mute (hr : Board.ReadySwitch s)
    (hp : h.MarkedPanel hj γ) (hq : QuietBudget β b A 0 γ)
    (U V : (ℕ → Ω) → Op) (c : ℝ) (v : Input) (x : Ends)
    {z : ℕ → Ω} (hy : h.Quiet (j+1) 0 x.2 z) :
    let X := h.adjustedForm U c hj.le (s.grid.arc_right j) v
    let Y := h.adjustedForm V c hj (s.grid.arc_left (j+1)) v
    ‖(Y (Cubic.Warm.sample x)).value z - (X (Cubic.Warm.sample x)).value z‖ ≤
      Real.exp (-(2*b)*A)/radiusTime (τ₀)^3 := by
  intro X Y
  have hu : ‖(p₁).G z‖ ≤ Real.exp A :=
    ((p₁).solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj (s.grid.arc_left (j+1))) q.beta.le).trans hq.beta)
  have he := hq.price zero_le_one (Alarm.Mass.pos (τ₀)) (by
    rw [jump_clock hj]; exact s.grid.unit _ hj)
  rw [zero_mul,Real.exp_zero,one_mul] at he
  unfold X Y adjustedForm
  rw [Shot.ordinary_read,Shot.ordinary_read]
  refine (Shot.ordinary_recoil (p₀) (p₁) z rfl rfl
    (Shot.markedSource (p₀) x.1) (Shot.markedSource (p₀) x.2)
    hu (hp.size x.1) (hp.potential hr hy)).trans (le_trans ?_ he)
  have hh : 1 ≤ Real.exp A := Real.one_le_exp s.pos.le
  have hc : Real.exp A^28 ≤ Real.exp A^36 := pow_le_pow_right₀ hh (by decide)
  linarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(γ*A^2))).le,
    mul_pos (pow_pos (Real.exp_pos A) 36) (Real.exp_pos (-(γ*A^2)))]

end Room
end Gauge
end Critical.Shield.Method.Vary

