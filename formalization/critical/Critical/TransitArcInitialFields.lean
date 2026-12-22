import Critical.TransitArcInitialCap
import Critical.TransitArcFirstLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellFieldsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}

def firstField (x : State) (z : ℕ → Ω) : C(UnitTorus,ℂ) :=
  let i := (record s.pos x).i
  clampedPotential B i.strength i.ε (φ.sample (Seed.copy W 0) i.ε z)

theorem firstField_eq (hx : Inside N x) (z : ℕ → Ω) (u : UnitTorus) :
    s.firstField x z u = underCap (capLimit B N) x.2.1
      (φ.sample (Seed.copy W 0) (Real.exp (-N)) z u) := by
  have hi : coupling (record s.pos x).i.strength (record s.pos x).i.ε = x.2.1 :=
    (values s.pos _ hx).2.1
  simp only [firstField,clampedPotential,ContinuousMap.coe_mk,neg_div,hi]
  rw [record_scale]
  rfl

theorem first_mul (hx : Inside N x) (z : ℕ → Ω) :
    (s.gridPhase 0 x).V z = -torusMultiplicationCLM (L:=1)
      (s.firstField x z - ContinuousMap.const UnitTorus ((x.1-1:ℝ):ℂ)) := by
  let i := (record s.pos x).i
  change -initialEffectivePotential B i.strength i.ε ((record s.pos x).c-1)
    (Resampling.field φ (Seed.copy W 0) i (restore W z)) = _
  rw [restore_field,(values s.pos _ hx).1]
  rfl

def firstDiff (x x' : State) (d : ℝ) (z : ℕ → Ω) : Op :=
  (d:ℂ) • ((s.gridPhase 0 x).V z - (s.gridPhase 0 x').V z)

theorem first_diff_mul (hx : Inside N x) (hx' : Inside N x') (d : ℝ) (z : ℕ → Ω) :
    s.firstDiff x x' d z = -torusMultiplicationCLM (L:=1)
      ((d:ℂ) • (s.firstField x z - s.firstField x' z) -
        ContinuousMap.const UnitTorus ((d*(x.1-x'.1):ℝ):ℂ)) := by
  have he : ContinuousMap.const UnitTorus ((d*(x.1-x'.1):ℝ):ℂ) =
      (d:ℂ) • (ContinuousMap.const UnitTorus ((x.1-1:ℝ):ℂ) -
        ContinuousMap.const UnitTorus ((x'.1-1:ℝ):ℂ)) := by
    ext1 u
    simp only [ContinuousMap.const_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
      smul_eq_mul,← Complex.ofReal_sub,sub_sub_sub_cancel_right,Complex.ofReal_mul]
  rw [firstDiff,s.first_mul hx,s.first_mul hx',neg_sub_neg,← neg_sub,← map_sub,smul_neg,he,
    ← smul_sub,sub_sub_sub_comm,map_smul]

def cellNoise (φ : UnitTorusMollifier) := φ.exists_initialNoiseTest_scale.choose

theorem first_fourth (hx : Inside N x) (hi : Real.exp (-N)*(2*(φ.radius+3)) < 1)
    (hf : ‖f‖ ≤ 16*(Real.exp (-N))^2) :
    Fourth P₀ (fun z => (s.gridPhase 0 x).V z f)
      (512*(8*(cellNoise φ)^2*x.2.1^2+((x.1-1)*(Real.exp (-N))^2)^2)) := by
  let i := (record s.pos x).i
  have he : i.ε = Real.exp (-N) := record_scale s.pos _
  have hb : 0 ≤ capLimit B N := div_nonneg (s.start x).hb.le (sq_nonneg _)
  rw [← he]
  refine cap_fourth φ (Seed.copy W 0) i
    (φ.exists_initialNoiseTest_scale.choose_spec.2 _ i.positive (by rwa [he]))
    ((s.gridPhase 0 x).meas f) (by rwa [he]) ?_
  intro z
  rw [s.first_mul hx,ContinuousLinearMap.neg_apply,norm_neg,torusMultiplicationCLM_apply]
  apply cap_with_constant
  intro u
  rw [s.firstField_eq hx,he]
  exact underCap_size hb _ _

theorem first_diff_fourth (hx : Inside N x) (hx' : Inside N x') (d : ℝ)
    (hi : Real.exp (-N)*(2*(φ.radius+3)) < 1) (hf : ‖f‖ ≤ 16*(Real.exp (-N))^2) :
    Fourth P₀ (fun z => s.firstDiff x x' d z f)
      (512*(8*(cellNoise φ)^2*(d*(x.2.1-x'.2.1))^2+
        (d*(x.1-x'.1)*(Real.exp (-N))^2)^2)) := by
  let i := (record s.pos x).i
  have he : i.ε = Real.exp (-N) := record_scale s.pos _
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hm : Measurable (fun z => s.firstDiff x x' d z f) :=
    ((continuous_const (y := (d:ℂ))).smul (continuous_id (X := H₀))).measurable.comp
      (((s.gridPhase 0 x).meas f).sub ((s.gridPhase 0 x').meas f))
  rw [← he]
  refine cap_fourth φ (Seed.copy W 0) i
    (φ.exists_initialNoiseTest_scale.choose_spec.2 _ i.positive (by rwa [he]))
    hm (by rwa [he]) ?_
  intro z
  rw [s.first_diff_mul hx hx',ContinuousLinearMap.neg_apply,norm_neg,
    torusMultiplicationCLM_apply]
  apply cap_with_constant
  intro u
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,s.firstField_eq hx,
    s.firstField_eq hx',he,smul_eq_mul]
  exact underCap_change _ _ _ _ _

end Gauge
end Critical.Shield.Method.Vary
