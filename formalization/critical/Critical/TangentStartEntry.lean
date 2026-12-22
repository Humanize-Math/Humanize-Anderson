import Critical.TransitPointBlock
import Critical.TangentStartGraph

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartEntryTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {F : Ω → Op} {x x' : UnitTorus}

open Shield.Method.Vary Shield.Method.Vary.Gauge.Shot Trajectory.Body

def entry (y : Contact Ω δ) (T : Ω → Op) (x x' : UnitTorus) (z : Ω) : ℂ :=
  ((y.S^3:ℝ):ℂ) * ⟪Start.input y x,T z (Start.input y x')⟫_ℂ

theorem entry_add (x x' : UnitTorus) (z : Ω) :
    entry y (T+F) x x' z = entry y T x x' z + entry y F x x' z := by
  simp only [entry,Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,mul_add]

theorem entry_scale (x x' : UnitTorus) (z : Ω) (r : ℝ) :
    entry y (r • T) x x' z = (r:ℂ)*entry y T x x' z := by
  simp only [entry,Pi.smul_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_smul_right]
  ring

theorem entry_bound (hs : y.S ≤ 1) (v : Trajectory.Body) (x x' : UnitTorus) (z : Ω) :
    ‖entry y (fun z => sandwich y z v (T z)) x x' z‖ ≤
      4*(y.S*‖⟪resolved y x z,kineticJet v (lift y z (Start.input y x'))⟫_ℂ‖ +
      y.S*‖⟪resolved y x z,T z (resolved y x' z)⟫_ℂ‖) := by
  have hp := y.positive
  have hb := y.base_pos
  have he : y.S^3*(y.base^2)⁻¹ ≤ 4*y.S := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le (Shield.Spatial.base_bound y hs) 2) hp.le]
  rw [entry,sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ← green_symm,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),← mul_assoc,
    ← mul_add,← mul_assoc]
  refine mul_le_mul he ?_ (norm_nonneg _) (by positivity)
  rw [inner_add_right]
  exact norm_add_le _ _

def Paired (P : ProbabilityMeasure Ω) (E : Set Ω) (y : Contact Ω δ) (T : Ω → Op)
    (C : ℝ) : Prop :=
  ∀ x x', Major P E 128 (fun z => ‖entry y T x x' z‖) C

theorem Paired.add (h : Paired P E y T C) (k : Paired P E y F A) :
    Paired P E y (T+F) (C+A) := by
  intro x x'
  refine ((h x x').add (k x x')).mono le_rfl (.of_forall fun z => ?_)
  rw [entry_add]
  exact norm_add_le _ _

theorem Paired.scale (h : Paired P E y T C) (r : ℝ) : Paired P E y (r • T) (|r| * C) := by
  intro x x'
  refine ((h x x').scale (abs_nonneg r)).mono le_rfl (.of_forall fun z => ?_)
  rw [entry_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem Paired.less (h : Paired P E y T C) (ha : C ≤ A) : Paired P E y T A :=
  fun x x' => (h x x').less ha

def Test (P : ProbabilityMeasure Ω) (E : Set Ω) (y : Contact Ω δ) (T : Ω → Op)
    (C : ℝ) : Prop :=
  ∀ x x', Major P E 128 (fun z => y.S*‖⟪resolved y x z,T z (resolved y x' z)⟫_ℂ‖) C

theorem Trial.paired {G : Ω → Op} (h : Trial P E y F T C γ ℓ) (v : Trajectory.Body)
    (k : Test P E y G A) : Paired P E y (fun z => sandwich y z v (G z))
      (4*(graphPrice C*‖kinetic v‖ + A)) := by
  intro x x'
  refine (((h.motion v x x').add (k x x')).scale (by norm_num : (0:ℝ) ≤ 4)).mono le_rfl
    (.of_forall fun z => ?_)
  exact entry_bound h.small v x x' z

end Critical.Trajectory.FirstContact.Outer.Start
