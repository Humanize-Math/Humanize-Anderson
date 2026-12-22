import Critical.TangentFlowWarmEnvelope
import Critical.ContactScalarVariance
import Critical.TangentFlowWarmAdapter

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdWarmSandwichInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (z : Z) (E : Set Z) (v : State) (M : Z → Op)

/-- Ordinary and marked columns use the same Green normalization. -/
def ordinaryColumn (k : I) := (((a.base^2)⁻¹:ℝ):ℂ) •
  ((a.G z-a.a.shortGreen a.s) (e k))

def movingColumn (k : I) :=
  E.indicator (fun x => sandwich a x v (M x) (e k)) z

theorem ordinary_entry (l k : I) :
    ⟪e l,a.field z (e k)⟫_ℂ =
      (a.base^2/(shortAt a l*shortAt a k)) • ⟪e l,ordinaryColumn a z k⟫_ℂ := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  have hc : ⟪e l,a.a.shortGreen a.s (a.field z (e k))⟫_ℂ =
      (shortAt a l:ℂ)*⟪e l,a.field z (e k)⟫_ℂ := by
    rw [← a.a.sym_short,a.a.shortGreen_mode,inner_smul_left,Complex.conj_ofReal]
    rfl
  rw [ordinaryColumn,he,ContinuousLinearMap.mul_apply,a.a.shortGreen_mode,map_smul,
    ContinuousLinearMap.mul_apply,inner_smul_right,inner_smul_right,hc,Complex.real_smul]
  change _ = _ * (_ * ((shortAt a k:ℂ)*_))
  push_cast
  have h₀ := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr (short_pos a k).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (short_pos a l).ne'
  field_simp
  ring

theorem moving_entry (l k : I) :
    (Cubic.readings a.a a.b.V v E M (-a.s) l k).tangent z =
      (a.base^2/(shortAt a l*shortAt a k)) • ⟪e l,movingColumn a z E v M k⟫_ℂ := by
  rw [flow_read,movingColumn]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,inner_zero_right,smul_zero]

theorem swap_motion (h : z ∈ E → ∀ u w, ⟪M z u,w⟫_ℂ = ⟪u,M z w⟫_ℂ) (l k : I) :
    conj ((Cubic.readings a.a a.b.V v E M (-a.s) l k).tangent z) =
      (Cubic.readings a.a a.b.V v E M (-a.s) k l).tangent z := by
  change conj (Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) l k) =
    Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) k l
  simp only [Cubic.marked,Cubic.tested]
  by_cases hz : z ∈ E
  · simp only [Set.indicator_of_mem hz]
    rw [inner_conj_symm,Cubic.drive,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,h hz,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem hz]

end Critical.Shield.Method.Vary.Gauge.Shot
