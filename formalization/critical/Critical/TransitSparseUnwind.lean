import Critical.TransitSparsePure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseUnwindInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Backheat

def pull : UnitTorusOperator :=
  1 - increment a b z * a.G z

theorem pull_eq (f : UnitTorusL2) :
    pull a b z f = smooth a b z f - (a.b.V z - b.b.V z) (a.G z f) := by
  simp only [pull,smooth,increment,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  abel

def mixed (L U R : UnitTorusOperator) :=
  ((-((a.base^2)⁻¹*b.base^2):ℝ):ℂ) • (L.adjoint * (U * R))

def cross (T U : UnitTorusOperator) :=
  mixed a b (a.G z) U (T * pull a b z) +
  mixed a b (T.adjoint * smooth a b z) U (a.G z)

theorem cross_entry (T U : UnitTorusOperator)
    (hu : ∀ f g, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ) (f g : UnitTorusL2) :
    ⟪f,cross a b z T U g⟫_ℂ =
    ((-((a.base^2)⁻¹*b.base^2):ℝ):ℂ) *
      (⟪U (a.G z f),T (pull a b z g)⟫_ℂ + ⟪smooth a b z f,T (U (a.G z g))⟫_ℂ) := by
  simp only [cross,mixed,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left,hu,mul_add]

/-- Pull both vectors through the deterministic part of the change.
The two remainders each have a single marked spatial cell. -/
theorem unwind (he : a.b.ref.D = b.b.ref.D) {s : Finset ℕ}
    (U : ℕ → UnitTorusOperator) (hU : a.b.V z - b.b.V z = ∑ l ∈ s, U l)
    (hu : ∀ l ∈ s, ∀ f g, ⟪U l f,g⟫_ℂ = ⟪f,U l g⟫_ℂ)
    (v : State) (V : UnitTorusOperator) :
    let T := sandwich b z v V
    sandwich a z v V = pure a b z T + ∑ l ∈ s, cross a b z T (U l) := by
  intro T
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  have h₀ : a.base^2 ≠ 0 := (sq_pos_of_pos a.base_pos).ne'
  have hr := restart a b z he v V V f g
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero] at hr
  have hh : ⟪f,sandwich a z v V g⟫_ℂ =
      (((a.base^2)⁻¹*b.base^2:ℝ):ℂ) * ⟪pull a b z f,T (pull a b z g)⟫_ℂ := by
    rw [Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
    change _ = _ * (_ * ⟪returned a b z f,sandwich b z v V (returned a b z g)⟫_ℂ)
    rw [← hr,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h₀)]
  rw [hh,ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.sum_apply,inner_sum]
  have hc := Finset.sum_congr (s₁:=s) (s₂:=s) rfl (fun l hl =>
    cross_entry a b z T (U l) (hu l hl) f g)
  rw [hc,← Finset.mul_sum,Finset.sum_add_distrib,← sum_inner,← ContinuousLinearMap.sum_apply,
    ← inner_sum,← map_sum,← ContinuousLinearMap.sum_apply,← hU,pure,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right,Complex.ofReal_neg,neg_mul]
  have h₁ := pull_eq a b z f
  have h₂ := pull_eq a b z g
  rw [← sub_eq_add_neg,← mul_sub]
  congr 1
  rw [h₁,inner_sub_left,h₂,map_sub,inner_sub_right]
  abel

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
