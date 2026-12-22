import Critical.TransitSparseUnwind

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredDifferenceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (T L R : UnitTorusOperator)

def onColumns :=
  (((a.base^2)⁻¹*b.base^2:ℝ):ℂ) • (L.adjoint * (T * L))

def pairCost (U : UnitTorusOperator) :=
  mixed a b (a.G z) U (T * R) + mixed a b (T.adjoint * L) U (a.G z)

theorem pair_entry (U : UnitTorusOperator)
    (hu : ∀ f g, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ) (f g : UnitTorusL2) :
    ⟪f,pairCost a b z T L R U g⟫_ℂ =
    ((-((a.base^2)⁻¹*b.base^2):ℝ):ℂ) *
      (⟪U (a.G z f),T (R g)⟫_ℂ + ⟪L f,T (U (a.G z g))⟫_ℂ) := by
  simp only [pairCost,mixed,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left,hu,mul_add]

/-- Difference of two projected forms. This can be used twice to keep
all joint terms containing narrow insertions in the first interval. -/
theorem column_difference {s : Finset ℕ} (U : ℕ → UnitTorusOperator)
    (hu : ∀ l ∈ s, ∀ f g, ⟪U l f,g⟫_ℂ = ⟪f,U l g⟫_ℂ)
    (he : ∀ f, R f = L f - (∑ l ∈ s, U l) (a.G z f)) :
    onColumns a b T R = onColumns a b T L + ∑ l ∈ s, pairCost a b z T L R (U l) := by
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.sum_apply,inner_sum]
  have hc := Finset.sum_congr (s₁:=s) (s₂:=s) rfl (fun l hl =>
    pair_entry a b z T L R (U l) (hu l hl) f g)
  rw [hc,← Finset.mul_sum,Finset.sum_add_distrib,← sum_inner,← ContinuousLinearMap.sum_apply,
    ← inner_sum,← map_sum,← ContinuousLinearMap.sum_apply]
  simp only [onColumns,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right,Complex.ofReal_neg,neg_mul]
  rw [← sub_eq_add_neg,← mul_sub]
  congr 1
  rw [he f,inner_sub_left,he g,map_sub,inner_sub_right]
  abel

theorem on_pull (he : a.b.ref.D = b.b.ref.D) (v : State) (V : UnitTorusOperator) :
    sandwich a z v V = onColumns a b (sandwich b z v V) (pull a b z) := by
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  have h₀ : a.base^2 ≠ 0 := (sq_pos_of_pos a.base_pos).ne'
  have hr := restart a b z he v V V f g
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero] at hr
  rw [onColumns,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.mul_apply,
    Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  change _ = _ * (_ * ⟪returned a b z f,sandwich b z v V (returned a b z g)⟫_ℂ)
  rw [← hr,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h₀)]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
