import Critical.AlarmForceFactor
import Critical.ContactCrudeOrigin

/-! The complex connected density equals the ordered four-variable
cumulant. The conjugations on the first two variables are essential. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Alarm.Mass Alarm.Mass.Force Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {Q : ProbabilityMeasure Z} {B : ℝ}
  {F : Z → Edge → ℂ}
local notation "ν₀" => (Q : Measure Z)

private theorem paired {X Y : Z → ℂ} (hx : (∫ z, X z ∂ν₀) = 0) :
    uvOrderedCumulant ν₀ ![X,Y] = (∫ z, X z*Y z ∂ν₀) := by
  rw [uvOrderedCumulant_two]
  change _ - (∫ z, X z ∂ν₀)*_ = _
  rw [hx,zero_mul,sub_zero]
  rfl

theorem identity (h : ∀ p, CBound (fun z => F z p) B)
    (hz : ∀ p, (∫ z, F z p ∂ν₀) = 0) (t : Four) :
    truncated Q F t = uvOrderedCumulant ν₀
      ![fun z => conj (F z t.1.1),fun z => conj (F z t.1.2),
        fun z => F z t.2.1,fun z => F z t.2.2] := by
  let X (z : Z) := conj (F z t.1.1)
  let Y (z : Z) := conj (F z t.1.2)
  let U (z : Z) := F z t.2.1
  let V (z : Z) := F z t.2.2
  have hx : (∫ z, X z ∂ν₀) = 0 := by unfold X; rw [integral_conj,hz,map_zero]
  have hy : (∫ z, Y z ∂ν₀) = 0 := by unfold Y; rw [integral_conj,hz,map_zero]
  have hh := split_four (μ := ν₀) (X := X) (Y := Y) (U := U) (V := V)
    (h t.1.1).conjugate (h t.1.2).conjugate (h t.2.1) (h t.2.2) (hz _) (hz _)
  rw [hx,hy,zero_mul,mul_zero,add_zero,add_zero,paired hx,paired hy,paired hx,paired hy] at hh
  have h₀ (z : Z) : diagonal F z t = (X*Y) z * (U*V) z := by
    simp only [diagonal,four,map_mul,Pi.mul_apply,X,Y,U,V]
  have h₁ (z : Z × Z) : direct F z t = (X*Y) z.1 * (U*V) z.2 := by
    simp only [direct,four,map_mul,Pi.mul_apply,X,Y,U,V]
  have h₂ (z : Z × Z) : parallel F z t = (X z.1*U z.1) * (Y z.2*V z.2) := by
    simp only [parallel,four,map_mul,X,Y,U,V]
    ring
  have h₃ (z : Z × Z) : reversePair F z t = (X z.1*V z.1) * (Y z.2*U z.2) := by
    simp only [reversePair,four,map_mul,X,Y,U,V]
    ring
  unfold truncated
  simp_rw [h₀,h₁,h₂,h₃]
  rw [integral_prod_mul (X*Y) (U*V),integral_prod_mul (fun z => X z*U z) (fun z => Y z*V z),
    integral_prod_mul (fun z => X z*V z) (fun z => Y z*U z),← covariance,hh]
  change uvOrderedCumulant ν₀ ![X,Y,U,V] + _ + _ - _ - _ = uvOrderedCumulant ν₀ ![X,Y,U,V]
  ring

end Critical.Shield.Method.Cluster
