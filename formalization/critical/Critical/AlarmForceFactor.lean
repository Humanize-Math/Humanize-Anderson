import Critical.AlarmForceSplit
import PAM4D.UVBinaryCumulant

/-! Splitting two scalar observations before any spatial integration. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y U V : Z → ℂ} {A B C D : ℝ}

theorem split_two (μ : Measure Z) [IsProbabilityMeasure μ]
    (x : CBound X A) (y : CBound Y B) (u : CBound U C) :
    covariance μ (X*Y) U =
      uvOrderedCumulant μ ![X,Y,U] + (∫ z, X z ∂μ) * uvOrderedCumulant μ ![Y,U] +
        uvOrderedCumulant μ ![X,U] * (∫ z, Y z ∂μ) := by
  let f := ![U,U]
  have h₁ := x.nonneg
  have h₂ := y.nonneg
  have h₃ := u.nonneg
  have hm : ∀ i, Measurable (f i) := by intro i; fin_cases i <;> exact u.meas
  have hM : ∀ i z, ‖f i z‖ ≤ A+B+C := by
    intro i z
    have hu := (u.size z).trans (le_add_of_nonneg_left (by positivity : 0 ≤ A+B))
    fin_cases i <;> exact hu
  have he := uvOrderedCumulant_update_mul_eq_split μ f X Y 0 hm x.meas y.meas
    (by positivity : 0 ≤ A+B+C) hM (fun z => (x.size z).trans (by linarith))
    (fun z => (y.size z).trans (by linarith))
  rw [show (fun a b : Fin 2 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 2)) from Subsingleton.elim _ _] at he
  rw [orderedCumulantSplitSource_fin_two,uvOrderedCumulant_two] at he
  exact he

theorem split_three (μ : Measure Z) [IsProbabilityMeasure μ]
    (x : CBound X A) (y : CBound Y B) (u : CBound U C) (v : CBound V D) :
    uvOrderedCumulant μ ![X*Y,U,V] =
      uvOrderedCumulant μ ![X,Y,U,V] +
      (∫ z, X z ∂μ)*uvOrderedCumulant μ ![Y,U,V] +
      uvOrderedCumulant μ ![X,U,V]*(∫ z, Y z ∂μ) +
      uvOrderedCumulant μ ![X,U]*uvOrderedCumulant μ ![Y,V] +
      uvOrderedCumulant μ ![X,V]*uvOrderedCumulant μ ![Y,U] := by
  let f := ![U,U,V]
  have h₁ := x.nonneg
  have h₂ := y.nonneg
  have h₃ := u.nonneg
  have h₄ := v.nonneg
  have hm : ∀ i, Measurable (f i) := by intro i; fin_cases i <;> first | exact u.meas | exact v.meas
  have hM : ∀ i z, ‖f i z‖ ≤ A+B+C+D := by
    intro i z
    have hu := (u.size z).trans (show C ≤ A+B+C+D by linarith)
    have hv := (v.size z).trans (show D ≤ A+B+C+D by linarith)
    fin_cases i <;> first | exact hu | exact hv
  have he := uvOrderedCumulant_update_mul_eq_split μ f X Y 0 hm x.meas y.meas
    (by positivity : 0 ≤ A+B+C+D) hM (fun z => (x.size z).trans (by linarith))
    (fun z => (y.size z).trans (by linarith))
  have hi : update f 0 (X*Y) = ![X*Y,U,V] := by
    funext j
    fin_cases j <;> rfl
  rw [show (fun a b : Fin 3 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 3)) from Subsingleton.elim _ _] at he
  rw [hi,orderedCumulantSplitSource_fin_three] at he
  exact he

private def cycle : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem triple_centered (x : CBound X A) (u : CBound U C) (v : CBound V D)
    (hu : (∫ z, U z ∂μ) = 0) (hv : (∫ z, V z ∂μ) = 0) :
    covariance μ X (U*V) = uvOrderedCumulant μ ![X,U,V] := by
  have he := split_two μ u v x
  have hi : ![U,V,X] = ![X,U,V] ∘ cycle := by
    funext i
    fin_cases i <;> rfl
  rw [hu,hv,zero_mul,mul_zero,add_zero,add_zero,hi,uvOrderedCumulant_reindex] at he
  refine Eq.trans ?_ he
  simp only [covariance,mul_comm]

theorem split_four (x : CBound X A) (y : CBound Y B) (u : CBound U C) (v : CBound V D)
    (hu : (∫ z, U z ∂μ) = 0) (hv : (∫ z, V z ∂μ) = 0) :
    covariance μ (X*Y) (U*V) =
      uvOrderedCumulant μ ![X,Y,U,V] +
      (∫ z, X z ∂μ)*uvOrderedCumulant μ ![Y,U,V] +
      uvOrderedCumulant μ ![X,U,V]*(∫ z, Y z ∂μ) +
      uvOrderedCumulant μ ![X,U]*uvOrderedCumulant μ ![Y,V] +
      uvOrderedCumulant μ ![X,V]*uvOrderedCumulant μ ![Y,U] :=
  (triple_centered (x.product y) u v hu hv).trans (split_three μ x y u v)

end Critical.Shield.Alarm.Mass.Force
