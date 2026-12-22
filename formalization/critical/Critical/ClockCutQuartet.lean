import Critical.ClockCutSplit

/-! Product splitting for a fourth cumulant of bounded complex scalar observations. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y U V : Z → ℂ} {A B C D : ℝ}


theorem split_quartet (μ : Measure Z) [IsProbabilityMeasure μ]
    {W : Z → ℂ} {E : ℝ} (x : CBound X A) (y : CBound Y B) (u : CBound U C)
    (v : CBound V D) (w : CBound W E) :
    uvOrderedCumulant μ ![X*Y,U,V,W] =
      uvOrderedCumulant μ ![X,Y,U,V,W] +
      (∫ z, X z ∂μ) * uvOrderedCumulant μ ![Y,U,V,W] +
      uvOrderedCumulant μ ![X,U,V,W] * (∫ z, Y z ∂μ) +
      uvOrderedCumulant μ ![X,U] * uvOrderedCumulant μ ![Y,V,W] +
      uvOrderedCumulant μ ![X,V] * uvOrderedCumulant μ ![Y,U,W] +
      uvOrderedCumulant μ ![X,W] * uvOrderedCumulant μ ![Y,U,V] +
      uvOrderedCumulant μ ![Y,U] * uvOrderedCumulant μ ![X,V,W] +
      uvOrderedCumulant μ ![Y,V] * uvOrderedCumulant μ ![X,U,W] +
      uvOrderedCumulant μ ![Y,W] * uvOrderedCumulant μ ![X,U,V] := by
  let f := ![U,U,V,W]
  have h₁ := x.nonneg
  have h₂ := y.nonneg
  have h₃ := u.nonneg
  have h₄ := v.nonneg
  have h₅ := w.nonneg
  have hm : ∀ i, Measurable (f i) := by
    intro i; fin_cases i <;> first | exact u.meas | exact v.meas | exact w.meas
  have hM : ∀ i z, ‖f i z‖ ≤ A+B+C+D+E := by
    intro i z
    have hu := (u.size z).trans (show C ≤ A+B+C+D+E by linarith)
    have hv := (v.size z).trans (show D ≤ A+B+C+D+E by linarith)
    have hw := (w.size z).trans (show E ≤ A+B+C+D+E by linarith)
    fin_cases i <;> first | exact hu | exact hv | exact hw
  have he := uvOrderedCumulant_update_mul_eq_split μ f X Y 0 hm x.meas y.meas
    (by positivity : 0 ≤ A+B+C+D+E) hM (fun z => (x.size z).trans (by linarith))
    (fun z => (y.size z).trans (by linarith))
  have hi : update f 0 (X*Y) = ![X*Y,U,V,W] := by
    funext j
    fin_cases j <;> rfl
  rw [show (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 4)) from Subsingleton.elim _ _] at he
  rw [hi,orderedCumulantSplitSource_fin_four] at he
  exact he

end Critical.Shield.Alarm.Mass.Force

