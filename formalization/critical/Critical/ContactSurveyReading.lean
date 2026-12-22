import Critical.ContactSurveyStamp

/-! Estimate a probe reading using the global unweighted first cumulant.
The prefactor can grow with the number of preceding mesh arcs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

open Contact.HeatBudget
variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem stamp_mean (h : b.p.Origin W φ L B) (hmv : MovingProbes m)
    (d : ℕ) {α : ℝ} (hα : 0 < α) (h₁ : 1/8 ≤ α) (f g : EuclideanRealL2) :
    let V := b.effAt d
    let A := ∫ z, ‖tensor (I := Fin 1) (supply P) V (top b d) z‖
    |∫ z, ⟪b.observedAt d hα z f,g⟫_ℝ ∂supply P| ≤ Real.exp (2*d)*(b.stamp d*A)*‖g‖*‖f‖ := by
  intro V A
  obtain ⟨z₀,_⟩ := Filter.Eventually.exists
    (Filter.Eventually.of_forall (f := ae (supply P)) (fun _ => trivial))
  let w := b.site.window z₀
  let T := torusFourierHeat (L := 1) _ (mul_nonneg hα.le (b.stamp_pos d).le)
  have he (z) : ⟪b.observedAt d hα z f,g⟫_ℝ =
      b.time * (⟪T (w.view.adjoint g),V z (T (w.view.adjoint f))⟫_ℂ).re := by
    rw [Flux.observed h,Flux.final_field h]
    simp only [Flux.input,Visit.heatAt,terminalSmoothing_eq_torusFourierHeat]
    rfl
  have ht : 0 < b.time := b.p.r.pos _
  have hx : radiusTime (top b d)/16 ≤ α * b.stamp d := by
    rw [top_time]
    linarith only [mul_le_mul_of_nonneg_right h₁ (b.stamp_pos d).le,b.stamp_pos d]
  obtain ⟨hc,hs⟩ := stamp_control h hmv d
  have hh := hc.test_mean (supply P) hs (mul_nonneg hα.le (b.stamp_pos d).le) hx
    (w.view.adjoint g) (w.view.adjoint f)
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  simp_rw [he]
  rw [integral_const_mul,abs_mul,abs_of_pos ht]
  refine (mul_le_mul (stamp_bound b d) hh (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (b.stamp_pos d).le)).trans ?_
  simp only [← mul_assoc]
  have hp := mul_nonneg (mul_nonneg (Real.exp_pos (2*d)).le (b.stamp_pos d).le) hA
  exact mul_le_mul (mul_le_mul_of_nonneg_left (w.lift_norm g) hp)
    (w.lift_norm f) (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))

end Critical.Shield.Method
