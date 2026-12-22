import Critical.JointOffPoints
import Critical.JointOffJumps
import FixedMass.PhysicalNonlinearCoarseWeights
import FixedMass.PhysicalMarkedTestedFlow

/-! A common linear observable along a retained arc. The two endpoints
of a jump and the velocities of the arcs are tested with the very same
functional. At a running heat time θ the residual tensor removes θ on
both sides of the measured potential. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


structure Probe (R T : ℝ) where
  eval : UnitTorusOperator →L[ℝ] ℝ
  test : ℝ → Test
  left : ∀ θ ∈ Icc 0 (R^2/8), ∀ u v,
    ‖test θ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u
  pair : ∀ {θ : ℝ} (ht : 0 < θ), θ ≤ R^2/8 → ∀ V : UnitTorusOperator,
    physicalFullKernelCellPairing ht (fun _ : Unit => V) (test θ) univ () = eval V
  meas : ∀ {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator},
    (∀ u, Measurable (fun z => V z u)) → Measurable (fun z => eval (V z))

variable {R T : ℝ}

theorem Probe.observed_eq (d : Probe R T) {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ R^2/8) (V : Z → UnitTorusOperator) :
    observed μ id (raw ht ∘ V) (d.test θ) =
      centeredKernelStatistic μ (fun z => d.eval (V z)) :=
  congrArg (centeredKernelStatistic μ) (funext fun z => d.pair ht hu (V z))

/-- Smooth compact profiles dilated to the endpoint radius R. All heat
times are bounded below after stripping off the running heat time. -/
theorem probes {I : Type} [Fintype I] {D : ℝ} (hD : 0 ≤ D)
    (a : I → ℝ) (f g : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfi : ∀ i, Integrable (f i)) (hgi : ∀ i, Integrable (g i))
    (hf₀ : ∀ i y, D < ‖y‖ → f i y = 0) (hg₀ : ∀ i y, D < ‖y‖ → g i y = 0)
    (F G : I → ℝ≥0) (hF : ∀ i, LipschitzWith (F i) (f i)) (hG : ∀ i, LipschitzWith (G i) (g i)) :
    ∃ T : ℝ, 0 < T ∧ ∀ {R : ℝ} [Fact (0 < (1:ℝ)/R)], 0 < R → R ≤ 1 →
      let f' (i : I) := unitCoarseDilatedHeatProfile (r := R) (show (0:ℝ) < 1/8 by norm_num)
        (f i) (hf i) (hfi i)
      let g' (i : I) := unitCoarseDilatedHeatProfile (r := R) (show (0:ℝ) < 1/8 by norm_num)
        (g i) (hg i) (hgi i)
      ∃ d : Probe R T, d.eval = physicalMixedHeatTensorFunctional (fun i => R⁻¹^2*a i)
        f' g' (fun _ => R^2/8) (fun _ => R^2/8) (fun _ => by positivity) (fun _ => by positivity) := by
  obtain ⟨T,hT,ht⟩ := exists_physicalResidualTensorTest_dilatedHeatProfile_bound
    (show (0:ℝ) < 1/8 by norm_num) (show (0:ℝ) < 1/4 by norm_num)
    hD a f g hf hg hfi hgi hf₀ hg₀ F G hF hG
  refine ⟨T,hT,?_⟩
  intro R _ hR hu f' g'
  have hu' : 2*Real.sqrt (1/4) ≤ 1/R := by
    calc
      _ ≤ 2*(1/2:ℝ) := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
        ⟨by norm_num,by norm_num⟩) zero_le_two
      _ ≤ _ := (le_div_iff₀ hR).mpr (by linarith)
  let c (i : I) := R⁻¹^2*a i
  let s (_ : I) := R^2/8
  let hs (i : I) : 0 ≤ s i := by unfold s; positivity
  refine ⟨⟨physicalMixedHeatTensorFunctional c f' g' s s hs hs,
    physicalResidualTensorTest c f' g' s s,?_,?_,?_⟩,rfl⟩
  · intro θ hθ
    have h₀ (i : I) : θ ≤ s i := hθ.2
    have h₁ (i : I) : (s i-θ)/R^2+1/8 ∈ Icc (1/8:ℝ) (1/4) := by
      refine ⟨le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr (h₀ i)) (sq_nonneg _)),?_⟩
      rw [← le_sub_iff_add_le,div_le_iff₀ (sq_pos_of_pos hR)]
      unfold s
      linarith only [hθ.1]
    exact ht hR hu' (fun _ => 1/8) (fun _ => 1/8) s s (fun _ => by norm_num)
      (fun _ => by norm_num) h₀ h₀ h₁ h₁
  · intro θ hθ hu V
    rw [physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ c f' g' s s
      (fun _ => hu) (fun _ => hu),physicalMixedHeatTensorFunctional_apply]
  · intro Z _ V hm
    exact measurable_physicalMixedHeatTensor_of_measurable_apply V hm c f' g' s s hs hs

end Critical.Shield.Alarm.OffBall.Source
