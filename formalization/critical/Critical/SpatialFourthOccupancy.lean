import Critical.SpatialFourthCut

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthOccupancyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthOccupancyProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


def mass (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) :=
  Real.sqrt (∫ y in region x R w, (Q y)^2 ∂ν)

theorem mass_nn (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) :
    0 ≤ mass x R w Q := Real.sqrt_nonneg _

theorem occupied_l1 (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) :
    (∫ y in occupied x R w Q, |Q y| ∂ν) ≤
      Real.sqrt ((ν).real (occupied x R w Q))*mass x R w Q := by
  let μ := (ν).restrict (occupied x R w Q)
  have hi : Integrable (fun y => (Q y)^2) ν :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun y => |Q y|^2) μ := by
    simpa only [sq_abs] using (hi.restrict (s:=occupied x R w Q))
  have ha := (memLp_two_iff_integrable_sq Q.continuous.abs.aestronglyMeasurable).mpr he
  have hb : MemLp (fun _ => (1:ℝ)) 2 μ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun t => |Q t|) (μ:=μ)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => abs_nonneg _)
      (by simpa using hb) (by simpa using ha)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,μ,Measure.real,Measure.restrict_apply_univ,sq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact setIntegral_mono_set hi.integrableOn (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ hy => hy.1)

theorem occupied_energy (x : UnitTorus) (R : ℝ) (hw : 0 < w) (Q : C(UnitTorus,ℝ))
    (hu : ∀ᵐ y ∂ν, ‖u y‖ ≤ C) :
    |∫ y, cut x R w Q y * ‖u y‖^2 ∂ν| ≤
      (C^2*Real.sqrt ((ν).real (occupied x R w Q)))*mass x R w Q := by
  let E := occupied x R w Q
  have hE := occupied_measurable x R w Q
  have hi : Integrable (fun y => |Q y|) ν :=
    Q.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hi.const_mul (C^2)).indicator (s:=E) hE) ?_).trans ?_
  · filter_upwards [hu] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖u y‖)]
    by_cases h : y ∈ E
    · rw [Set.indicator_of_mem h,mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy 2) (cut_size x R w Q y)
        (abs_nonneg _) (sq_nonneg _)
    · rw [Set.indicator_of_not_mem h]
      by_cases he : y ∈ region x R w
      · have hz : Q y = 0 := Classical.byContradiction fun he' => h ⟨he,he'⟩
        simp [cut,hz]
      · simp [cut_far Q hw he]
  rw [integral_indicator hE,integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (occupied_l1 x R w Q) (sq_nonneg _)

end Gate
end Critical.Shield.Spatial
