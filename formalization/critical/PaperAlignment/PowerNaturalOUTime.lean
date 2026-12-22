import PaperAlignment.PowerNaturalMehler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Critical.Tangent.Turn
open MeasureTheory ProbabilityTheory PAM4D Filter Set
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 630000

def ouAngle (t : ℝ) := Real.arccos (Real.exp (-t))
def ouDensity (t : ℝ) := Real.exp (-t) / Real.sqrt (1 - Real.exp (-2*t))

private theorem inverse_angle {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt Real.arccos (-(1 / Real.sqrt (1-x^2))) x := by
  have hh : 0 < Real.sin (Real.arccos x) := by
    rw [Real.sin_arccos,Real.sqrt_pos];nlinarith only [hx,hu]
  have he := (Real.hasDerivAt_cos (Real.arccos x)).of_local_left_inverse
    Real.continuous_arccos.continuousAt (neg_ne_zero.mpr hh.ne')
    (by filter_upwards [lt_mem_nhds hx,gt_mem_nhds hu] with y hy hy'
        exact Real.cos_arccos (by linarith only [hy]) hy'.le)
  simpa only [Real.sin_arccos,inv_neg,one_div] using he

theorem ouAngle_deriv (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt ouAngle (ouDensity t) (Ioi 0) t := by
  have hp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have he := (inverse_angle (Real.exp_pos _) hp).comp t
    ((hasDerivAt_id' t).neg.exp)
  have hf : -2*t = -t + -t := by ring
  unfold ouDensity
  rw [hf,Real.exp_add,←sq]
  convert he.hasDerivWithinAt using 1
  ring

theorem ouAngle_image : ouAngle '' Ioi 0 = Ioo 0 (Real.pi/2) := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨Real.arccos_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)),
      Real.arccos_lt_pi_div_two.mpr (Real.exp_pos _)⟩
  rintro ⟨hx,hu⟩
  have hp := Real.pi_pos
  have hs : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx,hp],hu⟩
  have he : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hu.le hx
  refine ⟨-Real.log (Real.cos x),neg_pos.mpr (Real.log_neg hs he),?_⟩
  rw [ouAngle,neg_neg,Real.exp_log hs,Real.arccos_cos hx.le (by linarith only [hu,hp])]

theorem ouAngle_injective : InjOn ouAngle (Ioi 0) := by
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : Real.cos (ouAngle x) = Real.exp (-x) := by
    apply Real.cos_arccos
    · linarith only [Real.exp_pos (-x)]
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le
  intro x hx y hy h
  exact neg_injective (Real.exp_injective ((he x hx).symm.trans ((congrArg Real.cos h).trans (he y hy))))

theorem angle_to_time (F : ℝ → ℝ) (hf : Integrable F arc) :
    IntegrableOn (fun t => ouDensity t * F (ouAngle t)) (Ioi 0) ∧
    (∫ t, F t ∂arc) = ∫ t in Ioi 0, ouDensity t * F (ouAngle t) := by
  have he : volume.restrict (ouAngle '' Ioi 0) = arc := by
    rw [ouAngle_image];exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    ouAngle_deriv ouAngle_injective F
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    ouAngle_deriv ouAngle_injective F
  have hn (t : ℝ) : |ouDensity t| = ouDensity t := abs_of_nonneg (by unfold ouDensity;positivity)
  simp only [IntegrableOn,he,hn,smul_eq_mul] at hi hh
  exact ⟨hi.mp hf,hh⟩

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y : α → ℝ} (r : Turn μ ρ)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} (W : WhiteNoiseLaw ν ρ)

/-- Pointwise OU domination on the full infinite time interval. -/
theorem T_OU_time (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    ∀ᵐ a ∂μ, IntegrableOn (fun t => ouDensity t * r.mehlerRMS Y a (ouAngle t)) (Ioi 0) ∧
      ‖r.primitive (stamp W) Y a‖ ≤ ∫ t in Ioi 0,
        Real.exp (-t) / Real.sqrt (1 - Real.exp (-2*t)) *
        Real.sqrt (∫ x, Y (r.mix (-Real.arccos (Real.exp (-t))) (a,x)).1 ^ 2 ∂ρ) := by
  filter_upwards [r.T_OU_point W hY hy] with a ha
  obtain ⟨hi,he⟩ := angle_to_time _ ha.1
  exact ⟨hi,ha.2.trans_eq he⟩

end Critical.Tangent.Turn
end
