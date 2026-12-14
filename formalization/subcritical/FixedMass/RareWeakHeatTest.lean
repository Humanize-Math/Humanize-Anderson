import FixedMass.RareHeatContinuity
import FixedMass.RareWeakLimitTesting
import PAM4D.HeatMoment
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform approximation of compact smooth tests by the actual
Euclidean heat kernel and convergence of the local distribution pairing. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rareHeatFirstMoment_integrable :
    Integrable (fun z : Coordinates 4 => euclideanHeat4 1 z * ‖z‖) := by
  have hInt := euclideanHeat4_weight_integrable (r := 1) (t := 1) zero_lt_one zero_lt_one 1
  refine hInt.mono' ((euclideanHeat4_measurable 1).mul measurable_norm).aestronglyMeasurable
    (.of_forall fun z => ?_)
  change ‖euclideanHeat4 1 z * ‖z‖‖ ≤ heatWeight 1 1 z * euclideanHeat4 1 z
  rw [Real.norm_of_nonneg (mul_nonneg (euclideanHeat4_nonneg _ _) (norm_nonneg _)),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (euclideanHeat4_nonneg _ _)
  have hnorm : ‖z‖ ≤ Real.sqrt (squareSum z) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have h := Finset.single_le_sum (f := fun j : Fin 4 => (z j)^2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, squareSum] using Real.sqrt_le_sqrt h
  exact hnorm.trans (by simp only [heatWeight,pow_one,div_one]; linarith)

theorem exists_rareSmoothTest_uniform_heat_error (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Coordinates 4),
      ‖rareScaledHeatFn t k.value x-k.value x‖ ≤ C * Real.sqrt t := by
  let g := k.value
  have hCont : Continuous g := k.smooth.continuous
  have hDeriv : Continuous (fderiv ℝ g) := k.smooth.continuous_fderiv (by simp)
  have hd : HasCompactSupport (fderiv ℝ g) := k.compact.fderiv (𝕜 := ℝ)
  obtain ⟨B,hB⟩ := hd.exists_bound_of_continuousOn hDeriv.continuousOn
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuousOn hCont.continuousOn
  let L := max B 0
  let M := max A 0
  have hL : 0 ≤ L := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hLip₀ (x : Coordinates 4) : ‖fderiv ℝ g x‖ ≤ L := by
    by_cases h : x ∈ tsupport (fderiv ℝ g)
    · exact (hB x h).trans (le_max_left _ _)
    · have hZero : fderiv ℝ g x = 0 :=
        Classical.not_not.mp (fun hn => h (subset_closure (show x ∈ Function.support (fderiv ℝ g) from hn)))
      rw [hZero,norm_zero]
      exact hL
  have hVal (x : Coordinates 4) : ‖g x‖ ≤ M := by
    by_cases h : x ∈ tsupport g
    · exact (hA x h).trans (le_max_left _ _)
    · have hZero : g x = 0 :=
        Classical.not_not.mp (fun hn => h (subset_closure (show x ∈ Function.support g from hn)))
      rw [hZero,norm_zero]
      exact hM
  have hdif : Differentiable ℝ g := k.smooth.differentiable (by simp)
  have hLip (x y : Coordinates 4) : ‖g y-g x‖ ≤ L * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set (Coordinates 4)))
      (fun z _ => hdif z) (fun z _ => hLip₀ z) convex_univ (mem_univ x) (mem_univ y)
  let I := ∫ z : Coordinates 4, euclideanHeat4 1 z * ‖z‖
  have hI : 0 ≤ I := integral_nonneg fun z => mul_nonneg (euclideanHeat4_nonneg _ _) (norm_nonneg _)
  refine ⟨L*I,mul_nonneg hL hI,fun t x => ?_⟩
  let K := euclideanHeat4 1
  let v (z : Coordinates 4) := x-Real.sqrt t • z
  have hInt : Integrable (fun z => K z * g (v z)) := by
    apply ((euclideanHeat4_integrable zero_lt_one).mul_const M).mono'
      (((euclideanHeat4_measurable 1).mul (hCont.measurable.comp
        (measurable_const.sub (measurable_const.smul measurable_id)))).aestronglyMeasurable)
    exact .of_forall fun z => by
      change ‖K z * g (v z)‖ ≤ K z * M
      rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg 1 z)]
      exact mul_le_mul_of_nonneg_left (hVal _) (euclideanHeat4_nonneg _ _)
  have hE : rareScaledHeatFn t g x - g x = ∫ z : Coordinates 4, K z * (g (v z)-g x) := by
    rw [rareScaledHeatFn]
    change (∫ z, K z * g (v z)) - g x = _
    simp only [mul_sub]
    rw [integral_sub hInt ((euclideanHeat4_integrable zero_lt_one).mul_const (g x)),integral_mul_const,
      show (∫ z, K z) = 1 from euclideanHeat4_integral zero_lt_one,one_mul]
  change ‖rareScaledHeatFn t g x - g x‖ ≤ _
  rw [hE]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (rareHeatFirstMoment_integrable.const_mul (L*Real.sqrt t))
    (.of_forall fun z => ?_)).trans_eq ?_)
  · change ‖K z * (g (v z)-g x)‖ ≤ (L*Real.sqrt t) * (K z * ‖z‖)
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg 1 z)]
    have hZ := hLip x (v z)
    dsimp only [v] at hZ
    rw [sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hZ
    exact (mul_le_mul_of_nonneg_left hZ (euclideanHeat4_nonneg _ _)).trans_eq (by ring)
  · rw [integral_const_mul]
    change (L*Real.sqrt t)*I = (L*I)*Real.sqrt t
    ring

end FixedMass
