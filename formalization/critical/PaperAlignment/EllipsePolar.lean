import PaperAlignment.EllipsePolarWedge

/-! A radial continuous probability density on ℝ⁴ induces the uniform
distribution of the ratio of squared lengths on complementary planes. -/
noncomputable section
namespace Critical.Shape.Ellipse
open MeasureTheory Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 550000
local notation "X" => PAM4D.Coordinates 4
local notation "Y" => PAM4D.Coordinates 2

def radialPoint (s : ℝ) : X := fun i => if i = 0 then Real.sqrt s else 0

theorem point_cont : Continuous radialPoint := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simpa only [radialPoint,h,if_true] using Real.continuous_sqrt
  simp only [radialPoint,h,if_false]
  exact continuous_const

theorem square_nonnegative (x : X) : 0 ≤ square x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radial_eq {f : X → ℝ} (hr : Radial f) (x : X) :
    (f ∘ radialPoint) (square x) = f x := by
  apply hr
  rw [square_split]
  simp [radialPoint,Real.sq_sqrt (square_nonnegative x)]

theorem fraction_measurable : Measurable fraction := by
  unfold fraction square
  fun_prop

theorem radial_average {f : X → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hn : (∫ x, f x) = 1) (hr : Radial f) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) :
    (∫ x, f x * F (fraction x)) = ∫ t in (0:ℝ)..1, F t := by
  let g := f ∘ radialPoint
  let G := fun u => F (min 1 (max 0 u))
  have hg : Continuous g := hc.comp point_cont
  have hG : Continuous G := by
    exact hF.comp_continuous (f:=fun u => min 1 (max 0 u)) (by fun_prop)
      fun u => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have he {t} (ht : t ∈ Icc (0:ℝ) 1) : G t = F t := by
    dsimp [G]
    rw [max_eq_right ht.1,min_eq_right ht.2]
  have h₀ (x) : g (square x) = f x := radial_eq hr x
  have h₁ (x) : G (fraction x) = F (fraction x) := he (fraction_mem x)
  have heq : (∫ t in (0:ℝ)..1, G t) = ∫ t in (0:ℝ)..1, F t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => he ht
  have ha := radial_formula g (fun _ => 1) hg continuous_const (by simpa only [h₀,mul_one] using hi)
  simp only [h₀,mul_one,hn,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at ha
  have hi' : Integrable fun x => g (square x) * G (fraction x) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    simp_rw [h₀,mul_comm (f _)]
    refine hi.bdd_mul' (c:=C) (hG.measurable.comp fraction_measurable).aestronglyMeasurable ?_
    exact .of_forall fun x => by rw [h₁];exact hC _ (fraction_mem x)
  have ha' := radial_formula g G hg hG hi'
  simpa only [h₀,h₁,heq,← ha,one_mul] using ha'

end Critical.Shape.Ellipse
end
