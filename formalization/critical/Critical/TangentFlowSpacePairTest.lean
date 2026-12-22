import Critical.TangentFlowSpacePairSource
import Critical.TangentFlowSpacePairRule

noncomputable section
namespace Critical.Tangent.Cubic
open MeasureTheory Topology
open scoped NNReal
set_option maxHeartbeats 440000

variable {Ω E₀ : Type} [MeasurableSpace Ω] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {μ : Measure Ω} {U v : Ω → E₀} {F G : Ω → ℂ}
  {D E : Ω → E₀ →L[ℝ] ℂ} {K : ℝ}

/-- The same complex reading is used on every tape in the range of v. -/
structure Witness (v : Ω → E₀) (F : Ω → ℂ) (D : Ω → E₀ →L[ℝ] ℂ) where
  read : E₀ → ℂ
  actual : ∀ z, read (v z) = F z
  smooth : ContDiff ℝ 1 read
  derivative : ∀ z, HasFDerivAt read (D z) (v z)
  bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖F z‖ ≤ L ∧ ‖D z‖ ≤ L ∧
    ∀ x, ‖F z - F x‖ ≤ L * ‖v z - v x‖

namespace Witness

def linear (c : E₀ →L[ℝ] ℂ) (b : ℂ) (hv : ∀ z, ‖v z‖ ≤ K) :
    Witness v (fun z => c (v z) + b) (fun _ => c) where
  read x := c x + b
  actual _ := rfl
  smooth := c.contDiff.add contDiff_const
  derivative z := c.hasFDerivAt.add_const _
  bound := by
    refine ⟨max (‖c‖*K + ‖b‖) ‖c‖,le_max_of_le_right (norm_nonneg c),fun z => ⟨?_,le_max_right _ _,?_⟩⟩
    · exact le_max_of_le_left ((norm_add_le _ _).trans (add_le_add
        ((c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))) le_rfl))
    · intro x
      rw [add_sub_add_right_eq_sub,← map_sub]
      exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def difference (f : Witness v F D) (g' : Witness v G E) :
    Witness v (F-G) (D-E) where
  read x := f.read x - g'.read x
  actual z := by rw [f.actual,g'.actual]; rfl
  smooth := f.smooth.sub g'.smooth
  derivative z := (f.derivative z).sub (g'.derivative z)
  bound := by
    obtain ⟨a,ha,hh⟩ := f.bound
    obtain ⟨b,hb,hb'⟩ := g'.bound
    refine ⟨a+b,by positivity,fun z => ⟨?_,?_,?_⟩⟩
    · exact (norm_sub_le _ _).trans (add_le_add (hh z).1 (hb' z).1)
    · exact (norm_sub_le _ _).trans (add_le_add (hh z).2.1 (hb' z).2.1)
    · intro x
      simp only [Pi.sub_apply]
      rw [show (F z-G z)-(F x-G x)=(F z-F x)-(G z-G x) by abel,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((hh z).2.2 x) ((hb' z).2.2 x))

def mul (f : Witness v F D) (g' : Witness v G E) :
    Witness v (fun z => F z * G z) (fun z => F z • E z + G z • D z) where
  read x := f.read x * g'.read x
  actual z := by rw [f.actual,g'.actual]
  smooth := f.smooth.mul g'.smooth
  derivative z := by
    have h := (f.derivative z).mul (g'.derivative z)
    rwa [f.actual,g'.actual] at h
  bound := by
    obtain ⟨a,ha,hh⟩ := f.bound
    obtain ⟨b,hb,hb'⟩ := g'.bound
    refine ⟨a*b+b*a,by positivity,fun z => ⟨?_,?_,?_⟩⟩
    · rw [norm_mul]
      exact (mul_le_mul (hh z).1 (hb' z).1 (norm_nonneg _) ha).trans
        (le_add_of_nonneg_right (mul_nonneg hb ha))
    · have hmul (c : ℂ) (d : E₀ →L[ℝ] ℂ) : ‖c • d‖ ≤ ‖c‖*‖d‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        rw [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (d.le_opNorm _) (norm_nonneg _)
      refine (norm_add_le (F z • E z) (G z • D z)).trans ?_
      refine (add_le_add (hmul (F z) (E z)) (hmul (G z) (D z))).trans ?_
      exact add_le_add (mul_le_mul (hh z).1 (hb' z).2.1 (norm_nonneg (E z)) ha)
        (mul_le_mul (hb' z).1 (hh z).2.1 (norm_nonneg (D z)) hb)
    · intro x
      rw [show F z*G z-F x*G x = F z*(G z-G x)+G x*(F z-F x) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_assoc b]
      exact add_le_add (mul_le_mul (hh z).1 ((hb' z).2.2 x) (norm_nonneg _) ha)
        (mul_le_mul (hb' x).1 ((hh z).2.2 x) (norm_nonneg _) hb)

theorem vanishes (f : Witness v F D) (ht : StationaryDerivative μ v U) :
    Integrable (fun z => D z (U z)) μ ∧
      (∫ z, D z (U z) ∂μ) = 0 := by
  obtain ⟨L,hL,hb⟩ := f.bound
  let R z := D z (U z)
  have hr (c : ℂ →L[ℝ] ℝ) :
      Integrable (fun z => c (R z)) μ ∧ (∫ z, c (R z) ∂μ) = 0 := by
    refine ht (K:=‖c‖*L) (D:=fun z => c.comp (D z)) (G:=fun z => c (F z))
      ⟨c ∘ f.read,fun z => congrArg c (f.actual z),
        fun z => (c.contDiff.comp f.smooth).contDiffAt,
        fun z => c.hasFDerivAt.comp (v z) (f.derivative z),?_,?_⟩ ?_
    · exact ⟨‖c‖*L,fun z => (c.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb z).1 (norm_nonneg _))⟩
    · refine ⟨⟨‖c‖*L,mul_nonneg (norm_nonneg _) hL⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
      rintro _ ⟨z,rfl⟩ _ ⟨x,rfl⟩
      simp only [Function.comp_apply,f.actual,dist_eq_norm,← map_sub,NNReal.coe_mk]
      exact (c.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((hb z).2.2 x)
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    · exact fun z => (c.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hb z).2.1 (norm_nonneg _))
  obtain ⟨h₁,h₂⟩ := hr (@RCLike.reCLM ℂ _)
  obtain ⟨h₃,h₄⟩ := hr (@RCLike.imCLM ℂ _)
  have he : Integrable R μ := Integrable.re_im_iff.mp ⟨h₁,h₃⟩
  refine ⟨he,?_⟩
  exact Complex.ext ((integral_re he).symm.trans h₂) ((integral_im he).symm.trans h₄)

end Witness
end Critical.Tangent.Cubic
