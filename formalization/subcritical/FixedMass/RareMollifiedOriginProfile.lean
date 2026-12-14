import FixedMass.RareEuclideanHeat
import FixedMass.DistributionLaw
import PAM4D.PhysicalMollifierMass
import PAM4D.UVNoiseDilation

/-! The selected origin profile is convolved with the actual
positive-radius mollifier. Its quadratic cost does not increase. -/

open Function MeasureTheory PAM4D Filter
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareMollifiedOriginProfile (φ : UnitTorusMollifier) (s : ℝ)
    (u : EuclideanRealL2) (x : Coordinates 4) : ℝ :=
  ∫ y, realMollifierDilation4 s φ.φ (x-y)*u y

theorem rareMollifiedOriginProfile_cost (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s)
    (u : EuclideanRealL2) :
    MemLp (rareMollifiedOriginProfile φ s u) 2 volume ∧
      (∫ x, (rareMollifiedOriginProfile φ s u x)^2) ≤ ‖u‖ ^ (2 : ℕ) := by
  let g := realMollifierDilation4 s φ.φ
  have hg : Measurable g := realMollifierDilation4_measurable s φ.smooth.continuous.measurable
  have hg₀ (x : Coordinates 4) : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)) (φ.nonneg _)
  have hgSup : HasCompactSupport φ.φ := by
    refine (isCompact_closedBall (0 : Coordinates 4) φ.radius).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hx (φ.support x h))
  have hgI : Integrable g := by
    exact (realMollifierDilation4_continuous s φ.smooth.continuous).integrable_of_hasCompactSupport
      (realMollifierDilation4_hasCompactSupport hs hgSup)
  have hgEven (x : Coordinates 4) : g (-x) = g x := by
    dsimp only [g,realMollifierDilation4]
    rw [smul_neg,φ.even]
  have hgOne : (∫ x,g x) = 1 := (realMollifierDilation4_integral hs φ.φ).trans φ.mass
  have hgSub (x : Coordinates 4) : Integrable (fun y => g (y-x)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      ((measurePreserving_add_right (volume : Measure (Coordinates 4)) (-x)).integrable_comp
        hg.aestronglyMeasurable).2 hgI
  have hgSubMass (x : Coordinates 4) : (∫ y,g (y-x)) = 1 :=
    (integral_sub_right_eq_self g x).trans hgOne
  have hgSwap (x y : Coordinates 4) : g (x-y) = g (y-x) := by
    rw [← neg_sub x y,hgEven]
  let k (z : Coordinates 4 × Coordinates 4) := g (z.1-z.2)
  have hk : Measurable k := hg.comp (measurable_fst.sub measurable_snd)
  have hBound (z : Coordinates 4 × Coordinates 4) : k z ≤ φ.bound/s^4 := by
    change g (z.1-z.2) ≤ _
    rw [← abs_of_nonneg (hg₀ _)]
    exact realMollifierDilation4_abs_bound hs φ.bounded _
  have hK := integral_sq_apply_kernel_le (μ := volume) (ν := volume) hk
    (fun z => hg₀ (z.1-z.2)) (C := 1) hBound zero_le_one
    (fun x => (hgSub x).congr (.of_forall fun y => (hgSwap x y).symm))
    (.of_forall hgSub)
    (fun x => le_of_eq ((integral_congr_ae (.of_forall (hgSwap x))).trans (hgSubMass x)))
    (.of_forall fun y => (hgSubMass y).le)
    (Lp.stronglyMeasurable u).measurable (rareEuclideanL2_integrable_sq u)
  have hM : Measurable (rareMollifiedOriginProfile φ s u) :=
    ((hk.mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  refine ⟨(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hK.2.1,?_⟩
  simpa only [one_mul,rareL2_integral_sq] using hK.2.2

theorem rareMollifiedOriginProfile_cost_of_selection (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s)
    (u : EuclideanRealL2) {strength ν : ℝ}
    (hstrength : 0 < strength) (hν : ν ≤ 1)
    (hu : ‖u‖ ≤ Real.sqrt (2*ldBudget strength ν 0*varianceFlow strength 0)) :
    MemLp (rareMollifiedOriginProfile φ s u) 2 volume ∧
      (∫ x, (rareMollifiedOriginProfile φ s u x)^2) ≤
        2*ldBudget strength ν 0*varianceFlow strength 0 := by
  obtain ⟨hLp,hBound⟩ := rareMollifiedOriginProfile_cost φ hs u
  refine ⟨hLp,hBound.trans ?_⟩
  have hSet : 0 ≤ 2*ldBudget strength ν 0*varianceFlow strength 0 := by
    have h₀ : 0 ≤ 1-ν := sub_nonneg.mpr hν
    rw [ldBudget,varianceFlow,mul_zero,sub_zero,div_one]
    unfold sobolevSq
    positivity
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (Real.sq_sqrt hSet)

end FixedMass
