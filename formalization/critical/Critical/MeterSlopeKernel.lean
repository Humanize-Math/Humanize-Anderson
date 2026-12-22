import Critical.MeterDilationSlope

/-! Exact divided differences commute with periodic summation. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


def kernelRate (u v : Range a) := torusRealMollifier 1 (slope φ u v)

include ha

private theorem sum_kernel (u : Range a) (x : UnitTorus) :
    (kernel φ u x : ℂ) = ∑ i ∈ mollifierStencil 4 φ.radius,
      (realMollifierDilation4 u φ.φ (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernel,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _
    (fun y hy => by rw [outside φ ha u y hy,Complex.ofReal_zero]) hx

private theorem sum_rate (u v : Range a) (x : UnitTorus) :
    (kernelRate φ u v x : ℂ) = ∑ i ∈ mollifierStencil 4 φ.radius,
      (slope φ u v (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernelRate,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _
    (fun y hy => by rw [slope_zero φ ha u v y hy,Complex.ofReal_zero]) hx

theorem kernelRate_eq (u v : Range a) (x : UnitTorus) :
    ((u:ℝ)-v)*kernelRate φ u v x = kernel φ u x - kernel φ v x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_mul,sum_rate φ ha,sum_kernel φ ha,sum_kernel φ ha,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Complex.ofReal_mul,slope_eq φ ha,Complex.ofReal_sub]

theorem kernelRate_scale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v u' v' : Range a) (x : UnitTorus),
      dist (kernelRate φ u v x) (kernelRate φ u' v' x) ≤ K * (dist u u' + dist v v') := by
  obtain ⟨K,hK,h⟩ := slope_lip φ ha
  refine ⟨(mollifierStencil 4 φ.radius).card*K,by positivity,fun u v u' v' x => ?_⟩
  rw [← Complex.isometry_ofReal.dist_eq,dist_eq_norm,sum_rate φ ha,sum_rate φ ha,
    ← Finset.sum_sub_distrib,mul_assoc]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
  simpa only [dist_self,add_zero] using h u v u' v'
    (torusRepresentative4 1 x + gridPoint 1 i) (torusRepresentative4 1 x + gridPoint 1 i)

theorem kernelRate_space :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Range a) (x y : UnitTorus),
      dist (kernelRate φ u v x) (kernelRate φ u v y) ≤ K * dist x y := by
  obtain ⟨K,hK,h⟩ := slope_lip φ ha
  let A : ℝ≥0 := ⟨K,hK⟩
  refine ⟨((2 * (mollifierStencil 4 φ.radius).card * A : ℝ≥0):ℝ),
    NNReal.coe_nonneg _,fun u v x y => ?_⟩
  have hR : LipschitzWith A (slope φ u v) :=
    lipschitzWith_iff_dist_le_mul.mpr fun z w => by
      simpa only [dist_self,zero_add] using h u v u v z w
  have hC : LipschitzWith A (fun x => (slope φ u v x : ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hR |>.weaken (by simp)
  have hLip := torusPeriodizedMollifier_lipschitz (L := 1) le_rfl φ.radius_nonneg hC
    (fun z hz => by rw [slope_zero φ ha u v z hz,Complex.ofReal_zero])
  rw [← Complex.isometry_ofReal.dist_eq,kernelRate,torusRealMollifier_cast,torusRealMollifier_cast]
  exact hLip.dist_le_mul x y

end Critical.Shield.RollingNoise.Six
