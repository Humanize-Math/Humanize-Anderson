import FixedMass.RareSpatialDilation

/-! The expanding torus, the actual representative of the unitary map,
and the two norm constraints in the short test. -/
noncomputable section
namespace Critical.Expansion
open PAM4D FixedMass MeasureTheory Filter
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (L : ℝ) [Fact (0 < L)]

def U : PhysicalTorusL2 L ≃ₗᵢ[ℂ] UnitTorusL2 := (rareTorusRescaling L).symm

def expand (x : UnitTorus) : PAMTorus L :=
  fun i => (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).symm (x i)

theorem expand_continuous : Continuous (expand L) :=
  continuous_pi fun i =>
    (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).symm.continuous.comp
      (continuous_apply i)

theorem expand_inverse (x : PAMTorus L) : expand L (rareTorusDilation L x) = x := by
  funext i
  exact (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).symm_apply_apply _

theorem expand_coordinates (x : Coordinates 4) :
    expand L (torusProjection4 1 x) = torusProjection4 L (L • x) := by
  have he := expand_inverse L (torusProjection4 L (L • x))
  rw [rareTorusDilation_projection,inv_smul_smul₀ (Fact.out : 0 < L).ne'] at he
  exact he

theorem reduce_U (f : PhysicalTorusL2 L) :
    ∀ᵐ y ∂(volume : Measure (PAMTorus L)), U L f (rareTorusDilation L y) =
      ((L ^ 2 : ℝ) : ℂ) * f y := by
  have hL : 0 < L := Fact.out
  have h := rareTorusRescaling_coe L (U L f)
  rw [U,LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with y hy
  rw [hy,← mul_assoc,← Complex.ofReal_mul,← mul_pow,mul_inv_cancel₀ hL.ne',
    one_pow,Complex.ofReal_one,one_mul]
  rfl

theorem U_formula (f : PhysicalTorusL2 L) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), U L f x = ((L ^ 2 : ℝ) : ℂ) * f (expand L x) := by
  have hL : 0 < L := Fact.out
  have h := rareTorusDilation_measurePreserving L
  have ha : MeasurableSet {x | U L f x = ((L ^ 2 : ℝ) : ℂ) * f (expand L x)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (measurable_const.mul ((Lp.stronglyMeasurable f).measurable.comp (expand_continuous L).measurable))
  rw [← Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (by positivity : 0 < L^4)).ne',
    ← h.map_eq,ae_map_iff h.measurable.aemeasurable ha]
  filter_upwards [reduce_U L f] with x hx
  rwa [expand_inverse]

theorem U_L1 (f : PhysicalTorusL2 L) :
    (∫ x, ‖U L f x‖) = L⁻¹ ^ 2 * ∫ y, ‖f y‖ := by
  have hL : 0 < L := Fact.out
  have a : (∫ y, ‖U L f (rareTorusDilation L y)‖) = L ^ 2 * ∫ y, ‖f y‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [reduce_U L f] with y hy
    rw [hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [integral_rareTorusDilation L (Lp.stronglyMeasurable (U L f)).norm,smul_eq_mul,a]
  field_simp [hL.ne']
  ring

#print axioms U_formula
#print axioms U_L1
end Critical.Expansion
