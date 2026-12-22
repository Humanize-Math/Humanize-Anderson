import Critical.AlarmForceDiagonal

/-! Physical contraction of the two ideal pairings at the outer slot
and the two equal pairings at the middle slot. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 920000


namespace Force
variable (a : RealAxis.HeatSymbol) (x : ℝ)



def product (p q : UnitTorus) : UnitTorusL2 :=
  ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ
    (((physicalHeatKernelContinuous _ (eighth x)).curry p) *
      ((physicalHeatKernelContinuous _ (eighth x)).curry q))

theorem product_unit (p q : UnitTorus) :
    ⟪product x p q,unitVector⟫_ℂ = bare x p q := by
  rw [bare,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (((physicalHeatKernelContinuous _ (eighth x)).curry p) *
      ((physicalHeatKernelContinuous _ (eighth x)).curry q)),
    eventuallyEq_physicalHeatVector (eighth x) p,eventuallyEq_physicalHeatVector (eighth x) q,unit_ae]
    with y he hp hq hu
  rw [product,he,H,H,hp,hq,hu,RCLike.inner_apply,RCLike.inner_apply]
  change 1 * conj (torusHeatKernel 1 _ (p,y) * torusHeatKernel 1 _ (q,y)) = _
  rw [one_mul,map_mul,mul_comm]
  simp only [torusHeatKernel,Complex.conj_ofReal]

abbrev Pair := UnitTorus × UnitTorus

def line (p q : UnitTorus) (y : Pair) :=
  bare x p y.1 * bare x y.2 q

def junction (p q : UnitTorus) (y : Pair) :=
  ⟪product x p q,H x y.1⟫_ℂ

theorem line_int (p q : UnitTorus) :
    Integrable (fun y => kernel a x y * line x p q y) volume :=
  ((kernel_cont a x).mul ((continuous_const.inner ((h_cont x).comp continuous_fst)).mul
    (((h_cont x).comp continuous_snd).inner continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem junction_int (p q : UnitTorus) :
    Integrable (fun y => kernel a x y * junction x p q y) volume :=
  ((kernel_cont a x).mul (continuous_const.inner
    ((h_cont x).comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem line_eq (p q : UnitTorus) :
    (∫ y, kernel a x y * line x p q y) = joined a x p q := by
  rw [joined,← resolve]
  apply integral_congr_ae
  filter_upwards with y
  rw [line,bare,bare,← mul_assoc,mul_comm (kernel a x y)]

theorem junction_eq (p q : UnitTorus) :
    (∫ y, kernel a x y * junction x p q y) =
      (multiplier a x 0:ℂ) * bare x p q := by
  have he := resolve a x (product x p q) unitVector
  rw [unit_connector,inner_smul_right,product_unit] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with y
  rw [junction,h_unit,mul_one,mul_comm]

def edgeWick (b : ℝ) (p q : UnitTorus) (y : Pair) :=
  ((b^2:ℝ):ℂ) * (line x p q y + junction x p q y)

def midWick (b : ℝ) (p q : UnitTorus) (y : Pair) :=
  2 * ((b^2:ℝ):ℂ) * line x p q y

theorem edgeWick_int (b : ℝ) (p q : UnitTorus) :
    Integrable (fun y => kernel a x y * edgeWick x b p q y) volume := by
  refine (((line_int a x p q).add (junction_int a x p q)).const_mul
    ((b^2:ℝ):ℂ)).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,edgeWick,← mul_add]
  ring

theorem midWick_int (b : ℝ) (p q : UnitTorus) :
    Integrable (fun y => kernel a x y * midWick x b p q y) volume := by
  refine ((line_int a x p q).const_mul (2*((b^2:ℝ):ℂ))).congr (.of_forall fun y => ?_)
  simp only [midWick]
  ring

theorem edgeWick_eq (b : ℝ) (p q : UnitTorus) :
    (∫ y, kernel a x y * edgeWick x b p q y) =
      ((b^2:ℝ):ℂ) * (joined a x p q + (multiplier a x 0:ℂ) * bare x p q) := by
  rw [← line_eq,← junction_eq,← integral_add (line_int _ _ _ _) (junction_int _ _ _ _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [edgeWick,← mul_add,mul_left_comm]

theorem midWick_eq (b : ℝ) (p q : UnitTorus) :
    (∫ y, kernel a x y * midWick x b p q y) =
      2 * ((b^2:ℝ):ℂ) * joined a x p q := by
  rw [← line_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [midWick,mul_left_comm]

end Force
end Critical.Shield.Alarm.Mass
