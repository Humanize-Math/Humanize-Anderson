import Critical.AlarmMeanStripped
import Critical.AlarmColumnKernel

/-! Polarization of the covariance of a marked and an unmarked
column. Both copies of the mean mode of the connector are retained. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}


structure SymField (V : Z → UnitTorusOperator) : Prop where
  meas : Measurable (fun z => V z unitVector)
  bound : ∃ B, 0 ≤ B ∧ ∀ z, ‖V z‖ ≤ B
  sym : ∀ z u v, ⟪V z u,v⟫_ℂ = ⟪u,V z v⟫_ℂ

theorem SymField.add (h : SymField V) (g : SymField U) : SymField (V+U) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨A,hA,ha⟩ := g.bound
  refine ⟨h.meas.add g.meas,⟨B+A,by positivity,fun z =>
    (norm_add_le _ _).trans (add_le_add (hb z) (ha z))⟩,?_⟩
  intro z u v
  simp only [Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,h.sym,g.sym]

def twoLegs (V U : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  fun z => U z * connector a x * V z + V z * connector a x * U z

def crossedMass (μ : Measure Z) (V U : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  fluctuation μ (V+U) a x - fluctuation μ V a x - fluctuation μ U a x

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem SymField.constant (h : SymField V) :
    Integrable (Kernel.constant V) μ := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hm : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp h.meas)
  refine (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans
    (by rw [he,one_mul]; exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact hb z)))

theorem SymField.square (h : SymField V) (T : UnitTorusOperator) :
    Integrable (Kernel.constant (fun z => V z*T*V z)) μ := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hu (z) : ‖V z unitVector‖ ≤ B :=
    ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact hb z)
  have heq : Kernel.constant (fun z => V z*T*V z) =
      fun z => (⟪V z unitVector,T (V z unitVector)⟫_ℂ).re := by
    funext z
    rw [h.sym]
    rfl
  rw [heq]
  have hm : Measurable (fun z => (⟪V z unitVector,T (V z unitVector)⟫_ℂ).re) :=
    Complex.continuous_re.measurable.comp
      ((continuous_fst.inner continuous_snd : Continuous (fun p : UnitTorusL2 × UnitTorusL2 =>
        ⟪p.1,p.2⟫_ℂ)).measurable.comp (h.meas.prodMk (T.measurable.comp h.meas)))
  refine (integrable_const (B*(‖T‖*B))).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hu z) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu z)
      (norm_nonneg _))) (norm_nonneg _) hB))

theorem crossedMass_eq (h : SymField V) (g : SymField U) (a : RealAxis.HeatSymbol) (x : ℝ) :
    (∫ z, Kernel.constant (twoLegs V U a x) z ∂μ) =
      crossedMass μ V U a x +
      2 * Mass.factor a x * (∫ z, Kernel.constant V z ∂μ) * (∫ z, Kernel.constant U z ∂μ) := by
  let T := connector a x
  let sqr (W : Z → UnitTorusOperator) := Kernel.constant (fun z => W z * T * W z)
  have he : Kernel.constant (twoLegs V U a x) =
      fun z => sqr (V+U) z - sqr V z - sqr U z := by
    funext z
    simp only [twoLegs,Kernel.constant,sqr,T,Pi.add_apply,add_mul,mul_add,
      ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    ring
  have hs : Kernel.constant (V+U) = fun z => Kernel.constant V z + Kernel.constant U z := by
    funext z
    simp only [Kernel.constant,Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  have hi : Integrable (sqr (V+U)) μ := (h.add g).square μ T
  have hj : Integrable (sqr V) μ := h.square μ T
  have hk : Integrable (sqr U) μ := g.square μ T
  have hp : Integrable (fun z => sqr (V+U) z - sqr V z) μ := hi.sub hj
  rw [he,integral_sub hp hk,integral_sub hi hj,crossedMass,
    fluctuation_eq μ _ _ _ (h.add g).sym ((h.add g).constant μ) hi,
    fluctuation_eq μ _ _ _ h.sym (h.constant μ) hj,
    fluctuation_eq μ _ _ _ g.sym (g.constant μ) hk,hs,integral_add (h.constant μ) (g.constant μ)]
  unfold sqr T
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

