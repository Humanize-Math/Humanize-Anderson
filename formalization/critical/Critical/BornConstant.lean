import Critical.BornDensity

/-! The density estimate on the deterministic part of the trial state. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance densityConstantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}

local instance densityConstantVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem Small.total (h : Small P D a) :
    Integrable (fun z => ∫ y, D y z) μ ∧ (∫ z, (∫ y, D y z) ∂μ) ≤ a := by
  have he (y) : Integrable (D y) μ ∧ (∫ z, D y z ∂μ) ≤ a := by
    have hm : Measurable (D y) := h.meas.comp (measurable_const.prodMk measurable_id)
    have hi := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (h.int y)).integrable
      (by norm_num)
    let m := ∫ z, D y z ∂μ
    have hh := integral_mono (f := fun z => (2*m)*D y z)
      (g := fun z => D y z^2 + m^2) (hi.const_mul (2*m))
      ((h.int y).add (integrable_const _)) (fun z => by dsimp only;linarith only [sq_nonneg (D y z-m)])
    rw [integral_const_mul,integral_add (h.int y) (integrable_const _),integral_const] at hh
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
    refine ⟨hi,le_of_sq_le_sq ?_ h.positive⟩
    unfold m at hh
    linarith only [hh,h.bound y]
  have hi : Integrable (Function.uncurry D) (Measure.prod ν μ) := by
    refine (integrable_prod_iff h.meas.aestronglyMeasurable).mpr
      ⟨.of_forall fun y => (he y).1,?_⟩
    refine (integrable_const a).mono'
      h.meas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖∫ z, ‖D y z‖ ∂μ‖ ≤ a
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [fun z => Real.norm_of_nonneg (h.nonneg y z)]
    exact (he y).2
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_left (integrable_const a)
    (fun y => (he y).2)).trans_eq (by simp)

theorem Small.constant (h : Small P D a) (ht : Bounds D T) :
    Stay.Second μ (fun z => T z oneMode) a := by
  have he (z) : ‖T z oneMode‖^2 ≤ ∫ y, D y z := by
    refine (ht.action z oneMode).trans_eq (integral_congr_ae ?_)
    filter_upwards [torusOperatorMode_coe (L := 1) (0:I)] with y hy
    simp [oneMode,hy,torusOperatorModeFn]
  have hi : Integrable (fun z => ‖T z oneMode‖^2) μ := by
    refine h.total.1.mono' ((ht.meas _).norm.pow_const _).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z
  exact ⟨hi,(integral_mono hi h.total.1 he).trans h.total.2⟩

end Density
end Critical.Trajectory.FirstContact.Outer
