import Critical.AlarmBridgePhase
import Critical.MeterInverse

/-! Operator-norm control gives quantitative variation of the mean
at a common observation time, with the screen moving together with
the principal matrix. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Shield
open scoped FixedMass InnerProductSpace Topology
local instance alarmBridgeArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {δ s ε M : ℝ}
    (Q : ProbabilityMeasure Z) (x y : Contact Z δ)

namespace Contact

def observedColumn := ∫ z, Readout.entry zeroMode (x.G z) ∂(Q : Measure Z)

theorem observedColumn_bound : |observedColumn Q x| ≤ x.S/δ := by
  rw [observedColumn,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := x.S/δ) (.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact (entry_le zeroMode_unit _).trans (x.solve z).choose_spec.2
  rw [measureReal_univ_eq_one,mul_one]

theorem observedColumn_variation {R : ℝ} (h : ∀ z, ‖x.G z - y.G z‖ ≤ R) :
    |observedColumn Q x - observedColumn Q y| ≤ R := by
  let μ : Measure Z := Q
  have hi (a : Contact Z δ) : Integrable (fun z => Readout.entry zeroMode (a.G z)) μ :=
    Schedule.entry_integrable μ a.measurable (fun z => (a.solve z).choose_spec.2)
  rw [observedColumn,observedColumn,← integral_sub (hi x) (hi y),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := R) (.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs,entry_diff]
    exact (entry_le zeroMode_unit _).trans (h z)
  · rw [measureReal_univ_eq_one,mul_one]

def multiplier (s : ℝ) := time s * ((cutoffGreenSymbol (time s) 1)⁻¹)^2

theorem multiplier_nonneg (s : ℝ) : 0 ≤ multiplier s :=
  mul_nonneg (time_pos s).le (sq_nonneg _)

theorem arc_formula (hx : x.a.ω 0 = 1) (hs : x.s = s) :
    arcMean x.a x.b Q (-s) = multiplier s * (observedColumn Q x - cutoffGreenSymbol (time s) 1) := by
  subst s
  rw [x.mass_identity Q hx,multiplier,mul_assoc]
  rfl

theorem arc_bound_time (hx : x.a.ω 0 = 1) (hs : x.s = s) :
    |arcMean x.a x.b Q (-s)| ≤ multiplier s * (time s/δ + |cutoffGreenSymbol (time s) 1|) := by
  rw [x.arc_formula Q hx hs,abs_mul,abs_of_nonneg (multiplier_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
    (multiplier_nonneg _)
  exact (observedColumn_bound Q x).trans_eq (by rw [S,hs])

theorem arc_variation {G H : KineticMatrix}
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ha : x.a = matrixHeat G hG) (hb : y.a = matrixHeat H hH)
    (hd : x.b.ref.D = (matrixKinetic G hG).D) (he : y.b.ref.D = (matrixKinetic H hH).D)
    (hx : x.s = s) (hy : y.s = s) (hε : 0 ≤ ε)
    (h : ∀ i j, |G i j - H i j| ≤ ε) (hv : ∀ z, ‖x.b.V z - y.b.V z‖ ≤ ε)
    (hm : ∀ z, ‖y.b.V z‖ ≤ M) :
    |arcMean x.a x.b Q (-s) - arcMean y.a y.b Q (-s)| ≤
      multiplier s * (time s/δ * (8*(1+M*(time s/δ))+time s/δ)*ε) := by
  have hc : x.a.ω 0 = 1 := by rw [ha]; simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hc' : y.a.ω 0 = 1 := by rw [hb]; simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [x.arc_formula Q hc hx,y.arc_formula Q hc' hy,← mul_sub,sub_sub_sub_cancel_right,
    abs_mul,abs_of_nonneg (multiplier_nonneg _)]
  refine mul_le_mul_of_nonneg_left (observedColumn_variation Q x y fun z => ?_) (multiplier_nonneg _)
  have hi := x.inverse z
  have hj := y.inverse z
  rw [T,ha,hx] at hi
  rw [T,hb,hy] at hj
  exact VaryMatrix.inverse_lip hG hH hd he hε h (hv z) (hm z) hi hj
    ((x.solve z).choose_spec.2.trans_eq (by rw [S,hx]))
    ((y.solve z).choose_spec.2.trans_eq (by rw [S,hy]))

end Contact
end Critical.Trajectory.FirstContact

