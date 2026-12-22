import Critical.CollarDirection
import Critical.SeedVolume

/-! Independent Gaussian coordinate on the chosen physical cube.
Its precision is of order at most the fourth power of the enlargement. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {ε w r : ℝ} (z : UnitTorus)

theorem direction_size (hw : 0 < w) (hr : 0 < r) :
    0 < ‖direction z r w‖^2 ∧ ‖direction z r w‖^2 ≤ (32*(r/w))^4 := by
  rw [direction_norm]
  constructor
  · have hh : 0 < (volume : Measure UnitTorus).real (Metric.ball z (15*r)) := by
      rw [Seed.ball_volume z (by positivity)]
      positivity
    exact mul_pos (by positivity) (hh.trans_le (measureReal_mono Metric.ball_subset_closedBall))
  · have he : ball z r ⊆ Metric.ball z (16*r) :=
      Metric.closedBall_subset_ball (by linarith only [hr])
    refine (mul_le_mul_of_nonneg_left ((measureReal_mono he).trans
      (Seed.ball_upper z (by positivity))) (by positivity : 0 ≤ w⁻¹^4)).trans_eq ?_
    ring

theorem coordinate (hε : 0 < ε) (hw : 0 < w) (hr : 0 < r) :
    let k := direction z r w
    (P : Measure Ω).map (fun ω =>
      (φ.coordinateRemainder W hε k ω,W.evaluate (dualGaussianDirection k) ω)) =
      ((P : Measure Ω).map (φ.coordinateRemainder W hε k)).prod
        (gaussianReal 0 ((‖k‖^2)⁻¹).toNNReal) := by
  intro k
  apply φ.coordinateRemainder_prod
  intro h
  have hh : 0 < ‖k‖^2 := (direction_size z hw hr).1
  simp [h] at hh

def addLine (hε : 0 < ε) (z : UnitTorus) (r w : ℝ) (x : FieldSample × ℝ) :=
  x.1 + (x.2:ℂ) • φ.coordinateProfile hε (direction z r w)

theorem sampling (hε : 0 < ε) (hw : 0 < w) (hr : 0 < r) :
    let k := direction z r w
    (((P : Measure Ω).map (φ.coordinateRemainder W hε k)).prod
      (gaussianReal 0 ((‖k‖^2)⁻¹).toNNReal)).map (addLine φ hε z r w) =
        (P : Measure Ω).map (φ.sample W ε) := by
  intro k
  have hm : Measurable (addLine φ hε z r w) :=
    measurable_fst.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  have hc := coordinate W φ z hε hw hr
  rw [← hc,Measure.map_map hm ((φ.measurable_coordinateRemainder W hε k).prodMk
    (W.measurable_evaluate _))]
  exact congrArg (fun F => (P : Measure Ω).map F)
    (funext fun ω => φ.coordinateRemainder_add W hε k ω)

end Critical.Collar
