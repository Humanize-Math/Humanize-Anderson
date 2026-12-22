import PaperAlignment.ShapeSweepProof
import PaperAlignment.VaryEndpointMeterProbe

/-! A fixed open neighbourhood of the source law supports a common
diagonal test. Its radius and test are independent of all later scales. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)

theorem probe_neighbourhood (u t : ℝ) :
    ∃ (w : Grid 4 → ℂ) (ε δ : ℝ), FourierForm.Bounded w ∧ FourierForm.flip w = w ∧
      0 < ε ∧ 0 < δ ∧ ∀ μ : Law, Paper.BL.ld (laws φ W u t) μ ≤ δ →
        ε ≤ probeTest μ MatrixProbe.diag w := by
  let ν := laws φ W u t
  have hs := (family φ W u).windowLimit.real_symmetric t
  have h : 0 < score ν := family_positive (family φ W u) t
  have hz : ∃ z, 0 < probeTest ν MatrixProbe.q z := by
    by_contra! hno
    have hu := score_sq_le_probes ν (MatrixProbe.law : Measure MatrixProbe.Space)
      MatrixProbe.q MatrixProbe.measurable (by norm_num : (1:ℝ) ≤ 9)
      (.of_forall MatrixProbe.moments)
    have hi := integral_nonpos (μ:=(MatrixProbe.law : Measure MatrixProbe.Space)) hno
    exact (not_le_of_gt (sq_pos_of_pos h))
      (hu.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hi))
  obtain ⟨z,hz⟩ := hz
  obtain ⟨j,hj⟩ := MatrixProbe.select z hs (le_refl (probeTest ν MatrixProbe.q z))
  let w := MatrixProbe.tests z j
  have hw : FourierForm.Bounded w := MatrixProbe.tests_bounded z j
  have hp : 0 < probeTest ν MatrixProbe.diag w := lt_of_lt_of_le (by positivity) hj
  let ε := probeTest ν MatrixProbe.diag w / 2
  have he : 0 < ε := half_pos hp
  obtain ⟨g,hg⟩ := MatrixProbe.diag_linear hw
  have ht := (lawHomeo.symm.continuous.tendsto ν).comp
    (Paper.BL.homeo.continuous.tendsto (Paper.BL.homeo.symm ν) |>.mono_right
      (le_of_eq (by rw [Homeomorph.apply_symm_apply])))
  have hd := (ht.dist (tendsto_const_nhds (x:=lawHomeo.symm ν))).const_mul (probeScale g)
  rw [dist_self,mul_zero] at hd
  obtain ⟨δ,hδ,hr⟩ := Metric.mem_nhds_iff.mp (hd.eventually (ge_mem_nhds he))
  refine ⟨w,ε,δ/2,hw,MatrixProbe.tests_real z j,he,half_pos hδ,?_⟩
  intro μ hμ
  have hh : Paper.BL.homeo.symm μ ∈ Metric.ball (Paper.BL.homeo.symm ν) δ := by
    rw [Metric.mem_ball,dist_comm]
    exact lt_of_le_of_lt hμ (half_lt_self hδ)
  have he' : probeScale g * dist (lawHomeo.symm (Paper.BL.homeo (Paper.BL.homeo.symm μ)))
      (lawHomeo.symm ν) ≤ ε := hr hh
  rw [Homeomorph.apply_symm_apply] at he'
  have hm := (detector_law (q:=MatrixProbe.diag) (w:=w) g hg
    (lawHomeo.symm μ) (lawHomeo.symm ν)).trans he'
  rw [lawHomeo.apply_symm_apply,lawHomeo.apply_symm_apply] at hm
  unfold ε at *
  linarith only [(abs_le.mp hm).1]

end Sweep
end Critical.Shape
