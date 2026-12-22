import PaperAlignment.VaryEndpointExterior
import Critical.ProbeStep

/-! A nontrivial weak limit has a fixed real Fourier test, independent of
the subsequent sampling schedule and of all the original masses. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory
open scoped ENNReal FixedMass
local instance endpointMeterProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → Frame} {c : ι → ℝ} {ν : Law}

theorem meter_probe
    (hν : Tendsto (fun n => (x n).law φ W (c n)) l (𝓝 ν)) (h : 0 < score ν) :
    ∃ (w : Grid 4 → ℂ) (ε : ℝ), FourierForm.Bounded w ∧ FourierForm.flip w = w ∧
      0 < ε ∧ ∀ᶠ n in l, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w := by
  have hs := realSymmetric_of_tendsto hν (fun n => (x n).real_symmetric φ W (c n))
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
  refine ⟨w,ε,hw,MatrixProbe.tests_real z j,he,?_⟩
  obtain ⟨g,hg⟩ := MatrixProbe.diag_linear hw
  have ht := (lawHomeo.symm.continuous.tendsto ν).comp hν
  have hd := (ht.dist (tendsto_const_nhds (x:=lawHomeo.symm ν))).const_mul (probeScale g)
  rw [dist_self,mul_zero] at hd
  filter_upwards [hd.eventually (ge_mem_nhds he)] with n hn
  have hm := (detector_law (q:=MatrixProbe.diag) (w:=w) g hg
    (lawHomeo.symm ((x n).law φ W (c n))) (lawHomeo.symm ν)).trans hn
  rw [lawHomeo.apply_symm_apply,lawHomeo.apply_symm_apply] at hm
  unfold ε at *
  linarith only [(abs_le.mp hm).1]

end Critical.VaryEndpoint
