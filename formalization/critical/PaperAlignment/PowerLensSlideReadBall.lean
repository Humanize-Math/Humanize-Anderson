import Critical.AlarmDiagonalTail
import FixedMass.ScreeningRareSupport
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Decay Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace
local instance lensSlideReadBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensSlideReadBallProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {x : UnitTorus} {R r E C γ : ℝ} {f : UnitTorusL2}

theorem beam_integral_ball (f : UnitTorusL2) (x : UnitTorus) (hR : 0 ≤ R) :
    (∫ y in testing R x, ‖f y‖) ≤ (2*R)^2*‖f‖ := by
  let S := testing R x
  have hs : MeasurableSet S := measurableSet_closedBall
  have hu := (Lp.memLp f).norm
  let u := hu.toLp (fun y => ‖f y‖)
  have he : (∫ y in S, ‖f y‖) =
      ⟪indicatorConstLp 2 hs (measure_ne_top volume S) (1:ℝ),u⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one]
    exact (integral_congr_ae (ae_restrict_of_ae hu.coeFn_toLp)).symm
  have hn : ‖u‖ = ‖f‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae (show ⇑u =ᵐ[volume] (fun y => ‖f y‖) from hu.coeFn_toLp),
      eLpNorm_norm,Lp.norm_def]
  have hv : volume.real S ≤ ((2*R)^2)^2 := by
    rw [measureReal_def,show ((2*R)^2)^2 = (2*R)^4 by ring]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (unitTorus_volume_closedBall_le x hR)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hn,norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,
    ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,hv⟩) (norm_nonneg _)

theorem beam_integral_step (h : Close f x R E) (hr : 0 ≤ r) (hr' : R ≤ r) :
    (∫ y in testing r x, ‖f y‖) ≤ (∫ y in testing R x, ‖f y‖) + (2*r)^2*E := by
  obtain ⟨g,hg,_,he⟩ := h
  have hs : MeasurableSet (testing R x) := measurableSet_closedBall
  have hi := ((Lp.memLp f).integrable (by norm_num)).norm
  have hj := ((Lp.memLp (f-g)).integrable (by norm_num)).norm
  have hk : IntegrableOn (fun y => ‖f y‖) (testing r x) := hi.integrableOn
  rw [← sub_le_iff_le_add',← integral_diff hs hk (Metric.closedBall_subset_closedBall hr')]
  refine le_trans (b:= ∫ y in testing r x \ testing R x, ‖(f-g) y‖) ?_
    ((setIntegral_mono_set hj.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ (fun _ hz => hz.1))).trans ((beam_integral_ball _ x hr).trans
      (mul_le_mul_of_nonneg_left he (by positivity))))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hg,ae_restrict_of_ae (Lp.coeFn_sub f g),
    ae_restrict_mem (μ:=volume) (show MeasurableSet (testing r x \ testing R x)
      from measurableSet_closedBall.diff hs)] with y hy hy' hz
  rw [hy',Pi.sub_apply,hy hz.2,sub_zero]

end Critical.Shield.Alarm
end

