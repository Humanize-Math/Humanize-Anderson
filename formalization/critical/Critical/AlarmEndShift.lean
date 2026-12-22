import Critical.AlarmEndPrice

/-! Stationarity recovers a factor w^4 from a single pinned endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 630000

variable {I : Type} [Fintype I] {κ w W x J : ℝ} {C : Ends I → ℂ}

theorem Price.shift (h : Price κ w W C) (i : I × Bool) (p : UnitTorus) :
    (∫ z, weighed κ w C z * radial κ w (z i-p)) =
      (∫ z, weighed κ w C z) * (∫ y, radial κ w y) := by
  letI : BorelSpace (Ends I) := ends_borel
  let G (z : Ends I) := weighed κ w C z * radial κ w (z i-p)
  let F (a : UnitTorus) (z : Ends I) := weighed κ w C z * radial κ w (z i+a-p)
  have he (a : UnitTorus) : (∫ z, F a z) = ∫ z, G z := by
    have hs : MeasurePreserving (fun z : Ends I => fun j => z j+a)
        (volume : Measure (Ends I)) volume := by
      rw [volume_pi]
      exact measurePreserving_pi (fun _ : I × Bool => (volume : Measure UnitTorus))
        (fun _ => volume) (fun _ => measurePreserving_add_right volume a)
    refine Eq.trans ?_ (MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (show Ends I from fun _ => a)) hs G)
    apply integral_congr_ae
    filter_upwards with z
    change F a z = weighed κ w C (fun j => z j+a) * radial κ w (z i+a-p)
    rw [weighed_shift h]
  have hi : Continuous (fun z : Ends I => z i) := continuous_apply i
  have hc : Continuous (uncurry F) :=
    ((weighed_cont h.cont).comp continuous_snd).mul
      ((radial_cont _ _).comp (((hi.comp continuous_snd).add
        continuous_fst).sub continuous_const))
  have hi' : (∫ z, G z) = ∫ a, ∫ z, F a z := by
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]
  refine hi'.trans ?_
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  simp only [F,integral_const_mul]
  congr 1
  simp_rw [show ∀ a, z i+a-p = z i-p+a from fun _ => by abel]
  exact integral_add_left_eq_self _ _

theorem Price.pin (h : Price κ w W C) (hw : 0 < w) (hj : SpatialCost κ J)
    (i : I × Bool) (p : UnitTorus) :
    (∫ z, weighed κ w C z * radial κ w (z i-p)) ≤ W*(J*w^4) := by
  rw [h.shift]
  have hw' : 0 ≤ W := (integral_nonneg (fun _ => mul_nonneg
    (Real.exp_pos _).le (norm_nonneg _))).trans h.pay
  exact mul_le_mul h.pay (hj.integral _ hw) (integral_nonneg fun _ => (radial_pos _ _ _).le) hw'

end Critical.Shield.Alarm.Mass.Force
