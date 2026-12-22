import Critical.AlarmFluxMixLocal
import Critical.AlarmColumnInserted
import FixedMass.PhysicalEffectiveKernelReal

/-! Integrate out the second point in a localized smoothed kernel.
These estimates apply to the ordinary column and the marked column
divided by the local time, with the same spatial factor. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


def readRow (p : UnitTorus) (F : Test) : ℂ := ∫ y, (F (p,y) : ℂ)

theorem readRow_int (p : UnitTorus) (F : Test) :
    Integrable (fun y => (F (p,y) : ℂ)) :=
  (show Continuous (fun y => (F (p,y) : ℂ)) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem readRow_sub (p : UnitTorus) (F G : Test) :
    readRow p (F-G) = readRow p F - readRow p G := by
  unfold readRow
  simp only [ContinuousMap.sub_apply,Complex.ofReal_sub]
  rw [integral_sub (readRow_int _ _) (readRow_int _ _)]

theorem readRow_measurable {Z : Type} [MeasurableSpace Z] {F : Z → Test} (h : Measurable (joint F))
    (p : UnitTorus) : Measurable (fun z => readRow p (F z)) := by
  have hh : Measurable (fun a : Z × UnitTorus => ((F a.1 (p,a.2)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (h.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  exact (hh.stronglyMeasurable.integral_prod_right').measurable

theorem readRow_raw (x : ℝ) (p : UnitTorus) (V : UnitTorusOperator)
    (hv : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f)) :
    readRow p (raw (Force.eighth x) V) = rawSlot x p V := by
  have he := physicalHeatSmoothedKernel_integral_apply (Force.eighth x) V unitVector p
  rw [show torusFourierHeat (radiusTime x/8) (Force.eighth x).le unitVector = unitVector
    from torusFourierHeat_apply_unit_zeroMode (Force.eighth x)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [unit_ae] with y hy
  rw [hy,mul_one]
  exact physicalHeatSmoothedKernel_real_of_conjugation (Force.eighth x) V hv p y

variable {b w H C R D α : ℝ} {j : ℕ} {F : Tape j → Test}

theorem readRow_bound (d : SpatialCost b C) (hw : 0 < w) (hH : 0 ≤ H)
    (p : UnitTorus) (G : Test)
    (h : ∀ y, |G (p,y)| ≤ H*w⁻¹^6 * radial b w (y-p)) :
    ‖readRow p G‖ ≤ (H*C)/w^2 := by
  have hi : Integrable (fun y => radial b w (y-p)) :=
    ((radial_cont b w).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le (hi.const_mul (H*w⁻¹^6)) (.of_forall fun y => ?_)).trans ?_
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using h y
  rw [integral_const_mul,integral_sub_right_eq_self]
  exact (mul_le_mul_of_nonneg_left (d.integral _ hw) (by positivity : 0 ≤ H*w⁻¹^6)).trans_eq
    (by field_simp; ring)

theorem local_row (d : SpatialCost (b/2) C) (hw : 0 < w) (hH : 0 ≤ H)
    (hl : Source.Local F w H b) (p : UnitTorus) (u : Tape j) :
    ‖readRow p (F u)‖ ≤ (H*C)/w^2 := by
  have hb : 0 < b := by linarith only [d.positive]
  refine readRow_bound d hw hH p _ (fun y => (hl.decay u p y).trans ?_)
  rw [Mass.radial,dist_zero_right,← dist_eq_norm,dist_comm y p]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (half_le_self hb.le) (div_nonneg dist_nonneg hw.le)))) (by positivity)

theorem local_row_gap (d : SpatialCost (b/2) C) (hw : 0 < w) (hH : 0 ≤ H)
    (hl : Source.Local F w H b) (p : UnitTorus) (hr : w ≤ R/(32*Real.pi))
    (ha : α ≤ b/(256*Real.pi)) (u v : Tape j)
    (he : ∀ i, ∀ y ∈ Metric.closedBall p R, (u i y).re = (v i y).re) :
    ‖readRow p (F u) - readRow p (F v)‖ ≤
      (2*H*C)/w^2 * Real.exp (-(4*α*(R/w))) := by
  have hb : 0 < b := by linarith only [d.positive]
  have hr' : 0 < R := (mul_pos hw (by positivity : 0 < 32*Real.pi)).trans_le
    ((le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp hr)
  have hp := Real.two_le_pi
  rw [← readRow_sub,show (2*H*C)/w^2 * Real.exp (-(4*α*(R/w))) =
    ((2*H*Real.exp (-(4*α*(R/w))))*C)/w^2 by ring]
  refine readRow_bound d hw (by positivity) p _ ?_
  intro y
  rw [ContinuousMap.sub_apply,Mass.radial,dist_zero_right,← dist_eq_norm,
    show 2*H*Real.exp (-(4*α*(R/w)))*w⁻¹^6*Real.exp (-(b/2*(dist y p/w))) =
      2*(H*w⁻¹^6)*Real.exp (-(4*α*(R/w)+b/2*(dist y p/w))) by
        rw [neg_add,Real.exp_add]; ring]
  have hd : 4*α * R ≤ b/2*(R/(32*Real.pi)) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 4)) hr'.le).trans_eq ?_
    ring
  by_cases hy : dist y p ≤ R/(32*Real.pi)
  · refine (hl.near R hr p u v he p y (by simpa using (hw.trans_le hr).le) hy).trans ?_
    have h₁ : R/(32*Real.pi) ≤ R :=
      div_le_self hr'.le (by linarith only [hp])
    refine mul_le_mul (by linarith only [show 0 ≤ H*w⁻¹^6 by positivity])
      (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
    have h₂ := mul_le_mul_of_nonneg_left (hy.trans h₁) hb.le
    exact div_le_div_of_nonneg_right (by linarith only [hd,h₂,mul_le_mul_of_nonneg_left h₁ hb.le]) hw.le
  refine (abs_sub _ _).trans ((add_le_add (hl.decay u p y) (hl.decay v p y)).trans ?_)
  rw [← two_mul,← mul_assoc,dist_comm p y]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  have h₂ := mul_le_mul_of_nonneg_left (le_of_not_ge hy) hb.le
  exact div_le_div_of_nonneg_right (by linarith only [hd,h₂]) hw.le

end Critical.Shield.Alarm.OffBall.Source.Mark

