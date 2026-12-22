import Critical.AnnulusFreeCalibration

/-! Conditional calibration at a finite cutoff. The size of an
individual paired coefficient uses a bounded derivative and a single
128th moment of the primitive, without raising the required order. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {r : Regions UnitTorus μ} {x : UnitTorus} {w c B A : ℝ}

theorem bill_const (c : ℝ) : Bill μ (fun _ => c) |c| := by
  refine ⟨abs_nonneg _,measurable_const,?_⟩
  rw [eLpNorm_const' c (by norm_num) (by norm_num)]
  simp [Real.enorm_eq_ofReal_abs]

theorem Bill.mean {F : Ω → ℝ} (h : Bill μ F B) : |∫ z, F z ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  have hi := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 128)
    h.meas.aestronglyMeasurable (μ:=μ)
  rw [eLpNorm_one_eq_lintegral_enorm] at hi
  rw [← ENNReal.ofReal_le_ofReal_iff h.nn]
  exact ((ofReal_norm_eq_enorm _).le.trans (enorm_integral_le_lintegral_enorm _)).trans
    (hi.trans h.bound)

omit [IsProbabilityMeasure μ] in
theorem Bill.pair {D : Ω → E →L[ℝ] ℝ} {Y : Ω → E}
    (hm : Measurable (fun z => D z (Y z)))
    (ha : 0 ≤ A) (hd : ∀ᵐ z ∂μ, ‖D z‖ ≤ A)
    (hy : Bill μ (fun z => ‖Y z‖) B) :
    Bill μ (fun z => D z (Y z)) (A*B) := by
  refine ⟨mul_nonneg ha hy.nn,hm,?_⟩
  have he := (hy.scale A).bound
  rw [abs_of_nonneg ha] at he
  refine (eLpNorm_mono_ae ?_).trans he
  filter_upwards [hd] with z hz
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg ha,abs_of_nonneg (norm_nonneg _)]
  exact (D z).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem rows_center {F : Cell n → Ω → ℝ} (hm : ∀ i, ∫ z, F i z ∂μ = c)
    (hf : ∀ i, Bill μ (F i) A) (hc : 2*A ≤ B)
    (hl : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i)) :
    Row r x w B (fun i z => F i z - c) := by
  have ha := (hf 0).nn
  have hd (i : Cell n) : |c| ≤ A := by rw [← hm i]; exact (hf i).mean
  have hh (i : Cell n) : Bill μ (fun z => F i z - c) B :=
    ((hf i).sub (bill_const c)).mono (by linarith only [hd i,hc])
  have hi (i : Cell n) : MemLp (F i) 128 μ :=
    ⟨(hf i).meas.aestronglyMeasurable, (hf i).bound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨by linarith, ⟨fun i => (hh i).meas,?_,?_,?_⟩,fun i => (hl i).sub measurable_const⟩
  · intro i
    rw [integral_sub ((hi i).integrable (by norm_num)) (integrable_const _),
      hm,integral_const]
    simp [Measure.real]
  · exact fun i => ⟨(hh i).meas.aestronglyMeasurable,
      (hh i).bound.trans_lt ENNReal.ofReal_lt_top⟩
  · intro i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh i).bound).trans_eq
      (ENNReal.toReal_ofReal (hh i).nn)

end Critical.Tangent.FreeSum
