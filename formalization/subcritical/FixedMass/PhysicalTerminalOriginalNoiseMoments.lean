import FixedMass.PhysicalTerminalOriginalNoiseOffset
import FixedMass.CumulantIndependentSplit

/-! Replacing an original smooth linear noise probe by its microscopic
mollification has a small error in every fixed Gaussian moment. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass NNReal Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalOriginalNoiseMoments_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem eLpNorm_mollified_actual_noise_test_sub_original_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f) (n : ℕ) :
    let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
    eLpNorm (fun ω ↦ (∫ x, f x * (φ.sample W ε ω x).re) - W.evaluate v ω) n P ≤
      ENNReal.ofReal (Real.sqrt (2*n) * ((K : ℝ)*(ε*φ.radius))) := by
  intro v
  let a := ∫ x, f x • φ.test hε x
  let F (ω : Ω) := ∫ x, f x * (φ.sample W ε ω x).re
  have hLin := W.linearIsometry_coeFn (a-v)
  rw [map_sub] at hLin
  have hEq : (fun ω ↦ F ω-W.evaluate v ω) =ᵐ[P] W.evaluate (a-v) := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε f,hLin,
      W.linearIsometry_coeFn a,W.linearIsometry_coeFn v,Lp.coeFn_sub (W.linearIsometry a)
        (W.linearIsometry v)] with ω hF hL hA' hB' hSub
    change F ω = W.evaluate a ω at hF
    rw [← hL,hSub,Pi.sub_apply,hA',hB',hF]
  rw [eLpNorm_congr_ae hEq]
  exact (whiteNoise_terminal_eLpNorm_nat_le W (a-v) n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (φ.norm_integral_smul_test_sub_le hε f hLip) (Real.sqrt_nonneg _)))

set_option maxHeartbeats 1300000 in
theorem tendsto_testedCumulant_mollified_actual_noise_test_sub_original
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f) (n : ℕ) (hn : 1 ≤ n)
    (Y : ℝ → Ω → ℝ) (hY : ∀ ε, Measurable (Y ε)) {A : ℝ} (hA : 0 ≤ A) (d : ℕ)
    (hBound : ∀ᶠ ε in cutoffFilter, ∀ᵐ ω ∂P, |Y ε ω| ≤ A*(logCutoff ε)^d) :
    let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
    Tendsto (fun ε ↦ realTestedCumulant P (fun ω ↦ Y ε ω + ∫ x, f x * (φ.sample W ε ω x).re) n -
      realTestedCumulant P (fun ω ↦ Y ε ω + W.evaluate v ω) n) cutoffFilter (𝓝 0) := by
  intro v
  let R (ε : ℝ) (ω : Ω) := ∫ x, f x * (φ.sample W ε ω x).re
  let X (ε : ℝ) (ω : Ω) := Y ε ω + R ε ω
  let Z (ε : ℝ) (ω : Ω) := Y ε ω + W.evaluate v ω
  let D := Real.sqrt (2*n)*((K : ℝ)*φ.radius)
  let C := A+Real.sqrt (2*n)*‖v‖+D
  let B (ε : ℝ) := C*(logCutoff ε)^d
  let E := (Fintype.card (Fin n → Bool) : ℝ)*cumulantWeightSum (Fin n)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg K.coe_nonneg φ.radius_nonneg)
  have hC : 0 ≤ C := by unfold C; positivity
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  have hRate : Tendsto (fun ε ↦ E*(D*ε*(B ε)^(n-1))) cutoffFilter (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d*(n-1))).comp tendsto_logCutoff_atTop
    have h' := h.const_mul (E*D*C^(n-1))
    simp only [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change (E*D*C^(n-1))*(logCutoff ε^(d*(n-1))*Real.exp (-logCutoff ε)) = E*(D*ε*(B ε)^(n-1))
    rw [show Real.exp (-logCutoff ε) = ε from exp_neg_logCutoff hε]
    unfold B
    rw [mul_pow,← pow_mul]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
  filter_upwards [hBound,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hεOne,tendsto_logCutoff_atTop.eventually_ge_atTop 1]
    with ε hYε hε hε₁ hL
  have hε₀ : 0 < ε := hε
  have hL₀ : 0 ≤ logCutoff ε := zero_le_one.trans hL
  have hLP : 1 ≤ logCutoff ε ^ d := one_le_pow₀ hL
  have hXm : Measurable (X ε) := (hY ε).add (measurable_mollified_actual_noise_test W φ ε f)
  have hZm : Measurable (Z ε) := (hY ε).add (W.measurable_evaluate v)
  have hEps : 0 ≤ D*ε := mul_nonneg hD hε₀.le
  have hDB : D*ε ≤ B ε := by
    have h₀ : D ≤ C := le_add_of_nonneg_left (add_nonneg hA (by positivity))
    exact ((mul_le_mul_of_nonneg_left hε₁.le hD).trans_eq (mul_one D)).trans
      (h₀.trans (le_mul_of_one_le_right hC hLP))
  have hDNorm : eLpNorm (fun ω ↦ X ε ω-Z ε ω) n P ≤ ENNReal.ofReal (D*ε) := by
    have h := eLpNorm_mollified_actual_noise_test_sub_original_le W φ hε₀ f hLip n
    have hEq : (fun ω ↦ X ε ω-Z ε ω) = (fun ω ↦ R ε ω-W.evaluate v ω) := by
      funext ω
      dsimp only [X,Z]
      abel
    rw [hEq]
    exact h.trans_eq (congrArg ENNReal.ofReal (by unfold D; ring))
  have hYNorm : eLpNorm (Y ε) n P ≤ ENNReal.ofReal (A*logCutoff ε ^ d) := by
    have h' := eLpNorm_mono_ae_real (p := (n : ℝ≥0∞)) (f := Y ε) (g := fun _ : Ω ↦ A*(logCutoff ε)^d)
      (hYε.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
    have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    have hP : P ≠ 0 := by
      intro h
      have h' := congrArg (fun μ : Measure Ω ↦ μ Set.univ) h
      simp at h'
    rw [eLpNorm_const _ hn₀ hP,measure_univ,ENNReal.one_rpow,mul_one,← ofReal_norm_eq_enorm,
      Real.norm_of_nonneg (mul_nonneg hA (pow_nonneg hL₀ _))] at h'
    exact h'
  have hZNorm : eLpNorm (Z ε) n P ≤ ENNReal.ofReal (B ε) := by
    have h := eLpNorm_add_le (μ := P) (p := (n : ℝ≥0∞)) (hY ε).aestronglyMeasurable (W.measurable_evaluate v).aestronglyMeasurable
      (by exact_mod_cast hn)
    refine h.trans ((add_le_add hYNorm (whiteNoise_terminal_eLpNorm_nat_le W v n)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ A*logCutoff ε ^ d+(Real.sqrt (2*n)*‖v‖)*logCutoff ε^d :=
        add_le_add_left (le_mul_of_one_le_right (by positivity) hLP) _
      _ ≤ _ := by unfold B C; rw [add_mul,add_mul]; exact le_add_of_nonneg_right (by positivity)
  let X' (_ : Fin n) (ω : Ω) := (X ε ω : ℂ)
  let Z' (_ : Fin n) (ω : Ω) := (Z ε ω : ℂ)
  have hDNorm' (i : Fin n) : eLpNorm (X' i - Z' i) (Fintype.card (Fin n)) P ≤ ENNReal.ofReal (D*ε) := by
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (g := fun ω ↦ X ε ω-Z ε ω) ?_)) hDNorm
    exact ae_of_all _ fun ω ↦ by simp [X',Z',← Complex.ofReal_sub,Complex.norm_real]
  have hZNorm' (i : Fin n) : eLpNorm (Z' i) (Fintype.card (Fin n)) P ≤ ENNReal.ofReal (B ε) := by
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (g := Z ε) ?_)) hZNorm
    exact ae_of_all _ fun _ ↦ Complex.norm_real _
  have h := norm_uvOrderedCumulant_sub_le_of_slotLpError X' Z' (fun _ ↦ Complex.continuous_ofReal.measurable.comp hXm)
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hZm) hEps hDB hZNorm' hDNorm'
  change ‖realTestedCumulant P (X ε) n-realTestedCumulant P (Z ε) n‖ ≤ _
  rw [← Complex.norm_real,Complex.ofReal_sub,realTestedCumulant_ofReal,realTestedCumulant_ofReal]
  simpa only [E,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,X',Z',mul_assoc] using h


set_option maxHeartbeats 1300000 in
theorem tendsto_testedCumulant_mollified_actual_noise_test_sub_original_varying_measure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {Ξ : ℝ → Type*} [∀ i, MeasurableSpace (Ξ i)] (μ : ∀ i, Measure (Ξ i)) [∀ i, IsProbabilityMeasure (μ i)]
    (π : ∀ ε, Ξ ε → Ω) (hπ : ∀ ε, MeasurePreserving (π ε) (μ ε) P)
    (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f) (n : ℕ) (hn : 1 ≤ n)
    (Y : ∀ ε, Ξ ε → ℝ) (hY : ∀ ε, Measurable (Y ε)) {A : ℝ} (hA : 0 ≤ A) (d : ℕ)
    (hBound : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε, |Y ε p| ≤ A*(logCutoff ε)^d) :
    let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (fun p ↦ Y ε p + ∫ x, f x * (φ.sample W ε (π ε p) x).re) n -
      realTestedCumulant (μ ε) (fun p ↦ Y ε p + W.evaluate v (π ε p)) n) cutoffFilter (𝓝 0) := by
  intro v
  let R (ε : ℝ) (ω : Ω) := ∫ x, f x * (φ.sample W ε ω x).re
  let X (ε : ℝ) (p : Ξ ε) := Y ε p + R ε (π ε p)
  let Z (ε : ℝ) (p : Ξ ε) := Y ε p + W.evaluate v (π ε p)
  let D := Real.sqrt (2*n)*((K : ℝ)*φ.radius)
  let C := A+Real.sqrt (2*n)*‖v‖+D
  let B (ε : ℝ) := C*(logCutoff ε)^d
  let E := (Fintype.card (Fin n → Bool) : ℝ)*cumulantWeightSum (Fin n)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg K.coe_nonneg φ.radius_nonneg)
  have hC : 0 ≤ C := by unfold C; positivity
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  have hRate : Tendsto (fun ε ↦ E*(D*ε*(B ε)^(n-1))) cutoffFilter (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d*(n-1))).comp tendsto_logCutoff_atTop
    have h' := h.const_mul (E*D*C^(n-1))
    simp only [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change (E*D*C^(n-1))*(logCutoff ε^(d*(n-1))*Real.exp (-logCutoff ε)) = E*(D*ε*(B ε)^(n-1))
    rw [show Real.exp (-logCutoff ε) = ε from exp_neg_logCutoff hε]
    unfold B
    rw [mul_pow,← pow_mul]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
  filter_upwards [hBound,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hεOne,tendsto_logCutoff_atTop.eventually_ge_atTop 1]
    with ε hYε hε hε₁ hL
  have hε₀ : 0 < ε := hε
  have hL₀ : 0 ≤ logCutoff ε := zero_le_one.trans hL
  have hLP : 1 ≤ logCutoff ε ^ d := one_le_pow₀ hL
  have hXm : Measurable (X ε) := (hY ε).add ((measurable_mollified_actual_noise_test W φ ε f).comp (hπ ε).measurable)
  have hZm : Measurable (Z ε) := (hY ε).add ((W.measurable_evaluate v).comp (hπ ε).measurable)
  have hEps : 0 ≤ D*ε := mul_nonneg hD hε₀.le
  have hDB : D*ε ≤ B ε := by
    have h₀ : D ≤ C := le_add_of_nonneg_left (add_nonneg hA (by positivity))
    exact ((mul_le_mul_of_nonneg_left hε₁.le hD).trans_eq (mul_one D)).trans
      (h₀.trans (le_mul_of_one_le_right hC hLP))
  have hDNorm : eLpNorm (fun p ↦ X ε p-Z ε p) n (μ ε) ≤ ENNReal.ofReal (D*ε) := by
    have h := eLpNorm_mollified_actual_noise_test_sub_original_le W φ hε₀ f hLip n
    have hEq : (fun p ↦ X ε p-Z ε p) = (fun ω ↦ R ε ω-W.evaluate v ω) ∘ π ε := by
      funext ω
      dsimp only [X,Z,comp_apply]
      abel
    rw [hEq,eLpNorm_comp_measurePreserving
      ((measurable_mollified_actual_noise_test W φ ε f).sub (W.measurable_evaluate v)).aestronglyMeasurable (hπ ε)]
    exact h.trans_eq (congrArg ENNReal.ofReal (by unfold D; ring))
  have hYNorm : eLpNorm (Y ε) n (μ ε) ≤ ENNReal.ofReal (A*logCutoff ε ^ d) := by
    have h' := eLpNorm_mono_ae_real (p := (n : ℝ≥0∞)) (f := Y ε) (g := fun _ : Ξ ε ↦ A*(logCutoff ε)^d)
      (hYε.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
    have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    have hP : μ ε ≠ 0 := by
      intro h
      have h' := congrArg (fun ζ : Measure (Ξ ε) ↦ ζ Set.univ) h
      simp at h'
    rw [eLpNorm_const _ hn₀ hP,measure_univ,ENNReal.one_rpow,mul_one,← ofReal_norm_eq_enorm,
      Real.norm_of_nonneg (mul_nonneg hA (pow_nonneg hL₀ _))] at h'
    exact h'
  have hZNorm : eLpNorm (Z ε) n (μ ε) ≤ ENNReal.ofReal (B ε) := by
    have h := eLpNorm_add_le (μ := μ ε) (p := (n : ℝ≥0∞)) (hY ε).aestronglyMeasurable
      ((W.measurable_evaluate v).comp (hπ ε).measurable).aestronglyMeasurable
      (by exact_mod_cast hn)
    rw [eLpNorm_comp_measurePreserving (W.measurable_evaluate v).aestronglyMeasurable (hπ ε)] at h
    refine h.trans ((add_le_add hYNorm (whiteNoise_terminal_eLpNorm_nat_le W v n)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ A*logCutoff ε ^ d+(Real.sqrt (2*n)*‖v‖)*logCutoff ε^d :=
        add_le_add_left (le_mul_of_one_le_right (by positivity) hLP) _
      _ ≤ _ := by unfold B C; rw [add_mul,add_mul]; exact le_add_of_nonneg_right (by positivity)
  let X' (_ : Fin n) (ω : Ξ ε) := (X ε ω : ℂ)
  let Z' (_ : Fin n) (ω : Ξ ε) := (Z ε ω : ℂ)
  have hDNorm' (i : Fin n) : eLpNorm (X' i - Z' i) (Fintype.card (Fin n)) (μ ε) ≤ ENNReal.ofReal (D*ε) := by
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (g := fun ω ↦ X ε ω-Z ε ω) ?_)) hDNorm
    exact ae_of_all _ fun ω ↦ by simp [X',Z',← Complex.ofReal_sub,Complex.norm_real]
  have hZNorm' (i : Fin n) : eLpNorm (Z' i) (Fintype.card (Fin n)) (μ ε) ≤ ENNReal.ofReal (B ε) := by
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (g := Z ε) ?_)) hZNorm
    exact ae_of_all _ fun _ ↦ Complex.norm_real _
  have h := norm_uvOrderedCumulant_sub_le_of_slotLpError X' Z' (fun _ ↦ Complex.continuous_ofReal.measurable.comp hXm)
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hZm) hEps hDB hZNorm' hDNorm'
  change ‖realTestedCumulant (μ ε) (X ε) n-realTestedCumulant (μ ε) (Z ε) n‖ ≤ _
  rw [← Complex.norm_real,Complex.ofReal_sub,realTestedCumulant_ofReal,realTestedCumulant_ofReal]
  simpa only [E,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,X',Z',mul_assoc] using h

end
end FixedMass
