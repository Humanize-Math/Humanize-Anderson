import FixedMass.ScreeningWeightGeometry
import FixedMass.ScreeningCorrectionExponentialMoment
import FixedMass.ScreeningPhysicalScaleGap

/-! Uniform off-diagonal bounds on the actual screened resolvent and its square. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

private theorem cosh_sub_one_le_sq_mul_exp_abs (s : ℝ) :
    Real.cosh s - 1 ≤ s ^ 2 * Real.exp |s| / 2 := by
  let t := |s|
  have ht : 0 ≤ t := abs_nonneg _
  have hExp : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hExp' : 1 - Real.exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
  have hSq := pow_le_pow_left₀ hExp hExp' 2
  have hEq : Real.cosh s - 1 = (1 - Real.exp (-t)) ^ 2 * Real.exp t / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    change (Real.exp t + Real.exp (-t)) / 2 - 1 = _
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  rw [hEq, ← sq_abs s]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSq (Real.exp_pos _).le) (by norm_num)

private theorem norm_unitTorusExponentialWeight_jet_le (ψ : C(UnitTorus, ℝ))
    (hψ : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x))) (i : Fin 4) (z : UnitTorus) :
    let Ψ : C(UnitTorus, ℂ) := ⟨fun z => (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
    ‖unitCutoffJet (unitTorusExponentialWeight ψ) i 1 z‖ =
      Real.exp (ψ z) * ‖unitCutoffJet Ψ i 1 z‖ := by
  intro Ψ
  let x := torusRepresentative4 1 z
  let e : Coordinates 4 := Pi.single i (1 : ℝ)
  let f (t : ℝ) := ψ (torusProjection4 1 (x + t • e))
  have hLine : ContDiff ℝ ∞ (fun t : ℝ => x + t • e) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hSmooth : ContDiff ℝ ∞ f := hψ.comp hLine
  have hd : HasDerivAt f (deriv f 0) 0 := (hSmooth.differentiable (by simp) _).hasDerivAt
  have hE := ((Real.hasDerivAt_exp (f 0)).comp 0 hd).ofReal_comp
  have hR := hd.ofReal_comp
  have hPsi : ContDiff ℝ ∞ (fun v => Ψ (torusProjection4 1 v)) := Complex.ofRealCLM.contDiff.comp hψ
  have hExp : ContDiff ℝ ∞ (fun v => unitTorusExponentialWeight ψ (torusProjection4 1 v)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hψ)
  have hJ₁ := smoothDirectionalJet_hasDerivAt e x hPsi 0 0
  have hJ₂ := smoothDirectionalJet_hasDerivAt e x hExp 0 0
  simp only [smoothDirectionalJet, zero_smul, add_zero] at hJ₁ hJ₂
  have hEq₁ : unitCutoffJet Ψ i 1 z = ((deriv f 0 : ℝ) : ℂ) := hJ₁.unique hR
  have hEq₂ : unitCutoffJet (unitTorusExponentialWeight ψ) i 1 z =
    ((Real.exp (f 0) * deriv f 0 : ℝ) : ℂ) := hJ₂.unique hE
  have hf : f 0 = ψ z := by simp [f,x]
  rw [hEq₁,hEq₂,hf,Complex.ofReal_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem screeningDistanceWeight_metric_variation (z₀ : UnitTorus) {r κ A : ℝ}
    (hr : 0 < r) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hJ : ∀ i x, ‖unitCutoffJet (⟨fun z => (screeningDistanceWeight z₀ r κ z : ℂ),
        Complex.continuous_ofReal.comp (screeningDistanceWeight z₀ r κ).continuous⟩) i 1 x‖ ≤ A * κ / r)
    (x y : UnitTorus) :
    |screeningDistanceWeight z₀ r κ x - screeningDistanceWeight z₀ r κ y| ≤ (4 * A * κ / r) * dist x y := by
  let Ψ : C(UnitTorus, ℂ) := ⟨fun z => (screeningDistanceWeight z₀ r κ z : ℂ),
    Complex.continuous_ofReal.comp (screeningDistanceWeight z₀ r κ).continuous⟩
  have hSm : ContDiff ℝ ∞ (fun x => Ψ (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp (screeningDistanceWeight_smooth z₀ hr κ)
  have h := norm_unitTorusCutoff_sub_le_of_jet_bound Ψ hSm (M := A * κ / r) (by positivity) hJ x y
  change ‖(screeningDistanceWeight z₀ r κ x : ℂ) - (screeningDistanceWeight z₀ r κ y : ℂ)‖ ≤ _ at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 1
  ring

/-- Uniform screened solve with the smooth radial weight. Its metric
variation can be required to lie below any prescribed positive threshold. -/
theorem exists_physicalScreenedInverse_radial_weight_bound {m δ β₀ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hβ₀ : 0 < β₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ y : UnitTorus,
      let ψ := screeningDistanceWeight y r κ
      let W := torusMultiplication (unitTorusExponentialWeight ψ)
      let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      (∀ z w, |ψ z - ψ w| ≤ β₀ * (dist z w / r)) ∧
        ∀ u : UnitTorusL2, ‖W (R u)‖ ≤ ((2 / δ) * r ^ 2) * ‖W u‖ := by
  obtain ⟨A,hA,hJet⟩ := exists_screeningDistanceWeight_jet_bound
  obtain ⟨β,M,hβ,hM,hMoment⟩ := exists_freeCorrectionKernel_exponential_secondMoment_bound hm
  let L := 4 * A
  let H := 4 * A ^ 2 + L ^ 2 * M / 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let b := min β β₀
  let κ := min (b / (L + 1)) (Real.sqrt (δ / (2 * (H + 1))))
  have hκ : 0 < κ := lt_min (div_pos (lt_min hβ hβ₀) (by positivity)) (Real.sqrt_pos.2 (by positivity))
  have hKb : L * κ ≤ b := by
    have h := (le_div_iff₀ (by positivity : 0 < L + 1)).1 (min_le_left (b / (L + 1)) (Real.sqrt (δ / (2 * (H + 1)))))
    linarith only [h,hκ.le]
  have hKβ : L * κ ≤ β := hKb.trans (min_le_left _ _)
  have hKβ₀ : L * κ ≤ β₀ := hKb.trans (min_le_right _ _)
  have hKH : κ ^ 2 * H ≤ δ / 2 := by
    have h := pow_le_pow_left₀ hκ.le (min_le_right (b / (L + 1)) (Real.sqrt (δ / (2 * (H + 1))))) 2
    rw [Real.sq_sqrt (by positivity)] at h
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * (H + 1))).1 h
    have hMono : κ ^ 2 * H ≤ κ ^ 2 * (H + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg κ)
    rw [show κ ^ 2 * (2 * (H + 1)) = 2 * (κ ^ 2 * (H + 1)) by ring] at h'
    exact hMono.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa only [mul_comm] using h'))
  refine ⟨κ,hκ,?_⟩
  intro Ω _ r hr hr₁ hStep U sample hGap y
  dsimp only
  let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
  let ψ := screeningDistanceWeight y r κ
  let N := torusMultiplication (unitTorusExponentialWeight ψ)
  let k := A * κ / r
  let E := (L * κ / r) ^ 2 * M / 2
  let c := δ / r ^ 2
  let K := freeCorrectionKernel m (r ^ 2)
  let Q := exponentialKernelMoment K ψ
  have hκ₀ : 0 ≤ κ := hκ.le
  have hAbs (z w : UnitTorus) : |ψ z - ψ w| ≤ (L * κ / r) * dist z w :=
    screeningDistanceWeight_metric_variation y hr hκ₀ hA (hJet y hr hκ₀) z w
  have hPoint (z w : UnitTorus) : Q (z,w) ≤ ((L * κ / r) ^ 2 / 2) *
      (‖K (z,w)‖ * dist z w ^ 2 * Real.exp (β * (dist z w / r))) := by
    have hAbsβ : |ψ z - ψ w| ≤ β * (dist z w / r) := by
      refine (hAbs z w).trans ?_
      rw [show L * κ / r * dist z w = (L * κ) * (dist z w / r) by ring]
      exact mul_le_mul_of_nonneg_right hKβ (div_nonneg dist_nonneg hr.le)
    have hS := pow_le_pow_left₀ (abs_nonneg _) (hAbs z w) 2
    rw [sq_abs, mul_pow] at hS
    have hExp := Real.exp_le_exp.mpr hAbsβ
    have hCosh : Real.cosh (ψ z - ψ w) - 1 ≤
        ((L * κ / r) ^ 2 * dist z w ^ 2) * Real.exp (β * (dist z w / r)) / 2 :=
      (cosh_sub_one_le_sq_mul_exp_abs _).trans (div_le_div_of_nonneg_right
        (mul_le_mul hS hExp (Real.exp_pos _).le (by positivity)) (by norm_num))
    calc
      Q (z,w) ≤ ‖K (z,w)‖ * (((L * κ / r) ^ 2 * dist z w ^ 2) *
          Real.exp (β * (dist z w / r)) / 2) := mul_le_mul_of_nonneg_left hCosh (norm_nonneg _)
      _ = _ := by ring
  have hQc : Continuous Q := by
    exact (continuous_freeCorrectionKernel hm (pow_pos hr 2)).norm.mul
      ((Real.continuous_cosh.comp ((ψ.continuous.comp continuous_fst).sub
        (ψ.continuous.comp continuous_snd))).sub continuous_const)
  obtain ⟨D,hQ⟩ := isCompact_univ.exists_bound_of_continuousOn hQc.continuousOn
  have hUniform (z : UnitTorus × UnitTorus) : Q z ≤ D := (Real.le_norm_self _).trans (hQ z (mem_univ _))
  have hMoms := hMoment hr hr₁ hStep
  have hRow (z : UnitTorus) : (∫ w : UnitTorus, Q (z,w)) ≤ E := by
    let F (w : UnitTorus) := ‖K (z,w)‖ * dist z w ^ 2 * Real.exp (β * (dist z w / r))
    have hF : Continuous F := by
      have hCoord : Continuous (fun w : UnitTorus => (z,w)) := continuous_const.prodMk continuous_id
      have hDist : Continuous (fun w : UnitTorus => dist z w) := continuous_dist.comp hCoord
      exact (((continuous_freeCorrectionKernel hm (pow_pos hr 2)).comp hCoord).norm.mul (hDist.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hDist.div_const _)))
    have hQ' : Continuous (fun w : UnitTorus => Q (z,w)) := hQc.comp (continuous_const.prodMk continuous_id)
    have hQi : Integrable (fun w : UnitTorus => Q (z,w)) volume :=
      hQ'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hFi : Integrable (fun w : UnitTorus => ((L * κ / r) ^ 2 / 2) * F w) volume :=
      (continuous_const.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono hQi hFi (hPoint z)
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hMoms.1 z) (by positivity)).trans_eq (by dsimp only [E]; ring))
  have hCol (w : UnitTorus) : (∫ z : UnitTorus, Q (z,w)) ≤ E := by
    let F (z : UnitTorus) := ‖K (z,w)‖ * dist z w ^ 2 * Real.exp (β * (dist z w / r))
    have hF : Continuous F := by
      have hCoord : Continuous (fun z : UnitTorus => (z,w)) := continuous_id.prodMk continuous_const
      have hDist : Continuous (fun z : UnitTorus => dist z w) := continuous_dist.comp hCoord
      exact (((continuous_freeCorrectionKernel hm (pow_pos hr 2)).comp hCoord).norm.mul (hDist.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hDist.div_const _)))
    have hQ' : Continuous (fun z : UnitTorus => Q (z,w)) := hQc.comp (continuous_id.prodMk continuous_const)
    have hQi : Integrable (fun z : UnitTorus => Q (z,w)) volume :=
      hQ'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hFi : Integrable (fun z : UnitTorus => ((L * κ / r) ^ 2 / 2) * F z) volume :=
      (continuous_const.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono hQi hFi (fun z => hPoint z w)
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hMoms.2 w) (by positivity)).trans_eq (by dsimp only [E]; ring))
  have hGain : 4 * k ^ 2 + E ≤ c / 2 := by
    have h := div_le_div_of_nonneg_right hKH (sq_nonneg r)
    convert h using 1 <;> (dsimp only [k,E,c,H,L]; ring)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hSmall : 4 * k ^ 2 + E < c := hGain.trans_lt (by linarith only [hc])
  have hSmooth := screeningDistanceWeight_smooth y hr κ
  have hWeight (u : UnitTorusL2) : ‖N (R u)‖ ≤ ((2 / δ) * r ^ 2) * ‖N u‖ := by
    have h := physicalScreenedInverse_exponential_weight hm (pow_pos hr 2) hc
      (show 0 ≤ k by dsimp only [k]; positivity) hSmall U sample hGap ψ
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hSmooth))
      (fun i z => by
        rw [norm_unitTorusExponentialWeight_jet_le ψ hSmooth]
        exact (mul_le_mul_of_nonneg_left (hJet y hr hκ₀ i z) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      hUniform hRow hCol u
    have hInv : (c - (4 * k ^ 2 + E))⁻¹ ≤ (2 / δ) * r ^ 2 := by
      have h := (inv_le_inv₀ (sub_pos.mpr hSmall) (half_pos hc)).2 (show c / 2 ≤ c - (4 * k ^ 2 + E) by linarith only [hGain])
      refine h.trans_eq ?_
      dsimp only [c]
      field_simp [hδ.ne',hr.ne'] <;> ring
    exact h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have hAbs₀ (z w : UnitTorus) : |ψ z - ψ w| ≤ β₀ * (dist z w / r) := by
    refine (hAbs z w).trans ?_
    rw [show L * κ / r * dist z w = (L * κ) * (dist z w / r) by ring]
    exact mul_le_mul_of_nonneg_right hKβ₀ (div_nonneg dist_nonneg hr.le)
  exact ⟨hAbs₀,hWeight⟩

/-- Source data supported on a radius-`r` cube have exponentially
small screened response on a separated cube, uniformly in the realization. -/
theorem exists_physicalScreenedInverse_cube_bounds {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (x y : UnitTorus) (f : UnitTorusL2),
      (∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ Metric.closedBall y r → f z = 0) →
      let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let F := Metric.closedBall x r
      let hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet
      ‖restrictedTorusL2 F hF (R f)‖ ≤ C * r ^ 2 * Real.exp (-γ * (dist x y / r)) * ‖f‖ ∧
      ‖restrictedTorusL2 F hF (R (R f))‖ ≤ C * r ^ 4 * Real.exp (-γ * (dist x y / r)) * ‖f‖ := by
  obtain ⟨κ,hκ,hWeighted⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ one_pos
  let γ := 2 * κ / 3
  let b₀ := κ * (1 + 2 * Real.pi + 2 / 3)
  let C := (max (2 / δ) ((2 / δ) ^ 2)) * Real.exp b₀
  have hC : 0 ≤ C := mul_nonneg ((div_nonneg (by norm_num) hδ.le).trans (le_max_left _ _)) (Real.exp_pos _).le
  refine ⟨C,γ,hC,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hStep U sample hGap x y f hf
  dsimp only
  let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
  let ψ := screeningDistanceWeight y r κ
  let N := torusMultiplication (unitTorusExponentialWeight ψ)
  have hκ₀ : 0 ≤ κ := hκ.le
  have hWeight := (hWeighted hr hr₁ hStep U sample hGap y).2
  let a := (κ / r) * (2 * (dist x y - r) / 3)
  let b := κ * (1 + 2 * Real.pi)
  have hSource (z : UnitTorus) (hz : z ∈ Metric.closedBall y r) : ψ z ≤ b := by
    refine (screeningDistanceWeight_bounds y z hr hr₁ hκ₀).2.trans ?_
    have h := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (show 0 ≤ 2 * Real.pi by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add_left h r) (div_nonneg hκ₀ hr.le)).trans_eq ?_
    dsimp only [b]
    field_simp [hr.ne']
    ring
  have hTarget (z : UnitTorus) (hz : z ∈ Metric.closedBall x r) : a ≤ ψ z := by
    have hDist : dist x y - r ≤ dist z y := by
      have h := dist_triangle x z y
      rw [dist_comm x z] at h
      linarith only [h, Metric.mem_closedBall.mp hz]
    have h := (screeningDistanceWeight_bounds y z hr hr₁ hκ₀).1
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDist
      (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)) (div_nonneg hκ₀ hr.le)).trans h
  have hEx : b - a = b₀ + -γ * (dist x y / r) := by
    dsimp only [a,b,b₀,γ]
    field_simp [hr.ne']
    ring
  have hWeight₂ : ‖N (R (R f))‖ ≤ (((2 / δ) ^ 2) * r ^ 4) * ‖N f‖ := by
    refine ((hWeight (R f)).trans (mul_le_mul_of_nonneg_left (hWeight f) (by positivity))).trans_eq ?_
    ring
  constructor
  · have h := norm_restricted_screenedInverse_le_of_weight ψ R Metric.isClosed_closedBall.measurableSet
      (show 0 ≤ (2 / δ) * r ^ 2 by positivity) hSource hTarget f hf (hWeight f)
    refine h.trans ?_
    rw [hEx, Real.exp_add]
    calc
      _ = ((2 / δ) * Real.exp b₀) * r ^ 2 * Real.exp (-γ * (dist x y / r)) * ‖f‖ := by ring
      _ ≤ C * r ^ 2 * Real.exp (-γ * (dist x y / r)) * ‖f‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have h := norm_restricted_screenedInverse_le_of_weight ψ (R * R) Metric.isClosed_closedBall.measurableSet
      (show 0 ≤ ((2 / δ) ^ 2) * r ^ 4 by positivity) hSource hTarget f hf hWeight₂
    refine h.trans ?_
    rw [hEx, Real.exp_add]
    calc
      _ = (((2 / δ) ^ 2) * Real.exp b₀) * r ^ 4 * Real.exp (-γ * (dist x y / r)) * ‖f‖ := by ring
      _ ≤ C * r ^ 4 * Real.exp (-γ * (dist x y / r)) * ‖f‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end FixedMass
