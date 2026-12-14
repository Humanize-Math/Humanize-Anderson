import FixedMass.PhysicalHeatMultiplierWeight
import FixedMass.PhysicalInitialQuadraticTail
import FixedMass.InitialMean
import FixedMass.PhysicalHeatCumulantMass

/-! The local heat-smoothed clipping error in the actual kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem abs_symmetric_clipping_error_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |max (-b) (min b x)-x| ≤ x^2/b := by
  by_cases h : x < -b
  · rw [min_eq_right (by linarith),max_eq_left h.le,abs_of_nonneg (by linarith)]
    rw [le_div_iff₀ hb]
    nlinarith only [sq_nonneg (x+b), mul_nonneg hb.le (show 0 ≤ -b-x by linarith)]
  · by_cases h' : b < x
    · rw [min_eq_left h'.le,max_eq_right (by linarith),abs_of_nonpos (by linarith)]
      rw [le_div_iff₀ hb]
      nlinarith only [sq_nonneg (x-b),mul_nonneg hb.le (show 0 ≤ x-b by linarith)]
    · rw [min_eq_right (le_of_not_gt h'),max_eq_right (le_of_not_gt h),sub_self,abs_zero]
      positivity

theorem norm_clampedPotential_sub_raw_le {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) (z : UnitTorus) :
    ‖(clampedPotential B strength ε noise - rawPotential strength ε noise) z‖ ≤
      (coupling strength ε*(noise z).re)^2/(B/ε^2) := by
  change ‖Complex.ofReal (max (-B/ε^2) (min (B/ε^2) (coupling strength ε*(noise z).re))) -
    Complex.ofReal (coupling strength ε*(noise z).re)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,neg_div]
  exact abs_symmetric_clipping_error_le (div_pos hB (sq_pos_of_pos hε)) _

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialClippingKernel_eLpNorm (φ : UnitTorusMollifier)
    {B α c : ℝ} (hB : 0 < B) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength : ℝ} (hε : 0 < ε),
      ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 → c*ε ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Y (ω : Ω) := physicalHeatSmoothedKernel ht
        (torusMultiplication (clampedPotential B strength ε (φ.sample W ε ω) -
          rawPotential strength ε (φ.sample W ε ω))) (x,y)
      eLpNorm Y p P ≤ ENNReal.ofReal
        (C*r⁻¹^6*(coupling strength ε)^2*p*Real.exp (-(2*(dist x y/r)))) := by
  classical
  obtain ⟨D,hD,hMultiplier⟩ := exists_weighted_physicalHeatMultiplier_le hα (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨A,hA,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail (show (0 : ℝ) < 1 by norm_num) hc.le
  obtain ⟨Lip,hLip,hLipBound⟩ := φ.exists_lipschitz_bound
  let M := 66 * physicalNoiseScale φ.radius φ.bound Lip
  have hφB := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hM : 0 < M := mul_pos (by norm_num) (physicalNoiseScale_pos φ.radius_nonneg hφB hLip)
  let E := 1 + D*c^2*M^2/B
  have hE : 0 < E := by dsimp only [E]; positivity
  let C := (1+(1+A)*Real.exp 1)^2*E*2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W ε strength hε hε₁ hStrength hClear hr₁ hTime x y p hp r ht Y
  have hr : 0 < r := mul_pos hc hε
  let g := coupling strength ε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let ξ (z : UnitTorus) (ω : Ω) := (φ.sample W ε ω z).re
  let V (ω : Ω) := clampedPotential B strength ε (φ.sample W ε ω) - rawPotential strength ε (φ.sample W ε ω)
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) :=
    Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  have hMeas : Measurable Y := by
    let b (q : Ω × UnitTorus) := (φ.sample W ε q.1,q.2)
    have hb : Measurable b := ((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd
    have hEval : Continuous (fun q : C(UnitTorus, ℂ) × UnitTorus ↦ q.1 q.2) := continuous_eval
    have hξm : Measurable (fun q : Ω × UnitTorus ↦ ξ q.2 q.1) :=
      Complex.continuous_re.measurable.comp (hEval.measurable.comp hb)
    let X (q : Ω × UnitTorus) : ℂ := (unitHeatNoiseTest ht x y q.2 : ℂ) * V q.1 q.2
    have hV : Measurable (fun q : Ω × UnitTorus ↦ V q.1 q.2) := by
      change Measurable (fun q : Ω × UnitTorus ↦
        (initialClampedValue φ W B strength ε q.1 q.2 : ℂ) - (g*ξ q.2 q.1 : ℝ))
      exact (Complex.continuous_ofReal.measurable.comp (measurable_initialClampedValue φ W B strength ε)).sub
        (Complex.continuous_ofReal.measurable.comp (hξm.const_mul g))
    have hH : Measurable (fun q : Ω × UnitTorus ↦ (unitHeatNoiseTest ht x y q.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((unitHeatNoiseTest ht x y).continuous.measurable.comp measurable_snd)
    have hXm : Measurable X := hH.mul hV
    have hEq : Y = fun ω ↦ ∫ z, X (ω,z) := funext fun ω ↦ physicalHeatSmoothedKernel_mul_eq_integral ht (V ω) x y
    rw [hEq]
    exact hXm.stronglyMeasurable.integral_prod_right'.measurable
  let η := 2*(dist x y/r)
  let K := Real.sqrt E*r⁻¹^3*g*Real.exp (-(η/2))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK₂ : K^2 = E*r⁻¹^6*g^2*Real.exp (-η) := by
    simp only [K,mul_pow,Real.sq_sqrt hE.le,← pow_mul]
    rw [pow_two (Real.exp (-(η/2))),← Real.exp_add,show -(η/2)+ -(η/2) = -η by ring]
  have hP (u : ℝ) (hu : 1 ≤ u) : P {ω | K^2*u^2 < ‖Y ω‖} ≤ ENNReal.ofReal ((1+A)*Real.exp (-(u^2))) := by
    let Bad := {ω | ∃ z, (M/ε^2*u)*Real.exp (1*(dist z y/r)) < |ξ z ω|}
    have hBad : P Bad ≤ ENNReal.ofReal (A*Real.exp (-(u^2))) := by
      have h := hTail hε φ.radius_nonneg hφB hLip hClear hr le_rfl y W φ.smooth.continuous.measurable
        φ.support φ.bounded hLipBound ξ hξCont hξTest u hu
      have hId : 66*(physicalNoiseScale φ.radius φ.bound Lip/ε^2) = M/ε^2 := by dsimp only [M]; ring
      simpa only [hId,Bad] using h
    refine ((measure_mono (t := Bad) ?_).trans hBad).trans ?_
    · intro ω hω
      by_contra hb
      have hU : 0 ≤ u := zero_le_one.trans hu
      let a := (g*(M/ε^2*u))^2/(B/ε^2)
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      have hLocal (z : UnitTorus) : ‖V ω z‖ ≤ a*Real.exp (2*(dist z y/r)) := by
        have hξ (z : UnitTorus) : |ξ z ω| ≤ M/ε^2*u*Real.exp (1*(dist z y/r)) :=
          le_of_not_gt (fun hz ↦ hb ⟨z,hz⟩)
        refine (norm_clampedPotential_sub_raw_le hB hε strength (φ.sample W ε ω) z).trans ?_
        change (g*ξ z ω)^2/(B/ε^2) ≤ _
        rw [← sq_abs,abs_mul,abs_of_nonneg hg.le]
        refine (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hg.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hξ z) hg.le) 2) (by positivity)).trans_eq ?_
        rw [show g*(M/ε^2*u*Real.exp (1*(dist z y/r))) =
          (g*(M/ε^2*u))*Real.exp (dist z y/r) by ring,mul_pow,pow_two (Real.exp _),← Real.exp_add]
        dsimp only [a]
        rw [show dist z y/r+dist z y/r = 2*(dist z y/r) by ring]
        ring
      have hVal := hMultiplier hr hr₁ hTime (V ω) x y ha hLocal
      change r^4*‖Y ω‖ ≤ _ at hVal
      have hCalc : r^2*(D*a) = (D*c^2*M^2/B)*g^2*u^2 := by
        dsimp only [a,r]
        field_simp [hB.ne',hε.ne']
        ring
      have hVal' : r^6*‖Y ω‖ ≤ E*g^2*u^2*Real.exp (-η) := by
        have hScale : r^6*‖Y ω‖ = r^2*(r^4*‖Y ω‖) := by ring
        rw [hScale]
        refine (mul_le_mul_of_nonneg_left hVal (sq_nonneg r)).trans ?_
        rw [← mul_assoc,hCalc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg g))
            (sq_nonneg u)) (Real.exp_nonneg _)
      change K^2*u^2 < ‖Y ω‖ at hω
      have hLt := mul_lt_mul_of_pos_left hω (pow_pos hr 6)
      rw [hK₂,show r^6*(E*r⁻¹^6*g^2*Real.exp (-η)*u^2) = E*g^2*u^2*Real.exp (-η) by
        rw [inv_pow]; field_simp [hr.ne']; ring] at hLt
      exact (not_lt_of_ge hVal') hLt
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
  refine (eLpNorm_le_of_square_envelope_tail P hMeas hK (le_add_of_nonneg_right hA) hP hp).trans_eq ?_
  rw [hK₂]
  congr 1
  dsimp only [C,η,g]
  ring

end FixedMass
