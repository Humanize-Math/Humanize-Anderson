import PAM4D.TaggedEndpointZeroMode

/-! Exact Fourier testing of both exterior heat factors of a Wilson vertex. -/

open Function MeasureTheory Polynomial
open scoped BigOperators ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonExteriorHeatMultiplier (L t : ℝ) (k : Grid 4) : ℂ :=
  Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ))

theorem wilsonExteriorHeatMultiplier_ne_zero (L t : ℝ) (k : Grid 4) :
    wilsonExteriorHeatMultiplier L t k ≠ 0 := Complex.exp_ne_zero _

theorem uvBoundedComplexHeatConvolution_real_fourier {t : ℝ} (ht : 0 < t)
    (f : C(T,ℂ)) (k : Grid 4) :
    (∫ x, compactTorusCharacter L k x * uvBoundedComplexHeatConvolution L (t:ℂ) ht f x) =
      wilsonExteriorHeatMultiplier L t k * ∫ x, compactTorusCharacter L k x * f x := by
  rw [uvBoundedComplexHeatConvolution_real_time ht]
  let c := taggedStochasticCharacter4 L k
  let H := wilsonEndpointHeatProfile (L := L) ht
  let F (z : T × T) := c z.1 * (H z.2 * f (z.1 - z.2))
  have hC : Continuous F := (c.continuous.comp continuous_fst).mul
    ((H.continuous.comp continuous_snd).mul (f.continuous.comp (continuous_fst.sub continuous_snd)))
  have hI : Integrable F ((volume : Measure T).prod volume) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, c x * (∫ y, H y * f (x-y))) = _
  simp_rw [← integral_const_mul]
  change (∫ x : T, ∫ y : T, F (x,y)) = _
  rw [integral_integral_swap hI]
  have hShift (y : T) : (∫ x : T, F (x,y)) = (H y * c y) * ∫ x, c x * f x := by
    rw [← integral_add_right_eq_self (fun x : T => F (x,y)) y, ← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    change compactTorusCharacter L k (x+y) * (H y * f (x+y-y)) =
      (H y * compactTorusCharacter L k y) * (compactTorusCharacter L k x * f x)
    rw [add_sub_cancel_right, compactTorusCharacter_add]
    ring
  simp_rw [hShift, integral_mul_const]
  unfold wilsonExteriorHeatMultiplier
  rw [show (∫ y : T, H y * c y) = Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ)) from
    compactTorusHeat4_fourierMultiplier L ht k]
  exact (integral_const_mul _ _).symm

theorem wilsonRightHeatProfile_fourier {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    (∫ y, compactTorusCharacter L k y • uvArityRightHeatProfile4 (L := L) ht y) =
      wilsonExteriorHeatMultiplier L t k • taggedStochasticCharacter4 L k := by
  ext x
  let F (y : T) := compactTorusCharacter L k y • uvArityRightHeatProfile4 (L := L) ht y
  have hF : Integrable F := ((compactTorusCharacter_continuous L k).smul
    (uvArityRightHeatProfile4_continuous ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (ContinuousMap.evalCLM ℂ x) (∫ y, F y) = _
  rw [← (ContinuousMap.evalCLM ℂ x).integral_comp_comm hF]
  change (∫ y : T, compactTorusCharacter L k y * (compactTorusHeat4 L t (y-x) : ℂ)) = _
  simp only [mul_comm (compactTorusCharacter L k _)]
  exact compactTorusHeat4_shifted_fourierMultiplier L ht k x

/-- Fourier tests on the physical endpoints are exactly the unsmoothed
operator tests with one heat multiplier for each endpoint. The heat time
and the Green cutoff in the vertex are separate parameters. -/
theorem wilsonSmoothedVertexEndpoint_prod_integral_fourier {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) (A : C(T,ℂ)) (k l : Grid 4) :
    let V := (finiteVertex (M + 1) (uvBoundedPotential A G Q)
      (C (angledConvolutionPath4 L hu huRe m s))).coeff n
    (∫ p : T × T, (compactTorusCharacter L k p.1 * compactTorusCharacter L l p.2) *
      wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A p.1 p.2 ∂(volume.prod volume)) =
      (wilsonExteriorHeatMultiplier L t k * wilsonExteriorHeatMultiplier L t l) *
        ∫ x, compactTorusCharacter L k x * V (taggedStochasticCharacter4 L l) x := by
  intro V
  let F := uvArityRightHeatProfile4 (L := L) ht
  let S := uvBoundedComplexHeatConvolution L (t : ℂ) ht
  let a := compactTorusCharacter L k
  let b := compactTorusCharacter L l
  have ha := compactTorusCharacter_continuous L k
  have hb := compactTorusCharacter_continuous L l
  have hF : Continuous F := uvArityRightHeatProfile4_continuous ht
  have hEval : Continuous (fun z : C(T, ℂ) × T => z.1 z.2) := continuous_eval
  have hCont : Continuous (fun p : T × T => (a p.1 * b p.2) * S (V (F p.2)) p.1) :=
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).mul
      (hEval.comp (((S.continuous.comp (V.continuous.comp hF)).comp continuous_snd).prodMk continuous_fst))
  change (∫ p : T × T, (a p.1 * b p.2) * S (V (F p.2)) p.1 ∂(volume.prod volume)) = _
  rw [integral_prod _ (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hRight (x : T) : (∫ y, (a x * b y) * S (V (F y)) x) =
      wilsonExteriorHeatMultiplier L t l * (a x * S (V (taggedStochasticCharacter4 L l)) x) := by
    let E := (ContinuousMap.evalCLM ℂ x).comp (S.comp V)
    have hI : Integrable (fun y ↦ b y • F y) :=
      (hb.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = a x * ∫ y, E (b y • F y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y ↦ by
          simp only [E, map_smul, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, smul_eq_mul, mul_assoc]
      _ = a x * E (wilsonExteriorHeatMultiplier L t l • taggedStochasticCharacter4 L l) := by
        rw [E.integral_comp_comm hI, wilsonRightHeatProfile_fourier ht l]
      _ = _ := by simp only [E,map_smul,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,smul_eq_mul]; ring
  simp_rw [hRight, integral_const_mul]
  rw [uvBoundedComplexHeatConvolution_real_fourier ht (V (taggedStochasticCharacter4 L l)) k]
  ring

end PAM4D
