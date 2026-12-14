import FixedMass.PhysicalHeatFirstDifferenceL1
import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalHeatKernelSpatialDecay

/-! A physical rough-kernel point test has a deterministic spatial
modulus uniform over the positive-gap screened potentials. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem norm_physicalHeatSmoothedKernel_sub_le_L1_probes {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : UnitTorusOperator) (x y x' y' : UnitTorus) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ a b, ‖physicalHeatSmoothedKernel ht V (a,b)‖ ≤ M) :
    ‖physicalHeatSmoothedKernel (add_pos hs ht) V (x',y') -
      physicalHeatSmoothedKernel (add_pos hs ht) V (x,y)‖ ≤
      M*((∫ u : UnitTorus, |compactTorusHeat4 1 s (x'-u)-compactTorusHeat4 1 s (x-u)|) +
        (∫ u : UnitTorus, |compactTorusHeat4 1 s (y'-u)-compactTorusHeat4 1 s (y-u)|)) := by
  let ν : Measure UnitTorus := volume
  let p (x u : UnitTorus) := compactTorusHeat4 1 s (x-u)
  let Q := physicalHeatSmoothedKernel ht V
  let F (a b : UnitTorus) (z : UnitTorus × UnitTorus) :=
    (p a z.1 : ℂ)*(p b z.2 : ℂ)*Q z
  have hP (a : UnitTorus) : Continuous (p a) :=
    (uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id)
  have hF (a b : UnitTorus) : Continuous (F a b) :=
    ((Complex.continuous_ofReal.comp ((hP a).comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp ((hP b).comp continuous_snd))).mul
      (continuous_physicalHeatSmoothedKernel ht V)
  have hI (a b : UnitTorus) : Integrable (F a b) (ν.prod ν) :=
    (hF a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq (a b : UnitTorus) : physicalHeatSmoothedKernel (add_pos hs ht) V (a,b) = ∫ z, F a b z ∂ν.prod ν := by
    rw [integral_prod (F a b) (hI a b),physicalHeatSmoothedKernel_integral_endpoints hs ht]
    rfl
  let A (z : UnitTorus) := |p x' z-p x z|
  let B (z : UnitTorus) := |p y' z-p y z|
  let D (z : UnitTorus × UnitTorus) := A z.1*p y' z.2+p x z.1*B z.2
  have hA : Continuous A := ((hP x').sub (hP x)).abs
  have hB : Continuous B := ((hP y').sub (hP y)).abs
  have hD : Continuous D :=
    (((hA.comp continuous_fst).mul ((hP y').comp continuous_snd))).add
      (((hP x).comp continuous_fst).mul (hB.comp continuous_snd))
  have hDom (z : UnitTorus × UnitTorus) : ‖F x' y' z-F x y z‖ ≤ M*D z := by
    have hP₀ (a b : UnitTorus) : 0 ≤ p a b := periodHeat4Real_nonneg _ _ _
    have hE : F x' y' z-F x y z =
        ((p x' z.1-p x z.1 : ℝ) : ℂ)*(p y' z.2 : ℂ)*Q z +
          (p x z.1 : ℂ)*((p y' z.2-p y z.2 : ℝ) : ℂ)*Q z := by
      dsimp only [F]
      push_cast
      ring
    rw [hE]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP₀ x z.1),abs_of_nonneg (hP₀ y' z.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hBound z.1 z.2)
      (mul_nonneg (abs_nonneg _) (hP₀ y' z.2))) (mul_le_mul_of_nonneg_left (hBound z.1 z.2)
      (mul_nonneg (hP₀ x z.1) (abs_nonneg _)))).trans_eq (by dsimp only [D,A,B]; ring)
  rw [hEq,hEq,← integral_sub (hI x' y') (hI x y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((hI x' y').sub (hI x y)).norm
    ((continuous_const.mul hD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hDom).trans_eq ?_
  haveI : ν.IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  have hMass (a : UnitTorus) : (∫ u, p a u ∂ν) = 1 := by
    dsimp only [p]
    rw [integral_sub_left_eq_self,compactTorusHeat4_mass 1 hs]
  have hCont₀ : Continuous (fun z : UnitTorus × UnitTorus ↦ A z.1*p y' z.2) :=
    (hA.comp continuous_fst).mul ((hP y').comp continuous_snd)
  have hCont₁ : Continuous (fun z : UnitTorus × UnitTorus ↦ p x z.1*B z.2) :=
    ((hP x).comp continuous_fst).mul (hB.comp continuous_snd)
  rw [integral_const_mul]
  dsimp only [D]
  rw [integral_add (hCont₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hCont₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod_mul A (p y'),integral_prod_mul (p x) B,hMass,hMass,mul_one,one_mul]
set_option maxHeartbeats 950000 in
theorem exists_physicalHeatKernel_spatial_modulus_of_gap
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ x y x' y' : UnitTorus, dist x x' ≤ r → dist y y' ≤ r →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let Q := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω))
      r^6*‖Q (x',y')-Q (x,y)‖ ≤ B*(dist x x'/r+dist y y'/r) := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le (half_pos hα)
  obtain ⟨A,γ,hA,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ (half_pos hα)
  refine ⟨A*C,by positivity,?_⟩
  intro Ω _ r hr hr₁ hπ hTime hL U ω hGap x y x' y' hx hy K ht Q
  let s := α/2*r^2
  have hs : 0 < s := mul_pos (half_pos hα) (sq_pos_of_pos hr)
  have hsTime : 4*(α/2*r^2) ≤ 1 := by nlinarith only [hTime,mul_nonneg hα.le (sq_nonneg r)]
  let V := effectivePotential K (U.operator ω)
  have hBase (a b : UnitTorus) : ‖physicalHeatSmoothedKernel hs V (a,b)‖ ≤ A*r⁻¹^6 := by
    have h := hDecay hr hr₁ hπ hsTime U ω hGap a b
    exact h.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hr.le))))
  have hEq (a b : UnitTorus) : physicalHeatSmoothedKernel (add_pos hs hs) V (a,b) = Q (a,b) :=
    physicalHeatSmoothedKernel_congr_time (add_pos hs hs) ht (by dsimp only [s]; ring) V a b
  have h := norm_physicalHeatSmoothedKernel_sub_le_L1_probes hs hs V x y x' y' (by positivity) hBase
  rw [hEq x' y',hEq x y] at h
  letI : Fact (0 < (1:ℝ)/r) := ⟨div_pos zero_lt_one hr⟩
  have hL' : 2*Real.sqrt (4*(α/2)) ≤ 1/r := by
    rw [show 4*(α/2) = 2*α by ring]
    exact hL
  have hUL := add_le_add (hHeat hr hL' x x' hx) (hHeat hr hL' y y' hy)
  calc
    _ ≤ r^6*((A*r⁻¹^6)*(C*(dist x x'/r)+C*(dist y y'/r))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hUL (by positivity))) (by positivity)
    _ = _ := by
      rw [show r^6*((A*r⁻¹^6)*(C*(dist x x'/r)+C*(dist y y'/r))) =
        (r^6*r⁻¹^6)*(A*C*(dist x x'/r+dist y y'/r)) by ring,
        ← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]

end FixedMass
