import FixedMass.PhysicalHeatKernelForm
import FixedMass.FourierConnector
import FixedMass.TerminalMultipliers
import PAM4D.EndpointAnchoredSources
import PAM4D.HeatOrigin

/-! The exact residual heat connector after assigning one smoothing
factor to each daughter endpoint, with both constants of v9, §4.1. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def smoothingResidualTime (α τ : ℝ) : ℝ := (1 - 2 * α) * τ

theorem smoothingResidualTime_pos {α τ : ℝ} (hα : α < 1 / 2) (hτ : 0 < τ) :
    0 < smoothingResidualTime α τ := mul_pos (by linarith) hτ

def physicalResidualConnector (m α τ : ℝ) (x : UnitTorus) : ℂ :=
  ((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ) * (compactTorusHeat4 1 (smoothingResidualTime α τ) x : ℂ)

theorem measurable_physicalResidualConnector (m α τ : ℝ) :
    Measurable (physicalResidualConnector m α τ) :=
  (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable 1 _)).const_mul _

set_option maxHeartbeats 2600000 in
theorem cutoffHeatLog_factor_residual {m r₀ α : ℝ} (hr : 0 < r₀) (hα : 0 ≤ α) (hα' : α < 1 / 2) (s : ℝ) :
    let τ := cutoffTime r₀ s
    let hτ := cutoffTime_pos hr s
    let S := terminalSmoothing α τ hα hτ
    let H : UnitTorusOperator := ((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ) •
      torusFourierHeat (smoothingResidualTime α τ) (smoothingResidualTime_pos hα' hτ).le
    cutoffHeatLog m hr s = S * H * S := by
  intro τ hτ S H
  have hS : S = torusFourierHeat (L := 1) (α * τ) (mul_nonneg hα hτ.le) :=
    terminalSmoothing_eq_torusFourierHeat hα hτ
  rw [hS]
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [cutoffHeatLog, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]
  have hScalar (b : ℝ) (u : UnitTorusL2) : (torusOperatorFourierBasis 1).repr (b • u) k =
      (b : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
    change (torusOperatorFourierBasis 1).repr ((b : ℂ) • u) k = _
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hScalar, massiveHeat_repr, torusFourierHeat_repr]
  unfold H
  rw [ContinuousLinearMap.smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusFourierHeat_repr, torusFourierHeat_repr]
  let d := squareSum (periodicFrequency 1 k)
  let b := (torusOperatorFourierBasis 1).repr f k
  change ((2 * τ : ℝ) : ℂ) * ((Real.exp (-τ * (m + d)) : ℂ) * b) =
    Complex.exp (-((α * τ * d : ℝ) : ℂ)) *
      (((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ) * (Complex.exp (-((smoothingResidualTime α τ * d : ℝ) : ℂ)) *
        (Complex.exp (-((α * τ * d : ℝ) : ℂ)) * b)))
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  calc
    _ = ((2 : ℝ) : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * ((m + d : ℝ) : ℂ)) * b := by ring
    _ = _ := by
      rw [show -(τ : ℂ) * ((m + d : ℝ) : ℂ) =
        -((α : ℂ) * τ * d) + (-(τ : ℂ) * m) + -((smoothingResidualTime α τ : ℂ) * d) + -((α : ℂ) * τ * d) by
          unfold smoothingResidualTime
          push_cast
          ring, Complex.exp_add, Complex.exp_add, Complex.exp_add]
      ring

set_option maxHeartbeats 850000 in
theorem exists_physicalResidualConnector_bound {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      (∀ x, ‖physicalResidualConnector m α (r ^ 2) x‖ₑ ≤ ENNReal.ofReal (C * r⁻¹ ^ 2)) ∧
      (∫⁻ x, compactTorusHeatWeight 1 r p x * ‖physicalResidualConnector m α (r ^ 2) x‖ₑ) ≤
        ENNReal.ofReal (C * r ^ 2) := by
  obtain ⟨A,hA,hHeat⟩ := periodHeat4Real_uniform
  obtain ⟨B,hB,hWeight⟩ := periodHeat4_weight_moment p
  let C := 10 * A + 2 * B * 2 ^ p
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro m r hm hr hr₁
  let τ := r ^ 2
  let t := smoothingResidualTime α τ
  let a := 2 * τ * Real.exp (-τ * m)
  have hτ : 0 < τ := sq_pos_of_pos hr
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have haMax : a ≤ 2 * τ := by
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hm)
  have hUpper : t ≤ τ := mul_le_of_le_one_left hτ.le (by linarith)
  have hLower : τ / 2 ≤ t := calc
    _ = (1 / 2 : ℝ) * τ := by ring
    _ ≤ (1 - 2 * α) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
  have ht : 0 < t := (half_pos hτ).trans_le hLower
  have hZ (x : UnitTorus) : ‖physicalResidualConnector m α τ x‖ₑ =
      ENNReal.ofReal a * ENNReal.ofReal (compactTorusHeat4 1 t x) := by
    have hNonneg : 0 ≤ compactTorusHeat4 1 t x := periodHeat4Real_nonneg _ _ _
    rw [← ofReal_norm_eq_enorm, physicalResidualConnector, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha]
    change ENNReal.ofReal (a * ‖compactTorusHeat4 1 t x‖) = _
    rw [Real.norm_of_nonneg hNonneg, ENNReal.ofReal_mul ha]
  constructor
  · intro x
    rw [hZ, ← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    have hInv : t⁻¹ ≤ 2 * τ⁻¹ := ((inv_le_inv₀ ht (half_pos hτ)).2 hLower).trans_eq (by
      rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm])
    have hSq : t⁻¹ ^ 2 ≤ (2 * τ⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hInv 2
    have hτ₁ : τ ≤ 1 := by dsimp only [τ]; nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁), hr₁]
    have hOne : 1 ≤ τ⁻¹ ^ 2 := one_le_pow₀ (by simpa only [one_div] using (one_le_div hτ).mpr hτ₁)
    have hK := hHeat zero_lt_one ht (torusRepresentative4 1 x)
    change compactTorusHeat4 1 t x ≤ A * (t⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 4) at hK
    have hKt : compactTorusHeat4 1 t x ≤ A * (5 * τ⁻¹ ^ 2) := by
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ hA)
      norm_num only [inv_one, one_pow]
      nlinarith only [hSq, hOne]
    refine (mul_le_mul haMax hKt (periodHeat4Real_nonneg _ _ _) (by positivity)).trans ?_
    rw [show 2 * τ * (A * (5 * τ⁻¹ ^ 2)) = (10 * A) * r⁻¹ ^ 2 by dsimp only [τ]; field_simp [hr.ne']; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * B * 2 ^ p)) (sq_nonneg _)
  · have hInt : (∫⁻ x, compactTorusHeatWeight 1 r p x * ENNReal.ofReal (compactTorusHeat4 1 t x))
        ≤ ENNReal.ofReal (B * (1 + Real.sqrt t / r) ^ p) := by
      rw [← (torusProjection4_measurePreserving 1).lintegral_comp
        ((compactTorusHeatWeight_measurable 1 r p).mul (compactTorusHeat4_measurable 1 t).ennreal_ofReal)]
      simp only [compactTorusHeatWeight_projection, compactTorusHeat4_projection, periodHeat4Real]
      exact (lintegral_mono fun x ↦ mul_le_mul_left' ENNReal.ofReal_toReal_le _).trans
        (hWeight zero_lt_one hr ht)
    rw [show (∫⁻ x : UnitTorus, compactTorusHeatWeight 1 r p x * ‖physicalResidualConnector m α (r ^ 2) x‖ₑ) =
        ∫⁻ x : UnitTorus, ENNReal.ofReal a * (compactTorusHeatWeight 1 r p x *
          ENNReal.ofReal (compactTorusHeat4 1 t x)) by
      apply lintegral_congr
      intro x
      change compactTorusHeatWeight 1 r p x * ‖physicalResidualConnector m α τ x‖ₑ = _
      rw [hZ, mul_left_comm]]
    rw [lintegral_const_mul _ ((compactTorusHeatWeight_measurable 1 r p).mul
      (compactTorusHeat4_measurable 1 t).ennreal_ofReal)]
    refine (mul_le_mul_left' hInt _).trans ?_
    rw [← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    have hSqrt := (Real.sqrt_le_sqrt hUpper).trans_eq (Real.sqrt_sq hr.le)
    have hP : (1 + Real.sqrt t / r) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity)
      (by have h := (div_le_one hr).mpr hSqrt; linarith) _
    calc
      _ ≤ (2 * τ) * (B * 2 ^ p) := mul_le_mul haMax (mul_le_mul_of_nonneg_left hP hB) (by positivity) (by positivity)
      _ ≤ C * r ^ 2 := by
        rw [show 2 * τ * (B * 2 ^ p) = (2 * B * 2 ^ p) * r ^ 2 by dsimp only [τ]; ring]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 10 * A)) (sq_nonneg _)

theorem exists_physicalResidualConnector_upward {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] (i : I) (k : ℕ) {m r : ℝ},
      0 ≤ m → 0 < r → r ≤ 1 → ∀ F : (Option (Option I) → UnitTorus) → ℂ, Measurable F →
      (∀ a z, F (fun j ↦ a + z j) = F z) →
      aritySpatialScale r k * endpointAnchoredNorm r p (endpointUpwardSource F (physicalResidualConnector m α (r ^ 2))) ≤
        ENNReal.ofReal C * (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p F) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_bound hα hα' p
  refine ⟨C,hC,?_⟩
  intro I _ i k m r hm hr hr₁ F hF hFS
  refine endpointAnchoredNorm_upward_normalized i hr p k F (physicalResidualConnector m α (r ^ 2)) hF
    (measurable_physicalResidualConnector m α (r ^ 2)) hFS _ _ (h hm hr hr₁).1 ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg r), show r ^ 2 * (C * r⁻¹ ^ 2) = C by field_simp [hr.ne']]

theorem exists_physicalResidualConnector_binary {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (i : I) {k a b : ℕ},
      a + b = k + 1 → ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ),
      Measurable F → Measurable G → (∀ a z, F (fun j ↦ a + z j) = F z) → (∀ a z, G (fun j ↦ a + z j) = G z) →
      (∀ x y, Integrable (fun z : UnitTorus × UnitTorus ↦ F (unoptionEndpoints (x,z.1)) *
        physicalResidualConnector m α (r ^ 2) (z.1 - z.2) * G (unoptionEndpoints (y,z.2)))) →
      aritySpatialScale r k * endpointAnchoredNorm r p (endpointBinarySource F G (physicalResidualConnector m α (r ^ 2))) ≤
        (ENNReal.ofReal C * (aritySpatialScale r a * endpointAnchoredNorm r p F)) *
          (aritySpatialScale r b * endpointAnchoredNorm r p G) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_bound hα hα' p
  refine ⟨C,hC,?_⟩
  intro I J _ _ i k a b hab m r hm hr hr₁ F G hF hG hFS hGS hI
  refine endpointAnchoredNorm_binary_normalized i hr p hab F G (physicalResidualConnector m α (r ^ 2)) hF hG
    (measurable_physicalResidualConnector m α (r ^ 2)) hFS hGS hI _ ?_
  refine (mul_le_mul_left' (h hm hr hr₁).2 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show r⁻¹ ^ 2 * (C * r ^ 2) = C by field_simp [hr.ne']]

set_option maxHeartbeats 1550000 in
theorem physicalHeatSmoothedKernel_cutoffHeatLog_contract {m r₀ α : ℝ} (hr : 0 < r₀) (hα : 0 < α)
    (hα' : α < 1 / 2) (s : ℝ) (A B : UnitTorusOperator) (x y : UnitTorus) :
    let τ := cutoffTime r₀ s
    let h := mul_pos hα (cutoffTime_pos hr s)
    physicalHeatSmoothedKernel h (A * cutoffHeatLog m hr s * B) (x,y) =
      ∫ u, ∫ v, physicalHeatSmoothedKernel h A (x,u) * physicalResidualConnector m α τ (u - v) *
        physicalHeatSmoothedKernel h B (v,y) := by
  intro τ h
  let t := smoothingResidualTime α τ
  let ht : 0 < t := smoothingResidualTime_pos hα' (cutoffTime_pos hr s)
  let S : UnitTorusOperator := torusFourierHeat (α * τ) h.le
  let H : UnitTorusOperator := torusFourierHeat t ht.le
  let c : ℂ := ((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ)
  have hFactor : cutoffHeatLog m hr s = S * (c • H) * S := by
    have hF := cutoffHeatLog_factor_residual (m := m) hr hα.le hα' s
    dsimp only at hF
    rw [terminalSmoothing_eq_torusFourierHeat] at hF
    exact hF
  let f := B (physicalHeatVector h y)
  let g := S f
  have hg : ⇑g =ᵐ[(volume : Measure UnitTorus)] fun v ↦ physicalHeatSmoothedKernel h B (v,y) :=
    physicalHeat_apply_eventuallyEq_inner h f
  rw [hFactor]
  change ⟪physicalHeatVector h x, A (S ((c • H) g))⟫_ℂ = _
  rw [← physicalHeatSmoothedKernel_integral_apply h A ((c • H) g) x]
  have hH := torusHeatIntegralOperator_coe t ht g
  rw [torusHeatIntegralOperator_eq_fourier t ht] at hH
  have hc : ⇑((c • H) g) =ᵐ[(volume : Measure UnitTorus)] fun u ↦
      c * ∫ v, torusHeatKernel 1 t (u,v) * g v := by
    rw [ContinuousLinearMap.smul_apply]
    filter_upwards [Lp.coeFn_smul c (H g), hH] with u hu hHu
    change (c • H g) u = _
    rw [hu, Pi.smul_apply, smul_eq_mul, show H g u = _ from hHu]
    rfl
  apply integral_congr_ae
  filter_upwards [hc] with u hu
  change physicalHeatSmoothedKernel h A (x,u) * ((c • H) g) u = _
  rw [hu, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with v hv
  rw [hv]
  change _ = physicalHeatSmoothedKernel h A (x,u) * (c * torusHeatKernel 1 t (u,v)) *
    physicalHeatSmoothedKernel h B (v,y)
  ring

end FixedMass
