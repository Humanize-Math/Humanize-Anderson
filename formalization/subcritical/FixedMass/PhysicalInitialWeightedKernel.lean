import FixedMass.PhysicalRoughGapMoments

/-! At the initial scale the small local multiplier enters linearly in
the rough-envelope estimate. One factor of the quadratic term can use the
global clamped bound. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_weighted_screeningMultiplier_le {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (ω : Ω) (p q : C(UnitTorus, ℝ))
    {a : ℝ} (h : ∀ z, Real.exp (p z) * |U.value (ω,z)| ≤ a * Real.exp (q z)) (f : UnitTorusL2) :
    ‖torusMultiplication (unitTorusExponentialWeight p) (U.operator ω f)‖ ≤
      a * ‖torusMultiplication (unitTorusExponentialWeight q) f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight p) (U.operator ω f),
    torusMultiplication_coe (unitTorusExponentialWeight q) f, U.operator_coe ω f] with z hp hq hu
  rw [hp,hq,hu,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change ‖(Real.exp (p z) : ℂ)‖ * (|U.value (ω,z)| * ‖f z‖) ≤
    a * (‖(Real.exp (q z) : ℂ)‖ * ‖f z‖)
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos (p z)),
    abs_of_pos (Real.exp_pos (q z))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h z) (norm_nonneg (f z))

set_option maxHeartbeats 850000 in
theorem exists_smoothedEffective_sub_multiplier_le_of_two_local_bounds {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 2 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z x / r))) →
      (∀ z, |U.value (ω,z)| ≤ b * Real.exp (γ * (dist z y / r))) →
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := effectivePotential K (U.operator ω)
      r ^ 6 * ‖physicalHeatSmoothedKernel ht V (x,y) -
        physicalHeatSmoothedKernel ht (U.operator ω) (x,y)‖ ≤
        C * (r ^ 2 * a) * (r ^ 2 * b) * Real.exp (-(γ * (dist x y / r))) := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα (show 0 ≤ 2 * κ by positivity)
  let γ := 2 * κ / 3
  let C := (2 / δ) * D ^ 2
  refine ⟨C,γ,by dsimp only [C]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hr₂ hr₃ U ω hGap x y a b ha hb hLocalX hLocalY K ht V
  let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator ω)
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let F (u : UnitTorus) := physicalHeatVector ht u
  have hF (u : UnitTorus) : ‖torusMultiplication (unitTorusExponentialWeight
      (screeningDistanceWeight u r (2*κ))) (F u)‖ ≤ D * r⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat hr hr₁ hr₃ u univ MeasurableSet.univ
  have hWU (u : UnitTorus) {q : ℝ} (hq : 0 ≤ q)
      (hLocal : ∀ z, |U.value (ω,z)| ≤ q * Real.exp (γ * (dist z u / r))) :
      ‖W u (U.operator ω (F u))‖ ≤ q * (D * r⁻¹ ^ 2) := by
    refine (norm_weighted_screeningMultiplier_le U ω (T u) (screeningDistanceWeight u r (2*κ)) ?_
      (F u)).trans (mul_le_mul_of_nonneg_left (hF u) hq)
    intro z
    have h₀ : γ * (dist z u / r) ≤ T u z := by
      convert (screeningDistanceWeight_bounds u z hr hr₁ hκ.le).1 using 1
      dsimp only [γ]
      ring
    have h₁ : screeningDistanceWeight u r (2 * κ) z = T u z + T u z := by
      change (2 * κ / r) * _ = (κ / r) * _ + (κ / r) * _
      ring
    rw [h₁, Real.exp_add]
    calc
      _ ≤ Real.exp (T u z) * (q * Real.exp (γ * (dist z u / r))) :=
        mul_le_mul_of_nonneg_left (hLocal z) (Real.exp_nonneg _)
      _ ≤ Real.exp (T u z) * (q * Real.exp (T u z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) hq) (Real.exp_nonneg _)
      _ = _ := by ring
  have hId : V = U.operator ω + U.operator ω * R * U.operator ω :=
    (effective_fields_eq_of_screenedInverse hm (pow_pos hr 2)
      (screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (pow_pos hr 2))
        (U.operator ω) (U.operator_inner_symmetric ω) hGap)).1
  have hR : ‖W y (R (U.operator ω (F y)))‖ ≤ (2 / δ * r ^ 2) * (b * (D * r⁻¹ ^ 2)) :=
    ((hSolve hr hr₁ hr₂ U ω hGap y).2 _).trans
      (mul_le_mul_of_nonneg_left (hWU y hb hLocalY) (show 0 ≤ 2 / δ * r ^ 2 by positivity))
  have hInner := norm_inner_radial_weight_le hr hr₁ hκ.le x y (U.operator ω (F x)) (R (U.operator ω (F y)))
  change ‖⟪U.operator ω (F x), R (U.operator ω (F y))⟫_ℂ‖ ≤
    Real.exp (-(κ/r)*(2*dist x y/3)) * ‖W x (U.operator ω (F x))‖ * ‖W y (R (U.operator ω (F y)))‖ at hInner
  have hExponent : -(κ/r)*(2*dist x y/3) = -(γ * (dist x y / r)) := by dsimp only [γ]; ring
  rw [hExponent] at hInner
  have hDiff : physicalHeatSmoothedKernel ht V (x,y) - physicalHeatSmoothedKernel ht (U.operator ω) (x,y) =
      ⟪U.operator ω (F x), R (U.operator ω (F y))⟫_ℂ := by
    change ⟪F x,V (F y)⟫_ℂ - ⟪F x,U.operator ω (F y)⟫_ℂ = _
    rw [hId]
    change ⟪F x,U.operator ω (F y) + U.operator ω (R (U.operator ω (F y)))⟫_ℂ - _ = _
    rw [inner_add_right, add_sub_cancel_left, ← U.operator_inner_symmetric ω]
  rw [hDiff]
  refine (mul_le_mul_of_nonneg_left (hInner.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hWU x ha hLocalX) (Real.exp_nonneg _)) hR (norm_nonneg _) (by positivity)))
    (pow_nonneg hr.le _)).trans_eq ?_
  dsimp only [C]
  field_simp [hr.ne',hδ.ne']
  ring

set_option maxHeartbeats 1300000 in
theorem exists_physicalRoughKernelSupremum_le_of_local_multiplier {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 2 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) → r ^ 2 * U.bound ≤ 1 →
      ∀ (x : UnitTorus) {a : ℝ}, 0 ≤ a →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z x / r))) →
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      physicalRoughKernelSupremum ht r (effectivePotential K (U.operator ω)) x ≤ C * r ^ 2 * a := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨B,hB,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα (show 0 ≤ 2 * κ by positivity)
  obtain ⟨D,hD,hHeat'⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ.le
  let γ := 2 * κ / 3
  let A := (1 + (16 + 1) / γ) ^ (16 : ℕ)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let C := A * B * D * (1 + 2 / δ) * Real.exp (2 * γ)
  refine ⟨C,γ,by dsimp only [C]; positivity,hγ,?_⟩
  intro Ω _ r hr hr₁ hr₂ hr₃ U ω hGap hBound x a ha hLocal K ht
  let V := effectivePotential K (U.operator ω)
  let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator ω)
  let T (y : UnitTorus) := screeningDistanceWeight y r κ
  let W (y : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T y))
  let F (y : UnitTorus) := physicalHeatVector ht y
  have hW (y : UnitTorus) : ‖W y (F y)‖ ≤ D * r⁻¹ ^ 2 := by
    simpa only [W,T,F,restrictedTorusL2_univ] using hHeat' hr hr₁ hr₃ y univ MeasurableSet.univ
  have hW' (y : UnitTorus) : ‖torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight y r (2*κ)))
      (F y)‖ ≤ B * r⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat hr hr₁ hr₃ y univ MeasurableSet.univ
  have hId : V = U.operator ω + U.operator ω * R * U.operator ω :=
    (effective_fields_eq_of_screenedInverse hm (pow_pos hr 2)
      (screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (pow_pos hr 2))
        (U.operator ω) (U.operator_inner_symmetric ω) hGap)).1
  have hWU (y : UnitTorus) : ‖W y (U.operator ω (F y))‖ ≤ U.bound * ‖W y (F y)‖ :=
    norm_weighted_screeningMultiplier_le U ω (T y) (T y)
      (fun z ↦ by rw [mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right (U.abs_le_bound (ω,z)) (Real.exp_nonneg _)) (F y)
  apply (physicalRoughKernelSupremum_le_iff ht hr V x).mpr
  intro y hy z
  let a' := a * Real.exp (2 * γ)
  let d := dist y z / r
  have ha' : 0 ≤ a' := mul_nonneg ha (Real.exp_nonneg _)
  have hY (v : UnitTorus) : |U.value (ω,v)| ≤ a' * Real.exp (T y v) := by
    refine (hLocal v).trans ?_
    have hDist : γ * (dist v x / r) ≤ 2 * γ + T y v := by
      have h := div_le_div_of_nonneg_right (dist_triangle v y x) hr.le
      rw [add_div] at h
      have hy' : dist y x / r ≤ 2 := (div_le_iff₀ hr).2 (Metric.mem_closedBall.mp hy)
      have hT := (screeningDistanceWeight_bounds y v hr hr₁ hκ.le).1
      have hT' : γ * (dist v y / r) ≤ T y v := by
        convert hT using 1
        dsimp only [γ]
        ring
      nlinarith only [mul_le_mul_of_nonneg_left h hγ.le,mul_le_mul_of_nonneg_left hy' hγ.le,hT']
    rw [show a' * Real.exp (T y v) = a * Real.exp (2 * γ + T y v) by rw [Real.exp_add]; dsimp only [a']; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDist) ha
  have hWy : ‖W y (U.operator ω (F y))‖ ≤ a' * (B * r⁻¹ ^ 2) := by
    refine (norm_weighted_screeningMultiplier_le U ω (T y) (screeningDistanceWeight y r (2*κ)) ?_ (F y)).trans
      (mul_le_mul_of_nonneg_left (hW' y) ha')
    intro v
    have hLinear : screeningDistanceWeight y r (2 * κ) v = T y v + T y v := by
      change (2 * κ / r) * _ = (κ / r) * _ + (κ / r) * _
      ring
    rw [hLinear,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (hY v) (Real.exp_nonneg _)).trans_eq (by ring)
  have hRz : ‖W z (R (U.operator ω (F z)))‖ ≤ (2 / δ) * (D * r⁻¹ ^ 2) := by
    refine ((hSolve hr hr₁ hr₂ U ω hGap z).2 _).trans ?_
    have hWU' := (hWU z).trans (mul_le_mul_of_nonneg_left (hW z) U.bound_nonneg)
    refine (mul_le_mul_of_nonneg_left hWU' (by positivity)).trans ?_
    calc
      _ = ((2 / δ) * (D * r⁻¹ ^ 2)) * (r ^ 2 * U.bound) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hBound
  have hKernel : ‖physicalHeatSmoothedKernel ht V (y,z)‖ ≤
      Real.exp (-(γ * d)) * (a' * (B * r⁻¹ ^ 2)) * ((1 + 2 / δ) * (D * r⁻¹ ^ 2)) := by
    change ‖⟪F y,V (F z)⟫_ℂ‖ ≤ _
    rw [hId]
    change ‖⟪F y,U.operator ω (F z) + U.operator ω (R (U.operator ω (F z)))⟫_ℂ‖ ≤ _
    rw [inner_add_right,← U.operator_inner_symmetric ω,← U.operator_inner_symmetric ω]
    have hE : -(κ/r)*(2*dist y z/3) = -(γ*d) := by dsimp only [γ,d]; ring
    have h₁ := norm_inner_radial_weight_le hr hr₁ hκ.le y z (U.operator ω (F y)) (F z)
    have h₂ := norm_inner_radial_weight_le hr hr₁ hκ.le y z (U.operator ω (F y)) (R (U.operator ω (F z)))
    change _ ≤ Real.exp (-(κ/r)*(2*dist y z/3)) * ‖W y (U.operator ω (F y))‖ * ‖W z (F z)‖ at h₁
    change _ ≤ Real.exp (-(κ/r)*(2*dist y z/3)) * ‖W y (U.operator ω (F y))‖ *
      ‖W z (R (U.operator ω (F z)))‖ at h₂
    rw [hE] at h₁ h₂
    have h₁' : ‖⟪U.operator ω (F y), F z⟫_ℂ‖ ≤
        Real.exp (-(γ*d)) * (a' * (B * r⁻¹ ^ 2)) * (D * r⁻¹ ^ 2) :=
      h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hWy (Real.exp_nonneg _)) (hW z)
        (norm_nonneg _) (by positivity))
    have h₂' : ‖⟪U.operator ω (F y), R (U.operator ω (F z))⟫_ℂ‖ ≤
        Real.exp (-(γ*d)) * (a' * (B * r⁻¹ ^ 2)) * ((2 / δ) * (D * r⁻¹ ^ 2)) :=
      h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hWy (Real.exp_nonneg _)) hRz
        (norm_nonneg _) (by positivity))
    exact ((norm_add_le _ _).trans (add_le_add h₁' h₂')).trans_eq (by ring)
  have hPoly : (1 + d) ^ 16 ≤ A * Real.exp (γ * d) := by
    simpa only [A,Nat.cast_ofNat] using one_add_pow_le_scaled_exp hγ (div_nonneg dist_nonneg hr.le) 16
  unfold physicalRoughKernelEnvelope
  change r ^ 6 * (1 + d) ^ 16 * _ ≤ _
  have hCancel : r ^ 6 * (r⁻¹ ^ 2 * r⁻¹ ^ 2) = r ^ 2 := by
    field_simp [hr.ne']
    ring
  calc
    _ ≤ (r ^ 6 * (A * Real.exp (γ*d))) *
        (Real.exp (-(γ*d)) * (a' * (B * r⁻¹ ^ 2)) * ((1 + 2 / δ) * (D * r⁻¹ ^ 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPoly (pow_nonneg hr.le _)) hKernel (norm_nonneg _) (by positivity)
    _ = (Real.exp (γ*d) * Real.exp (-(γ*d))) * (r ^ 6 * (r⁻¹ ^ 2 * r⁻¹ ^ 2)) *
        (A * B * D * (1 + 2 / δ) * a') := by ring
    _ = _ := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,hCancel]
      dsimp only [C,a']
      ring

end FixedMass
