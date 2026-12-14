import FixedMass.PhysicalEffectiveDomainPairing
import FixedMass.PhysicalHeatDomainWeighted
import FixedMass.ScreeningWeightCube
import FixedMass.ScreeningCorrectionWeighted

/-! Off-diagonal decay of the actual heat-smoothed effective kernel.
The proof uses the screened gap and the free heat-probe estimates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000

private theorem exponentialWeight_inverse_left (p : C(UnitTorus, ℝ)) (f : UnitTorusL2) :
    torusMultiplication (unitTorusExponentialWeight (-p))
      (torusMultiplication (unitTorusExponentialWeight p) f) = f := by
  change ((torusMultiplication (unitTorusExponentialWeight (-p))) *
    torusMultiplication (unitTorusExponentialWeight p)) f = f
  have h : unitTorusExponentialWeight (-p) * unitTorusExponentialWeight p = 1 := by
    ext z
    change (↑(Real.exp (-p z)) : ℂ) * ↑(Real.exp (p z)) = 1
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  rw [torusMultiplication_mul_eq,h]
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) f] with x hx
  simpa only [ContinuousMap.one_apply,one_mul] using hx

theorem norm_inner_radial_weight_le {r κ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ)
    (x y : UnitTorus) (f g : UnitTorusL2) :
    let p := screeningDistanceWeight x r κ
    let q := screeningDistanceWeight y r κ
    let F := torusMultiplication (unitTorusExponentialWeight p)
    let G := torusMultiplication (unitTorusExponentialWeight q)
    ‖⟪f,g⟫_ℂ‖ ≤ Real.exp (-(κ/r)*(2*dist x y/3)) * ‖F f‖ * ‖G g‖ := by
  intro p q F G
  let F' := torusMultiplication (unitTorusExponentialWeight (-p))
  let a := (κ/r)*(2*dist x y/3)
  have hSep (z : UnitTorus) : a ≤ p z + q z := by
    have h := dist_triangle x z y
    rw [dist_comm x z] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (κ/r)*(2/3) by positivity)
    have h₁ : a ≤ (κ/r)*(2*dist z x/3) + (κ/r)*(2*dist z y/3) := by
      convert h' using 1 <;> (dsimp only [a]; ring)
    exact h₁.trans (add_le_add (screeningDistanceWeight_bounds x z hr hr₁ hκ).1
      (screeningDistanceWeight_bounds y z hr hr₁ hκ).1)
  have hBound : ‖F' g‖ ≤ Real.exp (-a) * ‖G g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (-p)) g,
      torusMultiplication_coe (unitTorusExponentialWeight q) g] with z h₁ h₂
    rw [h₁,h₂,norm_mul,norm_mul]
    change ‖(Real.exp (-p z) : ℂ)‖ * ‖g z‖ ≤ Real.exp (-a) * (‖(Real.exp (q z) : ℂ)‖ * ‖g z‖)
    rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hSep z])) (norm_nonneg _)
  have hEq : ⟪f,g⟫_ℂ = ⟪F f,F' g⟫_ℂ := by
    change _ = ⟪F f,torusMultiplication (unitTorusExponentialWeight (-p)) g⟫_ℂ
    rw [torusMultiplication_symmetric (unitTorusExponentialWeight (-p))
      (fun z ↦ Complex.conj_ofReal _) (F f) g, exponentialWeight_inverse_left]
  rw [hEq,show -(κ/r)*(2*dist x y/3) = -a by dsimp only [a]; ring]
  exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))).trans_eq
    (by ring)

theorem exists_physicalHeatSmoothedKernel_exponential_decay {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus),
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      ‖physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)‖ ≤
        C * r⁻¹ ^ 6 * Real.exp (-γ * (dist x y / r)) := by
  obtain ⟨β,C,hβ,hC,hCorrection⟩ := exists_norm_freeCorrection_exponential_weight_le hm
  obtain ⟨κ,hκ,hWeight⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ hβ
  obtain ⟨D,hD,hProbe⟩ := exists_regularizedHeatDifference_estimates hm hα hκ.le hC
  obtain ⟨J,hJ,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ.le
  let γ := κ/6
  let C₀ := 4/δ*D^2 + 2*J*D
  refine ⟨C₀,γ,by dsimp only [C₀]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hπr hTime U ω hGap x y K ht
  have hτ : 0 < r^2 := pow_pos hr 2
  let a := γ * (dist x y / r)
  have ha : 0 ≤ a := by dsimp only [a,γ]; positivity
  let H (w : UnitTorus) := physicalHeatDomain ht w
  let G (w : UnitTorus) := regularizedFree m (r ^ 2) hm hτ (H w)
  let F (w : UnitTorus) := regularizedHeatDifference m (r ^ 2) hm hτ ht
    (mul_pos ht (Real.exp_pos (-a))) w
  let W (w : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight w r κ))
  let S := screenedInverse m (r^2) hm hτ (U.operator ω)
  have hGain (w : UnitTorus) := hWeight hr hr₁ hπr U ω hGap w
  have hC₀ (w : UnitTorus) (u : UnitTorusL2) :
      ‖W w (freeCorrection m (r^2) hm hτ u)‖ ≤ (C/r^2)*‖W w u‖ :=
    hCorrection hr hr₁ hπr _ (fun z v ↦ (le_abs_self _).trans ((hGain w).1 z v)) u
  have hFG (w : UnitTorus) : ‖W w (F w)‖ ≤ D * r⁻¹ ^ 4 * Real.exp a ∧
      ‖G w - F w‖ ≤ D * r⁻¹ ^ 4 * Real.exp (-a) ∧
      ‖G w‖ ≤ D * r⁻¹ ^ 4 ∧ ‖F w‖ ≤ D * r⁻¹ ^ 4 :=
    hProbe hr hr₁ hTime hC₀ w a ha
  have hH (w : UnitTorus) : ‖W w (H w : UnitTorusL2)‖ ≤ J*r⁻¹^2 := by
    have h₀ : 2 * (α*r^2) ≤ 1 := by linarith only [hTime, ht]
    simpa only [restrictedTorusL2_univ,H,physicalHeatDomain] using
      hHeat hr hr₁ h₀ w univ MeasurableSet.univ
  have hH₀ (w : UnitTorus) : ‖(H w : UnitTorusL2)‖ ≤ J*r⁻¹^2 :=
    (norm_le_radially_weighted hr hr₁ hκ.le w _).trans (hH w)
  have hGeom (f g : UnitTorusL2) :
      ‖⟪f,g⟫_ℂ‖ ≤ Real.exp (-(4*a)) * ‖W x f‖ * ‖W y g‖ := by
    have h := norm_inner_radial_weight_le hr hr₁ hκ.le x y f g
    dsimp only at h
    rw [show -(κ/r)*(2*dist x y/3) = -(4*a) by dsimp only [a,γ]; ring] at h
    exact h
  have hExp₂ : Real.exp (-(2*a)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith only [ha])
  have hExp₃ : Real.exp (-(3*a)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith only [ha])
  have hNear : ‖⟪F x,S (F y)⟫_ℂ‖ ≤ (2/δ*D^2) * r⁻¹^6 * Real.exp (-a) := by
    refine (hGeom _ _).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (hFG x).1 (Real.exp_pos _).le)
      (((hGain y).2 (F y)).trans (mul_le_mul_of_nonneg_left (hFG y).1 (by positivity)))
        (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = (2/δ*D^2)*r⁻¹^6 * Real.exp (-(2*a)) := by
        rw [show -(2*a) = -(4*a)+a+a by ring,Real.exp_add,Real.exp_add]
        field_simp [hr.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp₂ (by positivity)
  have hc : 0 < δ/r^2 := div_pos hδ hτ
  have hNormS : ‖S‖ ≤ r^2/δ := by
    simpa only [inv_div] using (screenedInverse_of_positive_gap hm hτ hc (U.operator ω)
      (U.operator_inner_symmetric ω) hGap).2
  have hErr₁ : ‖⟪G x - F x,S (G y)⟫_ℂ‖ ≤ (1/δ*D^2) * r⁻¹^6 * Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le S _ _ hNormS (hFG x).2.1 (hFG y).2.2.1).trans_eq
      (by field_simp [hr.ne'] <;> ring)
  have hErr₂ : ‖⟪F x,S (G y - F y)⟫_ℂ‖ ≤ (1/δ*D^2) * r⁻¹^6 * Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le S _ _ hNormS (hFG x).2.2.2 (hFG y).2.1).trans_eq
      (by field_simp [hr.ne'] <;> ring)
  have hFirst : ‖⟪G x,S (G y)⟫_ℂ‖ ≤ (4/δ*D^2) * r⁻¹^6 * Real.exp (-a) := by
    rw [show ⟪G x,S (G y)⟫_ℂ =
      (⟪F x,S (F y)⟫_ℂ + ⟪G x - F x,S (G y)⟫_ℂ) + ⟪F x,S (G y - F y)⟫_ℂ by
      rw [inner_sub_left,map_sub,inner_sub_right]; abel]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hNear hErr₁)) hErr₂)).trans_eq (by ring)
  have hFree : ‖⟪(H x : UnitTorusL2),F y⟫_ℂ‖ ≤ J*D*r⁻¹^6 * Real.exp (-a) := by
    refine (hGeom _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hH x) (Real.exp_pos _).le)
      (hFG y).1 (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = J*D*r⁻¹^6 * Real.exp (-(3*a)) := by
        rw [show -(3*a) = -(4*a)+a by ring,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp₃ (by positivity)
  have hFreeErr : ‖⟪(H x : UnitTorusL2),G y - F y⟫_ℂ‖ ≤ J*D*r⁻¹^6 * Real.exp (-a) :=
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hH₀ x) (hFG y).2.1
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hSecond : ‖⟪(H x : UnitTorusL2),G y⟫_ℂ‖ ≤ 2*J*D*r⁻¹^6 * Real.exp (-a) := by
    rw [← sub_add_cancel (G y) (F y),inner_add_right]
    exact ((norm_add_le _ _).trans (add_le_add hFreeErr hFree)).trans_eq (by ring)
  have hInv := screenedFactor_isUnit_of_positive_gap hm hτ hc (U.operator ω)
    (U.operator_inner_symmetric ω) hGap
  change ‖⟪(H x : UnitTorusL2),effectivePotential K (U.operator ω) (H y : UnitTorusL2)⟫_ℂ‖ ≤ _
  rw [effectivePotential_inner_eq_regularizedFree_pair hm hτ hInv (H x) (H y)]
  rw [neg_mul]
  change ‖⟪G x,S (G y)⟫_ℂ - ⟪(H x : UnitTorusL2),G y⟫_ℂ‖ ≤ C₀*r⁻¹^6*Real.exp (-a)
  exact ((norm_sub_le _ _).trans (add_le_add hFirst hSecond)).trans_eq (by dsimp only [C₀]; ring)

theorem exists_physicalHeatSmoothedMarkedKernel_exponential_decay {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus),
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      ‖physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (x,y)‖ ≤
        C * r⁻¹ ^ 4 * Real.exp (-γ * (dist x y / r)) := by
  obtain ⟨β,C,hβ,hC,hCorrection⟩ := exists_norm_freeCorrection_exponential_weight_le hm
  obtain ⟨κ,hκ,hWeight⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ hβ
  obtain ⟨D,hD,hProbe⟩ := exists_regularizedHeatDifference_estimates hm hα hκ.le hC
  let γ := κ/6
  let C₀ := 6*D^2/δ^2
  refine ⟨C₀,γ,by dsimp only [C₀]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hπr hTime U ω hGap x y K ht
  have hτ : 0 < r^2 := pow_pos hr 2
  let a := γ * (dist x y / r)
  have ha : 0 ≤ a := by dsimp only [a,γ]; positivity
  let H (w : UnitTorus) := physicalHeatDomain ht w
  let G (w : UnitTorus) := regularizedFree m (r ^ 2) hm hτ (H w)
  let F (w : UnitTorus) := regularizedHeatDifference m (r ^ 2) hm hτ ht
    (mul_pos ht (Real.exp_pos (-a))) w
  let W (w : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight w r κ))
  let S := screenedInverse m (r^2) hm hτ (U.operator ω)
  have hGain (w : UnitTorus) := hWeight hr hr₁ hπr U ω hGap w
  have hC₀ (w : UnitTorus) (u : UnitTorusL2) :
      ‖W w (freeCorrection m (r^2) hm hτ u)‖ ≤ (C/r^2)*‖W w u‖ :=
    hCorrection hr hr₁ hπr _ (fun z v ↦ (le_abs_self _).trans ((hGain w).1 z v)) u
  have hFG (w : UnitTorus) : ‖W w (F w)‖ ≤ D * r⁻¹ ^ 4 * Real.exp a ∧
      ‖G w - F w‖ ≤ D * r⁻¹ ^ 4 * Real.exp (-a) ∧
      ‖G w‖ ≤ D * r⁻¹ ^ 4 ∧ ‖F w‖ ≤ D * r⁻¹ ^ 4 :=
    hProbe hr hr₁ hTime hC₀ w a ha
  have hGeom (f g : UnitTorusL2) :
      ‖⟪f,g⟫_ℂ‖ ≤ Real.exp (-(4*a)) * ‖W x f‖ * ‖W y g‖ := by
    have h := norm_inner_radial_weight_le hr hr₁ hκ.le x y f g
    dsimp only at h
    rw [show -(κ/r)*(2*dist x y/3) = -(4*a) by dsimp only [a,γ]; ring] at h
    exact h
  have hSF (w : UnitTorus) : ‖W w (S (F w))‖ ≤ (2/δ)*D*r⁻¹^2*Real.exp a :=
    (((hGain w).2 (F w)).trans (mul_le_mul_of_nonneg_left (hFG w).1 (by positivity))).trans_eq
      (by field_simp [hr.ne']; ring)
  have hNear : ‖⟪S (F x),S (F y)⟫_ℂ‖ ≤ (4*D^2/δ^2)*r⁻¹^4*Real.exp (-a) := by
    refine (hGeom _ _).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (hSF x) (Real.exp_pos _).le) (hSF y)
      (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = (4*D^2/δ^2)*r⁻¹^4*Real.exp (-(2*a)) := by
        rw [show -(2*a) = -(4*a)+a+a by ring,Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha])) (by positivity)
  have hc : 0 < δ/r^2 := div_pos hδ hτ
  have hNormS : ‖S‖ ≤ r^2/δ := by
    simpa only [inv_div] using (screenedInverse_of_positive_gap hm hτ hc (U.operator ω)
      (U.operator_inner_symmetric ω) hGap).2
  have hSB (u : UnitTorusL2) {k : ℝ} (hk : ‖u‖ ≤ k) : ‖S u‖ ≤ (r^2/δ)*k :=
    (S.le_opNorm u).trans (mul_le_mul hNormS hk (norm_nonneg _) (by positivity))
  have hErr₁ : ‖⟪S (G x - F x),S (G y)⟫_ℂ‖ ≤ (D^2/δ^2)*r⁻¹^4*Real.exp (-a) :=
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hSB _ (hFG x).2.1) (hSB _ (hFG y).2.2.1)
      (norm_nonneg _) (by positivity))).trans_eq (by field_simp [hr.ne']; ring)
  have hErr₂ : ‖⟪S (F x),S (G y - F y)⟫_ℂ‖ ≤ (D^2/δ^2)*r⁻¹^4*Real.exp (-a) :=
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hSB _ (hFG x).2.2.2) (hSB _ (hFG y).2.1)
      (norm_nonneg _) (by positivity))).trans_eq (by field_simp [hr.ne']; ring)
  have hInv := screenedFactor_isUnit_of_positive_gap hm hτ hc (U.operator ω)
    (U.operator_inner_symmetric ω) hGap
  change ‖⟪(H x : UnitTorusL2),effectiveMarked K (U.operator ω) (H y : UnitTorusL2)⟫_ℂ‖ ≤ _
  rw [effectiveMarked_inner_eq_regularizedFree_pair hm hτ hInv (U.operator_inner_symmetric ω) (H x) (H y),
    neg_mul]
  change ‖⟪S (G x),S (G y)⟫_ℂ‖ ≤ C₀*r⁻¹^4*Real.exp (-a)
  rw [show ⟪S (G x),S (G y)⟫_ℂ =
      (⟪S (F x),S (F y)⟫_ℂ + ⟪S (G x - F x),S (G y)⟫_ℂ) + ⟪S (F x),S (G y - F y)⟫_ℂ by
    simp only [map_sub,inner_sub_left,inner_sub_right]; abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hNear hErr₁)) hErr₂)).trans_eq (by dsimp only [C₀]; ring)

end FixedMass
