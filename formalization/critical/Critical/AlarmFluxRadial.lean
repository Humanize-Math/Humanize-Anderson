import Critical.AlarmFluxTwo
import Critical.JointScanRadial

/-! Initial marked reading after subtracting the identity.
An exponential weight on the distorted heat vector captures a
single power of the local potential, while the other endpoint
uses only the uniform clipping bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Boot

variable {α δ κ : ℝ}

theorem initial_local (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * (α * r ^ 2) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Medium a d (r^2) δ),
      p.Transfer r κ → ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      p.U = -U.operator ω →
      ∀ (x y : UnitTorus) {a : ℝ}, 0 ≤ a →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp ((2*κ/3) * (dist z x / r))) →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp ((2*κ/3) * (dist z y / r))) →
      (∀ z, |U.value (ω,z)| ≤ (r^2)⁻¹) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      r ^ 4 * ‖physicalHeatSmoothedKernel ht (product p-1) (x,y)‖ ≤
        C * (r ^ 2 * a) * Real.exp (-((2*κ/3) * (dist x y / r))) := by
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα
    (show 0 ≤ 2 * κ by positivity)
  obtain ⟨B,hB,hBase⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ.le
  let γ := 2 * κ / 3
  let C := (2 / δ) * D * (2*B + (2/δ)*D)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ hr₃ _ _ p hp U ω he x y a ha hLocalX hLocalY hbound ht
  let R := p.step.R
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let F (u : UnitTorus) := physicalHeatVector ht u
  have hF (u : UnitTorus) : ‖torusMultiplication (unitTorusExponentialWeight
      (screeningDistanceWeight u r (2*κ))) (F u)‖ ≤ D * r⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat hr hr₁ hr₃ u univ MeasurableSet.univ
  have hW (u : UnitTorus) : ‖W u (F u)‖ ≤ B * r⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hBase hr hr₁ hr₃ u univ MeasurableSet.univ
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
  let V (u : UnitTorus) := R (U.operator ω (F u))
  have hV (u : UnitTorus) {q : ℝ} (hq : 0 ≤ q)
      (hLocal : ∀ z, |U.value (ω,z)| ≤ q * Real.exp (γ * (dist z u / r))) :
      ‖W u (V u)‖ ≤ (2/δ)*D*q :=
    (uncap hr hκ hp u _).trans ((mul_le_mul_of_nonneg_left (hWU u hq hLocal)
      (show 0 ≤ 2/δ*r^2 by positivity)).trans_eq (by field_simp; ring))
  have h₀ : ‖W y (V y)‖ ≤ (2/δ)*D*(r^2)⁻¹ :=
    hV y (by positivity) (fun z => (hbound z).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp (by unfold γ; positivity))))
  have h₁ : ‖W y (F y+V y)‖ ≤ B*r⁻¹^2+(2/δ)*D*(r^2)⁻¹ := by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hW _) h₀)
  have hstate (u : UnitTorus) : p.state (F u) = F u+V u := by
    change F u - R (p.U (F u)) = F u + V u
    rw [he,ContinuousLinearMap.neg_apply,map_neg,sub_neg_eq_add]
  have hpair : physicalHeatSmoothedKernel ht (product p-1) (x,y) =
      ⟪V x,F y+V y⟫_ℂ + ⟪F x,V y⟫_ℂ := by
    change ⟪F x,(product p-1) (F y)⟫_ℂ = _
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,
      product_pair,hstate,hstate,inner_add_left,inner_add_right]
    abel
  have radial (u v : UnitTorusL2) :
      ‖⟪u,v⟫_ℂ‖ ≤ Real.exp (-(γ * (dist x y / r))) * ‖W x u‖ * ‖W y v‖ := by
    rw [show -(γ * (dist x y / r)) = -(κ/r)*(2*dist x y/3) by unfold γ; ring]
    exact norm_inner_radial_weight_le hr hr₁ hκ.le x y u v
  rw [hpair]
  have e₁ := (radial (V x) (F y+V y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hV x ha hLocalX) (Real.exp_nonneg _))
    h₁ (norm_nonneg _) (by positivity))
  have e₂ := (radial (F x) (V y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hW x) (Real.exp_nonneg _))
    (hV y ha hLocalY) (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e₁ e₂))
    (pow_nonneg hr.le _)).trans_eq ?_
  unfold C γ
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

