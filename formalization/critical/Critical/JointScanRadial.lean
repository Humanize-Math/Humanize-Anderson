import Critical.AlarmWeight
import FixedMass.PhysicalInitialWeightedKernel

/-! Recovering the full radial estimate from the capped resolvent
estimate on the anisotropic torus. The removed constant cancels on
the two sides of the transfer inequality. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 360000



variable {a : RealAxis.HeatSymbol} {d : Kinetic} {δ κ w : ℝ}

theorem shift_weight (ψ : C(UnitTorus,ℝ)) (c : ℝ) (u : UnitTorusL2) :
    ‖Decay.weight (ψ - ContinuousMap.const UnitTorus c) u‖ =
      Real.exp (-c)*‖Decay.weight ψ u‖ := by
  have he : unitTorusExponentialWeight (ψ - ContinuousMap.const UnitTorus c) =
      (Real.exp (-c):ℂ) • unitTorusExponentialWeight ψ := by
    ext1 z
    change (Real.exp (ψ z-c):ℂ) = (Real.exp (-c):ℂ) * (Real.exp (ψ z):ℂ)
    rw [sub_eq_add_neg,Real.exp_add,mul_comm,Complex.ofReal_mul]
  unfold Decay.weight
  rw [he,← torusMultiplicationCLM_apply,map_smul,torusMultiplicationCLM_apply,
    ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem uncap (hw : 0 < w) (hk : 0 < κ) {p : Medium a d (w^2) δ} (ht : p.Transfer w κ)
    (x : UnitTorus) (u : UnitTorusL2) :
    ‖Decay.weight (screeningDistanceWeight x w κ) (p.step.R u)‖ ≤
      (2/δ*w^2)*‖Decay.weight (screeningDistanceWeight x w κ) u‖ := by
  let ψ := screeningDistanceWeight x w κ
  let c := ‖ψ‖+1
  let R := c*w/(2*κ/3)
  have hc : (2*κ/3)*(R/w) = c := by unfold R; field_simp; ring
  have he : shell x w κ R = ψ - ContinuousMap.const UnitTorus c := by
    ext1 z
    change cap (ψ z - (2*κ/3)*(R/w)) = ψ z - c
    rw [hc]
    apply cap_id
    unfold c
    linarith only [(le_abs_self (ψ z)).trans (ψ.norm_coe_le_norm z)]
  have hs := ht x R u
  rw [he,shift_weight,shift_weight,mul_left_comm (2/δ*w^2)] at hs
  exact le_of_mul_le_mul_left hs (Real.exp_pos _)


/-- The two local multiplier bounds yield the product of the amplitudes
and exponential decay on the anisotropic screened inverse. -/
theorem quadratic_local {α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * (α * r ^ 2) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Medium a d (r^2) δ),
      p.Transfer r κ → ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      ∀ (x y : UnitTorus) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp ((2*κ/3) * (dist z x / r))) →
      (∀ z, |U.value (ω,z)| ≤ b * Real.exp ((2*κ/3) * (dist z y / r))) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      r ^ 6 * ‖physicalHeatSmoothedKernel ht
        (U.operator ω * p.step.R * U.operator ω) (x,y)‖ ≤
        C * (r ^ 2 * a) * (r ^ 2 * b) * Real.exp (-((2*κ/3) * (dist x y / r))) := by
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα
    (show 0 ≤ 2 * κ by positivity)
  let γ := 2 * κ / 3
  let C := (2 / δ) * D ^ 2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ hr₃ _ _ p hp U ω x y a b ha hb hLocalX hLocalY ht
  let R := p.step.R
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
  have hR : ‖W y (R (U.operator ω (F y)))‖ ≤ (2 / δ * r ^ 2) * (b * (D * r⁻¹ ^ 2)) :=
    (uncap hr hκ hp y _).trans
      (mul_le_mul_of_nonneg_left (hWU y hb hLocalY) (show 0 ≤ 2 / δ * r ^ 2 by positivity))
  have hInner := norm_inner_radial_weight_le hr hr₁ hκ.le x y (U.operator ω (F x)) (R (U.operator ω (F y)))
  change ‖⟪U.operator ω (F x), R (U.operator ω (F y))⟫_ℂ‖ ≤
    Real.exp (-(κ/r)*(2*dist x y/3)) * ‖W x (U.operator ω (F x))‖ * ‖W y (R (U.operator ω (F y)))‖ at hInner
  have hExponent : -(κ/r)*(2*dist x y/3) = -(γ * (dist x y / r)) := by dsimp only [γ]; ring
  rw [hExponent] at hInner
  change r^6 * ‖⟪F x,U.operator ω (R (U.operator ω (F y)))⟫_ℂ‖ ≤ _
  rw [← U.operator_inner_symmetric ω]
  refine (mul_le_mul_of_nonneg_left (hInner.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hWU x ha hLocalX) (Real.exp_nonneg _)) hR (norm_nonneg _) (by positivity)))
    (pow_nonneg hr.le _)).trans_eq ?_
  dsimp only [C,γ]
  field_simp [hr.ne',hδ.ne']
  ring

end Critical.Shield.Alarm.OffBall.Source.Boot


