import PaperAlignment.PrefixThermalMeanFlow
import Critical.MeanChange

/-! Projection, initialization, and insertion inequalities for a single endpoint pair. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthMeanChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthMeanChangeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def projected_σ (x : ℝ) (F : Profile) :=
  scaledCumulantNorm 2 (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) F)

theorem projected_nonneg_σ (x : ℝ) (F : Profile) : 0 ≤ projected_σ x F :=
  mul_nonneg (zpow_nonneg (Real.exp_pos _).le _) (integral_nonneg fun z =>
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le (Real.exp_pos _) 8 z))
      (norm_nonneg _))

theorem move_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, x ≤ y → ∀ F G : Profile, Continuous F →
      (∀ z, F (-z) = F z) → (x = y → G = F) →
      (x < y → G = compactRelativeSmoothing4 1 (σₕ*((Real.exp y)^2-(Real.exp x)^2)) F) →
      projected_σ y G ≤ C * projected_σ x F := by
  obtain ⟨C,hC,h⟩ := projectedCumulant_scaleTransport_of_exact ζ₀.pos 1
  refine ⟨C+1,by positivity,?_⟩
  intro x y he F G hc hv h₀ h₁
  rcases he.lt_or_eq with he | rfl
  · obtain ⟨B,_,hb⟩ := compact_bound hc
    have hu := h (Real.exp_pos x) (Real.exp_lt_exp.mpr he) 2 F G hc.measurable hb hv (h₁ he)
    have htime (t : ℝ) : σₕ * Real.exp t^2 = σₕ * radiusTime t := by unfold radiusTime; ring
    have ha : C*(Real.exp x/Real.exp y)^2*(Real.exp y/Real.exp x)^(2:ℤ) = C := by
      norm_num only [zpow_ofNat]
      field_simp
    rw [htime x,htime y,ha] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (projected_nonneg_σ x F))
  · rw [h₀ rfl]
    exact le_mul_of_one_le_left (projected_nonneg_σ _ _) (le_add_of_nonneg_left hC)

theorem clear_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ F : Profile, Continuous F →
      projected_σ x F ≤ C * rawCost x F := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_removeDiagonal_le (n := 1) (L := 1)
    ζ₀.pos
  refine ⟨C,hC,?_⟩
  intro x F hF
  have hh := h (Real.exp_pos x) 2 F
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rwa [show σₕ * Real.exp x^2 = σₕ * radiusTime x by unfold radiusTime; ring] at hh

theorem first_cont_σ (μ : Measure Z) [IsProbabilityMeasure μ] (x : ℝ)
    (h : Limited (fun _ : Fin 1 => V)) : Continuous (first_σ μ V x) :=
  wilsonEndpointRelativeProfile_continuous physicalMeanEndpointOrder.symm
    (h.cont μ (short_time x))

theorem first_int_σ (μ : Measure Z) [IsProbabilityMeasure μ] (x : ℝ)
    (h : Limited (fun _ : Fin 1 => V)) : Integrable (first_σ μ V x) :=
  (first_cont_σ μ x h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

structure Valid_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) : Prop where
  measured : Limited (fun _ : Fin 1 => V)
  even_σ : ∀ z, first_σ μ V x (-z) = first_σ μ V x z
  shift : Stationary_σ μ V x

theorem initial_transport_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {x y : ℝ}, x ≤ y → Valid_σ μ V x →
      price_σ μ V y ≤ C * price_σ μ V x := by
  obtain ⟨C,hC,h⟩ := move_σ
  refine ⟨C,hC,?_⟩
  intro Z _ μ _ V x y hxy hV
  exact h hxy _ _ (first_cont_σ μ _ hV.measured) hV.even_σ (by rintro rfl; rfl)
    (fun hs => resmooth_σ hs hV.shift hV.measured)

theorem jump_transport_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {U V : Z → UnitTorusOperator} {x y : ℝ}, x ≤ y → Valid_σ μ U x → Valid_σ μ V x →
      price_σ μ V y ≤ price_σ μ U y + C * rawCost x (fun z => first_σ μ V x z - first_σ μ U x z) := by
  obtain ⟨C,hC,h⟩ := move_σ
  obtain ⟨A,hA,hp⟩ := clear_σ
  refine ⟨C*A,mul_nonneg hC hA,?_⟩
  intro Z _ μ _ U V x y hxy hu hv
  let F (t : ℝ) : Profile := fun z => first_σ μ V t z - first_σ μ U t z
  have hc : Continuous (F x) := (first_cont_σ μ x hv.measured).sub (first_cont_σ μ x hu.measured)
  have he (z) : F x (-z) = F x z := by simp only [F,hv.even_σ,hu.even_σ]
  have hs (hxy : x < y) :
      F y = compactRelativeSmoothing4 1 (σₕ*((Real.exp y)^2-(Real.exp x)^2)) (F x) := by
    have hd : 0 < σₕ*((Real.exp y)^2-(Real.exp x)^2) := mul_pos ζ₀.pos
      (sub_pos.mpr (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hxy) (Real.exp_pos _).le (by norm_num)))
    have hh := compactRelativeSmoothing4_sub_const_mul hd (first_int_σ μ x hv.measured)
      (first_int_σ μ x hu.measured) 1
    simp only [one_mul,← resmooth_σ hxy hu.shift hu.measured,← resmooth_σ hxy hv.shift hv.measured] at hh
    exact hh.symm
  have hh := h hxy _ _ hc he (by rintro rfl; rfl) hs
  have hj := scaledCumulantNorm_projected_le_add_jump (Real.exp_pos y) (short_time y) 2
    (first_int_σ μ y hu.measured) (first_int_σ μ y hv.measured)
  exact hj.trans (add_le_add le_rfl (hh.trans
    ((mul_le_mul_of_nonneg_left (hp _ _ hc) hC).trans_eq (mul_assoc _ _ _).symm)))

end Mean
end Critical.Shield.Alarm.Mass.Force
