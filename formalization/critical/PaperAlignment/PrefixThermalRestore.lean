import PaperAlignment.PrefixThermalMeanFlow
import PaperAlignment.PrefixThermalSwitch
import PaperAlignment.PrefixThermalNumbers
import Critical.PairSourceRestore
import FixedMass.PhysicalArityMassHeatInvariant

/-! Restore the full anchored norm using the scalar mass at the original internal heat time. Heat invariance is used only for the integral, with no comparison of absolute kernel integrals in reverse time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthRestoreProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


theorem restore_σ (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (p : ℤ) (F : Relative n), Integrable F →
      scaledCumulantNorm p (Real.exp x) F ≤
      scaledCumulantNorm p (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) F) +
        C*((Real.exp x)^p * ‖∫ z, F z‖) := by
  obtain ⟨B,hB,h⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8
    ζ₀.pos.le
  refine ⟨B^(n+1),by positivity,?_⟩
  intro x p F hF
  let t := σₕ * radiusTime x
  let G (z : Fin n → UnitTorus) := (compactDiagonalProfile4 1 t z : ℂ)
  have he : t ≤ σₕ*(Real.exp x)^2 := by unfold t radiusTime; exact le_of_eq (by ring)
  have h₀ := (h (n := n) (L := 1) (Real.exp_pos x) (short_time x) (short_time x) he he).2
  have hh : scaledCumulantNorm p (Real.exp x) G ≤ (Real.exp x)^p * B^(n+1) := by
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (Real.exp_pos _).le _)
    simpa only [uvWeightedL1,compactMixedDiagonalProfile4_same] using h₀
  have hi : Integrable G := (compactDiagonalProfile4_integrable_mass 1 (short_time x)).1.ofReal
  have h₁ := scaledCumulantNorm_add_le (Real.exp_pos x) p (remove_i_σ hF x)
    (hi.const_mul (∫ z, F z))
  have hz : (fun z => removeCumulantDiagonal t F z + (∫ z, F z)*G z) = F := by
    funext z
    exact sub_add_cancel _ _
  rw [hz,scaledCumulantNorm_const_mul] at h₁
  exact h₁.trans (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hh
    (norm_nonneg _)).trans_eq (by ring)))

theorem restore_first_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D a x → Stationary_σ μ V x →
      fullCost_σ μ V x physicalMeanEndpointOrder ≤ price_σ μ V x + C*baseline_σ μ V x := by
  obtain ⟨C,hC,h⟩ := restore_σ 1
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x hi hs
  let F := tensor_σ (I := Fin 1) μ V x
  let e := physicalMeanEndpointOrder
  have hc : Continuous F := hi.tensor_cont_σ μ
  have hm : (∫ z, first_σ μ V x z) = physicalArityFullMass μ (short_time x) V 1 := by
    have he := wilsonEndpointRelativeMass_eq_global e.symm F hc (station_σ hs)
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      first_σ,physicalRelativeCumulant,Equiv.symm_symm,e,tensor_σ] using he
  have hf : Continuous (first_σ μ V x) := hc.comp (Segment.site_cont e)
  have hh := h x 2 _ (hf.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _))
  rw [hm,show (Real.exp x)^(2:ℤ) = radiusTime x from zpow_natCast _ 2] at hh
  exact hh

theorem restore_second_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D a x → Stationary_σ μ V x →
      fullCost_σ μ V x coarseCovarianceOrder ≤ pairCost_σ μ V x + C*loadAt μ V 2 x := by
  obtain ⟨C,hC,h⟩ := restore_σ 3
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x hi hs
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let F := tensor_σ (I := Fin 2) μ V x
  let e := coarseCovarianceOrder
  have hc : Continuous F := hi.tensor_cont_σ μ
  have hf : Continuous (second_σ μ V x) := hc.comp (Segment.site_cont e)
  have hp : (∫ z, second_σ μ V x z) = physicalArityFullMass μ (short_time x) V 2 := by
    have he := wilsonEndpointRelativeMass_eq_global e.symm F hc (station_σ hs)
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      second_σ,physicalRelativeCumulant,Equiv.symm_symm,e,tensor_σ] using he
  obtain ⟨B,hB⟩ := hi.field.bound
  have he := physicalArityFullMass_two_eq_of_heat μ (short_time x) (peeling x) (abs_nonneg B)
    V hi.measurable (fun z => (hB z).trans (le_abs_self B))
  have hh := h x 0 _ (hf.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _))
  rw [zpow_zero,one_mul,hp,he] at hh
  exact hh.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm _) hC))

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
