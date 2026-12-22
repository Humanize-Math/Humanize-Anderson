import Critical.PairSourceNumbers
import Critical.PairSourceChange
import Critical.MeanBaseline

/-! Restore the discarded constant coefficient. For the mean this
uses the cap, and for the covariance it uses the unweighted mass bound. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceRestoreProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 520000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


theorem restore (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (p : ℤ) (F : Relative n), Integrable F →
      scaledCumulantNorm p (Real.exp x) F ≤
      scaledCumulantNorm p (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) F) +
        C*((Real.exp x)^p * ‖∫ z, F z‖) := by
  obtain ⟨B,hB,h⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8
    (by norm_num : 0 ≤ (1/16:ℝ))
  refine ⟨B^(n+1),by positivity,?_⟩
  intro x p F hF
  let t := radiusTime x/16
  let G (z : Fin n → UnitTorus) := (compactDiagonalProfile4 1 t z : ℂ)
  have he : t ≤ 1/16*(Real.exp x)^2 := by unfold t radiusTime; exact le_of_eq (by ring)
  have h₀ := (h (n := n) (L := 1) (Real.exp_pos x) (peeling x) (peeling x) he he).2
  have hh : scaledCumulantNorm p (Real.exp x) G ≤ (Real.exp x)^p * B^(n+1) := by
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (Real.exp_pos _).le _)
    simpa only [uvWeightedL1,compactMixedDiagonalProfile4_same] using h₀
  have hi : Integrable G := (compactDiagonalProfile4_integrable_mass 1 (peeling x)).1.ofReal
  have h₁ := scaledCumulantNorm_add_le (Real.exp_pos x) p (remove_i hF x)
    (hi.const_mul (∫ z, F z))
  have hz : (fun z => removeCumulantDiagonal t F z + (∫ z, F z)*G z) = F := by
    funext z
    exact sub_add_cancel _ _
  rw [hz,scaledCumulantNorm_const_mul] at h₁
  exact h₁.trans (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hh
    (norm_nonneg _)).trans_eq (by ring)))

theorem restore_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D a x → Stationary μ V x →
      fullCost μ V x physicalMeanEndpointOrder ≤ price μ V x + C*baseline μ V x := by
  obtain ⟨C,hC,h⟩ := restore 1
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x hi hs
  let F := tensor (I := Fin 1) μ V x
  let e := physicalMeanEndpointOrder
  have hc : Continuous F := hi.tensor_cont μ
  have hm : (∫ z, first μ V x z) = physicalArityFullMass μ (peeling x) V 1 := by
    have he := wilsonEndpointRelativeMass_eq_global e.symm F hc (station hs)
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      first,physicalRelativeCumulant,Equiv.symm_symm,e,tensor] using he
  have hf : Continuous (first μ V x) := hc.comp (Segment.site_cont e)
  have hh := h x 2 _ (hf.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _))
  rw [hm,show (Real.exp x)^(2:ℤ) = radiusTime x from zpow_natCast _ 2] at hh
  exact hh

theorem restore_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D a x → Stationary μ V x →
      fullCost μ V x coarseCovarianceOrder ≤ pairCost μ V x + C*loadAt μ V 2 x := by
  obtain ⟨C,hC,h⟩ := restore 3
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x hi hs
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let F := tensor (I := Fin 2) μ V x
  let e := coarseCovarianceOrder
  have hc : Continuous F := hi.tensor_cont μ
  have hf : Continuous (second μ V x) := hc.comp (Segment.site_cont e)
  have hp : loadAt μ V 2 x = ∫ z, ‖second μ V x z‖ :=
    integral_norm_stationary_endpointKernel_eq_relative F
      (hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _))
      (station hs) e
  have hh := h x 0 _ (hf.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _))
  rw [zpow_zero,one_mul] at hh
  rw [hp]
  exact hh.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm _) hC))

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
