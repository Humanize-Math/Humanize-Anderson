import Critical.ShortCubicHierarchy
import Critical.PairSourceRestore
import Critical.PairSourceSpread
import Critical.AlarmEndBottom

/-! Comparison of the polynomial pinned cost with the full exponential
cost on the stationary torus. This applies also to the diagonal defect. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}


variable {n : ℕ} {κ : ℝ} {F : Ends (Fin n) → ℂ}

theorem pinned_cost (e : Order n) (hc : Continuous F)
    (hs : ∀ a z, F ((a + ·) ∘ z) = F z) (x κ : ℝ) :
    cost κ x F = (Real.exp x)^(4-2*(n:ℤ)) *
      ∫ z, weighed κ (Real.exp x) F (Segment.site e z) := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let G (z : Ends (Fin n)) : ℂ := weighed κ (Real.exp x) F z
  have hG : Continuous G := Complex.continuous_ofReal.comp (weighed_cont hc)
  have he (a : UnitTorus) (z : Ends (Fin n)) : G ((a + ·) ∘ z) = G z := by
    simp only [G,weighed,extent,hs,comp_apply,dist_add_left]
  have hp := integral_norm_stationary_endpointKernel_eq_relative G
    (hG.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _))
    he e
  have hz (z : Ends (Fin n)) : ‖G z‖ = weighed κ (Real.exp x) F z := by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
  simp only [hz] at hp
  rw [cost,hp,zpow_sub₀ (Real.exp_pos x).ne',
    show (2*(n:ℤ)) = ((2*n:ℕ):ℤ) by norm_cast,
    zpow_natCast,show (Real.exp x)^(4:ℤ) = (Real.exp x)^(4:ℕ) from zpow_natCast _ 4]
  unfold Segment.site
  ring

theorem raw_exp (e : Order n) (hc : Continuous F)
    (hs : ∀ a z, F ((a + ·) ∘ z) = F z) (x : ℝ) (hk : 0 < κ) :
    rawCost (n := n) x (F ∘ Segment.site e) ≤ polyFee (1024*κ)*cost κ x F := by
  rw [pinned_cost e hc hs,mul_left_comm,← integral_const_mul]
  have hw : Continuous (fun z => weighed κ (Real.exp x) F (Segment.site e z)) :=
    (weighed_cont hc).comp (Segment.site_cont e)
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (Real.exp_pos x).le _)
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg
    (zero_le_one.trans (uvScaledExteriorWeight_one_le (Real.exp_pos x) 8 z)) (norm_nonneg _))
    ((continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun z => ?_)
  simpa only [show 1024*κ/1024 = κ by ring] using
    (spread_fee (x := x) (C := F) (show 0 < 1024*κ by positivity) e z)

theorem cost_raw (e : Order n) (hc : Continuous F)
    (hs : ∀ a z, F ((a + ·) ∘ z) = F z) (x : ℝ) :
    cost 0 x F ≤ rawCost (n := n) x (F ∘ Segment.site e) := by
  rw [pinned_cost e hc hs]
  have hw := (uvScaledExteriorWeight_continuous (Real.exp x) 8 1).mul
    (hc.comp (Segment.site_cont e)).norm
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (Real.exp_pos x).le _)
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _)) (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun z => ?_)
  simp only [weighed,mul_zero,zero_mul,Real.exp_zero]
  exact mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_one_le (Real.exp_pos x) 8 z)
    (norm_nonneg _)

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
