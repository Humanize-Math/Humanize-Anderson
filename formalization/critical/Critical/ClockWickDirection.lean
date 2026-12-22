import Critical.ClockWickRemove
import Critical.MeanClosed
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.PhysicalMarkedMeanShape

/-! Estimate kinetic differences by the unit-radius projected velocity. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



theorem price_test (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V 0)
    (k : Grid 4) {C : ℝ} (hc : 0 ≤ C) (ht : ∀ p : Pair, ‖read 0 (k,k) p‖ ≤ C) :
    ‖average μ V (k,k) - ∫ z, Mean.first μ V 0 z‖ ≤ C * Mean.price μ V 0 := by
  let W := uvScaledExteriorWeight (n:=1) (L:=1) (Real.exp 0) 8
  let G := removeCumulantDiagonal (radiusTime 0/16) (Mean.first μ V 0)
  have hg : Continuous G := wilsonRelativeZeroMass_continuous (peeling 0) (first_cont μ 0 hl)
  have hw : Continuous W := uvScaledExteriorWeight_continuous _ _ _
  have hi : Integrable (fun z => W z * ‖G z‖) :=
    (hw.mul hg.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Mean.price μ V 0 = ∫ z, W z * ‖G z‖ := by
    change scaledCumulantNorm 2 (Real.exp 0) G = _
    simp only [scaledCumulantNorm,W,Real.exp_zero,one_zpow,one_mul]
  rw [tested_remove hl hs k,hp,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hi.const_mul C) (.of_forall fun z => ?_)
  change ‖read 0 (k,k) (0,z 0) * G z‖ ≤ C * (W z * ‖G z‖)
  rw [norm_mul]
  exact mul_le_mul (ht _) (le_mul_of_one_le_left (norm_nonneg _)
    (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)) (norm_nonneg _) hc

omit [IsProbabilityMeasure μ] in
theorem mode_real (hv : Mean.Symmetric V) (k : Grid 4) :
    (average μ V (k,k)).re = Projection.mode μ V k := by
  have he (z : Z) : sample V (k,k) z = (obs k (V z) : ℂ) := by
    let u := torusOperatorMode 1 k
    have hu : conj ⟪u,V z u⟫_ℂ = ⟪u,V z u⟫_ℂ := (inner_conj_symm _ _).trans (hv z _ _)
    have hi := congrArg Complex.im hu
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      change (⟪u,V z u⟫_ℂ).im = 0
      linarith only [hi]
  rw [average,Projection.mode,funext he,integral_complex_ofReal,Complex.ofReal_re]

open Return.Difference

theorem direction_test :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator}, Limited (fun _ : Fin 1 => V) → Stationary μ V 0 →
        Mean.Symmetric V → ∀ i j, |Projection.mode μ V 0 - Projection.mode μ V (direction i j)| ≤
            C * Mean.price μ V 0 := by
  obtain ⟨B,hB,hb⟩ := compact_bound (read_cont 0 (0,0))
  choose A hA ha using fun i j => compact_bound
    (read_cont 0 (direction i j,direction i j))
  refine ⟨B + ∑ i, ∑ j, A i j, add_nonneg hB
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j),?_⟩
  intro Z _ μ _ V hl hs hv i j
  have ht := price_test hl hs _ hB hb
  have hu := price_test hl hs _ (hA i j) (ha i j)
  rw [norm_sub_rev] at hu
  have ha' : A i j ≤ ∑ i, ∑ j, A i j :=
    (Finset.single_le_sum (f:=A i) (fun n _ => hA i n) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, A i j)
        (fun n _ => Finset.sum_nonneg fun _ _ => hA n _) (Finset.mem_univ i))
  rw [← mode_real hv,← mode_real hv,← Complex.sub_re,add_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ht (hu.trans (mul_le_mul_of_nonneg_right ha' (Mean.price_nonneg _ _ _)))))

end Critical.TwoLoop.Physical.Character
