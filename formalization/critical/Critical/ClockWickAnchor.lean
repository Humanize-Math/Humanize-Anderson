import Critical.ClockWickClear

/-! The weighted relative covariance controls all translation-invariant tests. -/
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



namespace Pin



open Shield.Alarm.Mass.Force.Mean.PairPath
def pin (z : Fin 3 → UnitTorus) := Segment.site coarseCovarianceOrder z

omit [MeasurableSpace Z] in
theorem spread (x : ℝ) (z : Fin 3 → UnitTorus) (i j : Fin 2 × Bool) :
    radiusTime x + dist (pin z i) (pin z j)^2 ≤
      radiusTime x * uvScaledExteriorWeight (Real.exp x) 8 z := by
  let f : Fin 4 → UnitTorus := Fin.cons 0 z
  let d := uvVertexDiameter f
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  have hs : dist (pin z i) (pin z j) ≤ d :=
    Finset.le_sup' (fun p : Fin 4 × Fin 4 => dist (f p.1) (f p.2))
      (Finset.mem_univ (coarseCovarianceOrder i,coarseCovarianceOrder j))
  have hh : 1 + (d/Real.exp x)^2 ≤ (1+d/Real.exp x)^8 := by
    refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right
      (show 0 ≤ d/Real.exp x by positivity)) (by decide : 2 ≤ 8))
    linarith only [show 0 ≤ d/Real.exp x by positivity]
  refine (add_le_add (le_refl _) (pow_le_pow_left₀ dist_nonneg hs 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Mass.pos _).le)
  exact le_of_eq (by unfold radiusTime;field_simp)

variable (hi : Inputs V D a x) (hs : Stationary μ V x)
include hi hs

theorem clear_profile :
    removeCumulantDiagonal (radiusTime x/16) (Mean.second μ V x) =
      fun z => PairHeat.cleared μ V x (pin z) := by
  let e := coarseCovarianceOrder
  change removeCumulantDiagonal (radiusTime x/16) (curve μ V e x) = _
  funext z
  rw [removeCumulantDiagonal,compactDiagonalProjection4,pinned_mass hi hs e,
    ← pinned_smear e x z]
  have hc : physicalArityFullMass μ (peeling x) V 2 = (PairHeat.charge μ V:ℂ) :=
    coefficient_eq μ hi
  rw [hc]
  rfl

theorem bound {F : Ends (Fin 2) → ℂ} {b C : ℝ}
    (hb : 0 ≤ b) (hf : Continuous F)
    (ht : ∀ u z, F ((u+·) ∘ z) = F z)
    (hu : ∀ z, b * ‖F (pin z)‖ ≤ C * uvScaledExteriorWeight (Real.exp x) 8 z) :
    b*‖∫ z, F z*PairHeat.cleared μ V x z‖ ≤ C*Mean.pairCost μ V x := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let H := PairHeat.cleared μ V x
  let W := uvScaledExteriorWeight (n:=3) (L:=1) (Real.exp x) 8
  have hc : Continuous H := PairHeat.cleared_cont μ (PairHeat.limited hi) x
  have hw : Continuous W := uvScaledExteriorWeight_continuous _ _ _
  have he (u) (z) : H ((u+·) ∘ z) = H z := by
    simpa only [H,comp_def,add_comm u] using PairHeat.cleared_shift hs u z
  have hk : Integrable (fun z => F z*H z) :=
    (hf.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun z => W z * ‖H (pin z)‖) :=
    (hw.mul (hc.comp (Segment.site_cont coarseCovarianceOrder)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : Mean.pairCost μ V x = ∫ z, W z * ‖H (pin z)‖ := by
    unfold Mean.pairCost
    rw [clear_profile hi hs]
    change scaledCumulantNorm 0 (Real.exp x) (fun z => H (pin z)) = _
    rw [scaledCumulantNorm,zpow_zero,one_mul]
  have hh := integral_norm_stationary_endpointKernel_eq_relative _ hk
    (fun u z => by rw [ht,he]) coarseCovarianceOrder
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hb).trans
  change b*(∫ z, ‖F z * H z‖) ≤ _
  rw [hh,hp,← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg hb (norm_nonneg _))
    (hg.const_mul C) (.of_forall fun z => ?_)
  change b*‖F (pin z) * H (pin z)‖ ≤ C*(W z * ‖H (pin z)‖)
  rw [norm_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu z) (norm_nonneg _)

end Pin
end Critical.TwoLoop.Physical.Character
