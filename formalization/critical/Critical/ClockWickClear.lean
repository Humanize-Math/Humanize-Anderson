import Critical.ClockWickPin

/-! Fourier differences are unchanged by subtracting the stationary diagonal. -/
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


variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h

theorem clear_int (μ : Measure Z) [IsProbabilityMeasure μ] (m k : Grid 4) :
    Integrable (fun z => test x (twin m k) z * PairHeat.cleared μ V x z) volume := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  exact ((test_cont _ _).mul (PairHeat.cleared_cont μ (PairHeat.limited h) x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hs

theorem response (m k : Grid 4) :
    (∫ z, test x (twin m k) z * PairHeat.cleared μ V x z) =
      (covariance μ V m k : ℂ) - (PairHeat.charge μ V:ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hi := ((test_cont x (twin m k)).mul (smear_cont x)).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  have he (z) : test x (twin m k) z * PairHeat.cleared μ V x z =
      test x (twin m k) z * tensor μ V x z -
      (PairHeat.charge μ V:ℂ)*(test x (twin m k) z * smear x z) := by
    rw [PairHeat.cleared,residualPair]
    ring
  simp_rw [he]
  rw [integral_sub (test_int h μ (twin m k)) (hi.const_mul _),integral_const_mul,
    smear_test,mul_one,pair_mass h hs]

theorem axis (m k : Grid 4) :
    (∫ z, secondTest x k m z * PairHeat.cleared μ V x z) = (secondDiff μ V k m : ℂ) := by
  let Y := PairHeat.cleared μ V x
  have he (z : Ends (Fin 2)) :
      secondTest x k m z * Y z =
      test x (twin 0 k) z * Y z -
      (test x (twin m k) z * Y z + test x (twin (-m) k) z * Y z)/2 := by
    simp only [secondTest,Projection.test,twin_read]
    ring
  unfold Y at he
  simp_rw [he]
  rw [split_integral (clear_int h μ 0 k) (clear_int h μ m k) (clear_int h μ (-m) k),
    response h hs,response h hs,response h hs]
  simp only [secondDiff,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

theorem origin (k : Grid 4) (he : covariance μ V 0 (-k) = covariance μ V 0 k) :
    (∫ z, zeroTest x k z * PairHeat.cleared μ V x z) = (firstDiff μ V k : ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let Y := PairHeat.cleared μ V x
  have hu (z : Ends (Fin 2)) :
      zeroTest x k z * Y z = Y z -
      (test x (twin 0 k) z * Y z + test x (twin 0 (-k)) z * Y z)/2 := by
    simp only [zeroTest,Projection.test,twin_read,Projection.read_zero]
    ring
  unfold Y at hu
  simp_rw [hu]
  have hi := (PairHeat.cleared_cont μ (PairHeat.limited h) x).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  rw [split_integral hi (clear_int h μ 0 k) (clear_int h μ 0 (-k)),
    response h hs,response h hs,PairHeat.cleared_zero μ h,he]
  rw [firstDiff,Complex.ofReal_sub]
  ring

end Pin
end Critical.TwoLoop.Physical.Character
