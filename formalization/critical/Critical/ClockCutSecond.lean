import Critical.ClockCutArity

/-! The covariance on an arbitrary conserved pair has the same diagonal mass. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath
open Pin (row row_heat row_conj_heat pin clear_profile)

def both (x : ℝ) (p u : Frequencies) (i : Fin 2 × Bool) (z : UnitTorus) :=
  if i.2 then Pin.row x (![p,u] i.1).2 z else conj (Pin.row x (![p,u] i.1).1 z)

theorem product (x : ℝ) (p u : Frequencies) (z : Ends (Fin 2)) :
    test x ![p,u] z = ∏ i, both x p u i (z i) := by
  rw [test,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp only [both,Pin.row,read,Bool.false_eq_true,if_false,if_true,map_mul,map_inv₀,mul_inv]
  ring

theorem smear_test (x : ℝ) (p u : Frequencies) (h : p.1 + u.1 = p.2 + u.2) :
    (∫ z, test x ![p,u] z * smear x z) = 1 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := ((test_cont x ![p,u]).comp continuous_fst).mul (common_cont (I := Fin 2) x)
  simp only [smear,← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    show (1:ℂ) = ∫ _y : UnitTorus, (1:ℂ) by rw [integral_const,measureReal_univ_eq_one,one_smul]]
  apply integral_congr_ae
  filter_upwards [row_heat x p.2,row_heat x u.2,row_conj_heat x p.1,row_conj_heat x u.1]
    with y hk hm hk' hm'
  let F (i : Fin 2 × Bool) (z : UnitTorus) :=
    both x p u i z * torusHeatKernel 1 (radiusTime x/16) (z,y)
  simp only [product,common,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ F]
  simp only [F,both,Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,if_true,Bool.false_eq_true,if_false,hk,hm,hk',hm']
  rw [mul_mul_mul_comm,← Triple.mode_plus,← map_mul,← Triple.mode_plus,h,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_unitTorusOperatorModeFn,one_pow,Complex.ofReal_one]

theorem pair_integral (hi : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ]
    (p u : Frequencies) (h : p.1 + u.1 = p.2 + u.2) :
    (∫ z, test x ![p,u] z * PairHeat.cleared μ V x z) =
      c₂ μ V p u - (PairHeat.charge μ V:ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hj := ((test_cont x ![p,u]).mul (smear_cont x)).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  have he (z) : test x ![p,u] z * PairHeat.cleared μ V x z =
      test x ![p,u] z * tensor μ V x z -
      (PairHeat.charge μ V:ℂ)*(test x ![p,u] z * smear x z) := by
    rw [PairHeat.cleared,residualPair]
    ring
  have he' : (fun i => sample V (![p,u] i)) = ![sample V p,sample V u] := by
    funext i; fin_cases i <;> rfl
  simp_rw [he]
  rw [integral_sub (test_int hi μ ![p,u]) (hj.const_mul _),integral_const_mul,
    smear_test x p u h,mul_one,← tested_cumulant hi,he']
  rfl

theorem cleared_load (hi : Inputs V D a x) (hs : Stationary μ V x) :
    (∫ z, ‖PairHeat.cleared μ V x z‖) ≤ PairPath.defect μ V x := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let H := PairHeat.cleared μ V x
  let W := uvScaledExteriorWeight (n:=3) (L:=1) (Real.exp x) 8
  have hc : Continuous H := PairHeat.cleared_cont μ (PairHeat.limited hi) x
  have hw : Continuous W := uvScaledExteriorWeight_continuous _ _ _
  have he (u) (z) : H ((u+·) ∘ z) = H z := by
    simpa only [H,comp_def,add_comm u] using PairHeat.cleared_shift hs u z
  have hk : Integrable H := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun z => W z * ‖H (pin z)‖) :=
    (hw.mul (hc.comp (Segment.site_cont coarseCovarianceOrder)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : Mean.pairCost μ V x = ∫ z, W z * ‖H (pin z)‖ := by
    unfold Mean.pairCost
    rw [clear_profile hi hs]
    change scaledCumulantNorm 0 (Real.exp x) (fun z => H (pin z)) = _
    rw [scaledCumulantNorm,zpow_zero,one_mul]
  change (∫ z, ‖H z‖) ≤ Mean.pairCost μ V x
  rw [integral_norm_stationary_endpointKernel_eq_relative _ hk he coarseCovarianceOrder,hp]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hg
    (.of_forall fun _ => le_mul_of_one_le_left (norm_nonneg _)
      (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _))

theorem second_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (hs : Stationary μ V x)
    (p u : Frequencies) (h : p.1 + u.1 = p.2 + u.2) :
    shade G x p * shade G x u * ‖c₂ μ V p u - (PairHeat.charge μ V:ℂ)‖ ≤
      PairPath.defect μ V x := by
  have hp := test_bound (x:=x) hG ![p,u] (PairHeat.cleared_cont μ (PairHeat.limited hi) x)
  rw [pair_integral hi μ p u h,weight,Fin.prod_univ_two] at hp
  exact hp.trans (cleared_load hi hs)

end FourPoint
end Critical.TwoLoop.Physical.Character

