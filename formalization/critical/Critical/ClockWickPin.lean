import Critical.ClockWickGronwall
import Critical.ShortCubicPinned

/-! A covariance supported on a common heat diagonal has unit response in every balanced pair. -/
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

def row (x : ℝ) (k : Grid 4) (y : UnitTorus) :=
  (torusHeatSymbol 1 (radiusTime x/16) k)⁻¹ * torusOperatorModeFn 1 k y

theorem row_heat (x : ℝ) (k : Grid 4) :
    ∀ᵐ y : UnitTorus, (∫ z, row x k z * torusHeatKernel 1 (radiusTime x/16) (z,y)) =
      torusOperatorModeFn 1 k y := by
  let c := torusHeatSymbol 1 (radiusTime x/16) k
  let u := torusOperatorMode 1 k
  have hc : c ≠ 0 := by unfold c torusHeatSymbol; exact Complex.exp_ne_zero _
  have hh := torusHeatIntegralOperator_coe _ (peeling x) u
  rw [torusHeatIntegralOperator_eq_fourier,torusFourierHeat_apply_unit_mode] at hh
  filter_upwards [hh, Lp.coeFn_smul c u, torusOperatorMode_coe (L := 1) k] with y hy hs he
  change (c • u) y = ∫ z, torusHeatKernel 1 (radiusTime x/16) (y,z) * u z at hy
  change (c • u) y = c * u y at hs
  change u y = torusOperatorModeFn 1 k y at he
  rw [hs,he] at hy
  refine Eq.trans ?_ ((congrArg (fun z => c⁻¹*z) hy.symm).trans (inv_mul_cancel_left₀ hc _))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := 1) k] with z hz
  change u z = torusOperatorModeFn 1 k z at hz
  simp only [row,hz,torusHeatKernel,c,← neg_sub z y,compactTorusHeat4_even]
  ring

theorem row_conj_heat (x : ℝ) (k : Grid 4) :
    ∀ᵐ y : UnitTorus, (∫ z, conj (row x k z) * torusHeatKernel 1 (radiusTime x/16) (z,y)) =
      conj (torusOperatorModeFn 1 k y) := by
  filter_upwards [row_heat x k] with y hy
  rw [← hy,← integral_conj]
  simp only [map_mul,torusHeatKernel,Complex.conj_ofReal]

def rows (x : ℝ) (m k : Grid 4) (i : Fin 2 × Bool) (z : UnitTorus) :=
  if i.2 then row x (twin m k i.1).2 z else conj (row x (twin m k i.1).1 z)

theorem product (x : ℝ) (m k : Grid 4) (z : Ends (Fin 2)) :
    test x (twin m k) z = ∏ i, rows x m k i (z i) := by
  rw [test,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp only [rows,row,read,Bool.false_eq_true,if_false,if_true,map_mul,map_inv₀,mul_inv]
  ring

theorem smear_test (x : ℝ) (m k : Grid 4) :
    (∫ z, test x (twin m k) z * smear x z) = 1 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := ((test_cont x (twin m k)).comp continuous_fst).mul (common_cont (I := Fin 2) x)
  simp only [smear,← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    show (1:ℂ) = ∫ _y : UnitTorus, (1:ℂ) by rw [integral_const,measureReal_univ_eq_one,one_smul]]
  apply integral_congr_ae
  filter_upwards [row_heat x k,row_heat x m,row_conj_heat x k,row_conj_heat x m] with y hk hm hk' hm'
  let F (i : Fin 2 × Bool) (u : UnitTorus) :=
    rows x m k i u * torusHeatKernel 1 (radiusTime x/16) (u,y)
  simp only [product,common,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ F]
  simp only [F,rows,Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_two,
    twin,Matrix.cons_val_zero,Matrix.cons_val_one,if_true,Bool.false_eq_true,if_false,hk,hm,hk',hm']
  rw [show ∀ a b : ℂ, a*conj b*(b*conj a) = (a*conj a)*(b*conj b) by intros;ring]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_unitTorusOperatorModeFn,
    one_pow,Complex.ofReal_one,mul_one]

end Pin
end Critical.TwoLoop.Physical.Character
