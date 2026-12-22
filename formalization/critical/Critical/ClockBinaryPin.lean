import Critical.ClockBinaryMoment

/-! Subtracting the common heat diagonal in the mixed channel. -/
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
namespace Diagonal
open Pin

def rows (x : ℝ) (k : Grid 4) (i : Fin 2 × Bool) (z : UnitTorus) :=
  if i.2 then Pin.row x (slot k i.1).2 z else conj (Pin.row x (slot k i.1).1 z)

theorem product (x : ℝ) (k : Grid 4) (z : Ends (Fin 2)) :
    test x (slot k) z = ∏ i, rows x k i (z i) := by
  rw [test,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp only [rows,Pin.row,read,Bool.false_eq_true,if_false,if_true,map_mul,map_inv₀,mul_inv]
  ring

theorem smear_test (x : ℝ) (k : Grid 4) :
    (∫ z, test x (slot k) z * smear x z) = 1 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := ((test_cont x (slot k)).comp continuous_fst).mul (common_cont (I := Fin 2) x)
  simp only [smear,← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    show (1:ℂ) = ∫ _y : UnitTorus, (1:ℂ) by rw [integral_const,measureReal_univ_eq_one,one_smul]]
  apply integral_congr_ae
  filter_upwards [row_heat x k,row_heat x 0,row_conj_heat x k,row_conj_heat x 0] with y hk hm hk' hm'
  let F (i : Fin 2 × Bool) (u : UnitTorus) :=
    rows x k i u * torusHeatKernel 1 (radiusTime x/16) (u,y)
  simp only [product,common,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ F]
  simp only [F,rows,Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_two,
    slot,Matrix.cons_val_zero,Matrix.cons_val_one,if_true,Bool.false_eq_true,if_false,hk,hm,hk',hm']
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_unitTorusOperatorModeFn,
    one_pow,Complex.ofReal_one,mul_one]

variable (h : Inputs V D a x)
include h

theorem clear_int (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) :
    Integrable (fun z => test x (slot k) z * PairHeat.cleared μ V x z) volume := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  exact ((test_cont _ _).mul (PairHeat.cleared_cont μ (PairHeat.limited h) x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



theorem response (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) :
    (∫ z, test x (slot k) z * PairHeat.cleared μ V x z) =
      (mixedPair μ V k : ℂ) - (PairHeat.charge μ V:ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hi := ((test_cont x (slot k)).mul (smear_cont x)).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  have he (z) : test x (slot k) z * PairHeat.cleared μ V x z =
      test x (slot k) z * tensor μ V x z -
      (PairHeat.charge μ V:ℂ)*(test x (slot k) z * smear x z) := by
    rw [PairHeat.cleared,residualPair]
    ring
  simp_rw [he]
  rw [integral_sub (test_int h μ (slot k)) (hi.const_mul _),integral_const_mul,
    smear_test,mul_one,moment h μ]

theorem origin (μ : Measure Z) [IsProbabilityMeasure μ] (hr : Mean.Preserves V) (k : Grid 4) :
    (∫ z, flip x k z * PairHeat.cleared μ V x z) = (difference μ V k : ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let Y := PairHeat.cleared μ V x
  have hu (z : Ends (Fin 2)) :
      flip x k z * Y z = Y z -
      (test x (slot k) z * Y z + test x (slot (-k)) z * Y z)/2 := by
    simp only [flip,Projection.test,read_slot,Projection.read_zero]
    ring
  unfold Y at hu
  simp_rw [hu]
  have hi := (PairHeat.cleared_cont μ (PairHeat.limited h) x).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  rw [split_integral hi (clear_int h μ k) (clear_int h μ (-k)),
    response h μ,response h μ,PairHeat.cleared_zero μ h,even h hr μ]
  rw [difference,Complex.ofReal_sub]
  ring


end Diagonal
end Critical.TwoLoop.Physical.Character
