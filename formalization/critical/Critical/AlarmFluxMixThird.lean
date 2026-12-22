import Critical.AlarmFluxMixMain

/-! Full splitting of the mixed derivative. Only the two terms
with three random factors remain after removing the scalar marking. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}


variable (μ : Measure Z)

def mixedCubic (V U : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  let m := ∫ z, Kernel.constant U z ∂μ
  pairSource μ U (fun z => V z * connector a x * V z) x +
    pairSource μ V (twoLegs V (fun z => U z - (m:ℂ) • (1:UnitTorusOperator)) a x) x

omit [MeasurableSpace Z] in
theorem twoLegs_subtract (V U : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x m : ℝ) :
    twoLegs V (fun z => U z - (m:ℂ) • (1:UnitTorusOperator)) a x =
      twoLegs V U a x + (-m) • leading a x V := by
  funext z
  simp only [twoLegs,leading,Pi.add_apply,Pi.smul_apply,Complex.coe_smul,sub_mul,mul_sub,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  module

theorem mixed_split [IsProbabilityMeasure μ] (a : RealAxis.HeatSymbol) (x : ℝ)
    (h : SymField V) (g : SymField U)
    (d : SymField (fun z => V z * connector a x * V z))
    (f : SymField (twoLegs V U a x)) :
    let b := ProbabilityTheory.variance (Kernel.constant V) μ
    let m := ∫ z, Kernel.constant U z ∂μ
    let n := ∫ z, Kernel.constant (twoLegs V U a x) z ∂μ
    let l := Mass.drift μ V (fun z => V z * connector a x * V z)
    crossSource μ V U (fun z => V z * connector a x * V z) (twoLegs V U a x) a x x =
      mixedCubic μ V U a x + (m:ℂ) • principal a x (diagonalError μ V x b) -
        ((l*m + b*n:ℝ):ℂ) • shapeKernel a x := by
  have hp : principal a x (Mass.diagonal x) = movingSource a x x := rfl
  have ht : moving a x x = shapeKernel a x := rfl
  dsimp only [crossSource,mixedCubic,diagonalError]
  rw [pair_polarized μ h g d f,twoLegs_subtract,
    pair_add_right μ h f ((h.leading_field a x).smul _),pair_smul,pair_leading μ a x x h,
    map_sub,map_smul,hp,ht,Complex.ofReal_mul,← Complex.coe_smul (-_),
    Complex.ofReal_neg]
  module

end Critical.Shield.Alarm.OffBall.Source.Mark
