import PaperAlignment.CommonWidth

/-! The positive smoothing width can be chosen below 1/100. The mass
term in D is removed from the heat so its Fourier symbol at zero is one. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open RealAxis RealAxis.HeatSymbol

namespace MatrixSmoothing
variable {σ S : ℝ} (a : HeatSymbol)

variable (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S)

theorem reserve_symmetric (u v : UnitTorusL2) :
    ⟪reserve a hσ hu hS u,v⟫_ℂ = ⟪u,reserve a hσ hu hS v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (reserve a hσ hu hS u) v,← e.inner_map_map u (reserve a hσ hu hS v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (reserve a hσ hu hS u) k,e v k⟫_ℂ = ⟪e u k,e (reserve a hσ hu hS v) k⟫_ℂ
  simp only [e,reserve,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

def operated (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) : UnitTorusOperator :=
  torusFourierHeat (L := 1) (peel σ y.S) (peel_pos hσ y.positive).le *
    reserve y.a hσ hu y.positive *
    ((Real.exp (σ*y.S):ℂ) • y.a.shortGreen y.s)

theorem operated_symbol (y : Contact (Space Ω) β) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (operated y hσ hu f) k =
      (Real.exp (-(σ*y.S)*(y.a.ω k-1)):ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  have he : torusHeatSymbol 1 (peel σ y.S) k =
      (Real.exp (-(peel σ y.S)*frequency k):ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-(peel σ y.S)*squareSum (periodicFrequency 1 k)))
    push_cast
    rw [neg_mul]
  rw [operated,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,torusFourierHeat_repr,reserve,torusFourierMultiplier_repr,
    map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,shortGreen,torusFourierMultiplier_repr,
    he,show time y.s = y.S from rfl,← mul_assoc,← mul_assoc,← mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,multiplier]
  have hx := cutoffGreenSymbol_pos y.positive (y.a.pos k)
  congr 2
  field_simp
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem operated_heat (y : Contact (Space Ω) β) (f : UnitTorusL2) :
    (fun x => ⟪y.a.shortGreen y.s (leg y.a hσ hu y.positive x),f⟫_ℂ) =ᵐ[
      (volume : Measure UnitTorus)] ⇑(operated y hσ hu f) := by
  simp only [y.a.sym_short,leg,inner_smul_left,Complex.conj_ofReal,reserve_symmetric,
    operated,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]
  have h := (physicalHeat_apply_eventuallyEq_inner (L := 1) (peel_pos hσ y.positive)
    ((Real.exp (σ*y.S):ℂ) • reserve y.a hσ hu y.positive (y.a.shortGreen y.s f))).symm
  simpa only [inner_smul_right,map_smul] using h

end MatrixSmoothing
end Critical.Shield.Reset
