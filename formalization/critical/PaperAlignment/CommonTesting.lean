import PaperAlignment.CommonWave

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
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



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

theorem cosine_continuous (G : KineticMatrix) (σ S : ℝ) (k : Grid 4) :
    Continuous (cosine G σ S k) :=
  continuous_const.sub (((wave_continuous k).add (wave_continuous (-k))).div_const 2)

theorem smear_continuous (y : Contact (Space Ω) β) (w : Space Ω) :
    Continuous (paperHeatEntry y hσ hu w) := by
  simp_rw [funext (smear hσ hu y w)]
  exact continuous_const.mul (continuous_physicalHeatSmoothedKernel _ _)

theorem smear_measurable (y : Contact (Space Ω) β) (p : Pair) :
    Measurable (fun w => paperHeatEntry y hσ hu w p) := by
  simp only [paperHeatEntry,legEntry_eq,ContinuousLinearMap.sub_apply]
  exact measurable_const.mul ((innerSL ℂ _).measurable.comp
    ((continuous_id.sub continuous_const).measurable.comp
      (y.measurable.apply_continuousLinearMap _)))

def harmonic (T : UnitTorusOperator) (k : Grid 4) :=
  torusOperatorKernelCoeff T 0 0 -
    (torusOperatorKernelCoeff T k k + torusOperatorKernelCoeff T (-k) (-k))/2

theorem harmonic_formula (y : Contact (Space Ω) β) (hy : y.a.ω = matrixSymbol G)
    (w : Space Ω) (k : Grid 4) :
    (∫ p, cosine G σ y.S k p * paperHeatEntry y hσ hu w p ∂ρ) =
      ((y.S^3:ℝ):ℂ)*(damp G σ y.S k:ℂ)*harmonic (y.field w) k := by
  have hi (d : Grid 4) : Integrable (fun p => wave d p * paperHeatEntry y hσ hu w p) ρ :=
    ((wave_continuous d).mul (smear_continuous hσ hu y w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c := (damp G σ y.S k:ℂ)
  have he (p : Pair) : cosine G σ y.S k p * paperHeatEntry y hσ hu w p =
      c*(wave 0 p * paperHeatEntry y hσ hu w p) -
        (wave k p * paperHeatEntry y hσ hu w p + wave (-k) p * paperHeatEntry y hσ hu w p)/2 := by
    rw [wave_zero,cosine]
    unfold c
    ring
  simp_rw [he]
  rw [integral_sub ((hi _).const_mul _) (((hi _).add'' (hi _)).div_const _),
    integral_const_mul,integral_div,integral_add (hi _) (hi _)]
  simp only [diagonal,hy,TwoLoop.Physical.symbol_zero,TwoLoop.Physical.symbol_even,
    sub_self,mul_zero,Real.exp_zero,Complex.ofReal_one,harmonic,c,damp]
  ring

include hσ hu in
theorem cosine_le (hG : matrixCube G (1/8)) (hr : 0 ≤ r) (k : Grid 4) (p : Pair) :
    ‖cosine G σ r k p‖ ≤ 2 := by
  have ht := (argument hσ hu hG hr k).1
  have hc : ‖(damp G σ r k:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,damp,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith only [hc,norm_add_le (wave k p) (wave (-k) p),wave_norm k p,wave_norm (-k) p]

end Comparison
end Critical.Shield.Reset
