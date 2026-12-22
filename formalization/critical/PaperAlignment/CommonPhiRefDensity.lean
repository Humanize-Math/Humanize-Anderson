import PaperAlignment.CommonPhiRefSeries

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiRefDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {G H : KineticMatrix} {σ t n ε : ℝ}

def densityRate (σ : ℝ) := 16*Real.exp σ*Alarm.Mass.scalarTrace (σ/4)

theorem densityRate_nonneg (σ : ℝ) : 0 ≤ densityRate σ :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)

private theorem modes_sum (hG : matrixCube G (1/8)) (hs : 0 < σ) (z : UnitTorus) :
    Summable (fun k : Grid 4 => symbol G σ k * torusOperatorModeFn 1 k 0 *
      conj (torusOperatorModeFn 1 k z)) := by
  refine Summable.of_norm ((summable hG hs).congr ?_)
  intro k
  simp only [norm_mul,Complex.norm_conj,Symbol.unitKernelMode_norm,mul_one]

theorem density_ref (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hs : 0 < σ) (he : 0 ≤ ε) (he' : ∀ i j, |G i j - H i j| ≤ ε) (z : UnitTorus) :
    ‖density G σ z - density H σ z‖ ≤ densityRate σ * ε := by
  let r := fun k : Grid 4 => freeHeatSymbol (σ/4) (massiveFrequency 1 k)
  have hr : Summable r := Alarm.Mass.heat_sum (by positivity) 1
  let f := fun k => symbol G σ k - symbol H σ k
  have hh : Summable (fun k => ‖f k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (symbol_ref hG hH hs he he') (hr.mul_left (16*Real.exp σ*ε))
  have hd : density G σ z - density H σ z = Symbol.kernel f (0,z) := by
    unfold density Symbol.kernel
    rw [← (modes_sum hG hs z).tsum_sub (modes_sum hH hs z)]
    simp only [f,sub_mul]
  rw [hd]
  refine (Symbol.kernel_norm_le hh _).trans ((hh.tsum_le_tsum
    (symbol_ref hG hH hs he he') (hr.mul_left (16*Real.exp σ*ε))).trans_eq ?_)
  rw [tsum_mul_left]
  unfold densityRate Alarm.Mass.scalarTrace
  ring

local instance commonPhiRefDensityVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem coefficient_ref (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (hn : 0 < n) (he : 0 ≤ ε) (he' : ∀ i j, |G i j - H i j| ≤ ε)
    (k : Grid 4) :
    ‖coefficient hG ht hn k - coefficient hH ht hn k‖ ≤ densityRate (t/n^2) * ε := by
  let f : C(UnitTorus,ℂ) := ⟨fun z => (radial t z:ℂ)*torusFourierMonomial (L:=1) k z,
    (Complex.continuous_ofReal.comp (radial_continuous t)).mul
      (torusFourierMonomial (L:=1) k).continuous⟩
  have ev {Q : KineticMatrix} (hQ : matrixCube Q (1/8)) :
      (∫ z, density Q (t/n^2) z * f z) = coefficient hQ ht hn k := by
    rw [transfer hQ (heatTime ht hn) f]
    simp only [f,ContinuousMap.coe_mk,projected_mode,radial_neg]
    rfl
  have hi {Q : KineticMatrix} (hQ : matrixCube Q (1/8)) :
      Integrable (fun z => density Q (t/n^2) z * f z) volume :=
    ((density_continuous hQ (heatTime ht hn)).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ev hG,← ev hH,← integral_sub (hi hG) (hi hH)]
  refine (norm_integral_le_of_norm_le_const
    (C := densityRate (t/n^2)*ε) (.of_forall fun z => ?_)).trans ?_
  · rw [← sub_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (density_ref hG hH (heatTime ht hn) he he' z)
    change ‖(radial t z:ℂ)*torusFourierMonomial (L:=1) k z‖ ≤ 1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radial_range t z).1,
      show torusFourierMonomial (L:=1) k z = torusOperatorModeFn 1 k z by
        simp [torusFourierMonomial,torusOperatorModeFn],Symbol.unitKernelMode_norm,mul_one]
    exact (radial_range _ _).2
  rw [measureReal_univ_eq_one,mul_one]

end Critical.Shield.Prescribed.Phi
