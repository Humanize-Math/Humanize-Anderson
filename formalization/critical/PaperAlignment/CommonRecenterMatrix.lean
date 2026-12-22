import PaperAlignment.CommonRecenterBound
import PaperAlignment.CommonRecenterReading

/-! Low frequency coefficients of the free inverse depend uniformly on the measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterMatrixUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonRecenterMatrixSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}


open RealAxis RealAxis.HeatSymbol LinearFlow LinearFlow.Meter

namespace Reference
variable {G₁ H : KineticMatrix} {ε : ℝ}


local notation "e" => torusOperatorMode 1
variable (p : Reference y)


open Reset.Comparison
def modeAverage (P : ProbabilityMeasure Ω) (G : KineticMatrix) (k : Grid 4) :=
  ∫ w, p.measureAt G k w ∂supply P

theorem modeAverage_eq (P : ProbabilityMeasure Ω) (hx : ‖kinetic x‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (Trajectory.Body.G x)) :
    p.modeAverage P (Trajectory.Body.G x) = diagonalMean P p.changed := by
  ext k
  rw [modeAverage,diagonalMean]
  simp_rw [p.measured_diagonal hx ha]

theorem modeAverage_change {G : KineticMatrix}
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hs : y.S ≤ 1) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    |p.modeAverage P G k - p.modeAverage P H k| ≤ modeConstant β k * ε := by
  have hi := p.measureAt_integrable P G k
  have hj := p.measureAt_integrable P H k
  rw [modeAverage,modeAverage,← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi.sub' hj).abs
    (integrable_const _) (p.measureAt_change hG hH hs he hd k)).trans_eq ?_)
  rw [integral_const,measureReal_univ_eq_one,one_smul]

def frequencyFactor (β : ℝ) (k : Grid 4) :=
  modeConstant β 0 + (modeConstant β k + modeConstant β (-k))/2

theorem physical_matrix_shift {G : KineticMatrix} (P : ProbabilityMeasure Ω)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hs : y.S ≤ 1) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε) (i j : Fin 4) :
    |TwoLoop.Physical.matrix (p.modeAverage P G) i j -
      TwoLoop.Physical.matrix (p.modeAverage P H) i j| ≤
      matrixPrice (frequencyFactor β) * ε := by
  have hh (k : Grid 4) :
      |difference (p.modeAverage P G) k - difference (p.modeAverage P H) k| ≤
        frequencyFactor β k * ε := by
    have hu := p.modeAverage_change P hG hH hs he hd
    rw [Comparison.difference,Comparison.difference,frequencyFactor,abs_le]
    constructor <;> linarith only [abs_le.mp (hu 0),abs_le.mp (hu k),abs_le.mp (hu (-k))]
  exact (matrix_comparison _ _ (fun k => frequencyFactor β k * ε) hh i j).trans
    ((three_scale _ _ _ _).trans_le (mul_le_mul_of_nonneg_right (price_uniform _ i j) he))

theorem measurement_matrix (P : ProbabilityMeasure Ω) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : Contact (Space Ω) β} {t ε : ℝ},
      PreparedEntry y t → Shield.Spatial.Small (Real.exp t) →
      ∀ p v : Reference y, 0 ≤ ε → (∀ i j, |p.G i j - v.G i j| ≤ ε) →
      ∀ x : Trajectory.Body, ‖kinetic x‖ ≤ 1/8 → y.a.ω = matrixSymbol (Trajectory.Body.G x) → v.G = Trajectory.Body.G x →
      ∀ i j, |(p.G + TwoLoop.Physical.matrix (p.modeAverage P p.G)) i j -
        (v.G + TwoLoop.Physical.matrix (v.modeAverage P v.G)) i j| ≤
        (1+matrixPrice (frequencyFactor β))*ε + K*Real.sqrt ε := by
  obtain ⟨K,hK,hm⟩ := reference_modes P hβ
  refine ⟨K,hK,?_⟩
  intro y t ε hy hs p v he hd x hx ha hv i j
  have h₀ := hm hy hs p v he hd i j
  obtain ⟨_,_,_,ht,_⟩ := hy
  have hp := p.physical_matrix_shift P p.cube v.cube
    (ht.trans_le (pow_le_one₀ hs.pos.le hs.unit)) he hd i j
  rw [←p.modeAverage_eq P hx ha,←v.modeAverage_eq P hx ha,←hv] at h₀
  rw [Matrix.add_apply,Matrix.add_apply,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp hp,abs_le.mp (hd i j)]

end Reference
end Critical.Shield.Reset
