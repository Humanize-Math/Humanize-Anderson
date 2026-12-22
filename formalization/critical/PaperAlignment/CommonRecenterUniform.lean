import PaperAlignment.CommonRecenterPrice

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterUniformUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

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

local instance commonRecenterUniformProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}





theorem difference_uniform (P : ProbabilityMeasure Ω) {L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y z : Contact (Space Ω) β}
      {r B d : ℝ}, Bounded y zero_lt_one le_rfl B → Bounded z zero_lt_one le_rfl B → 0 ≤ d →
      (∀ p : Pair, ‖sampleMean P y zero_lt_one le_rfl p - sampleMean P z zero_lt_one le_rfl p‖ ≤
        (L*d)*Real.exp (-γ*(dist p.1 p.2/r))) →
      0 < r → r^2 ≤ 1 → y.S = r^2 → z.S = y.S →
      ∀ {G : KineticMatrix}, matrixCube G (1/8) → y.a.ω = matrixSymbol G →
      z.a.ω = matrixSymbol G →
      ∀ i j, |TwoLoop.Physical.matrix (diagonalMean P y) i j -
        TwoLoop.Physical.matrix (diagonalMean P z) i j| ≤ K*d := by
  obtain ⟨A,hA,hf⟩ := difference_bound (β := β) P hγ
  refine ⟨matrixPrice (capPrice L γ A),matrixPrice_nn _,?_⟩
  intro y z r B d hy hz hd he hr hr' ht hs G hG h₀ h₁ i j
  have hm := @hf y z r 1 zero_lt_one le_rfl (L*d) B hy hz (mul_nonneg hL hd) he hr hr' ht hs G hG h₀ h₁
  exact adjust_bound (diagonalMean P y) (diagonalMean P z)
    (L := L) (γ := γ) (A := A) hd hm i j

end Comparison
end Critical.Shield.Reset
