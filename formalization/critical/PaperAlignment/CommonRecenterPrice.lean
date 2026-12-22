import PaperAlignment.CommonRecenterShort

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterPriceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonRecenterPriceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}





theorem matrixPrice_nn (f : Grid 4 → ℝ) : 0 ≤ matrixPrice f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem three_scale (f : Grid 4 → ℝ) (i j : Fin 4) (D : ℝ) :
    three (fun k => f k*D) i j = three f i j * D := by
  unfold three
  rw [add_mul,add_mul]

theorem cap_scale (L γ A x : ℝ) :
    capPrice (L*x) γ A = fun k => capPrice L γ A k * x := by
  funext k
  unfold capPrice
  ring

theorem adjust_bound (f g : Grid 4 → ℝ) {L γ A x : ℝ} (hx : 0 ≤ x)
    (h : ∀ k, |difference f k - difference g k| ≤ capPrice (L*x) γ A k) (i j : Fin 4) :
    |TwoLoop.Physical.matrix f i j - TwoLoop.Physical.matrix g i j| ≤
      matrixPrice (capPrice L γ A) * x := by
  rw [cap_scale] at h
  exact (matrix_comparison f g _ h i j).trans ((three_scale _ _ _ _).trans_le
    (mul_le_mul_of_nonneg_right (price_uniform _ i j) hx))

end Comparison
end Critical.Shield.Reset
