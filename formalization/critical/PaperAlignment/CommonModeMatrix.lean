import PaperAlignment.CommonModeBound
import Critical.ClockPhysicalMatrix

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonModeMatrixTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonModeMatrixTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


open TwoLoop.Return.Difference

def three (f : Grid 4 → ℝ) (i j : Fin 4) :=
  f (direction i j) + f (direction i i) + f (direction j j)

theorem matrix_comparison (f g H : Grid 4 → ℝ)
    (h : ∀ k, |difference f k - difference g k| ≤ H k) (i j : Fin 4) :
    |TwoLoop.Physical.matrix f i j - TwoLoop.Physical.matrix g i j| ≤ three H i j := by
  have hh (i j : Fin 4) :
      |TwoLoop.Physical.diff f i j - TwoLoop.Physical.diff g i j| ≤ H (direction i j) := by
    change |difference f _ / unit - difference g _ / unit| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    exact (div_le_self (abs_nonneg _) unit_range.1).trans (h _)
  have hc (i j : Fin 4) := (abs_nonneg _).trans (hh i j)
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,three]
  split
  · linarith only [hh i i,hc i j,hc j j]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hh i i),abs_le.mp (hh i j),
    abs_le.mp (hh j j),hc i i,hc i j,hc j j]

def measuredMean (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (i : ℕ) (t : ℝ) (k : Grid 4) :=
  ∫ w, TwoLoop.Physical.obs k (courseField a i t w) ∂supply P

def measuredMatrix (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (i : ℕ) (t : ℝ) (G : KineticMatrix) :=
  G + TwoLoop.Physical.matrix (measuredMean P a i t)

theorem measured_matrix_exact (s : Gauge W φ m B M) (x : Trajectory.Body) (i : ℕ) (t : ℝ) :
    measuredMatrix P (s.sample x) i t (Trajectory.Body.G x) = s.observedMatrix x i t := rfl

theorem measured_eq (hy : Solution a i t y) (P : ProbabilityMeasure Ω) :
    measuredMean P a i t = diagonalMean P y := by
  ext k
  rw [measuredMean,hy.field_eq]
  rfl

theorem measure (hy : Solution a i t y) (hz : Solution b j t z)
    (L : KineticMatrix) (P : ProbabilityMeasure Ω)
    (h : ∀ k, |difference (diagonalMean P y) k - difference (diagonalMean P z) k| ≤
      price C γ r M D k) (u v : Fin 4) :
    |measuredMatrix P a i t L u v - measuredMatrix P b j t L u v| ≤ three (price C γ r M D) u v := by
  simp only [measuredMatrix,Matrix.add_apply,add_sub_add_left_eq_sub,measured_eq hy P,
    measured_eq hz P]
  exact matrix_comparison (diagonalMean P y) (diagonalMean P z) _ h u v

end Comparison
end Critical.Shield.Reset
