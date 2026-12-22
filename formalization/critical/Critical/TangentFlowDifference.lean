import Critical.TangentFlowDiagonal
import Critical.TangentFourthEven


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Physical (bowl diff matrix)
open TwoLoop.Return.Difference.Fourth (remainder Estimate)
open Set
open TwoLoop.Return.Difference (direction unit)
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

theorem projected_deriv (h : ∀ i, HasDerivAt (fun s => U s i) (f i) t) :
    HasDerivAt (fun s => project (U s)) (project f) t := by
  have hd (i j : Fin 4) : HasDerivAt (fun s => diff (U s) i j) (diff f i j) t :=
      ((h 0).sub (((h (direction i j)).add (h (-(direction i j)))).div_const 2)).div_const unit
  have he (i j : Fin 4) : HasDerivAt
      (fun s => Critical.Coordinates.extract (diff (U s)) i j)
      (Critical.Coordinates.extract (diff f) i j) t := by
    by_cases hz : i = j
    · simp only [Critical.Coordinates.extract,if_pos hz]; exact hd i i
    · simp only [Critical.Coordinates.extract,if_neg hz]
      exact (((hd i j).sub (hd i i)).sub (hd j j)).div_const 2
  exact hasDerivAt_pi.mpr fun i => he (indices.symm i).1.1 (indices.symm i).1.2

theorem remainder_deriv (h : ∀ i, HasDerivAt (fun s => U s i) (f i) t) (k : I) :
    HasDerivAt (fun s => remainder (U s) k) (remainder f k) t := by
  have hx := hasDerivAt_pi.mp (projected_deriv h)
  let p := periodicFrequency 1 k
  have hh : HasDerivAt (fun s => matrixForm (tensor (project (U s))) p)
      (matrixForm (tensor (project f)) p) t := by
    unfold matrixForm
    apply HasDerivAt.sum
    intro i _
    apply HasDerivAt.sum
    intro j _
    exact ((hx (Trajectory.Body.index i j)).mul_const _).mul_const _
  exact ((h k).sub (h 0)).sub hh.neg

theorem remainder_sub (f g : F) (k : I) : remainder (f-g) k = remainder f k - remainder g k := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,
    TwoLoop.Return.Difference.Fourth.remainder_add,
    TwoLoop.Return.Difference.Fourth.remainder_smul,neg_one_mul,sub_eq_add_neg]

theorem real_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : ℝ → E}
    (ht : s ≤ t) (h : ∀ r ∈ Icc s t, HasDerivAt u (v r) r)
    (hb : ∀ r ∈ Icc s t, ‖v r‖ ≤ C) : ‖u t - u s‖ ≤ C*(t-s) := by
  have hh := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (h z hz).differentiableAt)
    (C:=C) (fun z hz => by rw [(h z hz).deriv];exact hb z hz)
    (show s ∈ Icc s t from ⟨le_rfl,ht⟩) (show t ∈ Icc s t from ⟨ht,le_rfl⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] using hh


end Critical.Tangent.Cubic
