import PaperAlignment.CommonModeBall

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

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


def Short (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) (r C γ : ℝ) :=
  ∀ (w : Space Ω) (p : Pair) (u : ℝ), u*r ≤ dist p.1 p.2 →
    ‖paperHeatEntry y hσ hu w p‖ ≤ C*Real.exp (-γ*u)

theorem Short.bounded (h : Short y hσ hu r C γ) : Bounded y hσ hu C := by
  intro w p
  simpa using h w p 0 (by rw [zero_mul]; exact dist_nonneg)

theorem Short.outer (h : Short y hσ hu r C γ) (P : ProbabilityMeasure Ω) (p : Pair)
    (hu' : M^2*r ≤ dist p.1 p.2) : ‖sampleMean P y hσ hu p‖ ≤ C * Real.exp (-γ*M^2) := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (legEntry_integrable _ _ _ P).norm (integrable_const _) (fun w => h w p _ hu')).trans_eq ?_)
  simp

def nearCost (r M D : ℝ) (k : Grid 4) :=
  scaleCost k*(r^2 + (M^2*r)^2)*(r^2*D)

theorem piece_cost (hy : Short y hσ hu r C γ) (hz : Short z hσ hu r C γ)
    (hG : matrixCube G (1/8)) (P : ProbabilityMeasure Ω) (k : Grid 4)
    (_hD : 0 ≤ D) (hs : y.S = r^2) (p : Pair)
    (h : (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    ‖cosine G σ y.S k p‖*‖sampleMean P y hσ hu p - sampleMean P z hσ hu p‖ ≤
      sectionFee (M^2*r) (nearCost r M D k) (4*C*Real.exp (-γ*M^2)) p := by
  rw [sectionFee,hs]
  split
  next hp =>
    have h₀ := pow_le_pow_left₀ dist_nonneg hp.le 2
    have hc := cost_nn k
    exact mul_le_mul ((cosine_bound hσ hu hG (sq_nonneg r) k p).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀) hc))
      ((sample_difference P y z hσ hu p).trans h) (norm_nonneg _) (by positivity)
  next hp =>
    refine (mul_le_mul (cosine_le hσ hu hG (sq_nonneg r) k p)
      ((norm_sub_le _ _).trans (add_le_add (hy.outer P p (le_of_not_gt hp))
        (hz.outer P p (le_of_not_gt hp)))) (norm_nonneg _) (by norm_num)).trans_eq ?_
    ring

theorem scalar_cost (hy : Short y hσ hu r C γ) (hz : Short z hσ hu r C γ)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : y.a.ω = matrixSymbol G)
    (hz' : z.a.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 < M) (hD : 0 ≤ D) (hs : y.S = r^2)
    (h : ∀ p : Pair,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    y.S^3*damp G σ y.S k*|difference (diagonalMean P y) k-difference (diagonalMean P z) k| ≤
      (2*(M^2*r))^4*nearCost r M D k + 4*C*Real.exp (-γ*M^2) := by
  have hc := cost_nn k
  obtain ⟨hi,he⟩ := fee_inside (T := M^2*r) (U := nearCost r M D k)
    (V := 4*C*Real.exp (-γ*M^2)) (by positivity) (by unfold nearCost; positivity) (by positivity)
  exact (test_comparison hy.bounded hz.bounded P hG hy' hz' k ht hi
    (fun p => piece_cost hy hz hG P k hD hs p (h p))).trans he

end Comparison
end Critical.Shield.Reset
