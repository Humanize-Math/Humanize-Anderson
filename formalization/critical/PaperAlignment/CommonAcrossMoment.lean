import PaperAlignment.CommonAcrossRead
import PaperAlignment.CommonMeasured

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossMomentUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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

open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
open TwoLoop.Return.Difference TwoLoop.Return.Difference.Fourth
local notation "Pair" => UnitTorus × UnitTorus
variable {r γ : ℝ}
variable {Ξ : Type} [MeasurableSpace Ξ]
variable {μ : Measure Ξ} {F : Ξ → Pair → ℂ}
local instance commonAcrossMomentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem Falls.relax {L c : ℝ} (h : Falls μ F r A γ) (hr : 0 < r)
    (ha : 0 ≤ A) (hl : A ≤ L) (hc : c ≤ γ) : Falls μ F r L c := by
  intro p
  have hp : 0 ≤ diameter p := dist_nonneg.trans (le_max_left _ _)
  exact (h p).trans (mul_le_mul hl (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hc (div_nonneg hp hr.le)))) (Real.exp_pos _).le (ha.trans hl))

theorem measure_across (hy : Solution a i t y) (hz : Solution b j t z)
    (L : KineticMatrix) (P : ProbabilityMeasure Ω)
    (h : ∀ k, |difference (diagonalMean P y) k - difference (diagonalMean P z) k| ≤
      price C γ r M D k) (u v : Fin 4) :
    |measuredMatrix P a i t L u v - measuredMatrix P b j t L u v| ≤ three (price C γ r M D) u v := by
  simp only [measuredMatrix,Matrix.add_apply,add_sub_add_left_eq_sub,measured_eq hy P,
    measured_eq hz P]
  exact matrix_comparison (diagonalMean P y) (diagonalMean P z) _ h u v

theorem variance_across (hy : Bounded y hσ hu C) (hz : Bounded z hσ hu C)
    (P : ProbabilityMeasure Ω) (hy' : y.a.ω 0 = 1) (hz' : z.a.ω 0 = 1)
    (ha' : Solution a i t y) (hb' : Solution b j t z)
    (hf : Falls (supply P) (paperHeatEntry y hσ hu) r A γ)
    (hh : Falls (supply P) (paperHeatEntry z hσ hu) r A γ)
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hγ : 0 < γ) (hM : 0 < M)
    (hD : 0 ≤ D) (hs : y.S = r^2) (hs' : z.S = r^2)
    (hl : Real.exp (-6*M) ≤ r^2) (hg : 84 ≤ γ*M)
    (h : ∀ p : Pair,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    |measuredVariance P a i t - measuredVariance P b j t| ≤ variancePrice C A γ r M D := by
  have he := covariance_integral (hy.mixed hC) (hz.mixed hC) hf hh hr hA hγ hM
    (show 0 ≤ r^2*D by positivity) h
  rw [variance_eq P hy hC hy' ha',variance_eq P hz hC hz' hb',← Complex.ofReal_sub,hs,hs',
    ← mul_sub,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^2)^6)] at he
  apply le_of_mul_le_mul_left _ (show 0 < (r^2)^6 by positivity)
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fourth_tail hl hM.le hg) (by positivity : 0 ≤ 2*A))).trans_eq ?_)
  unfold variancePrice
  ring

end Comparison
end Critical.Shield.Reset
