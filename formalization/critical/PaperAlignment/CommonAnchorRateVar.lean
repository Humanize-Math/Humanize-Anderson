import PaperAlignment.CommonAnchorVariance

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorRate1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}

/-- The extra exponential prefactor absorbs the volume of every truncated
neighborhood and the fixed Fourier constants on a strip. -/
theorem absorb_strip (X : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {N x : ℝ}, M ≤ 2*N → 0 ≤ x →
      Real.exp (-N/100)^2*(X*M^24)*(x+1) ≤ Real.exp (-N/100)*(x+1) := by
  filter_upwards [eventually_poly (by norm_num : (0:ℝ) < 1/200) 24 X]
    with M hm N x hn hx
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hn]

def anchorInput (β M x : ℝ) :=
  x * (heatConstant (1/2)/β)^2 + 2*Real.exp (-((1/100)*M)/20)

def anchorConstant (β : ℝ) := (heatConstant (1/2)/β)^2+2

theorem anchor_constant_pos (β : ℝ) : 0 < anchorConstant β := by
  unfold anchorConstant; positivity

theorem anchor_coarse {x : ℝ} (β : ℝ) (hm : 1 ≤ M) (hx : 0 ≤ x) :
    0 ≤ anchorInput β M x ∧ anchorInput β M x ≤ anchorConstant β*(x+1) := by
  unfold anchorInput anchorConstant
  have hh : Real.exp (-((1/100)*M)/20) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hm])
  exact ⟨by positivity,by linarith only [hh,hx,sq_nonneg (heatConstant (1/2)/β)]⟩

theorem anchor_variance_rate (β C A γ : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hg : 0 < γ) :
    ∀ᶠ M : ℝ in atTop, ∀ {N x : ℝ}, M ≤ 2*N → 0 ≤ x →
      variancePrice C A γ (Real.exp (-N/100)) M (anchorInput β M x) ≤
        Real.exp (-N/100)*(x+1) := by
  filter_upwards [absorb_strip (2^12*(4*C*anchorConstant β)+2*A),
    eventually_ge_atTop (1:ℝ)] with M h hm N x hn hx
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hc : Real.exp (-(γ/2)*M^2) ≤ M^24*(x+1) := by
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hg]) (sq_nonneg _))).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (by linarith only [hx]))
  unfold variancePrice
  refine le_trans ?_ (h hn hx)
  rw [mul_assoc (Real.exp _ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (anchor_coarse β hm hx).2 (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)

end Comparison
end Critical.Shield.Reset
