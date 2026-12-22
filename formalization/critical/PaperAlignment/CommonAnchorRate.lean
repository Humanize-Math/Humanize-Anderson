import PaperAlignment.CommonAnchorRateVar
import PaperAlignment.CommonAnchorBound

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorRate2Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem anchor_grid_rate (β C γ : ℝ) (hC : 0 ≤ C) (hg : 0 < γ) (k : Grid 4) :
    ∀ᶠ M : ℝ in atTop, ∀ {N x : ℝ}, M ≤ 2*N → 0 ≤ x →
      price C γ (Real.exp (-N/100)) M (anchorInput β M x) k ≤
        Real.exp (-N/100)*(x+1)/3 := by
  let X := 3*Real.exp (4*frequency k)*(32*scaleCost k*anchorConstant β+4*C)
  filter_upwards [absorb_strip X,eventually_ge_atTop (1:ℝ)] with M h hm N x hn hx
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hsc := cost_nn k
  have h₀ := anchor_constant_pos β
  have hc : Real.exp (-(γ/2)*M^2) ≤ M^24*(x+1) := by
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hg]) (sq_nonneg _))).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (by linarith only [hx]))
  have h₁ : M^8*(1+M^4) ≤ 2*M^24 := by
    rw [mul_add,mul_one,← pow_add]
    linarith only [pow_le_pow_right₀ hm (by norm_num : 8 ≤ 24),
      pow_le_pow_right₀ hm (by norm_num : 8+4 ≤ 24)]
  have h₂ : 16*M^8*(1+M^4)*scaleCost k ≤ 32*M^24*scaleCost k :=
    mul_le_mul_of_nonneg_right (by linarith only [h₁]) hsc
  have hd := anchor_coarse β hm hx
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3),price]
  refine le_trans ?_ (h hn hx)
  have he := mul_le_mul h₂
    (mul_le_mul_of_nonneg_left hd.2 (sq_nonneg (Real.exp (-N/100))))
    (mul_nonneg (sq_nonneg _) hd.1) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (sq_nonneg (Real.exp (-N/100)))) (show 0 ≤ 4*C by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add he h₃)
    (Real.exp_pos (4*frequency k)).le) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold X
  ring

theorem anchor_matrix_rate (β C γ : ℝ) (hC : 0 ≤ C) (hg : 0 < γ) :
    ∀ᶠ M : ℝ in atTop, ∀ {N x : ℝ}, M ≤ 2*N → 0 ≤ x →
      ∀ i j, three (price C γ (Real.exp (-N/100)) M (anchorInput β M x)) i j ≤
        Real.exp (-N/100)*(x+1) := by
  have ht : ∀ᶠ M : ℝ in atTop, ∀ i j : Fin 4, ∀ {N x : ℝ}, M ≤ 2*N → 0 ≤ x →
      price C γ (Real.exp (-N/100)) M (anchorInput β M x) (TwoLoop.Return.Difference.direction i j) ≤
        Real.exp (-N/100)*(x+1)/3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => anchor_grid_rate β C γ hC hg _
  filter_upwards [ht] with M hm N x hn hx i j
  unfold three
  linarith only [hm i j hn hx,hm i i hn hx,hm j j hn hx]

end Comparison
end Critical.Shield.Reset
