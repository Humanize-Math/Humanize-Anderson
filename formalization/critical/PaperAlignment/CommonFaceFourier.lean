import PaperAlignment.CommonFacePrice

/-! Retain the radius and the exponential remainder in the moment estimates. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance refFaceFourierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def faceFourier (β C : ℝ) (k : Grid 4) :=
  3*Real.exp (4*frequency k)*(32*scaleCost k*anchorConstant β+4*C)

theorem face_grid_rate (β : ℝ) (hC : 0 ≤ C) (k : Grid 4)
    {x : ℝ} (hm : 1 ≤ M) (hη : η ≤ 1) (hg : 1 ≤ γ*M) (hx : 0 ≤ x) :
    price C γ r M (faceInput β η M x) k ≤ facePrice (faceFourier β C k) η r M x / 3 := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hsc := cost_nn k
  have h₀ := anchor_constant_pos β
  have hc := face_remainder hm hη hg hx
  have h₁ : M^8*(1+M^4) ≤ 2*M^24 := by
    rw [mul_add,mul_one,← pow_add]
    linarith only [pow_le_pow_right₀ hm (by norm_num : 8 ≤ 24),
      pow_le_pow_right₀ hm (by norm_num : 8+4 ≤ 24)]
  have h₂ : 16*M^8*(1+M^4)*scaleCost k ≤ 32*M^24*scaleCost k :=
    mul_le_mul_of_nonneg_right (by linarith only [h₁]) hsc
  have hd := face_input β η M hx
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3),price]
  have he := mul_le_mul h₂
    (mul_le_mul_of_nonneg_left hd.2 (sq_nonneg r))
    (mul_nonneg (sq_nonneg _) hd.1) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (sq_nonneg r)) (show 0 ≤ 4*C by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add he h₃)
    (Real.exp_pos (4*frequency k)).le) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold faceFourier facePrice
  ring


theorem face_matrix_rate (β C : ℝ) (hC : 0 ≤ C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {r M η γ x : ℝ}, 1 ≤ M → η ≤ 1 → 1 ≤ γ*M → 0 ≤ x →
      ∀ i j, three (price C γ r M (faceInput β η M x)) i j ≤ facePrice E η r M x := by
  let f (p : Fin 4 × Fin 4) :=
    faceFourier β C (TwoLoop.Return.Difference.direction p.1 p.2)
  obtain ⟨E,hE⟩ := (Set.finite_range f).bddAbove
  refine ⟨max E 0,le_max_right _ _,?_⟩
  intro r M η γ x hm hη hg hx i j
  have h (u v : Fin 4) :
      price C γ r M (faceInput β η M x) (TwoLoop.Return.Difference.direction u v) ≤
        facePrice (max E 0) η r M x/3 :=
    (face_grid_rate β hC _ hm hη hg hx).trans
      (div_le_div_of_nonneg_right (face_price_mono
        ((show f (u,v) ≤ E from hE (Set.mem_range_self _)).trans (le_max_left _ _)) hx)
          (by norm_num))
  unfold three
  linarith only [h i j,h i i,h j j]

end Comparison
end Critical.Shield.Reset
