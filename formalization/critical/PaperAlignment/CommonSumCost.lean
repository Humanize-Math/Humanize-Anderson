import PaperAlignment.CommonFee

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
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


open MatrixSmoothing
variable {σ γ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {p : UnitTorus × UnitTorus}



def layerConstant (β σ L D : ℝ) := L * (D + 2*(heatConstant σ/β)^2)

theorem layerPrice_decay {τ L R : ℝ} (hp : 0 < β) (hβ : β ≤ η) (hη : η ≤ 1) (hm : 0 ≤ M)
    (ht : 0 < τ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hl : η*M/2 ≤ depth τ) (hh : depth τ ≤ 3*M) :
    layerPrice β σ R τ L M D ≤ R*layerConstant β σ L D*Real.exp (-(η*M)/10) := by
  have ha : Real.exp (β*M/50)^2*price τ/τ ≤ Real.exp (-(η*M)/10) := by
    conv_lhs => rhs; rw [depth_time ht]
    rw [price,sq,←Real.exp_add,←Real.exp_add,←Real.exp_sub,Real.exp_le_exp]
    linarith only [hl,mul_le_mul_of_nonneg_right hβ hm,mul_nonneg hp.le hm]
  have hb : Real.exp (-8*M)/τ ≤ Real.exp (-(η*M)/10) := by
    rw [depth_time ht,←Real.exp_sub,Real.exp_le_exp]
    linarith only [hh,mul_le_of_le_one_left hm hη,hm]
  have hh := add_le_add (mul_le_mul_of_nonneg_left ha hD)
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(heatConstant σ/β)^2))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh (mul_nonneg hR hL)).trans_eq ?_)
  · unfold layerPrice; ring
  · unfold layerConstant; ring

theorem layer_total (q : Plan β) (σ : ℝ) (hD : 0 ≤ D) (hη : 0 < η) :
    ∀ᶠ M : ℝ in atTop, ∀ {i : ℕ} {R : ℝ}, 0 ≤ R → (i:ℝ) ≤ q.setup.loss.K*M →
      i*(R*layerConstant β σ q.setup.M D*Real.exp (-(η*M)/10)) ≤
        R*Real.exp (-(η*M)/20) := by
  let c := layerConstant β σ q.setup.M D
  have hc : 0 ≤ c := mul_nonneg q.setup.nonneg (by positivity)
  filter_upwards [eventually_poly (by positivity : 0 < η/20) 1 (q.setup.loss.K*c)] with M h
  intro i R hR hi
  rw [pow_one] at h
  have he : (i:ℝ)*c ≤ Real.exp (η/20*M) :=
    (mul_le_mul_of_nonneg_right hi hc).trans ((le_of_eq (by ring)).trans h)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    he hR) (Real.exp_pos (-(η*M)/10)).le).trans_eq ?_)
  · unfold c; ring
  · rw [mul_assoc,←Real.exp_add]
    ring_nf

end Critical.Shield.Reset
