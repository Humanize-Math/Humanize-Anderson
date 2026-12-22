import Critical.OriginTouchRemainder

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchTailTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l g s K : ℝ} {Λ : Ω → ℝ} 

def tailCost (B C D δ : ℝ) := 16*B/δ+16 + C*(16*B)+16*D

theorem tail_nn (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hδ : 0 < δ) :
    0 ≤ tailCost B C D δ := by unfold tailCost;positivity

theorem cut_neg (x : UnitTorus) (R : ℝ) (u : H) :
    cut x R (-u) = -cut x R u := by
  have he : cut x R 0 = 0 := norm_le_zero_iff.mp
    ((cut_norm x R 0).trans_eq norm_zero)
  rw [← zero_sub u,cut_sub,he,zero_sub]

theorem source_bound {z : Ω} (hh : y.S*‖freeNoise φ W i γ z‖ ≤ L)
    (u : H) : ‖source φ W i y.S γ z u‖ ≤ L*‖u‖ := by
  rw [source,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le]
  exact (mul_le_mul_of_nonneg_left ((freeNoise φ W i γ z).le_opNorm _) y.positive.le).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hh (norm_nonneg _))

variable {φ W i y}

theorem tail_rest (hl : Bulk P Λ A) (hf : Frame y w B C κ) (hd : 0 ≤ D)
    (hr : Rapid (y.a.shortGreen y.s) w D κ) (hc : Free φ W i y γ E V)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z) (hp : Probe w x f) :
    Tail Λ (rest φ W i y γ f) x A w (tailCost B C D δ) κ := by
  have hw := hf.lower
  have hδ := y.pos
  have hb := hf.cost
  have hi := hf.price
  have ha := zero_le_one.trans hl.pos
  have h₀ (z) : ‖source φ W i y.S γ z f‖ ≤ Λ z*(16*w^2) :=
    (source_bound φ W i y (hY z) f).trans (mul_le_mul_of_nonneg_left hp.size (hl.nonneg z))
  have h₁ (z) : ‖wave φ W i y γ f z‖ ≤ Λ z*(16*w^2) := by
    rw [← normalized_eq]
    exact ((normalized y).le_of_opNorm_le hc.norm _).trans (by rw [one_mul]; exact h₀ z)
  have he : (A*w)/w=A := mul_div_cancel_right₀ _ hw.ne'
  constructor
  · intro z
    have hu := ((y.G z).le_of_opNorm_le (y.solve z).choose_spec.2 _).trans
      (mul_le_mul_of_nonneg_left (hf.image z hp) (by have := y.positive; positivity))
    rw [hf.time] at hu
    rw [rest,lift_eq]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_neg _).trans_le hu) (h₁ z)).trans ?_)
    have hl₀ := hl.nonneg z
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ w^2/δ*(16*B)) (hl.one z)
    refine le_trans (b := w^2*(16*B/δ+16)*Λ z) ?_ ?_
    · exact (add_le_add hh le_rfl).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold tailCost; linarith only [show 0 ≤ C*(16*B) by positivity,show 0 ≤ 16*D by positivity]) (sq_nonneg _)) hl₀
  intro z
  refine ⟨cut x (A*w) _,cut_inside _ _ _,cut_norm _ _ _,?_⟩
  let v := y.G z (y.b.V z f)
  let u := wave φ W i y γ f z
  have hu := hf.outer z hp (A*w) (by positivity)
  have hv := wave_cut φ W i y hr hw hf.time hp.inside γ z (A*w)
  rw [he] at hv
  dsimp only at hu
  rw [he] at hu
  rw [rest,lift_eq,cut_sub,cut_neg]
  change ‖-v-u-(-cut x (A*w) v-cut x (A*w) u)‖ ≤ _
  rw [show -v-u-(-cut x (A*w) v-cut x (A*w) u) =
      -(v-cut x (A*w) v)-(u-cut x (A*w) u) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_neg _).trans_le hu)
    (hv.trans (mul_le_mul_of_nonneg_left (h₀ z) (by positivity)))).trans ?_)
  have hl₀ := hl.nonneg z
  have hh := le_mul_of_one_le_right
    (by positivity : 0 ≤ w^2*C*Real.exp (-(κ*A))*(16*B)) (hl.one z)
  refine le_trans (b := w^2*(C*(16*B)+16*D)*Λ z*Real.exp (-(κ*A))) ?_ ?_
  · exact (add_le_add hh le_rfl).trans_eq (by ring)
  · have hh' : C*(16*B)+16*D ≤ tailCost B C D δ := by
      unfold tailCost
      linarith only [show 0 ≤ 16*B/δ by positivity]
    gcongr

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

