import Critical.ResidualStable

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H₀" => UnitTorusL2
variable {M N : Op} {f g : H₀} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H₀} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

variable {y}


def localState (y : Contact Ω δ) (z : Ω) (x : UnitTorus) (R : ℝ) (f : H₀) :=
  f - cut x R (y.G z (y.b.V z f))

theorem localState_inside (z : Ω) (hf : Probe w x f) (hr : 8*w ≤ R) (hw : 0 < w) :
    Inside (localState y z x R f) x (R/4) := by
  unfold localState
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact (hf.inside.mono (by linarith only [hr,hw])).add ((cut_inside x R _).smul _)

theorem Frame.local_size (h : Frame y w B C κ) (z : Ω) (hf : Probe w x f) (R : ℝ) :
    ‖localState y z x R f‖ ≤ w^2*statePrice B δ := by
  have hd := y.pos
  have ht := y.positive
  have hg : ‖y.G z‖ ≤ y.S/δ := (y.solve z).choose_spec.2
  refine (norm_sub_le _ _).trans ((add_le_add hf.size
    ((cut_norm x R _).trans (((y.G z).le_of_opNorm_le hg _).trans
      (mul_le_mul_of_nonneg_left (h.image z hf) (by positivity))))).trans_eq ?_)
  rw [h.time]; unfold statePrice;ring

open Readout
open Shield (testing)

theorem state_diff (y : Contact Ω δ) (z z' : Ω) (f : H₀) :
    state y z f - state y z' f =
      y.G z' ((y.b.V z' - y.b.V z) (state y z f)) := by
  have hh := inverse_step (H := y.b.V z-y.b.V z') (y.inverse z') (y.inverse z) (fun u => by
    rw [y.screened_add,y.screened_add,ContinuousLinearMap.sub_apply];abel)
  have he := DFunLike.congr_fun hh (y.b.V z f)
  simp only [state,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,map_sub] at he ⊢
  rw [← sub_eq_zero] at he ⊢
  apply Eq.trans _ he
  abel

def distancePrice (B C δ : ℝ) := 32*B^2*C/δ + 16*B*C

theorem Frame.local_error (h : Frame y w B C κ) (z z' : Ω)
    (hf : Probe w x f) (hr : 8*w ≤ R)
    (hl : ∀ u, Inside u x (3*R) → y.b.V z u = y.b.V z' u) :
    ‖state y z f - localState y z' x R f‖ ≤
      w^2*distancePrice B C δ*Real.exp (-(κ*(R/w))) := by
  have hd := y.pos
  have hw := h.lower
  have hh := h.delta z z' hf hr (le_refl 0) (fun u hu => by simp [hl u hu])
  simp only [zero_mul,zero_add] at hh
  have h₁ := ((y.G z').le_of_opNorm_le (y.solve z').choose_spec.2 _).trans
    (mul_le_mul_of_nonneg_left hh (by have := y.positive; positivity))
  rw [h.time] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (state y z' f) _).trans ?_
  rw [state_diff,← neg_sub (y.b.V z) (y.b.V z'),ContinuousLinearMap.neg_apply,map_neg,norm_neg]
  refine (add_le_add h₁ (show ‖state y z' f-localState y z' x R f‖ ≤
    w^2*C*Real.exp (-(κ*(R/w)))*(16*B) from ?_)).trans_eq (by unfold distancePrice;ring)
  rw [state,localState,sub_sub_sub_cancel_left,norm_sub_rev]
  exact h.outer z' hf _ (by linarith)

theorem cut_measurable (x : UnitTorus) (R : ℝ) : Measurable (cut x R) := by
  suffices LipschitzWith 1 (cut x R) from this.continuous.measurable
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae x R u, cut_ae x R v, Lp.coeFn_sub (cut x R u) (cut x R v),
    Lp.coeFn_sub u v] with a ha hb hc hd
  rw [hc,hd,Pi.sub_apply,Pi.sub_apply,ha,hb]
  by_cases hh : a ∈ testing (R/4) x <;> simp [hh]

end Residual
end Critical.Trajectory.FirstContact.Outer

