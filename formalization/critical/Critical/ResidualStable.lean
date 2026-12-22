import Critical.ResidualFrame

/-! Locality of a near matrix element. The radius is chosen
around the left endpoint only, independently of the right probe. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsStableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsStableTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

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

variable {y}

theorem Frame.delta (h : Frame y w B C κ) (z z' : Ω)
    (hf : Probe w x f) (hr : 8*w ≤ R) (ha : 0 ≤ A)
    (hl : ∀ u, Inside u x (3*R) → y.S*‖y.b.V z u - y.b.V z' u‖ ≤
      A*Real.exp (-(κ*(R/w)))*‖u‖) :
    ‖(y.b.V z-y.b.V z') (state y z f)‖ ≤
      (A*statePrice B δ+32*B^2*C)*Real.exp (-(κ*(R/w))) := by
  let v := y.G z (y.b.V z f)
  let d := f-cut x R v
  let T := y.b.V z-y.b.V z'
  let r := Real.exp (-(κ*(R/w)))
  have hw := h.lower
  have ht := y.positive
  have hb := h.cost
  have hd := y.pos
  have hh : Inside d x (3*R) := by
    have hu := (cut_inside x R v).mono (by linarith only [hr,hw] : R/4 ≤ 3*R)
    rw [show d = f + (-1:ℂ) • cut x R v by rw [neg_one_smul];exact sub_eq_add_neg _ _]
    exact (hf.inside.mono (by linarith only [hr,hw])).add (hu.smul _)
  have hc : ‖d‖ ≤ y.S*statePrice B δ := by
    have hg : ‖y.G z‖ ≤ y.S/δ := (y.solve z).choose_spec.2
    refine (norm_sub_le _ _).trans ((add_le_add hf.size
      ((cut_norm x R v).trans (((y.G z).le_of_opNorm_le hg _).trans
        (mul_le_mul_of_nonneg_left (h.image z hf) (by positivity))))).trans_eq ?_)
    rw [h.time]; unfold statePrice;ring
  have h₁ : ‖T d‖ ≤ A*statePrice B δ*r := by
    apply le_of_mul_le_mul_left _ ht
    refine (hl d hh).trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_)
    unfold r
    ring
  have h₂ : ‖T (cut x R v-v)‖ ≤ 32*B^2*C*r := by
    have hn : y.S*‖T‖ ≤ 2*B := by
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
      rw [mul_add,two_mul]
      exact add_le_add (h.bound z) (h.bound z')
    refine (T.le_opNorm _).trans ?_
    rw [norm_sub_rev (cut x R v) v]
    have he : ‖v-cut x R v‖ ≤ y.S*C*r*(16*B) := by rw [h.time];exact h.outer z hf R (by linarith only [hr,hw])
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
    have hC := h.price
    have hp : 0 ≤ C*r*(16*B) := by unfold r;positivity
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right hn hp).trans_eq (by ring))
  have he : state y z f = d + (cut x R v-v) := by
    change f-v = _
    unfold d
    abel
  rw [he,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

def nearPrice (A B C δ : ℝ) :=
  (A*statePrice B δ+32*B^2*C)*statePrice B δ

theorem Frame.near (h : Frame y w B C κ) (z z' : Ω)
    (hf : Probe w x f) (hg : Probe w x' g) (hr : 8*w ≤ R) (ha : 0 ≤ A)
    (hl : ∀ u, Inside u x (3*R) → y.S*‖y.b.V z u - y.b.V z' u‖ ≤
      A*Real.exp (-(κ*(R/w)))*‖u‖) :
    ‖exactPair y f g z - exactPair y f g z'‖ ≤ toll w (nearPrice A B C δ) κ R := by
  rw [resolvent_diff,norm_neg]
  have hh := h.delta z z' hf hr ha hl
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul hh (h.size z' hg)
    (norm_nonneg _) ((norm_nonneg _).trans hh)).trans_eq ?_)
  unfold toll nearPrice
  ring

end Residual

end Critical.Trajectory.FirstContact.Outer
