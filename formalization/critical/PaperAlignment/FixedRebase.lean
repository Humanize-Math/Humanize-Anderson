import Critical.FastInverse
import Critical.TransitFreezeJet

/-! Changing the reference at a fixed cutoff. All derivatives are with
respect to the original inverse, including for noncommuting increments. -/
noncomputable section
namespace Critical.LinearFlow.Meter.Rebase
open PAM4D FixedMass MeasureTheory Modes Readout
open Shield.Method.Vary.Lens
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "Op" => UnitTorusOperator
set_option maxHeartbeats 480000

structure Related (X R S : Op) : Prop where
  left : R-S = R*X*S
  right : S-R = S*(-X)*R

variable {X R S R' S' : Op}

def changeRef (X R : Op) := Ring.inverse (1+R*X)*R

namespace Related
variable (h : Related X R S) (h' : Related X R' S')
include h

theorem unit : IsUnit (1+R*X) := by
  simpa only [neg_mul,sub_neg_eq_add] using resolvent_unit h.left h.right

theorem cancel : S*X*R = R-S := by
  have he := h.right
  rw [mul_neg,neg_mul] at he
  exact (neg_neg _).symm.trans ((congrArg Neg.neg he.symm).trans (neg_sub _ _))

theorem inv : Ring.inverse (1+R*X) = 1-S*X := by
  have he : (1-S*X)*(1+R*X) = 1 := by
    rw [sub_mul,one_mul,mul_add,mul_one,←mul_assoc,h.cancel,sub_mul]
    abel
  calc
    _ = ((1-S*X)*(1+R*X))*Ring.inverse (1+R*X) := by rw [he,one_mul]
    _ = _ := by rw [mul_assoc,Ring.mul_inverse_cancel _ h.unit,mul_one]

theorem act : (1-S*X)*R = S := by rw [sub_mul,one_mul,h.cancel,sub_sub_cancel]

theorem hit : R*(1-X*S) = S := by rw [mul_sub,mul_one,←mul_assoc,←h.left,sub_sub_cancel]

theorem value : changeRef X R = S := by rw [changeRef,h.inv,h.act]

theorem sub (h' : Related X R' S') :
    S-S' = (1-S*X)*(R-R')*(1-X*S') := by
  rw [mul_sub (1-S*X) R R',h.act,sub_mul S _ _,mul_assoc (1-S*X) R',h'.hit]
  noncomm_ring

theorem smooth : ContDiffAt ℝ 1 (changeRef X) R := by
  have hi : ContDiffAt ℝ 1 Ring.inverse (1+R*X) := by
    obtain ⟨u,hu⟩ := h.unit
    rw [←hu]
    exact contDiffAt_ringInverse ℝ u
  exact (hi.comp R (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))).mul contDiffAt_id

omit h in
private theorem inverse_at {p : ℝ → Operator} {D : Operator}
    (hu : IsUnit (p 0)) (h : HasDerivAt p D 0) :
    HasDerivAt (fun t => Ring.inverse (p t))
      (-(Ring.inverse (p 0) * D * Ring.inverse (p 0))) 0 := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt 0 h

theorem derivative (T : Op) :
    fderiv ℝ (changeRef X) R T = (1-S*X)*T*(1-X*S) := by
  have he : Pin.shift R T 0 = R := by simp [Pin.shift]
  have hi := Pin.shift_deriv R T
  have hd := (h.smooth.differentiableAt le_rfl).hasFDerivAt
  have hd' : HasFDerivAt (changeRef X) (fderiv ℝ (changeRef X) R) (Pin.shift R T 0) := by
    rwa [he]
  have hu : IsUnit (1 + Pin.shift R T 0*X) := by rw [he];exact h.unit
  have ht := (inverse_at hu ((hi.mul_const X).const_add 1)).mul hi
  have hh := (hd'.comp_hasDerivAt 0 hi).unique ht
  rw [he,h.inv,neg_mul,mul_assoc _ (1-S*X) R,h.act] at hh
  rw [hh]
  noncomm_ring

end Related
end Critical.LinearFlow.Meter.Rebase
