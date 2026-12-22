import Critical.AnnulusObserve
import Critical.TransitFreezeJet

/-! Terminal resolvents in the graph coordinates of the free principal
part. The derivative below varies the potential alone. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} {v R : Ω → Operator} {K : ℝ} {a L : Operator}

def denominator (a L V : Operator) := a + (V+L) * free.G
def green (a L V : Operator) := free.G * Ring.inverse (denominator a L V)

private theorem inv {T : Operator} (h : IsUnit T) : ContDiffAt ℝ 1 Ring.inverse T := by
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

private theorem inv_line {p : ℝ → Operator} {D : Operator}
    (hu : IsUnit (p 0)) (h : HasDerivAt p D 0) :
    HasDerivAt (fun t => Ring.inverse (p t))
      (-(Ring.inverse (p 0) * D * Ring.inverse (p 0))) 0 := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt 0 h

theorem smooth {V : Operator} (h : IsUnit (denominator a L V)) :
    ContDiffAt ℝ 1 (green a L) V := by
  have hd : ContDiffAt ℝ 1 (denominator a L) V :=
    contDiffAt_const.add ((contDiffAt_id.add contDiffAt_const).mul contDiffAt_const)
  exact (contDiffAt_const (c:=free.G)).mul ((inv h).comp V hd)

theorem derivative {V : Operator} (h : IsUnit (denominator a L V)) (U : Operator) :
    fderiv ℝ (green a L) V U = -(green a L V * U * green a L V) := by
  have h₀ : Pin.shift V U 0 = V := by simp [Pin.shift]
  have hs : HasFDerivAt (green a L) (fderiv ℝ (green a L) V) (Pin.shift V U 0) := by
    rw [h₀]; exact ((smooth h).differentiableAt le_rfl).hasFDerivAt
  have ht : HasDerivAt (fun t => denominator a L (Pin.shift V U t)) (U*free.G) 0 :=
    (((Pin.shift_deriv V U).add_const L).mul_const free.G).const_add a
  have hi := (inv_line (by rw [h₀];exact h) ht).const_mul free.G
  rw [h₀,mul_neg] at hi
  refine (hs.comp_hasDerivAt 0 (Pin.shift_deriv V U)).unique ?_
  simpa only [Function.comp_def,green,mul_assoc] using hi

theorem gap {V W : Operator} (hv : IsUnit (denominator a L V))
    (hw : IsUnit (denominator a L W)) :
    green a L V - green a L W = green a L V * (W-V) * green a L W := by
  let s := denominator a L V
  let t := denominator a L W
  have he : (W-V) * free.G = t-s := by
    dsimp [s,t,denominator]
    rw [sub_mul,add_mul,add_mul]
    abel
  have hd : Ring.inverse s * (t-s) * Ring.inverse t = Ring.inverse s - Ring.inverse t := by
    rw [mul_sub,sub_mul,mul_assoc,Ring.mul_inverse_cancel _ hw,
      Ring.inverse_mul_cancel _ hv,mul_one,one_mul]
  change free.G * Ring.inverse s - free.G * Ring.inverse t =
    free.G * Ring.inverse s * (W-V) * (free.G * Ring.inverse t)
  rw [← mul_sub,← hd,← he]
  simp only [mul_assoc]

end Critical.Shield.Method.Vary.Lens.Annular
