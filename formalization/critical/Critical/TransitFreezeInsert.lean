import Critical.TransitFreezeJet
import Critical.MeterSandwich

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


namespace Pin
variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)
  (ha : Screen.Near d.a β) (hd : β ≤ 1) (v : Trajectory.Body) (H D : Operator)

def diff := d.a.L d.s - Screen.iso.L d.s
def enter := (1:Operator) + diff d * d.fixedG z
def leave := (1:Operator) + d.fixedG z * diff d

include ha hd

theorem incoming : d.G z * enter d z = d.fixedG z := by
  have he := inverse_step (H := -diff d) (d.inverse z) (d.fixed_spec ha hd z).1 (fun u => by
    rw [Contact.fixedOp,Contact.T,screened_apply,screened_apply,diff,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.sub_apply]
    abel)
  rw [mul_neg,neg_mul] at he
  rw [enter,mul_add,mul_one,← mul_assoc,← neg_eq_iff_eq_neg.mpr he]
  abel

theorem outgoing : leave d z * d.G z = d.fixedG z := by
  have he := inverse_step (H := diff d) (d.fixed_spec ha hd z).1 (d.inverse z) (fun u => by
    rw [Contact.fixedOp,Contact.T,screened_apply,screened_apply,diff,ContinuousLinearMap.sub_apply]
    abel)
  rw [leave,add_mul,one_mul,← he]
  abel

open Gauge.Shot (insertion sandwich)
theorem inserted :
    hit (triple d z) (jet v,H,D) d.s =
      (insertion d z v + D*d.G z) * enter d z := by
  let R := Ring.inverse (terminalFactor d.s (triple d z))
  have hR : free.G * R = d.G z * enter d z :=
    (terminal_spec d z ha hd).2.symm.trans (incoming d z ha hd).symm
  have hI : jet v * R = insertion d z v * enter d z := by
    ext x : 1
    change kineticJet v (lift (R x)) = kineticJet v (Gauge.Shot.lift d z (enter d z x))
    exact congrArg (kineticJet v) (Subtype.ext (DFunLike.congr_fun hR x))
  change (jet v + D*free.G)*R = _
  rw [add_mul,hI,add_mul,mul_assoc D,mul_assoc D,hR]

theorem physical_deriv (hs : 0 < σ) :
    let T := (endModel d ha hd).atDamping σ z
    let F := Screen.iso.F d.s
    fderiv ℝ (terminal d.s σ) (triple d z) (jet v,H,D) =
      ((d.base^2:ℝ):ℂ) • (T*F*leave d z*sandwich d z v D*enter d z*F*T) := by
  intro T F
  have he := derivative (triple d z) (jet v,H,D) d.s σ (terminal_spec d z ha hd).1
    (terminal_damp d z ha hd hs).1 ((terminal_smooth d z ha hd hs).differentiableAt le_rfl)
  rw [← (terminal_damp d z ha hd hs).2,← (terminal_spec d z ha hd).2,inserted d z ha hd] at he
  rw [he,Gauge.Shot.sandwich,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_smul,
    ← Complex.ofReal_mul,mul_neg,mul_inv_cancel₀ (pow_ne_zero _ d.base_pos.ne'),
    Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,← outgoing d z ha hd]
  simp only [T,F,mul_assoc]

theorem scalar_deriv {f : Fourier → ℝ} (hs : 0 < σ) (hf : RealAxis.Controlled Z f) :
    let T := (endModel d ha hd).atDamping σ z
    let F := Screen.iso.F d.s
    fderiv ℝ (pinnedTest d.s σ f) (triple d z) (jet v,H,D) =
      fderiv ℝ f (image T)
        (image (((d.base^2:ℝ):ℂ) • (T*F*leave d z*sandwich d z v D*enter d z*F*T))) := by
  intro T F
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have hc := (terminal_smooth d z ha hd hs).differentiableAt le_rfl
  have ht := ((hh.differentiable le_rfl _).hasFDerivAt.comp (triple d z)
    (image.hasFDerivAt.comp (triple d z) hc.hasFDerivAt)).fderiv
  unfold pinnedTest
  change fderiv ℝ (f ∘ image ∘ terminal d.s σ) _ _ = _
  rw [ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    physical_deriv d z ha hd v H D hs,Function.comp_apply,← (terminal_damp d z ha hd hs).2]
end Pin
end Critical.Shield.Method.Vary.Lens
