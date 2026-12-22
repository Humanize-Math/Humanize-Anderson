import Critical.TransitArcCellSegment
import Critical.TransitArcCellRapid
import Critical.SeedPrincipal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellShiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcCellShiftSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


theorem combined_source (hd : ShortBase d G t) (he : ShortBase e G' t)
    (hx : Secure d t a (t/(1/4))) (hh : 0 < h)
    (hp : matrixCube (blend G G' (h*r)) (1/8)) (z : Ω) (f : E₀) :
    sourceChange hx (combined d e (h*r) hp) z h⁻¹ f =
      sourceChange hx e z r f := by
  have heq : addBounded (d.A z) (screen t a) (responseState hx z f) = f :=
    (hx.solve z).1.apply_inverse f
  rw [sourceChange,sourceChange,combined_apply hd.cube he.cube hd.kinetic he.kinetic hp,heq,
    ← sub_sub,sub_self,zero_sub,← smul_neg,neg_sub,smul_smul,
    ← Complex.ofReal_mul,inv_mul_cancel_left₀ hh.ne']

theorem ShortRate.solve_bound (h : ShortRate Ω w t C κ)
    (hx : Secure d t a (t/(1/4))) (z : Ω) : ‖reaction d t a z‖ ≤ w^2*4 :=
  (hx.solve z).2.trans (by
    rw [div_div_eq_mul_div,div_one]
    exact mul_le_mul_of_nonneg_right h.small (by norm_num))

def shiftPrice (B : ℝ) := 2*4*(24+4*B)^2

theorem ShortBase.chord (hd : ShortBase d G t) (he : ShortBase e G' t)
    (hh : ShortRate Ω w t C κ) (ha : ‖a‖ ≤ 1/8) (hb : 0 ≤ B)
    (hr : r ≠ 0) (hv : ∀ z, t*(|r| * ‖e.V z-d.V z‖) ≤ B)
    (hg : ∀ i j, |r| * |G' i j-G i j| ≤ 2) (z : Ω) :
    let Q := cellDiff r (reaction e t a) (reaction d t a) z
    ‖Q‖ ≤ w^2*shiftPrice B ∧ Approximable Q w (shiftPrice B) C κ (stepLimit B) := by
  intro Q
  have hx := hd.secure hh.time ha
  have hy := he.secure hh.time ha
  have hm := hh.solve_bound hy z
  have hk := sourceChange_price hx hr hb hd.clip hv he.cube hd.cube he.kinetic hd.kinetic hg z
  have hs := sourceChange_eq hy hx z r
  have hf : 0 ≤ 24+4*B := by positivity
  constructor
  · have hb' : 4*(24+4*B) ≤ shiftPrice B := by
      unfold shiftPrice
      nlinarith only [hb,sq_nonneg B]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _)
      (by unfold shiftPrice; positivity)) ?_
    intro f
    unfold Q
    rw [cellDiff,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,hs]
    refine ((reaction e t a z).le_of_opNorm_le hm _).trans
      ((mul_le_mul_of_nonneg_left (hk f) (by positivity)).trans ?_)
    rw [← mul_assoc,mul_assoc (w^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (sq_nonneg _)) (norm_nonneg _)
  refine chord_approx hr (by norm_num : (0:ℝ) ≤ 4) hf hm hk hs
    (hd.rapid hh ha z) (he.rapid hh ha z) ?_
  intro h hp hu
  have h₁ := blend_cube hd.narrow hg hp (hu.trans (min_le_left _ _))
  have h₂ : matrixCube (blend G G' (h*r)) (1/8) := fun i j =>
    (h₁ i j).trans (by norm_num)
  obtain ⟨h₃,h₄⟩ := hd.perturbed (w:=w) he hh.time ha hb hv hp hu h₂ h₁
  refine ⟨_,?_,hh.solve_bound h₃ z,?_⟩
  · intro x f hf'
    exact hh.rate h₂ z rfl (h₄ z) h₃ hf'
  intro f
  rw [sourceChange_eq h₃ hx,combined_source hd he hx hp h₂]

theorem ShortBase.rapid_chord (hd : ShortBase d G t) (he : ShortBase e G' t)
    (hh : ShortRate Ω w t C κ) (ha : ‖a‖ ≤ 1/8) (hb : 0 ≤ B)
    (hr : r ≠ 0) (hv : ∀ z, t*(|r| * ‖e.V z-d.V z‖) ≤ B)
    (hg : ∀ i j, |r| * |G' i j-G i j| ≤ 2) (z : Ω) :
    Rapid (cellDiff r (reaction e t a) (reaction d t a) z) w
      (approxFee (shiftPrice B) C (stepLimit B)) (κ/2) := by
  obtain ⟨hn,hq⟩ := hd.chord he hh ha hb hr hv hg z
  intro x f hf
  exact hq.rapid hh.positive (by unfold shiftPrice; positivity) hh.cost
    (stepLimit_pos hb) hh.decay hn hf

end Critical.LinearFlow.Meter
