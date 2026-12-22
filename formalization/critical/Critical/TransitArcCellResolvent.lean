import Critical.TransitArcCellNear
import Critical.ResidualFast
import Critical.TransitArcCellRapid

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellResolventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellResolventTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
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
local notation "Z₀" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Z₀}
variable {V S W : Z₀ → Op}


variable {δ t : ℝ}

def linkFee (B C δ : ℝ) := C+2*B*C/δ

theorem PatchPotential.resolvent (hv : PatchPotential V w B) (hw : 0 < w)
    (hd : 0 < δ) (hc : 0 ≤ C) (hm : ∀ f : H, Measurable (fun z => S z f))
    (hs : ∀ z, ‖S z‖ ≤ w^2/δ) (hr : ∀ z, Rapid (S z) w C κ)
    (he : ∀ z z' : Z₀, ∀ u : H, S z u - S z' u = S z' ((V z'-V z) (S z u))) :
    PatchLink S w (linkFee B C δ) κ := by
  have hb := hv.nn
  have hC : C ≤ linkFee B C δ := le_add_of_nonneg_right (by positivity)
  refine ⟨hm,hc.trans hC,?_,?_⟩
  · intro z x f hf R
    exact (hr z hf R).trans (by gcongr)
  intro z x y R u hR hx hu
  let z' := splice x (12*R) R z
  let l := S z u
  let e := l - cut y R l
  let T := V z'-V z
  have hh : V z (cut y R l) = V z' (cut y R l) :=
    hv.agree z (by linarith only [hw,hR] : 0 < R)
      (inside_expand (x:=x) (cut_inside y R l) (by linarith only [hx,hR,hw]))
  have hi : T l = T e := by
    have hz : T (cut y R l) = 0 := sub_eq_zero.mpr hh.symm
    rw [show e = l - cut y R l from rfl,map_sub,hz,sub_zero]
  have hT : w^2*‖T‖ ≤ 2*B := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add,two_mul]; exact add_le_add (hv.bound _) (hv.bound _)
  have he' : ‖e‖ ≤ toll w C κ R * ‖u‖ :=
    hr z (hu.mono (by linarith only [hw] : w ≤ 2*w)) R
  rw [he]
  change ‖S z' (T l)‖ ≤ _
  rw [hi]
  refine ((S z').le_of_opNorm_le (hs z') _).trans
    ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)).trans ?_)
  rw [← mul_assoc,div_mul_eq_mul_div]
  refine (mul_le_mul (div_le_div_of_nonneg_right hT hd.le) he'
    (norm_nonneg _) (by positivity)).trans ?_
  have h₁ : 2*B*C/δ ≤ linkFee B C δ := le_add_of_nonneg_left hc
  unfold toll
  exact le_trans (le_of_eq (show 2*B/δ*(w^2*C*Real.exp (-(κ*(R/w)))*‖u‖) =
    w^2*(2*B*C/δ)*Real.exp (-(κ*(R/w)))*‖u‖ by ring)) (by gcongr)

private theorem op_add_replace {E : Type*} [AddCommGroup E] (a b c d : E) :
    a + c + d = a + b + d + (c-b) := by abel

open LinearFlow.Meter
theorem patch_link {d : Modes.Sample Z₀} {a : Coordinates.Kinetic}
    (hv : PatchPotential d.V w B) (hw : 0 < w)
    (hd : 0 < δ) (hc : 0 ≤ C) (ht : t ≤ w^2)
    (hs : Secure d t a (t/δ)) (hr : ∀ z, Rapid (reaction d t a z) w C κ) :
    PatchLink (reaction d t a) w (linkFee B C δ) κ := by
  refine hv.resolvent hw hd hc (reaction_link hs).meas (fun z =>
    (hs.solve z).2.trans (div_le_div_of_nonneg_right ht hd.le)) hr ?_
  intro z z' u
  let A := addBounded (d.A z') (screen t a)
  let v : UnitTorusDomain := ⟨reaction d t a z u,(hs.solve z).1.inDomain u⟩
  have he : A v = u + (d.V z'-d.V z) (v:H) := by
    have hu : d.ref.D v + d.V z (v:H) + screen t a (v:H) = u :=
      (hs.solve z).1.apply_inverse u
    change d.ref.D v + d.V z' (v:H) + screen t a (v:H) = _
    rw [← hu,ContinuousLinearMap.sub_apply]
    exact op_add_replace _ _ _ _
  have hx : reaction d t a z' (A v) = (v:H) := (hs.solve z').1.inverse_apply v
  rw [he,map_add] at hx
  exact sub_eq_iff_eq_add'.mpr hx.symm

end Residual
end Critical.Trajectory.FirstContact.Outer
