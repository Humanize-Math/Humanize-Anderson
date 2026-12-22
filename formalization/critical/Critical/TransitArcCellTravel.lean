import Critical.TransitArcCellResolvent
import Critical.ResidualFast
import Critical.TransitArcCellRapid

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellTravelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellTravelTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {S₀ S₁ : Op} {L₀ L₁ Q Y : Z₀ → Op} {J U₀ δ ε : ℝ}

theorem PatchPotential.through (hv : PatchPotential V w B) (hw : 0 < w)
    (hj : 0 ≤ J) (ht : ‖S₁‖ ≤ w^2*J) (hr : Rapid S₀ w C κ)
    (z : Z₀) (hR : 8*w ≤ R) (hx : dist x y ≤ R) (hu : Inside f y w) :
    ‖S₁ ((V (splice x (12*R) R z)-V z) (S₀ f))‖ ≤ toll w (2*B*J*C) κ R * ‖f‖ := by
  have hb := hv.nn
  let z' := splice x (12*R) R z
  let l := S₀ f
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
  have he' : ‖e‖ ≤ toll w C κ R * ‖f‖ :=
    hr (hu.mono (by linarith only [hw] : w ≤ 2*w)) R
  change ‖S₁ (T l)‖ ≤ _
  rw [hi]
  refine (S₁.le_of_opNorm_le ht _).trans
    ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)).trans ?_)
  rw [← mul_assoc,mul_right_comm (w^2) J]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hT hj) he'
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold toll
  ring

theorem PatchPotential.enlarge (h : PatchPotential V w B) (hb : B ≤ A) :
    PatchPotential V w A :=
  ⟨h.meas,h.nn.trans hb,fun z => (h.bound z).trans hb,h.support,h.agree⟩

theorem Rapid.enlarge (h : Rapid S₀ w C κ) (hc : C ≤ A) : Rapid S₀ w A κ := by
  intro x f hf R
  exact (h hf R).trans (by gcongr)

theorem PatchLink.enlarge (h : PatchLink S w C κ) (hc : C ≤ A) :
    PatchLink S w A κ := by
  refine ⟨h.meas,h.nn.trans hc,fun z => ?_,?_⟩
  · intro x f hf R
    exact (h.rapid z hf R).trans (by gcongr)
  intro z x y R u hr hx hu
  exact (h.agree z hr hx hu).trans (by unfold toll;gcongr)

def travelFee (B J C : ℝ) := C+6*B*J*C

theorem patch_three (hv : PatchPotential V w B) (hu : PatchPotential W w B)
    (hy : PatchPotential Y w B) (hw : 0 < w) (hj : 0 ≤ J) (hc : 0 ≤ C)
    (hm : ∀ f : H, Measurable (fun z => Q z f))
    (h₁ : ∀ z, ‖L₁ z‖ ≤ w^2*J) (h₂ : ∀ z, ‖Q z‖ ≤ w^2*J)
    (hr : ∀ z, Rapid (L₀ z) w C κ) (hq : ∀ z, Rapid (Q z) w C κ)
    (he : ∀ z z' : Z₀, ∀ u : H, Q z u - Q z' u =
      L₁ z' ((V z'-V z) (Q z u)) + L₁ z' ((Y z'-Y z) (L₀ z u)) +
      Q z' ((W z'-W z) (L₀ z u))) :
    PatchLink Q w (travelFee B J C) κ := by
  have hb := hv.nn
  have hi : C ≤ travelFee B J C := le_add_of_nonneg_right (by positivity)
  refine ⟨hm,hc.trans hi,fun z => ?_,?_⟩
  · intro x f hf R
    exact (hq z hf R).trans (by gcongr)
  intro z x y R u hR hx h
  let z' := splice x (12*R) R z
  have ha := hv.through hw hj (h₁ z') (hq z) z hR hx h
  have hb' := hy.through hw hj (h₁ z') (hr z) z hR hx h
  have hd := hu.through hw hj (h₂ z') (hr z) z hR hx h
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ha hb')) hd).trans ?_)
  have hf : 0 ≤ toll w C κ R * ‖u‖ := by unfold toll; positivity
  unfold toll travelFee
  unfold toll at hf
  linarith only [hf]

end Residual
end Critical.Trajectory.FirstContact.Outer
