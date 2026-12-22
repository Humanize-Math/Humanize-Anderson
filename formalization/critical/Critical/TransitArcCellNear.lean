import Critical.TransitArcCellSplice
import Critical.ResidualFast
import Critical.OriginVelocityPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellCompareTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem PatchLink.near (hs : PatchLink S w C κ)
    (hv : PatchPotential V w B) (hu : PatchPotential W w B) (hw : 0 < w)
    (hf : Probe w x f) (hg : Probe w y g) (hr : 8*w ≤ R) (hx : dist x y ≤ R) (z : Z₀) :
    let F := localEntry (cellForm V S W) f g
    ‖F z - F (splice x (12*R) R z)‖ ≤ toll w (256*B^2*C) κ R := by
  intro F
  have hp : 0 < R := by linarith only [hr,hw]
  have h₁ := hv.agree z hp (hf.inside.mono (by linarith only [hr,hw] : w ≤ 3*R))
  have h₂ := hu.agree z hp (inside_expand (x:=x) hg.inside
    (by linarith only [hr,hx,hw] : dist x y + w ≤ 3*R))
  have ht := hs.agree z hr hx (hu.support z hg.inside)
  have hc : 0 ≤ toll w C κ R := by have := hs.nn; unfold toll; positivity
  have hb := hv.nn
  simp only [F,localEntry,cellForm,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,← h₁,← h₂,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hv.image hf z)
    (ht.trans (mul_le_mul_of_nonneg_left (hu.image hg z) hc))
    (norm_nonneg _) (by positivity)).trans_eq (by unfold toll;ring))

theorem PatchLink.local_entry (hs : PatchLink S w C κ) (hv : PatchPotential V w B)
    (hu : PatchPotential W w B) (hw : 0 < w) (hd : 8 ≤ D)
    (hm : Measurable T₀) {Y : Ω → Op} (hy : ∀ z, Y z = cellForm V S W (T₀ z)) :
    Local P T₀ (localEntry Y) w (256*B^2*C) D κ := by
  have hc (R : ℝ) : 0 ≤ toll w (256*B^2*C) κ R := by
    have := hs.nn; unfold toll; positivity
  have he (f g : H) :
      localEntry Y f g = localEntry (cellForm V S W) f g ∘ T₀ := by
    funext z; simp only [localEntry,Function.comp_apply,hy]
  have hi := mul_le_mul_of_nonneg_right hd hw.le
  constructor
  · intro x y f g R hf hg hr hx
    rw [he]
    exact RMS.of_bound ((hs.measured hv hu f g).comp hm) (hc R)
      (fun z => hs.far hv hu hw hf hg (hi.trans hr) hx (T₀ z))
  intro x y f g R hf hg hr hx
  have hz := hs.measured hv hu f g
  refine ⟨_,hz,?_⟩
  rw [he]
  exact RMS.of_bound ((hz.comp hm).sub (hz.comp
    ((measurable_splice x (12*R) R).comp hm))) (hc R)
    (fun z => hs.near hv hu hw hf hg (hi.trans hr) hx (T₀ z))

end Residual
end Critical.Trajectory.FirstContact.Outer
